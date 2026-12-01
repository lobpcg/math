"""Self-contained verification and reproducibility script for:
  "Stiefel Parametrization, Exact Semidefinite Characterization, and Certified
   Tighter Lifted Backward-Error Realizations" (A. V. Knyazev).

Reads the preserved binary32 benchmark trajectories strictly from ./data/ and verifies:
  - Theorem 2.1 & Proposition 2.2: finite-sheet Stiefel parametrization at
    fixed D_opt and closed-form 2x2 realization beating Paige-Chen's lift
  - Theorem 3.1, Corollary 3.2, Proposition 3.3, Proposition 3.4, and Remark 3.5:
    exact finite-dimensional SDP, zero-gap m-sheet attainment, shift rigidity of
    Paige-Chen's frame, explicit weak-duality certification, and exact 3D
    fixed-start, fixed-observation tighter-lift witness
  - Theorem 4.1 & Remark 4.2: large-kappa convergence rates and sharp 3x3
    zero-residual witness
  - Section 5 (Table 1): Schatten-20 Stiefel L-BFGS-B candidates and SVD-congruence
    preconditioned CLARABEL primal-dual SDP brackets independently certified in
    60-digit mpmath.iv outward ball arithmetic (interval Cholesky / Sylvester
    inertia) with outward-rounded binary64 and 25-digit decimal string endpoints
    on N=6, k=10 and the 24-step benchmark

Writes verified results to stiefel_tighter_lifts_verification.json.

CLI modes:
  python verify_stiefel_tighter_lifts.py         # Full verification + 40-digit SDP (~90 s)
  python verify_stiefel_tighter_lifts.py --fast  # Analytic 2x2/3x3 + Stiefel L-BFGS (~2 s)
"""
import hashlib
import json
import math
import os
import pathlib
import platform
import sys
import time
import warnings
import numpy as np
from numpy.linalg import eigh, norm, svd
import scipy
from scipy.linalg import solve_triangular
from scipy.optimize import minimize

try:
    import cvxpy as cp
except ImportError:  # pragma: no cover
    cp = None

try:
    import mpmath as mp
except ImportError:  # pragma: no cover
    mp = None

HERE = pathlib.Path(__file__).resolve().parent
DATA_DIR = HERE / "data"


def run_f32_lanczos(A64, k, seed):
    """Unreorthogonalized IEEE binary32 Lanczos (three-term recurrence)."""
    N = A64.shape[0]
    A32 = A64.astype(np.float32)
    rng = np.random.default_rng(seed)
    q = rng.standard_normal(N).astype(np.float32)
    q = (q / np.float32(np.linalg.norm(q))).astype(np.float32)
    Qs = [q.astype(np.float64)]
    als, bes = [], []
    q_prev = np.zeros(N, dtype=np.float32)
    be_prev = np.float32(0.0)
    for j in range(k):
        w = (A32 @ q).astype(np.float32)
        if j > 0:
            w = (w - be_prev * q_prev).astype(np.float32)
        al = np.float32(np.dot(q, w))
        w = (w - al * q).astype(np.float32)
        be = np.float32(np.linalg.norm(w))
        q_next = (w / be).astype(np.float32)
        als.append(float(al))
        bes.append(float(be))
        Qs.append(q_next.astype(np.float64))
        q_prev, q, be_prev = q, q_next, be
    Q = np.column_stack(Qs)
    Q = Q / np.linalg.norm(Q, axis=0, keepdims=True)
    return Q, np.array(als, dtype=np.float64), np.array(bes, dtype=np.float64)


def load_recorded_run_with_meta(filename):
    """Load a preserved binary32 benchmark trajectory strictly from ./data/ with provenance."""
    npz_path = DATA_DIR / filename
    if not npz_path.is_file():
        raise FileNotFoundError(f"Required trajectory data file missing: {npz_path}")
    raw_bytes = npz_path.read_bytes()
    with np.load(npz_path) as d:
        lam = d["eigenvalues"].astype(np.float64)
        Q = d["normalized_vectors"].astype(np.float64)
        al = d["alpha"].astype(np.float64)
        be = d["beta"].astype(np.float64)
    meta = {
        "loaded_from_npz": True,
        "npz_name": npz_path.name,
        "npz_sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }
    return np.diag(lam), lam, Q, al, be, meta


def load_24step_benchmark_with_meta():
    """Load the exact recorded 24-step binary32 benchmark strictly from ./data/ with provenance."""
    return load_recorded_run_with_meta("lanczos_recorded_run.npz")


def load_n6_k10_benchmark_with_meta():
    """Load the exact recorded N=6, k=10 binary32 benchmark strictly from ./data/ with provenance."""
    return load_recorded_run_with_meta("n6_k10_recorded_run.npz")


def _detect_blas_backend():
    """Return structured BLAS build and runtime library metadata."""
    info = {
        "machine": platform.machine(),
        "openblas_coretype_env": os.environ.get("OPENBLAS_CORETYPE"),
        "numpy_build_blas": None,
        "runtime_libraries": [],
    }
    try:
        blas_cfg = np.show_config(mode="dicts").get("Build Dependencies", {}).get("blas", {})
        info["numpy_build_blas"] = {
            "name": blas_cfg.get("name"),
            "version": blas_cfg.get("version"),
            "lib_directory": blas_cfg.get("lib directory"),
        }
    except Exception:
        pass
    try:
        import threadpoolctl

        libs = []
        for lib in threadpoolctl.threadpool_info():
            if lib.get("user_api") == "blas":
                libs.append(
                    {
                        "internal_api": lib.get("internal_api"),
                        "prefix": lib.get("prefix"),
                        "version": lib.get("version"),
                        "architecture": lib.get("architecture"),
                        "num_threads": lib.get("num_threads"),
                    }
                )
        info["runtime_libraries"] = libs
    except Exception:
        pass
    return info


def _unwrap_mpf(val, endpoint="lo"):
    """Extract a plain mp.mpf from an mp.mpf or mp.iv.mpf interval."""
    if hasattr(val, "a") and hasattr(val, "b"):
        return mp.mpf(val.a if endpoint == "lo" else val.b)
    return mp.mpf(val)


def _f64_down(x):
    """Return the largest binary64 float <= x, verified after JSON round-trip."""
    xm = _unwrap_mpf(x, "lo")
    if xm <= 0:
        return 0.0
    f = float(xm)
    while mp.mpf(f) > xm:
        f = math.nextafter(f, -math.inf)
    rt = json.loads(json.dumps(f))
    assert rt == f and mp.mpf(rt) <= xm, f"Outward-down binary64 check failed: {rt} > {xm}"
    return f


def _f64_up(x):
    """Return the smallest binary64 float >= x, verified after JSON round-trip."""
    xm = _unwrap_mpf(x, "hi")
    f = float(xm)
    while mp.mpf(f) < xm:
        f = math.nextafter(f, math.inf)
    rt = json.loads(json.dumps(f))
    assert rt == f and mp.mpf(rt) >= xm, f"Outward-up binary64 check failed: {rt} < {xm}"
    return f


def _dec_down(x, sig=25):
    """Return a clean scalar decimal string with >= sig significant digits <= x."""
    xm = _unwrap_mpf(x, "lo")
    if xm <= 0:
        return "0"
    with mp.workdps(max(mp.mp.dps, sig + 25)):
        s = mp.nstr(xm, sig)
        if mp.mpf(s) > xm:
            exp = int(mp.floor(mp.log10(xm)))
            step = mp.power(10, exp - sig + 1)
            k_step = 1
            while mp.mpf(s) > xm:
                s = mp.nstr(xm - k_step * step, sig)
                k_step += 1
        assert not s.startswith("[") and mp.mpf(s) <= xm, f"Outward-down decimal failed: {s}"
        return s


def _dec_up(x, sig=25):
    """Return a clean scalar decimal string with >= sig significant digits >= x."""
    xm = _unwrap_mpf(x, "hi")
    if xm == 0:
        return "0"
    with mp.workdps(max(mp.mp.dps, sig + 25)):
        s = mp.nstr(xm, sig)
        if mp.mpf(s) < xm:
            exp = int(mp.floor(mp.log10(abs(xm))))
            step = mp.power(10, exp - sig + 1)
            k_step = 1
            while mp.mpf(s) < xm:
                s = mp.nstr(xm + k_step * step, sig)
                k_step += 1
        assert not s.startswith("[") and mp.mpf(s) >= xm, f"Outward-up decimal failed: {s}"
        return s


def _iv_cholesky_spd(M_iv):
    """Verify strict positive definiteness of a symmetric interval matrix via interval Cholesky."""
    n = M_iv.rows
    L = mp.iv.matrix(n, n)
    min_piv_lo = mp.mpf("inf")
    for i in range(n):
        for j in range(i + 1):
            s = M_iv[i, j]
            for r in range(j):
                s = s - L[i, r] * L[j, r]
            if i == j:
                piv_lo = mp.mpf(s.a)
                if piv_lo <= 0:
                    return False, piv_lo
                if piv_lo < min_piv_lo:
                    min_piv_lo = piv_lo
                L[i, i] = mp.iv.sqrt(s)
            else:
                L[i, j] = s / L[j, j]
    return True, min_piv_lo


def _iv_certify_spd(M_iv, M_pt=None):
    """Certify strict positive definiteness of a symmetric interval matrix M_iv.

    Uses direct interval Cholesky when well-conditioned, and falls back to Rump's
    Sylvester-inertia preconditioned interval certificate: compute an approximate
    point Cholesky inverse R = L^{-1}, evaluate P_iv = R M_iv R^T in mp.iv, and
    certify ||P_iv - I||_F < 0.5 (which implies R is nonsingular and every symmetric
    M in M_iv is strictly positive definite).
    """
    ok, piv_lo = _iv_cholesky_spd(M_iv)
    if ok:
        return True, piv_lo
    n = M_iv.rows
    if M_pt is None:
        M_pt = mp.matrix(n, n)
        half = mp.mpf("0.5")
        for i in range(n):
            for j in range(i, n):
                v = half * (mp.mpf(M_iv[i, j].a) + mp.mpf(M_iv[i, j].b))
                M_pt[i, j] = v
                M_pt[j, i] = v
    try:
        L_pt = mp.cholesky(M_pt)
        R_pt = L_pt ** (-1)
    except Exception:
        return False, mp.mpf("-inf")
    R_iv = mp.iv.matrix(n, n)
    for i in range(n):
        for j in range(i + 1):
            R_iv[i, j] = mp.iv.mpf(R_pt[i, j])
    # Compute RM = R_iv * M_iv (R_iv is lower triangular)
    RM = mp.iv.matrix(n, n)
    for i in range(n):
        for j in range(n):
            acc = mp.iv.mpf(0)
            for p in range(i + 1):
                acc = acc + R_iv[i, p] * M_iv[p, j]
            RM[i, j] = acc
    # Compute P_iv = RM * R_iv^T (symmetric) and check ||P_iv - I||_F < 0.5
    frob_sq = mp.iv.mpf(0)
    for i in range(n):
        for j in range(i, n):
            acc = mp.iv.mpf(0)
            for p in range(j + 1):
                acc = acc + RM[i, p] * R_iv[j, p]
            diff = acc - mp.iv.mpf(1) if i == j else acc
            term = diff ** 2
            frob_sq = frob_sq + (term if i == j else mp.iv.mpf(2) * term)
    frob_ub = mp.sqrt(max(mp.mpf(0), mp.mpf(frob_sq.b)))
    if frob_ub < mp.mpf("0.5"):
        return True, mp.mpf(1) - frob_ub
    return False, mp.mpf(1) - frob_ub


def _verify_fixed_start_3d_example():
    """Verify the exact 3D fixed-start, fixed-observation tighter-lift example (Remark 3.5)."""
    A3 = np.array([[0.0, 1.0, 1.0], [1.0, 0.0, 0.0], [1.0, 0.0, 0.0]], dtype=np.float64)
    Q3 = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=np.float64)
    al3 = np.array([0.0], dtype=np.float64)
    be3 = np.array([1.0], dtype=np.float64)
    _, _, _, _, _, E_pc, _, _, _ = paige_chen_lift(A3, Q3, al3, be3)
    alpha_pc = float(norm(E_pc, 2))
    assert abs(alpha_pc - 1.0) < 1e-15

    A0_3 = np.kron(np.eye(2), A3)
    e1, e2, e3 = np.eye(3)
    phi1 = np.concatenate([e1, np.zeros(3)])
    w = (e2 + e3) / np.sqrt(2.0)
    phi2 = np.concatenate([0.5 * (e2 + w), 0.5 * (e2 - w)])
    assert abs(float(norm(phi1)) - 1.0) < 1e-15
    assert abs(float(norm(phi2)) - 1.0) < 1e-15
    assert abs(float(np.dot(phi1, phi2))) < 1e-15
    assert float(norm((phi1[:3] + phi1[3:]) - e1)) < 1e-15
    assert float(norm((phi2[:3] + phi2[3:]) - e2)) < 1e-15
    d3 = phi2 - A0_3 @ phi1
    Delta3 = np.outer(d3, phi1) + np.outer(phi1, d3)
    assert float(norm(Delta3 - Delta3.T, 2)) < 1e-15
    assert float(norm((A0_3 + Delta3) @ phi1 - phi2)) < 1e-15
    alpha_tight = float(norm(Delta3, 2))
    exact_tight = float(np.sqrt(2.0 - np.sqrt(2.0)))
    assert abs(alpha_tight - exact_tight) < 1e-15
    return {
        "alpha_pc": alpha_pc,
        "alpha_fixed_start_tight": alpha_tight,
        "exact_sqrt_2_minus_sqrt2": exact_tight,
    }


def paige_chen_lift(A, Q, al, be):
    """Compute Paige-Chen stacked lift (R, Gamma, K, U_+, U, E, T_k, Tbar, F)."""
    N, m = Q.shape
    k = m - 1
    Tk = np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    Tbar = np.zeros((m, k), dtype=np.float64)
    Tbar[:k, :k] = Tk
    Tbar[k, k - 1] = be[-1]
    R = np.triu(Q.T @ Q, 1)
    Gamma = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
    K = np.eye(m) - Gamma
    blocks = []
    cur = Q @ Gamma
    for _ in range(m):
        blocks.append(cur)
        cur = cur @ K
    U_plus = np.vstack(blocks)
    U = U_plus[:, :k]
    A0_U = np.vstack([A @ U[b * N : (b + 1) * N, :] for b in range(m)])
    E = A0_U - U_plus @ Tbar
    F = A @ Q[:, :k] - Q @ Tbar
    return R, Gamma, K, U_plus, U, E, Tk, Tbar, F


def sv_lower_bound(lam_distinct, al, be):
    """Exact Krylov singular-value floor, including s=1 outer enclosure."""
    lam = np.sort(np.unique(lam_distinct))
    k = len(al)
    Tk = np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    th = eigh(Tk)[0]
    Tbar = np.zeros((k + 1, k), dtype=np.float64)
    Tbar[:k, :k] = Tk
    Tbar[k, k - 1] = be[-1]
    Ibar = np.vstack([np.eye(k), np.zeros((1, k))])
    best = max(0.0, float(th[-1] - lam[-1]), float(lam[0] - th[0]))
    mu_out = 0.5 * (lam[0] + lam[-1])
    R_out = 0.5 * (lam[-1] - lam[0])
    best = max(best, float(svd(Tbar - mu_out * Ibar, compute_uv=False)[0]) - R_out)
    for i in range(len(lam) - 1):
        mu = 0.5 * (lam[i] + lam[i + 1])
        R = 0.5 * (lam[i + 1] - lam[i])
        if R > best:
            best = max(best, R - float(svd(Tbar - mu * Ibar, compute_uv=False)[-1]))
    return best


def ritz_lower_bound(lam_distinct, al, be):
    """Max prefix Ritz-distance lower bound."""
    lam = np.sort(np.unique(lam_distinct))
    k = len(al)
    best = 0.0
    for j in range(1, k + 1):
        Tj = np.diag(al[:j]) + np.diag(be[: j - 1], 1) + np.diag(be[: j - 1], -1)
        th, Y = eigh(Tj)
        dists = np.min(np.abs(th[:, None] - lam[None, :]), axis=1)
        zetas = be[j - 1] * np.abs(Y[-1, :])
        best = max(best, float(np.max(dists - zetas)))
    return best


def solve_fixed_Dopt_stiefel(A, Q, al, be, p_sch=10, maxiter=400):
    """Smooth Schatten-2p polar-retraction L-BFGS-B on Stiefel((m-1)N, m) at fixed D_opt.

    Requires C = (I_m - Q^T Q / m)^{1/2} strictly positive definite (ev_min(C^2) > 1e-12)
    and operates on the positive-residual domain H(W) != 0.
    Returns a feasible upper-bound candidate with SciPy optimizer diagnostics.
    """
    N, m = Q.shape
    k = m - 1
    R, Gamma, K, U_plus, U, E_pc, Tk, Tbar, F = paige_chen_lift(A, Q, al, be)
    alpha_pc = float(norm(E_pc, 2))

    Q_orth, _ = np.linalg.qr(np.column_stack([np.ones(m), np.eye(m, m - 1)]))
    if Q_orth[0, 0] < 0:
        Q_orth[:, 0] *= -1
    P_dark = Q_orth[:, 1:]
    U_tensor = U_plus.reshape(m, N, m)
    Phi_dark0 = np.einsum("ba,bnc->anc", P_dark, U_tensor).reshape((m - 1) * N, m)

    M_c = np.eye(m) - (Q.T @ Q) / m
    ev_c, V_c = eigh(0.5 * (M_c + M_c.T))
    assert float(ev_c[0]) > 1e-12, "C must be positive definite for W0 = Phi_dark0 C^{-1}"
    C_mat = (V_c * np.sqrt(ev_c)[None, :]) @ V_c.T
    C_inv = (V_c * (1.0 / np.sqrt(ev_c))[None, :]) @ V_c.T
    W0 = Phi_dark0 @ C_inv
    assert norm(W0.T @ W0 - np.eye(m), 2) < 1e-12

    A_dark = np.kron(np.eye(m - 1), A)
    E_bright = F / np.sqrt(m)
    C_k = C_mat[:, :k]
    CT = C_mat @ Tbar

    def obj_grad(x_flat):
        X = x_flat.reshape(W0.shape)
        U_s, s_s, Vt_s = svd(X, full_matrices=False)
        W_cur = U_s @ Vt_s
        Pd = W_cur @ C_mat
        Ed = A_dark @ Pd[:, :k] - Pd @ Tbar
        H = E_bright.T @ E_bright + Ed.T @ Ed
        H = 0.5 * (H + H.T)
        ev, V_g = eigh(H)
        ev = np.maximum(ev, 0.0)
        scale = float(np.max(ev)) + 1e-30
        ev_sc = ev / scale
        S_sum = float(np.sum(ev_sc**p_sch))
        val = np.sqrt(scale) * (S_sum ** (1.0 / (2.0 * p_sch)))
        dH = (
            0.5
            / np.sqrt(scale)
            * (S_sum ** (1.0 / (2.0 * p_sch) - 1.0))
            * ((V_g * (ev_sc ** (p_sch - 1))) @ V_g.T)
        )
        dEd = 2.0 * Ed @ dH
        dW = A_dark @ dEd @ C_k.T - dEd @ CT.T
        V_s = Vt_s.T
        M = U_s.T @ dW @ V_s
        skew_scaled = (M - M.T) / (s_s[:, None] + s_s[None, :])
        perp = dW - U_s @ (U_s.T @ dW)
        dX = U_s @ skew_scaled @ Vt_s + perp @ (V_s / s_s[None, :]) @ Vt_s
        return float(val), dX.ravel()

    res = minimize(
        obj_grad,
        W0.ravel(),
        method="L-BFGS-B",
        jac=True,
        options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-12},
    )
    U_f, _, Vt_f = svd(res.x.reshape(W0.shape), full_matrices=False)
    W_opt = U_f @ Vt_f

    Phi_new_dark = (P_dark @ (W_opt @ C_mat).reshape(m - 1, N * m)).reshape(m * N, m)
    Phi_new = np.kron(np.ones((m, 1)) / m, Q) + Phi_new_dark
    orth_err = float(norm(Phi_new.T @ Phi_new - np.eye(m), 2))
    obs_err = float(norm(sum(Phi_new[b * N : (b + 1) * N, :] for b in range(m)) - Q, 2))
    E_new = np.vstack([A @ Phi_new[b * N : (b + 1) * N, :k] for b in range(m)]) - Phi_new @ Tbar
    alpha_new = float(norm(E_new, 2))
    G_new = Phi_new[:, :k].T @ E_new
    sym_G_err = float(norm(G_new - G_new.T, 2))
    assert orth_err < 1e-13 and obs_err < 1e-13 and sym_G_err < 1e-12
    return {
        "alpha_pc": alpha_pc,
        "alpha_stiefel": alpha_new,
        "smoothed_obj": float(res.fun),
        "reduction_pct": (1.0 - alpha_new / alpha_pc) * 100.0,
        "orth_diag": orth_err,
        "obs_diag": obs_err,
        "sym_G_diag": sym_G_err,
        "p_sch": int(p_sch),
        "nit": int(res.nit),
        "nfev": int(res.nfev),
        "success": bool(res.success),
        "status": int(res.status),
        "message": str(res.message),
        "jac_linf": float(np.max(np.abs(res.jac))) if res.jac is not None else None,
    }


def _eigenspace_bases(A, lam_distinct, tol=1e-10):
    """Return orthonormal bases U_i of eigenspaces V_i of symmetric A matching lam_distinct."""
    evals, evecs = eigh(0.5 * (A + A.T))
    bases = []
    used = np.zeros(len(evals), dtype=bool)
    for lam in lam_distinct:
        idx = np.where(np.abs(evals - lam) <= tol * max(1.0, abs(float(lam))))[0]
        assert len(idx) >= 1, f"Eigenvalue {lam} not found in A"
        used[idx] = True
        bases.append(evecs[:, idx])
    assert bool(np.all(used)), "lam_distinct does not cover full spectrum of A"
    A_rec = sum(lam_distinct[i] * (bases[i] @ bases[i].T) for i in range(len(lam_distinct)))
    assert float(norm(A - A_rec, 2)) <= 1e-11 * max(1.0, float(norm(A, 2)))
    return bases


def _mp_certify_sdp(
    lam_distinct, A, Q, al, be, kappa, Zv, Yv, Fs_raw, dps=60, kappa_sq_exact=None
):
    """Independently certify dual lower bound sqrt(t_L) and primal upper bound sqrt(t_U)
    in high-precision mpmath.iv outward ball arithmetic from exact binary64 problem data.

    Both dual positivity (Z > 0 and C_i Z C_i^T - Y > 0 for all i) and exact primal
    feasibility/upper-bound dominance (W_rem = R_kappa - (1+eta)^{-1} sum_i F_i^T F_i > 0
    and t_U I_k - H_exact > 0) are verified via interval Cholesky in mpmath.iv.
    All exported binary64 values and 25-digit decimal strings are rounded outward and
    verified after JSON round-trip.
    """
    assert mp is not None, "mpmath is required for high-precision SDP certification"
    t0 = time.perf_counter()
    old_iv_dps = mp.iv.dps
    try:
        mp.iv.dps = dps
        with mp.workdps(dps):
            N, m = Q.shape
            k = m - 1
            s = len(lam_distinct)

            def to_mp(arr):
                arr = np.asarray(arr, dtype=np.float64)
                r, c = arr.shape
                M = mp.matrix(r, c)
                for i in range(r):
                    for j in range(c):
                        M[i, j] = mp.mpf(float(arr[i, j]))
                return M

            def to_iv_from_mp(M):
                r, c = M.rows, M.cols
                Iv = mp.iv.matrix(r, c)
                for i in range(r):
                    for j in range(c):
                        Iv[i, j] = mp.iv.mpf(M[i, j])
                return Iv

            def sym_mp(M):
                n = M.rows
                S = mp.matrix(n, n)
                half = mp.mpf("0.5")
                for i in range(n):
                    S[i, i] = M[i, i]
                    for j in range(i + 1, n):
                        val = half * (M[i, j] + M[j, i])
                        S[i, j] = val
                        S[j, i] = val
                return S

            def sym_iv(M):
                n = M.rows
                S = mp.iv.matrix(n, n)
                half = mp.iv.mpf("0.5")
                for i in range(n):
                    S[i, i] = M[i, i]
                    for j in range(i + 1, n):
                        val = half * (M[i, j] + M[j, i])
                        S[i, j] = val
                        S[j, i] = val
                return S

            def mp_tr(M):
                return mp.fsum(M[i, i] for i in range(M.rows))

            def iv_tr(M):
                acc = mp.iv.mpf(0)
                for i in range(M.rows):
                    acc = acc + M[i, i]
                return acc

            def iv_tr_prod(A_iv, B_iv):
                acc = mp.iv.mpf(0)
                for i in range(A_iv.rows):
                    for j in range(A_iv.cols):
                        a_ij = A_iv[i, j]
                        b_ji = B_iv[j, i]
                        if not (
                            (mp.mpf(a_ij.a) == 0 and mp.mpf(a_ij.b) == 0)
                            or (mp.mpf(b_ji.a) == 0 and mp.mpf(b_ji.b) == 0)
                        ):
                            acc = acc + a_ij * b_ji
                return acc

            def iv_frob(M):
                acc = mp.iv.mpf(0)
                for i in range(M.rows):
                    for j in range(M.cols):
                        acc = acc + (M[i, j] ** 2)
                acc_lo = max(mp.mpf(0), mp.mpf(acc.a))
                acc_hi = max(acc_lo, mp.mpf(acc.b))
                return mp.iv.sqrt(mp.iv.mpf([acc_lo, acc_hi]))

            def iv_c_z_ct(C_iv, Z_iv):
                """Sparse-aware exact interval evaluation of C_i Z C_i^T (C_i is tridiagonal)."""
                r_c, c_c = C_iv.rows, C_iv.cols
                nz_rows = []
                for i in range(r_c):
                    row_nz = []
                    for j in range(c_c):
                        v = C_iv[i, j]
                        if not (mp.mpf(v.a) == 0 and mp.mpf(v.b) == 0):
                            row_nz.append((j, v))
                    nz_rows.append(row_nz)
                CZ = mp.iv.matrix(r_c, c_c)
                for i in range(r_c):
                    rnz = nz_rows[i]
                    for j in range(c_c):
                        acc = mp.iv.mpf(0)
                        for p, c_ip in rnz:
                            acc = acc + c_ip * Z_iv[p, j]
                        CZ[i, j] = acc
                out = mp.iv.matrix(r_c, r_c)
                for i in range(r_c):
                    for j in range(i, r_c):
                        acc = mp.iv.mpf(0)
                        for q, c_jq in nz_rows[j]:
                            acc = acc + CZ[i, q] * c_jq
                        out[i, j] = acc
                        out[j, i] = acc
                return out

            def iv_f_c(F_iv, C_iv):
                """Sparse-aware exact interval evaluation of F_i C_i."""
                r_f, c_f = F_iv.rows, F_iv.cols
                c_c = C_iv.cols
                nz_cols = []
                for j in range(c_c):
                    col_nz = []
                    for p in range(c_f):
                        v = C_iv[p, j]
                        if not (mp.mpf(v.a) == 0 and mp.mpf(v.b) == 0):
                            col_nz.append((p, v))
                    nz_cols.append(col_nz)
                out = mp.iv.matrix(r_f, c_c)
                for i in range(r_f):
                    for j in range(c_c):
                        acc = mp.iv.mpf(0)
                        for p, c_pj in nz_cols[j]:
                            acc = acc + F_iv[i, p] * c_pj
                        out[i, j] = acc
                return out

            def iv_gram(M_iv):
                """Symmetric Gram matrix M^T M in interval arithmetic."""
                r_m, c_m = M_iv.rows, M_iv.cols
                G = mp.iv.matrix(c_m, c_m)
                for i in range(c_m):
                    for j in range(i, c_m):
                        acc = mp.iv.mpf(0)
                        if i == j:
                            for p in range(r_m):
                                acc = acc + (M_iv[p, i] ** 2)
                        else:
                            for p in range(r_m):
                                acc = acc + M_iv[p, i] * M_iv[p, j]
                        G[i, j] = acc
                        G[j, i] = acc
                return G

            # Build exact point and singleton-interval problem matrices from binary64 data
            Tbar = mp.zeros(m, k)
            for j in range(k):
                Tbar[j, j] = mp.mpf(float(al[j]))
            for j in range(k - 1):
                b = mp.mpf(float(be[j]))
                Tbar[j, j + 1] = b
                Tbar[j + 1, j] = b
            Tbar[k, k - 1] = mp.mpf(float(be[k - 1]))

            Ibar = mp.zeros(m, k)
            for j in range(k):
                Ibar[j, j] = mp.mpf(1)

            Cs = [mp.mpf(float(lam_distinct[i])) * Ibar - Tbar for i in range(s)]
            Cs_iv = [to_iv_from_mp(Ci) for Ci in Cs]
            Qm = to_mp(Q)
            Am = to_mp(A)
            Qm_iv = to_iv_from_mp(Qm)
            Am_iv = to_iv_from_mp(Am)
            Tbar_iv = to_iv_from_mp(Tbar)
            Fm = Am * Qm[:, :k] - Qm * Tbar
            Fm_iv = Am_iv * Qm_iv[:, :k] - Qm_iv * Tbar_iv

            if np.isinf(kappa):
                Rkap = mp.eye(m)
                H0 = mp.zeros(k, k)
                Rkap_iv = mp.iv.eye(m)
                H0_iv = mp.iv.zeros(k, k)
            else:
                if kappa_sq_exact is not None:
                    inv_kap2 = mp.mpf(1) / mp.mpf(kappa_sq_exact)
                    inv_kap2_iv = mp.iv.mpf(1) / mp.iv.mpf(kappa_sq_exact)
                else:
                    kap_mp = mp.mpf(float(kappa))
                    kap_iv = mp.iv.mpf(float(kappa))
                    inv_kap2 = mp.mpf(1) / (kap_mp * kap_mp)
                    inv_kap2_iv = mp.iv.mpf(1) / (kap_iv * kap_iv)
                Rkap = sym_mp(mp.eye(m) - inv_kap2 * (Qm.T * Qm))
                H0 = sym_mp(inv_kap2 * (Fm.T * Fm))
                Rkap_iv = sym_iv(mp.iv.eye(m) - inv_kap2_iv * iv_gram(Qm_iv))
                H0_iv = sym_iv(inv_kap2_iv * iv_gram(Fm_iv))

            # 1. Construct point dual witness (Zm, Ym) and verify via 50-digit mp.iv interval Cholesky
            Zm = sym_mp(to_mp(Zv))
            evZ, _ = mp.eigh(Zm)
            min_evZ = min(evZ)
            if min_evZ <= mp.mpf("1e-30"):
                shiftZ = (-min_evZ if min_evZ < 0 else mp.mpf(0)) + mp.mpf("1e-26")
                Zm = Zm + shiftZ * mp.eye(k)
            Zm = Zm / mp_tr(Zm)

            Ym = sym_mp(to_mp(Yv))
            min_slack = mp.mpf("inf")
            for i in range(s):
                S = sym_mp(Cs[i] * Zm * Cs[i].T - Ym)
                evS, _ = mp.eigh(S)
                if evS[0] < min_slack:
                    min_slack = evS[0]
            if min_slack <= mp.mpf("1e-28"):
                shiftY = (-min_slack if min_slack < 0 else mp.mpf(0)) + mp.mpf("1e-23")
                Ym = Ym - shiftY * mp.eye(m)

            Z_iv = to_iv_from_mp(Zm)
            Y_iv = to_iv_from_mp(Ym)
            ok_Z, _ = _iv_certify_spd(Z_iv, Zm)
            assert ok_Z, "Interval SPD certification failed for dual matrix Z"

            min_slack_cert = mp.mpf("inf")
            min_piv_dual_iv = mp.mpf("inf")
            for i in range(s):
                S_pt = sym_mp(Cs[i] * Zm * Cs[i].T - Ym)
                S_iv = sym_iv(iv_c_z_ct(Cs_iv[i], Z_iv) - Y_iv)
                ok_S, piv_lo = _iv_certify_spd(S_iv, S_pt)
                assert ok_S, f"Interval SPD certification failed for dual slack i={i}"
                if piv_lo < min_piv_dual_iv:
                    min_piv_dual_iv = piv_lo
                evS, _ = mp.eigh(S_pt)
                if evS[0] < min_slack_cert:
                    min_slack_cert = evS[0]

            trZ_iv = iv_tr(Z_iv)
            assert mp.mpf(trZ_iv.a) > 0, "tr(Z) interval not strictly positive"
            trZ_err_iv_ub = mp.mpf(abs(trZ_iv - mp.iv.mpf(1)).b)

            # Exact weak-duality ratio (holds for exact normalized Z / tr(Z) without tr(Z)==1 rounding gap)
            tL_iv = (iv_tr_prod(H0_iv, Z_iv) + iv_tr_prod(Rkap_iv, Y_iv)) / trZ_iv
            tL_lo = max(mp.mpf(0), mp.mpf(tL_iv.a))
            aL_lo = mp.mpf(0) if tL_lo <= 0 else mp.mpf(mp.iv.sqrt(mp.iv.mpf(tL_lo)).a)

            # 2. Construct point primal factors F_i and certify exact primal upper bound via mp.iv Cholesky
            Fms = [to_mp(Fi) for Fi in Fs_raw]
            Ssum = mp.zeros(m, m)
            for Fi in Fms:
                Ssum += Fi.T * Fi
            Ssum = sym_mp(Ssum)
            evS, VS = mp.eigh(Ssum)
            evR, VR = mp.eigh(Rkap)
            max_evS = max(evS)
            rkap_is_zero = all(
                mp.mpf(Rkap_iv[a, b].a) == 0 and mp.mpf(Rkap_iv[a, b].b) == 0
                for a in range(m)
                for b in range(m)
            )
            if rkap_is_zero:
                Fms_cert = [mp.zeros(m - 1, m) for _ in range(s)]
                delta_R_ub = mp.mpf(0)
                eta_pad = mp.mpf(0)
                H_exact_iv = H0_iv
            else:
                D_R = mp.zeros(m, m)
                D_Si = mp.zeros(m, m)
                for idx in range(m):
                    D_R[idx, idx] = mp.sqrt(max(evR[idx], mp.mpf(0)))
                    if max_evS > 0 and evS[idx] > mp.mpf("1e-25") * max_evS:
                        D_Si[idx, idx] = mp.mpf(1) / mp.sqrt(evS[idx])
                Pt = (VR * D_R * VR.T) * (VS * D_Si * VS.T)
                Fms_cert = [Fi * Pt.T for Fi in Fms]
                F_ivs = [to_iv_from_mp(Fi) for Fi in Fms_cert]

                S_iv = mp.iv.zeros(m, m)
                for F_i_iv in F_ivs:
                    S_iv = S_iv + iv_gram(F_i_iv)
                S_iv = sym_iv(S_iv)
                delta_R_ub = mp.mpf(iv_frob(sym_iv(S_iv - Rkap_iv)).b)

                rho_min = mp.mpf("0.5") * min(evR)
                assert rho_min > 0, "Expected strictly positive definite R_kappa when nonzero"
                ok_R, _ = _iv_certify_spd(sym_iv(Rkap_iv - mp.iv.mpf(rho_min) * mp.iv.eye(m)))
                assert ok_R, "Interval SPD certification failed for R_kappa lower eigenvalue bound"

                eta_pad = max(mp.mpf(8) * delta_R_ub / rho_min, mp.mpf("1e-42"))
                W_rem_iv = None
                for _ in range(40):
                    scale_iv = mp.iv.mpf(1) / (mp.iv.mpf(1) + mp.iv.mpf(eta_pad))
                    cand_W = sym_iv(Rkap_iv - scale_iv * S_iv)
                    ok_W, _ = _iv_certify_spd(cand_W)
                    if ok_W:
                        W_rem_iv = cand_W
                        break
                    eta_pad *= mp.mpf(4)
                assert W_rem_iv is not None, "Failed to certify primal remainder W_rem > 0"

                scale_iv = mp.iv.mpf(1) / (mp.iv.mpf(1) + mp.iv.mpf(eta_pad))
                H_exact_iv = H0_iv.copy()
                for i in range(s):
                    FC_iv = iv_f_c(F_ivs[i], Cs_iv[i])
                    H_exact_iv = H_exact_iv + scale_iv * iv_gram(FC_iv)
                # Exact remainder C_1^T W_rem C_1 absorbs W_rem >= 0 into X_1 so sum_i X_i == R_kappa identically
                C1T_W_C1 = mp.iv.zeros(k, k)
                WC1 = W_rem_iv * Cs_iv[0]
                for a in range(k):
                    for b in range(a, k):
                        acc = mp.iv.mpf(0)
                        for p in range(m):
                            c_pa = Cs_iv[0][p, a]
                            if not (mp.mpf(c_pa.a) == 0 and mp.mpf(c_pa.b) == 0):
                                acc = acc + c_pa * WC1[p, b]
                        C1T_W_C1[a, b] = acc
                        C1T_W_C1[b, a] = acc
                H_exact_iv = sym_iv(H_exact_iv + C1T_W_C1)

            # Point estimate of lambda_max(H_exact) then certify tU_cand * I_k - H_exact > 0 via interval Cholesky
            H_mid = mp.matrix(k, k)
            for a in range(k):
                for b in range(k):
                    H_mid[a, b] = mp.mpf("0.5") * (mp.mpf(H_exact_iv[a, b].a) + mp.mpf(H_exact_iv[a, b].b))
            H_mid = sym_mp(H_mid)
            evH, _ = mp.eigh(H_mid)
            tU_est = max(max(evH), mp.mpf(0))
            rel_step = mp.mpf("1e-34")
            abs_step = mp.mpf("1e-44")
            tU_hi = None
            for _ in range(60):
                tU_cand = tU_est * (mp.mpf(1) + rel_step) + abs_step
                ok_H, _ = _iv_certify_spd(sym_iv(mp.iv.mpf(tU_cand) * mp.iv.eye(k) - H_exact_iv))
                if ok_H:
                    tU_hi = tU_cand
                    break
                rel_step *= mp.mpf(10)
                abs_step *= mp.mpf(10)
            assert tU_hi is not None, "Interval Cholesky failed to certify primal upper bound t_U"
            aU_hi = mp.mpf(mp.iv.sqrt(mp.iv.mpf(tU_hi)).b)

            tL_f64 = _f64_down(tL_lo)
            tU_f64 = _f64_up(tU_hi)
            aL_f64 = _f64_down(aL_lo)
            aU_f64 = _f64_up(aU_hi)
            exact_outward_strings = {
                "t_L_lb": _dec_down(tL_lo, 25),
                "t_U_ub": _dec_up(tU_hi, 25),
                "alpha_L_lb": _dec_down(aL_lo, 25),
                "alpha_U_ub": _dec_up(aU_hi, 25),
            }

            return {
                "dps": int(dps),
                "kappa_sq_exact": kappa_sq_exact,
                "dt_mp_seconds": time.perf_counter() - t0,
                "t_L_cert": tL_f64,
                "t_U_cert": tU_f64,
                "alpha_L_cert": aL_f64,
                "alpha_U_cert": aU_f64,
                "alpha_L_mp_str": exact_outward_strings["alpha_L_lb"],
                "alpha_U_mp_str": exact_outward_strings["alpha_U_ub"],
                "exact_outward_strings": exact_outward_strings,
                "dual_min_slack_mp": float(min_slack_cert),
                "dual_min_pivot_iv_lb": float(min_piv_dual_iv),
                "dual_trZ_err_mp": float(trZ_err_iv_ub),
                "primal_sum_err_mp": float(delta_R_ub),
                "primal_eta_pad": float(eta_pad),
                "cholesky_verified": True,
                "interval_cholesky_verified": True,
                "outward_rounded_f64_verified": True,
            }
    finally:
        mp.iv.dps = old_iv_dps


def solve_certified_sdp(
    lam_distinct,
    A,
    Q,
    al,
    be,
    kappa,
    tau_mults=None,
    mp_dps=60,
    build_lift=True,
    kappa_sq_exact=None,
):
    """Solve the exact finite-dimensional global SDP (Theorem 3.1) via SVD-congruence
    preconditioned primal-dual CLARABEL (CVXPY), independently certify both dual lower
    bound sqrt(t_L) and primal upper bound sqrt(t_U) in 60-digit mpmath.iv outward
    ball arithmetic, and construct an explicit minimal-sheet lift Phi.
    """
    assert cp is not None, "cvxpy with CLARABEL is required for certified SDP brackets"
    t0 = time.perf_counter()
    N, m = Q.shape
    k = m - 1
    s = len(lam_distinct)
    Tk = np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    Tbar = np.zeros((m, k), dtype=np.float64)
    Tbar[:k, :k] = Tk
    Tbar[k, k - 1] = be[-1]
    Ibar = np.vstack([np.eye(k), np.zeros((1, k))])
    F = A @ Q[:, :k] - Q @ Tbar
    Cs = [lam_distinct[i] * Ibar - Tbar for i in range(s)]

    sv = sv_lower_bound(lam_distinct, al, be)
    L_scale = float(norm(A, 2) + norm(Tbar, 2))
    tau_base = sv if sv > 1e-10 * max(L_scale, 1.0) else 1e-2 * max(L_scale, 1.0)
    if tau_mults is None:
        tau_mults = (1.0,) if m <= 4 else (5.0, 20.0, 100.0, 500.0)

    if np.isinf(kappa):
        Rkap = np.eye(m)
        H0 = np.zeros((k, k))
    else:
        Rkap = np.eye(m) - (Q.T @ Q) / (kappa**2)
        Rkap = 0.5 * (Rkap + Rkap.T)
        H0 = (F.T @ F) / (kappa**2)
        H0 = 0.5 * (H0 + H0.T)

    svds = [svd(Ci, full_matrices=True) for Ci in Cs]
    evR, VR = eigh(Rkap)
    R_half = (VR * np.sqrt(np.maximum(evR, 0.0))[None, :]) @ VR.T

    best_L = -1.0
    best_U = np.inf
    best_dual = None
    best_prim = None
    clarabel_runs = []

    for tm in tau_mults:
        tau = tau_base * float(tm)
        Z = cp.Variable((k, k), symmetric=True)
        Yhat = cp.Variable((m, m), symmetric=True)
        cons = [Z >> 0, cp.trace(Z) == 1.0]
        Bs = []
        for i in range(s):
            Ui, sigi, Vti = svds[i]
            di = np.ones(m)
            di[:k] = np.minimum(1.0, tau / np.maximum(sigi, 1e-30))
            Bi = di[:, None] * Ui.T
            Bs.append(Bi)
            Mi = np.zeros((m, k))
            Mi[:k, :] = (sigi * di[:k] / tau)[:, None] * Vti
            cons.append(Mi @ Z @ Mi.T - Bi @ Yhat @ Bi.T >> 0)

        obj = cp.Maximize(cp.trace((H0 / (tau**2)) @ Z) + cp.trace(Rkap @ Yhat))
        prob = cp.Problem(obj, cons)
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", UserWarning)
                prob.solve(
                    solver=cp.CLARABEL,
                    tol_gap_abs=1e-12,
                    tol_gap_rel=1e-12,
                    tol_feas=1e-12,
                    max_iter=200,
                )
        except Exception as exc:
            clarabel_runs.append({"tau_mult": float(tm), "status": f"ERR:{type(exc).__name__}"})
            continue
        clarabel_runs.append({"tau_mult": float(tm), "status": str(prob.status)})
        if prob.status not in ("optimal", "optimal_inaccurate") or Z.value is None:
            continue

        Zv = 0.5 * (Z.value + Z.value.T)
        evz, Vz = eigh(Zv)
        Zv = (Vz * np.maximum(evz, 0.0)[None, :]) @ Vz.T
        Zv /= float(np.trace(Zv))
        Yv = 0.5 * (Yhat.value + Yhat.value.T) * (tau**2)

        Yfeas = Yv.copy()
        for i in range(s):
            S = Cs[i] @ Zv @ Cs[i].T - Yv
            S = 0.5 * (S + S.T)
            ev, V = eigh(S)
            if ev[0] < 0.0:
                Yfeas -= (V * np.maximum(-ev, 0.0)[None, :]) @ V.T
        min_slack = min(
            float(
                eigh(
                    0.5 * (Cs[i] @ Zv @ Cs[i].T - Yfeas + (Cs[i] @ Zv @ Cs[i].T - Yfeas).T)
                )[0][0]
            )
            for i in range(s)
        )
        tL = float(np.trace(H0 @ Zv) + np.trace(Rkap @ Yfeas))
        aL = float(np.sqrt(max(tL, 0.0)))
        if aL > best_L and min_slack >= -1e-13:
            best_L = aL
            best_dual = {"tau_mult": float(tm), "Z": Zv, "Y": Yfeas, "min_slack": min_slack, "aL": aL}

        if float(evR[-1]) <= 1e-14:
            Fs_feas = [np.zeros((m - 1, m), dtype=np.float64) for _ in range(s)]
            sum_err = float(norm(Rkap, 2))
            aU = float(np.sqrt(max(float(eigh(H0)[0][-1]), 0.0)))
            if aU < best_U:
                best_U = aU
                best_prim = {"tau_mult": float(tm), "Fs": Fs_feas, "sum_err": sum_err, "aU": aU}
        else:
            Fs_raw = []
            for i in range(s):
                Xh = cons[2 + i].dual_value
                Xh = 0.5 * (Xh + Xh.T)
                ev, V = eigh(Xh)
                ev_tr = np.maximum(ev[1:], 0.0)
                Fi = (np.sqrt(ev_tr)[:, None] * V[:, 1:].T) @ Bs[i]
                Fs_raw.append(Fi)
            S_tr = sum(Fi.T @ Fi for Fi in Fs_raw)
            evSt, VSt = eigh(0.5 * (S_tr + S_tr.T))
            max_evSt = float(evSt[-1]) if len(evSt) else 0.0
            if max_evSt > 0.0:
                inv_sqrt = np.where(
                    evSt > 1e-12 * max_evSt, 1.0 / np.sqrt(np.maximum(evSt, 1e-30)), 0.0
                )
                Pt = R_half @ ((VSt * inv_sqrt[None, :]) @ VSt.T)
                Fs_feas = [Fi @ Pt.T for Fi in Fs_raw]
                sum_err = float(norm(sum(Fi.T @ Fi for Fi in Fs_feas) - Rkap, 2))
                H_fin = H0 + sum((Fi @ Cs[i]).T @ (Fi @ Cs[i]) for i, Fi in enumerate(Fs_feas))
                H_fin = 0.5 * (H_fin + H_fin.T)
                aU = float(np.sqrt(max(float(eigh(H_fin)[0][-1]), 0.0)))
                if aU < best_U and sum_err < 1e-11:
                    best_U = aU
                    best_prim = {"tau_mult": float(tm), "Fs": Fs_feas, "sum_err": sum_err, "aU": aU}

    assert best_dual is not None and best_prim is not None, "SDP solve failed to produce feasible pair"

    mp_cert = None
    if mp_dps and mp is not None:
        mp_cert = _mp_certify_sdp(
            lam_distinct,
            A,
            Q,
            al,
            be,
            kappa,
            best_dual["Z"],
            best_dual["Y"],
            best_prim["Fs"],
            dps=mp_dps,
            kappa_sq_exact=kappa_sq_exact,
        )
        alpha_L = mp_cert["alpha_L_cert"]
        alpha_U = mp_cert["alpha_U_cert"]
        assert alpha_L <= alpha_U * (1.0 + 1e-14)
        assert mp_cert["primal_sum_err_mp"] < 1e-30
        assert mp_cert["dual_min_slack_mp"] > 0.0
        assert mp_cert["interval_cholesky_verified"]
        assert mp_cert["outward_rounded_f64_verified"]
    else:
        alpha_L = best_dual["aL"]
        alpha_U = best_prim["aU"]

    lift_diag = None
    if build_lift:
        bases = _eigenspace_bases(A, lam_distinct)
        Fs = best_prim["Fs"]
        if np.isinf(kappa):
            Phi_blocks = np.zeros((k, N, m), dtype=np.float64)
            for i in range(s):
                u_i = bases[i][:, 0]
                Phi_blocks += np.einsum("am,n->anm", Fs[i], u_i)
            Phi = Phi_blocks.reshape(k * N, m)
            orth_err = float(norm(Phi.T @ Phi - np.eye(m), 2))
            E = np.vstack([A @ Phi[b * N : (b + 1) * N, :k] for b in range(k)]) - Phi @ Tbar
            alpha_lift = float(norm(E, 2))
            G = Phi[:, :k].T @ E
            sym_err = float(norm(G - G.T, 2))
            assert orth_err < 1e-12 and sym_err < 1e-11
            lift_diag = {
                "copies": int(k),
                "alpha_lift": alpha_lift,
                "orth_diag": orth_err,
                "obs_diag": 0.0,
                "sym_G_diag": sym_err,
            }
        else:
            Q_orth, _ = np.linalg.qr(np.column_stack([np.ones(m), np.eye(m, m - 1)]))
            if Q_orth[0, 0] < 0:
                Q_orth[:, 0] *= -1
            P_dark = Q_orth[:, 1:]
            Phi_dark_blocks = np.zeros((m - 1, N, m), dtype=np.float64)
            for i in range(s):
                u_i = bases[i][:, 0]
                Phi_dark_blocks += np.einsum("am,n->anm", Fs[i], u_i)
            Phi_dark_full = np.einsum("ba,anc->bnc", P_dark, Phi_dark_blocks).reshape(m * N, m)
            Phi = np.kron(np.ones((m, 1)) / (kappa * np.sqrt(m)), Q) + Phi_dark_full
            orth_err = float(norm(Phi.T @ Phi - np.eye(m), 2))
            obs_mat = (kappa / np.sqrt(m)) * sum(Phi[b * N : (b + 1) * N, :] for b in range(m))
            obs_err = float(norm(obs_mat - Q, 2))
            E = np.vstack([A @ Phi[b * N : (b + 1) * N, :k] for b in range(m)]) - Phi @ Tbar
            alpha_lift = float(norm(E, 2))
            G = Phi[:, :k].T @ E
            sym_err = float(norm(G - G.T, 2))
            assert orth_err < 1e-12 and obs_err < 1e-12 and sym_err < 1e-11
            shift_diag_lift = None
            shift_diag_pc = None
            if abs(kappa - np.sqrt(m)) < 1e-10:
                _, _, K_mat, U_pc, _, _, _, _, _ = paige_chen_lift(A, Q, al, be)

                def _apply_shift(Phi_mat):
                    S_Phi = np.zeros_like(Phi_mat)
                    S_Phi[: (m - 1) * N, :] = Phi_mat[N:, :]
                    return S_Phi

                shift_diag_pc = float(norm(_apply_shift(U_pc) - U_pc @ K_mat, 2))
                shift_diag_lift = float(norm(_apply_shift(Phi) - Phi @ K_mat, 2))
                assert shift_diag_pc < 1e-13
            lift_diag = {
                "copies": int(m),
                "alpha_lift": alpha_lift,
                "orth_diag": orth_err,
                "obs_diag": obs_err,
                "sym_G_diag": sym_err,
                "shift_err_pc": shift_diag_pc,
                "shift_err_lift": shift_diag_lift,
            }

    evz_top = np.sort(eigh(best_dual["Z"])[0])[::-1]
    cert_hashes = {
        "Z_sha256": hashlib.sha256(
            np.ascontiguousarray(best_dual["Z"], dtype=np.float64).tobytes()
        ).hexdigest(),
        "Y_sha256": hashlib.sha256(
            np.ascontiguousarray(best_dual["Y"], dtype=np.float64).tobytes()
        ).hexdigest(),
        "Fs_sha256": hashlib.sha256(
            b"".join(np.ascontiguousarray(Fi, dtype=np.float64).tobytes() for Fi in best_prim["Fs"])
        ).hexdigest(),
    }
    return {
        "t_L": mp_cert["t_L_cert"] if mp_cert is not None else float(alpha_L**2),
        "t_U": mp_cert["t_U_cert"] if mp_cert is not None else float(alpha_U**2),
        "alpha_L": float(alpha_L),
        "alpha_U": float(alpha_U),
        "gap_rel": float((alpha_U - alpha_L) / max(alpha_U, 1e-30)),
        "dual_tau_mult": best_dual["tau_mult"],
        "primal_tau_mult": best_prim["tau_mult"],
        "primal_sum_err_f64": best_prim["sum_err"],
        "dual_min_slack_f64": best_dual["min_slack"],
        "z_top5": [float(x) for x in evz_top[:5]],
        "cert_hashes": cert_hashes,
        "clarabel_runs": clarabel_runs,
        "mp_cert": mp_cert,
        "lift": lift_diag,
        "elapsed_seconds": time.perf_counter() - t0,
    }


def verify_stiefel_fast():
    """Fast verification (~2 s): 2x2 analytic dual, 3D fixed-start lift, 3x3 zero-F witness, and Stiefel L-BFGS-B."""
    # 1. Closed-form 2x2 analytic primal + dual check
    M1 = np.array([[0.0, 0.0], [0.0, 1.0]])
    M2 = np.array([[1.0, -1.0], [-1.0, 1.0]])
    ev_d, V_d = eigh(M1 - M2)
    ell_m = float(ev_d[0])
    P_m = np.outer(V_d[:, 0], V_d[:, 0])
    Y_an = M2 + ell_m * P_m
    assert float(eigh(M1 - Y_an)[0][0]) > -1e-15 and float(eigh(M2 - Y_an)[0][0]) > -1e-15
    for kap in [1.0, np.sqrt(2.0), 2.0, 5.0, np.inf]:
        h = 0.0 if np.isinf(kap) else 1.0 / (kap**2)
        exact = float(np.sqrt(h + (1.0 - h) * (3.0 - np.sqrt(5.0)) / 2.0))
        dual_val = float(np.sqrt(h + (1.0 - h) * float(np.trace(Y_an))))
        assert abs(dual_val - exact) < 1e-14

    # 1b. Exact 3D fixed-start, fixed-observation tighter-lift witness (Remark 3.5)
    fixed3d = _verify_fixed_start_3d_example()

    # 2. Exact 3x3 zero-F witness (Remark 4.2)
    lam3 = np.array([-0.5, 2.0, 3.0], dtype=np.float64)
    A3 = np.diag(lam3)
    q1 = np.array([np.sqrt(32.0 / 35.0), 0.0, np.sqrt(3.0 / 35.0)], dtype=np.float64)
    q2 = A3 @ q1
    Q3 = np.column_stack([q1, q2])
    F3 = A3 @ Q3[:, :1] - Q3 @ np.array([[0.0], [1.0]])
    assert abs(float(norm(q1)) - 1.0) < 1e-15 and abs(float(norm(q2)) - 1.0) < 1e-15
    assert float(norm(F3, 2)) < 1e-15
    assert abs(float(norm(Q3, 2)) - np.sqrt(6.0 / 5.0)) < 1e-14

    # 3. Direct Stiefel L-BFGS-B candidates on preserved N=6, k=10 and 24-step benchmarks
    A6, lam6, Q6, al6, be6, _ = load_n6_k10_benchmark_with_meta()
    st6 = solve_fixed_Dopt_stiefel(A6, Q6, al6, be6, p_sch=10, maxiter=400)
    assert st6["alpha_stiefel"] < st6["alpha_pc"]

    # Also verify a live newly generated N=6, k=10 binary32 trajectory obeys strict improvement
    Q6_live, al6_live, be6_live = run_f32_lanczos(A6, k=10, seed=2026)
    st6_live = solve_fixed_Dopt_stiefel(A6, Q6_live, al6_live, be6_live, p_sch=10, maxiter=400)
    assert st6_live["alpha_stiefel"] < st6_live["alpha_pc"]

    A24, lam24, Q24, al24, be24, _ = load_24step_benchmark_with_meta()
    st24 = solve_fixed_Dopt_stiefel(A24, Q24, al24, be24, p_sch=10, maxiter=400)
    assert st24["alpha_stiefel"] < st24["alpha_pc"]
    return {
        "fixed_start_3d": fixed3d,
        "N6_k10": st6,
        "N6_k10_live": st6_live,
        "benchmark_24step": st24,
    }


def verify_stiefel_tighter_lifts():
    """Full verification: 2x2 global optimality, 3D fixed-start lift, 3x3 witness, Stiefel L-BFGS-B, and 50-digit interval SDP."""
    print("Verifying 2x2 global optimality, 3D fixed-start witness, 3x3 witness, Stiefel candidates, and certified interval primal-dual SDP...")
    out = {
        "closed_form_2x2": {},
        "fixed_start_3d": _verify_fixed_start_3d_example(),
        "witness_r2_3x3": {},
        "benchmarks": [],
    }

    # 1. Closed-form N=2, k=1 verification across kappa >= 1
    theta = 0.5 * np.arctan(2.0)
    A2 = np.diag([0.0, 1.0])
    Q2 = np.eye(2)
    al2 = np.array([0.0])
    be2 = np.array([1.0])
    M1 = np.array([[0.0, 0.0], [0.0, 1.0]])
    M2 = np.array([[1.0, -1.0], [-1.0, 1.0]])
    ev_d, V_d = eigh(M1 - M2)
    ell_m, ell_p = float(ev_d[0]), float(ev_d[1])
    P_m = np.outer(V_d[:, 0], V_d[:, 0])
    Y_an = M2 + ell_m * P_m
    assert float(eigh(M1 - Y_an)[0][0]) > -1e-15 and float(eigh(M2 - Y_an)[0][0]) > -1e-15
    grid_2x2 = []
    for kap, kap_sq in [(1.0, 1), (np.sqrt(2.0), 2), (2.0, 4), (5.0, 25), (np.inf, None)]:
        h = 0.0 if np.isinf(kap) else 1.0 / float(kap_sq)
        exact = float(np.sqrt(h + (1.0 - h) * (3.0 - np.sqrt(5.0)) / 2.0))
        dual_val = float(np.sqrt(h + (1.0 - h) * float(np.trace(Y_an))))
        assert abs(dual_val - exact) < 1e-14
        cert = solve_certified_sdp(
            np.array([0.0, 1.0]),
            A2,
            Q2,
            al2,
            be2,
            kap,
            tau_mults=(1.0,),
            mp_dps=60,
            kappa_sq_exact=kap_sq,
        )
        assert cert["alpha_L"] <= exact * (1.0 + 1e-10) and cert["alpha_U"] >= exact * (1.0 - 1e-10)
        assert abs(cert["alpha_U"] - exact) < 1e-9 and abs(cert["alpha_L"] - exact) < 1e-9
        grid_2x2.append({
            "kappa": "inf" if np.isinf(kap) else float(kap),
            "exact": exact,
            "alpha_L": cert["alpha_L"],
            "alpha_U": cert["alpha_U"],
            "lift_copies": cert["lift"]["copies"],
            "lift_alpha": cert["lift"]["alpha_lift"],
        })
    out["closed_form_2x2"] = {
        "theta": float(theta),
        "ell_minus": ell_m,
        "ell_plus": ell_p,
        "exact_alpha_sqrt2": float(np.sqrt((5.0 - np.sqrt(5.0)) / 4.0)),
        "exact_alpha_tri": float((np.sqrt(5.0) - 1.0) / 2.0),
        "kappa_grid": grid_2x2,
    }

    # 2. Exact 3x3 witness with F=0 and alpha_tri=0 yet alpha(kappa) >= Omega(1/kappa^2)
    lam3 = np.array([-0.5, 2.0, 3.0], dtype=np.float64)
    A3 = np.diag(lam3)
    q1 = np.array([np.sqrt(32.0 / 35.0), 0.0, np.sqrt(3.0 / 35.0)], dtype=np.float64)
    q2 = A3 @ q1
    Q3 = np.column_stack([q1, q2])
    al3 = np.array([0.0])
    be3 = np.array([1.0])
    F3 = A3 @ Q3[:, :1] - Q3 @ np.array([[0.0], [1.0]])
    assert abs(float(norm(q1)) - 1.0) < 1e-15 and abs(float(norm(q2)) - 1.0) < 1e-15
    assert float(norm(F3, 2)) < 1e-15
    assert abs(float(norm(Q3, 2)) - np.sqrt(6.0 / 5.0)) < 1e-14
    u1_3 = np.array([np.sqrt(4.0 / 5.0), np.sqrt(1.0 / 5.0), 0.0])
    u2_3 = A3 @ u1_3
    assert (
        abs(float(norm(u1_3)) - 1.0) < 1e-15
        and abs(float(norm(u2_3)) - 1.0) < 1e-15
        and abs(float(np.dot(u1_3, u2_3))) < 1e-15
    )
    r2_grid = []
    for kap, kap_sq in [(2.0, 4), (5.0, 25), (10.0, 100), (np.inf, None)]:
        c3 = solve_certified_sdp(
            lam3, A3, Q3, al3, be3, kap, tau_mults=(1.0,), mp_dps=60, kappa_sq_exact=kap_sq
        )
        lb_an = 0.0 if np.isinf(kap) else float((np.sqrt(25.0 + 24.0 / (5.0 * kap**2)) - 5.0) / 4.0)
        assert c3["alpha_L"] >= lb_an * (1.0 - 1e-12)
        if np.isinf(kap):
            assert c3["alpha_U"] < 1e-6
        r2_grid.append({
            "kappa": "inf" if np.isinf(kap) else float(kap),
            "analytic_lb": lb_an,
            "alpha_L": c3["alpha_L"],
            "alpha_U": c3["alpha_U"],
        })
    out["witness_r2_3x3"] = {
        "norm_F": float(norm(F3, 2)),
        "norm_Q": float(norm(Q3, 2)),
        "q1_dot_q2": float(np.dot(q1, q2)),
        "kappa_grid": r2_grid,
    }

    # 3. Binary32 benchmarks loaded strictly from ./data/ for cross-BLAS reproducibility
    A6, lam6, Q6, al6, be6, meta6 = load_n6_k10_benchmark_with_meta()
    out["benchmark_n6_k10_provenance"] = meta6

    A24, lam24, Q24, al24, be24, meta24 = load_24step_benchmark_with_meta()
    out["benchmark_24step_provenance"] = meta24

    # Live sanity check on N=6, k=10
    Q6_live, al6_live, be6_live = run_f32_lanczos(A6, k=10, seed=2026)
    st6_live = solve_fixed_Dopt_stiefel(A6, Q6_live, al6_live, be6_live, p_sch=10, maxiter=400)
    assert st6_live["alpha_stiefel"] < st6_live["alpha_pc"]
    out["live_n6_k10_check"] = {
        "alpha_pc": st6_live["alpha_pc"],
        "alpha_stiefel": st6_live["alpha_stiefel"],
        "orth_diag": st6_live["orth_diag"],
        "obs_diag": st6_live["obs_diag"],
    }

    configs = [
        ("N=6, k=10", 2026, lam6, A6, Q6, al6, be6, float(np.sqrt(11.0)), 11, (2.0, 5.0, 20.0, 100.0, 500.0)),
        ("24-step", 20261116, lam24, A24, Q24, al24, be24, 5.0, 25, (10.0, 30.0, 300.0, 1000.0)),
    ]
    for label, seed, lam, A, Q, al, be, kap, kap_sq, tms in configs:
        sv = sv_lower_bound(lam, al, be)
        rz = ritz_lower_bound(lam, al, be)
        st = solve_fixed_Dopt_stiefel(A, Q, al, be, p_sch=10, maxiter=400)
        sdp_kap = solve_certified_sdp(
            lam, A, Q, al, be, kap, tau_mults=tms, mp_dps=60, build_lift=True, kappa_sq_exact=kap_sq
        )
        sdp_tri = solve_certified_sdp(
            lam, A, Q, al, be, np.inf, tau_mults=tms, mp_dps=60, build_lift=True, kappa_sq_exact=None
        )
        assert sdp_tri["alpha_L"] > sv, f"Expected certified alpha_tri > alpha_sv on {label}"
        assert sdp_kap["alpha_L"] > sdp_tri["alpha_U"], f"Expected certified sqrt(t_kap) > alpha_tri on {label}"

        lift_kap = sdp_kap["lift"]
        out["benchmarks"].append({
            "label": label,
            "seed": seed,
            "kappa": kap,
            "kappa_sq_exact": kap_sq,
            "alpha_pc": st["alpha_pc"],
            "alpha_ritz": rz,
            "alpha_sv": sv,
            "stiefel_lbfgs": st,
            "sdp_kappa": sdp_kap,
            "sdp_tri": sdp_tri,
            "alpha_stiefel_lbfgs": st["alpha_stiefel"],
            "alpha_lift_kappa": lift_kap["alpha_lift"],
            "alpha_sdp_kappa_L": sdp_kap["alpha_L"],
            "alpha_sdp_kappa_U": sdp_kap["alpha_U"],
            "alpha_sdp_tri_L": sdp_tri["alpha_L"],
            "alpha_sdp_tri_U": sdp_tri["alpha_U"],
            "reduction_pct_lbfgs": st["reduction_pct"],
            "reduction_pct_sdp_lift": (1.0 - lift_kap["alpha_lift"] / st["alpha_pc"]) * 100.0,
            "ratio_pc_to_sv": st["alpha_pc"] / sv,
            "ratio_lbfgs_to_sv": st["alpha_stiefel"] / sv,
            "ratio_sdp_kappa_L_to_sv": sdp_kap["alpha_L"] / sv,
            "ratio_sdp_kappa_U_to_sv": sdp_kap["alpha_U"] / sv,
            "ratio_sdp_tri_L_to_sv": sdp_tri["alpha_L"] / sv,
            "ratio_sdp_tri_U_to_sv": sdp_tri["alpha_U"] / sv,
            "obs_penalty_pct_L": (sdp_kap["alpha_L"] / sdp_tri["alpha_U"] - 1.0) * 100.0,
            "obs_penalty_pct_U": (sdp_kap["alpha_U"] / sdp_tri["alpha_L"] - 1.0) * 100.0,
        })
    return out


def main():
    t0 = time.perf_counter()
    if "--fast" in sys.argv:
        verify_stiefel_fast()
        print(f"FAST STIEFEL CHECKS PASSED in {time.perf_counter() - t0:.2f}s!")
        return

    try:
        import clarabel as _clarabel
        clarabel_ver = getattr(_clarabel, "__version__", "unknown")
    except ImportError:
        clarabel_ver = None

    results = {
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "cvxpy": cp.__version__ if cp is not None else None,
            "clarabel": clarabel_ver,
            "mpmath": mp.__version__ if mp is not None else None,
            "blas_backend": _detect_blas_backend(),
            "thread_env": {
                k_env: os.environ.get(k_env)
                for k_env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS")
            },
        },
        "verification": verify_stiefel_tighter_lifts(),
    }
    results["elapsed_seconds"] = time.perf_counter() - t0
    out_path = HERE / "stiefel_tighter_lifts_verification.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ALL STIEFEL/SDP CHECKS PASSED in {results['elapsed_seconds']:.2f}s -> {out_path.name}")


if __name__ == "__main__":
    main()
