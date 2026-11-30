"""Self-contained verification and reproducibility script for:
  "Stiefel Parametrization, Exact Semidefinite Characterization, and Certified
   Tighter Lifted Backward-Error Realizations" (A. V. Knyazev).

Reads the preserved 24-step binary32 benchmark trajectory from ./data/ and verifies:
  - Theorem 2.1 & Proposition 2.2: finite-sheet Stiefel parametrization at
    fixed D_opt and closed-form 2x2 realization beating Paige-Chen's lift
  - Theorem 3.1, Corollary 3.2, Proposition 3.3, and Proposition 3.4: exact
    finite-dimensional SDP, zero-gap m-sheet attainment, shift rigidity of
    Paige-Chen's frame, and explicit weak-duality certification
  - Theorem 4.1 & Remark 4.2: large-kappa convergence rates and sharp 3x3
    zero-residual witness
  - Section 5 (Table 1): Schatten-20 Stiefel L-BFGS-B candidates and SVD-congruence
    preconditioned CLARABEL primal-dual SDP brackets independently certified in
    40-digit mpmath arithmetic on N=6, k=10 and the 24-step benchmark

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


def load_24step_benchmark_with_meta():
    """Load the exact recorded 24-step binary32 benchmark from ./data/ with provenance."""
    npz_path = DATA_DIR / "lanczos_recorded_run.npz"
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


def _mp_certify_sdp(lam_distinct, A, Q, al, be, kappa, Zv, Yv, Fs_raw, dps=40):
    """Independently certify dual lower bound sqrt(t_L) and primal upper bound sqrt(t_U)
    in high-precision mpmath arithmetic from exact binary64 problem data.
    Dual positivity (Z > 0 and C_i Z C_i^T - Y > 0 for all i) is verified via mpmath.cholesky.
    """
    assert mp is not None, "mpmath is required for high-precision SDP certification"
    t0 = time.perf_counter()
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

        def mp_tr(M):
            return mp.fsum(M[i, i] for i in range(M.rows))

        def mp_frob(M):
            return mp.sqrt(mp.fsum(M[i, j] ** 2 for i in range(M.rows) for j in range(M.cols)))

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
        Qm = to_mp(Q)
        Am = to_mp(A)
        Fm = Am * Qm[:, :k] - Qm * Tbar

        if np.isinf(kappa):
            Rkap = mp.eye(m)
            H0 = mp.zeros(k, k)
        else:
            kap_mp = mp.mpf(float(kappa))
            inv_kap2 = mp.mpf(1) / (kap_mp * kap_mp)
            Rkap = sym_mp(mp.eye(m) - inv_kap2 * (Qm.T * Qm))
            H0 = sym_mp(inv_kap2 * (Fm.T * Fm))

        # 1. Certify Dual (Z > 0, tr(Z) == 1, C_i Z C_i^T - Y > 0 via Cholesky)
        Zm = sym_mp(to_mp(Zv))
        evZ, _ = mp.eigh(Zm)
        min_evZ = min(evZ)
        if min_evZ <= mp.mpf("1e-30"):
            shiftZ = (-min_evZ if min_evZ < 0 else mp.mpf(0)) + mp.mpf("1e-26")
            Zm = Zm + shiftZ * mp.eye(k)
        Zm = Zm / mp_tr(Zm)
        _ = mp.cholesky(Zm)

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
        min_slack_cert = mp.mpf("inf")
        for i in range(s):
            S = sym_mp(Cs[i] * Zm * Cs[i].T - Ym)
            _ = mp.cholesky(S)
            evS, _ = mp.eigh(S)
            if evS[0] < min_slack_cert:
                min_slack_cert = evS[0]
        trZ_err = abs(mp_tr(Zm) - mp.mpf(1))

        tL_mp = mp_tr(H0 * Zm) + mp_tr(Rkap * Ym)
        aL_mp = mp.sqrt(max(tL_mp, mp.mpf(0)))
        aL_f64 = float(aL_mp)
        if mp.mpf(aL_f64) > aL_mp and aL_f64 > 0.0:
            aL_f64 = math.nextafter(aL_f64, 0.0)

        # 2. Certify Primal (rank <= m-1 factors F_i normalized to sum_i F_i^T F_i = Rkap)
        Fms = [to_mp(Fi) for Fi in Fs_raw]
        Ssum = mp.zeros(m, m)
        for Fi in Fms:
            Ssum += Fi.T * Fi
        Ssum = sym_mp(Ssum)
        evS, VS = mp.eigh(Ssum)
        evR, VR = mp.eigh(Rkap)
        max_evS = max(evS)
        if max(evR) <= mp.mpf("1e-35"):
            Fms_cert = [mp.zeros(m - 1, m) for _ in range(s)]
        else:
            D_R = mp.zeros(m, m)
            D_Si = mp.zeros(m, m)
            for idx in range(m):
                D_R[idx, idx] = mp.sqrt(max(evR[idx], mp.mpf(0)))
                if max_evS > 0 and evS[idx] > mp.mpf("1e-25") * max_evS:
                    D_Si[idx, idx] = mp.mpf(1) / mp.sqrt(evS[idx])
            Pt = (VR * D_R * VR.T) * (VS * D_Si * VS.T)
            Fms_cert = [Fi * Pt.T for Fi in Fms]

        Scheck = mp.zeros(m, m)
        Hfin = H0.copy()
        for i in range(s):
            Fi = Fms_cert[i]
            Scheck += Fi.T * Fi
            Ai = Fi * Cs[i]
            Hfin += Ai.T * Ai
        sum_err_mp = mp_frob(Scheck - Rkap)
        Hfin = sym_mp(Hfin)
        evH, _ = mp.eigh(Hfin)
        tU_mp = max(evH)
        aU_mp = mp.sqrt(max(tU_mp, mp.mpf(0)))
        aU_f64 = float(aU_mp)
        if mp.mpf(aU_f64) < aU_mp:
            aU_f64 = math.nextafter(aU_f64, math.inf)

        tL_f64 = float(max(tL_mp, mp.mpf(0)))
        if mp.mpf(tL_f64) > tL_mp and tL_f64 > 0.0:
            tL_f64 = math.nextafter(tL_f64, 0.0)
        tU_f64 = float(max(tU_mp, mp.mpf(0)))
        if mp.mpf(tU_f64) < tU_mp:
            tU_f64 = math.nextafter(tU_f64, math.inf)

        return {
            "dps": int(dps),
            "dt_mp_seconds": time.perf_counter() - t0,
            "t_L_cert": tL_f64,
            "t_U_cert": tU_f64,
            "alpha_L_cert": aL_f64,
            "alpha_U_cert": aU_f64,
            "alpha_L_mp_str": mp.nstr(aL_mp, 16),
            "alpha_U_mp_str": mp.nstr(aU_mp, 16),
            "dual_min_slack_mp": float(min_slack_cert),
            "dual_trZ_err_mp": float(trZ_err),
            "primal_sum_err_mp": float(sum_err_mp),
            "cholesky_verified": True,
        }


def solve_certified_sdp(
    lam_distinct, A, Q, al, be, kappa, tau_mults=None, mp_dps=40, build_lift=True
):
    """Solve the exact finite-dimensional global SDP (Theorem 3.1) via SVD-congruence
    preconditioned primal-dual CLARABEL (CVXPY), independently certify both dual lower
    bound sqrt(t_L) and primal upper bound sqrt(t_U) in high-precision mpmath arithmetic,
    and construct an explicit minimal-sheet lift Phi.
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
        )
        alpha_L = mp_cert["alpha_L_cert"]
        alpha_U = mp_cert["alpha_U_cert"]
        assert alpha_L <= alpha_U * (1.0 + 1e-14)
        assert mp_cert["primal_sum_err_mp"] < 1e-30
        assert mp_cert["dual_min_slack_mp"] > 0.0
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
    """Fast verification (~2 s): 2x2 analytic dual, 3x3 zero-F witness, and Stiefel L-BFGS-B."""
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

    # 3. Direct Stiefel L-BFGS-B candidates on N=6, k=10 and 24-step benchmark
    lam6 = np.array([1.0, 2.0, 3.0, 5.0, 10.0, 20.0], dtype=np.float64)
    A6 = np.diag(lam6)
    Q6, al6, be6 = run_f32_lanczos(A6, k=10, seed=2026)
    st6 = solve_fixed_Dopt_stiefel(A6, Q6, al6, be6, p_sch=10, maxiter=400)
    assert st6["alpha_stiefel"] < st6["alpha_pc"]

    A24, lam24, Q24, al24, be24, _ = load_24step_benchmark_with_meta()
    st24 = solve_fixed_Dopt_stiefel(A24, Q24, al24, be24, p_sch=10, maxiter=400)
    assert st24["alpha_stiefel"] < st24["alpha_pc"]
    return {"N6_k10": st6, "benchmark_24step": st24}


def verify_stiefel_tighter_lifts():
    """Full verification: 2x2 global optimality, 3x3 witness, Stiefel L-BFGS-B, and 40-digit SDP."""
    print("Verifying 2x2 global optimality, 3x3 witness, Stiefel candidates, and certified primal-dual SDP...")
    out = {"closed_form_2x2": {}, "witness_r2_3x3": {}, "benchmarks": []}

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
    for kap in [1.0, np.sqrt(2.0), 2.0, 5.0, np.inf]:
        h = 0.0 if np.isinf(kap) else 1.0 / (kap**2)
        exact = float(np.sqrt(h + (1.0 - h) * (3.0 - np.sqrt(5.0)) / 2.0))
        dual_val = float(np.sqrt(h + (1.0 - h) * float(np.trace(Y_an))))
        assert abs(dual_val - exact) < 1e-14
        cert = solve_certified_sdp(
            np.array([0.0, 1.0]), A2, Q2, al2, be2, kap, tau_mults=(1.0,), mp_dps=40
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
    for kap in [2.0, 5.0, 10.0, np.inf]:
        c3 = solve_certified_sdp(lam3, A3, Q3, al3, be3, kap, tau_mults=(1.0,), mp_dps=40)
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

    # 3. Binary32 benchmarks: N=6, k=10 and 24-step (N=12, k=24)
    lam6 = np.array([1.0, 2.0, 3.0, 5.0, 10.0, 20.0], dtype=np.float64)
    A6 = np.diag(lam6)
    Q6, al6, be6 = run_f32_lanczos(A6, k=10, seed=2026)

    A24, lam24, Q24, al24, be24, meta24 = load_24step_benchmark_with_meta()
    out["benchmark_24step_provenance"] = meta24

    configs = [
        ("N=6, k=10", 2026, lam6, A6, Q6, al6, be6, float(np.sqrt(11.0)), (2.0, 5.0, 20.0, 100.0, 500.0)),
        ("24-step", 20261116, lam24, A24, Q24, al24, be24, 5.0, (10.0, 30.0, 300.0, 1000.0)),
    ]
    for label, seed, lam, A, Q, al, be, kap, tms in configs:
        sv = sv_lower_bound(lam, al, be)
        rz = ritz_lower_bound(lam, al, be)
        st = solve_fixed_Dopt_stiefel(A, Q, al, be, p_sch=10, maxiter=400)
        sdp_kap = solve_certified_sdp(lam, A, Q, al, be, kap, tau_mults=tms, mp_dps=40, build_lift=True)
        sdp_tri = solve_certified_sdp(lam, A, Q, al, be, np.inf, tau_mults=tms, mp_dps=40, build_lift=True)
        assert sdp_tri["alpha_L"] > sv, f"Expected certified alpha_tri > alpha_sv on {label}"
        assert sdp_kap["alpha_L"] > sdp_tri["alpha_U"], f"Expected certified sqrt(t_kap) > alpha_tri on {label}"

        lift_kap = sdp_kap["lift"]
        out["benchmarks"].append({
            "label": label,
            "seed": seed,
            "kappa": kap,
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
    try:
        blas_lib = np.show_config(mode="dicts").get("Build Dependencies", {}).get("blas", {}).get("name")
    except Exception:
        blas_lib = None

    results = {
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "cvxpy": cp.__version__ if cp is not None else None,
            "clarabel": clarabel_ver,
            "mpmath": mp.__version__ if mp is not None else None,
            "blas": blas_lib,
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
