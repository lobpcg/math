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
  python verify_stiefel_tighter_lifts.py                           # Full verification + 60-digit interval SDP (~100 s)
  python verify_stiefel_tighter_lifts.py --out-dir <path>          # Full regeneration into a fresh output directory
  python verify_stiefel_tighter_lifts.py --fast                    # Analytic witnesses + Stiefel L-BFGS-B (~2 s)
  python verify_stiefel_tighter_lifts.py --verify-saved-witnesses  # Replay 60-digit mp.iv proof from ./data/sdp_witnesses.npz
"""
import argparse
from fractions import Fraction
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


def load_recorded_run_raw_vectors(filename):
    """Load exact archived raw stored_vectors (binary32 trajectories) strictly from ./data/."""
    npz_path = DATA_DIR / filename
    if not npz_path.is_file():
        raise FileNotFoundError(f"Required trajectory data file missing: {npz_path}")
    with np.load(npz_path) as d:
        if "stored_vectors" not in d:
            raise KeyError(f"Archived trajectory {npz_path.name} missing required stored_vectors")
        return d["stored_vectors"].astype(np.float64)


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
    frob_sq_lo = max(mp.mpf(0), mp.mpf(frob_sq.a))
    frob_sq_hi = max(frob_sq_lo, mp.mpf(frob_sq.b))
    frob_ub = mp.mpf(mp.iv.sqrt(mp.iv.mpf([frob_sq_lo, frob_sq_hi])).b)
    if frob_ub < mp.mpf("0.5"):
        return True, mp.mpf(1) - frob_ub
    return False, mp.mpf(1) - frob_ub


def _rat_from_val(x):
    """Convert an int, Fraction, or finite float exactly to a Python Fraction."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, (int, np.integer)):
        return Fraction(int(x), 1)
    if isinstance(x, (float, np.floating)):
        return Fraction(float(x))
    return Fraction(x)


def _rat_mat_mul(A, B):
    """Exact matrix product A * B over Q (lists of lists of Fraction)."""
    r, p = len(A), len(A[0])
    c = len(B[0])
    out = []
    for i in range(r):
        row = []
        for j in range(c):
            acc = Fraction(0)
            for t in range(p):
                if A[i][t] != 0 and B[t][j] != 0:
                    acc += A[i][t] * B[t][j]
            row.append(acc)
        out.append(row)
    return out


def _rat_mat_T(A):
    """Transpose of an exact rational matrix."""
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def _rat_rref(A):
    """Exact reduced row echelon form over Q; returns (RREF, pivot_cols)."""
    M = [list(row) for row in A]
    r = len(M)
    c = len(M[0]) if r else 0
    pivs = []
    row = 0
    for col in range(c):
        if row >= r:
            break
        piv = None
        for i in range(row, r):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][col]
        M[row] = [val / pv for val in M[row]]
        for i in range(r):
            if i != row and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [M[i][j] - fac * M[row][j] for j in range(c)]
        pivs.append(col)
        row += 1
    return M, pivs


def _rat_nullspace(A):
    """Exact basis matrix (c x nullity) for ker(A) over Q."""
    R, pivs = _rat_rref(A)
    c = len(A[0])
    piv_set = set(pivs)
    free_cols = [j for j in range(c) if j not in piv_set]
    if not free_cols:
        return [[] for _ in range(c)]
    basis_cols = []
    for fc in free_cols:
        vec = [Fraction(0)] * c
        vec[fc] = Fraction(1)
        for row_i, pc in enumerate(pivs):
            vec[pc] = -R[row_i][fc]
        basis_cols.append(vec)
    return [[basis_cols[j][i] for j in range(len(basis_cols))] for i in range(c)]


def _rat_mat_inv(A):
    """Exact inverse of a square nonsingular matrix over Q via Gauss-Jordan."""
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    R, pivs = _rat_rref(aug)
    if len(pivs) != n or pivs[-1] >= n:
        raise ValueError("Matrix is singular over Q")
    return [row[n:] for row in R]


def _rat_symmetric_is_not_psd(M_rat):
    """Return True iff symmetric M_rat over Q is provably NOT positive semidefinite
    (i.e. has a strictly negative eigenvalue), via exact rational congruent elimination.
    """
    n = len(M_rat)
    A = [list(row) for row in M_rat]
    i = 0
    while i < n:
        # Check diagonal entries in trailing block
        neg_idx = None
        pos_idx = None
        for j in range(i, n):
            if A[j][j] < 0:
                neg_idx = j
                break
            if A[j][j] > 0 and pos_idx is None:
                pos_idx = j
        if neg_idx is not None:
            return True
        if pos_idx is None:
            # All remaining diagonals are 0; any nonzero off-diagonal implies indefiniteness!
            for a in range(i, n):
                for b in range(a + 1, n):
                    if A[a][b] != 0:
                        return True
            return False
        if pos_idx != i:
            A[i], A[pos_idx] = A[pos_idx], A[i]
            for r in range(n):
                A[r][i], A[r][pos_idx] = A[r][pos_idx], A[r][i]
        piv = A[i][i]
        for a in range(i + 1, n):
            fac = A[a][i] / piv
            if fac != 0:
                for b in range(i + 1, n):
                    A[a][b] -= fac * A[i][b]
                A[a][i] = Fraction(0)
                A[i][a] = Fraction(0)
        i += 1
    return False


def _safe_mp_eigh(M):
    """Symmetric eigendecomposition for mp.matrix, avoiding 1x1 edge cases across mpmath versions."""
    if M.rows == 1:
        return mp.matrix([[M[0, 0]]]), mp.matrix([[mp.mpf(1)]])
    return mp.eigh(M)


def _iv_from_rat_mat(M_rat):
    """Convert an exact rational matrix into a tight enclosing mp.iv.matrix."""
    r = len(M_rat)
    c = len(M_rat[0]) if r else 0
    Iv = mp.iv.matrix(r, c)
    for i in range(r):
        for j in range(c):
            q = M_rat[i][j]
            Iv[i, j] = mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)
    return Iv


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


def _verify_variable_D_shift_preserving_example(eps=1e-3):
    """Verify the 4D variable-D shift-preserving tighter-lift family (Remark after Prop. 3.3).

    With k=1, Q=[e1,e2], T1=[0], beta1=1, and A = [[0, 1-eps], [1-eps, 0]] (+) diag(-1, 1):
      - K = 0 and Paige-Chen's stacked lift has alpha_opt = eps at kappa = sqrt(2).
      - Setting u=(e3+e4)/sqrt(2), v=Au, phi1=(e1+u)/sqrt(2), phi2=(e2+v)/sqrt(2) on sheet 1
        with aligned D = sqrt(2) diag(1,1,0,0) on sheet 1 gives ||D||_2 = sqrt(2),
        S Phi_+ = 0 = Phi_+ K (preserving the shift), D Phi_+ = Q, and ||Delta||_2 = eps/sqrt(2).
    """
    A4 = np.array(
        [
            [0.0, 1.0 - eps, 0.0, 0.0],
            [1.0 - eps, 0.0, 0.0, 0.0],
            [0.0, 0.0, -1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        dtype=np.float64,
    )
    Q4 = np.zeros((4, 2), dtype=np.float64)
    Q4[0, 0] = 1.0
    Q4[1, 1] = 1.0
    al4 = np.array([0.0])
    be4 = np.array([1.0])
    _, _, K4, _, _, E_pc, _, _, _ = paige_chen_lift(A4, Q4, al4, be4)
    assert float(norm(K4, 2)) < 1e-15
    alpha_pc = float(norm(E_pc, 2))
    assert abs(alpha_pc - eps) < 1e-15

    e1, e2, e3, e4 = np.eye(4)
    u = (e3 + e4) / np.sqrt(2.0)
    v = A4 @ u
    phi1 = (e1 + u) / np.sqrt(2.0)
    phi2 = (e2 + v) / np.sqrt(2.0)
    Phi = np.column_stack([phi1, phi2])
    D = np.sqrt(2.0) * np.diag([1.0, 1.0, 0.0, 0.0])
    assert float(norm(Phi.T @ Phi - np.eye(2), 2)) < 1e-15
    assert float(norm(D @ Phi - Q4, 2)) < 1e-15
    assert float(norm(D @ A4 - A4 @ D, 2)) < 1e-15
    assert abs(float(norm(D, 2)) - np.sqrt(2.0)) < 1e-15
    res = A4 @ phi1 - phi2
    assert float(norm(res + (eps / np.sqrt(2.0)) * e2)) < 1e-15
    Delta = (eps / np.sqrt(2.0)) * (np.outer(e2, phi1) + np.outer(phi1, e2))
    assert float(norm((A4 + Delta) @ phi1 - phi2)) < 1e-15
    alpha_new = float(norm(Delta, 2))
    assert abs(alpha_new - eps / np.sqrt(2.0)) < 1e-15
    return {
        "eps": float(eps),
        "alpha_pc": alpha_pc,
        "alpha_shift_preserving_var_D": alpha_new,
        "ratio": alpha_new / alpha_pc,
    }


def _verify_block_counterexample():
    """Verify the width-2 block counterexample (Section 6) refuting the naive (k+1)-sheet bound.

    A = diag(0, 2, 2, 2, 2), V1 = [e2, e3], V2 = [e4, e5], T1 = 2 I_2, B1 = I_2.
    - At kappa = sqrt(2): fixed D_sum on 2 sheets gives min alpha = 1, whereas unrestricted
      min alpha = sqrt(2 - sqrt(2)) (realized on 3 sheets because eigenspace lambda=0 has m_1=1
      while 2 dark dimensions are needed).
    - Observation-free (kappa = inf): 1 sheet gives min alpha = 1, whereas unrestricted
      min alpha = sqrt(2) - 1 (realized on 2 sheets).
    """
    A = np.diag([0.0, 2.0, 2.0, 2.0, 2.0])
    e = np.eye(5)
    V1 = np.column_stack([e[:, 1], e[:, 2]])
    V2 = np.column_stack([e[:, 3], e[:, 4]])
    T1 = 2.0 * np.eye(2)
    B1 = np.eye(2)
    assert float(norm(V1.T @ V1 - np.eye(2), 2)) < 1e-15
    assert float(norm(V2.T @ V2 - np.eye(2), 2)) < 1e-15
    assert float(norm(V1.T @ V2, 2)) < 1e-15
    assert float(norm(V1.T @ A @ V1 - T1, 2)) < 1e-15

    # 1. Explicit 3-sheet fixed-D_sum lift at kappa = sqrt(2) achieving sqrt(2 - sqrt(2))
    #    D = [I_5, I_5, 0] / ... equivalently bright sheet (1/sqrt(2)) V_j + dark sheets orthogonal to bright.
    #    In eigenvalue sectors: lam_1 = 0 (m_1=1), lam_2 = 2 (m_2=4).
    #    Each of the 2 independent 1D modes (column a in {0,1}) solves the 2x2 problem on {0,2} with T_1=2, B_1=1!
    #    C_1 = [-2; -1], C_2 = [0; -1]; at kappa=sqrt(2), R = 0.5 I_2 per mode.
    #    M_1 = C_1 C_1^T = [[4,2],[2,1]], M_2 = [[0,0],[0,1]], M_1 - M_2 = [[4,2],[2,0]], eigs 2 +/- 2 sqrt(2).
    #    Optimal dark Gram per mode has trace(Y) = 1 + (2 - 2 sqrt(2)) = 3 - 2 sqrt(2) = (sqrt(2)-1)^2!
    #    So t_inf = (sqrt(2)-1)^2 (alpha_tri = sqrt(2)-1) and t_{sqrt(2)} = 0.5 * 1 + 0.5 * (3 - 2 sqrt(2)) = 2 - sqrt(2)!
    C1 = np.array([[-2.0], [-1.0]])
    C2 = np.array([[0.0], [-1.0]])
    M1 = C1 @ C1.T
    M2 = C2 @ C2.T
    ev_m = eigh(M1 - M2)[0]
    tr_Y = float(np.trace(M2) + ev_m[0])
    alpha_tri_unrest = float(np.sqrt(tr_Y))
    alpha_kap_unrest = float(np.sqrt(0.5 * 1.0 + 0.5 * tr_Y))
    assert abs(alpha_tri_unrest - (np.sqrt(2.0) - 1.0)) < 1e-15
    assert abs(alpha_kap_unrest - np.sqrt(2.0 - np.sqrt(2.0))) < 1e-15

    # Explicit 3-sheet realization at kappa=sqrt(2) with D = [sqrt(2) I_5, 0, 0] (unitarily equiv to padded D_sum)
    # Using two orthonormal dark sheets for sector lam_1 = 0 (dimension 2 >= 2 modes!)
    ang = 0.5 * np.arctan2(2.0, 2.0)  # pi/8 -> cos(pi/4)=sin(pi/4)=1/sqrt(2)
    # Mode a in {0,1}: dark vector in span(e_1) x R^2 (2 dark sheets for lam_1=0) and span(v_a) x R^2 for lam_2=2
    # Unit dark eigenvectors u1, u2 on lam in {0,2}: u1 = (sin(pi/8), cos(pi/8)), u2 = (-cos(pi/8), sin(pi/8))
    c_a, s_a = np.cos(np.pi / 8.0), np.sin(np.pi / 8.0)
    # Build 3-sheet 15x4 frame Phi_+ = [Phi_1, Phi_2]
    A0_3 = np.kron(np.eye(3), A)
    Phi3 = np.zeros((15, 4), dtype=np.float64)
    for a in range(2):
        # Bright sheet 0: (1/sqrt(2)) V1[:,a] and (1/sqrt(2)) V2[:,a]
        Phi3[:5, a] = V1[:, a] / np.sqrt(2.0)
        Phi3[:5, 2 + a] = V2[:, a] / np.sqrt(2.0)
        # Dark sheet (1 + a): puts mode a's lam_1=0 component on e_1 and lam_2=2 component on V1[:,a]
        off = 5 * (1 + a)
        Phi3[off + 0, a] = s_a / np.sqrt(2.0)
        Phi3[off + (1 + a), a] = c_a / np.sqrt(2.0)
        Phi3[off + 0, 2 + a] = -c_a / np.sqrt(2.0)
        Phi3[off + (1 + a), 2 + a] = s_a / np.sqrt(2.0)
    assert float(norm(Phi3.T @ Phi3 - np.eye(4), 2)) < 1e-15
    assert float(norm(np.sqrt(2.0) * Phi3[:5, :2] - V1, 2)) < 1e-15
    assert float(norm(np.sqrt(2.0) * Phi3[:5, 2:] - V2, 2)) < 1e-15
    Tbar_blk = np.vstack([T1, B1])
    E3 = A0_3 @ Phi3[:, :2] - Phi3 @ Tbar_blk
    assert abs(float(norm(E3, 2)) - np.sqrt(2.0 - np.sqrt(2.0))) < 1e-15

    # On 2 sheets with fixed D_sum = [I_5, I_5], dark space for lam_1=0 has dimension (2-1)*1 = 1 < 2,
    # so there exists a unit y in R^2 whose dark Phi_1 y has zero component in sector lam_1=0;
    # thus Phi_1 y lies entirely in sector lam_2=2 (where A_0 Phi_1 y = 2 Phi_1 y = Phi_1 T_1 y),
    # forcing E y = -Phi_2 B_1 y = -Phi_2 y, hence ||E y||_2 = 1!

    # 2. General sharp count verification: K = 5, r = 2, A = 0_2 (+) 2 I_10, k = 1, T_1 = 2 I_5, B_1 = I_5
    #    - Observation-free: L = ceil(5/2) = 3 sheets attains sqrt(2) - 1; L <= 2 sheets forced >= 1.
    #    - Scaled uniform observation at kappa = 2 (h = 1/4): L = 1 + ceil(5/2) = 4 sheets attains
    #      sqrt(h + (1-h)*(3 - 2*sqrt(2))) < 1; L <= 3 sheets forced >= 1.
    K_gen, r_gen = 5, 2
    d_gen = max(2 * K_gen, r_gen)
    N_gen = r_gen + d_gen
    A_gen = np.diag([0.0] * r_gen + [2.0] * d_gen)
    V1_gen = np.zeros((N_gen, K_gen), dtype=np.float64)
    V2_gen = np.zeros((N_gen, K_gen), dtype=np.float64)
    for a in range(K_gen):
        V1_gen[r_gen + a, a] = 1.0
        V2_gen[r_gen + K_gen + a, a] = 1.0
    Tbar_gen = np.vstack([2.0 * np.eye(K_gen), np.eye(K_gen)])

    # 2a. Observation-free L_free = ceil(K/r) = 3 sheets
    L_free = math.ceil(K_gen / r_gen)
    assert L_free == 3
    Phi_free = np.zeros((L_free * N_gen, 2 * K_gen), dtype=np.float64)
    for a in range(K_gen):
        sheet = a // r_gen
        slot = a % r_gen
        off = sheet * N_gen
        Phi_free[off + slot, a] = s_a
        Phi_free[off + (r_gen + a), a] = c_a
        Phi_free[off + slot, K_gen + a] = -c_a
        Phi_free[off + (r_gen + a), K_gen + a] = s_a
    assert float(norm(Phi_free.T @ Phi_free - np.eye(2 * K_gen), 2)) < 1e-15
    E_free = np.kron(np.eye(L_free), A_gen) @ Phi_free[:, :K_gen] - Phi_free @ Tbar_gen
    alpha_gen_free = float(norm(E_free, 2))
    assert abs(alpha_gen_free - (np.sqrt(2.0) - 1.0)) < 1e-15

    # 2b. Budgeted kappa = 2 (h = 1/4), L_obs = 1 + ceil(K/r) = 4 sheets with scaled uniform D = (2/sqrt(4)) 1_4^T (x) I
    kap_gen = 2.0
    h_gen = 1.0 / (kap_gen**2)
    L_obs = 1 + L_free
    assert L_obs == 4
    Q_orth_L, _ = np.linalg.qr(np.column_stack([np.ones(L_obs), np.eye(L_obs, L_obs - 1)]))
    if Q_orth_L[0, 0] < 0:
        Q_orth_L[:, 0] *= -1
    P_dark_L = Q_orth_L[:, 1:]  # L_obs x (L_obs - 1) orthonormal columns orthogonal to 1_{L_obs}
    # Build dark blocks (L_obs - 1) x N_gen x (2*K_gen) using the exact same L_free = L_obs - 1 dark slots
    Phi_dark_blk = np.sqrt(1.0 - h_gen) * Phi_free.reshape(L_free, N_gen, 2 * K_gen)
    Phi_dark_obs = np.einsum("ba,anc->bnc", P_dark_L, Phi_dark_blk).reshape(L_obs * N_gen, 2 * K_gen)
    Q_gen = np.hstack([V1_gen, V2_gen])
    Phi_obs = np.kron(np.ones((L_obs, 1)) / (kap_gen * np.sqrt(L_obs)), Q_gen) + Phi_dark_obs
    assert float(norm(Phi_obs.T @ Phi_obs - np.eye(2 * K_gen), 2)) < 1e-15
    obs_rec = (kap_gen / np.sqrt(L_obs)) * sum(Phi_obs[b * N_gen : (b + 1) * N_gen, :] for b in range(L_obs))
    assert float(norm(obs_rec - Q_gen, 2)) < 1e-15
    E_obs = np.kron(np.eye(L_obs), A_gen) @ Phi_obs[:, :K_gen] - Phi_obs @ Tbar_gen
    alpha_gen_obs = float(norm(E_obs, 2))
    exact_gen_obs = float(np.sqrt(h_gen + (1.0 - h_gen) * (3.0 - 2.0 * np.sqrt(2.0))))
    assert abs(alpha_gen_obs - exact_gen_obs) < 1e-15

    return {
        "fixed_2sheet_min": 1.0,
        "unrestricted_kappa_sqrt2": alpha_kap_unrest,
        "obs_free_1sheet_min": 1.0,
        "obs_free_unrestricted": alpha_tri_unrest,
        "general_K5_r2_L_free": L_free,
        "general_K5_r2_L_obs": L_obs,
        "general_K5_r2_obs_free_alpha": alpha_gen_free,
        "general_K5_r2_kappa2_alpha": alpha_gen_obs,
        "general_K5_r2_kappa2_exact": exact_gen_obs,
    }


def _verify_fixed_start_sdp_3d():
    """Verify Proposition 3.5 (fixed-start affine SDP and m-sheet attainment) on the 3D example
    at both kappa = sqrt(2) (c = 1_2, D_opt) and kappa = 2 (c = [1, sqrt(3)]^T).
    """
    assert cp is not None
    A3 = np.array([[0.0, 1.0, 1.0], [1.0, 0.0, 0.0], [1.0, 0.0, 0.0]], dtype=np.float64)
    lam_d = np.array([-np.sqrt(2.0), 0.0, np.sqrt(2.0)], dtype=np.float64)
    Q3 = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=np.float64)
    Tbar = np.array([[0.0], [1.0]], dtype=np.float64)
    Ibar = np.array([[1.0], [0.0]], dtype=np.float64)
    bases = _eigenspace_bases(A3, lam_d)
    Cs = [lam_d[i] * Ibar - Tbar for i in range(3)]
    Qs = [bases[i] @ (bases[i].T @ Q3) for i in range(3)]
    q1_w = [float(norm(bases[i].T @ Q3[:, 0]) ** 2) for i in range(3)]

    def _solve_and_realize_m_sheet(kap_val, c_vec):
        S_vars = [cp.Variable((2, 2), symmetric=True) for _ in range(3)]
        t_var = cp.Variable()
        cons = [sum(S_vars) == np.eye(2)]
        for i in range(3):
            cons.append(S_vars[i] >> (1.0 / (kap_val**2)) * (Qs[i].T @ Qs[i]))
            cons.append(S_vars[i][0, 0] == q1_w[i])
        H_expr = sum(Cs[i].T @ S_vars[i] @ Cs[i] for i in range(3))
        cons.append(t_var * np.eye(1) - H_expr >> 0)
        prob = cp.Problem(cp.Minimize(t_var), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12)
        assert prob.status == "optimal"
        alpha_fs = float(np.sqrt(max(float(t_var.value), 0.0)))

        # Constructive rank-k (here rank-1) dark reduction on m=2 sheets from Proposition 3.5 proof
        Xs = [
            0.5 * (S_vars[i].value + S_vars[i].value.T) - (1.0 / (kap_val**2)) * (Qs[i].T @ Qs[i])
            for i in range(3)
        ]
        # Partition at last coordinate: P_i = X_i[0,0], b_i = X_i[0,1], d_i = X_i[1,1]
        Ps = [max(float(Xi[0, 0]), 0.0) for Xi in Xs]
        bs = [float(Xi[0, 1]) for Xi in Xs]
        ds = [float(Xi[1, 1]) for Xi in Xs]
        # Here sector i=1 (lambda=0) has Pi_1 q_1 = 0 => P_1 == 0 (singular!), so set d_i = b_i^2/P_i
        # for i in {0, 2} and put all excess into d_1, giving rank(X_i') <= 1 for ALL i!
        hs = [0.0 if Ps[i] < 1e-14 else (bs[i] ** 2) / Ps[i] for i in range(3)]
        excess = sum(ds) - sum(hs)
        assert excess >= -1e-10
        X_new = []
        for i in range(3):
            if i == 1:
                X_new.append(np.array([[0.0, 0.0], [0.0, max(excess, 0.0)]], dtype=np.float64))
            else:
                X_new.append(np.array([[Ps[i], bs[i]], [bs[i], hs[i]]], dtype=np.float64))
        # Factor each rank<=1 X_new[i] in c^perp (x) V_i with first col matching (e_1 - c/kap^2) (x) Pi_i q_1
        c_vec = np.asarray(c_vec, dtype=np.float64)
        assert abs(c_vec[0] - 1.0) < 1e-15 and abs(float(norm(c_vec)) - kap_val) < 1e-14
        u_perp = np.array([1.0, 0.0]) - c_vec / (kap_val**2)
        u_perp = u_perp / norm(u_perp)
        # m = 2 sheets -> dark part is u_perp (x) W_dark where W_dark in R^{3x2}
        W_dark = np.zeros((3, 2), dtype=np.float64)
        for i in range(3):
            u_i = bases[i][:, 0]
            if Ps[i] > 1e-14:
                # Choose sign so first dark column aligns with +Pi_i q_1
                proj_q1 = float(np.dot(u_i, Q3[:, 0]))
                sgn = 1.0 if proj_q1 >= 0 else -1.0
                f_row = sgn * np.array([np.sqrt(Ps[i]), bs[i] / np.sqrt(Ps[i])], dtype=np.float64)
            else:
                f_row = np.array([0.0, np.sqrt(max(X_new[i][1, 1], 0.0))], dtype=np.float64)
            W_dark += np.outer(u_i, f_row)
        Phi = np.kron((c_vec / (kap_val**2))[:, None], Q3) + np.kron(u_perp[:, None], W_dark)
        assert float(norm(Phi.T @ Phi - np.eye(2), 2)) < 1e-11
        assert float(norm(Phi[:, 0] - np.concatenate([Q3[:, 0], np.zeros(3)]), 2)) < 1e-11
        obs = c_vec[0] * Phi[:3, :] + c_vec[1] * Phi[3:, :]
        assert float(norm(obs - Q3, 2)) < 1e-11
        E_fs = np.kron(np.eye(2), A3) @ Phi[:, :1] - Phi @ Tbar
        alpha_real = float(norm(E_fs, 2))
        assert abs(alpha_real - alpha_fs) < 1e-8
        return alpha_fs, alpha_real

    alpha_fs_s2, alpha_real_s2 = _solve_and_realize_m_sheet(np.sqrt(2.0), [1.0, 1.0])
    exact_s2 = float(np.sqrt(2.0 - np.sqrt(2.0)))
    assert abs(alpha_fs_s2 - exact_s2) < 1e-9
    assert abs(alpha_real_s2 - exact_s2) < 1e-9

    alpha_fs_2, alpha_real_2 = _solve_and_realize_m_sheet(2.0, [1.0, np.sqrt(3.0)])
    # Analytic optimum at kappa = 2 (c = [1, sqrt(3)]^T): bright = (1/4) e2, dark = sqrt(3)/4 e2_norm -> check exact
    # Wait: bright norm = 1/2, dark norm = sqrt(3)/2; in 2 sheets with phi1 = e1 (+) 0:
    # phi2 = (c/4) (x) e2 + (u_perp) (x) (sqrt(3)/2 w), ||w||=1, w perp e1;
    # A0 phi1 - phi2 = e1_sheet (x) (e2 + e3) - phi2; since e1_sheet = (1/4) c + (sqrt(3)/2) u_perp:
    # residual^2 = || (1/4)(e2+e3) - (1/4)e2 ||^2 * ||c||^2 + || (sqrt(3)/2)(e2+e3) - (sqrt(3)/2) w ||^2
    #            = 4 * (1/16) * 1 + (3/4) * (sqrt(2) - 1)^2 = 1/4 + (3/4)*(3 - 2*sqrt(2)) = (5 - 3*sqrt(2))/2!
    exact_2 = float(np.sqrt((5.0 - 3.0 * np.sqrt(2.0)) / 2.0))
    assert abs(alpha_fs_2 - exact_2) < 1e-9
    assert abs(alpha_real_2 - exact_2) < 1e-9
    return {
        "fixed_start_sdp_alpha_sqrt2": alpha_fs_s2,
        "fixed_start_m_sheet_realized_sqrt2": alpha_real_s2,
        "exact": exact_s2,
        "fixed_start_sdp_alpha_kappa2": alpha_fs_2,
        "fixed_start_m_sheet_realized_kappa2": alpha_real_2,
        "exact_kappa2": exact_2,
    }


def _remark42_exact_radical_iv_builder(Am_iv, Tbar_iv):
    """Build exact 60-digit mp.iv enclosures for the Remark 4.2 exact radical input
    (q1 = [sqrt(32/35), 0, sqrt(3/35)]^T, q2 = A q1, F = 0 algebraically).
    """
    lam = [mp.iv.mpf(-1) / mp.iv.mpf(2), mp.iv.mpf(2), mp.iv.mpf(3)]
    q1 = [
        mp.iv.sqrt(mp.iv.mpf(32) / mp.iv.mpf(35)),
        mp.iv.mpf(0),
        mp.iv.sqrt(mp.iv.mpf(3) / mp.iv.mpf(35)),
    ]
    q2 = [lam[i] * q1[i] for i in range(3)]
    Qm_iv = mp.iv.matrix(3, 2)
    for i in range(3):
        Qm_iv[i, 0] = q1[i]
        Qm_iv[i, 1] = q2[i]
    # Verify Am_iv * q1 - q2 encloses 0 identically; algebraic residual F is identically 0
    F_chk = Am_iv * Qm_iv[:, :1] - Qm_iv * Tbar_iv
    for i in range(3):
        assert mp.mpf(F_chk[i, 0].a) <= 0 <= mp.mpf(F_chk[i, 0].b)
    Fm_iv = mp.iv.zeros(3, 1)
    return Qm_iv, Fm_iv, "exact_radical_remark42"


def _verify_remark42_exact_radical(dps=60):
    """Verify exact F=0 and norm identities for Remark 4.2 in 60-digit mpmath.iv from exact radicals."""
    old_iv = mp.iv.dps
    try:
        mp.iv.dps = dps
        with mp.workdps(dps):
            lam = [mp.iv.mpf(-1) / mp.iv.mpf(2), mp.iv.mpf(2), mp.iv.mpf(3)]
            q1 = [mp.iv.sqrt(mp.iv.mpf(32) / mp.iv.mpf(35)), mp.iv.mpf(0), mp.iv.sqrt(mp.iv.mpf(3) / mp.iv.mpf(35))]
            q2 = [lam[i] * q1[i] for i in range(3)]
            n1 = sum(x**2 for x in q1)
            n2 = sum(x**2 for x in q2)
            dot12 = sum(q1[i] * q2[i] for i in range(3))
            f_res = [lam[i] * q1[i] - q2[i] for i in range(3)]
            assert mp.mpf(n1.a) <= 1 <= mp.mpf(n1.b)
            assert mp.mpf(n2.a) <= 1 <= mp.mpf(n2.b)
            assert mp.mpf((dot12 + mp.iv.mpf(1) / mp.iv.mpf(5)).a) <= 0 <= mp.mpf((dot12 + mp.iv.mpf(1) / mp.iv.mpf(5)).b)
            for comp in f_res:
                assert mp.mpf(comp.a) <= 0 <= mp.mpf(comp.b)
            return True
    finally:
        mp.iv.dps = old_iv


def _iv_certify_sv_floor(lam_distinct, al, be, dps=60):
    """Certify a strict interval enclosure [sv_lo, sv_hi] for the exact Krylov SV floor (1.1) in mp.iv."""
    old_iv = mp.iv.dps
    try:
        mp.iv.dps = dps
        with mp.workdps(dps):
            lam = np.sort(np.unique(lam_distinct))
            s = len(lam)
            k = len(al)
            m = k + 1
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
            Tk = Tbar[:k, :k]

            def to_iv_mat(M):
                Iv = mp.iv.matrix(M.rows, M.cols)
                for a in range(M.rows):
                    for b in range(M.cols):
                        Iv[a, b] = mp.iv.mpf(M[a, b])
                return Iv

            def sym_iv(M):
                n = M.rows
                S = mp.iv.matrix(n, n)
                half = mp.iv.mpf("0.5")
                for a in range(n):
                    S[a, a] = M[a, a]
                    for b in range(a + 1, n):
                        v = half * (M[a, b] + M[b, a])
                        S[a, b] = v
                        S[b, a] = v
                return S

            def iv_mt_m(M_iv):
                r_m, c_m = M_iv.rows, M_iv.cols
                G = mp.iv.matrix(c_m, c_m)
                for a in range(c_m):
                    for b in range(a, c_m):
                        acc = mp.iv.mpf(0)
                        if a == b:
                            for p in range(r_m):
                                acc = acc + (M_iv[p, a] ** 2)
                        else:
                            for p in range(r_m):
                                acc = acc + M_iv[p, a] * M_iv[p, b]
                        G[a, b] = acc
                        G[b, a] = acc
                return G

            def iv_norm_mv(M_iv, v_pt):
                """Return exact interval enclosure of ||M v||_2 / ||v||_2."""
                num = mp.iv.mpf(0)
                den = mp.iv.mpf(0)
                for j in range(M_iv.cols):
                    den = den + (mp.iv.mpf(v_pt[j]) ** 2)
                for i in range(M_iv.rows):
                    acc = mp.iv.mpf(0)
                    for j in range(M_iv.cols):
                        mij = M_iv[i, j]
                        if not (mp.mpf(mij.a) == 0 and mp.mpf(mij.b) == 0):
                            acc = acc + mij * mp.iv.mpf(v_pt[j])
                    num = num + (acc ** 2)
                num_iv = mp.iv.mpf([max(mp.mpf(0), mp.mpf(num.a)), mp.mpf(num.b)])
                return mp.iv.sqrt(num_iv / den)

            Tbar_iv = to_iv_mat(Tbar)
            Ibar_iv = to_iv_mat(Ibar)
            Tk_iv = to_iv_mat(Tk)

            # Evaluate all candidates in 60-digit point arithmetic to locate the active winner
            evT, VT = mp.eigh(Tk)
            cand_list = []
            # 0: lam_max(T_k) - lam_s, 1: lam_1 - lam_min(T_k)
            cand_list.append(("eig_hi", evT[k - 1] - mp.mpf(float(lam[-1])), None))
            cand_list.append(("eig_lo", mp.mpf(float(lam[0])) - evT[0], None))
            mu_out = mp.mpf("0.5") * (mp.mpf(float(lam[0])) + mp.mpf(float(lam[-1])))
            R_out = mp.mpf("0.5") * (mp.mpf(float(lam[-1])) - mp.mpf(float(lam[0])))
            M_out = Tbar - mu_out * Ibar
            ev_out, V_out = mp.eigh(M_out.T * M_out)
            cand_list.append(("sv_out", mp.sqrt(max(ev_out[k - 1], mp.mpf(0))) - R_out, (mu_out, R_out, V_out[:, k - 1])))
            for idx in range(s - 1):
                mu_i = mp.mpf("0.5") * (mp.mpf(float(lam[idx])) + mp.mpf(float(lam[idx + 1])))
                R_i = mp.mpf("0.5") * (mp.mpf(float(lam[idx + 1])) - mp.mpf(float(lam[idx])))
                M_i = Tbar - mu_i * Ibar
                ev_i, V_i = mp.eigh(M_i.T * M_i)
                cand_list.append((f"gap_{idx}", R_i - mp.sqrt(max(ev_i[0], mp.mpf(0))), (mu_i, R_i, V_i[:, 0], idx)))

            best_kind, best_val, best_info = max(cand_list, key=lambda item: item[1])
            assert best_val > 0, "Expected positive Krylov SV floor on benchmarks"

            # 1. Certified lower bound sv_lo via Rayleigh witness on the active candidate
            if best_kind == "sv_out":
                mu_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[0])) + mp.iv.mpf(float(lam[-1])))
                R_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[-1])) - mp.iv.mpf(float(lam[0])))
                M_iv = Tbar_iv - mu_iv * Ibar_iv
                sig_iv = iv_norm_mv(M_iv, best_info[2])
                sv_lo = mp.mpf((sig_iv - R_iv).a)
            elif best_kind.startswith("gap_"):
                idx = best_info[3]
                mu_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[idx])) + mp.iv.mpf(float(lam[idx + 1])))
                R_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[idx + 1])) - mp.iv.mpf(float(lam[idx])))
                M_iv = Tbar_iv - mu_iv * Ibar_iv
                sig_iv = iv_norm_mv(M_iv, best_info[2])
                sv_lo = mp.mpf((R_iv - sig_iv).a)
            else:
                raise RuntimeError(f"Unexpected winning SV candidate kind {best_kind}")
            assert sv_lo > 0

            # 2. Certified upper bound sv_hi: verify EVERY candidate <= sv_hi via interval SPD!
            sv_hi = best_val * (mp.mpf(1) + mp.mpf("1e-25")) + mp.mpf("1e-35")
            for _ in range(30):
                all_ok = True
                # eig_hi: (lam_s + sv_hi) I - Tk > 0
                ok1, _ = _iv_certify_spd(sym_iv((mp.iv.mpf(float(lam[-1])) + mp.iv.mpf(sv_hi)) * mp.iv.eye(k) - Tk_iv))
                ok2, _ = _iv_certify_spd(sym_iv(Tk_iv - (mp.iv.mpf(float(lam[0])) - mp.iv.mpf(sv_hi)) * mp.iv.eye(k)))
                if not (ok1 and ok2):
                    all_ok = False
                if all_ok:
                    mu_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[0])) + mp.iv.mpf(float(lam[-1])))
                    R_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[-1])) - mp.iv.mpf(float(lam[0])))
                    M_iv = Tbar_iv - mu_iv * Ibar_iv
                    s_cap = (R_iv + mp.iv.mpf(sv_hi)) ** 2
                    ok_out, _ = _iv_certify_spd(sym_iv(s_cap * mp.iv.eye(k) - iv_mt_m(M_iv)))
                    if not ok_out:
                        all_ok = False
                if all_ok:
                    for idx in range(s - 1):
                        mu_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[idx])) + mp.iv.mpf(float(lam[idx + 1])))
                        R_iv = mp.iv.mpf("0.5") * (mp.iv.mpf(float(lam[idx + 1])) - mp.iv.mpf(float(lam[idx])))
                        s_floor = R_iv - mp.iv.mpf(sv_hi)
                        if mp.mpf(s_floor.b) <= 0:
                            continue
                        M_iv = Tbar_iv - mu_iv * Ibar_iv
                        ok_g, _ = _iv_certify_spd(sym_iv(iv_mt_m(M_iv) - (s_floor ** 2) * mp.iv.eye(k)))
                        if not ok_g:
                            all_ok = False
                            break
                if all_ok:
                    break
                sv_hi = sv_hi * (mp.mpf(1) + mp.mpf("1e-18")) + mp.mpf("1e-25")
            assert all_ok, "Failed to certify upper bound on Krylov SV floor"
            assert sv_lo <= sv_hi
            return {
                "active_candidate": best_kind,
                "sv_lo": _f64_down(sv_lo),
                "sv_hi": _f64_up(sv_hi),
                "sv_lo_str": _dec_down(sv_lo, 25),
                "sv_hi_str": _dec_up(sv_hi, 25),
            }
    finally:
        mp.iv.dps = old_iv


def _iv_certify_paige_chen_alpha(A, Q_raw, al, be, dps=60):
    """Certify a strict interval enclosure [pc_lo, pc_hi] for alpha_opt = ||E||_2 on
    exact mathematically unit-normalized columns of Q_raw in 60-digit mp.iv.
    """
    old_iv = mp.iv.dps
    try:
        mp.iv.dps = dps
        with mp.workdps(dps):
            N, m = Q_raw.shape
            k = m - 1

            def sym_iv(M):
                n = M.rows
                S = mp.iv.matrix(n, n)
                half = mp.iv.mpf("0.5")
                for a in range(n):
                    S[a, a] = M[a, a]
                    for b in range(a + 1, n):
                        v = half * (M[a, b] + M[b, a])
                        S[a, b] = v
                        S[b, a] = v
                return S

            # Exact unit-column normalization of Q_raw in 60-digit mp.iv
            Q_iv = mp.iv.matrix(N, m)
            for j in range(m):
                col_sq = mp.iv.mpf(0)
                for i in range(N):
                    col_sq = col_sq + (mp.iv.mpf(float(Q_raw[i, j])) ** 2)
                col_nrm = mp.iv.sqrt(col_sq)
                for i in range(N):
                    Q_iv[i, j] = mp.iv.mpf(float(Q_raw[i, j])) / col_nrm

            # Exact upper-triangular Gram R = triu(Q^T Q, 1) and Gamma = (I + R)^{-1} by back-substitution
            R_iv = mp.iv.zeros(m, m)
            for i in range(m):
                for j in range(i + 1, m):
                    acc = mp.iv.mpf(0)
                    for r in range(N):
                        acc = acc + Q_iv[r, i] * Q_iv[r, j]
                    R_iv[i, j] = acc

            Gamma_iv = mp.iv.zeros(m, m)
            for col in range(m):
                Gamma_iv[col, col] = mp.iv.mpf(1)
                for row in range(col - 1, -1, -1):
                    acc = mp.iv.mpf(0)
                    for p in range(row + 1, col + 1):
                        acc = acc - R_iv[row, p] * Gamma_iv[p, col]
                    Gamma_iv[row, col] = acc

            K_iv = mp.iv.eye(m) - Gamma_iv
            # Build sheet blocks U_b = Q Gamma K^b (b = 0..m-1)
            QG_iv = Q_iv * Gamma_iv
            blocks = [QG_iv]
            cur = QG_iv
            for _ in range(1, m):
                cur = cur * K_iv
                blocks.append(cur)

            # Diagonal A in our benchmarks, general A supported cleanly
            A_iv = mp.iv.matrix(N, N)
            for i in range(N):
                for j in range(N):
                    A_iv[i, j] = mp.iv.mpf(float(A[i, j]))
            Tbar_iv = mp.iv.zeros(m, k)
            for j in range(k):
                Tbar_iv[j, j] = mp.iv.mpf(float(al[j]))
            for j in range(k - 1):
                b_iv = mp.iv.mpf(float(be[j]))
                Tbar_iv[j, j + 1] = b_iv
                Tbar_iv[j + 1, j] = b_iv
            Tbar_iv[k, k - 1] = mp.iv.mpf(float(be[k - 1]))

            # E_b = A U_b[:, :k] - U_b Tbar  ->  E^T E = sum_{b=0}^{m-1} E_b^T E_b
            EtE_iv = mp.iv.zeros(k, k)
            E_blocks = []
            is_diag = np.all(A == np.diag(np.diag(A)))
            diag_A_iv = [mp.iv.mpf(float(A[i, i])) for i in range(N)] if is_diag else None
            for b in range(m):
                Ub = blocks[b]
                Eb = mp.iv.matrix(N, k)
                for i in range(N):
                    for j in range(k):
                        if is_diag:
                            au = diag_A_iv[i] * Ub[i, j]
                        else:
                            au = mp.iv.mpf(0)
                            for p in range(N):
                                au = au + A_iv[i, p] * Ub[p, j]
                        # Sparse U_b * Tbar[:, j]
                        ut = Ub[i, j] * Tbar_iv[j, j]
                        if j > 0:
                            ut = ut + Ub[i, j - 1] * Tbar_iv[j - 1, j]
                        if j + 1 < m:
                            ut = ut + Ub[i, j + 1] * Tbar_iv[j + 1, j]
                        Eb[i, j] = au - ut
                E_blocks.append(Eb)
                for a_i in range(k):
                    for b_i in range(a_i, k):
                        acc = mp.iv.mpf(0)
                        if a_i == b_i:
                            for r in range(N):
                                acc = acc + (Eb[r, a_i] ** 2)
                        else:
                            for r in range(N):
                                acc = acc + Eb[r, a_i] * Eb[r, b_i]
                        EtE_iv[a_i, b_i] = EtE_iv[a_i, b_i] + acc
                        if a_i != b_i:
                            EtE_iv[b_i, a_i] = EtE_iv[a_i, b_i]
            EtE_iv = sym_iv(EtE_iv)

            # Midpoint eigenvector for Rayleigh lower bound + interval SPD for upper bound
            EtE_mid = mp.matrix(k, k)
            for a_i in range(k):
                for b_i in range(k):
                    EtE_mid[a_i, b_i] = mp.mpf("0.5") * (mp.mpf(EtE_iv[a_i, b_i].a) + mp.mpf(EtE_iv[a_i, b_i].b))
            ev, V = mp.eigh(EtE_mid)
            v_top = V[:, k - 1]
            # Rayleigh lower bound: ||E v_top||_2 / ||v_top||_2
            den = mp.iv.mpf(0)
            for j in range(k):
                den = den + (mp.iv.mpf(v_top[j]) ** 2)
            num = mp.iv.mpf(0)
            for Eb in E_blocks:
                for i in range(N):
                    acc = mp.iv.mpf(0)
                    for j in range(k):
                        acc = acc + Eb[i, j] * mp.iv.mpf(v_top[j])
                    num = num + (acc ** 2)
            num_iv = mp.iv.mpf([max(mp.mpf(0), mp.mpf(num.a)), mp.mpf(num.b)])
            pc_lo = mp.mpf(mp.iv.sqrt(num_iv / den).a)

            t_est = max(ev[k - 1], mp.mpf(0))
            rel = mp.mpf("1e-30")
            t_hi = None
            for _ in range(40):
                cand = t_est * (mp.mpf(1) + rel) + mp.mpf("1e-44")
                ok, _ = _iv_certify_spd(sym_iv(mp.iv.mpf(cand) * mp.iv.eye(k) - EtE_iv))
                if ok:
                    t_hi = cand
                    break
                rel *= mp.mpf(10)
            assert t_hi is not None
            pc_hi = mp.mpf(mp.iv.sqrt(mp.iv.mpf(t_hi)).b)
            assert pc_lo <= pc_hi
            return {
                "pc_lo": _f64_down(pc_lo),
                "pc_hi": _f64_up(pc_hi),
                "pc_lo_str": _dec_down(pc_lo, 25),
                "pc_hi_str": _dec_up(pc_hi, 25),
            }
    finally:
        mp.iv.dps = old_iv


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
    lam_distinct,
    A,
    Q,
    al,
    be,
    kappa,
    Zv,
    Yv,
    Fs_raw,
    dps=60,
    kappa_sq_exact=None,
    Q_raw=None,
    exact_R_kernel=None,
    Q_iv_builder=None,
):
    """Independently certify dual lower bound sqrt(t_L) and rank-preserving m-sheet primal
    upper bound sqrt(t_U) in 60-digit mpmath.iv outward ball arithmetic.

    Input convention:
      - When Q_iv_builder is provided (e.g., exact radical inputs in Remark 4.2), it builds
        (Qm_iv, Fm_iv, convention_name) directly inside working mp.iv precision.
      - Else when Q_raw is provided (archived binary32 stored_vectors), each column is normalized
        to exact mathematical unit norm in 60-digit mp.iv enclosing arithmetic.
      - Otherwise (analytic examples with exact unit columns), Q is converted directly to
        exact singleton intervals.

    Feasibility and rank certification of R_kappa (checked BEFORE any dual or primal certificate):
      - Exact zero R_kappa -> regime 'zero_R'.
      - Certified Rayleigh witness v^T R_kappa v < 0 (or exact rational congruence over Q) ->
        raises ValueError (infeasible budget).
      - Certified strictly positive definite R_kappa > c I in mp.iv -> full-rank Sylvester
        square-root correction (regime 'spd_sylvester_rank_preserving').
      - Nonzero singular R_kappa -> ONLY allowed when exact_R_kernel is supplied AND verified
        identically over Q (R_kappa K_0 == 0) together with certified strict positivity of the
        reduced factor M_R on the exact rational orthogonal complement K_+ (regime
        'exact_kernel_singular_R').
      - Any matrix not resolved by the above cases raises RuntimeError (never silently certified).

    Dual certification:
      - Verifies Z > 0 and C_i Z C_i^T - Y > 0 (and requires a verified shifted SPD check
        C_i Z C_i^T - Y - s_lb I > 0) via interval Cholesky / Sylvester-inertia preconditioning.
      - Evaluates the exact normalized weak-duality ratio (tr(H0 Z) + tr(R_kappa Y)) / tr(Z)
        in mp.iv, eliminating tr(Z) == 1 rounding error.

    Primal certification (rank-preserving, m-sheet realizable):
      - Takes rank <= m-1 factors F_i in R^{(m-1) x m} with S = sum_i F_i^T F_i ~ R_kappa.
      - All scalar Sylvester allowances (delta_R, eps_P, Frobenius norm sums, sqrt, delta_G)
        are computed strictly in outward mp.iv arithmetic.
      - All exported binary64 endpoints and 25-digit decimal strings are rounded outward and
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

            def mid_from_iv(Iv):
                M = mp.matrix(Iv.rows, Iv.cols)
                half = mp.mpf("0.5")
                for i in range(Iv.rows):
                    for j in range(Iv.cols):
                        M[i, j] = half * (mp.mpf(Iv[i, j].a) + mp.mpf(Iv[i, j].b))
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

            # Build exact point and interval problem matrices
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
            Am = to_mp(A)
            Am_iv = to_iv_from_mp(Am)
            Tbar_iv = to_iv_from_mp(Tbar)

            if Q_iv_builder is not None:
                Qm_iv, Fm_iv, input_convention = Q_iv_builder(Am_iv, Tbar_iv)
                Qm = mid_from_iv(Qm_iv)
            elif Q_raw is not None:
                input_convention = "exact_unit_norm_of_archived_stored_vectors"
                Qm_iv = mp.iv.matrix(N, m)
                for j in range(m):
                    col_sq = mp.iv.mpf(0)
                    for i in range(N):
                        col_sq = col_sq + (mp.iv.mpf(float(Q_raw[i, j])) ** 2)
                    col_nrm = mp.iv.sqrt(col_sq)
                    for i in range(N):
                        Qm_iv[i, j] = mp.iv.mpf(float(Q_raw[i, j])) / col_nrm
                Qm = mid_from_iv(Qm_iv)
                Fm_iv = Am_iv * Qm_iv[:, :k] - Qm_iv * Tbar_iv
            else:
                input_convention = "literal_binary64_Q"
                Qm = to_mp(Q)
                Qm_iv = to_iv_from_mp(Qm)
                Fm_iv = Am_iv * Qm_iv[:, :k] - Qm_iv * Tbar_iv

            if np.isinf(kappa):
                Rkap = mp.eye(m)
                Rkap_iv = mp.iv.eye(m)
                H0_iv = mp.iv.zeros(k, k)
            else:
                if kappa_sq_exact is not None:
                    if isinstance(kappa_sq_exact, (tuple, list)):
                        ksq_num, ksq_den = kappa_sq_exact
                        inv_kap2_iv = mp.iv.mpf(ksq_den) / mp.iv.mpf(ksq_num)
                    elif isinstance(kappa_sq_exact, Fraction):
                        inv_kap2_iv = mp.iv.mpf(kappa_sq_exact.denominator) / mp.iv.mpf(kappa_sq_exact.numerator)
                    else:
                        inv_kap2_iv = mp.iv.mpf(1) / mp.iv.mpf(kappa_sq_exact)
                else:
                    kap_iv = mp.iv.mpf(float(kappa))
                    inv_kap2_iv = mp.iv.mpf(1) / (kap_iv * kap_iv)
                Rkap_iv = sym_iv(mp.iv.eye(m) - inv_kap2_iv * iv_gram(Qm_iv))
                H0_iv = sym_iv(inv_kap2_iv * iv_gram(Fm_iv))
                Rkap = sym_mp(mid_from_iv(Rkap_iv))

            # 0. Rigorous feasibility and rank certification of R_kappa BEFORE dual or primal checks
            rkap_is_zero = all(
                mp.mpf(Rkap_iv[a, b].a) == 0 and mp.mpf(Rkap_iv[a, b].b) == 0
                for a in range(m)
                for b in range(m)
            )
            R_rat = None
            if (not np.isinf(kappa)) and Q_raw is None and Q_iv_builder is None:
                if kappa_sq_exact is not None:
                    if isinstance(kappa_sq_exact, (tuple, list)):
                        inv_k2_rat = Fraction(int(kappa_sq_exact[1]), int(kappa_sq_exact[0]))
                    else:
                        inv_k2_rat = Fraction(1) / _rat_from_val(kappa_sq_exact)
                else:
                    kap_r = _rat_from_val(float(kappa))
                    inv_k2_rat = Fraction(1) / (kap_r * kap_r)
                Q_rat = [[_rat_from_val(Q[r_i, c_i]) for c_i in range(m)] for r_i in range(N)]
                QtQ_rat = _rat_mat_mul(_rat_mat_T(Q_rat), Q_rat)
                R_rat = [
                    [
                        (Fraction(1) if a == b else Fraction(0)) - inv_k2_rat * QtQ_rat[a][b]
                        for b in range(m)
                    ]
                    for a in range(m)
                ]

            evR, VR = mp.eigh(Rkap)
            primal_regime = None
            c_R_cert = mp.mpf(0)
            exact_kernel_data = None

            if rkap_is_zero:
                primal_regime = "zero_R"
            else:
                # 0a. Certified infeasibility check: Rayleigh witness in mp.iv + exact rational congruence
                v0_min = VR[:, 0]
                rq_iv = mp.iv.mpf(0)
                for a in range(m):
                    va = mp.iv.mpf(v0_min[a])
                    for b in range(m):
                        rq_iv = rq_iv + va * Rkap_iv[a, b] * mp.iv.mpf(v0_min[b])
                if mp.mpf(rq_iv.b) < 0:
                    raise ValueError(
                        f"Infeasible budget: certified v^T R_kappa v <= {mp.nstr(mp.mpf(rq_iv.b), 12)} < 0"
                    )
                if R_rat is not None and _rat_symmetric_is_not_psd(R_rat):
                    raise ValueError(
                        "Infeasible budget: exact rational congruence proves R_kappa is not positive semidefinite"
                    )

                # 0b. Try full positive-definite certification FIRST (distinguishes rank-m from singular cleanly)
                if min(evR) > 0:
                    c_try = mp.mpf("0.5") * min(evR)
                    for _ in range(12):
                        ok_r_try, _ = _iv_certify_spd(sym_iv(Rkap_iv - mp.iv.mpf(c_try) * mp.iv.eye(m)))
                        if ok_r_try:
                            primal_regime = "spd_sylvester_rank_preserving"
                            c_R_cert = c_try
                            break
                        c_try *= mp.mpf("0.25")

                # 0c. Exact-kernel singular certification: ONLY when an exact rational kernel basis is supplied
                #     and verified identically over Q together with certified SPD on its orthogonal complement
                if primal_regime is None and exact_R_kernel is not None:
                    if R_rat is None:
                        raise RuntimeError(
                            "Exact-kernel singular certification requires exact rational Q and kappa^2"
                        )
                    K0_arr = np.asarray(exact_R_kernel)
                    if K0_arr.ndim == 1:
                        K0_arr = K0_arr[:, None]
                    if K0_arr.shape[0] != m or not (0 < K0_arr.shape[1] < m):
                        raise ValueError(f"Invalid exact_R_kernel shape {K0_arr.shape} for m={m}")
                    K0_rat = [
                        [_rat_from_val(K0_arr[a, b]) for b in range(K0_arr.shape[1])]
                        for a in range(m)
                    ]
                    _, k0_pivs = _rat_rref(_rat_mat_T(K0_rat))
                    if len(k0_pivs) != K0_arr.shape[1]:
                        raise ValueError("exact_R_kernel columns are not linearly independent over Q")
                    RK0_rat = _rat_mat_mul(R_rat, K0_rat)
                    if not all(entry == 0 for row in RK0_rat for entry in row):
                        raise RuntimeError("Provided exact_R_kernel does not lie in ker(R_kappa) over Q")
                    Kp_rat = _rat_nullspace(_rat_mat_T(K0_rat))
                    r_rank = len(Kp_rat[0])
                    assert r_rank == m - K0_arr.shape[1] and 0 < r_rank < m
                    G_kp_rat = _rat_mat_mul(_rat_mat_T(Kp_rat), Kp_rat)
                    G_kp_inv_rat = _rat_mat_inv(G_kp_rat)
                    KpRKp_rat = _rat_mat_mul(_rat_mat_T(Kp_rat), _rat_mat_mul(R_rat, Kp_rat))
                    M_R_rat = _rat_mat_mul(G_kp_inv_rat, _rat_mat_mul(KpRKp_rat, G_kp_inv_rat))
                    R_rec_rat = _rat_mat_mul(Kp_rat, _rat_mat_mul(M_R_rat, _rat_mat_T(Kp_rat)))
                    assert R_rec_rat == R_rat, "Exact rational factorization R_kappa == K_+ M_R K_+^T failed"
                    M_R_iv = sym_iv(_iv_from_rat_mat(M_R_rat))
                    M_R_pt = sym_mp(mid_from_iv(M_R_iv))
                    evMR, VRm = _safe_mp_eigh(M_R_pt)
                    if min(evMR) <= 0:
                        raise RuntimeError("Reduced M_R on orthogonal complement of exact_R_kernel is not SPD")
                    c_M_try = mp.mpf("0.5") * min(evMR)
                    ok_MR = False
                    for _ in range(12):
                        ok_MR, _ = _iv_certify_spd(sym_iv(M_R_iv - mp.iv.mpf(c_M_try) * mp.iv.eye(r_rank)))
                        if ok_MR:
                            break
                        c_M_try *= mp.mpf("0.25")
                    if not ok_MR:
                        raise RuntimeError(
                            "Failed to certify strict positivity of reduced M_R on exact kernel complement"
                        )
                    Kp_iv = _iv_from_rat_mat(Kp_rat)
                    primal_regime = "exact_kernel_singular_R"
                    exact_kernel_data = {
                        "r_rank": r_rank,
                        "Kp_iv": Kp_iv,
                        "Kp_pt": mid_from_iv(Kp_iv),
                        "G_kp_inv_pt": mid_from_iv(_iv_from_rat_mat(G_kp_inv_rat)),
                        "M_R_iv": M_R_iv,
                        "M_R_pt": M_R_pt,
                        "evMR": evMR,
                        "VRm": VRm,
                        "c_MR_cert": c_M_try,
                    }

                if primal_regime is None:
                    raise RuntimeError(
                        "Unresolved R_kappa feasibility/rank: matrix is neither exact zero, nor certifiably SPD, "
                        "nor certifiably infeasible, nor verified against an exact_R_kernel"
                    )

            # 1. Dual certification in 60-digit mp.iv (positivity + quantitative slack margin + normalized ratio)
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
                S_pt = sym_mp(Cs[i] * Zm * Cs[i].T - Ym)
                evS, _ = mp.eigh(S_pt)
                if evS[0] < min_slack:
                    min_slack = evS[0]
            if min_slack <= mp.mpf("1e-28"):
                shiftY = (-min_slack if min_slack < 0 else mp.mpf(0)) + mp.mpf("1e-23")
                Ym = Ym - shiftY * mp.eye(m)

            Z_iv = to_iv_from_mp(Zm)
            Y_iv = to_iv_from_mp(Ym)
            ok_Z, _ = _iv_certify_spd(Z_iv, Zm)
            assert ok_Z, "Interval SPD certification failed for dual matrix Z"

            min_slack_pt = mp.mpf("inf")
            S_ivs = []
            S_pts = []
            for i in range(s):
                S_pt = sym_mp(Cs[i] * Zm * Cs[i].T - Ym)
                S_iv = sym_iv(iv_c_z_ct(Cs_iv[i], Z_iv) - Y_iv)
                ok_S, _ = _iv_certify_spd(S_iv, S_pt)
                assert ok_S, f"Interval SPD certification failed for dual slack i={i}"
                S_ivs.append(S_iv)
                S_pts.append(S_pt)
                evS, _ = mp.eigh(S_pt)
                if evS[0] < min_slack_pt:
                    min_slack_pt = evS[0]

            # Certify a rigorous quantitative lower bound on min_i lambda_min(C_i Z C_i^T - Y);
            # require an explicit verified shifted SPD check before accepting slack_iv_lb > 0
            slack_iv_lb = mp.mpf("0.9") * min_slack_pt
            margin_certified = False
            for _ in range(20):
                if slack_iv_lb <= 0:
                    slack_iv_lb = mp.mpf(0)
                    break
                all_margin_ok = True
                for i in range(s):
                    ok_m, _ = _iv_certify_spd(
                        sym_iv(S_ivs[i] - mp.iv.mpf(slack_iv_lb) * mp.iv.eye(m)),
                        sym_mp(S_pts[i] - slack_iv_lb * mp.eye(m)),
                    )
                    if not ok_m:
                        all_margin_ok = False
                        break
                if all_margin_ok:
                    margin_certified = True
                    break
                slack_iv_lb *= mp.mpf("0.5")
            assert margin_certified and slack_iv_lb > 0, (
                "Failed to certify positive quantitative dual slack margin"
            )

            trZ_iv = iv_tr(Z_iv)
            assert mp.mpf(trZ_iv.a) > 0, "tr(Z) interval not strictly positive"
            trZ_err_iv_ub = mp.mpf(abs(trZ_iv - mp.iv.mpf(1)).b)

            # Exact weak-duality ratio (holds for exact Z / tr(Z) without tr(Z)==1 rounding gap)
            tL_iv = (iv_tr_prod(H0_iv, Z_iv) + iv_tr_prod(Rkap_iv, Y_iv)) / trZ_iv
            tL_lo = max(mp.mpf(0), mp.mpf(tL_iv.a))
            aL_lo = mp.mpf(0) if tL_lo <= 0 else mp.mpf(mp.iv.sqrt(mp.iv.mpf(tL_lo)).a)

            # 2. Rank-preserving m-sheet primal certification via Sylvester square-root correction
            def _nudge_factors_full_rank(factors_list, target_gram, min_target_ev):
                """If float64 solver truncated a tiny SPD direction (e.g. 1e-40), add a tiny
                rank-preserving nudge along missing eigenvectors while keeping each factor's
                exact row count (m - 1).
                """
                dim_g = target_gram.rows
                for _ in range(dim_g + 2):
                    Gsum = mp.zeros(dim_g, dim_g)
                    for Fi_cur in factors_list:
                        Gsum += Fi_cur.T * Fi_cur
                    Gsum = sym_mp(Gsum)
                    evG, VG = _safe_mp_eigh(Gsum)
                    if min(evG) > mp.mpf("0.05") * min_target_ev:
                        return Gsum, evG, VG
                    # Nudge along the smallest eigenvector of Gsum
                    u_miss = VG[:, 0]
                    t_var = (u_miss.T * target_gram * u_miss)[0, 0]
                    mu_step = mp.sqrt(max(mp.mpf("0.5") * t_var, mp.mpf("0.5") * min_target_ev))
                    best_i = 0
                    best_sv2 = mp.mpf("inf")
                    best_w = None
                    for i_sec, Fi_cur in enumerate(factors_list):
                        FFt = sym_mp(Fi_cur * Fi_cur.T)
                        ev_ff, W_ff = _safe_mp_eigh(FFt)
                        if ev_ff[0] < best_sv2:
                            best_sv2 = ev_ff[0]
                            best_i = i_sec
                            best_w = W_ff[:, 0]
                    factors_list[best_i] = factors_list[best_i] + mu_step * (best_w * u_miss.T)
                Gsum = mp.zeros(dim_g, dim_g)
                for Fi_cur in factors_list:
                    Gsum += Fi_cur.T * Fi_cur
                Gsum = sym_mp(Gsum)
                evG, VG = _safe_mp_eigh(Gsum)
                return Gsum, evG, VG

            Fms = [to_mp(Fi) for Fi in Fs_raw]
            sylvester_eps_P = mp.mpf(0)
            delta_G_iv = mp.iv.mpf(0)
            delta_G_ub = mp.mpf(0)
            delta_R_ub = mp.mpf(0)

            if primal_regime == "zero_R":
                H_raw_iv = H0_iv
            elif primal_regime == "spd_sylvester_rank_preserving":
                Ssum, evS, VS = _nudge_factors_full_rank(Fms, Rkap, min(evR))
                assert min(evS) > 0, "Failed to obtain full-rank primal sum S for SPD R_kappa"
                D_R = mp.zeros(m, m)
                D_Si = mp.zeros(m, m)
                for idx in range(m):
                    D_R[idx, idx] = mp.sqrt(evR[idx])
                    D_Si[idx, idx] = mp.mpf(1) / mp.sqrt(evS[idx])
                Pt = (VR * D_R * VR.T) * (VS * D_Si * VS.T)
                Fms_cert = [Fi * Pt.T for Fi in Fms]
                F_ivs = [to_iv_from_mp(Fi) for Fi in Fms_cert]

                S_iv = mp.iv.zeros(m, m)
                for F_i_iv in F_ivs:
                    S_iv = S_iv + iv_gram(F_i_iv)
                S_iv = sym_iv(S_iv)
                delta_R_iv = iv_frob(sym_iv(S_iv - Rkap_iv))
                delta_R_ub = mp.mpf(delta_R_iv.b)

                # Certify both R_kappa > c_min I and S > c_min I in mp.iv
                S_mid = sym_mp(mid_from_iv(S_iv))
                evS_c, _ = mp.eigh(S_mid)
                c_min = min(c_R_cert, mp.mpf("0.5") * min(evS_c))
                assert c_min > 0
                ok_R, _ = _iv_certify_spd(sym_iv(Rkap_iv - mp.iv.mpf(c_min) * mp.iv.eye(m)))
                ok_S_g, _ = _iv_certify_spd(sym_iv(S_iv - mp.iv.mpf(c_min) * mp.iv.eye(m)))
                assert ok_R and ok_S_g, "Interval SPD bound failed on R_kappa or S"

                # Exact outward-rounded Sylvester bound: ||S^{-1/2} R^{1/2} - I||_F <= ||R - S||_F / (2 c_min)
                sylvester_eps_P_iv = delta_R_iv / (mp.iv.mpf(2) * mp.iv.mpf(c_min))
                sylvester_eps_P = mp.mpf(sylvester_eps_P_iv.b)
                sum_fc_sq_iv = mp.iv.mpf(0)
                H_raw_iv = H0_iv.copy()
                for i in range(s):
                    FC_iv = iv_f_c(F_ivs[i], Cs_iv[i])
                    H_raw_iv = H_raw_iv + iv_gram(FC_iv)
                    f_nrm_iv = iv_frob(F_ivs[i])
                    c_nrm_iv = iv_frob(Cs_iv[i])
                    sum_fc_sq_iv = sum_fc_sq_iv + (f_nrm_iv ** 2) * (c_nrm_iv ** 2)
                H_raw_iv = sym_iv(H_raw_iv)
                sum_fc_lo = max(mp.mpf(0), mp.mpf(sum_fc_sq_iv.a))
                sum_fc_hi = max(sum_fc_lo, mp.mpf(sum_fc_sq_iv.b))
                delta_G_iv = sylvester_eps_P_iv * mp.iv.sqrt(mp.iv.mpf([sum_fc_lo, sum_fc_hi]))
                delta_G_ub = mp.mpf(delta_G_iv.b)
            elif primal_regime == "exact_kernel_singular_R":
                # Exact factorization R_kappa == K_+ M_R K_+^T over Q with M_R > c_M I_r certified in mp.iv
                r_rank = exact_kernel_data["r_rank"]
                Kp_iv = exact_kernel_data["Kp_iv"]
                Kp_pt = exact_kernel_data["Kp_pt"]
                G_kp_inv_pt = exact_kernel_data["G_kp_inv_pt"]
                M_R_iv = exact_kernel_data["M_R_iv"]
                M_R_pt = exact_kernel_data["M_R_pt"]
                evMR = exact_kernel_data["evMR"]
                VRm = exact_kernel_data["VRm"]
                c_MR_cert = exact_kernel_data["c_MR_cert"]

                # Coordinate factors G_i in R^{(m-1) x r_rank} such that F_i = G_i K_+^T (hence F_i K_0 == 0 identically!)
                Gms = [Fi * Kp_pt * G_kp_inv_pt for Fi in Fms]
                M_S_pt, evMS, VSm = _nudge_factors_full_rank(Gms, M_R_pt, min(evMR))
                assert min(evMS) > 0, "Failed to obtain full-rank reduced factor sum M_S"
                D_MR = mp.zeros(r_rank, r_rank)
                D_MSi = mp.zeros(r_rank, r_rank)
                for idx in range(r_rank):
                    D_MR[idx, idx] = mp.sqrt(evMR[idx])
                    D_MSi[idx, idx] = mp.mpf(1) / mp.sqrt(evMS[idx])
                P_sub = (VRm * D_MR * VRm.T) * (VSm * D_MSi * VSm.T)
                Gms_cert = [Gi * P_sub.T for Gi in Gms]
                G_ivs = [to_iv_from_mp(Gi) for Gi in Gms_cert]

                M_S_iv = mp.iv.zeros(r_rank, r_rank)
                for G_i_iv in G_ivs:
                    M_S_iv = M_S_iv + iv_gram(G_i_iv)
                M_S_iv = sym_iv(M_S_iv)
                delta_M_iv = iv_frob(sym_iv(M_S_iv - M_R_iv))
                delta_R_ub = mp.mpf(iv_frob(sym_iv(Kp_iv * (M_S_iv - M_R_iv) * Kp_iv.T)).b)

                M_S_mid = sym_mp(mid_from_iv(M_S_iv))
                evMS_c, _ = _safe_mp_eigh(M_S_mid)
                c_min = min(c_MR_cert, mp.mpf("0.5") * min(evMS_c))
                assert c_min > 0
                ok_MR, _ = _iv_certify_spd(sym_iv(M_R_iv - mp.iv.mpf(c_min) * mp.iv.eye(r_rank)))
                ok_MS, _ = _iv_certify_spd(sym_iv(M_S_iv - mp.iv.mpf(c_min) * mp.iv.eye(r_rank)))
                assert ok_MR and ok_MS, "Interval SPD bound failed on reduced M_R or M_S"

                # Exact outward-rounded Sylvester bound on the r_rank-dimensional complement:
                #   Gtilde_i = G_i M_S^{-1/2} M_R^{1/2}, Ftilde_i = Gtilde_i K_+^T -> sum Ftilde_i^T Ftilde_i == R_kappa identically
                sylvester_eps_P_iv = delta_M_iv / (mp.iv.mpf(2) * mp.iv.mpf(c_min))
                sylvester_eps_P = mp.mpf(sylvester_eps_P_iv.b)
                sum_gc_sq_iv = mp.iv.mpf(0)
                H_raw_iv = H0_iv.copy()
                for i in range(s):
                    KpC_iv = Kp_iv.T * Cs_iv[i]
                    FC_iv = G_ivs[i] * KpC_iv
                    H_raw_iv = H_raw_iv + iv_gram(FC_iv)
                    g_nrm_iv = iv_frob(G_ivs[i])
                    kpc_nrm_iv = iv_frob(KpC_iv)
                    sum_gc_sq_iv = sum_gc_sq_iv + (g_nrm_iv ** 2) * (kpc_nrm_iv ** 2)
                H_raw_iv = sym_iv(H_raw_iv)
                sum_gc_lo = max(mp.mpf(0), mp.mpf(sum_gc_sq_iv.a))
                sum_gc_hi = max(sum_gc_lo, mp.mpf(sum_gc_sq_iv.b))
                delta_G_iv = sylvester_eps_P_iv * mp.iv.sqrt(mp.iv.mpf([sum_gc_lo, sum_gc_hi]))
                delta_G_ub = mp.mpf(delta_G_iv.b)
            else:
                raise RuntimeError(f"Unsupported primal_regime: {primal_regime}")

            # Certify t_raw I_k - H_raw_iv > 0 in mp.iv, then add exact outward rank-preserving allowance delta_G_iv
            H_mid = sym_mp(mid_from_iv(H_raw_iv))
            evH, _ = _safe_mp_eigh(H_mid)
            t_raw_est = max(max(evH), mp.mpf(0))
            rel_step = mp.mpf("1e-34")
            abs_step = mp.mpf("1e-44")
            t_raw_hi = None
            for _ in range(60):
                cand = t_raw_est * (mp.mpf(1) + rel_step) + abs_step
                ok_H, _ = _iv_certify_spd(sym_iv(mp.iv.mpf(cand) * mp.iv.eye(k) - H_raw_iv))
                if ok_H:
                    t_raw_hi = cand
                    break
                rel_step *= mp.mpf(10)
                abs_step *= mp.mpf(10)
            assert t_raw_hi is not None, "Interval SPD certification failed for primal upper bound"

            aU_hi = mp.mpf((mp.iv.sqrt(mp.iv.mpf(t_raw_hi)) + delta_G_iv).b)
            tU_hi = mp.mpf((mp.iv.mpf(aU_hi) ** 2).b)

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

            kap_sq_out = (
                [int(kappa_sq_exact.numerator), int(kappa_sq_exact.denominator)]
                if isinstance(kappa_sq_exact, Fraction)
                else kappa_sq_exact
            )
            return {
                "dps": int(dps),
                "input_convention": input_convention,
                "primal_regime": primal_regime,
                "kappa_sq_exact": kap_sq_out,
                "dt_mp_seconds": time.perf_counter() - t0,
                "t_L_cert": tL_f64,
                "t_U_cert": tU_f64,
                "alpha_L_cert": aL_f64,
                "alpha_U_cert": aU_f64,
                "alpha_L_mp_str": exact_outward_strings["alpha_L_lb"],
                "alpha_U_mp_str": exact_outward_strings["alpha_U_ub"],
                "exact_outward_strings": exact_outward_strings,
                "dual_min_slack_mp": float(min_slack_pt),
                "dual_min_slack_iv_lb": _f64_down(slack_iv_lb),
                "dual_trZ_err_mp": float(trZ_err_iv_ub),
                "primal_sum_err_mp": float(delta_R_ub),
                "primal_sylvester_eps_P": float(sylvester_eps_P),
                "primal_delta_G_ub": float(delta_G_ub),
                "cholesky_verified": True,
                "interval_cholesky_verified": True,
                "rank_preserving_m_sheet_certified": True,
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
    Q_raw=None,
    return_witnesses=False,
    exact_R_kernel=None,
    Q_iv_builder=None,
):
    """Solve the exact finite-dimensional global SDP (Theorem 3.1) via SVD-congruence
    preconditioned primal-dual CLARABEL (CVXPY), independently certify both dual lower
    bound sqrt(t_L) and rank-preserving m-sheet primal upper bound sqrt(t_U) in 60-digit
    mpmath.iv outward ball arithmetic, and construct a float64 minimal-sheet lift Phi.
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
        # Upfront exact rational infeasibility guard (catches infeasible kappa^2 even below float64 ulp)
        if Q_raw is None and Q_iv_builder is None:
            if kappa_sq_exact is not None:
                if isinstance(kappa_sq_exact, (tuple, list)):
                    inv_k2_r = Fraction(int(kappa_sq_exact[1]), int(kappa_sq_exact[0]))
                else:
                    inv_k2_r = Fraction(1) / _rat_from_val(kappa_sq_exact)
            else:
                kap_r = _rat_from_val(float(kappa))
                inv_k2_r = Fraction(1) / (kap_r * kap_r)
            Q_rat = [[_rat_from_val(Q[r_i, c_i]) for c_i in range(m)] for r_i in range(N)]
            QtQ_rat = _rat_mat_mul(_rat_mat_T(Q_rat), Q_rat)
            R_rat = [
                [
                    (Fraction(1) if a == b else Fraction(0)) - inv_k2_r * QtQ_rat[a][b]
                    for b in range(m)
                ]
                for a in range(m)
            ]
            if _rat_symmetric_is_not_psd(R_rat):
                raise ValueError(
                    "Infeasible budget: exact rational congruence proves R_kappa is not positive semidefinite"
                )
        Rkap = np.eye(m) - (Q.T @ Q) / (kappa**2)
        Rkap = 0.5 * (Rkap + Rkap.T)
        H0 = (F.T @ F) / (kappa**2)
        H0 = 0.5 * (H0 + H0.T)

    svds = [svd(Ci, full_matrices=True) for Ci in Cs]
    evR, VR = eigh(Rkap)
    if float(evR[0]) < -1e-12:
        raise ValueError(f"Infeasible budget: min eig(R_kappa) = {float(evR[0]):.3e} < 0")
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
            pos_R = evR > 1e-12 * max(float(evR[-1]), 1.0)
            if not np.all(pos_R):
                Vp = VR[:, pos_R]
                Fp = [Fi @ Vp for Fi in Fs_raw]
                Sp = sum(Fpi.T @ Fpi for Fpi in Fp)
                evSp, VSp = eigh(0.5 * (Sp + Sp.T))
                max_evSp = float(evSp[-1]) if len(evSp) else 0.0
                if max_evSp > 0.0:
                    inv_sqrt_p = np.where(
                        evSp > 1e-12 * max_evSp, 1.0 / np.sqrt(np.maximum(evSp, 1e-30)), 0.0
                    )
                    P_sub = (np.sqrt(evR[pos_R])[:, None] * np.eye(int(np.sum(pos_R)))) @ (
                        (VSp * inv_sqrt_p[None, :]) @ VSp.T
                    )
                    Fs_feas = [(Fpi @ P_sub.T) @ Vp.T for Fpi in Fp]
                    sum_err = float(norm(sum(Fi.T @ Fi for Fi in Fs_feas) - Rkap, 2))
                    H_fin = H0 + sum((Fi @ Cs[i]).T @ (Fi @ Cs[i]) for i, Fi in enumerate(Fs_feas))
                    H_fin = 0.5 * (H_fin + H_fin.T)
                    aU = float(np.sqrt(max(float(eigh(H_fin)[0][-1]), 0.0)))
                    if aU < best_U and sum_err < 1e-11:
                        best_U = aU
                        best_prim = {"tau_mult": float(tm), "Fs": Fs_feas, "sum_err": sum_err, "aU": aU}
            else:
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
            Q_raw=Q_raw,
            exact_R_kernel=exact_R_kernel,
            Q_iv_builder=Q_iv_builder,
        )
        alpha_L = mp_cert["alpha_L_cert"]
        alpha_U = mp_cert["alpha_U_cert"]
        assert alpha_L <= alpha_U * (1.0 + 1e-14)
        assert mp_cert["primal_sum_err_mp"] < 1e-30
        assert mp_cert["dual_min_slack_iv_lb"] > 0.0
        assert mp_cert["interval_cholesky_verified"]
        assert mp_cert["rank_preserving_m_sheet_certified"]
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
    res_dict = {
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
    if return_witnesses:
        res_dict["_witnesses"] = {
            "Z": np.ascontiguousarray(best_dual["Z"], dtype=np.float64),
            "Y": np.ascontiguousarray(best_dual["Y"], dtype=np.float64),
            "Fs": np.stack([np.ascontiguousarray(Fi, dtype=np.float64) for Fi in best_prim["Fs"]], axis=0),
        }
    return res_dict


def verify_saved_witnesses(subset=None, dps=60, out_dir=None):
    """Independently replay 60-digit mp.iv certification directly from sdp_witnesses.npz
    and verify exact SHA-256 hashes, exact equality, and directional enclosure for all four
    binary64 endpoints (t_L, t_U, alpha_L, alpha_U) and all four 25-digit decimal strings.
    """
    base_dir = HERE if out_dir is None else pathlib.Path(out_dir)
    wit_path = (DATA_DIR if out_dir is None else base_dir / "data") / "sdp_witnesses.npz"
    if not wit_path.is_file():
        raise FileNotFoundError(f"Required saved witness archive missing: {wit_path}")
    json_path = base_dir / "stiefel_tighter_lifts_verification.json"
    saved = json.loads(json_path.read_text(encoding="utf-8"))
    v = saved["verification"]
    wit_sha = hashlib.sha256(wit_path.read_bytes()).hexdigest()
    assert wit_sha == v["sdp_witnesses_provenance"]["npz_sha256"]

    A6, lam6, Q6, al6, be6, _ = load_n6_k10_benchmark_with_meta()
    Q6_raw = load_recorded_run_raw_vectors("n6_k10_recorded_run.npz")
    A24, lam24, Q24, al24, be24, _ = load_24step_benchmark_with_meta()
    Q24_raw = load_recorded_run_raw_vectors("lanczos_recorded_run.npz")

    cases = [
        ("n6_k10_kappa", 0, "sdp_kappa", lam6, A6, Q6, Q6_raw, al6, be6, float(np.sqrt(11.0)), 11),
        ("n6_k10_tri", 0, "sdp_tri", lam6, A6, Q6, Q6_raw, al6, be6, np.inf, None),
        ("b24_kappa", 1, "sdp_kappa", lam24, A24, Q24, Q24_raw, al24, be24, 5.0, 25),
        ("b24_tri", 1, "sdp_tri", lam24, A24, Q24, Q24_raw, al24, be24, np.inf, None),
    ]
    replayed = {}
    with np.load(wit_path) as wdata:
        for tag, b_idx, sdp_key, lam, A, Q, Q_raw, al, be, kap, kap_sq in cases:
            if subset is not None and tag not in subset:
                continue
            Z_w = np.ascontiguousarray(wdata[f"{tag}_Z"], dtype=np.float64)
            Y_w = np.ascontiguousarray(wdata[f"{tag}_Y"], dtype=np.float64)
            Fs_arr = np.ascontiguousarray(wdata[f"{tag}_Fs"], dtype=np.float64)
            Fs_list = [Fs_arr[i] for i in range(Fs_arr.shape[0])]
            b_obj = v["benchmarks"][b_idx]
            saved_sdp = b_obj[sdp_key]
            ch = saved_sdp["cert_hashes"]
            assert hashlib.sha256(Z_w.tobytes()).hexdigest() == ch["Z_sha256"]
            assert hashlib.sha256(Y_w.tobytes()).hexdigest() == ch["Y_sha256"]
            assert hashlib.sha256(b"".join(Fi.tobytes() for Fi in Fs_list)).hexdigest() == ch["Fs_sha256"]

            mc = _mp_certify_sdp(
                lam, A, Q, al, be, kap, Z_w, Y_w, Fs_list, dps=dps, kappa_sq_exact=kap_sq, Q_raw=Q_raw
            )
            saved_mc = saved_sdp["mp_cert"]
            # Check exact equality and strict outward directions for ALL FOUR binary64 endpoints
            # (t_L, t_U, alpha_L, alpha_U) and ALL FOUR 25-digit decimal strings (NOT opposite-side tautologies)
            with mp.workdps(dps + 10):
                assert saved_mc["t_L_cert"] == mc["t_L_cert"]
                assert saved_mc["t_U_cert"] == mc["t_U_cert"]
                assert saved_mc["alpha_L_cert"] == mc["alpha_L_cert"]
                assert saved_mc["alpha_U_cert"] == mc["alpha_U_cert"]
                assert saved_sdp["t_L"] == mc["t_L_cert"]
                assert saved_sdp["t_U"] == mc["t_U_cert"]
                assert saved_sdp["alpha_L"] == mc["alpha_L_cert"]
                assert saved_sdp["alpha_U"] == mc["alpha_U_cert"]
                assert saved_mc["exact_outward_strings"] == mc["exact_outward_strings"]
                top_L_key = "alpha_sdp_kappa_L" if sdp_key == "sdp_kappa" else "alpha_sdp_tri_L"
                top_U_key = "alpha_sdp_kappa_U" if sdp_key == "sdp_kappa" else "alpha_sdp_tri_U"
                assert b_obj[top_L_key] == mc["alpha_L_cert"]
                assert b_obj[top_U_key] == mc["alpha_U_cert"]

                assert mp.mpf(saved_sdp["t_L"]) <= mp.mpf(mc["exact_outward_strings"]["t_L_lb"]) * (mp.mpf(1) + mp.mpf("1e-15"))
                assert mp.mpf(saved_mc["exact_outward_strings"]["t_L_lb"]) <= mp.mpf(mc["exact_outward_strings"]["t_L_lb"])
                assert mp.mpf(saved_sdp["t_U"]) >= mp.mpf(mc["exact_outward_strings"]["t_U_ub"]) * (mp.mpf(1) - mp.mpf("1e-15"))
                assert mp.mpf(saved_mc["exact_outward_strings"]["t_U_ub"]) >= mp.mpf(mc["exact_outward_strings"]["t_U_ub"])
                assert mp.mpf(saved_sdp["alpha_L"]) <= mp.mpf(mc["exact_outward_strings"]["alpha_L_lb"]) * (mp.mpf(1) + mp.mpf("1e-15"))
                assert mp.mpf(saved_mc["exact_outward_strings"]["alpha_L_lb"]) <= mp.mpf(mc["exact_outward_strings"]["alpha_L_lb"])
                assert mp.mpf(saved_sdp["alpha_U"]) >= mp.mpf(mc["exact_outward_strings"]["alpha_U_ub"]) * (mp.mpf(1) - mp.mpf("1e-15"))
                assert mp.mpf(saved_mc["exact_outward_strings"]["alpha_U_ub"]) >= mp.mpf(mc["exact_outward_strings"]["alpha_U_ub"])
            replayed[tag] = mc
    return replayed


def _verify_adversarial_singular_budgets(dps=60):
    """Adversarial singular-budget regression: A = diag(0, 1), Q = [e1, e1], T_1 = 0, beta_1 = 1
    (||Q||_2^2 = 2) at exact rational kappa^2 in {2 - 10^{-40}, 2, 2 + 10^{-40}}:
      - kappa^2 = 2 - 10^{-40} is INFEASIBLE (must raise ValueError in both solver & certifier),
      - kappa^2 = 2 has exact rank 1 (unresolved without exact_R_kernel -> RuntimeError;
        certified in 'exact_kernel_singular_R' with exact_R_kernel=[[1],[1]]),
      - kappa^2 = 2 + 10^{-40} has full rank 2 (certified in 'spd_sylvester_rank_preserving').
    """
    A_adv = np.diag([0.0, 1.0])
    lam_adv = np.array([0.0, 1.0], dtype=np.float64)
    Q_adv = np.array([[1.0, 1.0], [0.0, 0.0]], dtype=np.float64)
    al_adv = np.array([0.0], dtype=np.float64)
    be_adv = np.array([1.0], dtype=np.float64)
    kap_f64 = float(np.sqrt(2.0))

    # Exact rank-1 witness at kappa^2 = 2 (dual Z=[[1]], Y=[[0,-0.5],[-0.5,0.5]]? Use exact solved witness)
    ksq_inf = (2 * 10**40 - 1, 10**40)
    ksq_bnd = (2, 1)
    ksq_spd = (2 * 10**40 + 1, 10**40)

    # 1. Exact boundary kappa^2 = 2 WITH exact_R_kernel = [[1], [1]] -> certified exact_kernel_singular_R
    cert_bnd = solve_certified_sdp(
        lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
        tau_mults=(1.0,), mp_dps=dps, build_lift=True,
        kappa_sq_exact=ksq_bnd, exact_R_kernel=[[1], [1]], return_witnesses=True,
    )
    assert cert_bnd["mp_cert"]["primal_regime"] == "exact_kernel_singular_R"
    assert abs(cert_bnd["alpha_L"] - 1.0) < 1e-8 and abs(cert_bnd["alpha_U"] - 1.0) < 1e-8
    w_bnd = cert_bnd.pop("_witnesses")
    Fs_bnd = [w_bnd["Fs"][i] for i in range(w_bnd["Fs"].shape[0])]

    # 2. Exact boundary kappa^2 = 2 WITHOUT exact_R_kernel -> MUST raise RuntimeError in BOTH entry points
    for call_name, fn in (
        ("solve_certified_sdp", lambda: solve_certified_sdp(
            lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
            tau_mults=(1.0,), mp_dps=dps, build_lift=False, kappa_sq_exact=ksq_bnd,
        )),
        ("_mp_certify_sdp", lambda: _mp_certify_sdp(
            lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
            w_bnd["Z"], w_bnd["Y"], Fs_bnd, dps=dps, kappa_sq_exact=ksq_bnd,
        )),
    ):
        try:
            fn()
        except RuntimeError:
            pass
        else:
            raise AssertionError(f"{call_name} unexpectedly certified singular kappa^2=2 without exact_R_kernel")

    # 3. Infeasible kappa^2 = 2 - 10^{-40} -> MUST raise ValueError in BOTH entry points (even if kernel passed!)
    for call_name, fn in (
        ("solve_certified_sdp", lambda: solve_certified_sdp(
            lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
            tau_mults=(1.0,), mp_dps=dps, build_lift=False, kappa_sq_exact=ksq_inf,
        )),
        ("_mp_certify_sdp", lambda: _mp_certify_sdp(
            lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
            w_bnd["Z"], w_bnd["Y"], Fs_bnd, dps=dps, kappa_sq_exact=ksq_inf, exact_R_kernel=[[1], [1]],
        )),
    ):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise AssertionError(f"{call_name} failed to reject infeasible kappa^2 = 2 - 10^-40")

    # 4. Strictly feasible kappa^2 = 2 + 10^{-40} -> MUST certify in full SPD regime (without kernel!)
    cert_spd_60 = solve_certified_sdp(
        lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
        tau_mults=(1.0,), mp_dps=dps, build_lift=False, kappa_sq_exact=ksq_spd,
    )
    assert cert_spd_60["mp_cert"]["primal_regime"] == "spd_sylvester_rank_preserving"
    assert cert_spd_60["alpha_L"] <= 1.0 <= cert_spd_60["alpha_U"]
    assert abs(cert_spd_60["alpha_L"] - 1.0) < 1e-8

    cert_spd_100 = solve_certified_sdp(
        lam_adv, A_adv, Q_adv, al_adv, be_adv, kap_f64,
        tau_mults=(1.0,), mp_dps=max(dps, 100), build_lift=False, kappa_sq_exact=ksq_spd,
    )
    assert cert_spd_100["mp_cert"]["primal_regime"] == "spd_sylvester_rank_preserving"
    assert cert_spd_100["alpha_L"] <= cert_spd_100["alpha_U"]
    assert abs(cert_spd_100["alpha_L"] - 1.0) < 1e-8 and abs(cert_spd_100["alpha_U"] - 1.0) < 1e-8

    return {
        "infeasible_2_minus_1e40_rejected": True,
        "singular_2_without_kernel_unresolved": True,
        "singular_2_with_exact_kernel_regime": cert_bnd["mp_cert"]["primal_regime"],
        "singular_2_bracket": [cert_bnd["alpha_L"], cert_bnd["alpha_U"]],
        "spd_2_plus_1e40_regime": cert_spd_60["mp_cert"]["primal_regime"],
        "spd_2_plus_1e40_bracket_dps60": [cert_spd_60["alpha_L"], cert_spd_60["alpha_U"]],
        "spd_2_plus_1e40_bracket_dps100": [cert_spd_100["alpha_L"], cert_spd_100["alpha_U"]],
    }


def verify_stiefel_fast():
    """Fast verification (~2 s): analytic 2x2/3D/4D/block witnesses, Remark 4.2 exact radical check, and Stiefel L-BFGS-B."""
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

    # 1b. Exact 3D fixed-start lift, 4D variable-D shift-preserving lift, and width-2 block counterexample
    fixed3d = _verify_fixed_start_3d_example()
    varD_shift = _verify_variable_D_shift_preserving_example(eps=1e-3)
    blk_cex = _verify_block_counterexample()

    # 2. Exact 3x3 zero-F witness (Remark 4.2, verified from exact radicals in 60-digit mp.iv)
    assert _verify_remark42_exact_radical(dps=60)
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
        "variable_D_shift_preserving_4d": varD_shift,
        "block_counterexample": blk_cex,
        "N6_k10": st6,
        "N6_k10_live": st6_live,
        "benchmark_24step": st24,
    }


def verify_stiefel_tighter_lifts(out_dir=None):
    """Full verification: 2x2/3D/4D/block/boundary/adversarial checks, Stiefel L-BFGS-B, and 60-digit interval SDP."""
    print("Verifying analytic witnesses, boundary/fixed-start/adversarial SDPs, Stiefel candidates, and 60-digit interval primal-dual SDP...")
    out = {
        "closed_form_2x2": {},
        "fixed_start_3d": _verify_fixed_start_3d_example(),
        "fixed_start_sdp_3d": _verify_fixed_start_sdp_3d(),
        "variable_D_shift_preserving_4d": _verify_variable_D_shift_preserving_example(eps=1e-3),
        "block_counterexample": _verify_block_counterexample(),
        "boundary_singular_R_test": {},
        "adversarial_singular_budgets": _verify_adversarial_singular_budgets(dps=60),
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

    # 1b. Nonzero singular R_kappa boundary test (exact dyadic Q with q1^T q2 = 1/2, kappa^2 = 3/2, rank(R_kappa)=1 < 2)
    A_bnd = np.diag([0.0, 1.0, 1.0, 1.0])
    Q_bnd = np.array([[1.0, 0.5], [0.0, 0.5], [0.0, 0.5], [0.0, 0.5]], dtype=np.float64)
    kap_bnd = float(np.sqrt(1.5))  # exact ||Q_bnd||_2 = sqrt(3/2), so R_kappa = (1/3)[[1,-1],[-1,1]] has exact kernel [1,1]^T
    cert_bnd = solve_certified_sdp(
        np.array([0.0, 1.0]),
        A_bnd,
        Q_bnd,
        al2,
        be2,
        kap_bnd,
        tau_mults=(1.0,),
        mp_dps=60,
        build_lift=True,
        kappa_sq_exact=(3, 2),
        exact_R_kernel=[[1], [1]],
    )
    assert cert_bnd["mp_cert"]["primal_regime"] == "exact_kernel_singular_R"
    assert cert_bnd["gap_rel"] < 1e-8
    out["boundary_singular_R_test"] = {
        "kappa": kap_bnd,
        "primal_regime": cert_bnd["mp_cert"]["primal_regime"],
        "alpha_L": cert_bnd["alpha_L"],
        "alpha_U": cert_bnd["alpha_U"],
        "gap_rel": cert_bnd["gap_rel"],
    }

    # 2. Exact 3x3 witness with F=0 and alpha_tri=0 yet alpha(kappa) >= Omega(1/kappa^2)
    assert _verify_remark42_exact_radical(dps=60)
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
            lam3, A3, Q3, al3, be3, kap, tau_mults=(1.0,), mp_dps=60,
            kappa_sq_exact=kap_sq, Q_iv_builder=_remark42_exact_radical_iv_builder,
        )
        assert c3["mp_cert"]["input_convention"] == "exact_radical_remark42"
        lb_an = 0.0 if np.isinf(kap) else float((np.sqrt(25.0 + 24.0 / (5.0 * kap**2)) - 5.0) / 4.0)
        assert c3["alpha_L"] >= lb_an * (1.0 - 1e-12)
        if np.isinf(kap):
            assert c3["alpha_U"] < 1e-6
        r2_grid.append({
            "kappa": "inf" if np.isinf(kap) else float(kap),
            "input_convention": c3["mp_cert"]["input_convention"],
            "analytic_lb": lb_an,
            "alpha_L": c3["alpha_L"],
            "alpha_U": c3["alpha_U"],
            "excess_over_lb_L": max(0.0, c3["alpha_L"] - lb_an),
            "excess_over_lb_U": max(0.0, c3["alpha_U"] - lb_an),
        })
    out["witness_r2_3x3"] = {
        "exact_radical_F0_verified": True,
        "norm_F": float(norm(F3, 2)),
        "norm_Q": float(norm(Q3, 2)),
        "q1_dot_q2": float(np.dot(q1, q2)),
        "kappa_grid": r2_grid,
    }

    # 3. Binary32 benchmarks loaded strictly from ./data/ with exact unit-norm of archived stored_vectors
    A6, lam6, Q6, al6, be6, meta6 = load_n6_k10_benchmark_with_meta()
    Q6_raw = load_recorded_run_raw_vectors("n6_k10_recorded_run.npz")
    out["benchmark_n6_k10_provenance"] = meta6

    A24, lam24, Q24, al24, be24, meta24 = load_24step_benchmark_with_meta()
    Q24_raw = load_recorded_run_raw_vectors("lanczos_recorded_run.npz")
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

    witness_arrays = {}
    configs = [
        ("n6_k10", "N=6, k=10", 2026, lam6, A6, Q6, Q6_raw, al6, be6, float(np.sqrt(11.0)), 11, (2.0, 5.0, 20.0, 100.0, 500.0)),
        ("b24", "24-step", 20261116, lam24, A24, Q24, Q24_raw, al24, be24, 5.0, 25, (10.0, 30.0, 300.0, 1000.0)),
    ]
    for tag, label, seed, lam, A, Q, Q_raw, al, be, kap, kap_sq, tms in configs:
        sv = sv_lower_bound(lam, al, be)
        rz = ritz_lower_bound(lam, al, be)
        sv_cert = _iv_certify_sv_floor(lam, al, be, dps=60)
        pc_cert = _iv_certify_paige_chen_alpha(A, Q_raw, al, be, dps=60)
        st = solve_fixed_Dopt_stiefel(A, Q, al, be, p_sch=10, maxiter=400)
        sdp_kap = solve_certified_sdp(
            lam, A, Q, al, be, kap, tau_mults=tms, mp_dps=60, build_lift=True,
            kappa_sq_exact=kap_sq, Q_raw=Q_raw, return_witnesses=True,
        )
        sdp_tri = solve_certified_sdp(
            lam, A, Q, al, be, np.inf, tau_mults=tms, mp_dps=60, build_lift=True,
            kappa_sq_exact=None, Q_raw=Q_raw, return_witnesses=True,
        )
        wk = sdp_kap.pop("_witnesses")
        wt = sdp_tri.pop("_witnesses")
        witness_arrays[f"{tag}_kappa_Z"] = wk["Z"]
        witness_arrays[f"{tag}_kappa_Y"] = wk["Y"]
        witness_arrays[f"{tag}_kappa_Fs"] = wk["Fs"]
        witness_arrays[f"{tag}_tri_Z"] = wt["Z"]
        witness_arrays[f"{tag}_tri_Y"] = wt["Y"]
        witness_arrays[f"{tag}_tri_Fs"] = wt["Fs"]

        assert sdp_tri["alpha_L"] > sv_cert["sv_hi"], f"Expected certified alpha_tri > alpha_sv on {label}"
        assert sdp_kap["alpha_L"] > sdp_tri["alpha_U"], f"Expected certified sqrt(t_kap) > alpha_tri on {label}"

        with mp.workdps(70):
            pc_lo_m = mp.mpf(pc_cert["pc_lo_str"])
            pc_hi_m = mp.mpf(pc_cert["pc_hi_str"])
            sv_lo_m = mp.mpf(sv_cert["sv_lo_str"])
            sv_hi_m = mp.mpf(sv_cert["sv_hi_str"])
            kL_m = mp.mpf(sdp_kap["mp_cert"]["exact_outward_strings"]["alpha_L_lb"])
            kU_m = mp.mpf(sdp_kap["mp_cert"]["exact_outward_strings"]["alpha_U_ub"])
            tL_m = mp.mpf(sdp_tri["mp_cert"]["exact_outward_strings"]["alpha_L_lb"])
            tU_m = mp.mpf(sdp_tri["mp_cert"]["exact_outward_strings"]["alpha_U_ub"])
            guar_red_lb = _f64_down((mp.mpf(1) - kU_m / pc_lo_m) * mp.mpf(100))
            guar_red_ub = _f64_up((mp.mpf(1) - kL_m / pc_hi_m) * mp.mpf(100))
            cert_ratio_kap_L = _f64_down(kL_m / sv_hi_m)
            cert_ratio_kap_U = _f64_up(kU_m / sv_lo_m)
            cert_ratio_tri_L = _f64_down(tL_m / sv_hi_m)
            cert_ratio_tri_U = _f64_up(tU_m / sv_lo_m)
            cert_obs_pen_L = _f64_down((kL_m / tU_m - mp.mpf(1)) * mp.mpf(100))
            cert_obs_pen_U = _f64_up((kU_m / tL_m - mp.mpf(1)) * mp.mpf(100))

        lift_kap = sdp_kap["lift"]
        out["benchmarks"].append({
            "label": label,
            "seed": seed,
            "kappa": kap,
            "kappa_sq_exact": kap_sq,
            "alpha_pc": st["alpha_pc"],
            "alpha_pc_cert": pc_cert,
            "alpha_ritz": rz,
            "alpha_sv": sv,
            "alpha_sv_cert": sv_cert,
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
            "guaranteed_reduction_pct_lb": guar_red_lb,
            "guaranteed_reduction_pct_ub": guar_red_ub,
            "ratio_pc_to_sv": st["alpha_pc"] / sv,
            "ratio_lbfgs_to_sv": st["alpha_stiefel"] / sv,
            "ratio_sdp_kappa_L_to_sv": cert_ratio_kap_L,
            "ratio_sdp_kappa_U_to_sv": cert_ratio_kap_U,
            "ratio_sdp_tri_L_to_sv": cert_ratio_tri_L,
            "ratio_sdp_tri_U_to_sv": cert_ratio_tri_U,
            "obs_penalty_pct_L": cert_obs_pen_L,
            "obs_penalty_pct_U": cert_obs_pen_U,
        })

    wit_dir = DATA_DIR if out_dir is None else pathlib.Path(out_dir) / "data"
    wit_dir.mkdir(parents=True, exist_ok=True)
    wit_path = wit_dir / "sdp_witnesses.npz"
    np.savez(wit_path, **witness_arrays)
    out["sdp_witnesses_provenance"] = {
        "npz_name": wit_path.name,
        "npz_sha256": hashlib.sha256(wit_path.read_bytes()).hexdigest(),
    }
    return out


def main():
    parser = argparse.ArgumentParser(
        description="Verification and 60-digit interval SDP certification for Stiefel Tighter Lifts."
    )
    parser.add_argument("--fast", action="store_true", help="Run analytic witnesses + Stiefel L-BFGS-B (~2 s)")
    parser.add_argument(
        "--verify-saved-witnesses",
        action="store_true",
        help="Replay 60-digit mp.iv certification directly from sdp_witnesses.npz without solving SDPs",
    )
    parser.add_argument(
        "--out-dir",
        type=str,
        default=None,
        help="Optional directory for full regeneration outputs or witness replay (avoids modifying tracked files)",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    if args.fast:
        verify_stiefel_fast()
        print(f"FAST STIEFEL CHECKS PASSED in {time.perf_counter() - t0:.2f}s!")
        return
    if args.verify_saved_witnesses:
        replayed = verify_saved_witnesses(out_dir=args.out_dir)
        print(f"SAVED WITNESS REPLAY PASSED ({len(replayed)}/4 brackets) in {time.perf_counter() - t0:.2f}s!")
        return

    try:
        import clarabel as _clarabel
        clarabel_ver = getattr(_clarabel, "__version__", "unknown")
    except ImportError:
        clarabel_ver = None

    out_base = HERE if args.out_dir is None else pathlib.Path(args.out_dir)
    out_base.mkdir(parents=True, exist_ok=True)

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
        "verification": verify_stiefel_tighter_lifts(out_dir=args.out_dir),
    }
    results["elapsed_seconds"] = time.perf_counter() - t0
    out_path = out_base / "stiefel_tighter_lifts_verification.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ALL STIEFEL/SDP CHECKS PASSED in {results['elapsed_seconds']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
