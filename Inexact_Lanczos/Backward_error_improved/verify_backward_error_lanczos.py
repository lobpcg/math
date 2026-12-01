"""Self-contained reproducible experimental suite and pure-vector figure generator
for the SIMAX manuscript:
  "Lifted backward-error analysis of finite-precision Lanczos and the geometry
   of ghost eigenvectors" (A. V. Knyazev).

Reads the preserved floating-point Lanczos trajectories from ./data/ and runs
eight verification & experimental suites for the lifted self-adjoint backward-error
framework A = A_0 + alpha B on H_0 = ell^2(N) otimes R^N:

  Suite 1: 24-step binary32 benchmark (Theorem 3.1, Remark 3.2, Corollary 3.3
           continuous-spectrum coupling, outward ball-arithmetic certificates via
           mpmath.iv, Theorems 4.1-4.2 with 60-digit Ritz/SV and exact rational
           P_min lower bounds, and Chen Delta_0 comparison).
  Suite 2: Full 18-configuration (54-trajectory) multi-precision sweep (Diagonal
           and dense Hadamard, N in {8,16,32}, k=2N, simulated binary significands
           p in {11,24,53} with unbounded exponent, a in {2^-20,1,2^20}), verifying
           precision scaling, Davis vs. Chen Delta_0, and two-sided brackets.
  Suite 3: Independent 100-digit reorthogonalized Lanczos verification directly
           on the finite lifted operators for N=8, k=16, p=24 (Diagonal & Hadamard).
  Suite 4: Observable ghost deduplication vs. closely spaced physical doublet.
  Suite 5: Large-N (N=2000, k=60, sparse tridiagonal) matrix-free reduced k x k
           Gram evaluation of alpha_opt on preserved reference data (data/suite5_sparse_ref.npz)
           plus live newly-generated binary32 identity verification.
  Suite 6: Four challenging binary32 spectra (Greenbaum-Strakos graded, symmetric
           indefinite, Wilkinson W_21^+, exact repeated eigenvalues s=12 < N=20
           with exact rational P_min at k=15 < N) and Strakos N=16 horizon sweep
           up to k=128=8N.
  Suite 7: Lifted ghost-eigenvector geometry (Section 5: Lemma 5.1 sharpened
           quadratic trapping, Theorems 5.2-5.3 bright/dark splitting, Corollary 5.4
           squared bright SV comparison, Theorems 5.6-5.11 sheet-shift commutator,
           r-sheet saturation, squared-norm conservation, signed bright overlap,
           right-singular-vector recovery bound, and SVD extraction).
  Suite 8: Width-2 binary32 block Lanczos (p=2, Section 6: Theorem 6.1 minimal
           lift, 60-digit & exact rational block P_min lower bound, and Theorem 6.2
           balanced q-sheet saturation for multiplicity m_i=2) plus an exact
           rational variable-width deflation check at widths (3, 2, 1, 1).

Generates the two pure-vector PDF manuscript figures in the script directory:
  - horizon_and_spectra.pdf  (Figure 1)
  - ghost_sheet_structure.pdf (Figure 2)

CLI modes:
  python verify_backward_error_lanczos.py               # Full 8-suite run (~15 min)
  python verify_backward_error_lanczos.py --fast        # Suites 1,4,5,6,7,8 (~8 s)
  python verify_backward_error_lanczos.py --replot-only # Regenerate Figures 1 & 2
  python verify_backward_error_lanczos.py --suite8-only # Re-run Suite 8 only
"""
from fractions import Fraction as F
import json
import math
import os
import platform
import sys
import time
from pathlib import Path
import numpy as np
import scipy
from scipy.linalg import solve_triangular, eigh_tridiagonal
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.colors as mcolors
from matplotlib.patches import Rectangle

OUT_DIR = Path(__file__).resolve().parent
DATA_DIR = OUT_DIR / "data"


def _data_path(*parts):
    """Resolve preserved trajectory input files strictly from local ./data/ or the bundle root (no parent-directory fallback)."""
    candidates = [
        DATA_DIR / parts[-1],
        DATA_DIR.joinpath(*parts),
        OUT_DIR.joinpath(*parts),
    ]
    for cand in candidates:
        if cand.exists():
            return cand
    raise FileNotFoundError(
        f"Required local trajectory data file not found: {'/'.join(parts)} "
        f"(searched {DATA_DIR} and {OUT_DIR})"
    )


# ---------------------------------------------------------------------------
# Exact rational & multi-precision helpers
# ---------------------------------------------------------------------------
def build_Zm_frac(alpha, beta):
    k = len(alpha)
    m = k + 1
    Z = [[F(0)] * m for _ in range(m)]
    for j in range(k):
        Z[j][j] = alpha[j]
        Z[j][j + 1] = beta[j]
        Z[j + 1][j] = beta[j]
    return Z


def matvec_frac(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def l2_sq_frac(v):
    return sum(x * x for x in v)


def mp_max_ritz_lower_bound(lam_list, alpha_list, beta_list, dps=50):
    """High-precision evaluation of max_{1<=j<=k} max_{r} (dist(theta, spec A) - beta_j |e_j^T y|)."""
    k = len(alpha_list)
    best = mp.mpf(0)
    best_info = None
    with mp.workdps(dps):
        lam_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in lam_list]
        al_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in alpha_list]
        be_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in beta_list]
        for j in range(1, k + 1):
            Tj = mp.zeros(j, j)
            for idx in range(j):
                Tj[idx, idx] = al_mp[idx]
                if idx + 1 < j:
                    Tj[idx, idx + 1] = be_mp[idx]
                    Tj[idx + 1, idx] = be_mp[idx]
            evals, evecs = mp.eigh(Tj)
            for r in range(j):
                th = evals[r]
                zeta = abs(be_mp[j - 1] * evecs[j - 1, r])
                dist_A = min(abs(th - li) for li in lam_mp)
                val = dist_A - zeta
                if val > best:
                    best = val
                    best_info = {
                        "step_j": j,
                        "theta": float(th),
                        "dist_A": float(dist_A),
                        "zeta": float(zeta),
                        "lb": float(val),
                    }
    return float(best), best_info


def fast_ritz_lower_bound(lam_np, alpha_np, beta_np):
    """Binary64 evaluation of Theorem 3.3(2) lower bound (for p<=24)."""
    k = len(alpha_np)
    best = 0.0
    best_info = None
    for j in range(1, k + 1):
        if j == 1:
            evj = np.array([alpha_np[0]])
            evecj = np.array([[1.0]])
        else:
            evj, evecj = eigh_tridiagonal(alpha_np[:j], beta_np[: j - 1])
        zetas = beta_np[j - 1] * np.abs(evecj[-1, :])
        dists = np.min(np.abs(lam_np[:, None] - evj[None, :]), axis=0)
        vals = dists - zetas
        idx = int(np.argmax(vals))
        if float(vals[idx]) > best:
            best = float(vals[idx])
            best_info = {
                "step_j": j,
                "theta": float(evj[idx]),
                "dist_A": float(dists[idx]),
                "zeta": float(zetas[idx]),
                "lb": best,
            }
    return best, best_info


def certify_pmin_rational_lb(lam_fracs, norm_sq_frac, c_frac):
    """Exact rational monotonicity certificate for Theorem 4.2:
    verifies (c * max_i prod_{l != i} (|lam_l - lam_i| + c))^2 < norm_sq_frac
    in exact Fraction arithmetic (zero floating-point rounding).
    """
    s = len(lam_fracs)
    best_rhs = F(0)
    for i in range(s):
        prod = c_frac
        for l in range(s):
            if l != i:
                prod *= abs(lam_fracs[l] - lam_fracs[i]) + c_frac
        if prod > best_rhs:
            best_rhs = prod
    return (best_rhs * best_rhs) < norm_sq_frac


def certify_pmin_block2_rational_lb(lam_fracs, tr_g, det_g, c_frac):
    """Exact rational monotonicity certificate for Theorem 6.1(ii) (p=2):
    verifies strict inequality lambda_max(G) > rhs(c)^2 for exact rational 2x2 PSD
    Gram matrix G = P^T P with trace tr_g and determinant det_g (zero rounding).
    """
    s = len(lam_fracs)
    best_rhs = F(0)
    for i in range(s):
        prod = c_frac
        for l in range(s):
            if l != i:
                prod *= abs(lam_fracs[l] - lam_fracs[i]) + c_frac
        if prod > best_rhs:
            best_rhs = prod
    R = best_rhs * best_rhs
    return (2 * R < tr_g) or (R * R - tr_g * R + det_g < 0)


def exact_sqrt_decimal_enclosure(sq_frac, frac_digits=25):
    """Exact outward-rounded decimal string enclosure [lo_str, hi_str] for sqrt(sq_frac).
    Requires a nonnegative Fraction sq_frac and a nonnegative integer frac_digits.
    Computed purely via exact integer square root math.isqrt so that
    Fraction(lo_str)^2 <= sq_frac <= Fraction(hi_str)^2 holds exactly in Q.
    """
    if not isinstance(sq_frac, F) or sq_frac < 0:
        raise ValueError("sq_frac must be a nonnegative Fraction")
    if not isinstance(frac_digits, int) or isinstance(frac_digits, bool) or frac_digits < 0:
        raise ValueError("frac_digits must be a nonnegative int")
    if sq_frac == 0:
        zero_s = "0" if frac_digits == 0 else "0." + "0" * frac_digits
        return [zero_s, zero_s]
    S = 10 ** frac_digits
    num = sq_frac.numerator
    den = sq_frac.denominator
    scaled = (num * S * S) // den
    k_lo = math.isqrt(scaled)
    if k_lo * k_lo * den == num * S * S:
        k_hi = k_lo
    else:
        k_hi = k_lo + 1
    if frac_digits == 0:
        lo_str = str(k_lo)
        hi_str = str(k_hi)
    else:
        lo_str = f"{k_lo // S}.{k_lo % S:0{frac_digits}d}"
        hi_str = f"{k_hi // S}.{k_hi % S:0{frac_digits}d}"
    if not (F(lo_str) ** 2 <= sq_frac <= F(hi_str) ** 2):
        raise RuntimeError("Exact outward square-root enclosure check failed")
    return [lo_str, hi_str]


def certify_downward_f64_lb(approx_val, cert_pred):
    """Step a positive finite binary64 root approximation downward by at most 16 ULPs
    so that cert_pred(Fraction(val)) holds strictly in exact rational arithmetic.
    """
    val = float(approx_val)
    if not math.isfinite(val) or val <= 0.0:
        raise ValueError("approx_val must be positive and finite")
    steps = 0
    while val > 0.0 and not cert_pred(F(val)):
        val = math.nextafter(val, 0.0)
        steps += 1
        if steps > 16:
            raise RuntimeError("Failed to certify downward binary64 lower bound within 16 ULPs")
    if not (val > 0.0 and cert_pred(F(val))):
        raise RuntimeError("Failed to certify positive binary64 lower bound")
    return val


def fast_sv_lower_bound(lam_np, alpha_np, beta_np):
    """Exact Krylov singular-value floor (Theorem 4.1) via direct SVD (binary64, p<=24)."""
    lam = np.sort(np.unique(lam_np))
    k = len(alpha_np)
    Tk = np.diag(alpha_np) + np.diag(beta_np[:-1], 1) + np.diag(beta_np[:-1], -1)
    th = np.linalg.eigvalsh(Tk)
    Tbar = np.zeros((k + 1, k), dtype=np.float64)
    Tbar[:k, :k] = Tk
    Tbar[k, k - 1] = beta_np[-1]
    Ibar = np.vstack([np.eye(k), np.zeros((1, k))])

    best = max(0.0, float(th[-1] - lam[-1]), float(lam[0] - th[0]))
    tag = "outer_ray"
    mu_out = 0.5 * (lam[0] + lam[-1])
    R_out = 0.5 * (lam[-1] - lam[0])
    v_out = float(np.linalg.svd(Tbar - mu_out * Ibar, compute_uv=False)[0]) - R_out
    if v_out > best:
        best = v_out
        tag = "outer_enc"
    for i in range(len(lam) - 1):
        mu = 0.5 * (lam[i] + lam[i + 1])
        R = 0.5 * (lam[i + 1] - lam[i])
        if R <= best:
            continue
        v_i = R - float(np.linalg.svd(Tbar - mu * Ibar, compute_uv=False)[-1])
        if v_i > best:
            best = v_i
            tag = f"gap({lam[i]:.3g},{lam[i + 1]:.3g})"
    return best, {"lb": best, "source": tag}


def mp_sv_lower_bound(lam_list, alpha_list, beta_list, dps=50):
    """High-precision evaluation of Theorem 4.1 Krylov singular-value floor.
    Uses binary64 SVD pre-screening with margin 1e-6 * max(1, ||Tbar||_2) to skip
    clearly inactive gaps, then evaluates every candidate gap and outer enclosure
    in dps-digit mpmath arithmetic (diagnostic evaluation, not a directed enclosure).
    """
    k = len(alpha_list)
    lam_f64 = np.sort(np.unique([float(x) for x in lam_list]))
    al_f64 = np.array([float(x) for x in alpha_list], dtype=np.float64)
    be_f64 = np.array([float(x) for x in beta_list], dtype=np.float64)
    Tk_f64 = np.diag(al_f64) + np.diag(be_f64[:-1], 1) + np.diag(be_f64[:-1], -1)
    Tbar_f64 = np.zeros((k + 1, k), dtype=np.float64)
    Tbar_f64[:k, :k] = Tk_f64
    Tbar_f64[k, k - 1] = be_f64[-1]
    Ibar_f64 = np.vstack([np.eye(k), np.zeros((1, k))])
    nT = max(1.0, float(np.linalg.norm(Tbar_f64, 2)))
    screen_tol = 1e-6 * nT

    with mp.workdps(dps):
        lam_mp = sorted({mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in lam_list})
        al_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in alpha_list]
        be_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in beta_list]
        Tk = mp.zeros(k, k)
        for idx in range(k):
            Tk[idx, idx] = al_mp[idx]
            if idx + 1 < k:
                Tk[idx, idx + 1] = be_mp[idx]
                Tk[idx + 1, idx] = be_mp[idx]
        ev = mp.eigsy(Tk, eigvals_only=True)
        best = max(mp.mpf(0), ev[ev.rows - 1] - lam_mp[-1], lam_mp[0] - ev[0])
        tag = "outer_ray"
        bk2 = be_mp[-1] ** 2
        # Outer enclosure (applies for all s >= 1)
        mu_o64 = 0.5 * (lam_f64[0] + lam_f64[-1])
        R_o64 = 0.5 * (lam_f64[-1] - lam_f64[0])
        vo64 = float(np.linalg.svd(Tbar_f64 - mu_o64 * Ibar_f64, compute_uv=False)[0]) - R_o64
        if vo64 + screen_tol > float(best):
            A1 = Tk - lam_mp[0] * mp.eye(k)
            As = Tk - lam_mp[-1] * mp.eye(k)
            M_out = A1 * As
            M_out[k - 1, k - 1] += bk2
            M_out = (M_out + M_out.T) / 2
            ev_out = mp.eigsy(M_out, eigvals_only=True)
            lmax = ev_out[ev_out.rows - 1]
            R_out = (lam_mp[-1] - lam_mp[0]) / 2
            if lmax > 0:
                v_out = lmax / (R_out + mp.sqrt(R_out * R_out + lmax))
                if v_out > best:
                    best = v_out
                    tag = "outer_enc"
        for i in range(len(lam_mp) - 1):
            R_i = (lam_mp[i + 1] - lam_mp[i]) / 2
            if R_i <= best:
                continue
            mu64 = 0.5 * (lam_f64[i] + lam_f64[i + 1])
            R64 = 0.5 * (lam_f64[i + 1] - lam_f64[i])
            vi64 = R64 - float(np.linalg.svd(Tbar_f64 - mu64 * Ibar_f64, compute_uv=False)[-1])
            if vi64 + screen_tol <= float(best):
                continue
            Ai = Tk - lam_mp[i] * mp.eye(k)
            Ai1 = Tk - lam_mp[i + 1] * mp.eye(k)
            Mi = Ai * Ai1
            Mi[k - 1, k - 1] += bk2
            Mi = (Mi + Mi.T) / 2
            lmin = mp.eigsy(Mi, eigvals_only=True)[0]
            if lmin < 0:
                rad = R_i * R_i + lmin
                v_i = (-lmin) / (R_i + mp.sqrt(rad if rad > 0 else mp.mpf(0)))
                if v_i > best:
                    best = v_i
                    tag = f"gap({float(lam_mp[i]):.3g},{float(lam_mp[i + 1]):.3g})"
        return float(best), {"lb": float(best), "source": tag}


def block_sv_lower_bound(lam_np, T_k, B_last):
    """Exact Krylov singular-value floor for variable-block Lanczos (Theorem 6.1(ii))."""
    lam = np.sort(np.unique(lam_np))
    Mk = T_k.shape[0]
    B_last = np.atleast_2d(B_last)
    pk1, pk = B_last.shape
    th = np.linalg.eigvalsh(T_k)
    Tbar = np.zeros((Mk + pk1, Mk), dtype=np.float64)
    Tbar[:Mk, :Mk] = T_k
    Tbar[Mk:, Mk - pk :] = B_last
    Ibar = np.vstack([np.eye(Mk), np.zeros((pk1, Mk))])

    best = max(0.0, float(th[-1] - lam[-1]), float(lam[0] - th[0]))
    tag = "outer_ray"
    mu_out = 0.5 * (lam[0] + lam[-1])
    R_out = 0.5 * (lam[-1] - lam[0])
    v_out = float(np.linalg.svd(Tbar - mu_out * Ibar, compute_uv=False)[0]) - R_out
    if v_out > best:
        best = v_out
        tag = "outer_enc"
    for i in range(len(lam) - 1):
        mu = 0.5 * (lam[i] + lam[i + 1])
        R = 0.5 * (lam[i + 1] - lam[i])
        if R <= best:
            continue
        v_i = R - float(np.linalg.svd(Tbar - mu * Ibar, compute_uv=False)[-1])
        if v_i > best:
            best = v_i
            tag = f"gap({lam[i]:.3g},{lam[i + 1]:.3g})"
    return best, {"lb": best, "source": tag}


def matrix_free_gram_E_norms(Q_np, F_np, alpha_np, beta_np, return_delta0=False):
    """Remark 4.2: exact ||E||_2, ||E||_F, and optionally ||Delta_0||_2 from k x k Gram matrices alone."""
    _, m = Q_np.shape
    k = m - 1
    Tk = np.diag(alpha_np) + np.diag(beta_np[:-1], 1) + np.diag(beta_np[:-1], -1)
    Tb = np.vstack([Tk, np.zeros((1, k))])
    Tb[k, k - 1] = beta_np[-1]

    QTQ_full = Q_np.T @ Q_np
    R = np.triu(QTQ_full, 1)
    C = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
    K = np.eye(m) - C

    Rk = R[:k, :k]
    Ck = C[:k, :k]
    Kk = K[:k, :k]
    M = (Tb @ Rk - R @ Tb)[:k, :]
    LM = Ck @ M @ Ck
    D_list = [np.zeros((k, k))]
    Kpow = np.eye(k)
    for _ in range(k):
        D_list.append(D_list[-1] @ Kk + Kpow @ LM)
        Kpow = Kpow @ Kk
    D_list.append(np.zeros((k, k)))  # D_{k+1} = 0

    FTF = F_np.T @ F_np
    FTQ = F_np.T @ Q_np[:, :k]
    QTQ = QTQ_full[:k, :k]
    QTF = Q_np.T @ F_np
    QTQk = QTQ_full[:, :k]

    EtE = np.zeros((k, k))
    UplusTE = np.zeros((m, k))
    A_r = Ck.copy()
    CKr = C.copy()
    for r in range(k):
        B_r = D_list[r] - D_list[r + 1]
        EtE += A_r.T @ (FTF @ A_r + FTQ @ B_r) + B_r.T @ (FTQ.T @ A_r + QTQ @ B_r)
        if return_delta0:
            UplusTE += CKr.T @ (QTF @ A_r + QTQk @ B_r)
            CKr = CKr @ K
        A_r = A_r @ Kk
    EtE += D_list[k].T @ (QTQ @ D_list[k])
    if return_delta0:
        UplusTE += CKr.T @ (QTQk @ D_list[k])
    EtE = 0.5 * (EtE + EtE.T)
    eigs = np.linalg.eigvalsh(EtE)
    e_norm2 = float(np.sqrt(max(float(eigs[-1]), 0.0)))
    e_frob = float(np.sqrt(max(float(np.trace(EtE)), 0.0)))
    if not return_delta0:
        return e_norm2, e_frob, EtE
    G = 0.5 * (UplusTE[:k, :] + UplusTE[:k, :].T)
    EpTEp = 0.5 * ((EtE - G @ G) + (EtE - G @ G).T)
    ev_p, V_p = np.linalg.eigh(EpTEp)
    R_perp = V_p @ np.diag(np.sqrt(np.maximum(ev_p, 0.0))) @ V_p.T
    D0_small = np.block([[G, R_perp], [R_perp, np.zeros((k, k))]])
    d0_norm2 = float(np.linalg.norm(D0_small, 2))
    return e_norm2, e_frob, d0_norm2, EtE


def mp_matrix_free_E_and_raw(A_np, Qhat_np, alpha_np, beta_np, d_star_mode="dmax", dps=40):
    """High-precision evaluation of ||E||_2, ||E||_F, ||Delta_0||_2, and ||E_tilde||_2.

    Used for p=53 trajectories where binary64 Gram subtraction loses accuracy near 1e-16.
    """
    N, m = Qhat_np.shape
    k = m - 1
    with mp.workdps(dps):
        A_m = mp.matrix([[mp.mpf(float(A_np[i, j])) for j in range(N)] for i in range(N)])
        Qhat_m = mp.matrix([[mp.mpf(float(Qhat_np[i, j])) for j in range(m)] for i in range(N)])
        al_m = [mp.mpf(float(x)) for x in alpha_np]
        be_m = [mp.mpf(float(x)) for x in beta_np]

        d_m = []
        Q_m = mp.zeros(N, m)
        for j in range(m):
            nj = mp.sqrt(sum(Qhat_m[i, j] ** 2 for i in range(N)))
            d_m.append(nj)
            for i in range(N):
                Q_m[i, j] = Qhat_m[i, j] / nj

        Tb_m = mp.zeros(m, k)
        for j in range(k):
            Tb_m[j, j] = al_m[j]
            if j + 1 < k:
                Tb_m[j, j + 1] = be_m[j]
                Tb_m[j + 1, j] = be_m[j]
        Tb_m[k, k - 1] = be_m[k - 1]

        F_m = A_m * Q_m[:, :k] - Q_m * Tb_m
        Fhat_m = A_m * Qhat_m[:, :k] - Qhat_m * Tb_m
        QTQ_full = Q_m.T * Q_m
        R_m = mp.zeros(m, m)
        for i in range(m):
            for j in range(i + 1, m):
                R_m[i, j] = QTQ_full[i, j]
        # Solve (I + R) C = I by back-substitution
        C_m = mp.eye(m)
        for col in range(m):
            for row in range(col - 1, -1, -1):
                s = mp.mpf(0)
                for t in range(row + 1, col + 1):
                    s += R_m[row, t] * C_m[t, col]
                C_m[row, col] = -s
        K_m = mp.eye(m) - C_m

        Rk = R_m[:k, :k]
        Ck = C_m[:k, :k]
        Kk = K_m[:k, :k]
        M_m = (Tb_m * Rk - R_m * Tb_m)[:k, :]
        LM = Ck * M_m * Ck
        D_list = [mp.zeros(k, k)]
        Kpow = mp.eye(k)
        for _ in range(k):
            D_list.append(D_list[-1] * Kk + Kpow * LM)
            Kpow = Kpow * Kk
        D_list.append(mp.zeros(k, k))

        FTF = F_m.T * F_m
        FTQ = F_m.T * Q_m[:, :k]
        QTF_k = FTQ.T
        QTQ = QTQ_full[:k, :k]
        QTF = Q_m.T * F_m
        QTQk = QTQ_full[:, :k]

        EtE = mp.zeros(k, k)
        UplusTE = mp.zeros(m, k)
        A_r = Ck.copy()
        CKr = C_m.copy()
        for r in range(k):
            B_r = D_list[r] - D_list[r + 1]
            EtE += A_r.T * (FTF * A_r + FTQ * B_r) + B_r.T * (QTF_k * A_r + QTQ * B_r)
            UplusTE += CKr.T * (QTF * A_r + QTQk * B_r)
            A_r = A_r * Kk
            CKr = CKr * K_m
        EtE += D_list[k].T * (QTQ * D_list[k])
        UplusTE += CKr.T * (QTQk * D_list[k])

        EtE = mp.mpf("0.5") * (EtE + EtE.T)
        ev_E, _ = mp.eigh(EtE)
        e_norm2 = float(mp.sqrt(max(ev_E[ev_E.rows - 1], mp.mpf(0))))
        e_frob = float(mp.sqrt(max(sum(EtE[i, i] for i in range(k)), mp.mpf(0))))

        # Exact zero-block ||Delta_0||_2 from G and E^T E via 2k x 2k symmetric block matrix
        G_m = mp.mpf("0.5") * (UplusTE[:k, :] + UplusTE[:k, :].T)
        EpTEp = EtE - G_m * G_m
        EpTEp = mp.mpf("0.5") * (EpTEp + EpTEp.T)
        ev_p, V_p = mp.eigh(EpTEp)
        R_perp = V_p * mp.diag([mp.sqrt(max(x, mp.mpf(0))) for x in ev_p]) * V_p.T
        D0_2k = mp.zeros(2 * k, 2 * k)
        for i in range(k):
            for j in range(k):
                D0_2k[i, j] = G_m[i, j]
                D0_2k[i, k + j] = R_perp[i, j]
                D0_2k[k + i, j] = R_perp[i, j]
        ev_d0, _ = mp.eigh(D0_2k)
        delta0_norm2 = float(max(abs(ev_d0[0]), abs(ev_d0[ev_d0.rows - 1])))

        # Two-stack E_tilde^T E_tilde for both d_* = d_max and d_* = sqrt(1.01)
        dmax = max(d_m)
        raw_results = {}
        for label, d_star in [("dmax", dmax), ("uniform", mp.sqrt(mp.mpf("1.01")))]:
            sig_opt = max(mp.sqrt(mp.mpf(2)) * d_star, mp.mpf(1) / mp.sqrt(mp.mpf(m)))
            c_v = [dj / sig_opt for dj in d_m]
            w_v = [mp.sqrt(mp.mpf(1) - cj * cj) for cj in c_v]
            Cm = mp.diag(c_v)
            Wm = mp.diag(w_v)
            Ck_d = mp.diag(c_v[:k])
            Wk_d = mp.diag(w_v[:k])
            MC = Tb_m * Ck_d - Cm * Tb_m
            MW = Tb_m * Wk_d - Wm * Tb_m
            EtildeTEtilde = (
                Ck_d * EtE * Ck_d
                + Wk_d * EtE * Wk_d
                + Ck_d * UplusTE.T * MC
                + MC.T * UplusTE * Ck_d
                + Wk_d * UplusTE.T * MW
                + MW.T * UplusTE * Wk_d
                + MC.T * MC
                + MW.T * MW
            )
            EtildeTEtilde = mp.mpf("0.5") * (EtildeTEtilde + EtildeTEtilde.T)
            ev_Et, _ = mp.eigh(EtildeTEtilde)
            et_norm2 = float(mp.sqrt(max(ev_Et[ev_Et.rows - 1], mp.mpf(0))))
            extra = max(be_m[j] * abs(d_m[j] - d_m[j + 1]) / d_star for j in range(k))
            raw_results[label] = {
                "alpha_raw": et_norm2,
                "analytic_bound": e_norm2 + float(2 * extra),
                "kappa_raw_opt": float(mp.sqrt(mp.mpf(m)) * sig_opt),
                "kappa_raw_bal": float(mp.sqrt(mp.mpf(2 * m)) * max(mp.sqrt(mp.mpf(2)) * d_star, mp.mpf(1) / mp.sqrt(mp.mpf(2 * m)))),
            }

        ev_F, _ = mp.eigh(FTF)
        F_norm2 = float(mp.sqrt(max(ev_F[ev_F.rows - 1], mp.mpf(0))))
        ev_Fh, _ = mp.eigh(Fhat_m.T * Fhat_m)
        Fhat_norm2 = float(mp.sqrt(max(ev_Fh[ev_Fh.rows - 1], mp.mpf(0))))

        return {
            "alpha_opt": e_norm2,
            "delta0_norm2": delta0_norm2,
            "E_frob": e_frob,
            "F_norm2": F_norm2,
            "Fhat_norm2": Fhat_norm2,
            "raw_dmax": raw_results["dmax"],
            "raw_uniform": raw_results["uniform"],
        }


# ---------------------------------------------------------------------------
# Suite 1: 24-step binary32 benchmark (Theorems 3.3, 4.3, 4.5)
# ---------------------------------------------------------------------------
def _iv_ldlt_spd(A_iv):
    """Rigorous symmetric LDL^T check in outward interval arithmetic (mp.iv).
    Returns (L, D) if every pivot lower endpoint D[i].a > 0, certifying SPD.
    """
    n = A_iv.rows
    L = mp.iv.matrix(n, n)
    D = [None] * n
    for i in range(n):
        L[i, i] = mp.iv.mpf(1)
        s = A_iv[i, i]
        for j in range(i):
            s -= L[i, j] * L[i, j] * D[j]
        if not (s.a > 0):
            return None, None
        D[i] = s
        for r in range(i + 1, n):
            t = A_iv[r, i]
            for j in range(i):
                t -= L[r, j] * L[i, j] * D[j]
            L[r, i] = t / D[i]
    return L, D


def _iv_ldlt_quad(L, D, h_iv):
    """Rigorous interval enclosure of h^T A^{-1} h = sum_i y_i^2 / D_i via L y = h."""
    n = len(D)
    y = [None] * n
    for i in range(n):
        s = h_iv[i]
        for j in range(i):
            s -= L[i, j] * y[j]
        y[i] = s
    tot = mp.iv.mpf(0)
    for i in range(n):
        tot += (y[i] * y[i]) / D[i]
    return tot


def certify_benchmark_ball_bounds(lam_np, Qhat_np, alpha_np, beta_np, v_top_E, w_gap, dps=60):
    """Outward ball-arithmetic (mp.iv) certification on the stored 24-step benchmark:
      1. Encloses d = ||E||_2^2 via Rayleigh witness + interval LDL SPD check.
      2. Encloses ||N_0^* phi_25||_2^2 = h^T (d I - G^2)^{-1} h at both endpoints,
         certifying 0.36 < ||N_0^* phi_25||_2 < 0.38 < 1 (Corollary 3.3(ii)).
      3. Certifies alpha_* >= alpha_sv > 8.08e-6 via a trial vector in gap (20, 35),
         yielding 8.08e-6 < alpha_* <= alpha_opt < 2.019e-5 and alpha_opt / alpha_* < 2.50.
    """
    N, m = Qhat_np.shape
    k = m - 1

    def _f2iv(fr):
        return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)

    old_iv_dps = mp.iv.dps
    mp.iv.dps = dps
    try:
        with mp.workdps(dps + 20):
            lam_iv = [_f2iv(F(float(x))) for x in lam_np]
            al_iv = [_f2iv(F(float(x))) for x in alpha_np]
            be_iv = [_f2iv(F(float(x))) for x in beta_np]

            Q_iv = mp.iv.matrix(N, m)
            for j in range(m):
                col = [_f2iv(F(float(Qhat_np[i, j]))) for i in range(N)]
                nrm = mp.iv.sqrt(sum(c * c for c in col))
                for i in range(N):
                    Q_iv[i, j] = col[i] / nrm

            R_iv = mp.iv.matrix(m, m)
            for i in range(m):
                for j in range(i + 1, m):
                    R_iv[i, j] = sum(Q_iv[r, i] * Q_iv[r, j] for r in range(N))

            Gam_iv = mp.iv.matrix(m, m)
            for col_j in range(m):
                for i in range(col_j, -1, -1):
                    s = mp.iv.mpf(1) if i == col_j else mp.iv.mpf(0)
                    for p in range(i + 1, col_j + 1):
                        s -= R_iv[i, p] * Gam_iv[p, col_j]
                    Gam_iv[i, col_j] = s

            K_iv = mp.iv.matrix(m, m)
            for i in range(m):
                for j in range(i + 1, m):
                    K_iv[i, j] = -Gam_iv[i, j]

            QG = Q_iv * Gam_iv
            blocks_iv = [QG]
            for _ in range(1, m):
                blocks_iv.append(blocks_iv[-1] * K_iv)

            Tb_iv = mp.iv.matrix(m, k)
            for j in range(k):
                Tb_iv[j, j] = al_iv[j]
                if j + 1 < k:
                    Tb_iv[j, j + 1] = be_iv[j]
                    Tb_iv[j + 1, j] = be_iv[j]
            Tb_iv[k, k - 1] = be_iv[k - 1]

            M_EE = mp.iv.matrix(k, k)
            G_iv = mp.iv.matrix(k, k)
            h_iv = [mp.iv.mpf(0)] * k
            for b in range(m):
                Ub = blocks_iv[b]
                Ub_Tb = Ub * Tb_iv
                Eb = mp.iv.matrix(N, k)
                for i in range(N):
                    li = lam_iv[i]
                    for j in range(k):
                        Eb[i, j] = li * Ub[i, j] - Ub_Tb[i, j]
                Ub_k = mp.iv.matrix(N, k)
                for i in range(N):
                    for j in range(k):
                        Ub_k[i, j] = Ub[i, j]
                M_EE += Eb.T * Eb
                G_iv += Ub_k.T * Eb
                for p in range(k):
                    s_h = mp.iv.mpf(0)
                    for i in range(N):
                        s_h += Eb[i, p] * Ub[i, k]
                    h_iv[p] += s_h

            for p in range(k):
                for q in range(p + 1, k):
                    avg_ee = (M_EE[p, q] + M_EE[q, p]) / 2
                    M_EE[p, q] = avg_ee
                    M_EE[q, p] = avg_ee
                    avg_g = (G_iv[p, q] + G_iv[q, p]) / 2
                    G_iv[p, q] = avg_g
                    G_iv[q, p] = avg_g

            v_iv = [_f2iv(F(float(x))) for x in v_top_E]
            den = sum(x * x for x in v_iv)
            num = mp.iv.mpf(0)
            for p in range(k):
                for q in range(k):
                    num += v_iv[p] * M_EE[p, q] * v_iv[q]
            d_ray = num / den
            d_lo = mp.mpf(d_ray.a)
            d_hi = mp.mpf(d_ray.b) * (mp.mpf(1) + mp.mpf("1e-7"))

            A_chk = mp.iv.matrix(k, k)
            for p in range(k):
                for q in range(k):
                    A_chk[p, q] = (mp.iv.mpf(d_hi) if p == q else mp.iv.mpf(0)) - M_EE[p, q]
            L_chk, _ = _iv_ldlt_spd(A_chk)
            assert L_chk is not None, "Ball-arithmetic SPD upper bound check on E^T E failed"

            alpha_opt_lo = mp.iv.sqrt(mp.iv.mpf(d_lo)).a
            alpha_opt_hi = mp.iv.sqrt(mp.iv.mpf(d_hi)).b

            G2_iv = G_iv * G_iv
            M_lo = mp.iv.matrix(k, k)
            M_hi = mp.iv.matrix(k, k)
            for p in range(k):
                for q in range(k):
                    M_lo[p, q] = (mp.iv.mpf(d_lo) if p == q else mp.iv.mpf(0)) - G2_iv[p, q]
                    M_hi[p, q] = (mp.iv.mpf(d_hi) if p == q else mp.iv.mpf(0)) - G2_iv[p, q]
            L_lo, D_lo = _iv_ldlt_spd(M_lo)
            L_hi, D_hi = _iv_ldlt_spd(M_hi)
            assert L_lo is not None and L_hi is not None, "Ball-arithmetic SPD check on d I - G^2 failed"
            q_hi = _iv_ldlt_quad(L_lo, D_lo, h_iv)
            q_lo = _iv_ldlt_quad(L_hi, D_hi, h_iv)
            n0_lo = mp.iv.sqrt(mp.iv.mpf(q_lo.a)).a
            n0_hi = mp.iv.sqrt(mp.iv.mpf(q_hi.b)).b

            w_iv = [_f2iv(F(float(x))) for x in w_gap]
            mu_iv = _f2iv(F(55, 2))
            R_gap_iv = _f2iv(F(15, 2))
            res_iv = [mp.iv.mpf(0)] * m
            for i in range(m):
                s = mp.iv.mpf(0)
                for j in range(k):
                    val = Tb_iv[i, j] - (mu_iv if i == j else mp.iv.mpf(0))
                    s += val * w_iv[j]
                res_iv[i] = s
            sigma_ub = mp.iv.sqrt(sum(r * r for r in res_iv) / sum(x * x for x in w_iv))
            alpha_star_lb = (R_gap_iv - sigma_ub).a
            ratio_ub = (mp.iv.mpf(alpha_opt_hi) / mp.iv.mpf(alpha_star_lb)).b

            assert n0_lo > mp.mpf("0.36") and n0_hi < mp.mpf("0.38")
            assert alpha_star_lb > mp.mpf("8.08e-6")
            assert alpha_opt_hi < mp.mpf("2.019e-5")
            assert ratio_ub < mp.mpf("2.50")

            def _f64_down(val_iv_or_mp):
                val_mp = mp.mpf(val_iv_or_mp.a if hasattr(val_iv_or_mp, "a") else val_iv_or_mp)
                f = float(val_mp)
                while mp.mpf(f) > val_mp:
                    f = math.nextafter(f, -math.inf)
                f_rt = json.loads(json.dumps(f))
                assert f_rt == f and mp.mpf(f_rt) <= val_mp
                return f

            def _f64_up(val_iv_or_mp):
                val_mp = mp.mpf(val_iv_or_mp.b if hasattr(val_iv_or_mp, "b") else val_iv_or_mp)
                f = float(val_mp)
                while mp.mpf(f) < val_mp:
                    f = math.nextafter(f, math.inf)
                f_rt = json.loads(json.dumps(f))
                assert f_rt == f and mp.mpf(f_rt) >= val_mp
                return f

            def _dec_down(val_iv_or_mp, sig=25):
                val_mp = mp.mpf(val_iv_or_mp.a if hasattr(val_iv_or_mp, "a") else val_iv_or_mp)
                s = mp.nstr(val_mp, sig)
                iv_s = mp.iv.mpf(s)
                if iv_s.b > val_mp:
                    adj = val_mp * (mp.mpf(1) - mp.mpf(10) ** (-(sig - 1)))
                    s = mp.nstr(adj, sig)
                    iv_s = mp.iv.mpf(s)
                assert iv_s.b <= val_mp and not s.startswith("[")
                return s

            def _dec_up(val_iv_or_mp, sig=25):
                val_mp = mp.mpf(val_iv_or_mp.b if hasattr(val_iv_or_mp, "b") else val_iv_or_mp)
                s = mp.nstr(val_mp, sig)
                iv_s = mp.iv.mpf(s)
                if iv_s.a < val_mp:
                    adj = val_mp * (mp.mpf(1) + mp.mpf(10) ** (-(sig - 1)))
                    s = mp.nstr(adj, sig)
                    iv_s = mp.iv.mpf(s)
                assert iv_s.a >= val_mp and not s.startswith("[")
                return s

            aopt_lo_f = _f64_down(alpha_opt_lo)
            aopt_hi_f = _f64_up(alpha_opt_hi)
            n0_lo_f = _f64_down(n0_lo)
            n0_hi_f = _f64_up(n0_hi)
            astar_lb_f = _f64_down(alpha_star_lb)
            ratio_ub_f = _f64_up(ratio_ub)

            # Verify exported binary64 floats themselves satisfy the printed coarse inequalities
            assert n0_lo_f > 0.36 and n0_hi_f < 0.38
            assert astar_lb_f > 8.08e-6
            assert aopt_hi_f < 2.019e-5
            assert ratio_ub_f < 2.50

            return {
                "dps": dps,
                "outward_rounded_f64_verified": True,
                "alpha_opt_lo": aopt_lo_f,
                "alpha_opt_hi": aopt_hi_f,
                "norm_N0T_phim_lo": n0_lo_f,
                "norm_N0T_phim_hi": n0_hi_f,
                "alpha_star_gap20_35_lb": astar_lb_f,
                "ratio_alpha_opt_over_alpha_star_ub": ratio_ub_f,
                "exact_outward_strings": {
                    "alpha_opt_lo": _dec_down(alpha_opt_lo),
                    "alpha_opt_hi": _dec_up(alpha_opt_hi),
                    "norm_N0T_phim_lo": _dec_down(n0_lo),
                    "norm_N0T_phim_hi": _dec_up(n0_hi),
                    "alpha_star_gap20_35_lb": _dec_down(alpha_star_lb),
                    "ratio_alpha_opt_over_alpha_star_ub": _dec_up(ratio_ub),
                },
                "certified_bounds": {
                    "norm_N0T_phim_in_0p36_0p38": True,
                    "alpha_star_gt_8p08e-6": True,
                    "alpha_opt_lt_2p019e-5": True,
                    "ratio_lt_2p50": True,
                },
            }
    finally:
        mp.iv.dps = old_iv_dps


def run_suite1_benchmark():
    data = np.load(_data_path("lanczos_recorded_run.npz"))
    lam_np = data["eigenvalues"].astype(np.float64)
    Qhat_np = data["stored_vectors"].astype(np.float64)
    alpha_np = data["alpha"].astype(np.float64)
    beta_np = data["beta"].astype(np.float64)
    N, m = Qhat_np.shape
    k = m - 1
    A_np = np.diag(lam_np)

    d_np = np.linalg.norm(Qhat_np, axis=0)
    Q_np = Qhat_np / d_np[None, :]
    Tk_np = np.diag(alpha_np) + np.diag(beta_np[:-1], 1) + np.diag(beta_np[:-1], -1)
    Tbar_np = np.vstack([Tk_np, np.zeros((1, k))])
    Tbar_np[k, k - 1] = beta_np[-1]

    F_Q = A_np @ Q_np[:, :k] - Q_np @ Tbar_np
    F_hat = A_np @ Qhat_np[:, :k] - Qhat_np @ Tbar_np

    # Paige-Chen lift U_+ on R^{Nm}
    R = np.triu(Q_np.T @ Q_np, 1)
    C = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
    K = np.eye(m) - C
    blocks = []
    Kpow = np.eye(m)
    for _ in range(m):
        blocks.append(Q_np @ C @ Kpow)
        Kpow = Kpow @ K
    U_plus = np.vstack(blocks)
    U = U_plus[:, :k]
    A0 = np.kron(np.eye(m), A_np)
    E = A0 @ U - U_plus @ Tbar_np

    ortho_err_Q = float(np.linalg.norm(U_plus.T @ U_plus - np.eye(m), 2))
    E_norm = float(np.linalg.norm(E, 2))
    E_frob = float(np.linalg.norm(E, "fro"))
    e_mf, ef_mf, _ = matrix_free_gram_E_norms(Q_np, F_Q, alpha_np, beta_np)
    assert abs(e_mf - E_norm) < 1e-14 and abs(ef_mf - E_frob) < 1e-14

    G_mat = 0.5 * (U.T @ E + E.T @ U)
    E_perp = E - U @ G_mat
    eigvals, eigvecs = np.linalg.eigh(E_norm**2 * np.eye(k) - G_mat @ G_mat)
    eigvals = np.maximum(eigvals, 0.0)
    Q0_pinv = eigvecs @ np.diag(np.where(eigvals > 1e-30 * E_norm**2, 1.0 / np.sqrt(eigvals), 0.0)) @ eigvecs.T
    K0 = E_perp @ Q0_pinv
    Delta_opt = -U @ G_mat @ U.T - E_perp @ U.T - U @ E_perp.T + K0 @ G_mat @ K0.T
    Delta_opt = 0.5 * (Delta_opt + Delta_opt.T)

    # Balanced dilation in blocks 1..m+2 (Theorem 4.3)
    J = np.vstack([np.eye(N) for _ in range(m)]) / np.sqrt(m)
    H = J.T @ Delta_opt @ J
    kappa_b = float(np.sqrt(2.0 * m))
    alpha_B_bal = np.zeros((N * (m + 2), N * (m + 2)))
    alpha_B_bal[: N * m, : N * m] = Delta_opt
    alpha_B_bal[N * m : N * (m + 1), N * m : N * (m + 1)] = -H
    A0_bal = np.kron(np.eye(m + 2), A_np)
    A_bal = A0_bal + alpha_B_bal

    J_b = np.vstack([J / np.sqrt(2.0), np.eye(N) / np.sqrt(2.0), np.zeros((N, N))])
    W_b = np.vstack([np.zeros((N * (m + 1), N)), np.eye(N)])
    c_b = 1.0 / kappa_b
    D_b = kappa_b * J_b.T
    L_b = c_b * J_b + np.sqrt(1.0 - c_b**2) * W_b
    U_b = np.vstack([U_plus, np.zeros((2 * N, m))])

    rec_err_bal = float(np.linalg.norm(A_bal @ U_b[:, :k] - U_b @ Tbar_np, 2))
    obs_err_bal = float(np.linalg.norm(D_b @ U_b - Q_np, 2))
    comp_J_bal = float(np.linalg.norm(J_b.T @ A_bal @ J_b - A_np, 2))
    comp_L_bal = float(np.linalg.norm(L_b.T @ A_bal @ L_b - A_np, 2))
    comp_DL_bal = float(np.linalg.norm(D_b @ A_bal @ L_b - A_np, 2))
    core_intertwine_bal = float(np.linalg.norm(D_b @ A0_bal - A_np @ D_b, 2))
    id_res_bal = float(np.linalg.norm(F_Q + D_b @ alpha_B_bal @ U_b[:, :k], 2))
    alpha_bal_norm = float(np.linalg.norm(alpha_B_bal, 2))

    # Two-stack balanced realization for raw columns Qhat (Theorem 4.5, both d_*=d_max and d_*=sqrt(1.01))
    d_max = float(np.max(d_np))
    A0_2m = np.kron(np.eye(2 * m), A_np)
    raw_info = {}
    for label, d_star in [("dmax", d_max), ("uniform_sqrt_1p01", float(np.sqrt(1.01)))]:
        s_raw = max(np.sqrt(2.0) * d_star, 1.0 / np.sqrt(2.0 * m))
        c_vec = d_np / s_raw
        s_vec = np.sqrt(1.0 - c_vec**2)
        U_tilde_plus = np.vstack([U_plus * c_vec[None, :], U_plus * s_vec[None, :]])
        U_tilde = U_tilde_plus[:, :k]
        E_tilde = A0_2m @ U_tilde - U_tilde_plus @ Tbar_np
        ortho_r = float(np.linalg.norm(U_tilde_plus.T @ U_tilde_plus - np.eye(m), 2))
        et_norm = float(np.linalg.norm(E_tilde, 2))
        et_bnd = E_norm + 2.0 * float(np.max(beta_np * np.abs(d_np[:-1] - d_np[1:]) / d_star))
        G_tilde = 0.5 * (U_tilde.T @ E_tilde + E_tilde.T @ U_tilde)
        E_tilde_perp = E_tilde - U_tilde @ G_tilde
        ev_r, evec_r = np.linalg.eigh(et_norm**2 * np.eye(k) - G_tilde @ G_tilde)
        ev_r = np.maximum(ev_r, 0.0)
        Q0r_pinv = evec_r @ np.diag(np.where(ev_r > 1e-30 * et_norm**2, 1.0 / np.sqrt(ev_r), 0.0)) @ evec_r.T
        K0r = E_tilde_perp @ Q0r_pinv
        Delta_raw = -U_tilde @ G_tilde @ U_tilde.T - E_tilde_perp @ U_tilde.T - U_tilde @ E_tilde_perp.T + K0r @ G_tilde @ K0r.T
        Delta_raw = 0.5 * (Delta_raw + Delta_raw.T)
        J1_raw = np.vstack([J, np.zeros((N * m, N))])
        H_raw = J1_raw.T @ Delta_raw @ J1_raw
        kappa_raw = float(np.sqrt(2.0 * m) * s_raw)
        alpha_B_raw = np.zeros((N * (2 * m + 2), N * (2 * m + 2)))
        alpha_B_raw[: 2 * N * m, : 2 * N * m] = Delta_raw
        alpha_B_raw[2 * N * m : N * (2 * m + 1), 2 * N * m : N * (2 * m + 1)] = -H_raw
        A0_rf = np.kron(np.eye(2 * m + 2), A_np)
        A_rf = A0_rf + alpha_B_raw
        J_raw = np.vstack([J1_raw / np.sqrt(2.0), np.eye(N) / np.sqrt(2.0), np.zeros((N, N))])
        W_raw = np.vstack([np.zeros((N * (2 * m + 1), N)), np.eye(N)])
        c_raw_inv = 1.0 / kappa_raw
        D_raw = kappa_raw * J_raw.T
        L_raw = c_raw_inv * J_raw + np.sqrt(1.0 - c_raw_inv**2) * W_raw
        U_rf = np.vstack([U_tilde_plus, np.zeros((2 * N, m))])
        rec_r = float(np.linalg.norm(A_rf @ U_rf[:, :k] - U_rf @ Tbar_np, 2))
        obs_r = float(np.linalg.norm(D_raw @ U_rf - Qhat_np, 2))
        comp_J_r = float(np.linalg.norm(J_raw.T @ A_rf @ J_raw - A_np, 2))
        comp_L_r = float(np.linalg.norm(L_raw.T @ A_rf @ L_raw - A_np, 2))
        comp_DL_r = float(np.linalg.norm(D_raw @ A_rf @ L_raw - A_np, 2))
        inter_r = float(np.linalg.norm(D_raw @ A0_rf - A_np @ D_raw, 2))
        id_r = float(np.linalg.norm(F_hat + D_raw @ alpha_B_raw @ U_rf[:, :k], 2))
        assert ortho_r < 1e-13 and et_norm <= et_bnd + 1e-15 and rec_r < 1e-12 and obs_r < 1e-13
        assert comp_J_r < 1e-13 and comp_L_r < 1e-13 and comp_DL_r < 1e-13 and inter_r == 0.0 and id_r < 1e-13
        raw_info[label] = {
            "d_star": d_star,
            "kappa_raw": kappa_raw,
            "E_tilde_norm2": et_norm,
            "E_tilde_analytic_bound": et_bnd,
            "alpha_raw_norm2": float(np.linalg.norm(alpha_B_raw, 2)),
            "rec_err": rec_r,
            "obs_err": obs_r,
            "comp_J_err": comp_J_r,
            "comp_L_err": comp_L_r,
            "comp_DL_err": comp_DL_r,
            "core_intertwine_err": inter_r,
        }

    # Exact rational P_A(Z_m) e_1 and 60-digit Ritz lower bound (Theorem 3.3)
    lam_f = [F(float(x)) for x in lam_np]
    alpha_f = [F(float(x)) for x in alpha_np]
    beta_f = [F(float(x)) for x in beta_np]
    Z_f = build_Zm_frac(alpha_f, beta_f)
    e1 = [F(1)] + [F(0)] * k

    mp.iv.dps = 60
    v_pa = list(e1)
    for lam_i in lam_f:
        Zv = matvec_frac(Z_f, v_pa)
        v_pa = [Zv[j] - lam_i * v_pa[j] for j in range(m)]
    pa_norm_sq_frac = l2_sq_frac(v_pa)
    pa_norm_iv = mp.iv.sqrt(mp.iv.mpf(pa_norm_sq_frac.numerator) / mp.iv.mpf(pa_norm_sq_frac.denominator))
    assert certify_pmin_rational_lb(lam_f, pa_norm_sq_frac, F(11, 10**7))
    beta_prod = F(1)
    for j in range(N):
        beta_prod *= beta_f[j]
    assert v_pa[N] == beta_prod
    with mp.workdps(60):
        pa_lo = mp.mpf(pa_norm_iv.a)
        def max_prod(al):
            return max(mp.fprod(abs(lam_np[l] - lam_np[i]) + al for l in range(N) if l != i) for i in range(N))
        lo, hi = mp.mpf(0), mp.mpf(1)
        for _ in range(200):
            mid = (lo + hi) / 2
            if mid * max_prod(mid) < pa_lo:
                lo = mid
            else:
                hi = mid
        alpha_scalar_pa_lb = certify_downward_f64_lb(
            float(lo), lambda c_f: certify_pmin_rational_lb(lam_f, pa_norm_sq_frac, c_f)
        )
    pa_norm_iv_str = exact_sqrt_decimal_enclosure(pa_norm_sq_frac, frac_digits=25)

    ritz_lb_60, ritz_info_60 = mp_max_ritz_lower_bound(lam_f, alpha_f, beta_f, dps=60)
    sv_lb_60, sv_info_60 = mp_sv_lower_bound(lam_f, alpha_f, beta_f, dps=60)
    assert sv_lb_60 >= ritz_lb_60 - 1e-14

    # Verify Corollary 3.3 exact-alpha_opt coupling (Legendre tail + full-band Chebyshev-II)
    U_k = U_plus[:, :k]
    phi_m_vec = U_plus[:, k]
    G_mat_c = 0.5 * (U_k.T @ E + E.T @ U_k)
    E_perp_mat = E - U_k @ (U_k.T @ E)
    evG, VG = np.linalg.eigh(G_mat_c)
    m0_d = np.sqrt(np.maximum(0.0, E_norm**2 - evG**2))
    m0_pinv = np.where(m0_d > 1e-13 * E_norm, 1.0 / m0_d, 0.0)
    N0_mat = E_perp_mat @ ((VG * m0_pinv) @ VG.T)
    n0_phim = float(np.linalg.norm(N0_mat.T @ phi_m_vec, 2))
    gamma_m_val = 1.0 - n0_phim**2
    assert gamma_m_val > 0.0
    u_coup = phi_m_vec - N0_mat @ (N0_mat.T @ phi_m_vec)
    u_coup = u_coup - U_k @ (U_k.T @ u_coup)
    L_tail = 40
    ns_leg = np.arange(1, L_tail, dtype=float)
    off_leg = ns_leg / np.sqrt(4.0 * ns_leg**2 - 1.0)
    J_leg = np.diag(off_leg, 1) + np.diag(off_leg, -1)
    a_tail_leg = 0.5 * E_norm
    om_leg = np.sqrt(E_norm * (E_norm - a_tail_leg) / gamma_m_val)
    nf_b = Delta_opt.shape[0]
    B_leg = np.zeros((nf_b + L_tail, nf_b + L_tail))
    B_leg[:nf_b, :nf_b] = Delta_opt
    B_leg[nf_b:, nf_b:] = a_tail_leg * J_leg
    B_leg[:nf_b, nf_b] = om_leg * u_coup
    B_leg[nf_b, :nf_b] = om_leg * u_coup
    cor33_leg_norm_err = float(abs(np.linalg.norm(B_leg, 2) - E_norm) / E_norm)
    assert cor33_leg_norm_err < 1e-12
    # Full-band Chebyshev-II tail (alpha_tail = alpha_opt, C_mu = 2)
    J_ch = 0.5 * (np.diag(np.ones(L_tail - 1), 1) + np.diag(np.ones(L_tail - 1), -1))
    om_ch = E_norm / np.sqrt(2.0 * gamma_m_val)
    B_ch = np.zeros((nf_b + L_tail, nf_b + L_tail))
    B_ch[:nf_b, :nf_b] = Delta_opt
    B_ch[nf_b:, nf_b:] = E_norm * J_ch
    B_ch[:nf_b, nf_b] = om_ch * u_coup
    B_ch[nf_b, :nf_b] = om_ch * u_coup
    cor33_fullband_norm_err = float(abs(np.linalg.norm(B_ch, 2) - E_norm) / E_norm)
    assert cor33_fullband_norm_err < 1e-8
    cor33_info = {
        "norm_N0T_phim": n0_phim,
        "gamma_m": gamma_m_val,
        "L_tail_truncation": L_tail,
        "legendre_exact_alpha_rel_norm_err": cor33_leg_norm_err,
        "fullband_cheb2_rel_norm_err": cor33_fullband_norm_err,
        "note": "40-site finite-truncation floating-point norm checks; infinite-operator AC spectrum follows from Corollary 3.3(ii) via the ball-certified ||N_0^* phi_25||_2 < 1.",
    }

    # Independent outward ball-arithmetic certification (mp.iv) on stored 24-step data
    _, _, Vt_E = np.linalg.svd(E, full_matrices=False)
    M_gap_20_35 = Tbar_np - 27.5 * np.vstack([np.eye(k), np.zeros((1, k))])
    _, _, Vt_gap = np.linalg.svd(M_gap_20_35, full_matrices=False)
    ball_certs = certify_benchmark_ball_bounds(
        lam_np, Qhat_np, alpha_np, beta_np, Vt_E[0, :], Vt_gap[-1, :], dps=60
    )

    F_Q_norm2 = float(np.linalg.norm(F_Q, 2))
    F_hat_norm2 = float(np.linalg.norm(F_hat, 2))
    kappa_opt = float(np.sqrt(m))
    _, _, delta0_norm2, _ = matrix_free_gram_E_norms(Q_np, F_Q, alpha_np, beta_np, return_delta0=True)
    # Full a priori hierarchy (eq. 4.4 and Prop. 4.1 delta_k)
    f_max = float(np.max(np.linalg.norm(F_Q, axis=0)))
    p_max = float(np.max(np.abs(beta_np * np.sum(Q_np[:, :-1] * Q_np[:, 1:], axis=0))))
    mu_val = float(np.sqrt(4 * k * p_max**2 + 2 * k * (k - 1) * f_max**2))
    eq44_bound = 2 * k * f_max + 4 * k * float(np.sqrt((4 * k**2 + 3 * k - 1) / 3.0)) * mu_val
    u32 = 2.0 ** (-24)
    gN2 = (N + 2) * u32 / (1.0 - (N + 2) * u32)
    delta_k_bound = 64 * k**2 * (1.0 + 4.0 * float(np.sqrt(2.0 / 3.0)) * k * (k + 1)) * (6.0 * gN2 * 1.0) * 100.0

    kappa_raw_opt_dmax = float(max(1.0, np.sqrt(2.0 * m) * d_max))
    kappa_raw_opt_unif = float(max(1.0, np.sqrt(2.0 * m) * np.sqrt(1.01)))
    assert alpha_bal_norm >= F_Q_norm2 / kappa_opt and alpha_bal_norm >= sv_lb_60 and sv_lb_60 >= ritz_lb_60 - 1e-14
    assert raw_info["dmax"]["alpha_raw_norm2"] >= F_hat_norm2 / kappa_raw_opt_dmax

    return {
        "N": N,
        "k": k,
        "Q_norm2": float(np.linalg.norm(Q_np, 2)),
        "Qhat_norm2": float(np.linalg.norm(Qhat_np, 2)),
        "d_min": float(np.min(d_np)),
        "d_max": d_max,
        "F_Q_norm2": F_Q_norm2,
        "F_hat_norm2": F_hat_norm2,
        "E_norm2": E_norm,
        "E_frob": E_frob,
        "Delta0_norm2": delta0_norm2,
        "Delta0_over_E": delta0_norm2 / E_norm,
        "eq44_bound": eq44_bound,
        "delta_k_bound": delta_k_bound,
        "kappa_opt": kappa_opt,
        "kappa_raw_opt_dmax": kappa_raw_opt_dmax,
        "kappa_raw_opt_uniform": kappa_raw_opt_unif,
        "cor33_exact_alpha_coupling": cor33_info,
        "ball_certificates": ball_certs,
        "normalized_balanced": {
            "kappa_b": kappa_b,
            "alpha_bal_norm2": alpha_bal_norm,
            "ortho_err": ortho_err_Q,
            "rec_err": rec_err_bal,
            "obs_err": obs_err_bal,
            "comp_J_err": comp_J_bal,
            "comp_L_err": comp_L_bal,
            "comp_DL_err": comp_DL_bal,
            "core_intertwine_err": core_intertwine_bal,
            "exact_residual_identity_err": id_res_bal,
        },
        "raw_two_stack_dmax": raw_info["dmax"],
        "raw_two_stack_uniform_sqrt_1p01": raw_info["uniform_sqrt_1p01"],
        "necessary_lower_bounds": {
            "F_Q_over_kappa_opt": F_Q_norm2 / kappa_opt,
            "F_Q_over_kappa_b": F_Q_norm2 / kappa_b,
            "F_hat_over_kappa_raw_opt": F_hat_norm2 / kappa_raw_opt_dmax,
            "F_hat_over_kappa_raw_bal": F_hat_norm2 / raw_info["dmax"]["kappa_raw"],
            "ritz_lb_60digits": ritz_info_60,
            "sv_lb_60digits": sv_info_60,
            "ratio_alpha_opt_to_sv": E_norm / sv_lb_60,
            "P_min_norm_iv": pa_norm_iv_str,
            "P_min_certified_rational_lb": "11/10000000",
            "alpha_scalar_P_min_lb": alpha_scalar_pa_lb,
        },
        "_arrays": {
            "lam_np": lam_np,
            "Qhat_np": Qhat_np,
            "Q_np": Q_np,
            "alpha_np": alpha_np,
            "beta_np": beta_np,
            "Tk_np": Tk_np,
            "Tbar_np": Tbar_np,
            "B_opt": A0 + Delta_opt,
        },
    }


# ---------------------------------------------------------------------------
# Suite 2: Full 54-run Option 1 sweep across all comparison_data/*.npz
# ---------------------------------------------------------------------------
def run_suite2_full_54_sweep():
    comp_meta = json.loads(_data_path("comparison_data", "comparison_results.json").read_text(encoding="utf-8"))
    cert_map = {}
    for item in comp_meta.get("intervals", []):
        cert_map[(item["family"], item["n"], item["p"])] = item

    rows = []
    min_dup_overlap = 1.0
    total_dup_pairs = 0
    max_scale_rel_diff = 0.0
    by_base_key = {}

    base_arrays = {}
    for fam in ["diagonal", "hadamard"]:
        for n_val in [8, 16, 32]:
            for p_bits in [11, 24, 53]:
                for exp_a in [0, -20, 20]:
                    fname = f"{fam}_n{n_val}_p{p_bits}_e{exp_a}.npz"
                    sd = np.load(_data_path("comparison_data", fname))
                    lam_s = sd["eigenvalues"].astype(np.float64)
                    Qhat_s = sd["raw"].astype(np.float64)
                    al_s = sd["alpha"].astype(np.float64)
                    be_s = sd["beta"].astype(np.float64)
                    A_s = sd["A"].astype(np.float64)
                    a_scale = float(2.0**exp_a)
                    if exp_a == 0:
                        base_arrays[(fam, n_val, p_bits)] = (A_s, lam_s, Qhat_s, al_s, be_s)
                    else:
                        A0_ref, lam0_ref, Qhat0_ref, al0_ref, be0_ref = base_arrays[(fam, n_val, p_bits)]
                        assert np.array_equal(A_s / a_scale, A0_ref)
                        assert np.array_equal(lam_s / a_scale, lam0_ref)
                        assert np.array_equal(Qhat_s, Qhat0_ref)
                        assert np.array_equal(al_s / a_scale, al0_ref)
                        assert np.array_equal(be_s / a_scale, be0_ref)
                    ks = len(al_s)
                    ms = ks + 1
                    d_s = np.linalg.norm(Qhat_s, axis=0)
                    Q_s = Qhat_s / d_s[None, :]
                    dmax_s = float(np.max(d_s))
                    kopt_s = float(np.sqrt(ms))
                    kb_s = float(np.sqrt(2.0 * ms))
                    Tk_s = np.diag(al_s) + np.diag(be_s[:-1], 1) + np.diag(be_s[:-1], -1)
                    Tb_s = np.vstack([Tk_s, np.zeros((1, ks))])
                    Tb_s[ks, ks - 1] = be_s[-1]

                    if p_bits == 53 and exp_a == 0:
                        dps_use = 50 if n_val == 8 else 35
                        hp = mp_matrix_free_E_and_raw(A_s, Qhat_s, al_s, be_s, dps=dps_use)
                        alpha_opt = hp["alpha_opt"]
                        delta0_norm2 = hp["delta0_norm2"]
                        E_frob = hp["E_frob"]
                        FQ_norm = hp["F_norm2"]
                        Fhat_norm = hp["Fhat_norm2"]
                        alpha_raw_dmax = hp["raw_dmax"]["alpha_raw"]
                        raw_bnd_dmax = hp["raw_dmax"]["analytic_bound"]
                        kraw_opt_dmax = hp["raw_dmax"]["kappa_raw_opt"]
                        kraw_bal_dmax = hp["raw_dmax"]["kappa_raw_bal"]
                        alpha_raw_unif = hp["raw_uniform"]["alpha_raw"]
                        kraw_opt_unif = hp["raw_uniform"]["kappa_raw_opt"]
                        kraw_bal_unif = hp["raw_uniform"]["kappa_raw_bal"]
                        rlb_s, _ = mp_max_ritz_lower_bound(
                            [F(float(x)) for x in lam_s],
                            [F(float(x)) for x in al_s],
                            [F(float(x)) for x in be_s],
                            dps=dps_use,
                        )
                        svlb_s, _ = mp_sv_lower_bound(
                            [F(float(x)) for x in lam_s],
                            [F(float(x)) for x in al_s],
                            [F(float(x)) for x in be_s],
                            dps=dps_use,
                        )
                    elif p_bits == 53 and exp_a != 0:
                        # Exact power-of-two rescaling of A, eigenvalues, Qhat, alpha, beta
                        # was asserted above; derive p=53 diagnostics by exact homogeneity.
                        ref = by_base_key[(fam, n_val, p_bits)]
                        alpha_opt = ref["alpha_opt"] * a_scale
                        delta0_norm2 = ref["delta0_norm2"] * a_scale
                        E_frob = ref["E_frob"] * a_scale
                        FQ_norm = ref["F_Q_norm2"] * a_scale
                        Fhat_norm = ref["F_hat_norm2"] * a_scale
                        alpha_raw_dmax = ref["alpha_raw_dmax"] * a_scale
                        raw_bnd_dmax = ref["raw_bnd_dmax"] * a_scale
                        kraw_opt_dmax = ref["kappa_raw_opt_dmax"]
                        kraw_bal_dmax = ref["kappa_raw_bal_dmax"]
                        alpha_raw_unif = ref["alpha_raw_uniform"] * a_scale
                        kraw_opt_unif = ref["kappa_raw_opt_uniform"]
                        kraw_bal_unif = ref["kappa_raw_bal_uniform"]
                        rlb_s = ref["ritz_lb"] * a_scale
                        svlb_s = ref["sv_lb"] * a_scale
                    else:
                        FQ_s = A_s @ Q_s[:, :ks] - Q_s @ Tb_s
                        Fhat_s = A_s @ Qhat_s[:, :ks] - Qhat_s @ Tb_s
                        FQ_norm = float(np.linalg.norm(FQ_s, 2))
                        Fhat_norm = float(np.linalg.norm(Fhat_s, 2))
                        R_s = np.triu(Q_s.T @ Q_s, 1)
                        C_s = solve_triangular(np.eye(ms) + R_s, np.eye(ms), lower=False)
                        K_s = np.eye(ms) - C_s
                        blocks_s = []
                        Kp = np.eye(ms)
                        for _ in range(ms):
                            blocks_s.append(Q_s @ C_s @ Kp)
                            Kp = Kp @ K_s
                        U_plus_s = np.vstack(blocks_s)
                        E_s = np.kron(np.eye(ms), A_s) @ U_plus_s[:, :ks] - U_plus_s @ Tb_s
                        alpha_opt = float(np.linalg.norm(E_s, 2))
                        E_frob = float(np.linalg.norm(E_s, "fro"))
                        em_chk, ef_chk, delta0_norm2, _ = matrix_free_gram_E_norms(Q_s, FQ_s, al_s, be_s, return_delta0=True)
                        assert abs(em_chk - alpha_opt) <= 1e-11 * a_scale
                        assert abs(ef_chk - E_frob) <= 1e-11 * a_scale
                        assert delta0_norm2 <= (2.0 / np.sqrt(3.0)) * alpha_opt + 1e-12 * a_scale

                        A0_2ms = np.kron(np.eye(2 * ms), A_s)
                        raw_tmp = {}
                        for lbl, ds in [("dmax", dmax_s), ("unif", float(np.sqrt(1.01)))]:
                            sig_opt = max(np.sqrt(2.0) * ds, 1.0 / np.sqrt(ms))
                            cv = d_s / sig_opt
                            wv = np.sqrt(1.0 - cv**2)
                            Ut = np.vstack([U_plus_s * cv[None, :], U_plus_s * wv[None, :]])
                            Et = A0_2ms @ Ut[:, :ks] - Ut @ Tb_s
                            et_n = float(np.linalg.norm(Et, 2))
                            ex = 2.0 * float(np.max(be_s * np.abs(d_s[:-1] - d_s[1:]) / ds))
                            assert et_n <= alpha_opt + ex + 1e-12 * a_scale
                            raw_tmp[lbl] = (
                                et_n,
                                alpha_opt + ex,
                                float(np.sqrt(ms) * sig_opt),
                                float(np.sqrt(2.0 * ms) * max(np.sqrt(2.0) * ds, 1.0 / np.sqrt(2.0 * ms))),
                            )
                        alpha_raw_dmax, raw_bnd_dmax, kraw_opt_dmax, kraw_bal_dmax = raw_tmp["dmax"]
                        alpha_raw_unif, _, kraw_opt_unif, kraw_bal_unif = raw_tmp["unif"]
                        rlb_s, _ = fast_ritz_lower_bound(lam_s, al_s, be_s)
                        svlb_s, _ = fast_sv_lower_bound(lam_s, al_s, be_s)

                    assert alpha_opt >= svlb_s - 1e-13 * a_scale
                    assert svlb_s >= rlb_s - 1e-13 * a_scale
                    assert alpha_opt >= rlb_s - 1e-15 * a_scale
                    assert alpha_opt >= FQ_norm / kopt_s - 1e-15 * a_scale
                    assert alpha_raw_dmax >= Fhat_norm / kraw_opt_dmax - 1e-15 * a_scale

                    th_k, Y_k = np.linalg.eigh(Tk_s)
                    X_k = Qhat_s[:, :ks] @ Y_k
                    xnorms = np.linalg.norm(X_k, axis=0)
                    accepted = []
                    for r in range(ks):
                        if xnorms[r] <= 0:
                            continue
                        zr = X_k[:, r] / xnorms[r]
                        res_r = float(np.linalg.norm(A_s @ zr - th_k[r] * zr, 2))
                        ni = int(np.argmin(np.abs(lam_s - th_k[r])))
                        if res_r <= 1e-4 * a_scale and abs(th_k[r] - lam_s[ni]) <= 1e-4 * a_scale:
                            accepted.append((ni, r, zr))
                    for a_idx in range(len(accepted)):
                        for b_idx in range(a_idx + 1, len(accepted)):
                            if accepted[a_idx][0] == accepted[b_idx][0]:
                                ov = float(abs(accepted[a_idx][2] @ accepted[b_idx][2]))
                                min_dup_overlap = min(min_dup_overlap, ov)
                                total_dup_pairs += 1

                    cinfo = cert_map.get((fam, n_val, p_bits), {})
                    row = {
                        "family": fam,
                        "N": n_val,
                        "k": ks,
                        "p": p_bits,
                        "exp_a": exp_a,
                        "a": a_scale,
                        "alpha_opt": alpha_opt,
                        "alpha_opt_norm": alpha_opt / a_scale,
                        "delta0_norm2": delta0_norm2,
                        "delta0_over_E": delta0_norm2 / alpha_opt if alpha_opt > 0 else 1.0,
                        "E_frob": E_frob,
                        "E_frob_norm": E_frob / a_scale,
                        "alpha_raw_dmax": alpha_raw_dmax,
                        "alpha_raw_dmax_norm": alpha_raw_dmax / a_scale,
                        "raw_bnd_dmax": raw_bnd_dmax,
                        "alpha_raw_uniform": alpha_raw_unif,
                        "alpha_raw_uniform_norm": alpha_raw_unif / a_scale,
                        "F_Q_norm2": FQ_norm,
                        "F_hat_norm2": Fhat_norm,
                        "F_Q_over_kopt": FQ_norm / kopt_s,
                        "F_Q_over_kopt_norm": (FQ_norm / kopt_s) / a_scale,
                        "F_Q_over_kb": FQ_norm / kb_s,
                        "ritz_lb": rlb_s,
                        "ritz_lb_norm": rlb_s / a_scale,
                        "sv_lb": svlb_s,
                        "sv_lb_norm": svlb_s / a_scale,
                        "ratio_alpha_opt_to_ritz": alpha_opt / rlb_s if rlb_s > 0 else None,
                        "ratio_alpha_opt_to_sv": alpha_opt / svlb_s if svlb_s > 0 else None,
                        "kappa_opt": kopt_s,
                        "kappa_b": kb_s,
                        "kappa_raw_opt_dmax": kraw_opt_dmax,
                        "kappa_raw_opt_uniform": kraw_opt_unif,
                        "kappa_raw_bal_dmax": kraw_bal_dmax,
                        "kappa_raw_bal_uniform": kraw_bal_unif,
                        "cert_frob_radius": cinfo.get("certified_radius"),
                        "cert_frob_inherited_from_archive": bool(cinfo and cinfo.get("certified_radius") is not None),
                    }
                    rows.append(row)
                    if exp_a == 0:
                        by_base_key[(fam, n_val, p_bits)] = row
                    else:
                        ref = by_base_key[(fam, n_val, p_bits)]
                        max_scale_rel_diff = max(
                            max_scale_rel_diff,
                            abs(row["alpha_opt_norm"] - ref["alpha_opt_norm"]) / max(ref["alpha_opt_norm"], 1e-30),
                        )

    return {
        "total_runs": len(rows),
        "total_accepted_duplicate_pairs": total_dup_pairs,
        "min_duplicate_overlap": min_dup_overlap,
        "max_scale_invariance_rel_diff": max_scale_rel_diff,
        "rows_a1": [r for r in rows if r["exp_a"] == 0],
    }


# ---------------------------------------------------------------------------
# Suite 3: 100-digit independent reorthogonalized Lanczos on NEW A_b & A_raw
# ---------------------------------------------------------------------------
def run_suite3_100digit_balanced():
    results = {}
    with mp.workdps(100):
        for fam in ["diagonal", "hadamard"]:
            sd = np.load(_data_path("comparison_data", f"{fam}_n8_p24_e0.npz"))
            A_np = sd["A"].astype(np.float64)
            Qhat_np = sd["raw"].astype(np.float64)
            al_np = sd["alpha"].astype(np.float64)
            be_np = sd["beta"].astype(np.float64)
            N, m = Qhat_np.shape
            k = m - 1

            A_m = mp.matrix([[mp.mpf(float(A_np[i, j])) for j in range(N)] for i in range(N)])
            Qhat_m = mp.matrix([[mp.mpf(float(Qhat_np[i, j])) for j in range(m)] for i in range(N)])
            al_m = [mp.mpf(float(x)) for x in al_np]
            be_m = [mp.mpf(float(x)) for x in be_np]
            d_m = [mp.sqrt(sum(Qhat_m[i, j] ** 2 for i in range(N))) for j in range(m)]
            Q_m = mp.matrix([[Qhat_m[i, j] / d_m[j] for j in range(m)] for i in range(N)])

            Tb_m = mp.zeros(m, k)
            for j in range(k):
                Tb_m[j, j] = al_m[j]
                if j + 1 < k:
                    Tb_m[j, j + 1] = be_m[j]
                    Tb_m[j + 1, j] = be_m[j]
            Tb_m[k, k - 1] = be_m[k - 1]

            # Build U_+ in 100-digit mpmath
            QTQ = Q_m.T * Q_m
            R_m = mp.zeros(m, m)
            for i in range(m):
                for j in range(i + 1, m):
                    R_m[i, j] = QTQ[i, j]
            C_m = mp.eye(m)
            for col in range(m):
                for row in range(col - 1, -1, -1):
                    C_m[row, col] = -sum(R_m[row, t] * C_m[t, col] for t in range(row + 1, col + 1))
            K_m = mp.eye(m) - C_m

            Uplus = mp.zeros(N * m, m)
            Kp = mp.eye(m)
            for r in range(m):
                blk = Q_m * C_m * Kp
                for i in range(N):
                    for j in range(m):
                        Uplus[r * N + i, j] = blk[i, j]
                Kp = Kp * K_m
            U = Uplus[:, :k]

            def apply_A0_blocks(X, n_blocks):
                out = mp.zeros(N * n_blocks, X.cols)
                for r in range(n_blocks):
                    sub = A_m * X[r * N : (r + 1) * N, :]
                    for i in range(N):
                        for j in range(X.cols):
                            out[r * N + i, j] = sub[i, j]
                return out

            def build_davis_interior(U_in, E_in):
                """Return low-rank factors (Z, M_sym, d_val) for interior Davis completion Delta_d = -Z M_sym Z^T."""
                G = mp.mpf("0.5") * (U_in.T * E_in + E_in.T * U_in)
                evE, _ = mp.eigh(mp.mpf("0.5") * (E_in.T * E_in + (E_in.T * E_in).T))
                e_norm = mp.sqrt(evE[evE.rows - 1])
                d_val = (mp.mpf(1) + mp.mpf("1e-40")) * e_norm
                E_perp = E_in - U_in * G
                Dmat = d_val * d_val * mp.eye(k) - G * G
                Dmat = mp.mpf("0.5") * (Dmat + Dmat.T)
                evD, VD = mp.eigh(Dmat)
                Qd = VD * mp.diag([mp.sqrt(x) for x in evD]) * VD.T
                Qd_inv = VD * mp.diag([mp.mpf(1) / mp.sqrt(x) for x in evD]) * VD.T
                Kd = E_perp * Qd_inv
                Z = mp.zeros(U_in.rows, 2 * k)
                for i in range(U_in.rows):
                    for j in range(k):
                        Z[i, j] = U_in[i, j]
                        Z[i, k + j] = Kd[i, j]
                Ms = mp.zeros(2 * k, 2 * k)
                for i in range(k):
                    for j in range(k):
                        Ms[i, j] = G[i, j]
                        Ms[i, k + j] = Qd[i, j]
                        Ms[k + i, j] = Qd[i, j]
                        Ms[k + i, k + j] = -G[i, j]
                return Z, Ms, d_val

            def run_exact_lanczos_100(matvec_fn, b_vec, steps):
                dim = b_vec.rows
                Phi = mp.zeros(dim, steps + 1)
                nb = mp.sqrt(sum(b_vec[i] ** 2 for i in range(dim)))
                for i in range(dim):
                    Phi[i, 0] = b_vec[i] / nb
                al_out, be_out = [], []
                for j in range(steps):
                    v = Phi[:, j]
                    w = matvec_fn(v)
                    if j > 0:
                        w = w - be_out[-1] * Phi[:, j - 1]
                    aj = (v.T * w)[0]
                    w = w - aj * v
                    # Double classical Gram-Schmidt full reorthogonalization in 100-digit arithmetic
                    for _ in range(2):
                        for l in range(j + 1):
                            c = (Phi[:, l].T * w)[0]
                            w = w - c * Phi[:, l]
                    bj = mp.sqrt(sum(w[i] ** 2 for i in range(dim)))
                    al_out.append(aj)
                    be_out.append(bj)
                    for i in range(dim):
                        Phi[i, j + 1] = w[i] / bj
                return Phi, al_out, be_out

            # --- 1) Balanced Q realization A_b (Theorem 4.1, size N*(m+2) = 152) ---
            E_m = apply_A0_blocks(U, m) - Uplus * Tb_m
            Zb, Mb, d_b = build_davis_interior(U, E_m)
            # J^T Zb = (1/sqrt(m)) sum_{r=0}^{m-1} Zb[r*N:(r+1)*N, :]
            JTZb = mp.zeros(N, 2 * k)
            inv_sqrt_m = mp.mpf(1) / mp.sqrt(mp.mpf(m))
            for r in range(m):
                JTZb += inv_sqrt_m * Zb[r * N : (r + 1) * N, :]
            Hb = -(JTZb * Mb * JTZb.T)
            Hb = mp.mpf("0.5") * (Hb + Hb.T)

            def matvec_Ab(x):
                # blocks 0..m-1: A_0 x_top - Zb (Mb (Zb^T x_top))
                # block m: (A - Hb) x_m
                # block m+1: A x_{m+1}
                x_top = x[: N * m, :]
                x_bal = x[N * m : N * (m + 1), :]
                x_obl = x[N * (m + 1) :, :]
                y_top = apply_A0_blocks(x_top, m) - Zb * (Mb * (Zb.T * x_top))
                y_bal = (A_m - Hb) * x_bal
                y_obl = A_m * x_obl
                out = mp.zeros(N * (m + 2), 1)
                for i in range(N * m):
                    out[i] = y_top[i]
                for i in range(N):
                    out[N * m + i] = y_bal[i]
                    out[N * (m + 1) + i] = y_obl[i]
                return out

            b_start = mp.zeros(N * (m + 2), 1)
            for i in range(N):
                b_start[i] = Q_m[i, 0]
            Phi_b, al_b, be_b = run_exact_lanczos_100(matvec_Ab, b_start, k)
            # Observe via fixed D_b = sqrt(2m) J_b^T -> sums blocks 0..m-1 plus sqrt(m)*block m
            Obs_Q = mp.zeros(N, m)
            for r in range(m):
                Obs_Q += Phi_b[r * N : (r + 1) * N, :]
            Obs_Q += mp.sqrt(mp.mpf(m)) * Phi_b[N * m : N * (m + 1), :]
            coeff_err_b = float(max(max(abs(al_b[j] - al_m[j]) for j in range(k)), max(abs(be_b[j] - be_m[j]) for j in range(k))))
            obs_err_b = float(mp.mnorm(Obs_Q - Q_m, "F"))

            # Verify exact compressions J_b^T A_b J_b, L_b^T A_b L_b, D_b A_b L_b = A
            kappa_b_m = mp.sqrt(mp.mpf(2 * m))
            cb_m = mp.mpf(1) / kappa_b_m
            sb_m = mp.sqrt(mp.mpf(1) - cb_m * cb_m)
            J_b_mat = mp.zeros(N * (m + 2), N)
            W_b_mat = mp.zeros(N * (m + 2), N)
            for r in range(m):
                for i in range(N):
                    J_b_mat[r * N + i, i] = inv_sqrt_m / mp.sqrt(mp.mpf(2))
            for i in range(N):
                J_b_mat[N * m + i, i] = mp.mpf(1) / mp.sqrt(mp.mpf(2))
                W_b_mat[N * (m + 1) + i, i] = mp.mpf(1)
            L_b_mat = cb_m * J_b_mat + sb_m * W_b_mat
            D_b_mat = kappa_b_m * J_b_mat.T
            Ab_Jb = mp.zeros(N * (m + 2), N)
            Ab_Lb = mp.zeros(N * (m + 2), N)
            for col in range(N):
                v1 = matvec_Ab(J_b_mat[:, col])
                v2 = matvec_Ab(L_b_mat[:, col])
                for i in range(N * (m + 2)):
                    Ab_Jb[i, col] = v1[i]
                    Ab_Lb[i, col] = v2[i]
            comp_err_b = float(max(
                mp.mnorm(J_b_mat.T * Ab_Jb - A_m, "F"),
                mp.mnorm(L_b_mat.T * Ab_Lb - A_m, "F"),
                mp.mnorm(D_b_mat * Ab_Lb - A_m, "F"),
            ))
            assert coeff_err_b < 1e-85 and obs_err_b < 1e-85 and comp_err_b < 1e-95

            # --- 2) Two-stack balanced raw realization A_raw (Theorem 4.3 at uniform d_*=sqrt(1.01), size N*(2m+2)=288) ---
            d_star = mp.sqrt(mp.mpf("1.01"))
            s_val = max(mp.sqrt(mp.mpf(2)) * d_star, mp.mpf(1) / mp.sqrt(mp.mpf(2 * m)))
            c_v = [dj / s_val for dj in d_m]
            s_v = [mp.sqrt(mp.mpf(1) - cj * cj) for cj in c_v]
            Utilde_plus = mp.zeros(2 * N * m, m)
            for i in range(N * m):
                for j in range(m):
                    Utilde_plus[i, j] = Uplus[i, j] * c_v[j]
                    Utilde_plus[N * m + i, j] = Uplus[i, j] * s_v[j]
            Utilde = Utilde_plus[:, :k]
            Etilde_m = apply_A0_blocks(Utilde, 2 * m) - Utilde_plus * Tb_m
            Zr, Mr, d_r = build_davis_interior(Utilde, Etilde_m)
            # J1^T Zr uses only top m blocks
            J1TZr = mp.zeros(N, 2 * k)
            for r in range(m):
                J1TZr += inv_sqrt_m * Zr[r * N : (r + 1) * N, :]
            Hr = -(J1TZr * Mr * J1TZr.T)
            Hr = mp.mpf("0.5") * (Hr + Hr.T)

            def matvec_Araw(x):
                x_top = x[: 2 * N * m, :]
                x_bal = x[2 * N * m : N * (2 * m + 1), :]
                x_obl = x[N * (2 * m + 1) :, :]
                y_top = apply_A0_blocks(x_top, 2 * m) - Zr * (Mr * (Zr.T * x_top))
                y_bal = (A_m - Hr) * x_bal
                y_obl = A_m * x_obl
                out = mp.zeros(N * (2 * m + 2), 1)
                for i in range(2 * N * m):
                    out[i] = y_top[i]
                for i in range(N):
                    out[2 * N * m + i] = y_bal[i]
                    out[N * (2 * m + 1) + i] = y_obl[i]
                return out

            b_raw = mp.zeros(N * (2 * m + 2), 1)
            for i in range(N):
                b_raw[i] = c_v[0] * Q_m[i, 0]
                b_raw[N * m + i] = s_v[0] * Q_m[i, 0]
            Phi_r, al_r, be_r = run_exact_lanczos_100(matvec_Araw, b_raw, k)
            # Fixed observation D_raw = kappa_raw * J_raw^T = s*sqrt(m) * J1^T + s*sqrt(m) * blk_{2m}
            Obs_Qhat = mp.zeros(N, m)
            for r in range(m):
                Obs_Qhat += s_val * Phi_r[r * N : (r + 1) * N, :]
            Obs_Qhat += s_val * mp.sqrt(mp.mpf(m)) * Phi_r[2 * N * m : N * (2 * m + 1), :]
            coeff_err_r = float(max(max(abs(al_r[j] - al_m[j]) for j in range(k)), max(abs(be_r[j] - be_m[j]) for j in range(k))))
            obs_err_r = float(mp.mnorm(Obs_Qhat - Qhat_m, "F"))

            kappa_r_m = mp.sqrt(mp.mpf(2 * m)) * s_val
            cr_m = mp.mpf(1) / kappa_r_m
            sr_m = mp.sqrt(mp.mpf(1) - cr_m * cr_m)
            J_r_mat = mp.zeros(N * (2 * m + 2), N)
            W_r_mat = mp.zeros(N * (2 * m + 2), N)
            for r in range(m):
                for i in range(N):
                    J_r_mat[r * N + i, i] = inv_sqrt_m / mp.sqrt(mp.mpf(2))
            for i in range(N):
                J_r_mat[2 * N * m + i, i] = mp.mpf(1) / mp.sqrt(mp.mpf(2))
                W_r_mat[N * (2 * m + 1) + i, i] = mp.mpf(1)
            L_r_mat = cr_m * J_r_mat + sr_m * W_r_mat
            D_r_mat = kappa_r_m * J_r_mat.T
            Ar_Jr = mp.zeros(N * (2 * m + 2), N)
            Ar_Lr = mp.zeros(N * (2 * m + 2), N)
            for col in range(N):
                v1 = matvec_Araw(J_r_mat[:, col])
                v2 = matvec_Araw(L_r_mat[:, col])
                for i in range(N * (2 * m + 2)):
                    Ar_Jr[i, col] = v1[i]
                    Ar_Lr[i, col] = v2[i]
            comp_err_r = float(max(
                mp.mnorm(J_r_mat.T * Ar_Jr - A_m, "F"),
                mp.mnorm(L_r_mat.T * Ar_Lr - A_m, "F"),
                mp.mnorm(D_r_mat * Ar_Lr - A_m, "F"),
            ))
            assert coeff_err_r < 1e-85 and obs_err_r < 1e-85 and comp_err_r < 1e-95

            results[fam] = {
                "balanced_Q": {
                    "dim": N * (m + 2),
                    "alpha_b": float(d_b),
                    "coeff_err_100dps": coeff_err_b,
                    "obs_Q_err_100dps": obs_err_b,
                    "compression_err_100dps": comp_err_b,
                },
                "balanced_raw_uniform_sqrt_1p01": {
                    "dim": N * (2 * m + 2),
                    "alpha_raw": float(d_r),
                    "kappa_raw": float(kappa_r_m),
                    "coeff_err_100dps": coeff_err_r,
                    "obs_Qhat_err_100dps": obs_err_r,
                    "compression_err_100dps": comp_err_r,
                },
            }
    return results


# ---------------------------------------------------------------------------
# Suite 4: Practical-value test 1 — Ghost deduplication vs. genuine doublet
# ---------------------------------------------------------------------------
def run_suite4_ghost_vs_doublet():
    lam = np.array(
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 25, 35, 50.0, 50.01, 100.0],
        dtype=np.float32,
    )
    N = len(lam)
    k = 40
    rng = np.random.default_rng(20261121)
    v = rng.normal(size=N).astype(np.float32)
    v /= np.linalg.norm(v)
    prev = np.zeros_like(v)
    beta_prev = np.float32(0.0)
    vecs, als, bes = [v.copy()], [], []
    for _ in range(k):
        w = lam * v - beta_prev * prev
        aj = np.dot(v, w)
        z = w - aj * v
        bj = np.linalg.norm(z)
        nxt = z / bj
        als.append(float(aj))
        bes.append(float(bj))
        vecs.append(nxt.copy())
        prev, v, beta_prev = v, nxt, bj

    Qhat = np.array(vecs, dtype=np.float64).T
    lam64 = lam.astype(np.float64)
    al64 = np.array(als, dtype=np.float64)
    be64 = np.array(bes, dtype=np.float64)
    Q = Qhat / np.linalg.norm(Qhat, axis=0, keepdims=True)
    Tk = np.diag(al64) + np.diag(be64[:-1], 1) + np.diag(be64[:-1], -1)
    Tb = np.vstack([Tk, np.zeros((1, k))])
    Tb[k, k - 1] = be64[-1]
    F_Q = lam64[:, None] * Q[:, :k] - Q @ Tb
    e_norm2, e_frob, _ = matrix_free_gram_E_norms(Q, F_Q, al64, be64)

    theta, Y = np.linalg.eigh(Tk)
    X = Qhat[:, :k] @ Y
    nu = np.linalg.norm(X, axis=0)
    Z = X / nu[None, :]
    zeta = be64[-1] * np.abs(Y[-1, :])
    phys_res = np.linalg.norm(lam64[:, None] * Z - Z * theta[None, :], axis=0)

    # 1) Converged ghosts near simple lambda_20 = 100
    idx_100 = [r for r in range(k) if abs(theta[r] - 100.0) < 1e-2 and zeta[r] < 1e-3]
    # 2) Converged Ritz values near the genuine doublet {50.0, 50.01}
    idx_50a = [r for r in range(k) if abs(theta[r] - 50.0) < 3e-3 and zeta[r] < 1e-3]
    idx_50b = [r for r in range(k) if abs(theta[r] - 50.01) < 3e-3 and zeta[r] < 1e-3]

    def pair_sin(r1, r2):
        z1, z2 = Z[:, r1], Z[:, r2]
        return float(min(1.0, np.linalg.norm(z1 - z2) * np.linalg.norm(z1 + z2) / 2.0))

    ghost_100_pairs = []
    for a_i in range(len(idx_100)):
        for b_i in range(a_i + 1, len(idx_100)):
            r1, r2 = idx_100[a_i], idx_100[b_i]
            # Theorem 4.4 observable sin bound for each vector: phys_res / gamma_i(theta)
            g1 = float(np.min(np.abs(np.delete(lam64, 19) - theta[r1])))
            g2 = float(np.min(np.abs(np.delete(lam64, 19) - theta[r2])))
            t1 = phys_res[r1] / g1
            t2 = phys_res[r2] / g2
            cor_lb = float(np.sqrt(1 - t1**2) * np.sqrt(1 - t2**2) - t1 * t2)
            ghost_100_pairs.append({
                "r1": r1,
                "r2": r2,
                "theta1": float(theta[r1]),
                "theta2": float(theta[r2]),
                "measured_sin": pair_sin(r1, r2),
                "measured_overlap": float(abs(Z[:, r1] @ Z[:, r2])),
                "corollary45_overlap_lb": cor_lb,
            })

    doublet_cross_pairs = []
    for r1 in idx_50a:
        for r2 in idx_50b:
            doublet_cross_pairs.append({
                "r1": r1,
                "r2": r2,
                "theta1": float(theta[r1]),
                "theta2": float(theta[r2]),
                "phys_res1": float(phys_res[r1]),
                "phys_res2": float(phys_res[r2]),
                "measured_sin": pair_sin(r1, r2),
                "measured_overlap": float(abs(Z[:, r1] @ Z[:, r2])),
            })

    doublet_same_a_pairs = []
    for a_i in range(len(idx_50a)):
        for b_i in range(a_i + 1, len(idx_50a)):
            r1, r2 = idx_50a[a_i], idx_50a[b_i]
            doublet_same_a_pairs.append({
                "r1": r1,
                "r2": r2,
                "measured_sin": pair_sin(r1, r2),
                "measured_overlap": float(abs(Z[:, r1] @ Z[:, r2])),
            })

    assert len(idx_100) >= 2 and len(idx_50a) >= 1 and len(idx_50b) >= 1
    assert all(p["measured_sin"] < 1e-4 and p["measured_overlap"] >= p["corollary45_overlap_lb"] - 1e-15 for p in ghost_100_pairs)
    assert all(p["measured_sin"] > 0.9999 for p in doublet_cross_pairs)

    return {
        "N": N,
        "k": k,
        "alpha_b": e_norm2,
        "E_frob": e_frob,
        "count_converged_near_100": len(idx_100),
        "count_converged_near_50": len(idx_50a),
        "count_converged_near_50p01": len(idx_50b),
        "ghost_100_max_sin": max(p["measured_sin"] for p in ghost_100_pairs),
        "ghost_100_min_overlap": min(p["measured_overlap"] for p in ghost_100_pairs),
        "ghost_100_min_cor45_lb": min(p["corollary45_overlap_lb"] for p in ghost_100_pairs),
        "doublet_cross_min_sin": min(p["measured_sin"] for p in doublet_cross_pairs),
        "doublet_cross_max_overlap": max(p["measured_overlap"] for p in doublet_cross_pairs),
        "doublet_max_phys_res": max(max(p["phys_res1"], p["phys_res2"]) for p in doublet_cross_pairs),
        "doublet_same_50_pairs": doublet_same_a_pairs,
    }


# ---------------------------------------------------------------------------
# Suite 5: Practical-value test 2 — Large-N sparse matrix-free certification
# ---------------------------------------------------------------------------
def _eval_sparse_trajectory(diag, off, Qhat, al64, be64):
    N, m = Qhat.shape
    k = m - 1

    def matvec_f64(X):
        d64 = diag.astype(np.float64)
        o64 = off.astype(np.float64)
        Y = d64[:, None] * X
        Y[:-1, :] += o64[:, None] * X[1:, :]
        Y[1:, :] += o64[:, None] * X[:-1, :]
        return Y

    d_vec = np.linalg.norm(Qhat, axis=0)
    Q = Qhat / d_vec[None, :]
    Tk = np.diag(al64) + np.diag(be64[:-1], 1) + np.diag(be64[:-1], -1)
    Tb = np.vstack([Tk, np.zeros((1, k))])
    Tb[k, k - 1] = be64[-1]

    t0 = time.perf_counter()
    F_Q = matvec_f64(Q[:, :k]) - Q @ Tb
    alpha_opt, E_frob, _ = matrix_free_gram_E_norms(Q, F_Q, al64, be64)
    elapsed_sec = time.perf_counter() - t0
    _, _, delta0_norm2, _ = matrix_free_gram_E_norms(Q, F_Q, al64, be64, return_delta0=True)

    lam_exact = eigh_tridiagonal(diag.astype(np.float64), off.astype(np.float64), eigvals_only=True)
    a_norm = float(np.max(np.abs(lam_exact)))
    rlb, _ = fast_ritz_lower_bound(lam_exact, al64, be64)
    kopt = float(np.sqrt(m))
    kb = float(np.sqrt(2.0 * m))
    FQ_norm = float(np.linalg.norm(F_Q, 2))
    raw_extra = 2.0 * float(np.max(be64 * np.abs(d_vec[:-1] - d_vec[1:]) / np.max(d_vec)))
    gram_defect = float(np.linalg.norm(Q.T @ Q - np.eye(m), 2))
    th_k, _ = np.linalg.eigh(Tk)
    ghosts_top = int(np.count_nonzero(np.abs(th_k - lam_exact[-1]) < 1e-2))

    assert alpha_opt >= rlb - 1e-14 and alpha_opt >= FQ_norm / kopt - 1e-14
    assert alpha_opt <= delta0_norm2 + 1e-14
    assert delta0_norm2 <= (2.0 / np.sqrt(3.0)) * alpha_opt + 1e-13

    return {
        "N": N,
        "k": k,
        "E_matrix_mb_binary64": round(N * m * k * 8 / (1024**2), 1),
        "lifted_balanced_dim": N * (m + 2),
        "norm_A": a_norm,
        "gram_defect": gram_defect,
        "ghosts_near_top_eig": ghosts_top,
        "alpha_opt": alpha_opt,
        "alpha_opt_over_A": alpha_opt / a_norm,
        "delta0_norm2": delta0_norm2,
        "delta0_over_E": delta0_norm2 / alpha_opt,
        "E_frob": E_frob,
        "raw_analytic_bound": alpha_opt + raw_extra,
        "ritz_lb": rlb,
        "ritz_lb_over_A": rlb / a_norm,
        "ratio_alpha_opt_to_ritz": alpha_opt / rlb if rlb > 0 else None,
        "F_Q_over_kopt": FQ_norm / kopt,
        "kappa_opt": kopt,
        "kappa_b": kb,
        "matrix_free_cert_seconds": elapsed_sec,
    }


def _detect_blas_backend():
    """Return structured BLAS build dependency and runtime kernel metadata."""
    info = {
        "machine": platform.machine(),
        "openblas_coretype_env": os.environ.get("OPENBLAS_CORETYPE"),
    }
    try:
        cfg = np.__config__.show(mode="dicts")
        blas = cfg.get("Build Dependencies", {}).get("blas", {})
        if isinstance(blas, dict):
            info["build_blas"] = {
                k: blas.get(k)
                for k in ("name", "found", "version", "detection method", "lib directory")
                if k in blas
            }
    except Exception:
        pass
    try:
        import threadpoolctl
        info["runtime_libs"] = [
            {
                k: lib.get(k)
                for k in ("user_api", "internal_api", "prefix", "version", "architecture", "num_threads")
                if k in lib
            }
            for lib in threadpoolctl.threadpool_info()
            if lib.get("user_api") == "blas"
        ]
    except Exception:
        pass
    return info


def run_suite5_large_sparse(allow_create_ref=False):
    N = 2000
    k = 60
    # Sparse symmetric tridiagonal matrix: discrete 1D Laplacian + three isolated top diagonal outliers
    diag = np.full(N, 2.0, dtype=np.float32)
    diag[0] = np.float32(50.0)
    diag[1] = np.float32(20.0)
    diag[2] = np.float32(10.0)
    off = np.full(N - 1, -1.0, dtype=np.float32)

    def matvec_f32(x):
        y = diag * x
        y[:-1] += off * x[1:]
        y[1:] += off * x[:-1]
        return y

    # 1. Always generate a fresh live binary32 run and verify all model identities/inequalities
    rng = np.random.default_rng(20261122)
    v = rng.normal(size=N).astype(np.float32)
    v /= np.linalg.norm(v)
    prev = np.zeros_like(v)
    beta_prev = np.float32(0.0)
    vecs, als, bes = [v.copy()], [], []
    for _ in range(k):
        w = matvec_f32(v) - beta_prev * prev
        aj = np.dot(v, w)
        z = w - aj * v
        bj = np.linalg.norm(z)
        nxt = z / bj
        als.append(float(aj))
        bes.append(float(bj))
        vecs.append(nxt.copy())
        prev, v, beta_prev = v, nxt, bj

    Qhat_live = np.array(vecs, dtype=np.float64).T
    al_live = np.array(als, dtype=np.float64)
    be_live = np.array(bes, dtype=np.float64)
    live_res = _eval_sparse_trajectory(diag, off, Qhat_live, al_live, be_live)
    assert live_res["ghosts_near_top_eig"] >= 2

    # 2. Evaluate the preserved reference trajectory (must exist unless explicitly generating it)
    ref_path = DATA_DIR / "suite5_sparse_ref.npz"
    if not ref_path.exists():
        if not allow_create_ref:
            raise FileNotFoundError(
                f"Required preserved Suite 5 reference trajectory not found: {ref_path}. "
                "Pass allow_create_ref=True only when deliberately generating a new reference."
            )
        np.savez_compressed(
            ref_path,
            diag=diag,
            off=off,
            Qhat=Qhat_live.astype(np.float32),
            alpha=al_live,
            beta=be_live,
        )
    with np.load(ref_path) as ref_d:
        ref_res = _eval_sparse_trajectory(
            ref_d["diag"],
            ref_d["off"],
            ref_d["Qhat"].astype(np.float64),
            ref_d["alpha"].astype(np.float64),
            ref_d["beta"].astype(np.float64),
        )

    ref_res["trajectory_source"] = "data/suite5_sparse_ref.npz"
    ref_res["live_run_identities_verified"] = True
    ref_res["live_run_alpha_opt"] = live_res["alpha_opt"]
    ref_res["live_run_ghosts_near_top_eig"] = live_res["ghosts_near_top_eig"]
    ref_res["blas_backend"] = _detect_blas_backend()
    return ref_res


# ---------------------------------------------------------------------------
# Suite 6: Challenging spectra & horizon-growth study (binary32)
# ---------------------------------------------------------------------------
def _run_lanczos_f32(matvec_fn, v0, k):
    v = v0.astype(np.float32).copy()
    v /= np.linalg.norm(v)
    prev = np.zeros_like(v)
    bp = np.float32(0.0)
    vecs = [v.copy()]
    als, bes = [], []
    for _ in range(k):
        w = matvec_fn(v) - bp * prev
        aj = np.dot(v, w)
        z = w - aj * v
        bj = np.linalg.norm(z)
        nxt = z / bj
        als.append(float(aj))
        bes.append(float(bj))
        vecs.append(nxt.copy())
        prev, v, bp = v, nxt, bj
    return np.array(vecs, dtype=np.float64).T, np.array(als, dtype=np.float64), np.array(bes, dtype=np.float64)


def _eval_f32_trajectory(A64, lam_distinct, Qhat, al, be):
    N, m = Qhat.shape
    k = m - 1
    d_vec = np.linalg.norm(Qhat, axis=0)
    Q = Qhat / d_vec[None, :]
    Tk = np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    Tb = np.vstack([Tk, np.zeros((1, k))])
    Tb[k, k - 1] = be[-1]
    F_Q = A64 @ Q[:, :k] - Q @ Tb
    e2, ef, d0, _ = matrix_free_gram_E_norms(Q, F_Q, al, be, return_delta0=True)
    rlb, _ = fast_ritz_lower_bound(lam_distinct, al, be)
    svlb, svinfo = fast_sv_lower_bound(lam_distinct, al, be)
    f_max = float(np.max(np.linalg.norm(F_Q, axis=0)))
    p_max = float(np.max(np.abs(be * np.sum(Q[:, :-1] * Q[:, 1:], axis=0))))
    mu_v = float(np.sqrt(4 * k * p_max**2 + 2 * k * (k - 1) * f_max**2))
    eq44 = 2 * k * f_max + 4 * k * float(np.sqrt((4 * k**2 + 3 * k - 1) / 3.0)) * mu_v
    a_norm = float(np.max(np.abs(lam_distinct)))
    rho_A = float(np.linalg.norm(np.abs(A64), 2)) / a_norm
    u32 = 2.0 ** (-24)
    gN2 = (N + 2) * u32 / (1.0 - (N + 2) * u32)
    delta_k = 64 * k**2 * (1.0 + 4.0 * float(np.sqrt(2.0 / 3.0)) * k * (k + 1)) * (6.0 * gN2 * rho_A) * a_norm
    k_opt = float(np.sqrt(m))
    fq_lb = float(np.linalg.norm(F_Q, 2)) / k_opt
    gram_def = float(np.linalg.norm(Q.T @ Q - np.eye(m), 2))
    d_star = float(np.sqrt(1.01))
    # Exact two-stack raw ||E_tilde||_2 via reduced Gram
    sig_opt = max(np.sqrt(2.0) * d_star, 1.0 / np.sqrt(m))
    c_v = d_vec / sig_opt
    w_v = np.sqrt(1.0 - c_v**2)
    raw_extra = 2.0 * float(np.max(be * np.abs(d_vec[:-1] - d_vec[1:]) / d_star))
    # Also compute exact alpha_raw when N*2*m is modest (all Suite 6 cases have N<=24, k<=128)
    if N * m <= 4000:
        R = np.triu(Q.T @ Q, 1)
        C = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
        K = np.eye(m) - C
        blks, Kp = [], np.eye(m)
        for _ in range(m):
            blks.append(Q @ C @ Kp)
            Kp = Kp @ K
        Uplus = np.vstack(blks)
        Ut = np.vstack([Uplus * c_v[None, :], Uplus * w_v[None, :]])
        Et = np.kron(np.eye(2 * m), A64) @ Ut[:, :k] - Ut @ Tb
        alpha_raw = float(np.linalg.norm(Et, 2))
        assert alpha_raw <= e2 + raw_extra + 1e-12 * a_norm
    else:
        alpha_raw = e2 + raw_extra
    assert e2 >= svlb - 1e-13 * a_norm and svlb >= rlb - 1e-13 * a_norm
    assert e2 >= rlb - 1e-14 * a_norm and e2 >= fq_lb - 1e-14 * a_norm
    assert d0 <= (2.0 / np.sqrt(3.0)) * e2 + 1e-12 * a_norm
    return {
        "N": N,
        "s_distinct": int(len(lam_distinct)),
        "k": k,
        "norm_A": a_norm,
        "gram_defect": gram_def,
        "F_Q_over_kopt": fq_lb,
        "ritz_lb": rlb,
        "sv_lb": svlb,
        "sv_lb_source": svinfo["source"],
        "alpha_opt": e2,
        "delta0_norm2": d0,
        "delta0_over_E": d0 / e2,
        "alpha_raw_uniform": alpha_raw,
        "raw_analytic_bound": e2 + raw_extra,
        "ratio_alpha_opt_to_ritz": e2 / rlb if rlb > 0 else None,
        "ratio_alpha_opt_to_sv": e2 / svlb if svlb > 0 else None,
        "eq44_bound": eq44,
        "delta_k_bound": delta_k,
        "kappa_opt": k_opt,
        "kappa_raw_opt": float(np.sqrt(m) * sig_opt),
    }


def run_suite6_challenging_and_horizon():
    rng = np.random.default_rng(20261122)

    # (a) Greenbaum-Strakos geometrically graded N=24, rho=0.8, k=48
    N = 24
    lam_str = np.array([0.1 + (i / (N - 1)) * (100.0 - 0.1) * (0.8 ** (N - 1 - i)) for i in range(N)], dtype=np.float32)
    lam_str64 = lam_str.astype(np.float64)
    Qh_str, al_str, be_str = _run_lanczos_f32(lambda x: lam_str * x, rng.normal(size=N), 48)
    res_strakos = _eval_f32_trajectory(np.diag(lam_str64), lam_str64, Qh_str, al_str, be_str)

    # (b) Symmetric indefinite dense N=20, k=40
    N = 20
    lam_ind = np.array([-50, -25, -15, -10, -7, -5, -3, -2, -1, -0.5, 0.5, 1, 2, 3, 5, 7, 10, 15, 25, 50], dtype=np.float64)
    Q_rot, _ = np.linalg.qr(rng.normal(size=(N, N)))
    A_ind64 = 0.5 * (Q_rot @ np.diag(lam_ind) @ Q_rot.T + (Q_rot @ np.diag(lam_ind) @ Q_rot.T).T)
    A_ind32 = np.float32(0.5) * (A_ind64.astype(np.float32) + A_ind64.astype(np.float32).T)
    A_ind64_ex = A_ind32.astype(np.float64)
    lam_ind_ex = np.linalg.eigvalsh(A_ind64_ex)
    Qh_ind, al_ind, be_ind = _run_lanczos_f32(lambda x: A_ind32 @ x, rng.normal(size=N), 40)
    res_indef = _eval_f32_trajectory(A_ind64_ex, lam_ind_ex, Qh_ind, al_ind, be_ind)

    # (c) Wilkinson W_21^+ (N=21, k=42, pairs separated down to ~1e-14)
    N = 21
    diag_w = np.abs(np.arange(-10, 11, dtype=np.float32))
    off_w = np.ones(N - 1, dtype=np.float32)
    A_w64 = np.diag(diag_w.astype(np.float64)) + np.diag(off_w.astype(np.float64), 1) + np.diag(off_w.astype(np.float64), -1)
    lam_w_ex = eigh_tridiagonal(diag_w.astype(np.float64), off_w.astype(np.float64), eigvals_only=True)
    def matvec_w32(x):
        y = diag_w * x
        y[:-1] += off_w * x[1:]
        y[1:] += off_w * x[:-1]
        return y
    Qh_w, al_w, be_w = _run_lanczos_f32(matvec_w32, rng.normal(size=N), 42)
    res_wilk = _eval_f32_trajectory(A_w64, lam_w_ex, Qh_w, al_w, be_w)
    res_wilk["min_eig_gap"] = float(np.min(np.diff(lam_w_ex)))

    # (d) Exact repeated eigenvalues (N=20, s=12 distinct, exact float32 block-Hadamard)
    H4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float64) / 2.0
    U20 = np.kron(np.eye(5), H4)
    lam_rep_full = np.array([1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 7, 7, 10, 10, 15, 20, 35, 50, 50, 100], dtype=np.float64)
    lam_rep_dist = np.unique(lam_rep_full)
    A_rep64 = U20 @ np.diag(lam_rep_full) @ U20.T
    assert np.max(np.abs(A_rep64 - A_rep64.astype(np.float32).astype(np.float64))) == 0.0
    A_rep32 = A_rep64.astype(np.float32)
    Qh_rep, al_rep, be_rep = _run_lanczos_f32(lambda x: A_rep32 @ x, rng.normal(size=20), 40)
    res_rep_k15 = _eval_f32_trajectory(A_rep64, lam_rep_dist, Qh_rep[:, :16], al_rep[:15], be_rep[:15])
    res_rep_k40 = _eval_f32_trajectory(A_rep64, lam_rep_dist, Qh_rep, al_rep, be_rep)

    # Exact rational 60-digit minimal polynomial P_min at k=15 (s=12 <= k < N=20)
    Z16_f = build_Zm_frac([F(x) for x in al_rep[:15]], [F(x) for x in be_rep[:15]])
    vp = [F(1)] + [F(0)] * 15
    for mu_i in lam_rep_dist:
        muf = F(int(mu_i))
        Zv = matvec_frac(Z16_f, vp)
        vp = [Zv[j] - muf * vp[j] for j in range(16)]
    bprod_12 = F(1)
    for j in range(12):
        bprod_12 *= F(be_rep[j])
    assert vp[12] == bprod_12
    mp.iv.dps = 60
    pmin_norm_sq_frac = l2_sq_frac(vp)
    pmin_iv = mp.iv.sqrt(mp.iv.mpf(pmin_norm_sq_frac.numerator) / mp.iv.mpf(pmin_norm_sq_frac.denominator))
    assert certify_pmin_rational_lb([F(int(round(x))) for x in lam_rep_dist], pmin_norm_sq_frac, F(31, 10**8))
    with mp.workdps(60):
        plo = mp.mpf(pmin_iv.a)
        def mp_prod(al_v):
            return max(mp.fprod(abs(lam_rep_dist[l] - lam_rep_dist[i]) + al_v for l in range(12) if l != i) for i in range(12))
        lo, hi = mp.mpf(0), mp.mpf(1)
        for _ in range(200):
            mid = (lo + hi) / 2
            if mid * mp_prod(mid) < plo:
                lo = mid
            else:
                hi = mid
        alpha_pmin_k15_lb = certify_downward_f64_lb(
            float(lo),
            lambda c_f: certify_pmin_rational_lb(
                [F(int(round(x))) for x in lam_rep_dist], pmin_norm_sq_frac, c_f
            ),
        )
    pmin_iv_str = exact_sqrt_decimal_enclosure(pmin_norm_sq_frac, frac_digits=25)
    assert res_rep_k15["alpha_opt"] >= alpha_pmin_k15_lb

    # Subspace angle sin(x, V_50) for exact mult-2 lambda=50 vs collinearity for simple lambda=100 at k=40
    Tk40 = np.diag(al_rep) + np.diag(be_rep[:-1], 1) + np.diag(be_rep[:-1], -1)
    th40, Y40 = np.linalg.eigh(Tk40)
    X40 = Qh_rep[:, :40] @ Y40
    Z40 = X40 / np.linalg.norm(X40, axis=0, keepdims=True)
    zeta40 = be_rep[-1] * np.abs(Y40[-1, :])
    V50 = U20[:, [17, 18]]
    Pi50 = V50 @ V50.T
    idx100 = [r for r in range(40) if abs(th40[r] - 100.0) < 1e-2 and zeta40[r] < 1e-3]
    idx50 = [r for r in range(40) if abs(th40[r] - 50.0) < 1e-2 and zeta40[r] < 1e-3]
    def psin(u, v):
        return float(min(1.0, np.linalg.norm(u - v) * np.linalg.norm(u + v) / 2.0))
    sins100 = [psin(Z40[:, r1], Z40[:, r2]) for i, r1 in enumerate(idx100) for r2 in idx100[i + 1 :]]
    sins50 = [psin(Z40[:, r1], Z40[:, r2]) for i, r1 in enumerate(idx50) for r2 in idx50[i + 1 :]]
    sub_sins50 = []
    sub_bnds50 = []
    for r in idx50:
        ss = float(np.linalg.norm((np.eye(20) - Pi50) @ Z40[:, r]))
        rz = float(np.linalg.norm(A_rep64 @ Z40[:, r] - th40[r] * Z40[:, r]))
        gam = float(np.min(np.abs(np.delete(lam_rep_dist, 10) - th40[r])))
        assert ss <= rz / gam + 1e-15
        sub_sins50.append(ss)
        sub_bnds50.append(rz / gam)
    res_rep_k15["P_min_norm_iv"] = pmin_iv_str
    res_rep_k15["P_min_certified_rational_lb"] = "31/100000000"
    res_rep_k15["beta_prod_12"] = float(bprod_12)
    res_rep_k15["alpha_P_min_lb"] = alpha_pmin_k15_lb
    res_rep_k40["simple_100_count"] = len(idx100)
    res_rep_k40["simple_100_max_pair_sin"] = max(sins100)
    res_rep_k40["mult2_50_count"] = len(idx50)
    res_rep_k40["mult2_50_max_pair_sin"] = max(sins50)
    res_rep_k40["mult2_50_max_subspace_sin"] = max(sub_sins50)
    res_rep_k40["mult2_50_max_subspace_bnd"] = max(sub_bnds50)

    # (e) Horizon-growth sweep: Strakos N=16, rho=0.8, k in {16, 32, 64, 128}
    N = 16
    lam_s16 = np.array([0.1 + (i / (N - 1)) * (100.0 - 0.1) * (0.8 ** (N - 1 - i)) for i in range(N)], dtype=np.float32)
    lam_s16_64 = lam_s16.astype(np.float64)
    Qh_128, al_128, be_128 = _run_lanczos_f32(lambda x: lam_s16 * x, rng.normal(size=N), 128)
    horizon_rows = []
    for kk in [16, 32, 64, 128]:
        horizon_rows.append(_eval_f32_trajectory(np.diag(lam_s16_64), lam_s16_64, Qh_128[:, : kk + 1], al_128[:kk], be_128[:kk]))

    return {
        "strakos_N24_k48": res_strakos,
        "indefinite_N20_k40": res_indef,
        "wilkinson_W21_k42": res_wilk,
        "repeated_s12_N20_k15": res_rep_k15,
        "repeated_s12_N20_k40": res_rep_k40,
        "horizon_growth_strakos_N16": horizon_rows,
        "_arrays": {
            "A_rep64": A_rep64,
            "Qh_rep": Qh_rep,
            "al_rep": al_rep,
            "be_rep": be_rep,
            "lam_s16_64": lam_s16_64,
            "Qh_128": Qh_128,
            "al_128": al_128,
            "be_128": be_128,
        },
    }


# ---------------------------------------------------------------------------
# Suite 7: Ghost-eigenvector lifted structure, bright/dark states,
#          sheet-shift intertwining, r-sheet saturation & energy conservation
# ---------------------------------------------------------------------------
def _analyze_ghost_clusters(label, A64, Qhat, al, be, targets, check_perturbed_clusters=False):
    N, m = Qhat.shape
    k = m - 1
    Q = Qhat / np.linalg.norm(Qhat, axis=0, keepdims=True)
    Tk = np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    Tb = np.vstack([Tk, np.zeros((1, k))])
    Tb[k, k - 1] = be[-1]

    R = np.triu(Q.T @ Q, 1)
    C = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
    K = np.eye(m) - C
    Kk = K[:k, :k]
    Rk = R[:k, :k]
    k_last = K[:k, k]

    blks, Kp = [], np.eye(m)
    for _ in range(m):
        blks.append(Q @ C @ Kp)
        Kp = Kp @ K
    U_plus = np.vstack(blks)
    U_k = U_plus[:, :k]
    A0_Uk = np.vstack([A64 @ U_k[b * N : (b + 1) * N, :] for b in range(m)])
    E = A0_Uk - U_plus @ Tb
    alpha_opt = float(np.linalg.norm(E, 2))
    F = A64 @ Q[:, :k] - Q @ Tb

    # Verify Theorem 5.5 exact sheet-shift commutator identity:
    # K_k T_k - T_k K_k + beta_k k_last e_k^T = U_k^T (E K_k - S E)
    S_E = np.vstack([E[N:, :], np.zeros((N, k))])
    lhs_comm = Kk @ Tk - Tk @ Kk + be[-1] * np.outer(k_last, np.eye(k)[k - 1])
    rhs_comm = U_k.T @ (E @ Kk - S_E)
    comm_id_err = float(np.linalg.norm(lhs_comm - rhs_comm, 2))
    assert comm_id_err < 1e-11 * max(1.0, float(np.linalg.norm(A64, 2)))
    assert float(np.linalg.norm(rhs_comm, 2)) <= 2.0 * alpha_opt + 1e-12

    # Optional numerical check of Remark 5.5 on a regularized approximation to B_opt = A_0 + Delta_opt (N*m <= 400)
    prop54_checks = {}
    ea, Va = np.linalg.eigh(A64)
    distinct_lams = np.unique(np.round(ea, 9))
    if check_perturbed_clusters and N * m <= 400:
        G_mat = 0.5 * (U_k.T @ E + E.T @ U_k)
        E_perp = E - U_k @ G_mat
        # Regularized endpoint completion: d_val = (1 + 1e-12) * alpha_opt
        d_val = (1.0 + 1e-12) * alpha_opt
        Dmat = d_val * d_val * np.eye(k) - G_mat @ G_mat
        evD, VD = np.linalg.eigh(0.5 * (Dmat + Dmat.T))
        evD = np.maximum(evD, 1e-30)
        Qd_inv = VD @ np.diag(1.0 / np.sqrt(evD)) @ VD.T
        K0 = E_perp @ Qd_inv
        Delta_opt = -(U_k @ G_mat @ U_k.T) - E_perp @ U_k.T - U_k @ E_perp.T + K0 @ G_mat @ K0.T
        B_opt = np.kron(np.eye(m), A64) + Delta_opt
        B_opt = 0.5 * (B_opt + B_opt.T)
        evB, VB = np.linalg.eigh(B_opt)
        for lam, _, _ in targets:
            g_i = float(np.min(np.abs(distinct_lams[np.abs(distinct_lams - lam) > 1e-7] - lam)))
            if alpha_opt < 0.5 * g_i:
                vi_idx = np.where(np.abs(ea - lam) < 1e-7)[0]
                Vi = Va[:, vi_idx]
                ImPi = np.eye(N) - Vi @ Vi.T
                cl_idx = np.where(np.abs(evB - lam) <= alpha_opt + 1e-9)[0]
                assert len(cl_idx) == m * len(vi_idx)
                V_cl = VB[:, cl_idx]
                ImE0_Vcl = np.vstack([ImPi @ V_cl[b * N : (b + 1) * N, :] for b in range(m)])
                pert_err = float(np.linalg.norm(ImE0_Vcl, 2))
                pert_bnd = 2.0 * alpha_opt / g_i
                assert pert_err <= pert_bnd + 1e-14
                prop54_checks[f"{lam:.2f}"] = {
                    "pert_cluster_sin": pert_err,
                    "bound_2alpha_over_gi": pert_bnd,
                    "numerical_regularized_completion": True,
                    "d_reg_factor": 1.0 + 1e-12,
                }

    th, Y = np.linalg.eigh(Tk)
    cluster_rows = []
    for lam, tol, mult in targets:
        ci = np.where(np.abs(th - lam) < tol)[0]
        oi = np.where(np.abs(th - lam) >= tol)[0]
        r = int(len(ci))
        assert r >= mult
        Yc, Yo = Y[:, ci], Y[:, oi]
        Xc = Q[:, :k] @ Yc
        Psi_c = U_k @ Yc
        zeta_c = be[-1] * Yc[-1, :]
        norm_zeta = float(np.linalg.norm(zeta_c))
        delta_c = float(np.max(np.abs(th[ci] - lam)))
        g_i = float(np.min(np.abs(distinct_lams[np.abs(distinct_lams - lam) > 1e-7] - lam)))
        gamma_i_C = float(np.min(np.abs(distinct_lams[np.abs(distinct_lams - lam) > 1e-7][:, None] - th[ci][None, :])))
        gamma_C = float(np.min(np.abs(th[oi][:, None] - th[ci][None, :])))

        vi_idx = np.where(np.abs(ea - lam) < 1e-7)[0]
        assert len(vi_idx) == mult
        Vi = Va[:, vi_idx]
        Pi_i = Vi @ Vi.T
        ImPi = np.eye(N) - Pi_i

        Delta_Xc = ImPi @ Xc
        norm_Delta_2 = float(np.linalg.norm(Delta_Xc, 2))
        norm_Delta_F = float(np.linalg.norm(Delta_Xc, "fro"))
        ImE0_Psi = np.vstack([ImPi @ Psi_c[b * N : (b + 1) * N, :] for b in range(m)])
        eps_C_true = float(np.linalg.norm(ImE0_Psi, "fro"))
        eps_C_2_true = float(np.linalg.norm(ImE0_Psi, 2))

        eta_C = (float(np.hypot(delta_c, norm_zeta)) + alpha_opt) / g_i
        eps_C_bnd = (norm_zeta + np.sqrt(r) * alpha_opt) / gamma_i_C
        lifted_Delta_bnd = np.sqrt(m) * eta_C
        direct_Delta_F_bnd = (float(np.linalg.norm(F @ Yc, "fro")) + norm_zeta) / gamma_i_C
        cluster_res_norm2 = float(
            np.linalg.svd(np.vstack([np.diag(th[ci] - lam), zeta_c[None, :]]), compute_uv=False)[0]
        )
        assert cluster_res_norm2 <= float(np.hypot(delta_c, norm_zeta)) + 1e-14
        assert eps_C_2_true <= eta_C + 1e-14
        assert eps_C_true <= eps_C_bnd + 1e-14
        assert norm_Delta_2 <= lifted_Delta_bnd + 1e-14
        assert norm_Delta_F <= direct_Delta_F_bnd + 1e-14

        Ux, sx, Vtx = np.linalg.svd(Xc, full_matrices=False)
        if r > mult:
            assert sx[mult] <= norm_Delta_2 + 1e-14
        sin_U_mi = float(np.linalg.norm(ImPi @ Ux[:, :mult], 2))
        assert sin_U_mi <= norm_Delta_2 / sx[mult - 1] + 1e-14

        K21_F = float(np.linalg.norm(Yo.T @ Kk @ Yc, "fro"))
        K21_bnd = (2.0 * np.sqrt(r) * alpha_opt + norm_zeta) / gamma_C
        assert K21_F <= K21_bnd + 1e-13

        tau_r = float(np.linalg.norm(np.linalg.matrix_power(Kk, r) @ Yc, "fro"))
        sheet_energies = [float(np.sum(Psi_c[b * N : (b + 1) * N, :] ** 2)) for b in range(m)]
        tail_frob2 = float(sum(sheet_energies[r:]))
        assert abs(tail_frob2 - tau_r * tau_r) < 1e-12 * max(1.0, r)

        gn = np.linalg.norm(Xc, axis=0)
        sum_sq = float(np.sum(gn * gn))
        Rc = Yc.T @ Rk @ Yc
        tr_Rc = float(np.trace(Rc))
        assert abs(sum_sq - (r + 2.0 * tr_Rc)) < 1e-11 * r

        indiv_sins = [float(np.linalg.norm(ImPi @ (Xc[:, l] / gn[l]))) for l in range(r)]

        row = {
            "benchmark": label,
            "lambda": float(lam),
            "m_i": int(mult),
            "r": r,
            "ghost_norms": [float(x) for x in gn],
            "ghost_norm_min": float(np.min(gn)),
            "ghost_norm_max": float(np.max(gn)),
            "sum_norm_sq": sum_sq,
            "tr_R_C": tr_Rc,
            "sigma_leading": [float(x) for x in sx[:mult]],
            "sigma_next": float(sx[mult]) if r > mult else 0.0,
            "norm_Delta_2": norm_Delta_2,
            "direct_Delta_F_bnd": float(direct_Delta_F_bnd),
            "lifted_Delta_bnd": float(lifted_Delta_bnd),
            "K21_F": K21_F,
            "K21_bnd": float(K21_bnd),
            "tau_r": tau_r,
            "tail_frob2": tail_frob2,
            "eps_C_true": eps_C_true,
            "eps_C_bnd": float(eps_C_bnd),
            "sin_U_mi": sin_U_mi,
            "sin_U_mi_direct_bnd": float(direct_Delta_F_bnd / sx[mult - 1]),
            "sin_U_mi_lifted_bnd": float(lifted_Delta_bnd / sx[mult - 1]),
            "indiv_sins": indiv_sins,
            "indiv_sin_worst": float(max(indiv_sins)),
            "indiv_sin_best": float(min(indiv_sins)),
            "sheet_energies_first22": sheet_energies[: min(m, 22)],
        }

        if mult == 1:
            vi = Vi[:, 0]
            Wc = np.array([vi @ Psi_c[b * N : (b + 1) * N, :] for b in range(r)])
            orth_err = float(np.linalg.norm(Wc.T @ Wc - np.eye(r), 2))
            orth_err_T = float(np.linalg.norm(Wc @ Wc.T - np.eye(r), 2))
            delta_sheet_true = eps_C_true**2 + tau_r**2
            delta_sheet_bnd = eps_C_bnd**2 + tau_r**2
            assert orth_err <= delta_sheet_true + 1e-13
            assert orth_err_T <= delta_sheet_true + 1e-13
            rho_cons_true = np.sqrt(r) * delta_sheet_true + np.sqrt(m - r) * tau_r
            rho_cons_bnd = np.sqrt(r) * delta_sheet_bnd + np.sqrt(m - r) * tau_r
            c_C = vi @ Xc
            c_norm = float(np.linalg.norm(c_C))
            assert c_norm**2 - 1e-13 <= sx[0] ** 2 <= c_norm**2 + norm_Delta_2**2 + 1e-13
            assert abs(c_norm - np.sqrt(r)) <= rho_cons_true + 1e-13
            assert abs(sx[0] - np.sqrt(r)) <= rho_cons_true + norm_Delta_2 + 1e-13
            assert float(np.max(gn)) >= 1.0 - rho_cons_true / np.sqrt(r) - 1e-13
            # Explicit signed bright-state alignment with uniform r-sheet vector (Theorem 5.11)
            psi_bright = Psi_c @ (c_C / c_norm)
            psi_unif_blocks = np.zeros(N * m)
            for b in range(r):
                psi_unif_blocks[b * N : (b + 1) * N] = vi / np.sqrt(r)
            bright_unif_overlap = float(psi_unif_blocks @ psi_bright)
            overlap_lb = 1.0 - delta_sheet_true - 2.0 * np.sqrt((m - r) / r) * tau_r
            assert bright_unif_overlap >= overlap_lb - 1e-13
            # Leading right singular vector recovery of canonical bright coordinate c_C / ||c_C||
            w1 = Vtx[0, :]
            c_hat = c_C / c_norm
            sin_w1_cC = float(np.linalg.norm(w1 - (c_hat @ w1) * c_hat, 2))
            sin_w1_cC_bnd = float((norm_Delta_2 ** 2) / (sx[0] ** 2))
            assert sin_w1_cC <= sin_w1_cC_bnd + 1e-13
            row.update({
                "W_C_orth_err": orth_err,
                "delta_sheet_true": float(delta_sheet_true),
                "delta_sheet_bnd": float(delta_sheet_bnd),
                "rho_cons_true": float(rho_cons_true),
                "rho_cons_bnd": float(rho_cons_bnd),
                "sigma1_minus_sqrt_r": float(abs(sx[0] - np.sqrt(r))),
                "bright_unif_overlap": bright_unif_overlap,
                "sin_w1_cC": sin_w1_cC,
                "sin_w1_cC_bnd": sin_w1_cC_bnd,
                "W_C_matrix": Wc.tolist() if r <= 4 else None,
            })

        cluster_rows.append(row)

    return {
        "benchmark": label,
        "alpha_opt": alpha_opt,
        "comm_identity_err": comm_id_err,
        "prop54_perturbed_cluster_checks": prop54_checks,
        "clusters": cluster_rows,
    }


def run_suite7_ghost_structure(suite1, suite6):
    # 1) 24-step benchmark from Suite 1
    arr1 = suite1["_arrays"]
    lam1, Qhat1, al1, be1 = arr1["lam_np"], arr1["Qhat_np"], arr1["alpha_np"], arr1["beta_np"]
    res_bench = _analyze_ghost_clusters(
        "24-step benchmark",
        np.diag(lam1),
        Qhat1,
        al1,
        be1,
        [(20.0, 0.05, 1), (35.0, 0.05, 1), (50.0, 0.05, 1), (100.0, 0.05, 1)],
        check_perturbed_clusters=True,
    )

    # Also compute step-by-step sheet-filling trajectory for lambda_12=100 (j = 1..24)
    Q1 = Qhat1 / np.linalg.norm(Qhat1, axis=0, keepdims=True)
    N1, m1 = Q1.shape
    k1 = m1 - 1
    step_sheet_profile = {b: [] for b in range(1, 6)}  # sheets 1..5
    step_total_v12_sq = []
    step_cluster_r = []
    step_midbirth_j16 = {}
    for j in range(1, k1 + 1):
        mj = j + 1
        Qj = Q1[:, :mj]
        Rj = np.triu(Qj.T @ Qj, 1)
        Cj = solve_triangular(np.eye(mj) + Rj, np.eye(mj), lower=False)
        Kj = np.eye(mj) - Cj
        blks_j, Kp_j = [], np.eye(mj)
        for _ in range(mj):
            blks_j.append(Qj @ Cj @ Kp_j)
            Kp_j = Kp_j @ Kj
        # Energy of v_12 = e_11 in sheets 1..5 of Phi_j = U_plus_j[:, :j]
        for b in range(1, 6):
            if b <= mj:
                val = float(np.sum(blks_j[b - 1][11, :j] ** 2))
            else:
                val = 0.0
            step_sheet_profile[b].append(val)
        step_total_v12_sq.append(float(np.sum(Qj[11, :j] ** 2)))
        Tj = np.diag(al1[:j]) + np.diag(be1[: j - 1], 1) + np.diag(be1[: j - 1], -1) if j > 1 else np.array([[al1[0]]])
        thj, Yj = np.linalg.eigh(Tj)
        cj = np.where(np.abs(thj - 100.0) < 0.05)[0]
        step_cluster_r.append(int(len(cj)))
        if j == 16:
            oj = np.where(np.abs(thj - 100.0) >= 0.05)[0]
            Yc, Yo = Yj[:, cj], Yj[:, oj]
            Kjj = Kj[:j, :j]
            Xc = Qj[:, :j] @ Yc
            step_midbirth_j16 = {
                "j": 16,
                "r": int(len(cj)),
                "K12_norm2": float(np.linalg.norm(Yc.T @ Kjj @ Yo, 2)),
                "K21_normF": float(np.linalg.norm(Yo.T @ Kjj @ Yc, "fro")),
                "tau_r": float(np.linalg.norm(np.linalg.matrix_power(Kjj, len(cj)) @ Yc, "fro")),
                "sum_norm_sq": float(np.sum(Xc**2)),
                "sigma1": float(np.linalg.svd(Xc, compute_uv=False)[0]),
                "sigma2": float(np.linalg.svd(Xc, compute_uv=False)[1]),
            }

    # 2) Suite 6(d) Repeated eigenvalues s=12, N=20, k=40
    arr6 = suite6["_arrays"]
    res_rep = _analyze_ghost_clusters(
        "Repeated (s=12, N=20, k=40)",
        arr6["A_rep64"],
        arr6["Qh_rep"],
        arr6["al_rep"],
        arr6["be_rep"],
        [(100.0, 0.05, 1), (50.0, 0.05, 2), (35.0, 0.05, 1)],
    )

    # 3) Suite 6(e) Strakos N=16, k=128
    lam_s16 = arr6["lam_s16_64"]
    res_str128 = _analyze_ghost_clusters(
        "Strakos (N=16, k=128)",
        np.diag(lam_s16),
        arr6["Qh_128"],
        arr6["al_128"],
        arr6["be_128"],
        [(float(lam_s16[-1]), 0.1, 1), (float(lam_s16[-2]), 0.1, 1), (float(lam_s16[-3]), 0.1, 1)],
    )

    return {
        "benchmark_24": res_bench,
        "repeated_s12_k40": res_rep,
        "strakos_N16_k128": res_str128,
        "sheet_cascade_lam100": {
            "steps": list(range(1, k1 + 1)),
            "sheet_v12_energy": {str(b): step_sheet_profile[b] for b in range(1, 6)},
            "total_Q_v12_sq": step_total_v12_sq,
            "cluster_r": step_cluster_r,
            "midbirth_j16": step_midbirth_j16,
        },
    }


def _run_block_lanczos_repeated(k_val, p=2, seed=20261124):
    """Binary32 locally-orthogonal block Lanczos (p=2) on Repeated (s=12 < N=20)."""
    N = 20
    H4 = np.array(
        [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]],
        dtype=np.float64,
    ) / 2.0
    U20 = np.kron(np.eye(5), H4)
    eigs = np.array(
        [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 7, 7, 10, 10, 50, 50, 15, 20, 35, 100],
        dtype=np.float64,
    )
    distinct_lams = np.unique(eigs)
    s_dist = len(distinct_lams)
    A64 = U20 @ np.diag(eigs) @ U20.T
    A32 = A64.astype(np.float32)

    m = k_val + 1
    rng = np.random.default_rng(seed)
    Q0_raw = rng.standard_normal((N, p)).astype(np.float32)
    Q_blocks_raw = []
    A_blocks = []
    B_blocks = []

    Q1, _ = np.linalg.qr(Q0_raw)
    Q_blocks_raw.append(Q1.astype(np.float32))

    for j in range(k_val):
        Vj = Q_blocks_raw[j]
        W = (A32 @ Vj).astype(np.float32)
        if j > 0:
            W = (W - Q_blocks_raw[j - 1] @ B_blocks[j - 1].T).astype(np.float32)
        Aj = (Vj.T @ W).astype(np.float32)
        Aj = (np.float32(0.5) * (Aj + Aj.T)).astype(np.float32)
        A_blocks.append(Aj)
        W = (W - Vj @ Aj).astype(np.float32)
        # Local projection onto range(V_j)^perp only (zero global reorthogonalization)
        W = (W - Vj @ (Vj.T @ W).astype(np.float32)).astype(np.float32)
        Qnext, Bj = np.linalg.qr(W)
        signs = np.sign(np.diag(Bj))
        signs[signs == 0] = 1.0
        Qnext = (Qnext * signs).astype(np.float32)
        Bj = (signs[:, None] * Bj).astype(np.float32)
        B_blocks.append(Bj)
        Q_blocks_raw.append(Qnext)

    # Exact symmetric polar orthonormalization of each stored block in binary64
    Q_blocks = []
    for j in range(m):
        Vj = Q_blocks_raw[j].astype(np.float64)
        ev, ew = np.linalg.eigh(Vj.T @ Vj)
        inv_sqrt = ew @ np.diag(1.0 / np.sqrt(ev)) @ ew.T
        Q_blocks.append(Vj @ inv_sqrt)

    Q = np.hstack(Q_blocks)
    M = m * p
    M_k = k_val * p
    T_k = np.zeros((M_k, M_k), dtype=np.float64)
    for j in range(k_val):
        s0 = j * p
        T_k[s0 : s0 + p, s0 : s0 + p] = A_blocks[j].astype(np.float64)
        if j > 0:
            Bprev = B_blocks[j - 1].astype(np.float64)
            T_k[s0 : s0 + p, s0 - p : s0] = Bprev
            T_k[s0 - p : s0, s0 : s0 + p] = Bprev.T
    B_last = B_blocks[k_val - 1].astype(np.float64)
    Tb = np.zeros((M, M_k), dtype=np.float64)
    Tb[:M_k, :] = T_k
    Tb[M_k:, M_k - p :] = B_last

    G_gram = Q.T @ Q
    orth_loss = float(np.linalg.norm(G_gram - np.eye(M), 2))
    R = np.zeros((M, M), dtype=np.float64)
    for i in range(m):
        for j in range(i + 1, m):
            R[i * p : (i + 1) * p, j * p : (j + 1) * p] = G_gram[
                i * p : (i + 1) * p, j * p : (j + 1) * p
            ]
    Gamma = solve_triangular(np.eye(M) + R, np.eye(M), lower=False)
    K = np.eye(M) - Gamma
    blks, Kp = [], np.eye(M)
    for _ in range(m):
        blks.append(Q @ Gamma @ Kp)
        Kp = Kp @ K
    U_plus = np.vstack(blks)
    U = U_plus[:, :M_k]
    A0_U = np.vstack([A64 @ blks[b][:, :M_k] for b in range(m)])
    E = A0_U - U_plus @ Tb
    alpha_opt = float(np.linalg.norm(E, 2))
    kappa_opt = float(np.sqrt(m))

    iso_err = float(np.linalg.norm(U_plus.T @ U_plus - np.eye(M), 2))
    rec_err = float(np.linalg.norm(sum(blks) - Q, 2))
    G_mat = U.T @ E
    sym_G_err = float(np.linalg.norm(G_mat - G_mat.T, 2))
    E_perp = E - U @ G_mat
    _, R_ep = np.linalg.qr(E_perp, mode="reduced")
    S_zero = np.block(
        [[G_mat, R_ep.T], [R_ep, np.zeros((R_ep.shape[0], R_ep.shape[0]))]]
    )
    norm_Delta0 = float(np.linalg.norm(S_zero, 2))
    assert iso_err < 1e-13 and rec_err < 1e-13 and sym_G_err < 1e-11

    K_k = K[:M_k, :M_k]
    K_last = K[:M_k, M_k:]
    iota_k = np.zeros((M_k, p), dtype=np.float64)
    iota_k[M_k - p :, :] = np.eye(p)
    SE = np.vstack([E[(b + 1) * N : (b + 2) * N, :] for b in range(m - 1)] + [np.zeros((N, M_k))])
    comm_err = float(
        np.linalg.norm(
            (K_k @ T_k - T_k @ K_k + K_last @ B_last @ iota_k.T) - U.T @ (E @ K_k - SE),
            2,
        )
    )
    assert comm_err < 1e-11

    # Model-independent Ritz-distance and Krylov singular-value floors
    alpha_ritz = 0.0
    for j in range(1, k_val + 1):
        Tj = T_k[: j * p, : j * p]
        Bj = B_blocks[j - 1].astype(np.float64)
        thj, Yj = np.linalg.eigh(Tj)
        for idx in range(len(thj)):
            dist_s = float(np.min(np.abs(thj[idx] - distinct_lams)))
            res_b = float(np.linalg.norm(Bj @ Yj[(j - 1) * p : j * p, idx], 2))
            alpha_ritz = max(alpha_ritz, dist_s - res_b)
    alpha_sv, alpha_sv_info = block_sv_lower_bound(distinct_lams, T_k, B_last)
    assert alpha_sv >= alpha_ritz - 1e-13 and alpha_sv <= alpha_opt + 1e-13

    # Exact rational certificate + 60-digit evaluation for minimal-polynomial floor (s = 12 <= k_val)
    Z_M = np.zeros((M, M), dtype=np.float64)
    Z_M[:M_k, :M_k] = T_k
    Z_M[M_k:, M_k - p : M_k] = B_last
    Z_M[M_k - p : M_k, M_k:] = B_last.T
    # Exact Fraction computation of P_min(Z_M) col(I_p, 0) for rigorous rational monotonicity certificate
    Z_M_f = [[F(float(Z_M[r_i, c_i])) for c_i in range(M)] for r_i in range(M)]
    lam_dist_f = [F(int(round(float(lv)))) for lv in distinct_lams]
    P_cols_f = [[F(1) if r_i == c_i else F(0) for r_i in range(M)] for c_i in range(p)]
    for lf in lam_dist_f:
        new_cols = []
        for col_v in P_cols_f:
            Zv = matvec_frac(Z_M_f, col_v)
            new_cols.append([Zv[r_i] - lf * col_v[r_i] for r_i in range(M)])
        P_cols_f = new_cols
    g00_f = sum(a * a for a in P_cols_f[0])
    g11_f = sum(a * a for a in P_cols_f[1])
    g01_f = sum(a * b for a, b in zip(P_cols_f[0], P_cols_f[1]))
    tr_g_f = g00_f + g11_f
    det_g_f = g00_f * g11_f - g01_f * g01_f
    assert certify_pmin_block2_rational_lb(lam_dist_f, tr_g_f, det_g_f, F(7, 10**7))

    with mp.workdps(60):
        tr_g = mp.mpf(tr_g_f.numerator) / mp.mpf(tr_g_f.denominator)
        det_g = mp.mpf(det_g_f.numerator) / mp.mpf(det_g_f.denominator)
        pmin_norm_mp = mp.sqrt((tr_g + mp.sqrt(tr_g * tr_g - 4 * det_g)) / 2)

        prod_B_mp = mp.eye(p)
        for j in range(s_dist):
            Bj_f = B_blocks[j].astype(np.float64)
            Bj_mp = mp.matrix([[mp.mpf(float(Bj_f[r_i, c_i])) for c_i in range(p)] for r_i in range(p)])
            prod_B_mp = Bj_mp * prod_B_mp
        G_pb = prod_B_mp.T * prod_B_mp
        tr_b = G_pb[0, 0] + G_pb[1, 1]
        det_b = G_pb[0, 0] * G_pb[1, 1] - G_pb[0, 1] * G_pb[1, 0]
        prod_B_norm_mp = mp.sqrt((tr_b + mp.sqrt(tr_b * tr_b - 4 * det_b)) / 2)

        def _rhs_mp(a_val):
            best = mp.mpf(0)
            for l1 in distinct_lams:
                prod_v = a_val
                for l2 in distinct_lams:
                    if l2 != l1:
                        prod_v *= abs(mp.mpf(float(l2)) - mp.mpf(float(l1))) + a_val
                if prod_v > best:
                    best = prod_v
            return best

        lo_mp, hi_mp = mp.mpf(0), mp.mpf(1)
        for _ in range(180):
            mid_mp = (lo_mp + hi_mp) / 2
            if _rhs_mp(mid_mp) < pmin_norm_mp:
                lo_mp = mid_mp
            else:
                hi_mp = mid_mp
        alpha_pmin = certify_downward_f64_lb(
            float(lo_mp),
            lambda c_f: certify_pmin_block2_rational_lb(lam_dist_f, tr_g_f, det_g_f, c_f),
        )
        pmin_norm = float(pmin_norm_mp)
        prod_B_norm = float(prod_B_norm_mp)
    assert alpha_pmin <= alpha_opt + 1e-15 and alpha_ritz <= alpha_opt + 1e-15

    # Balanced q-sheet saturation checks (Theorem 6.2)
    th, Y = np.linalg.eigh(T_k)
    Q_k = Q[:, :M_k]
    clusters = []
    for target_lam, mi in [(100.0, 1), (50.0, 2), (35.0, 1), (20.0, 1), (10.0, 2)]:
        idx = np.where(np.abs(th - target_lam) < 0.2)[0]
        r = int(len(idx))
        if r == 0 or r % mi != 0:
            continue
        q = r // mi
        YC = Y[:, idx]
        XC = Q_k @ YC
        Psi_C = U @ YC
        sv = np.linalg.svd(XC, compute_uv=False)
        UX, _, _ = np.linalg.svd(XC, full_matrices=False)
        v_cols = np.where(np.abs(eigs - target_lam) < 1e-12)[0]
        Oi = U20[:, v_cols]
        Pi = Oi @ Oi.T
        XC_core = Pi @ XC
        Delta_XC = XC - XC_core
        bright_err = float(np.linalg.norm((np.eye(N) - Pi) @ UX[:, :mi], 2))
        indiv_sins = [
            float(np.linalg.norm((np.eye(N) - Pi) @ (XC[:, l] / np.linalg.norm(XC[:, l]))))
            for l in range(r)
        ]
        norms = np.linalg.norm(XC, axis=0)

        eps_C = float(
            np.sqrt(
                sum(
                    np.linalg.norm((np.eye(N) - Pi) @ Psi_C[b * N : (b + 1) * N, :], "fro") ** 2
                    for b in range(m)
                )
            )
        )
        tau_q = float(np.linalg.norm(np.linalg.matrix_power(K_k, q) @ YC, "fro"))
        delta_sq = eps_C**2 + tau_q**2
        rho_q = float(np.sqrt(q) * delta_sq + np.sqrt(m - q) * tau_q)
        sh_en = [
            float(np.linalg.norm(Psi_C[b * N : (b + 1) * N, :], "fro") ** 2)
            for b in range(min(m, q + 3))
        ]
        WC = np.vstack([Oi.T @ Psi_C[b * N : (b + 1) * N, :] for b in range(q)])
        dW = float(np.linalg.norm(np.eye(r) - WC.T @ WC, 2))

        _, _, Vt_core = np.linalg.svd(XC_core, full_matrices=True)
        B_bright = Psi_C @ Vt_core[:mi, :].T
        B_dark = Psi_C @ Vt_core[mi:, :].T

        uq = np.zeros(m)
        uq[:q] = 1.0 / np.sqrt(q)
        Uqi = np.kron(uq[:, None], Oi)
        sv_bu = np.linalg.svd(B_bright.T @ Uqi, compute_uv=False)
        gap_bright = float(np.sqrt(max(0.0, 1.0 - min(1.0, float(sv_bu[-1])) ** 2)))

        if q > 1:
            H_q = np.eye(q) - np.ones((q, q)) / q
            _, ew_h = np.linalg.eigh(H_q)
            Q_zero_pad = np.vstack([ew_h[:, 1:], np.zeros((m - q, q - 1))])
            Zqi = np.kron(Q_zero_pad, Oi)
            sv_dz = np.linalg.svd(B_dark.T @ Zqi, compute_uv=False)
            gap_dark = float(np.sqrt(max(0.0, 1.0 - min(1.0, float(sv_dz[-1])) ** 2)))
        else:
            gap_dark = 0.0
        gap_bnd = float(np.sqrt(eps_C**2 + (m / q) * tau_q**2))
        svd_floor_bnd = float(np.linalg.norm(Delta_XC, 2) / (np.sqrt(q) - rho_q))

        assert dW <= delta_sq + 1e-13
        assert gap_bright <= gap_bnd + 1e-13
        assert gap_dark <= gap_bnd + 1e-13
        assert bright_err <= svd_floor_bnd + 1e-13
        for p_idx in range(mi):
            assert abs(sv[p_idx] - np.sqrt(q)) <= rho_q + np.linalg.norm(Delta_XC, 2) + 1e-13

        clusters.append(
            {
                "lambda": float(target_lam),
                "m_i": mi,
                "r": r,
                "q": q,
                "ghost_norm_min": float(norms.min()),
                "ghost_norm_max": float(norms.max()),
                "sum_norm_sq": float(np.sum(norms**2)),
                "sigma_leading": [float(x) for x in sv[:mi]],
                "sigma_next": float(sv[mi]) if len(sv) > mi else 0.0,
                "sqrt_q": float(np.sqrt(q)),
                "tau_q": tau_q,
                "eps_C": eps_C,
                "delta_sheet_q": delta_sq,
                "W_C_orth_err": dW,
                "rho_cons_q": rho_q,
                "sheet_energies": sh_en,
                "gap_bright_Uqi": gap_bright,
                "gap_dark_Zqi": gap_dark,
                "gap_bound": gap_bnd,
                "bright_err": bright_err,
                "svd_floor_bound": svd_floor_bnd,
                "worst_indiv_sin": float(max(indiv_sins)),
                "best_indiv_sin": float(min(indiv_sins)),
            }
        )

    return {
        "N": N,
        "s": s_dist,
        "p": p,
        "k": k_val,
        "m": m,
        "M_k": M_k,
        "kappa_opt": kappa_opt,
        "orth_loss": orth_loss,
        "iso_err": iso_err,
        "rec_err": rec_err,
        "sym_G_err": sym_G_err,
        "comm_err": comm_err,
        "alpha_opt": alpha_opt,
        "alpha_opt_rel": alpha_opt / 100.0,
        "norm_Delta0": norm_Delta0,
        "delta0_improvement_pct": (norm_Delta0 / alpha_opt - 1.0) * 100.0,  # excess of ||Delta_0||_2 over alpha_opt
        "delta0_reduction_pct": (1.0 - alpha_opt / norm_Delta0) * 100.0,    # reduction of alpha_opt below ||Delta_0||_2
        "alpha_Ritz": alpha_ritz,
        "alpha_sv": alpha_sv,
        "alpha_sv_source": alpha_sv_info["source"],
        "tightness_ratio": alpha_opt / alpha_ritz,
        "tightness_ratio_sv": alpha_opt / alpha_sv,
        "pmin_norm_60digits": pmin_norm,
        "prod_B_norm_60digits": prod_B_norm,
        "alpha_pmin_60digits": alpha_pmin,
        "alpha_pmin_certified_rational": "7/10000000",
        "clusters": clusters,
    }


def verify_variable_width_block_example():
    """Exact rational prescribed variable-width identity test of Theorem 6.1 at
    deflated block widths (p_1, p_2, p_3, p_4) = (3, 2, 1, 1) (k = s = 3, N = 4, M = 7).
    Note: V_1 spans an invariant subspace of diagonal A while nonzero off-diagonal blocks
    are prescribed directly to test algebraic lifting identities (isometry, block-sum
    recovery, shift intertwining, prefix commutators (6.3), and exact terminal block
    B_3 B_2 B_1 of P_min(Z_M)).
    """
    widths = [3, 2, 1, 1]
    k = len(widths) - 1
    m = k + 1
    M_j = [sum(widths[: j + 1]) for j in range(m)]
    M_k = M_j[k - 1]
    M = M_j[-1]
    N = 4
    lam = [F(1), F(2), F(5), F(1)]
    lam_dist = [F(1), F(2), F(5)]

    def _eye(n):
        return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]

    def _mm(X, Y):
        r, c, mid = len(X), len(Y[0]), len(Y)
        return [[sum(X[i][t] * Y[t][j] for t in range(mid)) for j in range(c)] for i in range(r)]

    def _tr(X):
        return [[X[i][j] for i in range(len(X))] for j in range(len(X[0]))]

    def _sub(X, Y):
        return [[X[i][j] - Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]

    def _add(X, Y):
        return [[X[i][j] + Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]

    def _zero(r, c):
        return [[F(0) for _ in range(c)] for _ in range(r)]

    def _is_zero(X):
        return all(x == F(0) for row in X for x in row)

    # Orthonormal columns per block with intentional cross-block loss of orthogonality
    cols = [
        [F(1), F(0), F(0), F(0)], [F(0), F(1), F(0), F(0)], [F(0), F(0), F(1), F(0)],  # V1 (3)
        [F(0), F(1), F(0), F(0)], [F(0), F(0), F(0), F(1)],                             # V2 (2)
        [F(1), F(0), F(0), F(0)],                                                       # V3 (1)
        [F(0), F(0), F(1), F(0)],                                                       # V4 (1)
    ]
    Q = [[cols[j][i] for j in range(M)] for i in range(N)]

    # Block diagonal T_{j,j} = V_j^T A V_j and full-row-rank B_1, B_2, B_3
    B1 = [[F(1, 10), F(0), F(0)], [F(0), F(1, 5), F(1, 2)]]
    B2 = [[F(1, 10), F(1, 5)]]
    B3 = [[F(1, 5)]]
    B_list = [B1, B2, B3]

    Z_M = _zero(M, M)
    starts = [0] + M_j[:-1]
    for j in range(k):
        s0, e0 = starts[j], M_j[j]
        for a in range(e0 - s0):
            for b in range(e0 - s0):
                Z_M[s0 + a][s0 + b] = sum(lam[i] * Q[i][s0 + a] * Q[i][s0 + b] for i in range(N))
        s1, e1 = starts[j + 1], M_j[j + 1]
        Bj = B_list[j]
        for r in range(e1 - s1):
            for c in range(e0 - s0):
                Z_M[s1 + r][s0 + c] = Bj[r][c]
                Z_M[s0 + c][s1 + r] = Bj[r][c]
    Tb = [row[:M_k] for row in Z_M]

    # Strictly block upper triangular R of Q^T Q = I_M + R + R^T
    QtQ = _mm(_tr(Q), Q)
    R = _zero(M, M)
    for b_row in range(m):
        for b_col in range(b_row + 1, m):
            for i in range(starts[b_row], M_j[b_row]):
                for j in range(starts[b_col], M_j[b_col]):
                    R[i][j] = QtQ[i][j]

    # Exact Gamma = (I + R)^{-1} by upper-triangular back-substitution, K = I - Gamma
    Gam = _zero(M, M)
    for col_j in range(M):
        for i in range(col_j, -1, -1):
            s = F(1) if i == col_j else F(0)
            for t in range(i + 1, col_j + 1):
                s -= R[i][t] * Gam[t][col_j]
            Gam[i][col_j] = s
    K = _sub(_eye(M), Gam)

    # Verify R^m = 0 and K^m = 0
    Kpow = _eye(M)
    sheets = []
    QG = _mm(Q, Gam)
    for _ in range(m):
        sheets.append(_mm(QG, Kpow))
        Kpow = _mm(Kpow, K)
    assert _is_zero(Kpow), "K^m must vanish"

    U_plus = [row for blk in sheets for row in blk]
    assert _is_zero(_sub(_mm(_tr(U_plus), U_plus), _eye(M))), "U_+^T U_+ == I_M failed"

    # Block-sum recovery D_sum U_+ == Q
    Q_rec = [[sum(sheets[b][i][j] for b in range(m)) for j in range(M)] for i in range(N)]
    assert _is_zero(_sub(Q_rec, Q)), "D_sum U_+ == Q failed"

    # Residual E = A_0 U - U_+ Tb and exact symmetry of G = U^T E
    U = [row[:M_k] for row in U_plus]
    A0_U = [[lam[i % N] * U[i][j] for j in range(M_k)] for i in range(N * m)]
    E = _sub(A0_U, _mm(U_plus, Tb))
    G = _mm(_tr(U), E)
    assert _is_zero(_sub(G, _tr(G))), "G = U^T E must be symmetric"

    # Unilateral sheet shift S(z_1, ..., z_m) = (z_2, ..., z_m, 0)
    def _shift(X):
        return X[N:] + _zero(N, len(X[0]))

    assert _is_zero(_sub(_shift(U_plus), _mm(U_plus, K))), "S U_+ == U_+ K failed"

    # Check prefix shift and commutator identity (6.3) for every j = 1..k
    for j_idx in range(k):
        mj = M_j[j_idx]
        mj1 = M_j[j_idx + 1]
        Phi_j = [row[:mj] for row in U_plus]
        Phi_j1 = [row[mj:mj1] for row in U_plus]
        K_j = [row[:mj] for row in K[:mj]]
        K_j1 = [row[mj:mj1] for row in K[:mj]]
        T_j = [row[:mj] for row in Z_M[:mj]]
        E_j = [row[:mj] for row in E]
        assert _is_zero(_sub(_shift(Phi_j), _mm(Phi_j, K_j)))
        assert _is_zero(_sub(_shift(Phi_j1), _mm(Phi_j, K_j1)))
        # K_j T_j - T_j K_j + K_{[j+1]} B_j iota_j^T
        pj = widths[j_idx]
        Bj_iota = _zero(widths[j_idx + 1], mj)
        Bj = B_list[j_idx]
        for r in range(widths[j_idx + 1]):
            for c in range(pj):
                Bj_iota[r][mj - pj + c] = Bj[r][c]
        lhs = _add(_sub(_mm(K_j, T_j), _mm(T_j, K_j)), _mm(K_j1, Bj_iota))
        rhs = _mm(_tr(Phi_j), _sub(_mm(E_j, K_j), _shift(E_j)))
        assert _is_zero(_sub(lhs, rhs)), f"Prefix commutator failed at j={j_idx + 1}"

    # Exact terminal block of P_min(Z_M) col(I_{p_1}, 0) == B_3 B_2 B_1
    V_poly = [[F(1) if i == j else F(0) for j in range(widths[0])] for i in range(M)]
    for l_val in lam_dist:
        ZV = _mm(Z_M, V_poly)
        V_poly = [[ZV[i][j] - l_val * V_poly[i][j] for j in range(widths[0])] for i in range(M)]
    prod_B = _mm(B3, _mm(B2, B1))
    assert _is_zero(_sub(V_poly[M_k:M], prod_B)), "Terminal block of P_min(Z_M) != B_3 B_2 B_1"

    # Float64 numerical check of Davis norm & lower bounds
    E_f64 = np.array([[float(x) for x in row] for row in E], dtype=np.float64)
    Tk_f64 = np.array([[float(x) for x in row[:M_k]] for row in Z_M[:M_k]], dtype=np.float64)
    B3_f64 = np.array([[float(x) for x in row] for row in B3], dtype=np.float64)
    alpha_opt = float(np.linalg.norm(E_f64, 2))
    alpha_sv, _ = block_sv_lower_bound(np.array([1.0, 2.0, 5.0]), Tk_f64, B3_f64)
    assert alpha_opt >= alpha_sv - 1e-14

    return {
        "widths": widths,
        "N": N,
        "s": len(lam_dist),
        "k": k,
        "M": M,
        "exact_rational_identities_verified": True,
        "terminal_block_B3_B2_B1": [str(x) for x in prod_B[0]],
        "alpha_opt": alpha_opt,
        "alpha_sv": alpha_sv,
    }


def run_suite8_block_lanczos():
    """Suite 8: Binary32 width-2 block Lanczos (p=2) on Repeated (s=12 < N=20), k in {15, 22},
    plus an exact rational variable-width deflation check at widths (3, 2, 1, 1).
    """
    return {
        "repeated_p2_k15": _run_block_lanczos_repeated(15, p=2, seed=20261124),
        "repeated_p2_k22": _run_block_lanczos_repeated(22, p=2, seed=20261124),
        "variable_width_3_2_1_1": verify_variable_width_block_example(),
    }


# ---------------------------------------------------------------------------
# Pure-vector figures (1, 2, 3)
# ---------------------------------------------------------------------------
def pairwise_sines(unit_columns):
    left = unit_columns[:, :, None]
    right = unit_columns[:, None, :]
    differences = np.linalg.norm(left - right, axis=0)
    sums = np.linalg.norm(left + right, axis=0)
    return np.minimum(1.0, differences * sums / 2.0)


def set_pub_style():
    plt.rcParams.update({
        "font.size": 11.5,
        "axes.titlesize": 12.0,
        "axes.labelsize": 11.5,
        "xtick.labelsize": 10.5,
        "ytick.labelsize": 10.5,
        "legend.fontsize": 9.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "svg.fonttype": "none",
    })


_MATHTEXT_HAS_UNDERLINE = None


def _ualpha(sub=""):
    """Portable mathtext helper for underlined alpha (Theorem 4.1 floor).
    Uses \\underline{\\alpha} on Matplotlib >= 3.11 where mathtext supports \\underline,
    and falls back cleanly to \\alpha^{\\mathrm{lb}} on Matplotlib <= 3.10.
    """
    global _MATHTEXT_HAS_UNDERLINE
    if _MATHTEXT_HAS_UNDERLINE is None:
        try:
            from matplotlib.mathtext import MathTextParser
            MathTextParser("agg").parse(r"$\underline{\alpha}_{\mathrm{sv}}$", dpi=72)
            _MATHTEXT_HAS_UNDERLINE = True
        except Exception:
            _MATHTEXT_HAS_UNDERLINE = False
    if _MATHTEXT_HAS_UNDERLINE:
        return rf"\underline{{\alpha}}_{{\mathrm{{{sub}}}}}" if sub else r"\underline{\alpha}"
    return rf"\alpha_{{\mathrm{{{sub}}}}}^{{\mathrm{{lb}}}}" if sub else r"\alpha^{\mathrm{lb}}"


# Okabe-Ito colorblind-safe palette (distinguishable under deuteranopia, protanopia, tritanopia)
OI_BLUE = "#0072B2"
OI_VERMILION = "#D55E00"
OI_GREEN = "#009E73"
OI_ORANGE = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_BLACK = "#111827"
OI_GRAY = "#666666"


def plot_figure1_ghosts(suite1, out_dir):
    """Figure 1: Redesigned 2x2 benchmark figure tailored to lifted backward errors.

    (a) Orthogonality loss and cluster distances vs. two-sided bracket [alpha_Ritz, alpha_b]
    (b) Step-by-step lifted backward-error evolution j=1..24 across orthogonality collapse
    (c) Pairwise Ritz-vector collinearity heatmap sin angle(x_r, x_s) (Corollary 5.2)
    (d) Physical Ritz-vector accuracy vs. both branches of Theorem 5.1
    """
    set_pub_style()
    if "_arrays" in suite1:
        arr = suite1["_arrays"]
        lam_f, raw_f, Q_f = arr["lam_np"], arr["Qhat_np"], arr["Q_np"]
        alpha_f, beta_f, T, Tb = arr["alpha_np"], arr["beta_np"], arr["Tk_np"], arr["Tbar_np"]
    else:
        data = np.load(_data_path("lanczos_recorded_run.npz"))
        lam_f = data["eigenvalues"].astype(np.float64)
        raw_f = data["stored_vectors"].astype(np.float64)
        alpha_f = data["alpha"].astype(np.float64)
        beta_f = data["beta"].astype(np.float64)
        Q_f = raw_f / np.linalg.norm(raw_f, axis=0, keepdims=True)
        T = np.diag(alpha_f) + np.diag(beta_f[:-1], 1) + np.diag(beta_f[:-1], -1)
        Tb = np.vstack([T, np.zeros((1, len(alpha_f)))])
        Tb[-1, -1] = beta_f[-1]

    alpha_opt = suite1["E_norm2"]
    ritz_lb_final = suite1["necessary_lower_bounds"]["ritz_lb_60digits"]["lb"]
    pmin_lb = suite1["necessary_lower_bounds"]["alpha_scalar_P_min_lb"]
    alpha_raw_unif = suite1["raw_two_stack_uniform_sqrt_1p01"]["alpha_raw_norm2"]
    kappa_raw_opt_unif = suite1["kappa_raw_opt_uniform"]

    N, m = raw_f.shape
    k = m - 1
    d_all = np.linalg.norm(raw_f, axis=0)
    d_star = float(np.sqrt(1.01))
    theta, Y = np.linalg.eigh(T)

    X_raw = raw_f[:, :k] @ Y
    norms_raw = np.linalg.norm(X_raw, axis=0)
    Z_raw = X_raw / norms_raw
    zeta_k = beta_f[-1] * np.abs(Y[-1, :])
    converged = zeta_k < 1e-3
    arriving = zeta_k > 0.05
    F_raw = lam_f[:, None] * raw_f[:, :k] - raw_f @ Tb
    d_m = float(d_all[k])
    nearest_idx = np.argmin(np.abs(lam_f[:, None] - theta[None, :]), axis=0)
    sin_angles = np.array([np.linalg.norm(np.delete(Z_raw[:, r], nearest_idx[r])) for r in range(k)])
    gamma_sep = np.array([np.min(np.abs(np.delete(lam_f, nearest_idx[r]) - theta[r])) for r in range(k)])
    bound_res = np.minimum(1.0, (np.linalg.norm(F_raw @ Y, axis=0) + zeta_k * d_m) / (norms_raw * gamma_sep))
    bound_lifted = np.minimum(1.0, (kappa_raw_opt_unif * alpha_raw_unif + zeta_k * d_m) / (norms_raw * gamma_sep))

    # Step-by-step trajectory j = 1..k for both Panel (a) and Panel (b)
    gram_steps, extra_counts = [], []
    aopt_steps, araw_steps, rlb_steps, flb_steps = [], [], [], []
    traj_by_eig = {100.0: [], 50.0: [], 35.0: []}
    rlb_cum = 0.0
    for j in range(1, k + 1):
        mj = j + 1
        Qj = Q_f[:, :mj]
        dj = d_all[:mj]
        Tj = T[:j, :j]
        Tbj = np.vstack([Tj, np.zeros((1, j))])
        Tbj[j, j - 1] = beta_f[j - 1]
        Fj = lam_f[:, None] * Qj[:, :j] - Qj @ Tbj

        Rj = np.triu(Qj.T @ Qj, 1)
        Cj = solve_triangular(np.eye(mj) + Rj, np.eye(mj), lower=False)
        Kj = np.eye(mj) - Cj
        blks, Kp = [], np.eye(mj)
        for _ in range(mj):
            blks.append(Qj @ Cj @ Kp)
            Kp = Kp @ Kj
        Uplus_j = np.vstack(blks)
        Ej = np.kron(np.eye(mj), np.diag(lam_f)) @ Uplus_j[:, :j] - Uplus_j @ Tbj
        aopt_j = float(np.linalg.norm(Ej, 2))
        sig_j = max(np.sqrt(2.0) * d_star, 1.0 / np.sqrt(mj))
        cv_j = dj / sig_j
        wv_j = np.sqrt(1.0 - cv_j**2)
        Ut_j = np.vstack([Uplus_j * cv_j[None, :], Uplus_j * wv_j[None, :]])
        Et_j = np.kron(np.eye(2 * mj), np.diag(lam_f)) @ Ut_j[:, :j] - Ut_j @ Tbj
        araw_j = float(np.linalg.norm(Et_j, 2))
        kopt_j = float(np.sqrt(mj))
        flb_j = float(np.linalg.norm(Fj, 2)) / kopt_j

        th_j, Y_j = (np.array([alpha_f[0]]), np.array([[1.0]])) if j == 1 else eigh_tridiagonal(alpha_f[:j], beta_f[: j - 1])
        vals_j = np.min(np.abs(lam_f[:, None] - th_j[None, :]), axis=0) - beta_f[j - 1] * np.abs(Y_j[-1, :])
        rlb_cum = max(rlb_cum, float(np.max(vals_j)))

        aopt_steps.append(aopt_j)
        araw_steps.append(araw_j)
        rlb_steps.append(rlb_cum)
        flb_steps.append(flb_j)
        gram_steps.append(float(np.linalg.norm(Qj[:, :j].T @ Qj[:, :j] - np.eye(j), 2)))

        extras = 0
        for target in traj_by_eig:
            shifts = np.abs(th_j - target)
            extras += max(np.count_nonzero(shifts <= alpha_opt) - 1, 0)
            for distance in shifts[shifts < 2.5]:
                traj_by_eig[target].append((j, distance))
        extra_counts.append(extras)

    cluster_targets = [20.0, 35.0, 50.0, 100.0]
    cluster_indices = [
        r for r in range(k)
        if lam_f[nearest_idx[r]] in cluster_targets and abs(theta[r] - lam_f[nearest_idx[r]]) < 1e-2
    ]
    Zk = Z_raw[:, cluster_indices]
    cluster_sizes = [np.count_nonzero(np.abs(theta - L) < 1e-2) for L in cluster_targets]
    sin_mat = pairwise_sines(Zk)
    sin_dense = np.maximum(sin_mat, 1e-8)
    np.fill_diagonal(sin_dense, 1.0)

    fig, axes = plt.subplots(2, 2, figsize=(10.5, 7.0))
    steps = np.arange(1, k + 1)

    # Panel (a): Orthogonality loss and cluster distances vs. [alpha_Ritz, alpha_opt]
    ax = axes[0, 0]
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.step(steps, gram_steps, where="post", color="#6a4c93", lw=1.9, ls="--", alpha=0.9,
             label=r"$\|Q_j^T Q_j - I_j\|_2$")
    ax2.step(steps, extra_counts, where="post", color="#333333", lw=1.3, ls=":",
             label=r"Extra Ritz values ($\leq\alpha_{\mathrm{opt}}$)")
    ax2.set_ylabel("Gram defect or extra Ritz count", fontsize=8.8)
    ax2.set_yticks([0, 1, 2, 3, 4])
    ax2.set_ylim(-0.15, 5.5)
    ax.axhspan(2e-7, alpha_opt, color="#d9eddf", alpha=0.60, zorder=0,
               label=r"Achieved $|\theta-\lambda_i|\leq\alpha_{\mathrm{opt}}$")
    ax.axhline(alpha_opt, color="#2c7b52", lw=1.2, ls="-")
    ax.axhline(ritz_lb_final, color="#4b5563", lw=1.0, ls="--",
               label=rf"Floor ${_ualpha('Ritz')}$")
    palette = {
        100.0: ("#b5382a", "o", r"$\lambda_{12}=100$"),
        50.0:  ("#1f6f9b", "s", r"$\lambda_{11}=50$"),
        35.0:  ("#d17c1d", "^", r"$\lambda_{10}=35$"),
    }
    for eigval, (col, mk, lbl) in palette.items():
        pts = traj_by_eig[eigval]
        ax.semilogy([p[0] for p in pts], [p[1] for p in pts], linestyle="none", marker=mk, ms=4.2, color=col, alpha=0.88, label=lbl, zorder=3)
    ax.set_xlim(0.5, 24.6)
    ax.set_xticks([1, 4, 8, 12, 16, 20, 24])
    ax.set_ylim(3e-7, 8e2)
    ax.set_xlabel(r"Lanczos step $j$")
    ax.set_ylabel(r"Cluster distance $|\theta_\ell^{(j)} - \lambda_i|$")
    ax.set_title("(a) Orthogonality loss and cluster distances")
    ax.grid(alpha=0.22, which="major")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, fontsize=6.7, ncol=2, loc="upper left", framealpha=0.93, columnspacing=0.7)

    # Panel (b): Step-by-step lifted backward-error evolution j = 1..24
    ax = axes[0, 1]
    aopt_arr = np.array(aopt_steps)
    araw_arr = np.array(araw_steps)
    rlb_arr = np.array(rlb_steps)
    flb_arr = np.array(flb_steps)
    pmin_arr = np.where(steps >= N, pmin_lb, 0.0)
    lb_env = np.maximum(np.maximum(rlb_arr, flb_arr), pmin_arr)

    ax.fill_between(steps, lb_env, aopt_arr, color="#dbeafe", alpha=0.55, zorder=0,
                    label=rf"Two-sided bracket $[{_ualpha()}(j),\alpha_{{\mathrm{{opt}}}}(j)]$")
    ax.semilogy(steps, aopt_arr, "-o", color="#1d4ed8", lw=1.7, ms=4.2,
                label=r"Achieved $\alpha_{\mathrm{opt}}(j)=\|E^{(j)}\|_2$ (Thm. 4.3)", zorder=4)
    ax.semilogy(steps, araw_arr, "s", color="#b5382a", ms=4.8, mfc="none", mew=1.1,
                label=r"Raw $\alpha_{\mathrm{raw}}(j)$ ($d_*=\sqrt{1.01}$, Thm. 4.6)", zorder=5)
    pos_r = rlb_arr > 0
    ax.semilogy(steps[pos_r], rlb_arr[pos_r], "--v", color="#6a4c93", lw=1.3, ms=4.4, mfc="white", mew=1.1,
                label=rf"Ritz floor ${_ualpha('Ritz')}(j)$ (Thm. 3.3)", zorder=4)
    ax.semilogy(steps, flb_arr, ":^", color="#2c7b52", lw=1.2, ms=4.0,
                label=r"Residual floor $\|F_j\|_2/\kappa_{\mathrm{opt}}(j)$", zorder=3)
    ax.semilogy(steps[steps >= N], np.full(k - N + 1, pmin_lb), "-.", color="#d97706", lw=1.3,
                label=r"$P_{\min}$ floor ($j\geq s=12$, Thm. 3.3)", zorder=3)

    ax.axvline(10, color="#6a4c93", lw=0.95, ls=":", alpha=0.8, zorder=1)
    ax.axvline(N, color="#6b7280", lw=0.95, ls="--", alpha=0.75, zorder=1)
    ax.text(9.7, 5.8e-5, "Ortho.\nloss", ha="right", va="top", fontsize=7.0, color="#6a4c93")
    ax.text(12.3, 5.8e-5, r"$j=s$", ha="left", va="top", fontsize=7.0, color="#4b5563")

    ax.set_xlim(0.5, 24.6)
    ax.set_xticks([1, 4, 8, 12, 16, 20, 24])
    ax.set_ylim(2.5e-8, 8.5e-5)
    ax.set_xlabel(r"Prefix horizon $j$")
    ax.set_ylabel(r"Lifted backward error $\alpha$")
    ax.set_title(r"(b) Step-by-step lifted backward-error evolution")
    ax.grid(alpha=0.22, which="major")
    ax.legend(fontsize=6.5, ncol=2, loc="lower center", framealpha=0.94, columnspacing=0.6)

    # Panel (c): Pairwise Ritz-vector angle sin angle(\widehat x_r, \widehat x_s)
    ax = axes[1, 0]
    mesh = ax.pcolormesh(sin_dense, norm=mcolors.LogNorm(vmin=1e-8, vmax=1.0), cmap="YlGnBu_r", rasterized=False, zorder=1)
    for diag_i in range(len(cluster_indices)):
        ax.add_patch(Rectangle((diag_i, diag_i), 1.0, 1.0, facecolor="#e5e7eb", edgecolor="none", zorder=2))
    ax.set_aspect("equal")
    ax.invert_yaxis()
    cuts = np.cumsum([0, *cluster_sizes])
    for c0, c1 in zip(cuts[:-1], cuts[1:]):
        ax.plot([c0, c1, c1, c0, c0], [c0, c0, c1, c1, c0], color="#111827", lw=1.15, zorder=3)
    short_labels = [f"{int(lam_f[nearest_idx[r]])}{'*' if arriving[r] else ''}" for r in cluster_indices]
    ticks = np.arange(len(cluster_indices)) + 0.5
    ax.set_xticks(ticks, short_labels, rotation=45, ha="right", fontsize=7.8)
    ax.set_yticks(ticks, short_labels, fontsize=7.8)
    ax.set_xlabel(r"Cluster Ritz vector (*: arriving, $\zeta>0.05$; gray diag $=0$)", fontsize=8.0)
    ax.set_title(r"(c) Pairwise Ritz-vector angle $\sin\angle(\widehat x_r,\widehat x_s)$")
    cbar = fig.colorbar(mesh, ax=ax, shrink=0.86, pad=0.03)
    cbar.solids.set_rasterized(False)
    cbar.set_label(r"$\sin\angle(\widehat x_r,\widehat x_s)=\sqrt{1-(z_r^T z_s)^2}$", fontsize=8.1)

    # Panel (d): Physical Ritz-vector accuracy vs. BOTH branches of Theorem 5.1
    ax = axes[1, 1]
    rng_offsets = {}
    xs, ys_meas, ys_res, ys_lift = [], [], [], []
    for r in range(k):
        i = nearest_idx[r] + 1
        cnt = sum(1 for rr in range(k) if nearest_idx[rr] == nearest_idx[r])
        seen = rng_offsets.get(i, 0)
        rng_offsets[i] = seen + 1
        xs.append(i + (seen - 0.5 * (cnt - 1)) * 0.18)
        ys_meas.append(max(sin_angles[r], 1e-9))
        ys_res.append(max(bound_res[r], 1e-9))
        ys_lift.append(max(bound_lifted[r], 1e-9))
    xs, ys_meas, ys_res, ys_lift = np.array(xs), np.array(ys_meas), np.array(ys_res), np.array(ys_lift)
    for x0, ym, yl in zip(xs, ys_meas, ys_lift):
        ax.plot([x0, x0], [ym, yl], color="#cbd5e1", lw=0.85, zorder=1)
    ax.semilogy(xs[converged], ys_meas[converged], "o", ms=4.8, color="#1d4ed8",
                label=r"Measured $\sin\angle(\widehat x_r,v_i)$ ($\zeta<10^{-3}$)", zorder=4)
    ax.semilogy(xs[~converged], ys_meas[~converged], "X", ms=5.3, color="#d97706",
                label=r"Ritz ($\zeta\geq10^{-3}$)", zorder=4)
    ax.semilogy(xs, ys_res, "^", ms=4.5, mfc="none", mec="#b5382a", mew=1.1,
                label=r"Thm. 5.1 local-residual branch", zorder=5)
    ax.semilogy(xs, ys_lift, "D", ms=4.0, mfc="none", mec="#0f766e", mew=1.0,
                label=r"Thm. 5.1 lifted $\alpha_{\mathrm{raw}}$ branch", zorder=3)
    ax.axvspan(8.55, 12.45, color="#eff6ff", alpha=0.7, zorder=0)
    sizes = ", ".join(str(count) for count in cluster_sizes)
    ax.text(10.5, 2.2e-9, rf"Counts within $10^{{-2}}$" + f"\n({sizes})", ha="center", fontsize=7.3, color="#1e40af")
    ax.set_xticks(range(1, 13))
    ax.set_xlim(0.4, 12.6)
    ax.set_ylim(1e-9, 2.5)
    ax.set_xlabel(r"Nearest physical eigenvalue index $i$ (all $24$ Ritz pairs)")
    ax.set_ylabel(r"Physical eigenvector error $\sin\angle(\widehat x_r,v_i)$")
    ax.set_title("(d) Physical Ritz-vector accuracy vs. Thm. 5.1 bounds")
    ax.grid(alpha=0.22, which="major")
    ax.legend(fontsize=6.8, loc="lower left", framealpha=0.93)

    fig.tight_layout()
    fig.savefig(out_dir / "lanczos_ghosts.pdf", bbox_inches="tight")
    plt.close(fig)


def plot_figure2_brackets(suite2, out_dir):
    """Figure 2: Two-sided backward-error brackets across p in {11, 24, 53} and N in {8, 16, 32}."""
    set_pub_style()
    rows = suite2["rows_a1"]
    ps = [11, 24, 53]
    u_ref = [2.0 ** (-p) for p in ps]

    fig, axes = plt.subplots(1, 2, figsize=(10.2, 4.1), sharey=True)
    fam_meta = [
        ("diagonal", r"(a) Diagonal family $A_{\mathrm{D}}$ ($k=2N$)"),
        ("hadamard", r"(b) Dense Hadamard family $A_{\mathrm{H}}$ ($k=2N$)"),
    ]
    n_colors = {8: "#1f6f9b", 16: "#d17c1d", 32: "#6a4c93"}

    for ax_idx, (fam, title) in enumerate(fam_meta):
        ax = axes[ax_idx]
        # Reference unit roundoff line u = 2^-p
        ax.semilogy(ps, u_ref, color="#9ca3af", lw=1.1, ls=":", label=r"Unit roundoff $u = 2^{-p}$", zorder=1)

        # Plot N=8, 16, 32 upper (alpha_b) and lower (alpha_Ritz) curves + shaded bracket for N=8
        for n_val in [8, 16, 32]:
            sub = sorted([r for r in rows if r["family"] == fam and r["N"] == n_val], key=lambda r: r["p"])
            aopt = [r["alpha_opt_norm"] for r in sub]
            araw = [r["alpha_raw_uniform_norm"] for r in sub]
            rlb = [r["ritz_lb_norm"] for r in sub]
            flb = [r["F_Q_over_kopt_norm"] for r in sub]
            col = n_colors[n_val]
            ax.semilogy(ps, aopt, "-o", color=col, lw=1.7, ms=5.0,
                        label=rf"$\alpha_{{\mathrm{{opt}}}}/\|A\|$ ($N={n_val}$)", zorder=4)
            ax.semilogy(ps, rlb, "--v", color=col, lw=1.2, ms=4.4, mfc="white", mew=1.1,
                        label=rf"${_ualpha('Ritz')}/\|A\|$ ($N={n_val}$)", zorder=3)
            if n_val == 8:
                ax.semilogy(ps, araw, "s", color="#b5382a", ms=5.2, mfc="none", mew=1.2,
                            label=r"Raw $\alpha_{\mathrm{raw}}/\|A\|$ ($N=8,\,d_*=\sqrt{1.01}$)", zorder=5)
                ax.semilogy(ps, flb, "^", color="#2c7b52", ms=4.5, mfc="none", mew=1.1,
                            label=r"$\|F\|_2/(\kappa_{\mathrm{opt}}\|A\|)$ ($N=8$)", zorder=3)
                ax.fill_between(ps, rlb, aopt, color=col, alpha=0.10, zorder=0)

        ax.set_xticks(ps)
        ax.set_xticklabels(["11\n(binary16)", "24\n(binary32)", "53\n(binary64)"])
        ax.set_xlabel(r"Significand precision $p$ (bits)")
        ax.set_title(title)
        ax.grid(alpha=0.24, which="major")
        ax.set_ylim(1e-18, 5e-2)
        if ax_idx == 0:
            ax.set_ylabel(r"Normalized lifted backward error / $\|A\|_2$")
            ax.legend(fontsize=6.8, loc="lower left", ncol=2, framealpha=0.93, columnspacing=0.7)
        else:
            ratios = [r["ratio_alpha_opt_to_ritz"] for r in rows if r["ratio_alpha_opt_to_ritz"]]
            rmin, rmax = min(ratios), max(ratios)
            ax.text(
                52.5, 1.5e-3,
                f"Solid + filled circle: achieved upper\nDashed + open triangle: Ritz lower\nTightness (18 configs): {rmin:.1f}x–{rmax:.1f}x",
                ha="right", va="top", fontsize=7.4,
                bbox=dict(boxstyle="round,pad=0.35", fc="#f8fafc", ec="#cbd5e1"),
            )

    fig.tight_layout()
    fig.savefig(out_dir / "backward_error_brackets.pdf", bbox_inches="tight")
    plt.close(fig)


def plot_figure3_horizon_and_spectra(suite6, out_dir):
    """Figure 1: (a) Horizon growth on Strakos N=16 (k=16..128) and
    (b) Two-sided brackets across four challenging binary32 benchmarks.
    Uses Okabe-Ito colorblind-safe palette and main-text-comparable fonts.
    """
    set_pub_style()
    fig, axes = plt.subplots(1, 2, figsize=(6.55, 3.35))

    # Panel (a): Horizon growth on Strakos N=16, rho=0.8 (zoomed tight bracket)
    ax = axes[0]
    hrows = suite6["horizon_growth_strakos_N16"]
    ks = np.array([r["k"] for r in hrows])
    aopt = np.array([r["alpha_opt"] for r in hrows])
    svlb = np.array([r["sv_lb"] for r in hrows])
    rlb = np.array([r["ritz_lb"] for r in hrows])
    flb = np.array([r["F_Q_over_kopt"] for r in hrows])

    ax.fill_between(ks, svlb, aopt, color=OI_SKY, alpha=0.30, zorder=0,
                    label=rf"Bracket $[{_ualpha('sv')},\alpha_{{\mathrm{{opt}}}}]$")
    ax.semilogy(ks, aopt, "-o", color=OI_BLUE, lw=2.0, ms=6.0,
                label=r"$\alpha_{\mathrm{opt}}=\|E\|_2$ (Thm. 3.1)", zorder=5)
    ax.semilogy(ks, svlb, "--s", color=OI_VERMILION, lw=1.8, ms=5.8,
                label=rf"${_ualpha('sv')}$ (Thm. 4.1)", zorder=4)
    ax.semilogy(ks, rlb, ":v", color=OI_PURPLE, lw=1.4, ms=5.6, mfc="white", mew=1.3,
                label=rf"${_ualpha('Ritz')}$ (Thm. 4.1)", zorder=3)
    ax.semilogy(ks, flb, ":+", color=OI_GREEN, lw=1.5, ms=7.0, mew=1.5,
                label=r"$\|F\|_2/\kappa_{\mathrm{opt}}$ (Thm. 4.1)", zorder=3)

    for kv, ao_v, sv_v in zip(ks, aopt, svlb):
        ax.text(kv, ao_v * 1.40, f"{ao_v / sv_v:.2f}x",
                ha="center", va="bottom", fontsize=10.5, color=OI_BLUE, fontweight="bold")

    ax.set_xscale("log", base=2)
    ax.set_xticks(ks)
    ax.set_xticklabels([f"{int(x)}\n({int(x)//16}N)" for x in ks])
    ax.set_xlim(12.5, 165)
    ax.set_ylim(5e-7, 2.8e-1)
    ax.set_xlabel("Horizon $k$ (Strakoš $N=16$, $\\rho=0.8$)")
    ax.set_ylabel(r"Lifted backward error $\alpha$")
    ax.set_title(r"(a) Horizon growth ($k=N\dots 8N$)")
    ax.grid(alpha=0.22, which="major")
    ax.legend(fontsize=9.4, loc="upper left", ncol=1, framealpha=0.95, handlelength=1.8, labelspacing=0.22)

    # Panel (b): Four challenging binary32 benchmarks (normalized by ||A||_2)
    ax = axes[1]
    specs = [
        ("Strakoš\n$k=48$", suite6["strakos_N24_k48"]),
        ("Indef.\n$k=40$", suite6["indefinite_N20_k40"]),
        ("$W_{21}^+$\n$k=42$", suite6["wilkinson_W21_k42"]),
        ("Rep.\n$k=40$", suite6["repeated_s12_N20_k40"]),
    ]
    xs = np.arange(len(specs))
    u32 = 2.0 ** (-24)
    ax.axhline(u32, color=OI_GRAY, lw=1.3, ls=":", label=r"Roundoff $u=2^{-24}$", zorder=1)

    for idx, (_, rec) in enumerate(specs):
        a_n = rec["norm_A"]
        y_flb = rec["F_Q_over_kopt"] / a_n
        y_rlb = rec["ritz_lb"] / a_n
        y_svb = rec["sv_lb"] / a_n
        y_opt = rec["alpha_opt"] / a_n
        ax.plot([idx, idx], [y_svb, y_opt], color=OI_SKY, lw=6.5, solid_capstyle="round", zorder=2)
        ax.plot([idx, idx], [y_flb, y_svb], color="#9ca3af", lw=1.5, ls=":", zorder=1)
        ax.semilogy(idx, y_opt, "o", color=OI_BLUE, ms=6.8, zorder=5,
                    label=r"$\alpha_{\mathrm{opt}}/\|A\|_2$ (Thm. 3.1)" if idx == 0 else None)
        ax.semilogy(idx, y_svb, "s", color=OI_VERMILION, ms=6.2, zorder=4,
                    label=rf"${_ualpha('sv')}/\|A\|_2$ (Thm. 4.1)" if idx == 0 else None)
        ax.semilogy(idx, y_rlb, "v", color=OI_PURPLE, ms=5.8, mfc="white", mew=1.3, zorder=3,
                    label=rf"${_ualpha('Ritz')}/\|A\|_2$" if idx == 0 else None)
        ax.semilogy(idx, y_flb, "^", color=OI_GREEN, ms=5.8, mfc="none", mew=1.4, zorder=3,
                    label=r"$\|F\|_2/(\kappa_{\mathrm{opt}}\|A\|_2)$" if idx == 0 else None)
        ax.text(idx, y_opt * 1.55, f"{y_opt / y_svb:.2f}x", ha="center", va="bottom",
                fontsize=10.5, color=OI_BLUE, fontweight="bold")

    ax.set_xticks(xs)
    ax.set_xticklabels([s[0] for s in specs])
    ax.set_xlim(-0.55, len(specs) - 0.45)
    ax.set_ylim(1.2e-11, 1.0e-5)
    ax.set_ylabel(r"Backward error / $\|A\|_2$")
    ax.set_title(r"(b) Challenging binary32 spectra")
    ax.grid(alpha=0.22, which="major", axis="y")
    ax.legend(fontsize=9.2, loc="lower right", ncol=1, framealpha=0.95, handlelength=1.6, labelspacing=0.20)

    fig.tight_layout(w_pad=1.3)
    fig.savefig(out_dir / "horizon_and_spectra.pdf", bbox_inches="tight")
    plt.close(fig)


def plot_figure4_ghost_sheets(suite7, out_dir):
    """Figure 2: Lifted geometry of ghost eigenvectors:
    (a) Step-by-step sheet-filling birth cascade for lambda_12 = 100 (24-step benchmark)
    (b) Sharp r-sheet quantization across simple and multiplicity-2 clusters (cliff at b = r + 1)
    (c) Sheet interference & universal sum ||x_l||^2 = r conservation (Strakos N=16, k=128, r=17)
    (d) Bright SVD subspace recovery vs. individual ghosts and Corollary 5.4 bounds
    Uses Okabe-Ito colorblind-safe palette and main-text-comparable fonts.
    """
    set_pub_style()
    fig, axes = plt.subplots(2, 2, figsize=(7.45, 6.05))

    # Panel (a): Sheet-filling birth cascade on 24-step benchmark, lambda_12 = 100
    ax = axes[0, 0]
    casc = suite7["sheet_cascade_lam100"]
    steps = np.array(casc["steps"])
    tot_sq = np.array(casc["total_Q_v12_sq"])
    sheet_cols = {
        "1": (OI_BLUE, "-o", "$b=1$"),
        "2": (OI_GREEN, "-s", "$b=2$"),
        "3": (OI_ORANGE, "-^", "$b=3$"),
        "4": (OI_VERMILION, "-D", "$b=4$"),
        "5": (OI_GRAY, "--", "$b=5$"),
    }
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.step(steps, tot_sq, where="mid", color=OI_BLACK, lw=1.9, ls=":", alpha=0.90,
             label=r"$\|Q_j^T v_{12}\|_2^2$")
    ax2.set_ylabel(r"Total $\|Q_j^T v_{12}\|_2^2$", fontsize=11.2)
    ax2.set_yticks([0, 1, 2, 3, 4])
    ax2.set_ylim(-0.20, 6.15)
    ax2.tick_params(axis="y", labelsize=10.4)

    for b_key, (col, fmt, lbl) in sheet_cols.items():
        vals = np.array(casc["sheet_v12_energy"][b_key])
        if b_key == "5":
            ax.plot(steps, vals, fmt, color=col, lw=1.4, label=lbl, zorder=2)
        else:
            ax.plot(steps, vals, fmt, color=col, lw=1.8, ms=4.2, label=lbl, zorder=3)

    ax.axhline(1.0, color="#cbd5e1", lw=1.0, ls="--", zorder=1)
    ax.set_xlim(0.5, 24.6)
    ax.set_xticks([1, 4, 8, 12, 16, 20, 24])
    ax.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax.set_ylim(-0.06, 1.56)
    ax.set_xlabel(r"Lanczos step $j$")
    ax.set_ylabel(r"Sheet energy $\|v_{12}^T \Phi_j^{(b)}\|_2^2$")
    ax.set_title(r"(a) Birth cascade ($\lambda_{12}=100$, 24-step)")
    ax.grid(alpha=0.22, which="major")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, fontsize=9.4, ncol=3, loc="upper center",
               bbox_to_anchor=(0.50, 0.99), framealpha=0.96, columnspacing=0.60, handlelength=1.4, labelspacing=0.22)

    # Panel (b): Sharp r-sheet quantization (log-scale cliff at b = r + 1)
    ax = axes[0, 1]
    b24_clusters = {int(round(c["lambda"])): c for c in suite7["benchmark_24"]["clusters"]}
    rep_clusters = {int(round(c["lambda"])): c for c in suite7["repeated_s12_k40"]["clusters"]}
    str_clusters = suite7["strakos_N16_k128"]["clusters"]

    curves_b = [
        (b24_clusters[20], OI_GREEN, "-s", r"24s $\lambda=20$ ($1,2$)"),
        (b24_clusters[100], OI_ORANGE, "-^", r"24s $\lambda=100$ ($1,4$)"),
        (rep_clusters[50], OI_PURPLE, "-D", r"Rep. $\lambda=50$ ($2,5$)"),
        (str_clusters[0], OI_BLUE, "-o", r"Str. $\lambda=100$ ($1,17$)"),
    ]
    for rec, col, fmt, lbl in curves_b:
        en = np.maximum(np.array(rec["sheet_energies_first22"][:20]), 1e-16)
        bs = np.arange(1, len(en) + 1)
        ax.semilogy(bs, en, fmt, color=col, lw=1.8, ms=4.8, label=lbl, zorder=3)
    ax.axhline(1.0, color=OI_GRAY, lw=1.0, ls=":", zorder=1)
    ax.set_xlim(0.5, 20.5)
    ax.set_xticks([1, 4, 8, 12, 17, 20])
    ax.set_xticks([2, 5], minor=True)
    ax.set_ylim(2e-16, 12.0)
    ax.set_xlabel(r"Lifted sheet index $b$")
    ax.set_ylabel(r"Cluster sheet energy $\|\Psi_C^{(b)}\|_F^2$")
    ax.set_title(r"(b) $r$-sheet quantization (cliff at $b=r+1$)")
    ax.grid(alpha=0.22, which="major")
    ax.legend(fontsize=9.4, loc="center", bbox_to_anchor=(0.60, 0.43),
              framealpha=0.96, handlelength=1.5, labelspacing=0.25)

    # Panel (c): Sheet interference & universal sum ||x_l||^2 = r on Strakos r = 17
    ax = axes[1, 0]
    c17 = str_clusters[0]
    gn17 = np.array(c17["ghost_norms"])
    r17 = len(gn17)
    idx17 = np.arange(1, r17 + 1)
    bar_cols = [OI_VERMILION if v < 0.25 else (OI_BLUE if v >= 1.0 else OI_SKY) for v in gn17]
    ax.bar(idx17, gn17, color=bar_cols, edgecolor=OI_BLACK, lw=0.6, width=0.72, zorder=3)
    ax.axhline(1.0, color=OI_GREEN, lw=1.6, ls="--", zorder=4,
               label=r"Max-norm floor $\approx 1$")
    ax.axhline(np.sqrt(r17), color=OI_PURPLE, lw=1.7, ls="-.", zorder=4,
               label=rf"$\sigma_1={c17['sigma_leading'][0]:.2f}\approx\sqrt{{17}}$")
    min_i = int(np.argmin(gn17))
    ax.annotate(f"Near-dark\n{gn17[min_i]:.4f}", xy=(min_i + 1, gn17[min_i] + 0.06),
                xytext=(min_i + 2.5, 1.25), ha="center", va="bottom", fontsize=9.5, color=OI_VERMILION,
                fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OI_VERMILION, lw=1.2))
    def _sci1(val):
        m_s, e_s = f"{val:.1e}".split("e")
        return rf"{m_s}\!\times\!10^{{{int(e_s)}}}"
    ax.text(
        0.03, 0.65,
        rf"$\sum\|x_\ell\|_2^2={c17['sum_norm_sq']:.5f}$" + "\n"
        + rf"$\delta_W={_sci1(c17['W_C_orth_err'])}$" + "\n"
        + rf"$\sigma_2={_sci1(c17['sigma_next'])}$",
        transform=ax.transAxes, ha="left", va="top", fontsize=9.0,
        bbox=dict(boxstyle="round,pad=0.22", fc="#f8fafc", ec="#cbd5e1"),
    )
    ax.set_xlim(0.3, r17 + 0.7)
    ax.set_xticks(range(1, r17 + 1, 2))
    ax.set_ylim(0, 6.15)
    ax.set_yticks([0, 1, 2, 3, 4, 5])
    ax.set_xlabel(r"Ghost index $\ell$ ($\lambda_{16}=100$, $r=17$)")
    ax.set_ylabel(r"Ghost norm $\|x_\ell\|_2$")
    ax.set_title(r"(c) Sheet interference (Strakoš $k=128$)")
    ax.grid(alpha=0.22, which="major", axis="y")
    ax.legend(fontsize=8.9, loc="upper center", ncol=2, bbox_to_anchor=(0.50, 0.99),
              framealpha=0.96, columnspacing=0.8, handlelength=1.4, labelspacing=0.24)

    # Panel (d): Bright SVD extraction vs. individual ghost angles & Corollary 5.4 bounds
    ax = axes[1, 1]
    panel_d_clusters = [
        ("24s\n$20$", b24_clusters[20]),
        ("24s\n$35$", b24_clusters[35]),
        ("24s\n$100$", b24_clusters[100]),
        ("Rep\n$100$", rep_clusters[100]),
        ("Rep\n$50^*$", rep_clusters[50]),
        ("Str\n$55.5$", str_clusters[2]),
        ("Str\n$100$", str_clusters[0]),
    ]
    xs = np.arange(len(panel_d_clusters))
    for i, (_, rec) in enumerate(panel_d_clusters):
        sins = np.array(rec["indiv_sins"])
        jitter = np.linspace(-0.18, 0.18, len(sins)) if len(sins) > 1 else np.array([0.0])
        ax.semilogy(i + jitter, np.maximum(sins, 1e-10), "o", color="#9ca3af", ms=4.6, alpha=0.90,
                    label=r"Ghosts $\sin\angle(x_\ell,\mathcal{V}_i)$" if i == 0 else None, zorder=2)
        ax.plot([i, i], [rec["sin_U_mi"], rec["sin_U_mi_lifted_bnd"]], color="#cbd5e1", lw=1.2, zorder=1)
        ax.semilogy(i, max(rec["sin_U_mi"], 1e-10), "*", color=OI_BLUE, ms=10.5,
                    label=r"Bright $\|(I-\Pi_i)U_{m_i}\|_2$" if i == 0 else None, zorder=5)
        ax.semilogy(i, rec["sin_U_mi_direct_bnd"], "^", color=OI_VERMILION, ms=6.2, mfc="none", mew=1.4,
                    label=r"Cor. 5.4 direct" if i == 0 else None, zorder=4)
        ax.semilogy(i, rec["sin_U_mi_lifted_bnd"], "D", color=OI_GREEN, ms=5.6, mfc="none", mew=1.3,
                    label=r"Cor. 5.4 lifted" if i == 0 else None, zorder=3)
    ax.set_xticks(xs)
    ax.set_xticklabels([lbl for lbl, _ in panel_d_clusters], fontsize=9.2)
    ax.set_xlim(-0.55, len(panel_d_clusters) - 0.45)
    ax.set_ylim(5e-9, 0.75)
    ax.set_ylabel(r"Eigenspace error")
    ax.set_title(r"(d) Bright SVD vs. ghosts & Cor. 5.4")
    ax.grid(alpha=0.22, which="major", axis="y")
    ax.legend(fontsize=9.1, loc="upper left", ncol=2, framealpha=0.95, columnspacing=0.55, handlelength=1.3, labelspacing=0.24)

    fig.tight_layout(w_pad=1.3, h_pad=1.4)
    fig.savefig(out_dir / "ghost_sheet_structure.pdf", bbox_inches="tight")
    plt.close(fig)


def main():
    if "--replot-only" in sys.argv:
        saved = json.loads((OUT_DIR / "backward_error_verification.json").read_text(encoding="utf-8"))
        plot_figure3_horizon_and_spectra(saved["suite6_challenging_and_horizon"], OUT_DIR)
        plot_figure4_ghost_sheets(saved["suite7_ghost_structure"], OUT_DIR)
        print("Replotted both pure-vector manuscript figures from saved JSON!")
        return
    if "--suite8-only" in sys.argv:
        t8 = time.perf_counter()
        saved = json.loads((OUT_DIR / "backward_error_verification.json").read_text(encoding="utf-8"))
        saved["suite8_block_lanczos"] = run_suite8_block_lanczos()
        (OUT_DIR / "backward_error_verification.json").write_text(
            json.dumps(saved, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"Suite 8 (block Lanczos) passed and saved to JSON in {time.perf_counter() - t8:.2f}s!")
        return
    if "--refresh-fast-json" in sys.argv:
        t_rf = time.perf_counter()
        saved = json.loads((OUT_DIR / "backward_error_verification.json").read_text(encoding="utf-8"))
        # Verify all 36 rescaled Suite 2 arrays against unit-scale files
        for fam in ["diagonal", "hadamard"]:
            for n_val in [8, 16, 32]:
                for p_bits in [11, 24, 53]:
                    base = np.load(_data_path("comparison_data", f"{fam}_n{n_val}_p{p_bits}_e0.npz"))
                    for exp_a in [-20, 20]:
                        sc = float(2.0**exp_a)
                        sd = np.load(_data_path("comparison_data", f"{fam}_n{n_val}_p{p_bits}_e{exp_a}.npz"))
                        assert np.array_equal(sd["A"].astype(np.float64) / sc, base["A"].astype(np.float64))
                        assert np.array_equal(sd["eigenvalues"].astype(np.float64) / sc, base["eigenvalues"].astype(np.float64))
                        assert np.array_equal(sd["raw"].astype(np.float64), base["raw"].astype(np.float64))
                        assert np.array_equal(sd["alpha"].astype(np.float64) / sc, base["alpha"].astype(np.float64))
                        assert np.array_equal(sd["beta"].astype(np.float64) / sc, base["beta"].astype(np.float64))
        for row in saved["suite2_full_54_sweep"].get("rows_a1", []):
            row["cert_frob_inherited_from_archive"] = row.get("cert_frob_radius") is not None
        s1 = run_suite1_benchmark()
        s4 = run_suite4_ghost_vs_doublet()
        s5 = run_suite5_large_sparse()
        s6 = run_suite6_challenging_and_horizon()
        s7 = run_suite7_ghost_structure(s1, s6)
        s8 = run_suite8_block_lanczos()
        saved["suite1_benchmark"] = {k: v for k, v in s1.items() if k != "_arrays"}
        saved["suite4_ghost_vs_doublet"] = s4
        saved["suite5_large_sparse_matrix_free"] = s5
        saved["suite6_challenging_and_horizon"] = {k: v for k, v in s6.items() if k != "_arrays"}
        saved["suite7_ghost_structure"] = s7
        saved["suite8_block_lanczos"] = s8
        saved["last_partial_refresh"] = {
            "operation": "refresh-fast-json",
            "refreshed_suites": [
                "suite1_benchmark",
                "suite4_ghost_vs_doublet",
                "suite5_large_sparse_matrix_free",
                "suite6_challenging_and_horizon",
                "suite7_ghost_structure",
                "suite8_block_lanczos",
            ],
            "inherited_from_full_run": [
                "suite2_full_54_sweep",
                "suite3_100digit_balanced_operators",
            ],
            "environment": {
                "python": platform.python_version(),
                "numpy": np.__version__,
                "scipy": scipy.__version__,
                "mpmath": mp.__version__,
                "matplotlib": matplotlib.__version__,
            },
            "elapsed_seconds": round(time.perf_counter() - t_rf, 2),
        }
        (OUT_DIR / "backward_error_verification.json").write_text(
            json.dumps(saved, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        plot_figure3_horizon_and_spectra(s6, OUT_DIR)
        plot_figure4_ghost_sheets(s7, OUT_DIR)
        print(f"Refreshed fast suites, rescaled Suite 2 checks, JSON, and Figures 1-2 in {time.perf_counter() - t_rf:.2f}s!")
        return
    if "--fast" in sys.argv:
        t_fast = time.perf_counter()
        print("[1/6] Running Suite 1 (24-step benchmark, two-sided bounds, Delta_0, continuous spec)...", flush=True)
        s1 = run_suite1_benchmark()
        print("[2/6] Running Suite 4 (ghost deduplication vs. closely spaced doublet)...", flush=True)
        s4 = run_suite4_ghost_vs_doublet()
        print("[3/6] Running Suite 5 (large-N=2000 sparse reduced k x k Gram benchmark)...", flush=True)
        s5 = run_suite5_large_sparse()
        print("[4/6] Running Suite 6 (challenging spectra, repeated eigs P_min, horizon growth)...", flush=True)
        s6 = run_suite6_challenging_and_horizon()
        print("[5/6] Running Suite 7 (ghost cluster rank collapse, bright/dark, sheet quantization)...", flush=True)
        s7 = run_suite7_ghost_structure(s1, s6)
        print("[6/6] Running Suite 8 (binary32 block Lanczos p=2, balanced multi-sheet saturation)...", flush=True)
        s8 = run_suite8_block_lanczos()
        _ = (s4, s5, s7, s8)
        print(f"FAST VERIFICATION PASSED (Suites 1, 4, 5, 6, 7, 8) in {time.perf_counter() - t_fast:.2f}s!")
        return
    t_all = time.perf_counter()
    print("[1/8] Running Suite 1 (24-step benchmark, two-sided bounds, Delta_0, hierarchy)...", flush=True)
    s1 = run_suite1_benchmark()
    print("[2/8] Running Suite 2 (18-config / 54-trajectory multi-precision sweep + Delta_0)...", flush=True)
    s2 = run_suite2_full_54_sweep()
    print("[3/8] Running Suite 3 (100-digit independent Lanczos on A_b and A_raw,b)...", flush=True)
    s3 = run_suite3_100digit_balanced()
    print("[4/8] Running Suite 4 (ghost deduplication vs. closely spaced doublet)...", flush=True)
    s4 = run_suite4_ghost_vs_doublet()
    print("[5/8] Running Suite 5 (large-N=2000 sparse reduced k x k Gram benchmark)...", flush=True)
    s5 = run_suite5_large_sparse()
    print("[6/8] Running Suite 6 (challenging spectra, repeated eigs P_min, horizon growth)...", flush=True)
    s6 = run_suite6_challenging_and_horizon()
    print("[7/8] Running Suite 7 (ghost cluster rank collapse, bright/dark, sheet quantization)...", flush=True)
    s7 = run_suite7_ghost_structure(s1, s6)
    print("[8/8] Running Suite 8 (binary32 block Lanczos p=2, balanced multi-sheet saturation)...", flush=True)
    s8 = run_suite8_block_lanczos()

    s1_clean = {k: v for k, v in s1.items() if k != "_arrays"}
    s6_clean = {k: v for k, v in s6.items() if k != "_arrays"}
    summary = {
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "mpmath": mp.__version__,
            "matplotlib": matplotlib.__version__,
        },
        "suite1_benchmark": s1_clean,
        "suite2_full_54_sweep": s2,
        "suite3_100digit_balanced_operators": s3,
        "suite4_ghost_vs_doublet": s4,
        "suite5_large_sparse_matrix_free": s5,
        "suite6_challenging_and_horizon": s6_clean,
        "suite7_ghost_structure": s7,
        "suite8_block_lanczos": s8,
        "elapsed_total_seconds": round(time.perf_counter() - t_all, 2),
    }
    (OUT_DIR / "backward_error_verification.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print("Generating pure-vector manuscript figures (Figures 1 and 2)...", flush=True)
    plot_figure3_horizon_and_spectra(s6, OUT_DIR)
    plot_figure4_ghost_sheets(s7, OUT_DIR)
    print(f"ALL 8 SUITES PASSED AND 2 VECTOR MANUSCRIPT FIGURES GENERATED in {round(time.perf_counter() - t_all, 2)}s!")


if __name__ == "__main__":
    main()
