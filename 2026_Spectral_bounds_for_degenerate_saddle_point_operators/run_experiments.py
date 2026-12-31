"""Reproducible numerical experiments and publication plots for:
Sharp two-sided spectral bounds for degenerate saddle point problems
(Andrew V. Knyazev, 2026).

Generates (into --outdir, default ./generated_figures; pass --overwrite to
replace the checked-in figures in the paper root):
  - fig_neg_threshold.pdf  : Dual negative-side threshold bound d_-(1, nu_1)
                             under growing ||A|| (Section 5, archived plot)
  - fig_mixed_darcy.pdf    : 2D RT0-P0 high-contrast singular mixed Darcy FEM
                             (contrast sweep + LOBPCG inexact-subspace
                             computed bounds, Section 8, Figure 1)
  - fig_rst_comparison.pdf : Normalized RST/KSZ/HM comparison with sharp 4/5
                             tangency at (5/12, 1/2) (Appendix A, archived plot)
  - Prints floating-point diagnostics (including combined spectral caps,
    negative-side Darcy diagnostics, and matrix-vector / timing comparisons)
    matching Sections 4 and 8.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import pathlib
import time
import warnings

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq
from scipy.sparse.linalg import LinearOperator, lobpcg

ROOT = pathlib.Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Core spectral-bound evaluators
# ---------------------------------------------------------------------------

def cubic_root(t: float, c: float, b: float) -> float:
    """First positive root of s^3 - t s^2 - b^2 s + b^2 c = 0 in (0, min(t, b)]."""
    if c <= 0.0 or t <= 0.0 or b <= 0.0:
        return 0.0
    hi = min(t, b)

    def p(s: float) -> float:
        return ((s - t) * s - b * b) * s + b * b * c

    if p(hi) >= 0.0:
        return hi
    return float(brentq(p, 0.0, hi, xtol=math.ulp(0.0), rtol=1e-14))


def gs_cubic_root(norm_a: float, alpha: float, b: float) -> float:
    """Gould-Simoncini (2009, Prop. 2.2) positive root for singular A >= 0."""
    if alpha <= 0.0 or b <= 0.0:
        return 0.0

    def g(s: float) -> float:
        return ((s - alpha) * s - (b * b + norm_a * norm_a)) * s + b * b * alpha

    hi = min(alpha, b)
    if g(hi) >= 0.0:
        return hi
    return float(brentq(g, 0.0, hi, xtol=math.ulp(0.0), rtol=1e-14))


def hm_quartic_root(t: float, c: float, b: float) -> float:
    """Herzog-Mach (2013/2016, Thm. 3.4 & Rem. 3.5(1)) quartic root in (0, min(c, b))."""
    if c <= 0.0 or t <= 0.0 or b <= 0.0:
        return 0.0

    def q(s: float) -> float:
        return t * t * s * s + 2.0 * s**3 * (c - s) + (s * s - b * b) * (c - s) ** 2

    hi = min(c, b)
    return float(brentq(q, 0.0, hi, xtol=math.ulp(0.0), rtol=1e-14))


def multi_threshold_root(ts: list[float], kappas: list[float], b: float) -> float:
    """Sharp k-threshold positive endpoint ell_{t_1,...,t_k} via cancellation-free root."""
    if not math.isfinite(b) or b <= 0.0:
        raise ValueError(f"Constraint gap b must be finite and positive, got {b}")
    if len(ts) == 0 or len(ts) != len(kappas):
        raise ValueError("ts and kappas must be nonempty sequences of equal length")
    for idx, (tv, kv) in enumerate(zip(ts, kappas)):
        if not (math.isfinite(tv) and math.isfinite(kv)):
            raise ValueError("Thresholds and projection bounds must be finite")
        if tv <= 0.0:
            raise ValueError(f"Threshold t[{idx}] must be positive, got {tv}")
        if idx > 0 and tv <= ts[idx - 1]:
            raise ValueError(f"Thresholds must strictly increase: {ts[idx - 1]} >= {tv}")
        if kv < 0.0 or kv > 1.0:
            raise ValueError(f"Projection bound kappa[{idx}] must lie in [0, 1], got {kv}")
        if idx > 0 and kv > kappas[idx - 1] + 1e-12:
            raise ValueError(f"Projection bounds must be nonincreasing: {kappas[idx - 1]} < {kv}")

    ts_full = [0.0] + list(ts)
    ks_full = [1.0] + list(kappas) + [0.0]
    ws = [max(0.0, ks_full[j] ** 2 - ks_full[j + 1] ** 2) for j in range(len(ts_full))]
    if abs(sum(ws) - 1.0) > 1e-9:
        raise ValueError(f"Atomic weights must sum to 1, got {sum(ws)}")
    if sum(w * t for w, t in zip(ws, ts_full)) <= 0.0:
        return 0.0

    def g(s: float) -> float:
        return sum(
            w * (s - t) / (b * b + s * t - s * s)
            for w, t in zip(ws, ts_full)
            if w > 0.0
        )

    if ws[0] == 0.0:
        return b if g(b) <= 0.0 else float(brentq(g, 0.0, b, xtol=math.ulp(0.0), rtol=1e-14))

    hi = b * (1.0 - 1e-14)
    for _ in range(80):
        if g(hi) > 0.0:
            break
        nxt = 0.5 * (hi + b)
        if nxt == hi or nxt >= b:
            return hi
        hi = nxt
    else:
        return hi
    return float(brentq(g, 0.0, hi, xtol=math.ulp(0.0), rtol=1e-14))


def combined_cap_root(ts: list[float] | np.ndarray, alphas: list[float] | np.ndarray, b: float) -> float:
    """Sharp positive endpoint combining exact cap coercivities a_j = alpha_{t_j}.

    Uses the polygonal interpolant of t |-> alpha_t with nonincreasing slopes
    q_j = (a_j - a_{j-1}) / (t_j - t_{j-1}) and the exact scalar test
    sum_j q_j (phi_s(t_j) - phi_s(t_{j-1})) > s.
    """
    if not math.isfinite(b) or b <= 0.0:
        raise ValueError(f"Constraint gap b must be finite and positive, got {b}")
    t_arr = np.asarray(ts, dtype=float)
    a_arr = np.asarray(alphas, dtype=float)
    if t_arr.ndim != 1 or t_arr.size == 0 or t_arr.shape != a_arr.shape:
        raise ValueError("ts and alphas must be nonempty 1D arrays of equal length")
    if not (np.all(np.isfinite(t_arr)) and np.all(np.isfinite(a_arr))):
        raise ValueError("ts and alphas must be finite")
    if t_arr[0] <= 0.0 or np.any(np.diff(t_arr) <= 0.0):
        raise ValueError("Cap levels ts must be strictly positive and strictly increasing")
    if a_arr[-1] <= 0.0:
        return 0.0

    t_ext = np.concatenate(([0.0], t_arr))
    a_ext = np.concatenate(([0.0], a_arr))
    slopes = np.diff(a_ext) / np.diff(t_ext)
    if slopes[0] > 1.0 + 1e-8 or slopes[-1] < -1e-8:
        raise ValueError(f"Cap slopes out of [0, 1] range: [{slopes[-1]}, {slopes[0]}]")
    if slopes.size > 1 and np.max(np.diff(slopes)) > 1e-7:
        raise ValueError(f"Cap samples violate concavity (max slope jump {np.max(np.diff(slopes)):.3e})")
    slopes = np.clip(slopes, 0.0, 1.0)
    # Enforce exact nonincreasing monotonicity within floating-point noise
    for j in range(slopes.size - 2, -1, -1):
        if slopes[j] < slopes[j + 1]:
            slopes[j] = slopes[j + 1]
    kappas = [math.sqrt(float(q)) for q in slopes]
    return multi_threshold_root(t_arr.tolist(), kappas, b)


def neg_classical(norm_a: float, b: float) -> float:
    """Classical Rusten-Winther / Bradley-Greif negative endpoint magnitude d_-."""
    if norm_a < 0.0 or b <= 0.0:
        raise ValueError(f"Invalid parameters: norm_a={norm_a}, b={b}")
    if norm_a == 0.0:
        return b
    return 2.0 * b * b / (math.sqrt(norm_a * norm_a + 4.0 * b * b) + norm_a)


def neg_threshold_root(t: float, norm_a: float, nu_t: float, b: float) -> float:
    """Sharp dual negative-side threshold endpoint d_-(t, nu_t)."""
    if not all(math.isfinite(x) for x in (t, norm_a, nu_t, b)):
        raise ValueError("Inputs to neg_threshold_root must be finite")
    if b <= 0.0 or t < 0.0 or norm_a < t or nu_t < 0.0 or nu_t > 1.0:
        raise ValueError(f"Invalid negative-threshold parameters: t={t}, norm_a={norm_a}, nu_t={nu_t}, b={b}")
    if t >= norm_a or nu_t <= 0.0:
        return neg_classical(norm_a, b)
    if nu_t >= 1.0:
        return neg_classical(t, b)

    # Exact analytic bracket: d_-(M, 0) < d_-(t, nu_t) < d_-(t, 1) holds at every scale b > 0.
    lo = neg_classical(norm_a, b)
    hi = neg_classical(t, b)

    def f(s: float) -> float:
        return s - b * b * (nu_t * nu_t / (t + s) + (1.0 - nu_t * nu_t) / (norm_a + s))

    if f(lo) >= 0.0:
        return lo
    if f(hi) <= 0.0:
        return hi
    xtol = max(1e-300, 1e-14 * lo)
    return float(brentq(f, lo, hi, xtol=xtol, rtol=1e-14))


def benchmark_L(A_red: np.ndarray, P_red: np.ndarray, b: float) -> float:
    """Extremal constraint benchmark L = max{s > 0 : s A + b^2 P - s^2 I >= 0}."""
    if not math.isfinite(b) or b <= 0.0:
        raise ValueError(f"Constraint gap b must be finite and positive, got {b}")

    def h(s: float) -> float:
        return float(la.eigvalsh(A_red + (b * b / s) * P_red)[0]) - s

    norm_a = float(la.eigvalsh(A_red)[-1])
    hi = max(b, norm_a, 1.0)
    for _ in range(80):
        if h(hi) <= 0.0:
            break
        hi *= 2.0
    else:
        raise RuntimeError("Failed to find upper bracket for benchmark_L")
    if h(hi) == 0.0:
        return hi

    lo = min(b, 0.5 * hi)
    for _ in range(120):
        if h(lo) > 0.0:
            break
        lo *= 0.5
        if lo == 0.0:
            return 0.0
    else:
        raise RuntimeError("Failed to find lower bracket for benchmark_L")
    return float(brentq(h, lo, hi, xtol=1e-12, rtol=1e-12))


def projection_infimum(subspace_basis: np.ndarray, target_basis: np.ndarray) -> float:
    """Computed inf_{||x||=1, x in span(target)} ||P_subspace x|| with dimension guard."""
    if subspace_basis.shape[1] < target_basis.shape[1] or target_basis.shape[1] == 0:
        return 0.0
    sv = la.svdvals(subspace_basis.T @ target_basis)
    return float(sv[-1])


# ---------------------------------------------------------------------------
# Experiment 1: 2D RT0-P0 Mixed Darcy FEM with singular & stiff inclusions
# ---------------------------------------------------------------------------

def build_inclusion_darcy(N: int, eps: float, J: float, return_factors: bool = False):
    """Assemble L2-orthonormalized 2D RT0-P0 mixed Darcy operator on (0,1)^2.

    Homogeneous flux boundary conditions (sigma . n = 0 on dOmega) leave the
    constant pressure mode in N(B*). Cell resistance eta(x) is evaluated at
    each cell midpoint (i+1/2, j+1/2)/N: eps on Omega_0 = [1/4, 1/2]^2 (at
    eps = 0, interior circulation loops form a nontrivial common primal kernel
    S = N(A) cap N(B) of exact dimension (N/4 - 1)^2), J on Omega_1 = [5/8, 7/8]^2,
    and 1 elsewhere.
    """
    h = 1.0 / N
    nx_e, ny_e = (N - 1) * N, N * (N - 1)
    n_u, n_p = nx_e + ny_e, N * N

    def x_idx(i: int, j: int) -> int:
        return i * N + j

    def y_idx(i: int, j: int) -> int:
        return nx_e + i * (N - 1) + j

    def p_idx(i: int, j: int) -> int:
        return i * N + j

    M_sig = np.zeros((n_u, n_u))
    A_mat = np.zeros((n_u, n_u))
    d, o = h * h / 3.0, h * h / 6.0

    for i in range(N):
        xc = (i + 0.5) * h
        for j in range(N):
            yc = (j + 0.5) * h
            if 0.25 <= xc <= 0.5 and 0.25 <= yc <= 0.5:
                c = eps
            elif 0.625 <= xc <= 0.875 and 0.625 <= yc <= 0.875:
                c = J
            else:
                c = 1.0

            lx = x_idx(i - 1, j) if i > 0 else None
            rx = x_idx(i, j) if i < N - 1 else None
            for e in (lx, rx):
                if e is not None:
                    M_sig[e, e] += d
                    A_mat[e, e] += c * d
            if lx is not None and rx is not None:
                M_sig[lx, rx] += o
                M_sig[rx, lx] += o
                A_mat[lx, rx] += c * o
                A_mat[rx, lx] += c * o

            by = y_idx(i, j - 1) if j > 0 else None
            ty = y_idx(i, j) if j < N - 1 else None
            for e in (by, ty):
                if e is not None:
                    M_sig[e, e] += d
                    A_mat[e, e] += c * d
            if by is not None and ty is not None:
                M_sig[by, ty] += o
                M_sig[ty, by] += o
                A_mat[by, ty] += c * o
                A_mat[ty, by] += c * o

    B_mat = np.zeros((n_p, n_u))
    for i in range(N):
        for j in range(N):
            pid = p_idx(i, j)
            if i > 0:
                B_mat[pid, x_idx(i - 1, j)] = +h
            if i < N - 1:
                B_mat[pid, x_idx(i, j)] = -h
            if j > 0:
                B_mat[pid, y_idx(i, j - 1)] = +h
            if j < N - 1:
                B_mat[pid, y_idx(i, j)] = -h

    evM, vecM = la.eigh(M_sig)
    Msqrt = (vecM * np.sqrt(evM)) @ vecM.T
    Minv = (vecM / np.sqrt(evM)) @ vecM.T
    A_hat = Minv @ A_mat @ Minv
    A_hat = 0.5 * (A_hat + A_hat.T)
    B_hat = (1.0 / h) * (B_mat @ Minv)
    if return_factors:
        return A_hat, B_hat, Msqrt
    return A_hat, B_hat


def build_darcy_circulation_basis(N: int, Msqrt: np.ndarray) -> np.ndarray:
    """Orthonormalized circulation basis of S = N(A_h) cap N(B_h) for eps = 0 on Omega_0 = [1/4, 1/2]^2.

    Every interior vertex of the k x k zero-resistance subgrid (k = N/4) carries one
    divergence-free 4-edge circulation loop, giving (k - 1)^2 linearly independent loops.
    """
    h = 1.0 / N
    nx_e = (N - 1) * N
    n_u = nx_e + N * (N - 1)
    band = [i for i in range(N) if 0.25 <= (i + 0.5) * h <= 0.5]
    if len(band) < 2:
        return np.zeros((n_u, 0))
    cols = []
    for a in band[:-1]:
        for b_idx in band[:-1]:
            w = np.zeros(n_u)
            # Counter-clockwise loop around interior vertex between cells (a,b),(a+1,b),(a,b+1),(a+1,b+1):
            w[a * N + b_idx] = +1.0          # bottom vertical edge (a,b) -> (a+1,b)
            w[nx_e + (a + 1) * (N - 1) + b_idx] = +1.0  # right horizontal edge (a+1,b) -> (a+1,b+1)
            w[a * N + (b_idx + 1)] = -1.0    # top vertical edge (a,b+1) -> (a+1,b+1)
            w[nx_e + a * (N - 1) + b_idx] = -1.0        # left horizontal edge (a,b) -> (a,b+1)
            cols.append(Msqrt @ w)
    S_raw = np.column_stack(cols)
    Q_S, _ = la.qr(S_raw, mode="economic")
    return Q_S


def darcy_cap_grid(mA: float, normA: float) -> np.ndarray:
    """Keep the geometric grid and omit anchors numerically coincident with its levels."""
    levels = np.unique(np.geomspace(mA, normA, 50))
    anchors = [
        t for t in (0.5, 0.75, 0.99, 1.0, 1.5, 2.0)
        if mA < t < normA and np.min(np.abs(levels - t)) > 1e-7 * t
    ]
    return np.sort(np.concatenate((levels, anchors)))


def analyze_darcy(N: int, eps: float, J: float, t_cut: float = 0.99, t_neg: float = 1.05) -> dict:
    A, B, Msqrt = build_inclusion_darcy(N, eps, J, return_factors=True)
    _, sB, Vt = la.svd(B, full_matrices=True)
    tol_B = 1e-10 * sB[0]
    rB = int(np.sum(sB > tol_B))
    if rB != B.shape[0] - 1:
        raise RuntimeError(f"Unexpected rank(B_h)={rB} on N={N} (expected {B.shape[0] - 1})")
    b = float(sB[rB - 1])
    VP, VN = Vt[:rB].T, Vt[rB:].T

    normA_est = float(la.eigvalsh(A)[-1])
    if eps == 0.0:
        S_bas = build_darcy_circulation_basis(N, Msqrt)
        dim_S = S_bas.shape[1]
        if dim_S > 0:
            res_A = float(la.norm(A @ S_bas, 2))
            res_B = float(la.norm(B @ S_bas, 2))
            if res_A > 1e-11 * max(1.0, normA_est) or res_B > 1e-11 * max(1.0, sB[0]):
                raise RuntimeError(f"Circulation basis residual too large: res_A={res_A}, res_B={res_B}")
            # Orthogonalize VN against S_bas to obtain an exact basis of N_0 = N \ominus S
            P_N_perp_S = VN - S_bas @ (S_bas.T @ VN)
            U_n0, s_n0, _ = la.svd(P_N_perp_S, full_matrices=False)
            VN0 = U_n0[:, s_n0 > 0.5]
            if VN0.shape[1] != VN.shape[1] - dim_S:
                raise RuntimeError("Failed to split N = S + N_0 cleanly")
        else:
            VN0 = VN
        alpha = float(la.eigvalsh(VN0.T @ A @ VN0)[0])
        if alpha <= 1e-8 * max(1.0, normA_est) and alpha <= 1e-6:
            raise RuntimeError(f"Unresolved coercivity separation on N_0: alpha={alpha}")
    else:
        alpha = float(la.eigvalsh(VN.T @ A @ VN)[0])
        if alpha <= 1e-10 * max(1.0, normA_est):
            raise RuntimeError(f"Unresolved positive-resistance modes on N: alpha={alpha}")
        dim_S = 0
        VN0 = VN

    # Reduce onto H0 = S^perp
    if dim_S > 0:
        Q_full, _ = la.qr(S_bas, mode="full")
        H0_bas = Q_full[:, dim_S:]
    else:
        H0_bas = np.eye(A.shape[0])
    A0 = H0_bas.T @ A @ H0_bas
    A0 = 0.5 * (A0 + A0.T)
    VN0_H0 = H0_bas.T @ VN0
    VP_H0 = H0_bas.T @ VP
    P_H0 = VP_H0 @ VP_H0.T

    lamA0, VA0 = la.eigh(A0)
    lamA0 = np.maximum(lamA0, 0.0)
    normA = float(lamA0[-1])
    tol_A = 1e-10 * max(1.0, normA)
    pos_mask = lamA0 > tol_A
    # Guard against ambiguous eigenvalues near tol_A
    if np.any((lamA0 > 0.01 * tol_A) & (lamA0 < 100.0 * tol_A)):
        raise RuntimeError(f"Ambiguous eigenvalue of A0 near scaled tolerance {tol_A:.2e}")
    mA = float(lamA0[pos_mask][0])
    D_bas = VA0[:, pos_mask]
    kappa = projection_infimum(D_bas, VN0_H0)
    kappa_t = projection_infimum(VA0[:, lamA0 >= t_cut], VN0_H0)

    # Negative-side dual low-projection infimum nu_t at t_neg (clipped to normA)
    t_neg_eff = min(t_neg, normA)
    G_bas = VA0[:, lamA0 <= t_neg_eff + 1e-12 * max(1.0, normA)]
    nu_t = projection_infimum(G_bas, VP_H0)
    if nu_t < 1e-12:
        nu_t = 0.0

    # True full saddle spectrum (both signs) using scaled nullity tolerance with gap check
    K = np.block([[A, B.T], [B, np.zeros((B.shape[0], B.shape[0]))]])
    eK = la.eigvalsh(K)
    tol_K = 1e-11 * max(1.0, float(np.max(np.abs(eK))))
    zero_mask = np.abs(eK) <= tol_K
    dim_kerK = int(np.sum(zero_mask))
    expected_kerK = dim_S + 1
    if dim_kerK != expected_kerK:
        # Check exact separation using expected nullity count
        idx_sort = np.argsort(np.abs(eK))
        max_zero = float(np.abs(eK[idx_sort[expected_kerK - 1]]))
        min_nz = float(np.abs(eK[idx_sort[expected_kerK]]))
        if min_nz <= 1e3 * max_zero:
            raise RuntimeError(
                f"Unresolved ker(K_h) separation at N={N}, J={J}: "
                f"max_zero={max_zero:.2e}, min_nz={min_nz:.2e}"
            )
        zero_mask = np.zeros_like(eK, dtype=bool)
        zero_mask[idx_sort[:expected_kerK]] = True
        dim_kerK = expected_kerK
    lam_pos = float(eK[(~zero_mask) & (eK > 0.0)][0])
    lam_neg = float(eK[(~zero_mask) & (eK < 0.0)][-1])

    # Positive bounds
    r_gs = gs_cubic_root(normA, alpha, b)
    r_ksz = cubic_root(normA, alpha, b)
    r_one = cubic_root(mA, mA * kappa * kappa, b)
    delta = 1.0 - math.sqrt(max(0.0, 1.0 - kappa * kappa))
    r_bg_kl = min(mA * delta, b * math.sqrt(delta))

    # Sampled spectral caps r_cap, combined-cap bound r_comb, and best Herzog-Mach over caps
    t_grid = darcy_cap_grid(mA, normA)
    r_cap = 0.0
    r_hm = 0.0
    alpha_grid = []
    X_proj = VA0.T @ VN0_H0
    for tc in t_grid:
        ac = float(la.eigvalsh(X_proj.T @ (np.minimum(lamA0, tc)[:, None] * X_proj))[0])
        alpha_grid.append(ac)
        r_cap = max(r_cap, cubic_root(float(tc), ac, b))
        r_hm = max(r_hm, hm_quartic_root(float(tc), ac, b))
    r_comb = combined_cap_root(t_grid, alpha_grid, b)

    ell2 = multi_threshold_root([mA, t_cut], [kappa, kappa_t], b)
    L_val = benchmark_L(A0, P_H0, b)

    # Negative bounds and full Moore-Penrose inverse norm estimates
    d_minus = neg_classical(normA, b)
    d_dual = neg_threshold_root(t_neg_eff, normA, nu_t, b)
    true_pinv = 1.0 / min(abs(lam_neg), lam_pos)
    cert_pinv = 1.0 / min(d_dual, ell2)

    return dict(
        N=N, n_u=A.shape[0], n_p=B.shape[0], dim_S=dim_S, dim_kerK=dim_kerK,
        J=J, eps=eps, b=b, mA=mA, normA=normA, alpha=alpha,
        kappa=kappa, kappa_t=kappa_t, t_neg=t_neg_eff, nu_t=nu_t,
        r_gs=r_gs, r_ksz=r_ksz, r_bg_kl=r_bg_kl, r_one=r_one,
        r_hm=r_hm, r_cap=r_cap, r_comb=r_comb, n_cap_grid=len(t_grid), ell2=ell2, L=L_val,
        lam_pos=lam_pos, lam_neg=lam_neg,
        d_minus=d_minus, d_dual=d_dual,
        true_pinv=true_pinv, cert_pinv=cert_pinv,
        A=A, B=B, A0=A0, VN0_H0=VN0_H0, P_H0=P_H0, lamA0=lamA0, VA0=VA0,
    )


def run_lobpcg_certification(data: dict, t_cut: float = 0.99, max_iters: list[int] | None = None) -> list[dict]:
    """Run diagonal-preconditioned SciPy LOBPCG on A0 to evaluate Prop. 6.1 bounds."""
    A0 = data["A0"]
    VN0_H0 = data["VN0_H0"]
    lamA0 = data["lamA0"]
    b = data["b"]
    mA = data["mA"]
    kappa = data["kappa"]

    k_low = int(np.sum(lamA0 < t_cut))
    rng = np.random.default_rng(2026)
    X0 = rng.standard_normal((A0.shape[0], k_low))
    M_prec = np.diag(1.0 / np.maximum(np.diag(A0), 0.1))

    if max_iters is None:
        max_iters = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36]

    records = []
    for it in max_iters:
        mv_count = [0]

        def matvec(x: np.ndarray) -> np.ndarray:
            mv_count[0] += 1 if x.ndim == 1 else x.shape[1]
            return A0 @ x

        A_op = LinearOperator(A0.shape, matvec=matvec, matmat=matvec, dtype=A0.dtype)
        t0 = time.perf_counter()
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            _, Vhat = lobpcg(A_op, X0.copy(), M=M_prec, largest=False, maxiter=it, tol=1e-14)
        Vhat, _ = la.qr(Vhat, mode="economic")
        AV = A0 @ Vhat
        mv_count[0] += Vhat.shape[1]
        H_ray = Vhat.T @ AV
        R = AV - Vhat @ H_ray
        res_norm = float(la.norm(R, 2))
        lam_max_hat = float(la.eigvalsh(H_ray)[-1])
        gap = t_cut - lam_max_hat
        e_dk = res_norm / gap if gap > 0.0 else 1.0
        q_val = float(la.svdvals(Vhat.T @ VN0_H0)[0])
        kt_cert = math.sqrt(max(0.0, 1.0 - min(1.0, q_val + e_dk) ** 2))
        ell1_cert = multi_threshold_root([t_cut], [kt_cert], b) if kt_cert > 0.0 else 0.0
        a1 = max(kappa, kt_cert)
        ell2_cert = (
            multi_threshold_root([mA, t_cut], [a1, kt_cert], b)
            if kt_cert > 0.0
            else multi_threshold_root([mA], [kappa], b)
        )
        elapsed_ms = (time.perf_counter() - t0) * 1e3
        records.append(dict(
            it=it, matvecs=mv_count[0], time_ms=elapsed_ms,
            warnings=len(caught),
            res=res_norm, gap=gap, e_dk=e_dk, q=q_val, kt_cert=kt_cert,
            ell1_cert=ell1_cert, ell2_cert=ell2_cert,
        ))
    return records


def measure_cost_comparison(data: dict, t_cut: float = 0.99) -> dict:
    """Measure matvecs and wall-clock times for iterative vs dense bounds."""
    A, B = data["A"], data["B"]
    A0, VN0_H0, P_H0 = data["A0"], data["VN0_H0"], data["P_H0"]
    b, mA, normA = data["b"], data["mA"], data["normA"]

    lob_16_32 = run_lobpcg_certification(data, t_cut=t_cut, max_iters=[16, 24, 32])

    t0 = time.perf_counter()
    lamA0, VA0 = la.eigh(A0)
    lamA0 = np.maximum(lamA0, 0.0)
    t_grid = darcy_cap_grid(mA, normA)
    r_cap = 0.0
    alpha_grid = []
    X_proj = VA0.T @ VN0_H0
    for tc in t_grid:
        ac = float(la.eigvalsh(X_proj.T @ (np.minimum(lamA0, tc)[:, None] * X_proj))[0])
        alpha_grid.append(ac)
        r_cap = max(r_cap, cubic_root(float(tc), ac, b))
    r_comb = combined_cap_root(t_grid, alpha_grid, b)
    cap_ms = (time.perf_counter() - t0) * 1e3

    t0 = time.perf_counter()
    L_val = benchmark_L(A0, P_H0, b)
    L_ms = (time.perf_counter() - t0) * 1e3

    K = np.block([[A, B.T], [B, np.zeros((B.shape[0], B.shape[0]))]])
    t0 = time.perf_counter()
    _ = la.eigvalsh(K)
    K_ms = (time.perf_counter() - t0) * 1e3

    return dict(
        N=data["N"],
        dim_H0=A0.shape[0],
        k_low=int(np.sum(data["lamA0"] < t_cut)),
        n_cap_grid=len(t_grid),
        lobpcg=lob_16_32,
        cap_ms=cap_ms,
        r_cap=r_cap,
        r_comb=r_comb,
        L_ms=L_ms,
        L=L_val,
        K_ms=K_ms,
        lam_pos=data["lam_pos"],
    )


# ---------------------------------------------------------------------------
# Plotting (WCAG >= 4.7:1 CVD-safe palette, main-text-sized fonts, pure vector)
# ---------------------------------------------------------------------------

def configure_matplotlib(single_panel: bool = False) -> None:
    if single_panel:
        plt.rcParams.update({
            "font.family": "serif",
            "font.size": 10.6,
            "axes.titlesize": 10.8,
            "axes.labelsize": 10.6,
            "xtick.labelsize": 9.8,
            "ytick.labelsize": 9.8,
            "legend.fontsize": 9.6,
            "axes.linewidth": 0.9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
            "svg.fonttype": "none",
            "mathtext.fontset": "cm",
        })
    else:
        plt.rcParams.update({
            "font.family": "serif",
            "font.size": 11.4,
            "axes.titlesize": 11.4,
            "axes.labelsize": 11.2,
            "xtick.labelsize": 10.4,
            "ytick.labelsize": 10.4,
            "legend.fontsize": 10.6,
            "axes.linewidth": 0.9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
            "svg.fonttype": "none",
            "mathtext.fontset": "cm",
        })


# CVD-safe palette: every color has >= 4.7:1 WCAG contrast on white
C_BLK = "#111827"  # 17.7:1
C_TEL = "#006D84"  #  6.0:1
C_GRN = "#007A59"  #  5.4:1
C_BLU = "#0072B2"  #  5.2:1
C_AMB = "#9A5B00"  #  5.4:1
C_VER = "#C84B00"  #  4.7:1
C_WNE = "#882255"  #  8.7:1


def make_figure_darcy(sweep: list[dict], lobpcg_rec: list[dict], base_1e4: dict, outdir: pathlib.Path) -> pathlib.Path:
    configure_matplotlib(single_panel=False)
    fig = plt.figure(figsize=(6.35, 3.85), constrained_layout=True)
    layout = fig.add_gridspec(2, 2, height_ratios=[0.85, 1.4])
    ax1 = fig.add_subplot(layout[1, 0])
    near = fig.add_subplot(layout[0, 0], sharex=ax1)
    ax2 = fig.add_subplot(layout[:, 1])

    # Use a separate vertical scale for the four near-edge curves.
    Js = [r["J"] for r in sweep]
    near.semilogx(Js, [r["lam_pos"] for r in sweep], color=C_BLK, ls="-", lw=1.5, marker="o", ms=4.0, label=r"$\lambda_{\min}^{+}(\mathcal{K}_h)$")
    near.semilogx(Js, [r["L"] for r in sweep], color=C_TEL, ls="--", lw=1.3, marker="s", mfc="white", mew=1.2, ms=4.6, markevery=(0, 2), label=r"Benchmark $L$")
    near.semilogx(Js, [r["r_comb"] for r in sweep], color=C_WNE, ls=":", lw=1.2, marker="+", mew=1.5, ms=6.0, markevery=(1, 2), label=r"Combined $\widehat{\ell}_{\mathrm{comb}}$")
    near.semilogx(Js, [r["r_cap"] for r in sweep], color=C_GRN, ls="-.", lw=1.5, marker="^", ms=4.0, label=r"Sampled $\widehat{r}_{\mathrm{cap}}$")
    near.set_title(r"(a) 2D $\mathrm{RT}_0$–$P_0$ Darcy ($N{=}12$, $\varepsilon{=}0$)")
    near.set_ylim(0.351, 0.363)
    near.set_yticks([0.352, 0.356, 0.360])
    near.tick_params(labelbottom=False)
    near.set_ylabel("Near edge")
    near.grid(True, which="major", ls=":", lw=0.7, color="#6B7280", alpha=0.55)

    ax1.semilogx(Js, [r["ell2"] for r in sweep], color=C_BLU, ls=(0, (6, 2)), lw=1.7, marker="D", mfc="white", mew=1.3, ms=4.4, label=r"Two-thresh. $\ell_{t}$")
    ax1.semilogx(Js, [r["r_one"] for r in sweep], color=C_AMB, ls=":", lw=2.0, marker="v", ms=4.8, label=r"One-angle $r$")
    ax1.semilogx(Js, [r["r_ksz"] for r in sweep], color=C_VER, ls="--", lw=1.8, marker="x", mew=1.5, ms=5.2, label=r"KSZ $r(\|A\|,\alpha)$")
    ax1.semilogx(Js, [r["r_gs"] for r in sweep], color=C_WNE, ls=(0, (3, 1, 1, 1, 1, 1)), lw=1.6, marker="*", ms=5.0, label="Gould–Simoncini")

    ax1.set_xlabel(r"Stiff inclusion contrast $J$")
    ax1.set_ylabel("Positive bound")
    ax1.set_ylim(-0.025, 0.40)
    ax1.set_xticks([1., 1e2, 1e4, 1e6])
    ax1.set_xlim(0.55, 1.85e6)
    ax1.grid(True, which="major", ls=":", lw=0.7, color="#6B7280", alpha=0.55)
    handles = near.get_lines() + ax1.get_lines()
    ax1.legend(handles, [h.get_label() for h in handles], loc="upper center", bbox_to_anchor=(0.48, -0.40), frameon=False, ncol=2,
               columnspacing=0.65, handlelength=1.9, handletextpad=0.45, labelspacing=0.30)

    # Panel (b): LOBPCG inexact-subspace computed estimates (portable mathtext, no \underline)
    its = [r["it"] for r in lobpcg_rec]
    ax2.axhline(base_1e4["lam_pos"], color=C_BLK, ls="-", lw=1.8, label=r"$\lambda_{\min}^{+}(\mathcal{K}_h)$")
    ax2.axhline(base_1e4["ell2"], color=C_BLU, ls="--", lw=1.7, label=r"Exact $\ell_t$")
    ax2.axhline(base_1e4["r_one"], color=C_AMB, ls=":", lw=2.0, label=r"One-angle $r$")
    ax2.axhline(base_1e4["r_ksz"], color=C_VER, ls="-.", lw=1.7, label=r"KSZ $r(\|A\|,\alpha)$")
    ax2.plot(its, [r["ell2_cert"] for r in lobpcg_rec], color=C_BLU, ls="-", lw=2.0, marker="o", ms=4.6, label=r"Est. $\ell_t(\kappa,a_t)$")
    ax2.plot(its, [r["ell1_cert"] for r in lobpcg_rec], color=C_GRN, ls="--", lw=1.9, marker="s", mfc="white", mew=1.3, ms=4.4, label=r"Est. $r(t,t a_t^2)$")

    ax2.set_xlabel("LOBPCG maxiter parameter")
    ax2.set_ylabel("Computed positive gap")
    ax2.set_title(r"(b) Inexact-subspace bounds ($J{=}10^4$)")
    ax2.set_xlim(1, 37)
    ax2.set_ylim(-0.015, 0.40)
    ax2.grid(True, which="major", ls=":", lw=0.7, color="#6B7280", alpha=0.55)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.48, -0.24), frameon=False, ncol=2,
               columnspacing=0.65, handlelength=1.9, handletextpad=0.45, labelspacing=0.30)

    out = outdir / "fig_mixed_darcy.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")
    return out


def make_figure_neg_threshold(outdir: pathlib.Path) -> pathlib.Path:
    configure_matplotlib(single_panel=True)
    fig, ax = plt.subplots(figsize=(4.65, 3.25), constrained_layout=True)

    Ms = np.geomspace(1.0, 1e6, 25)
    t_neg, b_neg = 1.0, 1.0
    nus = [
        (1.0, C_BLK, "-", "o", r"$\nu_1 = 1$ (decoupled)"),
        (0.7, C_BLU, "--", "s", r"$\nu_1 = 0.7$"),
        (0.4, C_GRN, "-.", "^", r"$\nu_1 = 0.4$"),
        (0.2, C_AMB, ":", "D", r"$\nu_1 = 0.2$"),
        (0.0, C_VER, (0, (5, 2, 1, 2)), "x", r"$\nu_1 = 0$ (classical $d_-$)"),
    ]
    mk = slice(0, None, 4)
    for nu, col, ls, mrk, lbl in nus:
        # At M = t the full low projection requires nu = 1 (Theorem 5.1).
        norms = Ms if nu == 1.0 else Ms[1:]
        vals = [neg_threshold_root(t_neg, float(M), nu, b_neg) for M in norms]
        mfc = "white" if mrk in ("s", "D") else col
        ax.loglog(norms, vals, color=col, ls=ls, lw=1.9, marker=mrk, mfc=mfc, mew=1.4, markevery=mk, ms=5.0, label=lbl)

    ax.set_xlabel(r"Leading operator norm $\|A\|$")
    ax.set_ylabel(r"Negative spectral gap $d_-(1,\nu_1)$")
    ax.set_title(r"Sharp dual negative threshold bound ($t{=}b{=}1$)")
    ax.set_xlim(0.8, 1.5e6)
    ax.set_ylim(5e-7, 1.3)
    ax.grid(True, which="major", ls=":", lw=0.7, color="#6B7280", alpha=0.55)
    ax.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#D1D5DB",
              framealpha=0.95, handlelength=2.2, labelspacing=0.30)

    out = outdir / "fig_neg_threshold.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")
    return out


def make_figure_rst(outdir: pathlib.Path) -> dict:
    configure_matplotlib(single_panel=True)
    fig, ax = plt.subplots(figsize=(4.65, 3.65), constrained_layout=True)

    zs = np.linspace(0.02, 0.98, 97)
    true_pos, ell_vals, lin_vals, rst_vals, ksz_vals, hm_vals = [], [], [], [], [], []
    m_val, t_val, b_val = 0.25, 1.0, 1.0
    for z in zs:
        def qz(s: float) -> float:
            return s**3 - 1.25 * s**2 - 0.75 * s + 0.25 + 0.75 * z
        true_pos.append(float(brentq(qz, 0.25, 1.0, xtol=1e-14)))
        ell_vals.append(multi_threshold_root([m_val, t_val], [1.0, math.sqrt(z)], b_val))
        lin_vals.append(m_val + 0.8 * z * (t_val - m_val))
        rst_vals.append(min(0.5, (m_val + 0.8 * z * t_val) / (1.0 + 0.8 * z)))
        alpha = m_val + z * (t_val - m_val)
        ksz_vals.append(cubic_root(1.0, alpha, 1.0))
        hm_vals.append(hm_quartic_root(1.0, alpha, 1.0))

    mk = slice(4, None, 12)
    ax.plot(zs, true_pos, color=C_BLK, ls="-", lw=2.1, label=r"Exact $\lambda_{\min}^{+}=\ell_1$")
    ax.plot(zs, lin_vals, color=C_BLU, ls="--", lw=1.9, marker="o", mfc="white", mew=1.3, markevery=mk, ms=4.8, label=r"Sharp $\frac{4}{5}$ bound")
    ax.plot(zs, rst_vals, color=C_VER, ls="-.", lw=1.9, marker="s", markevery=mk, ms=4.6, label="RST bound")
    ax.plot(zs, ksz_vals, color=C_GRN, ls=":", lw=2.0, marker="^", markevery=mk, ms=5.0, label=r"KSZ $r(\|A\|,\alpha)$")
    ax.plot(zs, hm_vals, color=C_WNE, ls=(0, (3, 1, 1, 1, 1, 1)), lw=1.8, marker="v", markevery=mk, ms=4.8, label="Herzog\u2013Mach")
    ax.plot([5.0 / 12.0], [0.5], color=C_BLK, marker="D", ms=5.8, zorder=6)
    ax.annotate(r"$(5/12,\,1/2)$", xy=(5.0 / 12.0, 0.5), xytext=(0.11, 0.69),
                fontsize=9.8, arrowprops=dict(arrowstyle="->", lw=1.0, color=C_BLK))

    ax.set_xlabel(r"Projection parameter $z = \kappa_1^2 = c_1^2$")
    ax.set_ylabel("Positive spectral lower bound")
    ax.set_title(r"Normalized family ($A=\mathrm{diag}(\frac{1}{4},1,1,1)$, $BB^*{=}I$)")
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.14, 0.98)
    ax.grid(True, which="major", ls=":", lw=0.7, color="#6B7280", alpha=0.55)
    ax.legend(loc="upper center", bbox_to_anchor=(0.48, -0.22), frameon=False, ncol=2,
              columnspacing=0.9, handlelength=2.1, labelspacing=0.28)

    out = outdir / "fig_rst_comparison.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")

    z0 = 0.5
    alpha0 = 0.25 + 0.5 * 0.75
    return dict(
        rst_z_half=dict(
            true=float(brentq(lambda s: s**3 - 1.25 * s**2 - 0.75 * s + 0.25 + 0.75 * z0, 0.25, 1.0)),
            ell=multi_threshold_root([0.25, 1.0], [1.0, math.sqrt(z0)], 1.0),
            lin=0.25 + 0.8 * z0 * 0.75,
            rst=min(0.5, (0.25 + 0.8 * z0) / (1.0 + 0.8 * z0)),
            ksz=cubic_root(1.0, alpha0, 1.0),
            hm=hm_quartic_root(1.0, alpha0, 1.0),
        )
    )


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Reproduce mixed Darcy experiments and plots.")
    parser.add_argument(
        "--outdir",
        type=pathlib.Path,
        default=ROOT / "generated_figures",
        help="Directory for generated PDF figures (default: ./generated_figures).",
    )
    parser.add_argument(
        "--overwrite",
        action="store_true",
        help="Write regenerated PDF figures directly into the repository root (overwriting checked-in plots).",
    )
    args = parser.parse_args(argv)
    outdir = ROOT if args.overwrite else args.outdir
    outdir.mkdir(parents=True, exist_ok=True)

    print(
        f"Environment: NumPy {np.__version__}, SciPy {__import__('scipy').__version__}, "
        f"Matplotlib {matplotlib.__version__}, OPENBLAS_NUM_THREADS={os.environ.get('OPENBLAS_NUM_THREADS', 'default')}"
    )
    print("=== 1. Mesh refinement table for 2D RT0-P0 singular mixed Darcy (eps=0, J=1e4) ===")
    mesh_rows = []
    for N in [8, 12, 16]:
        d = analyze_darcy(N, eps=0.0, J=1e4)
        mesh_rows.append({k: v for k, v in d.items() if not isinstance(v, np.ndarray)})
        print(
            f"  N={N:2d} ({d['n_u']:3d}+{d['n_p']:3d}) dimS={d['dim_S']:2d} dimKerK={d['dim_kerK']:2d} | "
            f"b={d['b']:.4f} m={d['mA']:.4f} kap={d['kappa']:.4f} kap_t={d['kappa_t']:.4f} | "
            f"GS={d['r_gs']:.5g} KSZ={d['r_ksz']:.4f} BG/KL={d['r_bg_kl']:.4f} 1ang={d['r_one']:.4f} "
            f"HM={d['r_hm']:.4f} cap={d['r_cap']:.6f} comb={d['r_comb']:.6f} ell2={d['ell2']:.6f} "
            f"L={d['L']:.6f} TRUE+={d['lam_pos']:.6f}"
        )

    print("\n=== 2. Contrast sweep (N=12, eps=0, J in [1, 1e6]) ===")
    Js = [1.0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6]
    sweep = []
    base_1e4 = None
    for J in Js:
        d = analyze_darcy(12, eps=0.0, J=J)
        if J == 1e4:
            base_1e4 = d
        sweep.append({k: v for k, v in d.items() if not isinstance(v, np.ndarray)})
        print(
            f"  J={J:<7g} caps={d['n_cap_grid']} | GS={d['r_gs']:.5g} KSZ={d['r_ksz']:.4f} 1ang={d['r_one']:.4f} "
            f"cap={d['r_cap']:.4f} comb={d['r_comb']:.4f} ell2={d['ell2']:.4f} L={d['L']:.4f} TRUE+={d['lam_pos']:.4f}"
        )

    print("\n=== 3. Negative-side Darcy diagnostics (N=12, eps=0, t_neg=min(1.05, ||A_h||)) ===")
    for r in sweep:
        if r["J"] in (1.0, 1e2, 1e4, 1e6):
            print(
                f"  J={r['J']:<7g} | |lam_neg|={abs(r['lam_neg']):.4g} d_-={r['d_minus']:.4g} "
                f"t_neg={r['t_neg']:.2f} nu_t={r['nu_t']:.3f} d_dual={r['d_dual']:.4g} | "
                f"true||K^+||={r['true_pinv']:.4g} est||K^+||={r['cert_pinv']:.4g}"
            )

    print("\n=== 4. LOBPCG inexact-subspace computed estimates (N=12, eps=0, J=1e4) ===")
    lobpcg_rec = run_lobpcg_certification(base_1e4)
    for r in lobpcg_rec:
        print(
            f"  maxiter={r['it']:2d} mv={r['matvecs']:4d} ms={r['time_ms']:5.1f} warn={r['warnings']} res={r['res']:.2e} "
            f"gap={r['gap']:.5g} e={r['e_dk']:.4f}{' (fallback)' if r['gap'] <= 0.0 else ''} q={r['q']:.4f} a_t={r['kt_cert']:.4f} "
            f"ell1={r['ell1_cert']:.4f} ell2={r['ell2_cert']:.4f}"
        )

    print("\n=== 5. Cost comparison (N=12, eps=0, J=1e4) ===")
    t_setup0 = time.perf_counter()
    _A_s, _B_s, _Msqrt = build_inclusion_darcy(12, 0.0, 1e4, return_factors=True)
    _S = build_darcy_circulation_basis(12, _Msqrt)
    _Q, _ = la.qr(_S, mode="full")
    _H0 = _Q[:, _S.shape[1]:]
    _ = _H0.T @ _A_s @ _H0
    setup_ms = (time.perf_counter() - t_setup0) * 1e3
    cost12 = measure_cost_comparison(base_1e4)
    print(f"  dim(H0)={cost12['dim_H0']}, k_low={cost12['k_low']}, cap_grid={cost12['n_cap_grid']}, dense_setup={setup_ms:.1f} ms")
    for r in cost12["lobpcg"]:
        print(
            f"  LOBPCG maxiter={r['it']:2d} (post-reduction): matvecs={r['matvecs']:4d}, time={r['time_ms']:5.1f} ms | "
            f"1-cut={r['ell1_cert']:.4f}, 2-thresh={r['ell2_cert']:.4f}"
        )
    print(
        f"  Sampled cap search (dense eigh(A0) + {cost12['n_cap_grid']} eigh on N0): {cost12['cap_ms']:5.1f} ms -> "
        f"r_cap_hat={cost12['r_cap']:.6f}, r_comb={cost12['r_comb']:.6f}"
    )
    print(f"  Benchmark L (Brent's method on H0): {cost12['L_ms']:5.1f} ms -> L={cost12['L']:.6f}")
    print(f"  Dense full K eigensolve: {cost12['K_ms']:5.1f} ms -> lam+={cost12['lam_pos']:.6f}")

    make_figure_neg_threshold(outdir)
    make_figure_darcy(sweep, lobpcg_rec, base_1e4, outdir)
    comp = make_figure_rst(outdir)
    print("\n=== 6. Normalized RST z=1/2 comparison ===")
    print(json.dumps(comp["rst_z_half"], indent=2))


if __name__ == "__main__":
    main()
