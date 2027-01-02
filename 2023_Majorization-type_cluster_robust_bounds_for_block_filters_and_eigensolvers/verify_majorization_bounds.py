#!/usr/bin/env python3
"""Numerical and exact-witness verification suite for:

M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
"Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers,"
SIAM Journal on Matrix Analysis and Applications (SIMAX), Vol. 44, No. 4,
pp. 1852-1878, 2023, https://epubs.siam.org/doi/10.1137/23M1551729
(doi:10.1137/23M1551729; preprint arXiv:2201.04517).

Independently checks every theorem, lemma, remark, sharpness witness,
and numerical example (Examples 1 & 2, Theorems 3.5 & 3.8, Lemma 4.1,
Theorem 4.2 vs. Li-Zhang (4.6)-(4.7), and Subsection 4.2 shift-and-invert).
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from typing import Dict, Any

import numpy as np
import scipy.linalg as la


def orth_basis(M: np.ndarray) -> np.ndarray:
    """Return an orthonormal basis for the column space of a full-column-rank matrix."""
    Q, _ = np.linalg.qr(M, mode="reduced")
    return Q


def subspace_angles_complex(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Compute principal angles (in radians, descending order) between span(A) and span(B).

    Uses the cosine/sine hybrid algorithm (matching `subspacea.m`) to preserve full
    double-precision accuracy for both small and large principal angles on complex matrices.
    """
    Q1 = orth_basis(A)
    Q2 = orth_basis(B)
    if Q1.shape[1] < Q2.shape[1]:
        Q1, Q2 = Q2, Q1
    s = np.linalg.svd(Q1.conj().T @ Q2, compute_uv=False)
    s = np.clip(np.real(s), 0.0, 1.0)
    theta = np.arccos(s)
    small = s > (1.0 / math.sqrt(2.0))
    if np.any(small):
        proj = Q2 - Q1 @ (Q1.conj().T @ Q2)
        s_sin = np.sort(np.clip(np.real(np.linalg.svd(proj, compute_uv=False)), 0.0, 1.0))
        k = int(np.sum(small))
        # `s` is descending so the first `k` entries correspond to the `k` smallest angles.
        theta[:k] = np.arcsin(s_sin[:k])
    return np.sort(theta)[::-1]


def tan_angles(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Return descending tuple of tangents of principal angles between span(A) and span(B)."""
    return np.tan(subspace_angles_complex(A, B))


def weak_majorizes(a: np.ndarray, b: np.ndarray, rtol: float = 1e-10, atol: float = 1e-12) -> tuple[bool, float]:
    """Check weak additive majorization a <_w b, returning (passed, max_excess)."""
    sa = np.cumsum(np.sort(np.asarray(a, dtype=float))[::-1])
    sb = np.cumsum(np.sort(np.asarray(b, dtype=float))[::-1])
    scale = np.maximum(1.0, np.maximum(np.abs(sa), np.abs(sb)))
    excess = sa - sb
    ok = bool(np.all(excess <= atol + rtol * scale))
    return ok, float(np.max(excess / scale))


def cheb_T(deg: int, x: float) -> float:
    """Evaluate Chebyshev polynomial of the first kind T_deg(x) via three-term recurrence."""
    if deg == 0:
        return 1.0
    if deg == 1:
        return x
    t0, t1 = 1.0, x
    for _ in range(2, deg + 1):
        t0, t1 = t1, 2.0 * x * t1 - t0
    return t1


def cheb_sigma(k: int, lam_low: float, lam_cut: float, alpha: float) -> float:
    """Compute sigma_j = [T_{k-1}(1 + 2 * (alpha - lam_cut)/(lam_cut - lam_low))]^{-1} (eq. (4.3))."""
    gamma = (alpha - lam_cut) / (lam_cut - lam_low)
    return 1.0 / cheb_T(k - 1, 1.0 + 2.0 * gamma)


def random_unitary(rng: np.random.Generator, n: int) -> np.ndarray:
    Z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    ph = np.where(np.abs(d) > 0, d / np.abs(d), 1.0)
    return Q * ph


def verify_lemma_2_1(rng: np.random.Generator, trials: int = 40) -> Dict[str, Any]:
    """Verify Lemma 2.1: S_s(Vp^H Ut (V^H Ut)^+) = tan Theta(U, V) and 2-norm = tan angle(U, V)."""
    max_rel_err = 0.0
    max_norm_err = 0.0
    for _ in range(trials):
        n = 24
        t = 8
        s = 5
        Q = random_unitary(rng, n)
        V = Q[:, :t]
        Vp = Q[:, t:]
        # Non-orthonormal basis Ut with full-rank V^H Ut
        Ut = V @ (rng.standard_normal((t, s)) + 1j * rng.standard_normal((t, s))) + \
            0.7 * (Vp @ (rng.standard_normal((n - t, s)) + 1j * rng.standard_normal((n - t, s))))
        M = Vp.conj().T @ Ut @ np.linalg.pinv(V.conj().T @ Ut)
        sv = np.linalg.svd(M, compute_uv=False)[:s]
        tans = tan_angles(Ut, V)
        err = float(np.max(np.abs(sv - tans) / np.maximum(1.0, tans)))
        nerr = float(abs(np.linalg.norm(M, 2) - tans[0]) / max(1.0, tans[0]))
        max_rel_err = max(max_rel_err, err)
        max_norm_err = max(max_norm_err, nerr)
    assert max_rel_err < 1e-11 and max_norm_err < 1e-11
    return {"trials": trials, "max_rel_err": max_rel_err, "max_norm_err": max_norm_err}


def verify_lemma_2_2(rng: np.random.Generator, trials: int = 40) -> Dict[str, Any]:
    """Verify Lemma 2.2 product and quotient singular-value majorization for c in {1, 2, 3}."""
    worst_prod = -1.0
    worst_quot = -1.0
    for _ in range(trials):
        d1, d2, d3, d4, t = 12, 10, 8, 9, 6
        B1 = rng.standard_normal((d1, d2)) + 1j * rng.standard_normal((d1, d2))
        B2 = rng.standard_normal((d2, d3)) + 1j * rng.standard_normal((d2, d3))
        # Ensure S_t(B2) > 0 cleanly
        B2 = B2 + 0.5 * np.eye(d2, d3)
        B3 = rng.standard_normal((d3, d4)) + 1j * rng.standard_normal((d3, d4))
        s1 = np.linalg.svd(B1, compute_uv=False)[:t]
        s2 = np.linalg.svd(B2, compute_uv=False)[:t]
        s3 = np.linalg.svd(B3, compute_uv=False)[:t]
        s123 = np.linalg.svd(B1 @ B2 @ B3, compute_uv=False)[:t]
        for c in (1, 2, 3):
            ok_p, ex_p = weak_majorizes(s123**c, (s1 * s2 * s3) ** c)
            ok_q, ex_q = weak_majorizes((s123 / s2) ** c, (s1 * s3) ** c)
            assert ok_p, f"Lemma 2.2 product failed for c={c}: excess={ex_p}"
            assert ok_q, f"Lemma 2.2 quotient failed for c={c}: excess={ex_q}"
            worst_prod = max(worst_prod, ex_p)
            worst_quot = max(worst_quot, ex_q)
    return {"trials": trials, "worst_prod_excess": worst_prod, "worst_quot_excess": worst_quot}


def verify_lemma_3_1(rng: np.random.Generator, trials: int = 40) -> Dict[str, Any]:
    """Verify Lemma 3.1 Rutishauser biorthogonal vectors X^H Y = I_p."""
    max_err = 0.0
    for _ in range(trials):
        n, p = 30, 6
        Q = random_unitary(rng, n)
        X = Q[:, :p]
        Yt = orth_basis(rng.standard_normal((n, p)) + 1j * rng.standard_normal((n, p)))
        Y = Yt @ np.linalg.inv(X.conj().T @ Yt)
        err = float(np.linalg.norm(X.conj().T @ Y - np.eye(p), 2))
        max_err = max(max_err, err)
    assert max_err < 1e-11
    return {"trials": trials, "max_biorth_err": max_err}


def verify_lemmas_3_2_to_3_4(rng: np.random.Generator, trials: int = 40) -> Dict[str, Any]:
    """Verify Lemmas 3.2, 3.3, and 3.4 (eqs. (3.2), (3.4), (3.5), (3.6), (3.3))."""
    max_ex_32 = -1.0
    max_ex_33 = -1.0
    max_ex_34 = -1.0
    for _ in range(trials):
        n, p = 36, 6
        Q = random_unitary(rng, n)
        lam = np.sort(rng.standard_normal(n))[::-1]
        lam[:p] += 2.5  # ensure strict gap lam[p-1] > lam[p]
        ef = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        r = np.max(np.abs(ef[p:])) / np.min(np.abs(ef[:p]))
        ef[:p] *= r * 1.15  # Assumption (2.1)
        A = Q @ (lam[:, None] * Q.conj().T)
        F = Q @ (ef[:, None] * Q.conj().T)
        X = Q[:, :p]
        Yt = orth_basis(rng.standard_normal((n, p)) + 1j * rng.standard_normal((n, p)))
        Y = Yt @ np.linalg.inv(X.conj().T @ Yt)
        Yp = F @ Y
        Vp = orth_basis(Yp)
        eta = np.sort(np.real(np.linalg.eigvalsh(Vp.conj().T @ A @ Vp)))[::-1]
        tan_XY = tan_angles(X, Y)[0]
        # Lemma 3.2 for every i in 0..p-1
        tail_max = float(np.max(np.abs(ef[p:])))
        for idx in range(p):
            sig_i = tail_max / abs(ef[idx])
            lhs = tan_angles(X[:, idx:idx + 1], Yp)[0]
            mid = sig_i * tan_angles(X[:, idx:idx + 1], Y[:, idx:idx + 1])[0]
            rhs = sig_i * tan_XY
            assert lhs <= mid + 1e-10 * max(1.0, mid)
            assert mid <= rhs + 1e-10 * max(1.0, rhs)
            max_ex_32 = max(max_ex_32, (lhs - mid) / max(1.0, mid), (mid - rhs) / max(1.0, rhs))
        # Lemmas 3.3 and 3.4 for every i = 1..p
        for i_dim in range(1, p + 1):
            Xi = X[:, :i_dim]
            Yi = Y[:, :i_dim]
            Ypi = F @ Yi
            assert np.linalg.matrix_rank(Ypi) == i_dim
            lhs33 = tan_angles(Xi, Ypi)[0]
            rhs33 = (tail_max / float(np.min(np.abs(ef[:i_dim])))) * tan_angles(Xi, Yi)[0]
            assert lhs33 <= rhs33 + 1e-10 * max(1.0, rhs33)
            max_ex_33 = max(max_ex_33, (lhs33 - rhs33) / max(1.0, rhs33))
            quot = (lam[i_dim - 1] - eta[i_dim - 1]) / (eta[i_dim - 1] - lam[-1])
            rhs34 = lhs33**2
            assert quot <= rhs34 + 1e-10 * max(1.0, rhs34)
            max_ex_34 = max(max_ex_34, (quot - rhs34) / max(1.0, rhs34))
    return {
        "trials": trials,
        "max_excess_3_2": max_ex_32,
        "max_excess_3_3": max_ex_33,
        "max_excess_3_4": max_ex_34,
    }


def verify_theorem_3_5_and_remark_3_1(rng: np.random.Generator, trials: int = 200) -> Dict[str, Any]:
    """Verify Theorem 3.5 (eqs. (3.7), (3.9), matching `thm3_5.m`) and Remark 3.1 (eq. (3.8))."""
    worst_37 = -1.0
    worst_39 = -1.0
    worst_38 = -1.0
    for _ in range(trials):
        n, p = 40, 6
        Q = random_unitary(rng, n)
        ef = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        r = np.max(np.abs(ef[p:])) / np.min(np.abs(ef[:p]))
        ef[:p] *= r * 1.05
        F = Q @ (ef[:, None] * Q.conj().T)
        tau = np.sort(rng.choice(p, size=int(rng.integers(1, p + 1)), replace=False))
        t = len(tau)
        X = Q[:, :p]
        Yt = orth_basis(rng.standard_normal((n, p)) + 1j * rng.standard_normal((n, p)))
        Y = Yt @ np.linalg.inv(X.conj().T @ Yt)
        Yp = F @ Y
        Xtau = X[:, tau]
        Ytau = Y[:, tau]
        tleft = tan_angles(Xtau, Yp)
        tright_tau = tan_angles(Xtau, Ytau)
        tright_lead = tan_angles(X, Y)[:t]
        phi_tau = np.sort(1.0 / np.abs(ef[tau]))[::-1]
        phi_hat_t = np.sort(np.abs(ef[p:]))[::-1][:t]
        ok37, ex37 = weak_majorizes(tleft, phi_tau * phi_hat_t * tright_tau)
        ok39, ex39 = weak_majorizes(tleft, phi_tau * phi_hat_t * tright_lead)
        assert ok37, f"Theorem 3.5 (3.7) failed: excess={ex37}"
        assert ok39, f"Theorem 3.5 (3.9) failed: excess={ex39}"
        worst_37 = max(worst_37, ex37)
        worst_39 = max(worst_39, ex39)
    # Remark 3.1 (eq. (3.8)) with non-diagonal invariant blocks
    for _ in range(30):
        n, t, s = 24, 7, 4
        Q = random_unitary(rng, n)
        V, Vp = Q[:, :t], Q[:, t:]
        # Block-diagonal matrix in Q-basis (normal or general invertible top block)
        F1 = rng.standard_normal((t, t)) + 1j * rng.standard_normal((t, t)) + 3.0 * np.eye(t)
        F2 = 0.5 * (rng.standard_normal((n - t, n - t)) + 1j * rng.standard_normal((n - t, n - t)))
        F = V @ F1 @ V.conj().T + Vp @ F2 @ Vp.conj().T
        Ut = orth_basis(rng.standard_normal((n, s)) + 1j * rng.standard_normal((n, s)))
        lhs = tan_angles(F @ Ut, V)
        rhs = (
            np.linalg.svd(np.linalg.inv(F1), compute_uv=False)[:s]
            * np.linalg.svd(F2, compute_uv=False)[:s]
            * tan_angles(Ut, V)
        )
        ok38, ex38 = weak_majorizes(lhs, rhs)
        assert ok38, f"Remark 3.1 (3.8) failed: excess={ex38}"
        worst_38 = max(worst_38, ex38)
    return {
        "trials": trials,
        "worst_excess_3_7": worst_37,
        "worst_excess_3_9": worst_39,
        "worst_excess_3_8": worst_38,
    }


def verify_theorem_3_8_and_remark_3_2(rng: np.random.Generator, trials: int = 200) -> Dict[str, Any]:
    """Verify Lemmas 3.6-3.7, Theorem 3.8 (matching `thm3_8.m`), and Remark 3.2 (3.12)-(3.13)."""
    worst_310 = -1.0
    worst_311 = -1.0
    worst_38_aux = -1.0
    worst_38_elim = -1.0
    worst_313 = -1.0
    for _ in range(trials):
        n, p, i_dim = 40, 6, 4
        Q = random_unitary(rng, n)
        lam = np.sort(rng.standard_normal(n))[::-1]
        lam[:p] += 2.0
        ef = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        r = np.max(np.abs(ef[p:])) / np.min(np.abs(ef[:p]))
        ef[:p] *= r * 1.05
        A = Q @ (lam[:, None] * Q.conj().T)
        F = Q @ (ef[:, None] * Q.conj().T)
        X = Q[:, :p]
        Yt = orth_basis(rng.standard_normal((n, p)) + 1j * rng.standard_normal((n, p)))
        Y = Yt @ np.linalg.inv(X.conj().T @ Yt)
        Vp = orth_basis(F @ Y)
        eta = np.sort(np.real(np.linalg.eigvalsh(Vp.conj().T @ A @ Vp)))[::-1]
        Xi = X[:, :i_dim]
        Yi = Y[:, :i_dim]
        Ypi = F @ Yi
        delta = (lam[:i_dim] - eta[:i_dim]) / (eta[:i_dim] - lam[-1])
        t_ypi = tan_angles(Xi, Ypi) ** 2
        t_yi = tan_angles(Xi, Yi) ** 2
        t_full = tan_angles(X, Y)[:i_dim] ** 2
        phi_i = np.sort(1.0 / np.abs(ef[:i_dim]))[::-1]
        phi_hat_i = np.sort(np.abs(ef[p:]))[::-1][:i_dim]
        factor_sq = (phi_i * phi_hat_i) ** 2
        ok310, ex310 = weak_majorizes(t_ypi, factor_sq * t_yi)
        ok311, ex311 = weak_majorizes(delta, t_ypi)
        ok_aux, ex_aux = weak_majorizes(delta, factor_sq * t_yi)
        ok_elim, ex_elim = weak_majorizes(delta, factor_sq * t_full)
        assert ok310 and ok311 and ok_aux and ok_elim
        worst_310 = max(worst_310, ex310)
        worst_311 = max(worst_311, ex311)
        worst_38_aux = max(worst_38_aux, ex_aux)
        worst_38_elim = max(worst_38_elim, ex_elim)
    # Remark 3.2 (eq. (3.13)) interior eigenvalues via Knyazev-Argentati sine-to-tangent transfer
    for _ in range(30):
        n, t = 24, 4
        Q = random_unitary(rng, n)
        lam = np.linspace(10.0, -10.0, n)
        idx_int = np.array([8, 9, 10, 11])
        idx_out = np.setdiff1d(np.arange(n), idx_int)
        V = Q[:, idx_int]
        Vp = Q[:, idx_out]
        A = Q @ (lam[:, None] * Q.conj().T)
        # Rational interior filter centered near the interior cluster
        center = float(np.mean(lam[idx_int]))
        ef = 1.0 / (np.abs(lam - center) + 0.4)
        F = Q @ (ef[:, None] * Q.conj().T)
        Ut = orth_basis(V + 0.25 * (rng.standard_normal((n, t)) + 1j * rng.standard_normal((n, t))))
        W = orth_basis(F @ Ut)
        lam_V = np.sort(np.real(np.linalg.eigvalsh(V.conj().T @ A @ V)))[::-1]
        lam_W = np.sort(np.real(np.linalg.eigvalsh(W.conj().T @ A @ W)))[::-1]
        zeta = float(lam[0] - lam[-1])
        err = np.abs(lam_V - lam_W)
        lhs = err / (zeta - err)
        rhs = (
            (np.linalg.svd(np.linalg.inv(V.conj().T @ F @ V), compute_uv=False) ** 2)
            * (np.linalg.svd(Vp.conj().T @ F @ Vp, compute_uv=False)[:t] ** 2)
            * (tan_angles(Ut, V) ** 2)
        )
        ok313, ex313 = weak_majorizes(lhs, rhs)
        assert ok313, f"Remark 3.2 (3.13) failed: excess={ex313}"
        worst_313 = max(worst_313, ex313)
    return {
        "trials": trials,
        "worst_excess_3_10": worst_310,
        "worst_excess_3_11": worst_311,
        "worst_excess_3_8_aux": worst_38_aux,
        "worst_excess_3_8_elim": worst_38_elim,
        "worst_excess_3_13": worst_313,
    }


def verify_lemma_4_1(rng: np.random.Generator) -> Dict[str, Any]:
    """Verify Lemma 4.1 (eqs. (4.1)-(4.3)) xi/gamma identity and polynomial optimality."""
    lam_low, lam_cut = -0.5, 1.0
    alphas = [1.1, 1.5, 2.0, 4.0]
    max_id_err = 0.0
    min_ratio = float("inf")
    grid = np.linspace(lam_low, lam_cut, 2001)
    for alpha in alphas:
        xi = (alpha - lam_cut) / (alpha - lam_low)
        gamma = (alpha - lam_cut) / (lam_cut - lam_low)
        lhs = (1.0 + xi) / (1.0 - xi)
        rhs = 1.0 + 2.0 * gamma
        max_id_err = max(max_id_err, abs(lhs - rhs))
        for deg in range(1, 7):
            opt = cheb_sigma(deg + 1, lam_low, lam_cut, alpha)
            for _ in range(30):
                coeffs = rng.standard_normal(deg + 1)
                vals_grid = np.polyval(coeffs, grid)
                phi = float(np.max(np.abs(vals_grid)))
                val_a = abs(float(np.polyval(coeffs, alpha)))
                if phi > 1e-12 and val_a > 1e-12:
                    ratio = (phi / val_a) / opt
                    assert ratio >= 1.0 - 1e-9
                    min_ratio = min(min_ratio, ratio)
    assert max_id_err < 1e-13
    return {"max_xi_gamma_err": max_id_err, "min_competitor_over_cheb_ratio": min_ratio}


def _run_block_lanczos_example(
    ea: np.ndarray,
    p: int,
    tau: np.ndarray,
    i_dim: int,
    kk: int,
    ll: int,
    rng: np.random.Generator,
) -> Dict[str, Any]:
    """Fast diagonal-matrix reproduction of `example1.m` / `example2.m` (Theorem 4.2)."""
    n = len(ea)
    X = np.eye(n, p)
    Xtau = X[:, tau]
    Xi = X[:, :i_dim]
    spr = float(ea[0] - ea[-1])
    worst_44_excess = -1.0
    worst_45_excess = -1.0
    e1 = np.zeros((ll, kk))
    b1a = np.zeros((ll, kk))
    b1b = np.zeros((ll, kk))
    e2 = np.zeros((ll, kk))
    b2a = np.zeros((ll, kk))
    b2b = np.zeros((ll, kk))
    for l_idx in range(ll):
        top = orth_basis(rng.standard_normal((p, p)))
        bot = rng.standard_normal((n - p, p))
        Y0 = np.vstack([top, bot])
        Y = Y0 @ np.linalg.inv(X.T @ Y0)
        Ytau = Y[:, tau]
        Yi = Y[:, :i_dim]
        tright_tau = tan_angles(Xtau, Ytau)
        tright_i = tan_angles(Xi, Yi)
        K = orth_basis(Y)
        Ycur = K.copy()
        for k in range(1, kk + 1):
            if k > 1:
                Ycur = orth_basis(ea[:, None] * Ycur)
                K = orth_basis(np.hstack([K, Ycur]))
            tleft = tan_angles(Xtau, K)
            psi = np.sort(np.real(np.linalg.eigvalsh(K.T @ (ea[:, None] * K))))[::-1]
            sigma = np.array([cheb_sigma(k, float(ea[-1]), float(ea[p]), float(ea[j])) for j in range(p)])
            sv_tau = np.sort(sigma[tau])[::-1]
            sv_i = np.sort(sigma[:i_dim])[::-1]
            ok44, ex44 = weak_majorizes(tleft, sv_tau * tright_tau)
            assert ok44, f"Theorem 4.2 (4.4) failed at k={k}: excess={ex44}"
            worst_44_excess = max(worst_44_excess, ex44)
            delta = (ea[:i_dim] - psi[:i_dim]) / (psi[:i_dim] - ea[-1])
            ok45, ex45 = weak_majorizes(delta, (sv_i * tright_i) ** 2)
            assert ok45, f"Theorem 4.2 (4.5) failed at k={k}: excess={ex45}"
            worst_45_excess = max(worst_45_excess, ex45)
            e1[l_idx, k - 1] = float(np.sum(tleft))
            b1a[l_idx, k - 1] = float(np.sum(sv_tau[0] * tright_tau))
            b1b[l_idx, k - 1] = float(np.sum(sv_tau * tright_tau))
            e2[l_idx, k - 1] = float(np.sum((ea[:i_dim] - psi[:i_dim]) / spr))
            b2a[l_idx, k - 1] = float(np.sum((sv_i[0] * tright_i) ** 2))
            b2b[l_idx, k - 1] = float(np.sum((sv_i * tright_i) ** 2))
    # Verify strict improvement of (4.4) over (4.6) and (4.5) over (4.7) for k >= 2
    mean_b1a = np.mean(b1a, axis=0)
    mean_b1b = np.mean(b1b, axis=0)
    mean_b2a = np.mean(b2a, axis=0)
    mean_b2b = np.mean(b2b, axis=0)
    assert np.all(mean_b1b[1:] < mean_b1a[1:])
    assert np.all(mean_b2b[1:] < mean_b2a[1:])
    return {
        "n": n,
        "p": p,
        "kk": kk,
        "trials": ll,
        "worst_44_excess": worst_44_excess,
        "worst_45_excess": worst_45_excess,
        "final_k_angle_lanczos": float(np.mean(e1[:, -1])),
        "final_k_angle_bound_4_4": float(mean_b1b[-1]),
        "final_k_angle_bound_4_6": float(mean_b1a[-1]),
        "final_k_ritz_lanczos": float(np.mean(e2[:, -1])),
        "final_k_ritz_bound_4_5": float(mean_b2b[-1]),
        "final_k_ritz_bound_4_7": float(mean_b2a[-1]),
    }


def verify_theorem_4_2_and_examples(rng: np.random.Generator) -> Dict[str, Any]:
    """Reproduce Examples 1 & 2 (`example1.m`, `example2.m`) and verify Theorem 4.2."""
    # Example 1: n=900, p=3, tau=[0,1,2], i=3, kk=15
    n1 = 900
    ea1 = np.concatenate([[2.0, 1.6, 1.4], 1.0 - (np.arange(4, n1 + 1) - 3) / n1])
    ex1 = _run_block_lanczos_example(ea1, p=3, tau=np.array([0, 1, 2]), i_dim=3, kk=15, ll=5, rng=rng)
    # Example 2: n=3600, p=9, tau=[2..7] (MATLAB 3:8), i=8, kk=15
    n2 = 3600
    e = 0.05
    ea2 = np.concatenate([
        [2 + e, 2, 2 - e, 1.6 + e, 1.6, 1.6 - e, 1.4 + e, 1.4, 1.4 - e],
        1.0 - (np.arange(10, n2 + 1) - 9) / n2,
    ])
    ex2 = _run_block_lanczos_example(ea2, p=9, tau=np.arange(2, 8), i_dim=8, kk=15, ll=4, rng=rng)
    return {"example1": ex1, "example2": ex2}


def verify_shift_and_invert(rng: np.random.Generator, trials: int = 20) -> Dict[str, Any]:
    """Verify Subsection 4.2 shift-and-invert equivalence (L, S) <-> A = M^{-1/2} L_tilde M^{-1/2}."""
    max_eig_err = 0.0
    max_krylov_err = 0.0
    for _ in range(trials):
        n = 12
        Z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
        L = 0.5 * (Z + Z.conj().T)
        W = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
        S = W.conj().T @ W + 1.5 * np.eye(n)
        alphas, vecs = la.eigh(L, S)
        # Pick shift beta safely in the middle of the largest interior spectral gap
        gaps = np.diff(alphas)
        idx = int(np.argmax(gaps))
        beta = float(0.5 * (alphas[idx] + alphas[idx + 1]))
        L_beta = L - beta * S
        M = L_beta @ np.linalg.inv(S) @ L_beta
        M = 0.5 * (M + M.conj().T)
        M_eigs, M_vecs = np.linalg.eigh(M)
        assert float(np.min(M_eigs)) > 0.0
        M_inv_sqrt = (M_vecs / np.sqrt(M_eigs)) @ M_vecs.conj().T
        M_inv = (M_vecs / M_eigs) @ M_vecs.conj().T
        for sgn in (1.0, -1.0):
            L_tilde = sgn * L_beta
            A = M_inv_sqrt @ L_tilde @ M_inv_sqrt
            A = 0.5 * (A + A.conj().T)
            A_eigs = np.sort(np.real(np.linalg.eigvalsh(A)))
            expected = np.sort(sgn / (alphas - beta))
            eig_err = float(np.max(np.abs(A_eigs - expected) / np.maximum(1.0, np.abs(expected))))
            max_eig_err = max(max_eig_err, eig_err)
            # Krylov power identity: M^{-1/2} A^j = (M^{-1} L_tilde)^j M^{-1/2}
            B = M_inv @ L_tilde
            for j in range(1, 5):
                lhs = M_inv_sqrt @ np.linalg.matrix_power(A, j)
                rhs = np.linalg.matrix_power(B, j) @ M_inv_sqrt
                kerr = float(np.linalg.norm(lhs - rhs, 2) / max(1.0, np.linalg.norm(rhs, 2)))
                max_krylov_err = max(max_krylov_err, kerr)
    assert max_eig_err < 1e-10 and max_krylov_err < 1e-10
    return {"trials": trials, "max_eig_err": max_eig_err, "max_krylov_err": max_krylov_err}


def verify_sharpness_and_controls() -> Dict[str, Any]:
    """Verify exact sharpness witnesses for Theorems 3.5 & 3.8 and exact rational controls."""
    # Exact 2p x 2p decoupled witness (p = 3)
    p = 3
    a = np.array([0.8, 0.5, 0.25])
    b = np.array([0.9, 0.6, 0.3])
    d = np.array([2.5, 1.2, 0.4])
    X = np.vstack([np.eye(p), np.zeros((p, p))])
    Y = np.vstack([np.eye(p), np.diag(d)])
    F = np.diag(np.concatenate([1.0 / a, b]))
    Yp = F @ Y
    tan_init = tan_angles(X, Y)
    tan_after = tan_angles(X, Yp)
    target_after = a * b * d
    err_35 = float(np.max(np.abs(tan_after - target_after)))
    assert float(np.max(np.abs(tan_init - d))) < 1e-13
    assert err_35 < 1e-13

    # Exact Theorem 3.8 witness (constant tail b = 0.5, lamTop = 3.0, lamMin = 0.0)
    b_const = 0.5
    lam_top, lam_min = 3.0, 0.0
    A_h = np.diag(np.concatenate([np.full(p, lam_top), np.full(p, lam_min)]))
    F_h = np.diag(np.concatenate([1.0 / a, np.full(p, b_const)]))
    Vp = orth_basis(F_h @ Y)
    eta = np.sort(np.real(np.linalg.eigvalsh(Vp.conj().T @ A_h @ Vp)))[::-1]
    ritz_quot = np.sort((lam_top - eta) / (eta - lam_min))[::-1]
    expected_quot = (a * b_const * d) ** 2
    err_38 = float(np.max(np.abs(ritz_quot - expected_quot)))
    assert err_38 < 1e-13

    # Exact rational strict improvement of (4.4)-(4.5) over Li-Zhang (4.6)-(4.7)
    sigma0 = Fraction(1, 5)
    sigma1 = Fraction(1, 3)
    assert sigma1 + sigma0 == Fraction(8, 15) < Fraction(2, 3) == sigma1 + sigma1
    assert sigma1**2 + sigma0**2 == Fraction(34, 225) < Fraction(2, 9) == sigma1**2 + sigma1**2

    # Qualification controls (matching checks/Negative.lean)
    ok_c1, _ = weak_majorizes(np.array([2.0, 2.0]), np.array([3.0, 1.0]))
    assert ok_c1 and (2.0 > 1.0)
    ok_c3, _ = weak_majorizes(np.array([6.0, 1.0]), np.array([2.0, 3.0]))
    assert not ok_c3
    assert abs(cheb_sigma(5, 0.0, 1.0, 1.0) - 1.0) < 1e-15

    return {
        "sharpness_3_5_max_err": err_35,
        "sharpness_3_8_max_err": err_38,
        "exact_rational_4_4": str(sigma1 + sigma0),
        "exact_rational_4_6": str(sigma1 + sigma1),
        "exact_rational_4_5": str(sigma1**2 + sigma0**2),
        "exact_rational_4_7": str(sigma1**2 + sigma1**2),
    }


def run_all(seed: int = 202304517) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    return {
        "paper": {
            "title": "Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers",
            "authors": ["M. Zhou", "M. E. Argentati", "A. V. Knyazev", "K. Neymeyr"],
            "journal": "SIAM Journal on Matrix Analysis and Applications",
            "volume": 44,
            "number": 4,
            "pages": "1852-1878",
            "year": 2023,
            "doi": "10.1137/23M1551729",
            "arxiv": "2201.04517",
        },
        "lemma_2_1": verify_lemma_2_1(rng),
        "lemma_2_2": verify_lemma_2_2(rng),
        "lemma_3_1": verify_lemma_3_1(rng),
        "lemmas_3_2_to_3_4": verify_lemmas_3_2_to_3_4(rng),
        "theorem_3_5_and_remark_3_1": verify_theorem_3_5_and_remark_3_1(rng),
        "theorem_3_8_and_remark_3_2": verify_theorem_3_8_and_remark_3_2(rng),
        "lemma_4_1": verify_lemma_4_1(rng),
        "theorem_4_2_and_examples": verify_theorem_4_2_and_examples(rng),
        "shift_and_invert": verify_shift_and_invert(rng),
        "sharpness_and_controls": verify_sharpness_and_controls(),
    }


def main() -> int:
    summary = run_all()
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
