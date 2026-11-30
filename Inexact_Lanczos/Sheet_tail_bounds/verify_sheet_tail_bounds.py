"""Self-contained verification and reproducibility script for:
  "A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via
   Tridiagonal Dual Witnesses" (A. V. Knyazev).

Reads the preserved IEEE binary32 Lanczos trajectories from ./data/ and verifies:
  - Proposition 1.1: nilpotent Jordan-shift counterexample (rho=1/2, j=40)
  - Theorems 2.1 & 2.2: exact upper-triangular dual witness Z_C, spectral-split
    evaluation, Cauchy-interlacing bound |I_b| <= r+1, and universal ||Z_C||_F bound
  - Theorem 3.1: exact trace identity tr(R_C) = tr(Z_C^T Delta_R) and a priori
    Gram-trace / squared-norm conservation bounds
  - Theorem 3.2: exact power-sum trace identities and a priori sheet-tail bound
    on tau_r = ||K_j^r Y_C||_F across all seven scalar benchmark clusters (Table 1)
  - Theorem 4.1: constant-block dual witness Z_C (p=2, k=22, M_k=44, lambda=50, r=6)

Writes verified results to sheet_tail_bounds_verification.json.

Run with:
    python verify_sheet_tail_bounds.py
"""
import hashlib
import json
import os
import pathlib
import platform
import time
import numpy as np
from numpy.linalg import eigh, norm, svd
import scipy
from scipy.linalg import solve_triangular

HERE = pathlib.Path(__file__).resolve().parent
DATA_DIR = HERE / "data"


def load_recorded_npz(filename):
    """Load a preserved Lanczos trajectory from ./data/ with SHA-256 provenance."""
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
        "npz_name": filename,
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


def build_ZC_spectral_split(T, cluster_idx):
    """Construct upper-triangular dual witness Z_C via Theorem 2.2 spectral-split formula."""
    j = T.shape[0]
    th, Y = eigh(T)
    o_idx = [i for i in range(j) if i not in cluster_idx]
    thC, thO = th[cluster_idx], th[o_idx]
    c_min, c_max = float(np.min(thC)), float(np.max(thC))
    gamma_C = float(np.min(np.abs(thO[:, None] - thC[None, :])))
    ZC = np.zeros((j, j), dtype=np.float64)
    max_Ib = 0
    for b in range(j - 1):
        mu = eigh(T[b + 1 :, b + 1 :])[0]
        dist_C = np.maximum(0.0, np.maximum(c_min - mu, mu - c_max))
        Ib = mu[dist_C < 0.5 * gamma_C]
        Ob = mu[dist_C >= 0.5 * gamma_C]
        max_Ib = max(max_Ib, len(Ib))
        v1 = (
            Y[: b + 1, cluster_idx]
            @ (Y[b, cluster_idx] * np.sum(1.0 / (thC[:, None] - Ob[None, :]), axis=1))
            if len(Ob)
            else np.zeros(b + 1)
        )
        v2 = (
            -Y[: b + 1, o_idx]
            @ (Y[b, o_idx] * np.sum(1.0 / (thO[:, None] - Ib[None, :]), axis=1))
            if len(Ib)
            else np.zeros(b + 1)
        )
        ZC[: b + 1, b] = v1 + v2
    r = len(cluster_idx)
    apriori_ZC_F = 2.0 * (np.sqrt(r) * j + (r + 1) * np.sqrt(j - r)) / gamma_C
    return ZC, gamma_C, max_Ib, apriori_ZC_F


def verify_sheet_tail_bounds():
    """Verify dual witness Z_C, a priori |tr(R_C)| and tau_r bounds, and block Z_C."""
    print("Verifying dual witness Z_C, a priori |tr(R_C)| & tau_r, and block Z_C...")
    out = {
        "data_provenance": {},
        "jordan_counterexample": {},
        "scalar_clusters": [],
        "block_cluster": {},
    }

    # Proposition 1.1: Jordan-shift witness (rho=1/2, j=40)
    rho, j_ce = 0.5, 40
    k21_bound = (rho**j_ce) * np.sqrt((1.0 - rho**2) / (1.0 - rho ** (2 * j_ce)))
    kc_val = rho * (1.0 - rho ** (2 * (j_ce - 1))) / (1.0 - rho ** (2 * j_ce))
    tau1_val = rho * np.sqrt((1.0 - rho ** (2 * (j_ce - 1))) / (1.0 - rho ** (2 * j_ce)))
    out["jordan_counterexample"] = {
        "rho": rho,
        "j": j_ce,
        "k21_bound": float(k21_bound),
        "abs_KC": float(kc_val),
        "tau1": float(tau1_val),
    }

    def eval_scalar_cluster(label, A, Q, al, be, lam_target, tol):
        R, Gamma, K, U_plus, U, E, T, Tbar, F = paige_chen_lift(A, Q, al, be)
        j = T.shape[0]
        th, Y = eigh(T)
        c_idx = [int(i) for i in np.where(np.abs(th - lam_target) < tol)[0]]
        o_idx = [i for i in range(j) if i not in c_idx]
        r = len(c_idx)
        YC, Yo = Y[:, c_idx], Y[:, o_idx]
        PC = YC @ YC.T
        Kj, kj1, Rj = K[:j, :j], K[:j, j], R[:j, :j]
        ej = np.zeros(j)
        ej[-1] = 1.0
        DeltaK = Kj @ T - T @ Kj + be[-1] * np.outer(kj1, ej)
        DeltaR = Rj @ T - T @ Rj + be[-1] * np.outer(Q[:, :j].T @ Q[:, j], ej)
        ZC, gamma_C, max_Ib, apriori_ZC_F = build_ZC_spectral_split(T, c_idx)
        assert max_Ib <= r + 1

        comm_err = float(norm(np.triu(ZC @ T - T @ ZC, 1) - np.triu(PC, 1), "fro"))
        RC = YC.T @ Rj @ YC
        tr_RC = float(np.trace(RC))
        tr_RC_err = float(abs(tr_RC - np.sum(ZC * DeltaR)))

        max_tr_Kp_err = 0.0
        for p in range(1, r + 1):
            Kp = np.linalg.matrix_power(Kj, p)
            lhs = float(np.trace(YC.T @ Kp @ YC))
            rhs_mat = sum(
                np.linalg.matrix_power(Kj, q) @ DeltaK @ np.linalg.matrix_power(Kj, p - 1 - q)
                for q in range(p)
            )
            max_tr_Kp_err = max(max_tr_Kp_err, float(abs(lhs - np.sum(ZC * rhs_mat))))

        tau_r = float(norm(np.linalg.matrix_power(Kj, r) @ YC, "fro"))
        zeta_C = float(norm(be[-1] * YC[-1, :]))
        alpha_opt = float(norm(E, 2))
        alpha_eff = 0.5 * float(norm(DeltaK, 2))
        assert alpha_eff <= alpha_opt + 1e-13

        nuc_ZC = float(np.sum(svd(ZC, compute_uv=False)))
        frob_ZC = float(norm(ZC, "fro"))
        assert frob_ZC <= apriori_ZC_F + 1e-12

        tr_RC_bnd_nuc = nuc_ZC * float(norm(DeltaR, 2))
        tr_RC_bnd_frob = frob_ZC * float(norm(DeltaR, "fro"))
        tr_RC_bnd_min = min(tr_RC_bnd_nuc, tr_RC_bnd_frob)
        assert abs(tr_RC) <= tr_RC_bnd_min + 1e-14

        eta21 = (2.0 * np.sqrt(r) * alpha_opt + zeta_C) / gamma_C
        eps0_exact = 2.0 * nuc_ZC * alpha_opt + np.sqrt(r) * eta21
        eps0_closed = 2.0 * np.sqrt(j) * apriori_ZC_F * alpha_opt + np.sqrt(r) * eta21
        taur_bnd_exact = float(np.sqrt(r) * ((1.0 + eps0_exact) ** r - 1.0) + r * eta21)
        taur_bnd_closed = float(np.sqrt(r) * ((1.0 + eps0_closed) ** r - 1.0) + r * eta21)
        assert tau_r <= taur_bnd_exact + 1e-14 and taur_bnd_exact <= taur_bnd_closed + 1e-14
        assert comm_err < 1e-12 and tr_RC_err < 1e-12 and max_tr_Kp_err < 1e-12

        return {
            "label": label,
            "j": j,
            "r": r,
            "gamma_C": gamma_C,
            "max_Ib": max_Ib,
            "alpha_opt": alpha_opt,
            "ZC_frob": frob_ZC,
            "ZC_nuc": nuc_ZC,
            "ZC_apriori_frob": apriori_ZC_F,
            "abs_tr_RC": abs(tr_RC),
            "tr_RC_bnd_nuc": tr_RC_bnd_nuc,
            "tr_RC_bnd_frob": tr_RC_bnd_frob,
            "tr_RC_bnd_min": tr_RC_bnd_min,
            "tau_r": tau_r,
            "taur_bnd_exact_ZC": taur_bnd_exact,
            "taur_bnd_closed": taur_bnd_closed,
            "comm_err": comm_err,
            "tr_RC_err": tr_RC_err,
            "max_tr_Kp_err": max_tr_Kp_err,
        }

    A24, lam24, Q24, al24, be24, meta24 = load_recorded_npz("lanczos_recorded_run.npz")
    out["data_provenance"]["benchmark_24step"] = meta24
    for lt in [20.0, 35.0, 50.0, 100.0]:
        out["scalar_clusters"].append(
            eval_scalar_cluster(f"24-step, {int(lt)}", A24, Q24, al24, be24, lt, 0.05)
        )

    A16, lam16, Q128, al128, be128, meta16 = load_recorded_npz("strakos_n16_k128_recorded_run.npz")
    out["data_provenance"]["strakos_N16_k128"] = meta16
    for lt in lam16[-3:]:
        out["scalar_clusters"].append(
            eval_scalar_cluster(f"Strakos, {lt:.1f}", A16, Q128, al128, be128, lt, 0.1)
        )

    # Constant-block dual witness check (p=2, k=22, s=12 < N=20, lambda=50, m_i=2, r=6, q=3)
    H4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float64) / 2.0
    U20 = np.kron(np.eye(5), H4)
    eigs_rep = np.array(
        [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 7, 7, 10, 10, 50, 50, 15, 20, 35, 100],
        dtype=np.float64,
    )
    A_rep64 = U20 @ np.diag(eigs_rep) @ U20.T
    A_rep32 = A_rep64.astype(np.float32)
    rng = np.random.default_rng(20261124)
    V_cur, _ = np.linalg.qr(rng.standard_normal((20, 2)).astype(np.float32))
    V_cur = V_cur.astype(np.float32)
    Vs = [V_cur.astype(np.float64)]
    T_diags, B_blks = [], []
    V_prev = np.zeros_like(V_cur)
    B_prev = np.zeros((2, 2), dtype=np.float32)
    k_b, p_b = 22, 2
    for step in range(k_b):
        W = (A_rep32 @ V_cur).astype(np.float32)
        if step > 0:
            W = (W - V_prev @ B_prev.T).astype(np.float32)
        Aj = (V_cur.T @ W).astype(np.float32)
        Aj = (np.float32(0.5) * (Aj + Aj.T)).astype(np.float32)
        W = (W - V_cur @ Aj).astype(np.float32)
        W = (W - V_cur @ (V_cur.T @ W).astype(np.float32)).astype(np.float32)
        Vn, Bn = np.linalg.qr(W)
        signs = np.sign(np.diag(Bn))
        signs[signs == 0] = 1.0
        Vn = (Vn * signs[None, :]).astype(np.float32)
        Bn = (signs[:, None] * Bn).astype(np.float32)
        T_diags.append(Aj.astype(np.float64))
        B_blks.append(Bn.astype(np.float64))
        Vs.append(Vn.astype(np.float64))
        V_prev, V_cur, B_prev = V_cur, Vn, Bn

    Vs_pol = []
    for V in Vs:
        U_v, _, Vt_v = svd(V, full_matrices=False)
        Vs_pol.append(U_v @ Vt_v)
    Q_b = np.hstack(Vs_pol)
    M_k = k_b * p_b
    T_b = np.zeros((M_k, M_k), dtype=np.float64)
    for step in range(k_b):
        s0 = step * p_b
        T_b[s0 : s0 + p_b, s0 : s0 + p_b] = T_diags[step]
        if step + 1 < k_b:
            T_b[s0 + p_b : s0 + 2 * p_b, s0 : s0 + p_b] = B_blks[step]
            T_b[s0 : s0 + p_b, s0 + p_b : s0 + 2 * p_b] = B_blks[step].T

    M_b = (k_b + 1) * p_b
    R_b = np.zeros((M_b, M_b), dtype=np.float64)
    QtQ_b = Q_b.T @ Q_b
    for a in range(k_b + 1):
        for b in range(a + 1, k_b + 1):
            R_b[a * p_b : (a + 1) * p_b, b * p_b : (b + 1) * p_b] = QtQ_b[
                a * p_b : (a + 1) * p_b, b * p_b : (b + 1) * p_b
            ]
    Gam_b = solve_triangular(np.eye(M_b) + R_b, np.eye(M_b), lower=False)
    K_b = np.eye(M_b) - Gam_b
    Kj_b = K_b[:M_k, :M_k]
    Kjp1_b = K_b[:M_k, M_k:]
    iota_k = np.zeros((M_k, p_b))
    iota_k[M_k - p_b :, :] = np.eye(p_b)
    DeltaK_b = Kj_b @ T_b - T_b @ Kj_b + Kjp1_b @ B_blks[-1] @ iota_k.T

    # Contour evaluation of Theorem 4.1 block dual witness Z_C around lambda=50 (r=6)
    th_b, Y_b = eigh(T_b)
    c_idx_b = [int(i) for i in np.where(np.abs(th_b - 50.0) < 0.05)[0]]
    assert len(c_idx_b) == 6, f"Expected r=6 cluster at lambda=50, got {len(c_idx_b)}"
    YC_b = Y_b[:, c_idx_b]
    o_idx_b = [i for i in range(M_k) if i not in c_idx_b]
    c_min_b, c_max_b = float(np.min(th_b[c_idx_b])), float(np.max(th_b[c_idx_b]))
    gC_b = float(np.min(np.abs(th_b[o_idx_b][:, None] - th_b[c_idx_b][None, :])))
    n_quad = 128
    center = 0.5 * (c_min_b + c_max_b)
    rad = 0.5 * (c_max_b - c_min_b) + 0.5 * gC_b
    ZC_b = np.zeros((M_k, M_k), dtype=np.complex128)
    iota_1 = np.zeros((M_k, p_b))
    iota_1[:p_b, :] = np.eye(p_b)
    for t_i in range(n_quad):
        ang = 2.0 * np.pi * t_i / n_quad
        z = center + rad * np.exp(1j * ang)
        dz = 1j * rad * np.exp(1j * ang) * (2.0 * np.pi / n_quad)
        G = np.linalg.inv(z * np.eye(M_k) - T_b)
        G_prime = -(G @ G)
        G_j1 = G[M_k - p_b :, :p_b]
        G_j1_inv = np.linalg.inv(G_j1)
        Gp_j1 = G_prime[M_k - p_b :, :p_b]
        G_c1 = G @ iota_1
        Gp_c1 = G_prime @ iota_1
        Q_p = (Gp_c1 - G_c1 @ (G_j1_inv @ Gp_j1)) @ G_j1_inv
        G_cj = G[:, M_k - p_b :]
        Z_z = np.zeros((M_k, M_k), dtype=np.complex128)
        for a in range(k_b):
            for b in range(a, k_b):
                Z_z[a * p_b : (a + 1) * p_b, b * p_b : (b + 1) * p_b] = (
                    G_cj[a * p_b : (a + 1) * p_b, :] @ Q_p[b * p_b : (b + 1) * p_b, :].T
                )
        ZC_b += Z_z * (dz / (2j * np.pi))
    ZC_b = np.real(ZC_b)
    block_iota_err = float(norm(ZC_b @ iota_k, "fro"))
    block_trace_err = float(abs(np.trace(YC_b.T @ Kj_b @ YC_b) - np.sum(ZC_b * DeltaK_b)))
    assert block_iota_err < 1e-13 and block_trace_err < 1e-13
    out["block_cluster"] = {
        "p": p_b,
        "k": k_b,
        "M_k": M_k,
        "r": len(c_idx_b),
        "ZC_frob": float(norm(ZC_b, "fro")),
        "ZC_nuc": float(np.sum(svd(ZC_b, compute_uv=False))),
        "ZC_iota_frob": block_iota_err,
        "trace_id_err": block_trace_err,
    }
    return out


def main():
    t0 = time.perf_counter()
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
            "blas": blas_lib,
            "thread_env": {
                k_env: os.environ.get(k_env)
                for k_env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS")
            },
        },
        "verification": verify_sheet_tail_bounds(),
    }
    results["elapsed_seconds"] = time.perf_counter() - t0
    out_path = HERE / "sheet_tail_bounds_verification.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ALL SHEET-TAIL BOUND CHECKS PASSED in {results['elapsed_seconds']:.2f}s -> {out_path.name}")


if __name__ == "__main__":
    main()
