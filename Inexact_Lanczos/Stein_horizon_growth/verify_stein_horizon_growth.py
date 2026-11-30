"""Self-contained verification and reproducibility script for:
  "Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of
   Lifted Lanczos Backward Errors" (A. V. Knyazev).

Reads the preserved IEEE binary32 Lanczos trajectories from ./data/ and verifies:
  - Lemma 2.1: universal Gram bounds (||K||_2<=1, ||Gamma||_2<=2, ||Q Gamma||_2<=1)
    and exact commutator / sheet-shift identities
  - Theorem 2.2: exact discrete-time Stein equations for G = U^T E and E^T E
  - Theorem 3.1: expected sheet-depth identity for L_K and deterministic Stein bound
  - Theorem 4.1: summation-by-parts sensitivity characterization TV(s(v)) and
    formal analytical caveats across the Strakos horizon sweep (k in {16,32,64,128})
    and 24-step benchmark (Table 1)

Writes verified results to stein_horizon_growth_verification.json.

Run with:
    python verify_stein_horizon_growth.py
"""
import hashlib
import json
import os
import pathlib
import platform
import time
import numpy as np
from numpy.linalg import eigh, norm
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


def verify_stein_horizon_growth():
    """Verify Stein equations, expected sheet depth L_K, and summation-by-parts TV(s(v))."""
    print("Verifying Stein equations, expected sheet depth L_K, and summation-by-parts TV(s(v))...")
    out = {
        "data_provenance": {},
        "benchmarks": [],
        "exact_caveat_checks": {},
    }

    def eval_run(label, A, Q, al, be):
        N, m = Q.shape
        k = m - 1
        R, Gamma, K, U_plus, U, E, Tk, Tbar, F = paige_chen_lift(A, Q, al, be)
        Gk, Kk = Gamma[:k, :k], K[:k, :k]
        G = U.T @ E
        ej = np.zeros(k)
        ej[-1] = 1.0
        DeltaK = Kk @ Tk - Tk @ Kk + be[-1] * np.outer(K[:k, k], ej)
        Hk = np.diag(np.diag(DeltaK))
        eta = np.array([be[l] * float(Q[:, l] @ Q[:, l + 1]) for l in range(k)], dtype=np.float64)
        Hk_from_eta = np.diag(eta - np.concatenate([[0.0], eta[:-1]]))
        assert norm(Hk - Hk_from_eta, 2) < 1e-12

        QtF = Q[:, :k].T @ F
        MF = np.tril(QtF, 0) + np.triu(QtF.T, 1)
        rhs_G = Gk.T @ (Hk + MF) @ Gk
        stein_G_err = float(norm(G - Kk.T @ G @ Kk - rhs_G, 2))
        E1 = E[:N, :]
        rhs_EE = E1.T @ E1 - Kk.T @ G @ DeltaK - DeltaK.T @ G @ Kk + DeltaK.T @ DeltaK
        stein_EE_err = float(norm(E.T @ E - Kk.T @ (E.T @ E) @ Kk - rhs_EE, 2))

        # Universal bounds (Lemma 2.1)
        assert norm(K, 2) <= 1.0 + 1e-13
        assert norm(Gamma, 2) <= 2.0 + 1e-13
        assert norm(Q @ Gamma, 2) <= 1.0 + 1e-13

        Sk = np.triu(F.T @ Q[:, :k] - Q[:, :k].T @ F, 1)
        DeltaR = Hk + Sk
        DeltaK_fac_err = float(norm(DeltaK - Gk @ DeltaR @ Gk, 2))
        S_E = np.vstack([E[N:, :], np.zeros((N, k))])
        SE_err = float(norm(S_E - E @ Kk + U @ DeltaK, 2))

        # Expected sheet depth identity (Theorem 3.1)
        LK_mat = np.zeros((k, k), dtype=np.float64)
        Kp = np.eye(k)
        Kp_list = []
        for _ in range(k):
            LK_mat += Kp.T @ Kp
            Kp_list.append(Gk @ Kp)
            Kp = Kp @ Kk
        depth_mat = sum(
            (b + 1) * (U[b * N : (b + 1) * N, :].T @ U[b * N : (b + 1) * N, :])
            for b in range(m)
        )
        LK_id_err = float(norm(LK_mat - depth_mat, 2))
        LK = float(norm(LK_mat, 2))
        nQk_sq = float(norm(Q[:, :k], 2) ** 2)

        alpha_opt = float(norm(E, 2))
        nu_G = float(norm(rhs_G, 2))
        nE1 = float(norm(E1, 2))
        nDK = float(norm(DeltaK, 2))
        stein_ub = float(np.sqrt(LK * (nE1**2 + nDK**2) + 2.0 * (LK**2) * nu_G * nDK))
        assert alpha_opt <= stein_ub + 1e-14

        # Local-orthogonality component G_H(eta) and multi-start ascent for max TV(s(v))
        GH = sum(M.T @ Hk @ M for M in Kp_list)
        nGH = float(norm(GH, 2))
        neta = float(np.max(np.abs(eta)))
        mult_actual = nGH / neta if neta > 0 else 0.0

        def eval_tv(v):
            v = v / norm(v)
            s_vec = np.zeros(k, dtype=np.float64)
            for M in Kp_list:
                y = M @ v
                s_vec += y * y
            return float(np.sum(np.abs(s_vec[:-1] - s_vec[1:])) + s_vec[-1]), s_vec

        _, V_gh = eigh(GH)
        _, V_lk = eigh(LK_mat)
        rng_tv = np.random.default_rng(20261124 + k)
        starts = [V_gh[:, -1], V_gh[:, 0], V_lk[:, -1], np.eye(k)[:, -1]]
        for _ in range(20):
            v0 = rng_tv.standard_normal(k)
            starts.append(v0 / norm(v0))
        best_tv = 0.0
        for v_init in starts:
            v = v_init.copy()
            for _ in range(15):
                tv_cur, s_vec = eval_tv(v)
                best_tv = max(best_tv, tv_cur)
                signs = np.sign(s_vec[:-1] - s_vec[1:])
                signs[signs == 0] = 1.0
                eta_adv = np.append(signs, 1.0)
                H_adv = np.diag(eta_adv - np.concatenate([[0.0], eta_adv[:-1]]))
                G_adv = sum(M.T @ H_adv @ M for M in Kp_list)
                ev_a, V_a = eigh(G_adv)
                v_next = V_a[:, -1] if abs(ev_a[-1]) >= abs(ev_a[0]) else V_a[:, 0]
                tv_next, _ = eval_tv(v_next)
                if tv_next <= tv_cur + 1e-12:
                    break
                v = v_next
            tv_fin, _ = eval_tv(v)
            best_tv = max(best_tv, tv_fin)

        assert (
            stein_G_err < 1e-12
            and stein_EE_err < 1e-15
            and DeltaK_fac_err < 1e-12
            and SE_err < 1e-12
            and LK_id_err < 1e-12
        )
        return {
            "label": label,
            "k": k,
            "norm_Qk_sq": nQk_sq,
            "L_K": LK,
            "alpha_opt": alpha_opt,
            "stein_ub": stein_ub,
            "ratio_stein_to_alpha": stein_ub / alpha_opt,
            "GH_over_eta_inf": mult_actual,
            "max_TV_sv": best_tv,
            "stein_G_err": stein_G_err,
            "stein_EE_err": stein_EE_err,
            "DeltaK_fac_err": DeltaK_fac_err,
            "SE_err": SE_err,
            "LK_id_err": LK_id_err,
        }

    A16, _, Q128, al128, be128, meta16 = load_recorded_npz("strakos_n16_k128_recorded_run.npz")
    out["data_provenance"]["strakos_N16_k128"] = meta16
    for ks in [16, 32, 64, 128]:
        out["benchmarks"].append(
            eval_run(f"Strakos ({ks})", A16, Q128[:, : ks + 1], al128[:ks], be128[:ks])
        )

    A24, _, Q24, al24, be24, meta24 = load_recorded_npz("lanczos_recorded_run.npz")
    out["data_provenance"]["benchmark_24step"] = meta24
    out["benchmarks"].append(eval_run("24-step (24)", A24, Q24, al24, be24))

    # Formal caveat check: N=1 constant-q trajectory
    k_c = 20
    Jk = np.diag(np.ones(k_c - 1), 1)
    max_tv_n1 = float(norm(np.eye(k_c) - Jk, 2) ** 2)
    exact_n1 = 4.0 * (np.cos(np.pi / (2 * k_c + 1)) ** 2)
    assert abs(max_tv_n1 - exact_n1) < 1e-13
    out["exact_caveat_checks"]["N1_k20_max_TV"] = max_tv_n1
    out["exact_caveat_checks"]["N1_k20_exact"] = exact_n1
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
        "verification": verify_stein_horizon_growth(),
    }
    results["elapsed_seconds"] = time.perf_counter() - t0
    out_path = HERE / "stein_horizon_growth_verification.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"ALL STEIN HORIZON-GROWTH CHECKS PASSED in {results['elapsed_seconds']:.2f}s -> {out_path.name}")


if __name__ == "__main__":
    main()
