"""Reproduce the example and check the explicit dilation in the report.

Run: python3 verify_lanczos_model.py
Requires numpy, scipy, matplotlib. Outputs JSON, a TeX table, and a PDF/SVG figure.
Floating-point checks are diagnostics, not outward-rounded certificates.
"""
from pathlib import Path
import json
import argparse
import numpy as np
from scipy.linalg import solve_triangular
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.colors as mcolors
from matplotlib.patches import Rectangle

OUT = Path(__file__).resolve().parent


def run_lanczos(lam, k, seed=20261116):
    rng = np.random.default_rng(seed)
    v = rng.normal(size=len(lam)).astype(np.float32)
    v /= np.linalg.norm(v)
    prev = np.zeros_like(v)
    beta = np.float32(0)
    vectors, alphas, betas = [v.copy()], [], []
    for _ in range(k):
        # All iteration arithmetic is single precision; no reorthogonalization.
        w = lam * v - beta * prev
        alpha = np.dot(v, w)
        z = w - alpha * v
        next_beta = np.linalg.norm(z)
        if next_beta == 0:
            raise RuntimeError("Unexpected breakdown in the prescribed example")
        new = z / next_beta
        alphas.append(float(alpha))
        betas.append(float(next_beta))
        vectors.append(new.copy())
        prev, v, beta = v, new, next_beta
    return np.array(vectors, dtype=float).T, np.array(alphas), np.array(betas)


def benchmark_lift(lam, Q, alpha, beta):
    """Stack the column-normalized run and form the signed residual E."""
    m = Q.shape[1]
    k = m - 1
    T = np.diag(alpha) + np.diag(beta[:-1], 1) + np.diag(beta[:-1], -1)
    Tb = np.vstack([T, beta[-1] * np.eye(k)[-1]])
    R = np.triu(Q.T @ Q, 1)
    C = solve_triangular(np.eye(m) + R, np.eye(m), lower=False)
    K = np.eye(m) - C
    blocks, power = [], np.eye(m)
    for _ in range(m):
        blocks.append(Q @ C @ power)
        power = power @ K
    Uall = np.vstack(blocks)
    U = Uall[:, :k]
    A0 = np.diag(np.tile(lam.astype(float), m))
    E = A0 @ U - Uall @ Tb
    return T, Tb, R, Uall, A0, E


def norm_preserving_correction(U, E):
    """Symmetric Davis completion with Delta U = -E and norm ||E||_2.

    U has orthonormal columns and U.T @ E is symmetric in exact arithmetic.
    Work at unit scale and take the inverse square root on the numerical
    support of I - G @ G, including when the defect is singular.
    """
    scale = np.linalg.norm(E, 2)
    if scale == 0:
        return np.zeros((U.shape[0], U.shape[0]))
    residual = E / scale
    G = (U.T @ residual + residual.T @ U) / 2
    perpendicular = residual - U @ G
    values, vectors = np.linalg.eigh(np.eye(G.shape[0]) - G @ G)
    tolerance = 8 * G.shape[0] * np.finfo(values.dtype).eps
    if values[0] < -tolerance:
        raise ValueError("The normalized defect matrix is not positive semidefinite")
    active = values > tolerance
    directions = vectors[:, active]
    K = ((perpendicular @ directions) / np.sqrt(values[active])) @ directions.T
    cross = perpendicular @ U.T
    correction = -U @ G @ U.T - cross - cross.T + K @ G @ K.T
    return scale * ((correction + correction.T) / 2)


def pairwise_sines(unit_columns):
    """Unsigned sines from the product of the sum and difference norms."""
    left = unit_columns[:, :, None]
    right = unit_columns[:, None, :]
    differences = np.linalg.norm(left - right, axis=0)
    sums = np.linalg.norm(left + right, axis=0)
    return np.minimum(1.0, differences * sums / 2)


def construct(lam, raw, alpha, beta):
    n, m = raw.shape
    k = m - 1
    Q = raw / np.linalg.norm(raw, axis=0)
    T, Tb, R, Uall, A0, E = benchmark_lift(lam, Q, alpha, beta)
    U = Uall[:, :k]
    Delta = -E @ U.T - U @ E.T + U @ (U.T @ E) @ U.T
    # The formula is symmetric in exact arithmetic. Retain its unsymmetrized
    # form for the symmetry check, then remove numerical skew for eigvalsh.
    symmetry_error = np.linalg.norm(Delta - Delta.T, 2)
    B = A0 + (Delta + Delta.T) / 2
    F = lam[:, None] * Q[:, :k] - Q @ Tb
    M = (Tb @ R[:k, :k] - R @ Tb)[:k]
    f = float(np.max(np.linalg.norm(F, axis=0)))
    p = float(np.max(np.abs(beta * np.sum(Q[:, :-1] * Q[:, 1:], axis=0))))
    mu = float(np.sqrt(4*k*p*p + 2*k*(k-1)*f*f))
    Fn = float(np.linalg.norm(F, 2))
    Mnorm = float(np.linalg.norm(M, 2))
    Ek = np.sqrt(sum((2*Fn+4*(2*r+1)*np.sqrt(k)*Mnorm)**2 for r in range(k)) + 16*(k**3)*(Mnorm**2))
    bound = (2/np.sqrt(3))*Ek
    coarse_bound = (4/np.sqrt(3))*k*(f + 2*np.sqrt((4*k*k+3*k-1)/3)*mu)
    G = U.T @ E
    G = 0.5 * (G + G.T)
    E_perp = E - U @ G
    sigma = float(np.linalg.norm(G, 2))
    rho_perp = float(np.linalg.norm(E_perp, 2))
    cert_sigma_rho = 0.5 * (sigma + float(np.sqrt(sigma*sigma + 4*rho_perp*rho_perp)))
    cert_sharp_E = float((2/np.sqrt(3)) * np.linalg.norm(E, 2))
    # Reduced norm diagnostics use a private high-precision context. The
    # binary64 ambient matrix remains a separate, explicitly labelled check.
    from lanczos_experiments import reduced_perturbation_norms
    reduced = reduced_perturbation_norms(np.diag(lam), raw, alpha, beta, dps=80)
    reduced_Delta_error = abs(reduced['diagnostic_norm_Delta_zero_block_2']
                              - float(np.linalg.norm(Delta, 2)))
    bvals = np.linalg.eigvalsh(B)
    distances = np.min(np.abs(bvals[:, None] - lam[None, :]), axis=1)
    diagnostics = {
        "n": n, "k": k, "dimension_of_B": n*m,
        "norm_A": float(np.max(np.abs(lam))),
        "max_column_norm_squared_error": float(np.max(np.abs(np.sum(raw**2, axis=0)-1))),
        "gram_loss": float(np.linalg.norm(Q.T@Q-np.eye(m), 2)),
        "local_f": f, "local_p": p, "norm_F": Fn, "norm_M": Mnorm,
        "bound_M_from_f_p": mu,
        "norm_E": float(np.linalg.norm(E, 2)),
        "norm_Delta": float(np.linalg.norm(Delta, 2)),
        "diagnostic_sigma_rho": float(cert_sigma_rho),
        "diagnostic_2_over_sqrt3_norm_E": cert_sharp_E,
        "diagnostic_local_errors": float(bound),
        "diagnostic_local_coarse": float(coarse_bound),
        "reduced_2k_Delta_error": reduced_Delta_error,
        "spectral_max_distance": float(np.max(distances)),
        "lift_orthogonality_error": float(np.linalg.norm(Uall.T@Uall-np.eye(m), 2)),
        "lift_recurrence_error": float(np.linalg.norm(B@U-Uall@Tb, 2)),
        "sum_projection_error": float(np.linalg.norm(Uall.reshape(m, n, m).sum(axis=0)-Q, 2)),
        "Delta_symmetry_error": float(symmetry_error),
    }
    diagnostics["high_precision_reduced"] = reduced
    diagnostics["finite_operator"] = "original GA zero complementary block"
    assert diagnostics["lift_orthogonality_error"] < 2e-12
    assert diagnostics["lift_recurrence_error"] < 2e-10
    assert diagnostics["sum_projection_error"] < 2e-12
    assert diagnostics["norm_Delta"] <= cert_sigma_rho + 2e-10
    assert diagnostics["norm_Delta"] <= cert_sharp_E + 2e-10
    assert reduced_Delta_error < 2e-12
    assert Mnorm <= mu + 2e-10
    assert diagnostics["spectral_max_distance"] <= diagnostics["norm_Delta"] + 2e-10
    assert diagnostics["norm_Delta"] <= bound + 2e-10
    assert bound <= coarse_bound + 2e-10
    return Q, T, B, diagnostics


def plot_benchmark_figure(lam, raw, Q, alpha, beta, theta, Y, delta_cert, out_dir):
    lam_f = lam.astype(float)
    raw_f = raw.astype(float)
    Q_f = Q.astype(float)
    alpha_f = alpha.astype(float)
    beta_f = beta.astype(float)
    _, m = raw_f.shape
    k = m - 1

    # Norm-optimal lifted matrix B_opt = A_0 + Delta_opt for cluster spectrum comparison
    T, Tb, _, Uall, A0, E = benchmark_lift(lam_f, Q_f, alpha_f, beta_f)
    correction = norm_preserving_correction(Uall[:, :k], E)
    beigs = np.linalg.eigvalsh(A0 + correction)

    # Step k=24 raw physical Ritz vectors \widehat x_r = \widehat Q_k y^{(r)} and angle bounds
    X_raw = raw_f[:, :k] @ Y
    norms_raw = np.linalg.norm(X_raw, axis=0)
    Z_raw = X_raw / norms_raw
    zeta_k = beta_f[-1] * np.abs(Y[-1, :])
    converged = zeta_k < 1e-3
    arriving = zeta_k > 0.05
    F_raw = lam_f[:, None] * raw_f[:, :k] - raw_f @ Tb
    d_m = float(np.linalg.norm(raw_f[:, k]))
    nearest_idx = np.argmin(np.abs(lam_f[:, None] - theta[None, :]), axis=0)
    sin_angles = np.array([
        np.linalg.norm(np.delete(Z_raw[:, r], nearest_idx[r])) for r in range(k)
    ])
    gamma_sep = np.array([
        np.min(np.abs(np.delete(lam_f, nearest_idx[r]) - theta[r])) for r in range(k)
    ])
    bound_raw = np.minimum(
        1.0,
        (np.linalg.norm(F_raw @ Y, axis=0) + zeta_k * d_m) / (norms_raw * gamma_sep),
    )

    # Step-by-step trajectory j = 1..k
    gram_steps = []
    extra_band_counts = []
    traj_by_eig = {100.0: [], 50.0: [], 35.0: []}
    for j in range(1, k + 1):
        th_j = np.linalg.eigvalsh(T[:j, :j])
        gram_steps.append(float(np.linalg.norm(Q_f[:, :j].T @ Q_f[:, :j] - np.eye(j), 2)))
        extras = 0
        for target in traj_by_eig:
            shifts = np.abs(th_j - target)
            extras += max(np.count_nonzero(shifts <= delta_cert) - 1, 0)
            for distance in shifts[shifts < 2.5]:
                traj_by_eig[target].append((j, distance))
        extra_band_counts.append(extras)

    # 11 cluster Ritz vectors near {20, 35, 50, 100}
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

    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10,
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.3,
        "ytick.labelsize": 8.3,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "svg.fonttype": "none",
    })

    fig, axes = plt.subplots(2, 2, figsize=(10.4, 6.8))

    # Panel (a): Orthogonality loss and cluster distances
    ax = axes[0, 0]
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    steps = np.arange(1, k + 1)
    ax2.step(steps, gram_steps, where="post", color="#6a4c93", lw=1.9, ls="--", alpha=0.9,
             label=r"$\|Q_j^T Q_j - I_j\|_2$")
    ax2.step(steps, extra_band_counts, where="post", color="#333333", lw=1.3, ls=":",
             label="Extra Ritz values in bands")
    ax2.set_ylabel("Gram defect or extra Ritz count", fontsize=8.8)
    ax2.set_yticks([0, 1, 2, 3, 4])
    ax2.set_ylim(-0.15, 5.5)
    ax.axhspan(2e-7, delta_cert, color="#d9eddf", alpha=0.55, zorder=0,
               label=r"Certified band $|\theta-\lambda_i|\leq\delta$")
    ax.axhline(delta_cert, color="#2c7b52", lw=1.0, ls=":")
    palette = {
        100.0: ("#b5382a", "o", r"$\lambda_{12}=100$"),
        50.0:  ("#1f6f9b", "s", r"$\lambda_{11}=50$"),
        35.0:  ("#d17c1d", "^", r"$\lambda_{10}=35$"),
    }
    for eigval, (col, mk, lbl) in palette.items():
        pts = traj_by_eig[eigval]
        js = [p[0] for p in pts]
        ds = [p[1] for p in pts]
        ax.semilogy(js, ds, linestyle="none", marker=mk, ms=4.2, color=col, alpha=0.88, label=lbl, zorder=3)
    ax.set_xlim(0.5, 24.6)
    ax.set_xticks([1, 4, 8, 12, 16, 20, 24])
    ax.set_ylim(3e-7, 8e2)
    ax.set_xlabel(r"Lanczos step $j$")
    ax.set_ylabel(r"Cluster distance $|\theta_\ell^{(j)} - \lambda_i|$")
    ax.set_title("(a) Orthogonality loss and cluster distances")
    ax.grid(alpha=0.22, which="major")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, fontsize=7.1, ncol=2, loc="upper left", framealpha=0.92, columnspacing=0.8)

    # Panel (b): Zoomed Plato's cave bands vs. spec(B_opt)
    ax = axes[0, 1]
    y_levels = np.arange(len(cluster_targets))
    ax.axvspan(-delta_cert * 1e6, delta_cert * 1e6, color="#eef7f0", alpha=0.55, zorder=0)
    ax.axvline(0.0, color="#4b5563", lw=0.9, ls=":", zorder=1)
    added_b = False
    shown_classes = set()
    for idx, L in enumerate(cluster_targets):
        b_sh = (beigs[np.abs(beigs - L) < 1e-3] - L) * 1e6
        b_nz = b_sh[np.abs(b_sh) > 1e-4]
        ax.scatter(b_nz, np.full_like(b_nz, idx - 0.15), marker="D", s=28, color="#216e9a", alpha=0.88,
                   label=(r"Shifted $\mathrm{spec}(B_{\mathrm{opt}})$" if not added_b else None), zorder=3)
        added_b = True
        r_idx = [r for r in range(k) if abs(theta[r] - L) < 1e-2]
        for r in r_idx:
            sh = (theta[r] - L) * 1e6
            if abs(sh) <= 12.2:
                if converged[r]:
                    label = r"Ritz ($\zeta<10^{-3}$)"
                    marker, color = "o", "#b5382a"
                else:
                    label = r"Ritz ($\zeta\geq10^{-3}$)"
                    marker, color = "X", "#d97706"
                ax.scatter([sh], [idx + 0.15], marker=marker, s=40, color=color,
                           label=label if label not in shown_classes else None, zorder=4)
                shown_classes.add(label)
            else:
                side = np.sign(sh)
                ax.annotate(
                    f"{sh:+.1f}\n($\\zeta={zeta_k[r]:.2g}$)",
                    xy=(side * 11.9, idx + 0.15), xytext=(side * 10.8, idx + 0.24),
                    ha="left" if sh < 0 else "right", fontsize=7.1, color="#b45309",
                    arrowprops=dict(arrowstyle="->", color="#d97706", lw=1.1),
                )
    ax.text(11.8, -0.43, rf"Certified band: $\pm\delta = \pm {delta_cert * 1e6:.1f}\times 10^{{-6}}$",
            ha="right", fontsize=7.3, color="#2c7b52")
    ax.set_yticks(y_levels, [rf"$\lambda_{{{9 + i}}}={int(L)}$" for i, L in enumerate(cluster_targets)])
    ax.set_xlim(-12.2, 12.2)
    ax.set_ylim(-0.55, 4.15)
    ax.set_xlabel(r"Microscopic shift $(\theta - \lambda_i)\times 10^6$ inside band")
    ax.set_title(r"(b) Zoomed Plato's cave bands vs. $\mathrm{spec}(B_{\mathrm{opt}})$")
    ax.grid(alpha=0.25, axis="x")
    ax.legend(fontsize=7.4, ncol=2, loc="upper center", framealpha=0.92)

    # Panel (c): Pairwise shadow angle sin angle(\widehat x_r, \widehat x_s)
    ax = axes[1, 0]
    norm_log = mcolors.LogNorm(vmin=1e-8, vmax=1.0)
    mesh = ax.pcolormesh(sin_dense, norm=norm_log, cmap="YlGnBu_r", rasterized=False, zorder=1)
    for diag_i in range(len(cluster_indices)):
        ax.add_patch(Rectangle((diag_i, diag_i), 1.0, 1.0, facecolor="#e5e7eb", edgecolor="none", zorder=2))
    ax.set_aspect("equal")
    ax.invert_yaxis()
    cuts = np.cumsum([0, *cluster_sizes])
    for c0, c1 in zip(cuts[:-1], cuts[1:]):
        ax.plot([c0, c1, c1, c0, c0], [c0, c0, c1, c1, c0], color="#111827", lw=1.15, zorder=3)
    short_labels = [
        f"{int(lam_f[nearest_idx[r]])}{'*' if arriving[r] else ''}" for r in cluster_indices
    ]
    ticks = np.arange(len(cluster_indices)) + 0.5
    ax.set_xticks(ticks, short_labels, rotation=45, ha="right", fontsize=7.8)
    ax.set_yticks(ticks, short_labels, fontsize=7.8)
    ax.set_xlabel(r"Cluster Ritz vector (*: arriving, $\zeta>0.05$; gray diag $=0$)", fontsize=8.0)
    ax.set_title(r"(c) Pairwise shadow angle $\sin\angle(\widehat x_r,\widehat x_s)$")
    cbar = fig.colorbar(mesh, ax=ax, shrink=0.86, pad=0.03)
    cbar.solids.set_rasterized(False)
    cbar.set_label(r"$\sin\angle(\widehat x_r,\widehat x_s)=\sqrt{1-(z_r^T z_s)^2}$", fontsize=8.1)

    # Panel (d): Shadow eigenvector accuracy vs. raw-column Ritz bound
    ax = axes[1, 1]
    rng_offsets = {}
    xs, ys_meas, ys_bnd = [], [], []
    for r in range(k):
        i = nearest_idx[r] + 1
        cnt = sum(1 for rr in range(k) if nearest_idx[rr] == nearest_idx[r])
        seen = rng_offsets.get(i, 0)
        rng_offsets[i] = seen + 1
        offset = (seen - 0.5 * (cnt - 1)) * 0.18
        xs.append(i + offset)
        ys_meas.append(max(sin_angles[r], 1e-9))
        ys_bnd.append(max(bound_raw[r], 1e-9))
    xs = np.array(xs)
    ys_meas = np.array(ys_meas)
    ys_bnd = np.array(ys_bnd)
    for x0, ym, yb in zip(xs, ys_meas, ys_bnd):
        ax.plot([x0, x0], [ym, yb], color="#9ca3af", lw=0.9, zorder=1)
    ax.semilogy(xs[converged], ys_meas[converged], "o", ms=4.9, color="#1d4ed8",
                label=r"Measured $\sin\angle(\widehat x_r,v_i)$ ($\zeta<10^{-3}$)", zorder=3)
    ax.semilogy(xs[~converged], ys_meas[~converged], "X", ms=5.4, color="#d97706",
                label=r"Ritz ($\zeta\geq10^{-3}$)", zorder=3)
    ax.semilogy(xs, ys_bnd, "^", ms=4.5, mfc="none", mec="#b5382a", mew=1.1,
                label="Raw-column Ritz bound", zorder=4)
    ax.axvspan(8.55, 12.45, color="#eff6ff", alpha=0.7, zorder=0)
    sizes = ", ".join(str(count) for count in cluster_sizes)
    ax.text(10.5, 2.2e-9, rf"Counts within $10^{{-2}}$" + f"\n({sizes})", ha="center", fontsize=7.4, color="#1e40af")
    ax.set_xticks(range(1, 13))
    ax.set_xlim(0.4, 12.6)
    ax.set_ylim(1e-9, 2.2)
    ax.set_xlabel(r"Nearest physical eigenvalue index $i$ (all $24$ Ritz pairs)")
    ax.set_ylabel(r"Physical eigenvector error $\sin\angle(\widehat x_r,v_i)$")
    ax.set_title("(d) Shadow eigenvector accuracy vs. bound")
    ax.grid(alpha=0.22, which="major")
    ax.legend(fontsize=7.2, loc="lower left", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(out_dir / "lanczos_ghosts.pdf", bbox_inches="tight")
    svg_path = out_dir / "lanczos_ghosts.svg"
    fig.savefig(svg_path, bbox_inches="tight")
    svg_path.write_text(svg_path.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    plt.close(fig)


def main():
    lam = np.array([1,2,3,4,5,7,10,15,20,35,50,100], dtype=np.float32)
    parser = argparse.ArgumentParser()
    parser.add_argument('--from-npz', action='store_true', help='Preserve and analyze the recorded run')
    args = parser.parse_args()
    if args.from_npz:
        data = np.load(OUT/'lanczos_recorded_run.npz')
        lam, raw, alpha, beta = (data[x] for x in ('eigenvalues','stored_vectors','alpha','beta'))
    else:
        raw, alpha, beta = run_lanczos(lam, 24)
    Q, T, B, diagnostics = construct(lam, raw, alpha, beta)
    theta, Y = np.linalg.eigh(T)
    if not args.from_npz: np.savez(OUT/"lanczos_recorded_run.npz", eigenvalues=lam,
             stored_vectors=raw, normalized_vectors=Q,
             alpha=alpha, beta=beta, ritz_values=theta, ritz_coefficients=Y)
    X = raw[:, :24] @ Y
    norms = np.linalg.norm(X, axis=0)
    Z = X/norms
    residuals = np.linalg.norm(lam[:,None]*Z-Z*theta, axis=0)
    selected = np.where(np.abs(theta-35) < 1e-3)[0]
    assert len(selected) == 2
    overlap = float(abs(Z[:, selected[0]] @ Z[:, selected[1]]))
    diagnostics["duplicate_35_overlap"] = overlap
    diagnostics["duplicate_35_values"] = theta[selected].tolist()
    diagnostics["duplicate_35_residuals"] = residuals[selected].tolist()
    diagnostics["duplicate_35_raw_norms"] = norms[selected].tolist()
    diagnostics["ritz_values"] = theta.tolist()
    diagnostics["ritz_residuals"] = residuals.tolist()
    # The dense generic epsilon bound is intentionally pessimistic.
    u = 2.0**-24
    gamma = (len(lam)+2)*u/(1-(len(lam)+2)*u)
    eps = 6*gamma  # rho(A)=1 for this diagonal example.
    k = 24
    Ck = 64*k*k*(1+4*np.sqrt(2/3)*k*(k+1))
    diagnostics["kernel_epsilon_dense_bound"] = eps
    diagnostics["apriori_radius"] = float(Ck*eps*100)
    assert eps <= 1/(100*k)
    # Additional low-dimensional runs check different iteration counts,
    # including k>N. This is not a substitute for the algebraic proof.
    checks = []
    for n,k in [(3,2),(3,5),(6,4),(6,9),(10,14)]:
        ll=np.arange(1,n+1,dtype=np.float32)**2
        rr,aa,bb=run_lanczos(ll,k,seed=100+n+k)
        _,_,_,dd=construct(ll,rr,aa,bb)
        checks.append({key:dd[key] for key in ["n","k","lift_orthogonality_error","lift_recurrence_error","sum_projection_error"]})
    diagnostics["additional_checks"] = checks
    (OUT/"lanczos_validation.json").write_text(json.dumps(diagnostics, indent=2)+"\n", encoding="utf-8", newline="\n")
    rows=[]
    for i in selected:
        mant, exp = f"{residuals[i]:.4e}".split("e")
        rows.append(f"{theta[i]:.10f} & {norms[i]:.6f} & ${mant}\\cdot10^{{{int(exp)}}}$ \\\\")
    (OUT/"duplicate_table.tex").write_text("\n".join(rows)+"\n", encoding="utf-8", newline="\n")
    cert_path = OUT / "lanczos_geometry_certificates.json"
    delta_cert = (
        float(json.loads(cert_path.read_text(encoding="utf-8"))["certified_discrete_radius"])
        if cert_path.exists()
        else 3.66e-5
    )
    plot_benchmark_figure(lam, raw, Q, alpha, beta, theta, Y, delta_cert, OUT)
    print(json.dumps({k:v for k,v in diagnostics.items() if k not in ["ritz_values","ritz_residuals"]},indent=2))


if __name__ == "__main__":
    main()
