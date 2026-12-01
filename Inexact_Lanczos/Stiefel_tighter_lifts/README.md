# Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations

Self-contained SIMAX manuscript, 60-digit interval-Cholesky primal–dual SDP certification code, Stiefel optimization code, and preserved binary32 benchmark trajectories for **"Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations"** (Andrew V. Knyazev).

## Overview of Main Results

- **Finite-sheet Stiefel parametrization (§2):** Parametrizes all $m$-sheet lifts compatible with the uniform block-sum observation map $D_{\mathrm{opt}}$ ($\kappa=\sqrt{m}$) via the Stiefel manifold, splitting the lifted residual orthogonally into fixed physical and free dark-subspace parts (Theorem 2.1), and exhibits an explicit closed-form $N=2, k=1$ lift achieving $\sqrt{(5-\sqrt{5})/4}\approx 0.831 < 1=\alpha_{\mathrm{opt}}$ at $\kappa=\sqrt{2}$ (Proposition 2.2).
- **Exact global SDP, zero-gap minimal-sheet attainment, and shift rigidity (§3):** Reduces the global minimum backward error over all admissible frames and core-aligned observation maps at budget $\kappa\ge\|Q\|_2$ to an exact finite-dimensional SDP (Theorem 3.1). Whenever $s\ge 2$, a trace-minimal optimal Gram tuple drops rank in every eigenspace, proving that fixed $D_{\mathrm{opt}}$ on $m$ sheets already attains the global optimum $\sqrt{t_{\sqrt{m}}}$ with zero gap while $\alpha_{\mathrm{tri}}$ is attained on $k=m-1$ sheets (Corollary 3.2). Conversely, preserving the unilateral sheet shift $\mathcal{S}\Phi_+=\Phi_+ K$ uniquely fixes Paige and Chen's frame $\Phi_{\mathrm{opt}}$ (Proposition 3.3). Proposition 3.4 gives an explicit weak-duality certificate proving global optimality of Proposition 2.2 for all $\kappa\ge 1$, and Remark 3.5 contrasts variable-start vs. fixed-start lifts via an explicit $N=3, k=1$ witness achieving $\sqrt{2-\sqrt{2}}\approx 0.765<1$ with both $\phi_1=(e_1,0)$ and $D_{\mathrm{opt}}$ fixed.
- **Quantitative large-$\kappa$ convergence (§4):** Establishes explicit $O(\kappa^{-1})+O(\kappa^{-2})$ convergence to $\alpha_{\mathrm{tri}}$ for all $\kappa\ge\|Q\|_2$, sharpening to $O(\kappa^{-2})$ when $\alpha_{\mathrm{tri}}>0$ (Theorem 4.1), with a sharp $3\times 3$ zero-residual witness ($F=0$, $\alpha_{\mathrm{tri}}=0$, $\alpha(\kappa)=\Omega(\kappa^{-2})>0$; Remark 4.2).
- **Interval-certified numerical brackets (§5–§6):** SVD-congruence preconditioned `CLARABEL` (`CVXPY`) solves paired with 60-digit `mpmath.iv` outward ball-arithmetic certification cut single-precision benchmark backward errors by over half ($53.9\%$ on $N=6, k=10$ and $56.7\%$ on the 24-step benchmark, tightening the 24-step ratio over $\underline{\alpha}_{\mathrm{sv}}$ from $2.50\times$ down to $[1.078,1.080]\times$).

## Repository Structure

### Manuscript and Bibliography
- `stiefel_tighter_lifts.tex` / `.pdf` — arXiv-ready SIMAX manuscript (11 pages; `final` mode active with a commented `review` line for SIMAX journal submission).
- `stiefel_tighter_lifts.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (6 entries with MathSciNet journal abbreviations, cited 1-to-1) and SIAM class/style files.

### Verification Code, Saved Certificates, and Tests
- `verify_stiefel_tighter_lifts.py` — Self-contained Python verification driver checking:
  - Theorem 2.1, Proposition 2.2, Proposition 3.4(ii), and Remark 3.5: analytic $2\times 2$ global optimality across $\kappa\in\{1,\sqrt{2},2,5,\infty\}$ and exact 3D fixed-start, fixed-observation tighter-lift witness ($\sqrt{2-\sqrt{2}}\approx 0.765$).
  - Theorem 4.1 and Remark 4.2: sharp $3\times 3$ zero-residual witness across $\kappa\in\{2,5,10,\infty\}$.
  - Section 5 (Table 1): Schatten-$20$ polar-retraction L-BFGS-B candidates and SVD-congruence preconditioned `CLARABEL` (`CVXPY`) primal–dual SDP brackets independently certified in 60-digit `mpmath.iv` outward ball arithmetic (interval Cholesky / Sylvester-inertia SPD verification on dual slacks, exact normalized weak-duality ratio without $\mathrm{tr}(Z)=1$ rounding gap, exact primal remainder absorption $W_{\mathrm{rem}}\succ 0$, and outward-rounded binary64 + 25-digit decimal string endpoints verified after JSON round-trip) on preserved `N=6, k=10` and `24-step` benchmarks plus a live `N=6, k=10` sanity check.
- `stiefel_tighter_lifts_verification.json` — Complete machine-readable certified brackets, 25-digit outward decimal strings (`exact_outward_strings`), certificate SHA-256 hashes, NPZ provenance, and structured `blas_backend` metadata.
- `test_stiefel_tighter_lifts.py` — 6-test `unittest` suite checking preserved local data resolution (raising `FileNotFoundError` when missing), SHA-256 manifest integrity, 6-entry bibliography consistency, 11-page vector-only PDF structure, saved interval-SDP strict inequalities and outward strings, exact 3D fixed-start witness, and fast live-suite regression.

### Preserved Input Data and Metadata
- `data/` — Both preserved binary32 benchmark trajectories read strictly from `./data/` (`n6_k10_recorded_run.npz` and `lanczos_recorded_run.npz`).
- `requirements.txt` — Python dependencies (`numpy`, `scipy`, `cvxpy`, `clarabel`, `mpmath`, `PyMuPDF`).
- `SHA256SUMS.txt` — SHA-256 checksums for all files in this bundle (excluding the manifest itself), verified by `test_stiefel_tighter_lifts.py`.
- `.gitignore` — Excludes Python bytecode and temporary LaTeX build files.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, strict data, checksum, PDF, saved-SDP, and fast live tests (~2 s)
python -m unittest discover -v

# 2. Fast verification of 2x2 dual, 3D fixed-start lift, 3x3 zero-F witness, and Stiefel L-BFGS-B (~1.5 s)
python verify_stiefel_tighter_lifts.py --fast

# 3. Full verification including CLARABEL + 60-digit mpmath.iv interval primal-dual certification (~90 s)
#    Set OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 for deterministic BLAS diagnostics
python verify_stiefel_tighter_lifts.py
```

### Rebuilding the Manuscript PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex stiefel_tighter_lifts.tex
bibtex stiefel_tighter_lifts
pdflatex stiefel_tighter_lifts.tex
pdflatex stiefel_tighter_lifts.tex
```

For SIMAX journal submission in review mode, toggle the `\documentclass` line at the top of `stiefel_tighter_lifts.tex` from `final` to `review`.

## Companion Work in This Series

- [`../Backward_error_improved/`](../Backward_error_improved/) — *Lifted Backward-Error Analysis of Finite-Precision Lanczos and the Geometry of Ghost Eigenvectors* (main SIMAX manuscript).
- [`../Plato's_cave/`](../Plato%27s_cave/) — *Repeated Lanczos Eigenvectors as Reflections in Plato's Cave*.
- [`../Sheet_tail_bounds/`](../Sheet_tail_bounds/) — *A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses*.
- [`../Stein_horizon_growth/`](../Stein_horizon_growth/) — *Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors*.

## Citation

```bibtex
@misc{Knyazev2026StiefelTighterLifts,
  author       = {Andrew V. Knyazev},
  title        = {Stiefel parametrization, exact semidefinite characterization, and certified tighter lifted backward-error realizations},
  year         = {2026},
  howpublished = {Preprint and reproducible software bundle, \url{https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Stiefel_tighter_lifts}}
}
```

## AI Assistance Disclosure and License

Portions of the literature checks, LaTeX editing, proof auditing, and Python verification scripts were prepared with the assistance of AI tools under the author's direction. The author reviewed, verified, and takes full responsibility for all mathematical results, proofs, code, and reported data.

- **Source Code:** Licensed under the [MIT License](../../LICENSE).
- **Manuscript (`.tex`, `.pdf`):** Copyright © 2026 Andrew V. Knyazev. All rights reserved. Provided for personal and academic reading; redistribution or modification requires permission.
