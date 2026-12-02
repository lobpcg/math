# Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations

Self-contained SIMAX manuscript, 60-digit interval primal–dual SDP certification code, archived SDP witness matrices, Stiefel optimization code, and preserved binary32 benchmark trajectories for **"Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations"** (Andrew V. Knyazev).

## Overview of Main Results

- **Finite-sheet Stiefel parametrization (§2):** Parametrizes all $m$-sheet lifts compatible with the uniform block-sum observation map $D_{\mathrm{opt}}$ ($\kappa=\sqrt{m}$) via the Stiefel manifold, splitting the lifted residual orthogonally into fixed physical and free dark-subspace parts (Theorem 2.1), and exhibits an explicit closed-form $N=2, k=1$ lift achieving $\sqrt{(5-\sqrt{5})/4}\approx 0.831 < 1=\alpha_{\mathrm{opt}}$ at $\kappa=\sqrt{2}$ (Proposition 2.2).
- **Exact global SDP, $m$-sheet attainment (including fixed start), shift rigidity, and duality (§3):** Reduces the global minimum backward error over all admissible frames and core-aligned observation maps at budget $\kappa\ge\|Q\|_2$ to an exact finite-dimensional SDP (Theorem 3.1). Whenever $s\ge 2$, every dark Gram block $X_i$ of a trace-minimal optimal tuple drops rank, proving that fixed $D_{\mathrm{opt}}$ on $m$ sheets already attains the global optimum $\sqrt{t_{\sqrt{m}}}$ with zero gap while $\alpha_{\mathrm{tri}}$ is attained on $k=m-1$ sheets (Corollary 3.2; attainment also holds at $s=1$ for $N\ge 2$, Remark 3.6). Reviewing the fixed-$D_{\mathrm{opt}}$ shift-rigidity property of the companion manuscript (Proposition 3.3), we prove its fixed-$D_{\mathrm{opt}}$ hypothesis is sharp via a 4D variable-$D$ shift-preserving family achieving $\varepsilon/\sqrt{2}<\varepsilon$ at $\kappa=\sqrt{2}$. Proposition 3.4 proves strong duality for all $\kappa\ge\|Q\|_2$ and global optimality of Proposition 2.2 for all $\kappa\ge 1$. Proposition 3.5 gives the exact affine SDP characterization ($e_1^T S_i e_1 = \|\Pi_i q_1\|_2^2$) under a fixed canonical start $\phi_1=e_1\otimes q_1$ and proves via last-coordinate rank reduction that it is likewise attained on the original $m$ sheets by fixed $D=c^T\otimes I_N$ for any $c\in\mathbb{R}^m$ with $c_1=1$ and $\|c\|_2=\kappa$ (including $D_{\mathrm{opt}}$ at $\kappa=\sqrt{m}$), yielding an immediate bright/dark proof that $\sqrt{t_{\sqrt{2}}^{\mathrm{fs}}}=\sqrt{2-\sqrt{2}}\approx 0.765<1$ on the 3D example (Remark 3.6).
- **Quantitative large-$\kappa$ convergence (§4):** Establishes explicit $O(\kappa^{-1})+O(\kappa^{-2})$ convergence to $\alpha_{\mathrm{tri}}$ for all $\kappa\ge\|Q\|_2$, sharpening to $O(\kappa^{-2})$ when $\alpha_{\mathrm{tri}}>0$ (Theorem 4.1), with explicit-constant sharpness witnesses for all terms including a sharp $3\times 3$ exact-radical zero-residual witness (Remark 4.2).
- **Interval-certified numerical brackets and sharp block sheet counts (§5–§6):** SVD-congruence preconditioned `CLARABEL` (`CVXPY`) solves paired with 60-digit `mpmath.iv` outward ball-arithmetic certification on exact unit-normalized archived `stored_vectors` (including rank-preserving Sylvester-corrected $m$-sheet primal upper bounds) guarantee $>53.8\%$ reduction on $N=6, k=10$ and $>56.7\%$ on the 24-step benchmark, tightening the 24-step ratio over certified $\underline{\alpha}_{\mathrm{sv}}$ from $2.50\times$ down to $[1.078,1.080]\times$. Proposition 6.1 settles the worst-case block Lanczos sheet counts over algebraic inputs ($s\ge 2$, minimum multiplicity $r=\min_i m_i$, full-row-rank trailing block, $K$ processed columns): $1+\lceil K/r\rceil$ sheets suffice and are worst-case necessary for scaled uniform observation at $\kappa>1$ ($1$ sheet at $\kappa=1$; $\lceil K/r\rceil$ without observation).

## Repository Structure

### Manuscript and Bibliography
- `stiefel_tighter_lifts.tex` / `.pdf` — arXiv-ready SIMAX manuscript (14 pages; `final` mode active with a commented `review` line for SIMAX journal submission).
- `stiefel_tighter_lifts.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (6 entries with MathSciNet journal abbreviations, cited 1-to-1; companion pinned to commit `336e0f47`) and SIAM class/style files.

### Verification Code, Saved Certificates, and Tests
- `verify_stiefel_tighter_lifts.py` — Self-contained Python verification driver (compatible with `mpmath>=1.3.0` via explicit positive matrix indexing) checking:
  - Theorem 2.1, Proposition 2.2, Proposition 3.3, Proposition 3.4(ii), Proposition 3.5, Remark 3.6, and Proposition 6.1: analytic $2\times 2$ global optimality across $\kappa\in\{1,\sqrt{2},2,5,\infty\}$, 4D variable-$D$ shift-preserving tighter-lift family, exact 3D fixed-start lift, affine SDP, and constructive $m$-sheet realizations at $\kappa\in\{\sqrt{2},2\}$, exact-kernel boundary singular-$R_\kappa$ SDP ($\kappa=\sqrt{3/2}$, $\mathrm{rank}\,R_\kappa=1<2$, kernel $[1,1]^T$), adversarial singular-budget regression ($Q=[e_1,e_1]$ at exact rational $\kappa^2\in\{2-10^{-40},2,2+10^{-40}\}$), and sharp block sheet-count constructions at $(K,r)=(2,1)$ and $(5,2)$.
  - Theorem 4.1 and Remark 4.2: sharp $3\times 3$ zero-residual witness certified directly from the exact radicals (algebraic $F=0$) in 60-digit `mpmath.iv` across $\kappa\in\{2,5,10,\infty\}$.
  - Section 5 (Table 1): Schatten-$20$ polar-retraction L-BFGS-B candidates and SVD-congruence preconditioned `CLARABEL` (`CVXPY`) primal–dual SDP brackets independently certified in 60-digit `mpmath.iv` outward ball arithmetic on exact unit-normalized archived `stored_vectors` (rigorous $R_\kappa$ feasibility/rank classification rejecting infeasible budgets and requiring verified exact rational kernels for singular $R_\kappa$, interval-certified $\alpha_{\mathrm{opt}}$ and $\underline{\alpha}_{\mathrm{sv}}$, required verified shifted dual slack checks $C_i Z C_i^T - Y_{\mathrm{feas}} - s_{\mathrm{lb}} I_m \succ 0$ with $s_{\mathrm{lb}}\ge 1.0\times 10^{-18}$, exact normalized weak-duality ratio, pure outward-interval Sylvester bounds on rank-preserving $m$-sheet factors $\widetilde{F}_i = F_i S^{-1/2} R_\kappa^{1/2}$, and outward-rounded squared/unsquared binary64 + 25-digit decimal strings verified after JSON round-trip) on preserved `N=6, k=10` and `24-step` benchmarks plus a live `N=6, k=10` sanity check.
- `stiefel_tighter_lifts_verification.json` — Complete machine-readable certified brackets, 25-digit outward decimal strings (`exact_outward_strings`), witness SHA-256 hashes, NPZ provenance, and structured `blas_backend` metadata.
- `test_stiefel_tighter_lifts.py` — 9-test `unittest` suite checking strict local data resolution (raising `FileNotFoundError` when missing), SHA-256 manifest integrity, 6-entry bibliography consistency, 14-page vector-only PDF structure, saved interval-SDP strict inequalities, independent directional witness replay from `data/sdp_witnesses.npz`, all analytic examples/counterexamples, adversarial singular budgets ($\kappa^2\in\{2-10^{-40},2,2+10^{-40}\}$), dual-margin loop-exhaustion fault injection, squared-endpoint mutation detection in saved replay, and cross-BLAS live L-BFGS-B admissibility/improvement bounds.

### Preserved Input Data, Witnesses, and Metadata
- `data/` — Strictly local archives read by `verify_stiefel_tighter_lifts.py`:
  - `n6_k10_recorded_run.npz` and `lanczos_recorded_run.npz` — Both preserved binary32 benchmark trajectories including raw `stored_vectors`.
  - `sdp_witnesses.npz` — Exact float64 primal–dual SDP witness matrices $(Z, Y_{\mathrm{feas}}, F_i)$ for deterministic independent replay (`--verify-saved-witnesses`).
- `requirements.txt` — Python dependencies (`numpy`, `scipy`, `cvxpy`, `clarabel`, `mpmath`, `PyMuPDF`).
- `SHA256SUMS.txt` — SHA-256 checksums for all 14 files in this bundle (excluding the manifest itself), verified by `test_stiefel_tighter_lifts.py`.
- `.gitignore` — Excludes Python bytecode and temporary LaTeX build files.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, strict data, checksum, PDF, witness-replay, adversarial, and cross-BLAS tests (~10 s)
python -m unittest discover -v

# 2. Fast verification of analytic witnesses/counterexamples and Stiefel L-BFGS-B (~1.5 s)
python verify_stiefel_tighter_lifts.py --fast

# 3. Independently replay all four 60-digit mpmath.iv certificates directly from ./data/sdp_witnesses.npz (~45 s)
python verify_stiefel_tighter_lifts.py --verify-saved-witnesses

# 4. Full regeneration from scratch into a fresh output directory (preserves tracked manifest files, ~105 s)
#    Set OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 for deterministic BLAS diagnostics
python verify_stiefel_tighter_lifts.py --out-dir /tmp/stiefel_regen
python verify_stiefel_tighter_lifts.py --verify-saved-witnesses --out-dir /tmp/stiefel_regen
```

### Rebuilding the Manuscript PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex stiefel_tighter_lifts.tex
bibtex stiefel_tighter_lifts
pdflatex stiefel_tighter_lifts.tex
pdflatex stiefel_tighter_lifts.tex
pdflatex stiefel_tighter_lifts.tex
pdflatex stiefel_tighter_lifts.tex
```

(A clean build from scratch can require four post-BibTeX `pdflatex` passes—five total—for SIAM cross-reference metadata to settle with zero rerun notices.) For SIMAX journal submission in review mode, toggle the `\documentclass` line at the top of `stiefel_tighter_lifts.tex` from `final` to `review`.

## Companion Work in This Series

- [`../Backward_error_improved/`](../Backward_error_improved/) — *Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters* (main SIMAX manuscript).
- [`../Plato's_cave/`](../Plato%27s_cave/) — *Repeated Lanczos Eigenvectors as Reflections in Plato's Cave* ([arXiv:2612.00429](https://arxiv.org/abs/2612.00429), [DOI: 10.48550/arXiv.2612.00429](https://doi.org/10.48550/arXiv.2612.00429)).
- [`../Sheet_tail_bounds/`](../Sheet_tail_bounds/) — *A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses*.
- [`../Stein_horizon_growth/`](../Stein_horizon_growth/) — *Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors*.

## How to Cite

If you use this manuscript, code, or archived witnesses, please cite the BibTeX entry below (uncomment and update the `eprint`/`doi` fields once the arXiv identifier is assigned; for the precursor lifted-reflection framework, see [arXiv:2612.00429](https://arxiv.org/abs/2612.00429)):

```bibtex
@misc{Knyazev2026StiefelTighterLifts,
  author        = {Andrew V. Knyazev},
  title         = {Stiefel parametrization, exact semidefinite characterization, and certified tighter lifted backward-error realizations},
  howpublished  = {Preprint and reproducible software bundle},
  year          = {2026},
  % eprint      = {XXXX.XXXXX},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  % doi         = {10.48550/arXiv.XXXX.XXXXX},
  url           = {https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Stiefel_tighter_lifts}
}
```

## AI Assistance Disclosure and License

Portions of the literature checks, LaTeX editing, proof auditing, and Python verification scripts were prepared with the assistance of AI tools under the author's direction. The author reviewed, verified, and takes full responsibility for all mathematical results, proofs, code, and reported data.

- **Source Code:** Licensed under the [MIT License](../../LICENSE).
- **Manuscript (`.tex`, `.pdf`):** Copyright © 2026 Andrew V. Knyazev. All rights reserved. Provided for personal and academic reading; redistribution or modification requires permission.
