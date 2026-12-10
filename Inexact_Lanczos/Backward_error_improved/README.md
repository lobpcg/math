# Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters

Self-contained SIMAX manuscript, pure-vector figures, reproducible numerical verification suites, outward-rounded ball-arithmetic and exact-rational certificates, and preserved floating-point Lanczos trajectories for **"Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters"** (Andrew V. Knyazev).

## Overview of Main Results

- **Fixed-frame minimal lift and continuous-spectrum tail coupling (§2–§3):** Embeds any nonterminated $k$-step finite-precision symmetric Lanczos trajectory inside $\mathcal{H}_0 = \ell^2(\mathbb{N})\otimes\mathbb{R}^N$ with fixed spectrum-preserving core $\mathcal{A}_0 = I_{\ell^2}\otimes A$ and run-independent observation $D_{\mathrm{opt}}$ ($\kappa_{\mathrm{opt}}=\sqrt{k+1}$). Replacing Chen's zero-block perturbation $\Delta_0$ with Davis's norm-minimal symmetric completion achieves the fixed-frame minimum $\alpha_{\mathrm{opt}}=\|E\|_2\le\|\Delta_0\|_2$ at rank at most $2k$ (Theorem 3.1). Corollary 3.3 characterizes exactly when this fixed-frame minimum supports coupled continuous-spectrum realizations from prescribed tail densities (full width under finite endpoint inverse moments) with non-terminating continuation.
- **Model-independent lower bounds (§4):** Observation-independent Krylov singular-value ($\underline{\alpha}_{\mathrm{sv}}\ge\underline{\alpha}_{\mathrm{Ritz}}$) and minimal-polynomial ($P_{\min}$, $k\ge s$) floors (Theorems 4.1–4.2) certify run-specific near-optimality relative to the unrestricted infimum $\alpha_*$ over all admissible lifts, while the residual floor $\|F\|/\|D\|$ depends only on $\|D\|$.
- **Lifted geometry of ghost eigenvectors (§5):** Lifting entire $r$-eigenvalue Ritz clusters simultaneously avoids dividing by small physical ghost norms, proves proximity to a subspace of rank at most $m_i$, splits bright from canceling dark directions, and separates excited rank from angular recovery accuracy via bright SVD extraction (Lemma 5.1, Theorems 5.2–5.3, Corollary 5.4). On the constructive lift, unilateral sheet-shift symmetry yields conditional $r$-sheet saturation, squared-norm conservation near $r$, $\sqrt{r}$ bright-state amplification, a no-total-cancellation floor, and uniform/zero-sum bright–dark identification under small localization and sheet-tail defects (Theorem 5.6, Corollary 5.7, Theorems 5.8–5.9, Corollary 5.10, Theorem 5.11, and Remarks 5.12–5.13).
- **Variable-block extension and open problems (§6–§8):** Extends the minimal lift (preserving the trailing off-diagonal block), block $P_{\min}$ positivity floor, and conditional balanced $q$-sheet saturation for $r=qm_i$ to variable-block Lanczos (Theorems 6.1–6.2), validated by binary32 experiments and outward certificates (§7), followed by four open problems including an exact 3D fixed-start, fixed-observation tighter-lift counterexample (§8).

## Repository Structure

### Manuscript, Bibliography, and Vector Figures
- `simax_backward_error_lanczos.tex` / `.pdf` — arXiv-ready SIMAX manuscript (23 pages; `final` mode active with a commented `review` line for SIMAX journal submission).
- `references.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (17 entries with MathSciNet journal abbreviations, cited 1-to-1, including the precursor preprint [arXiv:2612.00429](https://arxiv.org/abs/2612.00429)) and SIAM journal class/style files.
- `horizon_and_spectra.pdf` — Figure 1: horizon growth on Greenbaum–Strakoš ($N=16$, $\rho=0.8$, $k\in\{16,32,64,128\}$, $\alpha_{\mathrm{opt}}/\underline{\alpha}_{\mathrm{sv}}\in[1.12,4.31]$) and normalized two-sided brackets across four challenging binary32 spectra.
- `ghost_sheet_structure.pdf` — Figure 2: lifted ghost-eigenvector geometry (sheet-filling cascade with sheet-5 energy $<5.5\times 10^{-11}$, $r$-sheet quantization, physical norm conservation and max-norm floor on Strakoš $k=128, r=17$, and bright SVD error bounds).

### Verification Code, Saved Output, and Self-Consistency Tests
- `verify_backward_error_lanczos.py` — Self-contained Python driver implementing all 8 experimental/verification suites and pure-vector figure generation:
  - **Suite 1:** 24-step binary32 benchmark (Theorem 3.1 fixed-frame Davis minimal lift vs. Chen $\Delta_0$, Corollary 3.3 exact-$\alpha_{\mathrm{opt}}$ continuous-spectrum coupling with 40-site finite-truncation Legendre and Chebyshev-II norm checks, outward-rounded `mpmath.iv` ball-arithmetic certificates exported as verified binary64 values and 25-significant-digit directed strings with JSON round-trip enclosure checks proving $0.36 < \|N_0^*\phi_{25}\|_2 < 0.38 < 1$, $8.08\times 10^{-6} < \alpha_* \le \alpha_{\mathrm{opt}} < 2.019\times 10^{-5}$, and $\alpha_{\mathrm{opt}}/\alpha_* < 2.50$, plus Theorems 4.1–4.2 60-digit Ritz/SV and exact-rational $P_{\min}$ lower bounds).
  - **Suite 2:** Full 18-configuration (54-trajectory) multi-precision sweep (diagonal and dense Hadamard, $N\in\{8,16,32\}$, $k=2N$, simulated nearest-rounded binary significand precisions $p\in\{11,24,53\}$ with unbounded exponent range, scaling $a\in\{2^{-20},1,2^{20}\}$ verified against unit-scale arrays; $\alpha_{\mathrm{opt}}/(u\|A\|_2)\in[2.26,23.02]$).
  - **Suite 3:** Independent 100-digit reorthogonalized Lanczos verification directly on the lifted operators ($N=8$, $k=16$, $p=24$).
  - **Suite 4:** Observable ghost deduplication vs. closely spaced physical doublet.
  - **Suite 5:** Large-$N$ ($N=2000$, $k=60$, sparse tridiagonal) matrix-free reduced $k\times k$ Gram evaluation of $\alpha_{\mathrm{opt}}$ on the required preserved reference trajectory (`data/suite5_sparse_ref.npz`, raising `FileNotFoundError` if missing) for cross-BLAS scalar regression, plus a live newly generated binary32 run verifying all model identities/inequalities and structured `blas_backend` metadata.
  - **Suite 6:** Four challenging binary32 spectra (Greenbaum–Strakoš graded, symmetric indefinite with target eigenvalues $\{\pm 0.5,\dots,\pm 50\}$ rotated and stored in binary32, Wilkinson $W_{21}^+$, exact repeated eigenvalues $s=12<N=20$ with exact-rational $P_{\min}$ at $k=15<N$) and fixed-$N=16$ Strakoš horizon sweep up to $k=128=8N$ ($\alpha_{\mathrm{opt}}/(u\|A\|_2)\approx 2.84, 8.08, 12.13, 17.94$).
  - **Suite 7:** Lifted ghost-eigenvector geometry (Section 5: Lemma 5.1 sharpened quadratic trapping, Theorems 5.2–5.3 bright/dark splitting, Corollary 5.4 bright SVD bounds, Theorem 5.6 and Corollary 5.7 sheet-shift commutator and sheet-tail norm, Theorems 5.8–5.9 $r$-sheet saturation and squared-norm conservation, Corollary 5.10 no-total-cancellation floor, Theorem 5.11 signed bright/uniform overlap, Remark 5.12 right-singular-vector recovery bound, and Remark 5.13 Gram-trace multiplicity separation).
  - **Suite 8:** Width-two binary32 block Lanczos ($p=2$, Section 6: Theorem 6.1 minimal lift and exact-rational block $P_{\min}$ floor, Theorem 6.2 conditional balanced $q$-sheet saturation at $m_i=2, r=6, q=3$) plus a prescribed exact-rational variable-width identity test at deflated widths $(3,2,1,1)$.
- `backward_error_verification.json` — Complete machine-readable results from all 8 suites, including outward-rounded binary64 and 25-digit decimal certificate strings (`exact_outward_strings`), structured `blas_backend` metadata, full-run `environment`/`elapsed_total_seconds`, and `last_partial_refresh` provenance metadata.
- `test_backward_error_bundle.py` — 7-test `unittest` suite checking strict local data resolution (no parent-directory fallback), Suite 5 missing-reference failure, all 36 rescaled Suite 2 arrays, 97-file SHA-256 manifest integrity (including all 27 Lean 4 certificate files, while ignoring any locally built `lean_certificate/.lake/` cache), 17-entry bibliography and figure consistency, 23-page PDF and pure-vector figure checks, saved JSON and outward ball-certificate invariants, live fast-suite regression, the §8 exact 3D fixed-start/fixed-observation tighter-lift example, and figure replotting.

### Formal Lean 4 Certificate Suite
- `lean_certificate/` — Self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formalization (zero external dependencies beyond stock Mathlib) of the analytical theorems, lemmas, corollaries, remarks, exact counterexamples, and boundary qualification controls in `simax_backward_error_lanczos.tex` (17 library modules under `BackwardError/` plus root `BackwardError.lean`, certifying 2,312 declarations / 2,061 theorem declarations and all 141 named headline declarations across §§1–6, §8, and Appendix A — including full prescribed-measure Borel spectral-measure AC density, vertical Borel boundary limits, uncoupled and coupled Weyl/Fredholm essential-spectrum equalities, pure-point exclusion, real/complex Lanczos nontermination, exact fixed-frame minimal-norm equivalence, scalar strict-slack specialization, and general exact/strict-slack variable-block continuation on both the unified channel model and the manuscript's fixed real `SheetSpace N` realization for Corollary 3.3 and Theorem 6.1(i), transitive kernel axiom audit `checks/Audit.lean`, 12 sharpness/qualification/non-vacuity controls `checks/Negative.lean`, verification scripts `verify.sh`/`verify.ps1`, and documented scope notes in `BackwardError.lean` and `lean_certificate/README.md`).

### Preserved Input Data and Metadata
- `data/` — All 57 preserved local input files read by `verify_backward_error_lanczos.py` (`lanczos_recorded_run.npz`, `comparison_results.json`, `suite5_sparse_ref.npz`, and all 54 sweep `.npz` trajectories `{diagonal,hadamard}_n{8,16,32}_p{11,24,53}_e{0,-20,20}.npz`).
- `requirements.txt` — Python package requirements (`numpy`, `scipy`, `mpmath`, `matplotlib`, `PyMuPDF`).
- `SHA256SUMS.txt` — SHA-256 checksums for all 97 files in this bundle (excluding the manifest itself), verified by `test_backward_error_bundle.py`.
- `.gitignore` — Excludes Python bytecode and temporary LaTeX build files.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, checksum, PDF/vector, and fast live-suite tests (~16 s)
python -m unittest discover -v

# 2. Run fast numerical verification (Suites 1, 4, 5, 6, 7, 8 without overwriting outputs; ~15 s)
python verify_backward_error_lanczos.py --fast

# 3. Regenerate both pure-vector manuscript figures from backward_error_verification.json (~2 s)
python verify_backward_error_lanczos.py --replot-only

# 4. Refresh fast suites (1, 4, 5, 6, 7, 8), re-verify rescaled Suite 2 arrays,
#    update backward_error_verification.json (with last_partial_refresh provenance), and replot (~15 s)
python verify_backward_error_lanczos.py --refresh-fast-json

# 5. (Optional) Full 8-suite reproduction from scratch (~10–15 min due to 50/100-digit mpmath in Suites 2–3)
#    Set OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 for deterministic BLAS diagnostics
python verify_backward_error_lanczos.py
```

### Verifying the Lean 4 Formal Certificate Suite (`lean_certificate/`)

With [Elan](https://github.com/leanprover/elan) installed (toolchain pinned to `leanprover/lean4:v4.36.0`):

```bash
cd lean_certificate
bash verify.sh
```
(Or on Windows PowerShell run `.\verify.ps1`, or run `lake exe cache get`, `lake build`, `lake env lean checks/Audit.lean`, and `lake env lean checks/Negative.lean` directly.)

### Rebuilding the Manuscript PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex simax_backward_error_lanczos.tex
bibtex simax_backward_error_lanczos
pdflatex simax_backward_error_lanczos.tex
pdflatex simax_backward_error_lanczos.tex
```

For SIMAX journal submission in review mode, toggle the `\documentclass` line at the top of `simax_backward_error_lanczos.tex` from `final` to `review`.

## Companion Work in This Series

- [`../Plato's_cave/`](../Plato%27s_cave/) — *Repeated Lanczos Eigenvectors as Reflections in Plato's Cave* ([arXiv:2612.00429](https://arxiv.org/abs/2612.00429), [DOI: 10.48550/arXiv.2612.00429](https://doi.org/10.48550/arXiv.2612.00429); foundational lifted reflection framework and 54-trajectory sweep).
- [`../Sheet_tail_bounds/`](../Sheet_tail_bounds/) — *A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses* (companion to §8, open problem 1).
- [`../Stein_horizon_growth/`](../Stein_horizon_growth/) — *Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors* (companion to §8, open problem 2).
- [`../Stiefel_tighter_lifts/`](../Stiefel_tighter_lifts/) — *Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations* (companion to §8, open problem 3).

## Citation

If you use this manuscript, code, or preserved data, please cite the BibTeX entry below (uncomment and update the `eprint`/`doi` fields once the arXiv identifier is assigned; for the precursor lifted-reflection framework and datasets, also cite [arXiv:2612.00429](https://arxiv.org/abs/2612.00429)):

```bibtex
@misc{Knyazev2026MinimalLiftedBackwardError,
  author        = {Andrew V. Knyazev},
  title         = {Two-sided bounds on minimal lifted backward errors and bright--dark geometry of {L}anczos ghost clusters},
  howpublished  = {Preprint and reproducible software bundle},
  year          = {2026},
  % eprint      = {XXXX.XXXXX},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  % doi         = {10.48550/arXiv.XXXX.XXXXX},
  url           = {https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Backward_error_improved}
}
```

## AI Assistance Disclosure and License

Portions of the literature checks, LaTeX editing, proof auditing, figure formatting, and Python verification scripts were prepared with the assistance of AI tools under the author's direction. The author reviewed, verified, and takes full responsibility for all mathematical results, proofs, code, and reported data.

- **Source Code:** Licensed under the [MIT License](../../LICENSE).
- **Manuscript and Figures (`.tex`, `.pdf`):** Copyright © 2026 Andrew V. Knyazev. All rights reserved. Provided for personal and academic reading; redistribution or modification requires permission.
