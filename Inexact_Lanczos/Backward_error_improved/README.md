# Lifted Backward-Error Analysis of Finite-Precision Lanczos and the Geometry of Ghost Eigenvectors

Self-contained SIMAX manuscript, pure-vector figures, reproducible numerical verification suites, exact-rational/multi-precision certificates, and preserved floating-point Lanczos trajectories for **"Lifted backward-error analysis of finite-precision Lanczos and the geometry of ghost eigenvectors"** (A. V. Knyazev).

## Repository Structure

### Manuscript, Bibliography, and Vector Figures
- `simax_backward_error_lanczos.tex` / `.pdf` — SIMAX journal manuscript (20 pages).
- `references.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (16 entries, 1-to-1 with citations) and SIAM journal class/style files.
- `horizon_and_spectra.pdf` — Figure 1: horizon growth on Greenbaum–Strakoš ($N=16$, $\rho=0.8$, $k\in\{16,32,64,128\}$) and normalized two-sided brackets across four challenging binary32 spectra.
- `ghost_sheet_structure.pdf` — Figure 2: lifted ghost-eigenvector geometry (sheet-filling cascade, $r$-sheet quantization, physical norm conservation on Strakoš $k=128, r=17$, and bright SVD error bounds).

### Verification Code, Saved Output, and Self-Consistency Tests
- `verify_backward_error_lanczos.py` — Self-contained Python driver implementing all 8 experimental/verification suites and pure-vector figure generation:
  - **Suite 1:** 24-step binary32 benchmark (Theorem 3.1 Davis minimal lift vs. Chen $\Delta_0$, Corollary 3.3 exact-$\alpha_{\mathrm{opt}}$ continuous-spectrum coupling, Theorems 4.1–4.2 60-digit Ritz/SV and exact-rational $P_{\min}$ lower bounds).
  - **Suite 2:** Full 18-configuration (54-trajectory) multi-precision sweep (diagonal and dense Hadamard, $N\in\{8,16,32\}$, $k=2N$, IEEE binary16/32/64, scaling $a\in\{2^{-20},1,2^{20}\}$).
  - **Suite 3:** Independent 100-digit reorthogonalized Lanczos verification directly on the lifted operators ($N=8$, $k=16$, binary32).
  - **Suite 4:** Observable ghost deduplication vs. closely spaced physical doublet.
  - **Suite 5:** Large-$N$ ($N=2000$, $k=60$, sparse tridiagonal) matrix-free reduced $k\times k$ Gram evaluation of $\alpha_{\mathrm{opt}}$.
  - **Suite 6:** Four challenging binary32 spectra (Greenbaum–Strakoš graded, symmetric indefinite, Wilkinson $W_{21}^+$, exact repeated eigenvalues $s=12<N=20$ with exact-rational $P_{\min}$ at $k=15<N$) and Strakoš $N=16$ horizon sweep up to $k=128=8N$.
  - **Suite 7:** Lifted ghost-eigenvector geometry (Section 5: sharpened quadratic trapping Lemma 5.1, bright/dark splitting Theorems 5.2–5.3, squared bright SV bounds Corollary 5.4, sheet-shift commutator Theorem 5.6, $r$-sheet saturation, squared-norm conservation, and bright SVD extraction).
  - **Suite 8:** Variable-block binary32 Lanczos ($p=2$, Section 6: Theorem 6.1 minimal lift & exact-rational block $P_{\min}$ bound, Theorem 6.2 balanced $q$-sheet saturation for multiplicity $m_i=2$).
- `backward_error_verification.json` — Complete machine-readable results recorded from all 8 suites.
- `test_backward_error_bundle.py` — Fast self-consistency, checksum, bibliography, PDF/vector, figure-replot, and live fast-suite regression test suite (`unittest`).

### Preserved Input Data and Metadata
- `data/` — All 56 preserved input files read by `verify_backward_error_lanczos.py` (`lanczos_recorded_run.npz`, `comparison_results.json`, and all 54 sweep `.npz` trajectories `{diagonal,hadamard}_n{8,16,32}_p{11,24,53}_e{0,-20,20}.npz`).
- `requirements.txt` — Python package requirements.
- `SHA256SUMS.txt` — SHA-256 checksums for all files in this directory.
- `.gitignore` — Excludes Python bytecode and temporary LaTeX build files.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, checksum, PDF/vector, and fast live-suite tests (~10 s)
python -m unittest discover -v

# 2. Run fast numerical verification (Suites 1, 4, 5, 6, 7, 8; ~8 s)
python verify_backward_error_lanczos.py --fast

# 3. Regenerate both pure-vector manuscript figures from backward_error_verification.json (~2 s)
python verify_backward_error_lanczos.py --replot-only

# 4. (Optional) Full 8-suite reproduction from scratch (~15 min due to 50/100-digit mpmath in Suites 2-3)
#    Set OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 for deterministic BLAS diagnostics
python verify_backward_error_lanczos.py
```

### Rebuilding the Manuscript PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex simax_backward_error_lanczos.tex
bibtex simax_backward_error_lanczos
pdflatex simax_backward_error_lanczos.tex
pdflatex simax_backward_error_lanczos.tex
```
