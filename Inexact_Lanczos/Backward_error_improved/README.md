# Lifted Backward-Error Analysis of Finite-Precision Lanczos and the Geometry of Ghost Eigenvectors

Self-contained SIMAX manuscript, pure-vector figures, reproducible numerical verification suites, exact-rational/multi-precision certificates, and preserved floating-point Lanczos trajectories for **"Lifted backward-error analysis of finite-precision Lanczos and the geometry of ghost eigenvectors"** (A. V. Knyazev).

## Repository Structure

### Manuscript, Bibliography, and Vector Figures
- `simax_backward_error_lanczos.tex` / `.pdf` — arXiv-ready SIMAX manuscript (22 pages; `final` mode active with commented `review` line for SIMAX submission).
- `references.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (16 entries with MathSciNet journal abbreviations, 1-to-1 with citations) and SIAM journal class/style files.
- `horizon_and_spectra.pdf` — Figure 1: horizon growth on Greenbaum–Strakoš ($N=16$, $\rho=0.8$, $k\in\{16,32,64,128\}$) and normalized two-sided brackets across four challenging binary32 spectra.
- `ghost_sheet_structure.pdf` — Figure 2: lifted ghost-eigenvector geometry (sheet-filling cascade, $r$-sheet quantization, physical norm conservation and max-norm floor on Strakoš $k=128, r=17$, and bright SVD error bounds).

### Verification Code, Saved Output, and Self-Consistency Tests
- `verify_backward_error_lanczos.py` — Self-contained Python driver implementing all 8 experimental/verification suites and pure-vector figure generation:
  - **Suite 1:** 24-step binary32 benchmark (Theorem 3.1 fixed-frame Davis minimal lift vs. Chen $\Delta_0$, Corollary 3.3 exact-$\alpha_{\mathrm{opt}}$ continuous-spectrum coupling with 40-site finite-truncation norm checks, outward-rounded ball-arithmetic `mpmath.iv` certificates with JSON round-trip verification proving $0.36 < \|N_0^*\phi_{25}\|_2 < 0.38 < 1$, $8.08\times 10^{-6} < \alpha_* \le \alpha_{\mathrm{opt}} < 2.019\times 10^{-5}$, and $\alpha_{\mathrm{opt}}/\alpha_* < 2.50$, plus Theorems 4.1–4.2 60-digit Ritz/SV and exact-rational $P_{\min}$ lower bounds).
  - **Suite 2:** Full 18-configuration (54-trajectory) multi-precision sweep (diagonal and dense Hadamard, $N\in\{8,16,32\}$, $k=2N$, simulated nearest-rounded binary significand precisions $p\in\{11,24,53\}$ with unbounded exponent range, scaling $a\in\{2^{-20},1,2^{20}\}$ verified against unit-scale arrays).
  - **Suite 3:** Independent 100-digit reorthogonalized Lanczos verification directly on the lifted operators ($N=8$, $k=16$, $p=24$).
  - **Suite 4:** Observable ghost deduplication vs. closely spaced physical doublet.
  - **Suite 5:** Large-$N$ ($N=2000$, $k=60$, sparse tridiagonal) matrix-free reduced $k\times k$ Gram evaluation of $\alpha_{\mathrm{opt}}$ on the required preserved reference trajectory (`data/suite5_sparse_ref.npz`, failing loudly if missing) for cross-BLAS scalar regression, plus a live newly generated binary32 run verifying all model identities/inequalities and structured BLAS backend metadata.
  - **Suite 6:** Four challenging binary32 spectra (Greenbaum–Strakoš graded, symmetric indefinite, Wilkinson $W_{21}^+$, exact repeated eigenvalues $s=12<N=20$ with exact-rational $P_{\min}$ at $k=15<N$) and Strakoš $N=16$ horizon sweep up to $k=128=8N$.
  - **Suite 7:** Lifted ghost-eigenvector geometry (Section 5: Lemma 5.1 sharpened quadratic trapping, Theorems 5.2–5.3 bright/dark splitting, Corollary 5.4 squared bright SV bounds, Theorems 5.6–5.11 sheet-shift commutator, $r$-sheet saturation, squared-norm conservation, signed bright/uniform overlap, right-singular-vector bright-direction recovery bound, and bright SVD extraction).
  - **Suite 8:** Width-two binary32 block Lanczos ($p=2$, Section 6: Theorem 6.1 minimal lift & exact-rational block $P_{\min}$ bound, Theorem 6.2 conditional balanced $q$-sheet saturation for multiplicity $m_i=2$) plus an exact-rational prescribed variable-width identity test at deflated widths $(3,2,1,1)$.
- `backward_error_verification.json` — Complete machine-readable results recorded from all 8 suites.
- `test_backward_error_bundle.py` — Fast self-consistency, strict local data resolution, rescaled-array, ball-certificate, checksum, bibliography, PDF/vector, figure-replot, and live fast-suite regression test suite (`unittest`).

### Preserved Input Data and Metadata
- `data/` — All 57 preserved local input files read by `verify_backward_error_lanczos.py` (`lanczos_recorded_run.npz`, `comparison_results.json`, `suite5_sparse_ref.npz`, and all 54 sweep `.npz` trajectories `{diagonal,hadamard}_n{8,16,32}_p{11,24,53}_e{0,-20,20}.npz`).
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
