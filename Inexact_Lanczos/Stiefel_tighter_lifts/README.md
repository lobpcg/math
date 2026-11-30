# Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations

Self-contained technical note, high-precision primal–dual SDP certification code, Stiefel optimization code, and preserved benchmark trajectory for **"Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations"** (A. V. Knyazev).

## Repository Structure

- `stiefel_tighter_lifts.tex` / `.pdf` — Standalone technical note (10 pages).
- `stiefel_tighter_lifts.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (4 entries, 1-to-1 with citations) and SIAM class/style files.
- `verify_stiefel_tighter_lifts.py` — Self-contained Python verification script checking:
  - Theorem 2.1 & Proposition 2.2: Stiefel parametrization on $m$ sheets at fixed $D_{\mathrm{opt}}$ and closed-form $2\times 2$ realization beating Paige–Chen's lift.
  - Theorem 3.1, Corollary 3.2, Proposition 3.3, and Proposition 3.4: exact finite-dimensional SDP, zero-gap $m$-sheet attainment, shift rigidity of Paige–Chen's frame, and explicit weak-duality certificate.
  - Theorem 4.1 & Remark 4.2: large-$\kappa$ convergence rates and sharp $3\times 3$ zero-residual witness.
  - Section 5 (Table 1): Schatten-$20$ polar-retraction L-BFGS-B candidates and SVD-congruence preconditioned `CLARABEL` (`CVXPY`) primal–dual SDP brackets independently certified by 40-digit `mpmath` Cholesky factorizations on $N=6, k=10$ and the 24-step benchmark.
- `stiefel_tighter_lifts_verification.json` — Complete machine-readable certified brackets, certificate hashes, NPZ provenance, and environment metadata.
- `test_stiefel_tighter_lifts.py` — Standalone `unittest` self-consistency, checksum, bibliography, PDF, saved-bracket, and fast live-verification suite.
- `data/` — Preserved 24-step binary32 benchmark trajectory (`lanczos_recorded_run.npz`).
- `requirements.txt`, `SHA256SUMS.txt`, `.gitignore` — Python dependencies, SHA-256 manifest, and ignore rules.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, checksum, PDF, saved-SDP, and fast Stiefel/analytic tests (~3 s)
python -m unittest discover -v

# 2. Fast verification of 2x2 analytic dual, 3x3 zero-residual witness, and Stiefel L-BFGS-B (~2 s)
python verify_stiefel_tighter_lifts.py --fast

# 3. Full verification including CLARABEL + 40-digit mpmath primal-dual SDP certification (~90 s)
python verify_stiefel_tighter_lifts.py
```

### Rebuilding the PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex stiefel_tighter_lifts.tex
bibtex stiefel_tighter_lifts
pdflatex stiefel_tighter_lifts.tex
pdflatex stiefel_tighter_lifts.tex
```
