# Repeated Lanczos Eigenvectors as Reflections in Plato's Cave

Reproducible manuscripts, numerical verification suites, recorded floating-point Lanczos trajectories, and exact-rational/interval certificates for the paper **"Repeated Lanczos eigenvectors as reflections in Plato's cave"** (A. V. Knyazev), posted at [arXiv:2612.00429](https://arxiv.org/abs/2612.00429) `[math.NA]` ([DOI: 10.48550/arXiv.2612.00429](https://doi.org/10.48550/arXiv.2612.00429)), together with its companion full technical report and two-page standalone theorem summary.

## Repository Structure

### Manuscripts and Figures
- `simax_platos_cave_lanczos.tex` / `.pdf` — [arXiv:2612.00429](https://arxiv.org/abs/2612.00429) preprint manuscript (*Repeated Lanczos eigenvectors as reflections in Plato's cave*, SIAM article class in `final` mode, flat root figure paths).
- `inexact_lanczos_hilbert_report.tex` / `.pdf` — Extended technical report (includes `comparison_experiments.tex` and `duplicate_table.tex`).
- `platos_cave_theorem.tex` / `.pdf` — Two-page standalone summary of Plato's Cave Theorem.
- `references.bib`, `siamart250211.cls`, `siamplain.bst` — Shared BibTeX bibliography and SIAM journal class/style files.
- `lanczos_ghosts.pdf` / `.svg` — Figure 1 (24-step binary32 benchmark: ghost emergence, lifted spectrum, pairwise sines, and raw-column Ritz error bounds).
- `precision_radius.pdf` — Figure 2 (flat root copy of `comparison_data/precision_radius.pdf` for self-contained arXiv upload).

### Python Verification, Certification, and Plotting Code
- `lanczos_experiments.py` — Core exact/inexact Lanczos routines, lifted finite models, balanced dilations, outward interval enclosures, and exact-rational polynomial obstructions.
- `verify_lanczos_model.py` — Reproduces the 24-step binary32 benchmark diagnostics (`lanczos_validation.json`) and generates Figure 1 (`lanczos_ghosts.pdf`/`.svg`).
- `certify_lanczos_geometry.py` — Computes 50- and 100-digit outward interval enclosures and exact-rational (`fractions.Fraction`) Chebyshev zero-leakage lower bounds (`lanczos_geometry_certificates.json`).
- `construct_continuous_example.py` — Constructs and verifies the explicit two-step scalar $L^2(\Lambda,dt)$ example (attained observation norm `1431` at radius `1/50`).
- `run_lanczos_comparisons.py` — Runs/recomputes the 54-trajectory multi-precision sweep (`diagonal` and `hadamard`, $N\in\{8,16,32\}$, $k=2N$, $p\in\{11,24,53\}$, $a\in\{2^{-20},1,2^{20}\}$) and Table 1 interval/rational certificates.
- `make_lanczos_figures.py` — Generates Figure 2 (`comparison_data/precision_radius.pdf`/`.svg`) and companion report figures/summaries.
- `validate_comparison_results.py` — Validates all 54 sweep trajectories, Ritz-angle bounds, and certificates.
- `run_additional_checks.py` — Runs 12 additional $N=8, k=16, p=24$ dense/clustered and sparse tridiagonal stress tests (`validation/additional_cases.json`).
- `validate_updated_artifacts.py` — Performs structural PDF/SVG/vector checks (via PyMuPDF), bibliography link checks, and exact-rational certificate checks across all three manuscripts.
- `test_lanczos_experiments.py`, `test_benchmark_figure.py`, `test_artifact_validation.py` — Unit and regression test suites (fixtures in `tests/fixtures/`).

### Formal Lean 4 Certificate Suite
- `lean_certificate/` — Self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formalization of analytical results and proof steps in `simax_platos_cave_lanczos.tex` (11 modules under `PlatosCave/`, including constructive Hahn–Banach smooth moment-matching density for Proposition 3.4 in `MomentDensity.lean`, all 12 simultaneous identities of Theorem 5.1 in `PlatoCaveCore.lean`, signed `1/|c|` transfer in `Obstruction.lean`, supplementary single-band polynomial-growth witness in `OneBandCheck.lean`, transitive kernel axiom audit `checks/Audit.lean`, negative controls `checks/Negative.lean`, and explicit scope notes in `lean_certificate/README.md`).

### Recorded Trajectories and Certificates
- `lanczos_recorded_run.npz`, `lanczos_validation.json`, `lanczos_geometry_certificates.json` — Preserved 24-step binary32 benchmark trajectory and its certified bounds (`> 1.5610e151` raw, `> 1.9627e151` normalized at full width `0.0000832`).
- `comparison_data/` — All 61 preserved `.npz` sweep trajectories, JSON/CSV results, generated LaTeX tables (`*.tex`), and pure-vector figures (`*.pdf`, `*.svg`).
- `continuous_example/` — Recorded two-step trajectory (`recorded_run.npz`), rational construction data (`construction.json`), and density plot (`density.pdf`/`.svg`).
- `validation/` — Machine-readable JSON validation summaries (`additional_cases.json`, `artifact_validation.json`, `figure_1_coordinates.json`).
- `tests/fixtures/` — Minimal PDF fixtures for PyMuPDF structural inspection tests.
- `requirements.txt`, `SHA256SUMS.txt` — Pinned Python dependencies and SHA-256 checksums for all files in this directory.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run unit and regression tests
python -m unittest discover -v

# 2. Validate recorded trajectories, certificates, figures, and PDFs
python validate_comparison_results.py
python validate_updated_artifacts.py

# 3. (Optional) Recompute diagnostics & figures from preserved .npz trajectories
#    Set OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 for deterministic BLAS diagnostics
python verify_lanczos_model.py --from-npz
python certify_lanczos_geometry.py
python construct_continuous_example.py
python run_lanczos_comparisons.py --from-npz
python make_lanczos_figures.py
python run_additional_checks.py
```

### Verifying the Lean 4 Formal Certificate Suite (`lean_certificate/`)

With [Elan](https://github.com/leanprover/elan) installed (toolchain pinned to `leanprover/lean4:v4.36.0`):

```bash
cd lean_certificate
bash verify.sh
```
(Or run `lake exe cache get`, `lake build`, `lake env lean checks/Audit.lean`, and `lake env lean checks/Negative.lean` directly.)

### Rebuilding the PDFs (TeX Live with `pdflatex`, `bibtex`, `abbrvurl`)

```bash
for doc in simax_platos_cave_lanczos inexact_lanczos_hilbert_report platos_cave_theorem; do
  pdflatex "$doc.tex"
  bibtex "$doc"
  pdflatex "$doc.tex"
  pdflatex "$doc.tex"
done
```

## Citation

If you use this manuscript, technical report, code, or recorded trajectories, please cite [arXiv:2612.00429](https://arxiv.org/abs/2612.00429) `[math.NA]` ([DOI: 10.48550/arXiv.2612.00429](https://doi.org/10.48550/arXiv.2612.00429)):

```bibtex
@misc{Knyazev2026PlatosCave,
  author        = {Andrew V. Knyazev},
  title         = {Repeated {L}anczos eigenvectors as reflections in {P}lato's cave},
  howpublished  = {Preprint arXiv:2612.00429 [math.NA]},
  month         = dec,
  year          = {2026},
  eprint        = {2612.00429},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  doi           = {10.48550/arXiv.2612.00429},
  url           = {https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Plato%27s_cave},
  note          = {Preprint available at \url{https://arxiv.org/abs/2612.00429}}
}
```
