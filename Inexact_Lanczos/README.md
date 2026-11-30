Ran verify all 5 GitHub uploads and read current README.md

First, quick upload check via the GitHub Git Trees API — **all 5 directories (231 / 231 files total) match local files 100% byte-for-byte** (`0` missing, `0` extra, `0` mismatches):
- `Plato's_cave`: **120 / 120**
- `Backward_error_improved`: **70 / 70**
- `Sheet_tail_bounds`: **14 / 14**
- `Stein_horizon_growth`: **14 / 14**
- `Stiefel_tighter_lifts`: **13 / 13**

---

### Suggested Replacement for `Inexact_Lanczos/README.md`

This removes the leftover template placeholders (`[tbd]`, unrelated arXiv/LOBPCG example text, and duplicate title) and indexes all five self-contained directories cleanly:

````markdown
# Inexact Lanczos — Papers, Companion Notes, and Reproducible Software

Source manuscripts (LaTeX and compiled PDFs), numerical verification suites, exact-rational and multi-precision certificates, and preserved floating-point trajectories for research on finite-precision unreorthogonalized symmetric and block Lanczos methods by **Andrew V. Knyazev**.

## Repository Index

| Title | Type | Directory | Highlights |
| :--- | :--- | :--- | :--- |
| **Repeated Lanczos Eigenvectors as Reflections in Plato's Cave** | SIMAX manuscript, technical report & 2-page summary (2026) | [`./Plato's_cave/`](./Plato's_cave/) | Hilbert-space lifted reflection model for ghost Ritz vectors, 54-trajectory multi-precision sweep, 2-step continuous $L^2$ construction, exact-rational/interval certificates, pure-vector figures, and unit tests. |
| **Lifted Backward-Error Analysis of Finite-Precision Lanczos and the Geometry of Ghost Eigenvectors** | SIMAX manuscript (2026) | [`./Backward_error_improved/`](./Backward_error_improved/) | Davis minimal-norm lifted realizations, continuous-spectrum tail coupling, model-independent Krylov singular-value & minimal-polynomial lower bounds, ghost bright/dark & sheet-quantization theory, variable-block Lanczos extension, and 8 verification suites. |
| **A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses** | Companion technical note (2026) | [`./Sheet_tail_bounds/`](./Sheet_tail_bounds/) | Explicit upper-triangular tridiagonal dual witnesses, Cauchy-interlacing universal norm bounds, *a priori* Gram-trace and sheet-tail bounds, constant-block extension, and benchmark verification. |
| **Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors** | Companion technical note (2026) | [`./Stein_horizon_growth/`](./Stein_horizon_growth/) | Universal Gram bounds, exact discrete-time Stein equations for $G=U^T E$ and $E^T E$, expected sheet-depth multiplier $L_K$, and summation-by-parts sensitivity characterization. |
| **Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations** | Companion technical note (2026) | [`./Stiefel_tighter_lifts/`](./Stiefel_tighter_lifts/) | Finite-sheet Stiefel parametrization at fixed $D_{\mathrm{opt}}$, exact global SDP characterization, zero-gap minimal-sheet attainment, shift rigidity, quantitative large-$\kappa$ rates, and 40-digit `mpmath`-certified primal–dual SDP brackets. |

## Getting Started

Every subdirectory is completely self-contained and independent, with its own `README.md`, `requirements.txt`, preserved `data/` trajectories, `SHA256SUMS.txt` manifest, LaTeX sources (`siamart250211.cls`, `siamplain.bst`), verification scripts, and `unittest` regression suite.

To reproduce or verify any project:

```bash
cd <directory>            # e.g., Backward_error_improved
python -m pip install -r requirements.txt
python -m unittest discover -v
```

See the `README.md` inside each subdirectory for full reproduction commands, runtime notes, and `pdflatex`/`bibtex` build instructions.

Here is a concise, academic-standard **AI Disclosure** section you can paste directly at the bottom of `Inexact_Lanczos/README.md` (aligned with SIAM/arXiv transparency guidelines):

## AI Assistance Disclosure

Portions of the LaTeX editing, proof auditing, figure plotting, and Python verification scripts in this repository were prepared with the assistance of AI tools under the author's direction. The author reviewed and takes full responsibility for all mathematical results, proofs, code, and reported data.

## Integrity & Citation

Each directory includes a `SHA256SUMS.txt` manifest verified by its local test suite. Please cite the corresponding manuscript or technical note from its BibTeX metadata once arXiv/journal identifiers are posted.
````

If you already have arXiv links for any of the papers, you can replace the `Type` column entries with `[arXiv:...](https://arxiv.org/abs/...)` links directly.
