# Inexact Lanczos — Papers, Companion Notes, and Reproducible Software

Source manuscripts (LaTeX and compiled PDFs), numerical verification suites, exact-rational and multi-precision certificates, and preserved floating-point trajectories for research on finite-precision unreorthogonalized symmetric and block Lanczos methods by **Andrew V. Knyazev**.

## Repository Index

| Title | Type | Directory | Highlights |
| :--- | :--- | :--- | :--- |
| **Repeated Lanczos Eigenvectors as Reflections in Plato's Cave** | SIMAX-style [arXiv:2612.00429](https://arxiv.org/abs/2612.00429), long technical report & 2-page summary (2026) | [`./Plato's_cave/`](./Plato's_cave/) | Hilbert-space lifted reflection model for ghost Ritz vectors, 54-trajectory multi-precision sweep, 2-step continuous $L^2$ construction, exact-rational/interval certificates, pure-vector figures, and unit tests. |
| **Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters** | SIMAX manuscript (2026) | [`./Backward_error_improved/`](./Backward_error_improved/) | Davis minimal-norm lifted realizations, continuous-spectrum tail coupling, model-independent Krylov singular-value & minimal-polynomial lower bounds, ghost bright–dark & sheet-quantization theory, variable-block Lanczos extension, and 8 verification suites. |
| **A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses** | Companion technical note (2026) | [`./Sheet_tail_bounds/`](./Sheet_tail_bounds/) | Explicit upper-triangular tridiagonal dual witnesses, Cauchy-interlacing universal norm bounds, *a priori* Gram-trace and sheet-tail bounds, constant-block extension, and benchmark verification. |
| **Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors** | Companion technical note (2026) | [`./Stein_horizon_growth/`](./Stein_horizon_growth/) | Universal Gram bounds, exact discrete-time Stein equations for $G=U^T E$ and $E^T E$, expected sheet-depth multiplier $L_K$, and summation-by-parts sensitivity characterization. |
| **Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations** | Companion technical note (2026) | [`./Stiefel_tighter_lifts/`](./Stiefel_tighter_lifts/) | Finite-sheet Stiefel parametrization at fixed $D_{\mathrm{opt}}$, exact global SDP characterization, zero-gap $m$-sheet attainment (including fixed canonical start), sharp worst-case block sheet counts, shift rigidity, quantitative large-$\kappa$ rates, and 60-digit `mpmath.iv`-certified primal–dual SDP brackets. |

## Getting Started

Every subdirectory is completely self-contained and independent, with its own `README.md`, `requirements.txt`, preserved `data/` trajectories, `SHA256SUMS.txt` manifest, LaTeX sources (`siamart250211.cls`, `siamplain.bst`), verification scripts, and `unittest` regression suite.

To reproduce or verify any project:

```bash
cd <directory>            # e.g., Backward_error_improved
python -m pip install -r requirements.txt
python -m unittest discover -v
```

See the `README.md` inside each subdirectory for full reproduction commands, runtime notes, and `pdflatex`/`bibtex` build instructions.

## AI Assistance Disclosure

Portions of the LaTeX editing, proof auditing, figure plotting, and Python verification scripts in this repository were prepared with the assistance of AI tools under the author's direction. The author reviewed and takes full responsibility for all mathematical results, proofs, code, and reported data.


## Correctness & Accuracy
The posted material is in a live editing mode in various stages of verification and may as well contain critical errors. Provided for educational and entertainment purposes only. 

## Integrity

Each directory includes a `SHA256SUMS.txt` manifest verified by its local test suite.

## Citation

Please use the paper-specific BibTeX entry provided in the `Citation` section of each subdirectory's `README.md`. For the foundational preprint in this series ([arXiv:2612.00429](https://arxiv.org/abs/2612.00429), [DOI: 10.48550/arXiv.2612.00429](https://doi.org/10.48550/arXiv.2612.00429)):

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
