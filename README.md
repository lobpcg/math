# math — Research Papers, Reports, and Software

Central archive of LaTeX manuscripts, companion technical reports, datasets, certificates, and reproducible software accompanying research papers and monographs by **Andrew V. Knyazev**.

## Repository Index

| Title | Venue / arXiv | Directory | Contents |
| :--- | :--- | :--- | :--- |
| **Sharp two-sided spectral bounds for degenerate saddle point problems** | Manuscript (2026) | [`./2026_Spectral_bounds_for_degenerate_saddle_point_operators/`](./2026_Spectral_bounds_for_degenerate_saddle_point_operators/) | *Mathematics of Computation* (`mcom-l`) accessible manuscript, FEM/LOBPCG experiments, exact Python checks, and Lean 4 certificates for sharp spectral and Moore–Penrose bounds. |
| **Repeated Lanczos Eigenvectors as Reflections in Plato's Cave** | [arXiv:2612.00429](https://arxiv.org/abs/2612.00429) (2026) | [`./Inexact_Lanczos/Plato's_cave/`](./Inexact_Lanczos/Plato%27s_cave/) | LaTeX manuscript, extended technical report, 2-page theorem summary, Python verification and exact-rational/interval certification suites, preserved floating-point trajectories, vector figures, and `SHA256SUMS.txt`. |
| **Computation of Eigenvalues and Eigenvectors in Mesh Problems: Algorithms and Error Estimates** *(English Translation of the 1986 Russian Monograph)* | [arXiv:2612.00465](https://arxiv.org/abs/2612.00465) (2026) | [`./2026_Computation_of_Eigenvalues_and_Eigenvectors_in_Mesh_Problems_1986/`](./2026_Computation_of_Eigenvalues_and_Eigenvectors_in_Mesh_Problems_1986/) | Authorized English translation (XeLaTeX source, 129-page PDF, and 673-entry BibTeX database with verified DOIs/URLs) of the 1986 OVM AN SSSR monograph (Moscow, LCCN 87157255), posted with permission of INM RAS. |
| **Inexact Lanczos — Companion Manuscripts & Working Notes** | Working notes & manuscripts (2026) | [`./Inexact_Lanczos/`](./Inexact_Lanczos/) | Index for the *Inexact Lanczos* research series, including *Plato's Cave* and companion work on lifted backward-error analysis, sheet-tail dual witnesses, exact Stein equations, and Stiefel/SDP realizations. |
| **Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers** | [SIMAX 44(4), 2023](https://epubs.siam.org/doi/10.1137/23M1551729) · [arXiv:2201.04517](https://arxiv.org/abs/2201.04517) | [`./2023_Majorization-type_cluster_robust_bounds_for_block_filters_and_eigensolvers/`](./2023_Majorization-type_cluster_robust_bounds_for_block_filters_and_eigensolvers/) | MATLAB/Octave scripts (`example1.m`, `example2.m`, `thm3_5.m`, `thm3_8.m`), Python verification and unit test suite, `SHA256SUMS.txt`, and Lean 4 formal certificate (`lean_certificate/`). |

## Getting Started

Each project is self-contained in its own subdirectory with a dedicated `README.md`:

* **Python experiments & certificates** (e.g., `Inexact_Lanczos/Plato's_cave`):
  ```bash
  cd "Inexact_Lanczos/Plato's_cave"
  python -m pip install -r requirements.txt
  python -m unittest discover -v
  ```
* **1986 Monograph translation** (`2026_Computation_of_Eigenvalues_and_Eigenvectors_in_Mesh_Problems_1986`): rebuild with `xelatex` + `bibtex` (see its `README.md`).
* **MATLAB examples** (`2023_Majorization-type_cluster_robust_bounds_for_block_filters_and_eigensolvers`): see dependencies and usage in its `README.md`.

## Citation

Please use the paper-specific BibTeX entry provided in each subdirectory's `README.md`.

## AI Assistance Disclosure

Portions of the digitization, translation, LaTeX editing, figure preparation, and verification scripts were prepared with AI assistance under the author's direction. The author verified and takes full responsibility for all mathematical results, proofs, code, and reported data.

## License

Unless stated otherwise in a subdirectory's `README.md` (for example, INM RAS permission terms for the 1986 monograph translation):

* **Source Code:** Licensed under the [MIT License](LICENSE).
* **Manuscripts and Figures (`.tex`, `.pdf`, `.svg`):** Copyright © 2026 Andrew V. Knyazev. All rights reserved. Provided for personal and academic reading; redistribution or modification requires permission.
