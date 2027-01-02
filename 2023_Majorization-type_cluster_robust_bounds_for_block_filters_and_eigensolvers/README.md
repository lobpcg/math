# Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers

Reproducible MATLAB/Octave numerical examples, Python verification and unit test suite, `SHA256SUMS.txt` integrity manifest, and **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formal certificate accompanying:

> M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr, *Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*, SIAM Journal on Matrix Analysis and Applications (SIMAX), Vol. 44, No. 4, pp. 1852–1878, 2023, https://epubs.siam.org/doi/10.1137/23M1551729 (`doi:10.1137/23M1551729`; preprint [arXiv:2201.04517](https://arxiv.org/abs/2201.04517)).

## Repository Contents

| Path | Purpose |
| :--- | :--- |
| [example1.m](example1.m) | Block Chebyshev and Lanczos bound curves (Section 5.1): majorization bounds (4.4)–(4.5) with tuplewise convergence factors versus scalar-factor bounds (4.6)–(4.7). |
| [example2.m](example2.m) | Clustered-eigenvalue comparison for block Chebyshev and Lanczos methods (Section 5.2). |
| [thm3_5.m](thm3_5.m) | Randomized validity check of Theorem 3.5 for abstract normal block iterations (1.2) (more general than (4.4)). |
| [thm3_8.m](thm3_8.m) | Randomized validity check of Theorem 3.8 for Hermitian Ritz-value majorization (more general than (4.5)). |
| [verify_majorization_bounds.py](verify_majorization_bounds.py) | Standalone Python verification driver covering Lemmas 2.1, 2.2, 3.1–3.4, Theorem 3.5 & Remark 3.1, Lemmas 3.6–3.7, Theorem 3.8 & Remark 3.2, Lemma 4.1, Theorem 4.2 (reproducing Examples 1 & 2), Subsection 4.2 shift-and-invert equivalence, exact $2p \times 2p$ sharpness witnesses, exact rational Li–Zhang strict improvement ($8/15 < 2/3$ and $34/225 < 2/9$), and negative controls. |
| [test_majorization_bounds.py](test_majorization_bounds.py) | `unittest` suite exercising all theorems, sharpness witnesses, negative controls, and `SHA256SUMS.txt` manifest integrity. |
| [requirements.txt](requirements.txt) | Python dependencies (`numpy`, `scipy`). |
| [lean_certificate/](lean_certificate/) | Self-contained, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.36.0`) formal certificate: 6 library modules, 553 declarations (464 theorems), all 43 headline theorems verified by `checks/Audit.lean` (transitive axioms: `[propext, Classical.choice, Quot.sound]`) plus 9 concrete sharpness and hypothesis-necessity controls in `checks/Negative.lean`. See [lean_certificate/README.md](lean_certificate/README.md). |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 manifest covering the MATLAB scripts, Python suite, and Lean 4 certificate package. |

## Verification & Usage

### 1. Lean 4 Formal Certificate

Requires [Elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` from `lean_certificate/lean-toolchain`):

```bash
cd lean_certificate
bash verify.sh
```

On Windows PowerShell:

```powershell
cd lean_certificate
.\verify.ps1
```

Expected audit summary:

```text
AUDIT PASS. 553 declarations in 6 modules; 464 theorem declarations (including auxiliary lemmas); all 43 headline theorems verified. Transitive axioms: [propext, Classical.choice, Quot.sound].
```

### 2. Python Verification & Unit Test Suite

```bash
python3 -m venv /tmp/venv
/tmp/venv/bin/python -m pip install -r requirements.txt
sha256sum -c SHA256SUMS.txt
PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  /tmp/venv/bin/python -B -m unittest discover -v
PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  /tmp/venv/bin/python -B verify_majorization_bounds.py
```

### 3. MATLAB / GNU Octave Scripts

Original scripts (`example1.m`, `example2.m`, `thm3_5.m`, `thm3_8.m`) depend on:

* `majle.m` (majorization check): https://www.mathworks.com/matlabcentral/fileexchange/26962-majorization-check
* `subspacea.m` (principal angles between subspaces): https://www.mathworks.com/matlabcentral/fileexchange/55-subspacea-m

Continuous integration (`.github/workflows/majorization-cluster-robust-bounds.yml`) syntax-checks all four `.m` scripts and runs `thm3_5.m` and `thm3_8.m` under GNU Octave alongside the Python and Lean 4 jobs.

## Citation

If you use these numerical examples, verification tests, or formal Lean 4 proofs in your research, please cite the published paper:

```bibtex
@article{zhou2023sharp,
  author        = {Zhou, Ming and Argentati, Merico E. and Knyazev, Andrew V. and Neymeyr, Klaus},
  title         = {Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers},
  journal       = {SIAM Journal on Matrix Analysis and Applications},
  volume        = {44},
  number        = {4},
  pages         = {1852--1878},
  year          = {2023},
  eprint        = {2201.04517},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  doi           = {10.1137/23M1551729},
  url           = {https://epubs.siam.org/doi/10.1137/23M1551729}
}
```

### Published Paper, Preprint & Software

* **Published Article:** M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr, *"Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers,"* *SIAM Journal on Matrix Analysis and Applications*, Vol. 44, No. 4, pp. 1852–1878, 2023, https://epubs.siam.org/doi/10.1137/23M1551729 (`doi:10.1137/23M1551729`).
* **arXiv Preprint:** M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr, *"Majorization-type cluster robust bounds for block filters and eigensolvers,"* [arXiv:2201.04517](https://arxiv.org/abs/2201.04517), 2022.
* **Code & Certificate Repository:** https://github.com/lobpcg/math/tree/main/2023_Majorization-type_cluster_robust_bounds_for_block_filters_and_eigensolvers
