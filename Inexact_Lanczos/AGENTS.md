# Inexact Lanczos Repository Rules

Apply these project invariants whenever working inside `Inexact_Lanczos/` or any of its subdirectories:

## 1. Repository Architecture & Independence
This directory contains five completely independent, self-contained paper/note bundles:
- `Plato's_cave/` — SIMAX manuscript (*Repeated Lanczos Eigenvectors as Reflections in Plato's Cave*), extended technical report, two-page summary, 63 recorded trajectories, and test suites.
- `Backward_error_improved/` — SIMAX manuscript (*Lifted Backward-Error Analysis of Finite-Precision Lanczos and the Geometry of Ghost Eigenvectors*), 2 pure-vector figures, 8 verification suites, local `data/` (56 preserved trajectories), and regression tests.
- `Sheet_tail_bounds/` — Companion technical note (*A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses*), standalone code, local `data/`, and tests.
- `Stein_horizon_growth/` — Companion technical note (*Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors*), standalone code, local `data/`, and tests.
- `Stiefel_tighter_lifts/` — Companion technical note (*Stiefel Parametrization, Exact Semidefinite Characterization, and Certified Tighter Lifted Backward-Error Realizations*), CLARABEL + 40-digit `mpmath` certification code, local `data/`, and tests.

**Strict independence invariant:** Each of the five directories must remain 100% self-contained with zero cross-directory or parent-directory imports; every script, `unittest` suite, and 4-pass `pdflatex`/`bibtex` build must pass in an isolated copy.

## 2. Naming & Editorial Conventions
- **Zero internal working labels:** Never introduce `OP`, `OP1`/`OP2`/`OP3`, `Open Problem <n>`, or `note_op*` in filenames, LaTeX labels/comments/prose, Python code, JSON keys, READMEs, or compiled PDFs across the companion note directories.
- **Targeted external edits:** When applying reviewer or external patch groups, apply only author-approved groups, preserve surrounding prose, and re-verify matching code, JSON outputs, and figures.

## 3. Integrity, Line Endings, and Copyright Guardrails
- **Copyright exclusion:** `Greenbaum_1989.pdf` and `/references/` are local copyrighted references excluded by `Inexact_Lanczos/.gitignore` — never stage, copy into paper subdirectories, or commit them.
- **Line endings:** `Inexact_Lanczos/.gitattributes` enforces LF across all text files (`* text=auto eol=lf`), preserves raw RFC-4180 CSV (`*.csv -text !eol`), and marks `.pdf`/`.npz`/`.png` as binary. Write all edited text/JSON/manifest files with LF endings.
- **Post-edit checklist inside any of the 5 subdirectories:**
  1. Run verification code with `PYTHONDONTWRITEBYTECODE=1` (leave zero `__pycache__` or LaTeX temp files).
  2. Rebuild modified PDFs (`pdflatex -> bibtex -> pdflatex -> pdflatex`) and pass `audit_latex_pdf.py` with 0 issues.
  3. Regenerate that subdirectory's `SHA256SUMS.txt` (LF-terminated) whenever any tracked file in it changes.
  4. Confirm `python -m unittest discover -v` passes 100% inside that subdirectory.
