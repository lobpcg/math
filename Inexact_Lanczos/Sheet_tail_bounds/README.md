# A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses

Self-contained technical note, numerical verification suite, and preserved floating-point Lanczos trajectories for **"A Priori Sheet-Tail and Gram-Trace Bounds for Lifted Lanczos via Tridiagonal Dual Witnesses"** (A. V. Knyazev).

## Repository Structure

- `sheet_tail_bounds.tex` / `.pdf` — Standalone technical note (7 pages).
- `sheet_tail_bounds.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (5 entries, 1-to-1 with citations) and SIAM class/style files.
- `verify_sheet_tail_bounds.py` — Self-contained Python verification script checking Proposition 1.1 (Jordan-shift counterexample), Theorems 2.1–2.2 (exact upper-triangular dual witness $Z_C$, spectral-split evaluation, Cauchy interlacing, universal $\|Z_C\|_F$ bound), Theorem 3.1 (*a priori* Gram-trace bound $|\mathrm{tr}(R_C)|$), Theorem 3.2 (*a priori* sheet-tail bound $\tau_r$ across all 7 benchmark clusters in Table 1), and Theorem 4.1 (constant-block dual witness for $p=2, k=22, \lambda=50$).
- `sheet_tail_bounds_verification.json` — Complete machine-readable numerical verification output and input trajectory provenance.
- `test_sheet_tail_bounds.py` — Standalone `unittest` self-consistency, checksum, bibliography, PDF, and live verification suite.
- `data/` — Preserved IEEE binary32 input trajectories (`lanczos_recorded_run.npz` and `strakos_n16_k128_recorded_run.npz`).
- `requirements.txt`, `SHA256SUMS.txt`, `.gitignore` — Python dependencies, SHA-256 manifest, and ignore rules.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, checksum, PDF, and live numerical tests (< 2 s)
python -m unittest discover -v

# 2. Re-run full numerical verification and regenerate sheet_tail_bounds_verification.json (< 1 s)
python verify_sheet_tail_bounds.py
```

### Rebuilding the PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex sheet_tail_bounds.tex
bibtex sheet_tail_bounds
pdflatex sheet_tail_bounds.tex
pdflatex sheet_tail_bounds.tex
```

## How to Cite

If you use this technical note, code, or preserved data, please cite the BibTeX entry below (uncomment and update the `eprint`/`doi` fields once the arXiv identifier is assigned; for the precursor lifted-reflection framework, see [arXiv:2612.00429](https://arxiv.org/abs/2612.00429)):

```bibtex
@misc{Knyazev2026SheetTailBounds,
  author        = {Andrew V. Knyazev},
  title         = {A priori sheet-tail and {G}ram-trace bounds for lifted {L}anczos via tridiagonal dual witnesses},
  howpublished  = {Companion technical note and reproducible software bundle},
  year          = {2026},
  % eprint      = {XXXX.XXXXX},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  % doi         = {10.48550/arXiv.XXXX.XXXXX},
  url           = {https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Sheet_tail_bounds}
}
```
