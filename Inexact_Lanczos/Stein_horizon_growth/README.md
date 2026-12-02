# Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors

Self-contained technical note, numerical verification suite, and preserved floating-point Lanczos trajectories for **"Exact Stein Equations, Expected Sheet Depth, and Horizon Growth of Lifted Lanczos Backward Errors"** (A. V. Knyazev).

## Repository Structure

- `stein_horizon_growth.tex` / `.pdf` — Standalone technical note (5 pages).
- `stein_horizon_growth.bib`, `siamart250211.cls`, `siamplain.bst` — Complete BibTeX bibliography (4 entries, 1-to-1 with citations) and SIAM class/style files.
- `verify_stein_horizon_growth.py` — Self-contained Python verification script checking Lemma 2.1 (universal Gram bounds and exact commutator/sheet-shift factorizations), Theorem 2.2 (exact discrete-time Stein equations for $G=U^T E$ and $E^T E$), Theorem 3.1 (expected sheet-depth identity for $L_K$ and deterministic Stein backward-error bound), and Theorem 4.1 (summation-by-parts sensitivity characterization $\mathrm{TV}(s(v))$ and formal caveats) across the Strakoš $N=16$ horizon sweep ($k\in\{16,32,64,128\}$) and 24-step benchmark (Table 1).
- `stein_horizon_growth_verification.json` — Complete machine-readable numerical verification output and input trajectory provenance.
- `test_stein_horizon_growth.py` — Standalone `unittest` self-consistency, checksum, bibliography, PDF, and live verification suite.
- `data/` — Preserved IEEE binary32 input trajectories (`lanczos_recorded_run.npz` and `strakos_n16_k128_recorded_run.npz`).
- `requirements.txt`, `SHA256SUMS.txt`, `.gitignore` — Python dependencies, SHA-256 manifest, and ignore rules.

## Quick Reproduction

```bash
python -m pip install -r requirements.txt

# 1. Run full self-consistency, checksum, PDF, and live numerical tests (~6 s)
python -m unittest discover -v

# 2. Re-run full numerical verification and regenerate stein_horizon_growth_verification.json (~6 s)
python verify_stein_horizon_growth.py
```

### Rebuilding the PDF (TeX Live with `pdflatex` and `bibtex`)

```bash
pdflatex stein_horizon_growth.tex
bibtex stein_horizon_growth
pdflatex stein_horizon_growth.tex
pdflatex stein_horizon_growth.tex
```

## How to Cite

If you use this technical note, code, or preserved data, please cite the BibTeX entry below (uncomment and update the `eprint`/`doi` fields once the arXiv identifier is assigned; for the precursor lifted-reflection framework, see [arXiv:2612.00429](https://arxiv.org/abs/2612.00429)):

```bibtex
@misc{Knyazev2026SteinHorizonGrowth,
  author        = {Andrew V. Knyazev},
  title         = {Exact {S}tein equations, expected sheet depth, and horizon growth of lifted {L}anczos backward errors},
  howpublished  = {Companion technical note and reproducible software bundle},
  year          = {2026},
  % eprint      = {XXXX.XXXXX},
  archivePrefix = {arXiv},
  primaryClass  = {math.NA},
  % doi         = {10.48550/arXiv.XXXX.XXXXX},
  url           = {https://github.com/lobpcg/math/tree/main/Inexact_Lanczos/Stein_horizon_growth}
}
```
