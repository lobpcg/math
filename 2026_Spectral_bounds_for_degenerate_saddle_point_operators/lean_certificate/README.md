# Lean Certificate for Sharp Two-Sided Spectral Bounds for Degenerate Saddle Point Problems

The entry point [Saddle.lean](Saddle.lean) imports the certificate for Andrew V. Knyazev's [manuscript](../saddle_point_spectral_bounds.tex). The [numbered-result table](records/coverage/numbered-results.csv) records the proved scope and qualifications for all 14 printed results, while archived finite-dimensional splitting and normalized comparisons remain verified in `Saddle/`. The [certification report](REPORT.md) records the mathematical scope, including the invariant-subspace characterization of the upper and lower spectral cutoffs, unconditional intrinsic general-profile exclusion, combined spectral caps, direct Section 4.3 Herzog–Mach and non-cap witnesses, and fixed-mesh Darcy decay.

## Reproduce

Use Elan, Git and Python 3.10 or newer. The [toolchain](lean-toolchain) selects Lean 4.36.0 and the [Lake manifest](lake-manifest.json) fixes Mathlib and its transitive dependencies. Run one command from this folder (using `bash verify.sh` works regardless of archive file-mode bits):

```bash
bash verify.sh
```

For Windows with Python, Git and Elan available on PATH:

```powershell
.\verify.ps1
```

The shared Python driver obtains the Mathlib modules imported by the proofs, builds the local sources in a fresh temporary directory with `-DwarningAsError=true`, audits transitive axioms, and invokes `leanchecker` on each of the 107 proof modules (plus compiling the import root `Saddle.lean`). It then reconciles the evidence index with the adjacent manuscript and exercises the verifier with a valid proof, a placeholder, a type error, and a nonstandard axiom. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Each invocation creates a new directory beneath `build/`. With the pinned packages and their compiled imports already available, `python replay.py --cached` skips the cache download. Use `--output PATH` to select a new result directory.

## Verification Records

| Path | Contents |
| :--- | :--- |
| [REPORT.md](REPORT.md) | Fourteen numbered results, archived comparisons, coverage scope and axiom policy |
| [records/coverage/claims.csv](records/coverage/claims.csv) | 109 proved groups at stated scope and 11 external, removed or interpretive groups |
| [records/coverage/occurrences.csv](records/coverage/occurrences.csv) | Locations in the released TeX and PDF (578 nonblank body lines) |
| [records/replay/](records/replay/) | Clean build, 1089 theorems and one lemma (1385 named declarations), kernel and axiom audit |
| [records/independent-semantics.md](records/independent-semantics.md) | Statement comparisons and limitations of the available evidence |
| [records/citations/](records/citations/) | Editions, source locators and status of the individual citation checks |

The formal sources and dependency pins match the archived Lean build byte for byte. The deployment verifier uses forward slashes for its module inventory on all platforms. New runs produce separate records.

## Scope and earlier records

[The revised evidence index](records/coverage/completed-links.csv) identifies the checked statements for the eight previously partial groups. All 14 numbered results have matching proofs within the conventions of [the report](REPORT.md). The exception table retains its schema for future updates.

The records in `records/module-notes`, `records/source-changes`, `records/independent-coverage` and `records/validation` describe earlier editions. For the current build use `records/replay`. Use the release summary and the coverage and citation tables for the current document hashes.
