# Lean coverage for §§8.1 and 8.3

Both modules compile with Lean 4.36.0, the pinned project mathlib and warnings treated as errors. Each was replayed individually with `leanchecker --verbose`. The combined audit covers all 25 named declarations, with 20 theorems and five definitions. The transitive axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Both source files are free of proof placeholders and project axioms.

## Load response and equality

| Manuscript assertion | Formal result in namespace Saddle |
| --- | --- |
| Fixed-constraint subtraction in (8.2) produces a perturbation in the actual constraint kernel, with the orthogonally projected difference as its compressed right-hand side. | `load_difference` subtracts two equations using the same operators and constraint data. |
| The norm in the full reduced primal load space equals the reciprocal of the compressed Rayleigh infimum, including an unattained infimum. | `load_compressed_inverse_norm` constructs the bounded inverse of the actual positive compression and proves the norm identity for its composition with the orthogonal projection. The proof uses `load_exact_norm` and `load_proj_norm`. |
| Two-threshold response bound; comparison with the one-angle constant; strict improvement at positive second gap. | `load_two_threshold` derives coercivity, invertibility, and the projected-load bound from the actual directional infima and invariant band hypotheses. `load_threshold_inverse_bounds` proves all inequalities in (8.1), including strict improvement. |
| Orthogonal decomposition of the normal primary solution gives the unnumbered estimate after (8.1). | `load_primary_estimate` proves the inequality at any certified positive compression constant. `load_two_threshold` supplies the formula for that constant. |
| The same three-level instance realizes equality in (8.2) for all admissible data. | `load_witness_attains` and `load_full_witness` exhibit the unit load, the scaled primal response, and a multiplier in its two-dimensional orthogonal complement, verify both saddle equations, and prove the squared response norm. The existing `direction_facts`, `direction_attains`, and `witness_unit_tails` identify both angles of this very direction. |

The ambient Hilbert space in the general load theorems is the reduced primal space. They use the inherited Hilbert norm and an orthogonal projection into the actual kernel of the reduced constraint operator. The threshold theorem is parameterized by a closed invariant high subspace with its high-band energy bound and inclusion in the positive leading subspace. Identifying this subspace with a particular construction of the Borel spectral projection is a separate spectral-bridge obligation. Literature attributions about the Bott–Duffin inverse require source verification.

## Normalized matrix sharpness

`normalizedA` and `normalizedB` are the four-coordinate leading matrix and the two-row constraint matrix in the printed order. `normalizedSaddle` uses their actual block matrix. `normalized_rows` proves orthonormality. `normalized_leading_extrema` proves the two extrema of the unit-vector Rayleigh quotient, exactly 1/4 and 1. `normalized_high_angle` proves and attains the minimum of the squared high-coordinate norm over unit vectors annihilated by those very rows.

`normalized_block_shift` explicitly permutes the six primal and multiplier coordinates. `normalized_full_spectrum` characterizes the real matrix spectrum by the complete factored shifted determinant for every admissible value of the row parameters. `normalized_full_sharp` proves that 1/2 is the least positive spectral value at squared angle 5/12. `normalized_matrix_obstruction` proves the upper limit 4/5 on any uniform affine coefficient that bounds the true positive spectrum throughout this family. `normalized_full_bracket` certifies the strict rational enclosure (0.55061614, 0.55061615) for the least positive spectral value at squared angle 1/2. The general scalar lower bound over the normalized data belongs to the companion `Saddle.NormalizedEdge` module. The proof uses the latter's scalar polynomial and exact least-root results.

## Replay

Use the release's proof checker, or compile `Saddle/LoadResponse.lean` and `Saddle/NormalizedMatrix.lean` with their respective imports `Saddle.Angle` and `Saddle.NormalizedEdge` on the Lean search path. External replay succeeded when `leanchecker --verbose Saddle.LoadResponse` and `leanchecker --verbose Saddle.NormalizedMatrix` ran as separate processes, with one worker and a 64 MiB stack. The combined two-module checker invocation in one process segfaulted before the successful individual replays.

| File | SHA-256 |
| --- | --- |
| Saddle/LoadResponse.lean | f8379eac2eee20ae353bdf73c45c3370d012f32a39c61e023ff6d30c028b58db |
| Saddle/NormalizedMatrix.lean | ef743466b7aec6713e00646a9e7bae8aea07f6aa6a62e58e55113a1a2430d277 |
