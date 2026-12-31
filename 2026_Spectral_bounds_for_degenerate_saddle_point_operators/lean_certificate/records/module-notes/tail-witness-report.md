# Corollary 4.3 with nonclosed leading range

`Saddle.nonclosed_exact_threshold_witness` proves the existence claim for every positive threshold t, every positive constraint gap b, and every k in (0,1]. The witness is one saddle operator on the real primal Hilbert space ℝ ⊕ ℝ ⊕ ℓ² and the multiplier space ℝ ⊕ ℓ². Its leading finite block is diag(t,0), extended by the manuscript's positive ℓ² diagonal with coefficients t/(j+1), indexed from j=1. Its finite constraint row is b(√(1−k²),k), extended by bI.

| Assertion for this operator | Lean declaration |
|---|---|
| A is positive, has norm exactly t, and has nonclosed range | extendedLeading_positive; extendedLeading_norm; extendedLeading_range_not_closed |
| B is surjective and its original, optimal constraint infimum equals b | extendedConstraint_onto; extended_gap_exact |
| Common primary kernel is zero; the normal constraint kernel has a unit vector | extended_leading_common_kernel; nonclosed_exact_threshold_witness |
| Projection onto the actual inclusive spectral subspace at t, restricted to the whole constraint kernel, retains precisely its first coordinate | extended_cut_kernel |
| The actual angular infimum at t is k | extended_cut_gap; nonclosed_exact_threshold_witness |
| The least positive spectral value equals the prescribed cubic root, including k=1 | extended_block_attainment; nonclosed_exact_threshold_witness |

The endpoint proof lifts an actual eigenvector of the finite three-dimensional matrix to the enlarged saddle block by zero extension. The proof explicitly evaluates the Hilbert-space adjoint on the lifted multiplier. A positive pencil exclusion for the entire enlarged operator rules out eigenvalues and continuous spectrum below that root. The final statement uses the complexification of the Hilbert-product block. The cutoff comes from the canonical power threshold in `Saddle.SpectralBridge`.

The source SHA-256 is `a907290a25afb8e2452e8624bc507c257c820e564b32a616859c1c2ef84d55ec`. Lean 4.36.0 compiled it with warnings treated as errors and `leanchecker --verbose Saddle.TailWitness` replayed it. A separate audit of each of the 24 top-level declarations found only standard Lean axioms from the set `propext`, `Classical.choice`, and `Quot.sound`.
