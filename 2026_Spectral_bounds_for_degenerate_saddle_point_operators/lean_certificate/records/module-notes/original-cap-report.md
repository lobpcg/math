# Original saddle operators and spectral caps

The 18 theorems in `Saddle.OriginalCap` connect the real Hilbert-space cap construction to the original singular saddle block, its joint-kernel reduction, and the original numerical data. The proof allows infinite-dimensional spaces, a nonzero joint kernel, and a redundant multiplier space. The cutoff criterion for positive compression and the resulting cubic exclusion require no closed-range hypothesis on the leading operator.

| Quantity or statement | Theorem |
|---|---|
| The unit-vector infimum on the original reduced constraint kernel equals the defined constant `reducedAlpha A B`. It also equals the infimum computed directly from the reduced operators. | `original_rayleigh_lower`, `original_compression_infimum`, `original_reduced_alpha_identity` |
| The reduced cutoff is exactly the restriction of the ambient closed upper cutoff. Membership, orthogonal projection, and the full minimum projection norm agree. | `original_cut_membership`, `original_cut_projection`, `original_cut_gap` |
| The reduced and ambient caps act identically on the reduced primal space, and have the same compressed Rayleigh infimum. | `original_cap_action`, `original_cap_infimum` |
| The leading norm, leading-block minimum, constraint-block minimum, and original support angle are preserved. The original constraint-block minimum bounds the reduced constraint operator on its support. | `original_reduced_norm`, `original_reduced_block_constants`, `original_support_gap`, `original_reduced_constraint_bound` |
| The original cap excludes the open interval below its cubic root from the spectrum of the full original block. | `original_cap_exclusion` |
| The cap maximum exists with the original m, b, and M. Both endpoint coercivities agree with the manuscript and the maximizer gives the full-block spectral enclosure. | `original_cap_maximum` |
| The cap feasibility test keeps the exact original data. The two-angle coercivity and its cubic spectral bound hold simultaneously for the full original block. | `original_cap_test`, `original_two_angle_cap` |
| The original positive-compression criterion is equivalent to a strictly positive projection infimum at some positive threshold. Its fixed-threshold cubic applies to the full original block. | `original_alpha_iff_positive_threshold`, `original_openrange_exclusion` |

The module imports `Saddle.HilbertCap`, `Saddle.ProductInverse`, and `Saddle.LoadResponse`. Lean 4.36.0 compiled the module with warnings treated as errors. Independent kernel replay succeeded. All 18 public theorems use only `propext`, `Classical.choice`, and `Quot.sound` in the axiom audit.
