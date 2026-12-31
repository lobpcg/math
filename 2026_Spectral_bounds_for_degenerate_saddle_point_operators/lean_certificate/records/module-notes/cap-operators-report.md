# Spectral caps on real Hilbert spaces

The proof constructs the entire cap family for a bounded positive operator on a complete real inner-product space. A closed range of the leading operator is required only for conclusions that explicitly use its positive lower edge m. The threshold-coercivity equivalence and its fixed-threshold exclusion have no such assumption.

| Manuscript assertion | Checked implementation |
|---|---|
| The high subspace is the closed upper cutoff. The operator acts as A below it and as tI on it. | `Saddle.hilbertCuts`, `Saddle.hilbertCap`, `Saddle.split_cap_form`. The positive operator provides the subspace and the cut laws through `Saddle.SpectralBridge`. |
| The cap is positive, below A and below tI. The operator is 1-Lipschitz in t, and its quadratic form is concave. | `Saddle.CapCutFamily.bounds`, `Saddle.CapCutFamily.op_lipschitz`, `Saddle.CapCutFamily.form_concave`, specialized to `Saddle.hilbertCuts A hA`. |
| The infimum over unit vectors in the reduced constraint kernel is 1-Lipschitz and concave. | `Saddle.rayleighLower`, `Saddle.CapCutFamily.profile_lipschitz`, `Saddle.CapCutFamily.profile_concave`. Any subspace containing a unit vector is allowed. |
| The endpoints are A_M = A and A_m = mD, with α_m = mκ². | `Saddle.CapCutFamily.cap_at_norm`, `Saddle.hilbert_cap_at_gap`, `Saddle.rayleigh_lower_projector`. The last identity allows the projection infimum to be unattained. |
| Some cap attains the maximum. Its cubic excludes the entire open positive interval below that value. | `Saddle.hilbert_cap_maximum_exclusion` combines both statements using the actual cap, the actual compressed coercivity, and the real block spectrum. |
| The cap test is equivalent to an existential affine inequality over [max(m,s), M], whose left member is concave. | `Saddle.hilbert_cap_feasibility`, `Saddle.hilbert_cap_test_concave`. |
| The two angles give αₜ ≥ mκ² + (t − m)κₜ². | `Saddle.hilbert_cap_two_angles` admits κₜ = 0 and t = m. |
| Positive compression is equivalent to a positive uniform high-cut projection at some positive threshold. | `Saddle.hilbert_coercivity_iff_threshold`. The proof chooses t = α/2 in the forward direction. |
| For fixed t, t kₜ² ≤ α ≤ t + (M − t)kₜ² and kₜ > 0 excludes (0, r(t, t kₜ²)) from the real block spectrum. | `Saddle.hilbert_threshold_coercivity_bounds`, `Saddle.hilbert_threshold_single_exclusion`. The upper estimate includes t = M. |
| In finite dimensions the general cap agrees with clipping the actual eigenvalues in an orthonormal eigenbasis, including eigenvalues exactly at t. | `Saddle.finiteCap`, `Saddle.hilbert_cap_eq_finite`. |

The source modules are `Saddle.CapOperators`, `Saddle.SplitCap`, and `Saddle.HilbertCap`. The complete-Hilbert construction uses the proved reducing decomposition and nesting of the canonical closed upper cuts. Its elementary comparison lemma considers operators that commute with the cut. The finite-dimensional construction supplies an independent eigenbasis realization.

All three modules compiled using Lean 4.36.0 with warnings treated as errors and passed independent kernel replay. All 50 named public declarations, comprising 41 theorems, seven definitions, one abbreviation, and one structure, were inspected with `#print axioms`. Each used only `propext`, `Classical.choice`, and `Quot.sound`. The modules contain no unfinished proofs.
