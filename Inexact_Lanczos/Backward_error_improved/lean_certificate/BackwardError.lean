module

public import BackwardError.MatrixHelpers
public import BackwardError.CoreFramework
public import BackwardError.MinimalLift
public import BackwardError.ContinuousTail
public import BackwardError.LowerBounds
public import BackwardError.GhostGeometry
public import BackwardError.SheetShift
public import BackwardError.BlockLanczos
public import BackwardError.Counterexamples
public import BackwardError.SpectralExtensions

/-!
# Lean 4 Formal Certificate Suite for *Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters*

Root aggregator importing all ten formalization modules covering:
- `BackwardError.MatrixHelpers`: Euclidean `ℓ²` operator norm, spectral decomposition, Courant–Fischer, and sorted Weyl inequalities for eigenvalues and singular values.
- `BackwardError.CoreFramework`: Definition 2.1 (`LiftedRealization`) and Lemma 2.2 (`lemma_core_identities`, eq. (2.1)).
- `BackwardError.MinimalLift`: Theorem 3.1 (`theorem_minimal_Q`, eqs. (3.1)–(3.2)), Remark 3.2 (`zeroBlockDelta_norm_bounds`, `zeroBlockDelta_sharpness_witness`, `remark32_scalar_rayleigh_chain`), and Appendix A Lemma A.1 (`davisDelta_properties`, `davisDelta_optimal`, `coreMatrix_add_sorted_weyl`, eq. (A.1)).
- `BackwardError.ContinuousTail`: Corollary 3.3(i)–(ii) (`corollary_cont_spec_uncoupled`, `corollary_cont_spec_necessity`, `corollary_cont_spec_coupled`, `coupled_resolvent_identity`, `stieltjes_ac_density_pos`, `corollary_cont_spec_strict_alpha`, `tailCosine_endpoint_inverse_moment`, `coupled_freeTail_nontermination_of_min_escape`, `corollary_cont_spec_coupled_freeTail_nontermination`, `corollary_cont_spec_strict_alpha_freeTail_nontermination`, eq. (3.3)).
- `BackwardError.LowerBounds`: Theorem 4.1 (`theorem_necessary_alpha`, eq. (4.1)), Theorem 4.2 (`theorem_minpoly_lb`, `theorem_minpoly_lb_general`, eq. (4.2)), and Remark 4.3 (`remark_greenbaum_cluster`, `remark_greenbaum_cluster_block_commuting`).
- `BackwardError.GhostGeometry`: Lemma 5.1 (`lemma_lifted_trapping`, `lemma_lifted_trapping_of_prefix`, `lemma_lifted_trapping_of_tridiag`, eqs. (5.1)–(5.3)), Theorem 5.2 (`theorem_rank_collapse`, eqs. (5.4)–(5.5)), Theorem 5.3 (`theorem_bright_dark`), Corollary 5.4 (`corollary_svd_extract_general`, `corollary_svd_extract_simple`, eq. (5.6)), and Remark 5.5 (`remark_ghost_birth`).
- `BackwardError.SheetShift`: Theorem 5.6 (`theorem_sheet_shift`, `sheet_shift_rigidity`, eqs. (5.7)–(5.9)), Corollary 5.7 (`corollary_off_cluster`, eq. (5.10)), Theorem 5.8 (`theorem_sheet_saturation`, eqs. (5.11)–(5.12)), Theorem 5.9 & Corollary 5.10 (`theorem_energy_conservation_and_no_cancel`, eqs. (5.13)–(5.14)), Theorem 5.11 (`theorem_bright_dark_sheets`, eq. (5.15)), Remark 5.12 (`remark_right_sv_alignment`), and Remark 5.13 (`remark_gram_trace_identity`, `remark_excited_rank_detection`, eq. (5.16)).
- `BackwardError.BlockLanczos`: Theorem 6.1(i)–(iii) (`strictBlockUpper_pow_eq_zero`, `blockGramSplit`, `isStrictBlockUpper_paigeK`, `paigeK_block_prefix_invariance`, `stackedLift_first_block_blockPartition`, `theorem_block_lift_krylov_reach`, `theorem_block_lift_coupled_freeTail_nontermination`, `theorem_block_minpoly_lb`, eqs. (6.1)–(6.3)) and Theorem 6.2 (`theorem_block_saturation`, eqs. (6.4)–(6.7)).
- `BackwardError.Counterexamples`: Section 3 non-minimality (`example_sec3_nonminimality`), Corollary 3.3(ii) saturation sharpness (`example_cor33_saturation_sharp`), Section 8 Open Problem 1 `q = 1` tail obstruction and cluster-gap limit (`example_sec8_tail_obstruction`, `example_sec8_tail_obstruction_cluster_gap`), Section 8 Open Problem 3 tighter lifts (`example_sec8_fixed_start_tighter`, `example_sec8_hidden_start_tighter`), and boundary qualification controls (`example_thm61_zero_radius_control`, `example_rem32_signed_weights_control`, `example_rem32_separate_norms_control`, `example_thm62_specialization_control`).
- `BackwardError.SpectralExtensions`: Section 1 eq. (1.1) core spectrum and infinite multiplicity (`coreOp_spectrum_eq_physical`, `coreOp_eigenspace_infinite_mult`), Section 8 Open Problem 4 matrix-function error split (`core_func_intertwining`, `matrix_function_error_split`), Section 3 / Corollary 3.3(i) free-tail Jacobi operator spectrum `[-1, 1]`, semicircle moments, endpoint inverse moment `C_μ = 2`, and full `Λ_{α_opt}` spectral equality (`freeTailOp_norm_eq_one`, `freeTailOp_spectrum_eq_Icc`, `freeTailOp_semicircle_moments`, `freeTailOp_endpoint_inverse_moment`, `uncoupled_freeTail_spectrum_eq_Lambda`), and Corollary 3.3(ii) uniform Legendre full-width converse obstruction (`legendre_endpoint_inverse_moment_eq`, `legendre_endpoint_inverse_moment_diverges`, `legendre_full_width_obstruction`).

## Remaining Formalization Gaps in Lean (Not Paper Errors)

Every theorem, lemma, corollary, remark, and counterexample in this suite compiles without proof
placeholders and uses only Lean's three standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`). For transparency and future Mathlib/Lean formalization work, the following items
record the exact analytic machinery from the manuscript that remains outside the scope of the
current Lean 4 (`v4.36.0`) + Mathlib certificate:

1. **Corollary 3.3(ii) & Theorem 6.1(i) — Prescribed Full-Measure `dμ_i` Realization, Same-Operator
   Borel Spectral Measure, Weyl Essential Spectrum, and Spectral-Measure Proof of Nontermination
   (`BackwardError.ContinuousTail`, `BackwardError.SpectralExtensions`,
   `BackwardError.BlockLanczos`):**
   - For the concrete Chebyshev-II / free-tail operator `α_tail • tailCosine m N` (both sub-critical
     width `0 < α_tail < α` and full width `α_tail = α` via `tailCosine_endpoint_inverse_moment`,
     `C_eff = 2`), the suite now proves end-to-end algebraic nontermination
     (`∀ p ≠ 0, Polynomial.aeval real.op p φ ≠ 0` and linear independence of `{real.op^n φ}`) on
     the same admissible coupled realization `real.op` — selecting the minimal escape degree `d` of
     the starting vector `φ` in `corollary_cont_spec_coupled_freeTail_nontermination` /
     `corollary_cont_spec_strict_alpha_freeTail_nontermination`, and extracting a unit first-block
     starting vector `u_1` from the terminal contraction hypothesis in
     `theorem_block_lift_coupled_freeTail_nontermination`.
   - Still unformalized: constructing the concrete channel realization `L²([-1, 1], dμ_i)` (or
     Jacobi realization) for arbitrary prescribed atom-free probability measures `{dμ_i}` on
     `[-1, 1]` (which may carry a singular-continuous component alongside a nonzero AC density
     `w_i(t) dt`) and linking arbitrary `{dμ_i}` to `C_eff = ∑_i ξ_i² C_{μ_i}` at both `α = α_opt`
     and `α > α_opt`; complexifying `SheetSpace N` to form the upper-half-plane resolvent
     `(A_coup - z I)⁻¹` (`Im z > 0`) and its scalar Borel/Stieltjes transform for the same coupled
     operator `A_coup`; proving Weyl's general essential-spectrum invariance theorem for finite-rank
     perturbations (`σ_ess(A_coup) = ⋃_i (λ_i + α_tail supp(μ_i))` and coupled full-width spectral
     equality `spec(A_coup) = Λ_{α_opt}`); and proving a.e. non-tangential boundary limits plus
     Stieltjes inversion to identify the positive AC spectral density `dν_{φ_1}^{ac}/dλ > 0` of the
     starting vector for that same coupled operator and deduce `φ_1 ∉ H_pp(A_coup)` (and hence
     nontermination) from its Borel spectral measure.
2. **Remark 4.3 & Remark 5.5 — Concrete Separated-Band Spectral Projection and Perturbed Taylor
   Expansion (`BackwardError.LowerBounds`, `BackwardError.GhostGeometry`):**
   - `remark_greenbaum_cluster_block_commuting` derives the off-band residual lower bound and
     leakage/observation-norm estimates for the core projection `E_i^{(0)}` under block commutation
     and `α < γ_i`, and `remark_ghost_birth` proves the band-residual and alignment bounds for any
     localized contraction `E_i_A`. Constructing the concrete separated-band Borel/CFC spectral
     projection `E_i(A) = 1_{[λ_i - α, λ_i + α]}(A)` on `SheetSpace N` under `α < g_i / 2`,
     identifying `E_i(A) = E_i^{(0)}` in the block-commuting case under `α < g_i / 2`, and
     formalizing the perturbed Taylor expansion `E_i(A) p(A) φ_1` remain for future Mathlib/Lean
     work.
3. **Remark 3.2 Floating-Point Discussion & Section 8 Open Problem 4 (`BackwardError.MinimalLift`,
   `BackwardError.SpectralExtensions`):**
   - The Lean declarations establish exact operator-norm inequalities, the scalar Rayleigh chain,
     the sharpness witness, and counterexamples for supplied matrices; Remark 3.2's discussion of
     Chen's qualitative horizon-dependent parameter bound under its cited assumptions and the
     empirical unit-roundoff dependence lies outside formal matrix-norm certification.
   - Section 8 Open Problem 4's analytic regularity bounds for matrix functions `f(A) q_1` are an
     open research problem in the manuscript itself (the exact core intertwining and algebraic
     two-term telescoping split are formally proved in `SpectralExtensions.lean`).
-/
