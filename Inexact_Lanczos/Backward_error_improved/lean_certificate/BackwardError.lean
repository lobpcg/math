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
public import BackwardError.BandProjector
public import BackwardError.EssentialSpectrum
public import BackwardError.ChannelModel
public import BackwardError.SpectralMeasure
public import BackwardError.BorelBoundary
public import BackwardError.BoundaryDensity
public import BackwardError.SheetTransfer

/-!
# Lean 4 Formal Certificate Suite for *Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters*

Root aggregator importing all seventeen formalization modules covering:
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
- `BackwardError.BandProjector`: Exact shifted polynomial Taylor identity (`polynomial_taylor_shifted`), projected Taylor identity (`projected_taylor_identity`), concrete real-Hilbert-space separated-band spectral projection `E_i(T)` under `0 < α < g_i / 2` with `‖H_i‖ ≤ 1`, orthogonal-complement lower bound, and uniqueness (`band_projector_of_isolated_band`), complete Remark 5.5 (`theorem_remark_ghost_birth_complete`, `theorem_remark_ghost_birth_zero_radius`), and Remark 4.3 band-projection identification `E_i(A_op) = E_i^{(0)}` under block commutation and `0 < α < g_i / 2` (`remark_greenbaum_cluster_band_identification`).
- `BackwardError.EssentialSpectrum`: Weyl and Fredholm essential spectra over `[RCLike 𝕜]`, inclusion in ordinary spectrum (`weylEssSpec_subset_spectrum`), Weyl–Fredholm equivalence for bounded self-adjoint operators (`weylEssSpec_eq_fredholmEssSpec`), accumulation-point membership in essential spectrum (`weylEssSpec_of_accPt_spectrum`, `accPt_Icc_of_lt`), invariance under finite-rank and symmetric rank-two perturbations (`weylEssSpec_add_finiteRank`, `weylEssSpec_add_rankTwo`, `fredholmEssSpec_add_finiteRank`), direct-sum essential-spectrum calculus (`weylEssSpec_prodDiagCLM`, `weylEssSpec_prodDiagCLM_finite_left`, `weylEssSpec_piDiagCLM`), and `SheetSpace N` specialization (`sheet_coupled_essSpec_eq`).
- `BackwardError.ChannelModel`: Unified complex `L²(ℝ, dμ_i; ℂ)` channel model for arbitrary prescribed atom-free probability measures `{dμ_i}` on `[-1, 1]` (permitting arbitrary singular-continuous components alongside AC parts): affine multiplication essential and full spectrum (`mulAffineCLM_essSpec_eq`, `mulAffineCLM_spectrum_eq`), exact endpoint inverse moment bound (`mulCoordCLM_endpoint_inverse_moment`), exact coupled Weyl and Fredholm essential spectrum `σ_ess(A_coup) = ⋃_i (λ_i + α_tail supp μ_i)` (`channelModel_essSpec_eq`), coupled full-width spectral equality `σ(A_coup) = σ_ess(A_coup) = Λ_{α_opt}` (`channelModel_full_width_spectrum_eq`), exact norm-`α_opt` admissibility with `C_eff = ∑_i ξ_i² C_{μ_i}` (`channelModel_coupled_admissible`), exact upper-half-plane Sherman–Morrison resolvent formula with `Im M_tail(z) > 0` (`channelModel_upperHalfPlane_resolvent`), and minimal-escape complex large-modulus asymptotic `z^{d+1} φ_1(z) → -ν_d` plus exact zero-count bound `≤ Nm - 1` (`channelModel_transfer_finite_zeros`).
- `BackwardError.SpectralMeasure`: Pure stock Mathlib Borel spectral measure `spectralMeasure T hT φ` via continuous functional calculus (`cfc`) and Riesz–Markov–Kakutani (`RealRMK.rieszMeasure`): compact support in `[-‖T‖, ‖T‖]` (`spectralMeasure_support_subset`), total mass `‖φ‖²` (`spectralMeasure_univ`), continuous-function integration (`spectralMeasure_integral_eq`), exact upper/lower-half-plane resolvent Borel-transform identity (`spectralMeasure_resolvent_eq`), exact polynomial norm identity (`spectralMeasure_aeval_norm_sq`), pure-point singularity (`spectralMeasure_singular_of_mem_purePoint`), positive-AC-density pure-point exclusion + exact Lanczos nontermination (`not_mem_purePoint_and_nontermination_of_ac_pos`), and finite-dimensional invariant/Krylov pure-point membership (`mem_purePointSubspace_of_finite_invariant_subspace`, `mem_purePointSubspace_of_orbit_subset_finite`).
- `BackwardError.BorelBoundary`: Pure stock Mathlib vertical Borel-transform boundary theory for arbitrary finite Borel measures `μ : Measure ℝ`: vertical imaginary-part Poisson boundary limit (`borelTransform_im_tendsto_rnDeriv_ae`), affine-weighted sum Radon–Nikodym formula (`affine_sum_rnDeriv_ae`), non-tangential Disk Fatou theorem (`diskPoisson_nontangential_tendsto_ae`), Hardy `H^∞(𝔻)` Poisson representation (`bounded_holomorphic_disk_poisson_repr`), Jensen boundary nonvanishing (`disk_boundary_ae_ne_one`), and Cayley–Fatou–Jensen a.e. finite complex and real-part vertical Borel limits (`borelTransform_tendsto_finite_ae`, `borelTransform_re_tendsto_finite_ae`).
- `BackwardError.BoundaryDensity`: Complete end-to-end Stage-2 certification on the unified prescribed-measure coupled channel operator `A_coup`: master Appendix A transformed AC density formula and positive-AC-mass nontermination (`channelModel_coupled_ac_density_formula`), complete Corollary 3.3(ii) at exact minimal norm `α_opt` (`corollary_cont_spec_coupled_ac_density_and_nontermination`) and strict `α > α_opt` (`corollary_cont_spec_strict_alpha_ac_density_and_nontermination`), and complete variable-block Theorem 6.1(i) (`theorem_block_lift_coupled_ac_density_and_nontermination`).
- `BackwardError.SheetTransfer`: Complete transfer of both Stage-1 and Stage-2 prescribed-measure spectral results onto the manuscript's actual fixed real `SheetSpace N` `LiftedRealization` for arbitrary eigenvalue multiplicities `m_i ≥ 1`: real and complex orthonormal-polynomial Jacobi isomorphisms (`jacobiEquivℝ`, `jacobiEquivℂ`), canonical real Jacobi tail endpoint inverse-moment bound (`sheetJacobiTail_endpoint_inverse_moment`), exact unitary equivalence `SheetSpaceℂ N ≃ₗᵢ ChannelSpace m N μ ⊕ SpectatorSpace` (`sheetChannelEquiv`, `sheetChannelEquiv_intertwine`), literal Borel spectral-measure equality (`spectralMeasure_eq_of_aeval_inner_eq`), exact real/complexified essential spectrum and full-width equality (`sheet_prescribed_essSpec_and_full_width_eq`), complete literal-`LiftedRealization` fixed-`SheetSpace N` AC density, pure-point exclusion, and complex/real Lanczos nontermination theorems (`corollary_cont_spec_sheet_prescribed_complete`, `corollary_cont_spec_sheet_strict_alpha_complete`, `theorem_block_lift_sheet_prescribed_complete`), and trajectory-level paper-facing assembly theorems covering Corollary 3.3(i) uncoupled ordinary/Weyl/Fredholm spectrum and pure-point membership (`corollary_cont_spec_uncoupled_mem_purePoint`), Corollary 3.3(ii) exact fixed-frame minimal-norm equivalence (`corollary_cont_spec_exact_alpha_iff`), scalar unsaturated exact-`α_opt` and strict-slack specializations (`scalar_prefix_transfer`, `corollary_cont_spec_sheet_scalar_unsat_exact`, `corollary_cont_spec_sheet_scalar_strict_alpha`), and Theorem 6.1(i) general exact-`α_opt` block escape plus unconditional strict-slack variable-block continuation (`terminal_reach_implies_transfer`, `theorem_block_lift_sheet_general_escape`, `theorem_block_lift_sheet_strict_alpha`).

## Scope Notes and Formalization Boundaries (Not Paper Errors)

Every theorem, lemma, corollary, remark, and counterexample in this suite compiles without proof
placeholders and relies solely on Lean's three standard logical foundations (`propext`,
`Classical.choice`, `Quot.sound`), with zero external library dependencies beyond stock Mathlib
`v4.36.0`. All analytical results of Sections 1–6, Section 8 counterexamples, and Appendix A —
including the full Stage-1 and Stage-2 prescribed-measure spectral-type, essential-spectrum,
vertical Borel boundary-limit, transformed AC density, pure-point exclusion, and Lanczos
nontermination proofs for Corollary 3.3(ii) and Theorem 6.1(i), as well as concrete separated-band
spectral projections for Remarks 4.3 and 5.5 — are formally certified. For transparency, the
following non-formalizable qualitative or open prose items lie outside formal Lean certification:

1. **Remark 3.2 Qualitative Floating-Point Discussion (`BackwardError.MinimalLift`):**
   The Lean declarations establish exact operator-norm inequalities, the scalar Rayleigh chain,
   the sharpness witness, and counterexamples for supplied matrices; Remark 3.2's discussion of
   Chen's qualitative horizon-dependent parameter bound under its cited assumptions and the
   empirical unit-roundoff dependence lies outside formal matrix-norm certification.
2. **Remark 5.5 Heuristic Arrival Discussion (`BackwardError.BandProjector`, `BackwardError.GhostGeometry`):**
   The exact projected Taylor expansion, separated-band spectral projector `E_i(T)` with `‖H_i‖ ≤ 1`,
   and band-residual/alignment bounds are formally proved; the remark's qualitative discussion of
   sequential ghost arrival is explicitly heuristic in the manuscript.
3. **Section 8 Open Problem 4 (`BackwardError.SpectralExtensions`):**
   Exact finite-spectrum core intertwining and the algebraic two-term matrix-function telescoping
   split are formally proved in `SpectralExtensions.lean`; analytic regularity bounds for matrix
   functions `f(A) q_1` are an open research problem in the manuscript itself.
-/
