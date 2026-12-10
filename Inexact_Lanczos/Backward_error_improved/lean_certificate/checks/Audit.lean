import BackwardError
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-!
Transitive kernel axiom audit for every declaration defined under `BackwardError.*`
(including private auxiliary lemmas and generated definitions), plus explicit verification
that every headline manuscript theorem/lemma/corollary/remark/counterexample is present
in the environment.
Fails immediately if any custom `axiom`, `sorryAx`, non-standard axiom, or missing
headline declaration is detected.
-/
run_cmd do
  let env ← getEnv
  let required : Array Name := #[
    `BackwardError.weyl_sorted_eigenvalues,
    `BackwardError.weyl_sorted_singVal,
    `BackwardError.singVal_le_l2_opNorm_of_rank_le,
    `BackwardError.core_alignment_iff_intertwine,
    `BackwardError.lemma_core_identities,
    `BackwardError.paige_gram_identity,
    `BackwardError.stackedLift_isometry,
    `BackwardError.stackedLift_blockSum_recovery,
    `BackwardError.compressedResidual_isHermitian,
    `BackwardError.davisDelta_properties,
    `BackwardError.davisDelta_optimal,
    `BackwardError.davis_slack_quad,
    `BackwardError.coreMatrix_add_sorted_weyl,
    `BackwardError.theorem_minimal_Q,
    `BackwardError.zeroBlockDelta_norm_bounds,
    `BackwardError.zeroBlockDelta_sharpness_witness,
    `BackwardError.remark32_scalar_rayleigh_chain,
    `BackwardError.corollary_cont_spec_uncoupled,
    `BackwardError.corollary_cont_spec_necessity,
    `BackwardError.corollary_cont_spec_coupled,
    `BackwardError.coupled_resolvent_identity,
    `BackwardError.stieltjes_ac_density_pos,
    `BackwardError.corollary_cont_spec_strict_alpha,
    `BackwardError.tailCosine_endpoint_inverse_moment,
    `BackwardError.coupled_freeTail_nontermination_of_min_escape,
    `BackwardError.corollary_cont_spec_coupled_freeTail_nontermination,
    `BackwardError.corollary_cont_spec_strict_alpha_freeTail_nontermination,
    `BackwardError.theorem_necessary_alpha,
    `BackwardError.selfAdj_poly_opNorm_le,
    `BackwardError.theorem_minpoly_lb_general,
    `BackwardError.theorem_minpoly_lb,
    `BackwardError.remark_greenbaum_cluster,
    `BackwardError.remark_greenbaum_cluster_block_commuting,
    `BackwardError.lemma_lifted_trapping,
    `BackwardError.lemma_lifted_trapping_of_prefix,
    `BackwardError.lemma_lifted_trapping_of_tridiag,
    `BackwardError.theorem_rank_collapse,
    `BackwardError.theorem_bright_dark,
    `BackwardError.corollary_svd_extract_general,
    `BackwardError.corollary_svd_extract_simple,
    `BackwardError.remark_ghost_birth,
    `BackwardError.sheet_shift_rigidity,
    `BackwardError.theorem_sheet_shift,
    `BackwardError.corollary_off_cluster,
    `BackwardError.theorem_sheet_saturation,
    `BackwardError.theorem_energy_conservation_and_no_cancel,
    `BackwardError.theorem_bright_dark_sheets,
    `BackwardError.remark_right_sv_alignment,
    `BackwardError.remark_gram_trace_identity,
    `BackwardError.remark_excited_rank_detection,
    `BackwardError.strictBlockUpper_pow_eq_zero,
    `BackwardError.blockGramSplit,
    `BackwardError.theorem_block_lift_krylov_reach,
    `BackwardError.theorem_block_lift_coupled_freeTail_nontermination,
    `BackwardError.theorem_block_minpoly_lb,
    `BackwardError.theorem_block_saturation,
    `BackwardError.example_sec3_nonminimality,
    `BackwardError.example_cor33_saturation_sharp,
    `BackwardError.example_sec8_tail_obstruction,
    `BackwardError.example_sec8_tail_obstruction_cluster_gap,
    `BackwardError.example_sec8_fixed_start_tighter,
    `BackwardError.example_sec8_hidden_start_tighter,
    `BackwardError.example_thm61_zero_radius_control,
    `BackwardError.example_rem32_signed_weights_control,
    `BackwardError.example_rem32_separate_norms_control,
    `BackwardError.example_thm62_specialization_control,
    `BackwardError.coreOp_spectrum_eq_physical,
    `BackwardError.coreOp_eigenspace_infinite_mult,
    `BackwardError.core_func_intertwining,
    `BackwardError.matrix_function_error_split,
    `BackwardError.freeTailOp_norm_eq_one,
    `BackwardError.freeTailOp_spectrum_eq_Icc,
    `BackwardError.freeTailOp_semicircle_moments,
    `BackwardError.freeTailOp_endpoint_inverse_moment,
    `BackwardError.uncoupled_freeTail_spectrum_eq_Lambda,
    `BackwardError.legendre_endpoint_inverse_moment_eq,
    `BackwardError.legendre_endpoint_inverse_moment_diverges,
    `BackwardError.legendre_full_width_obstruction,
    `BackwardError.polynomial_taylor_shifted,
    `BackwardError.projected_taylor_identity,
    `BackwardError.band_projector_of_isolated_band,
    `BackwardError.theorem_remark_ghost_birth_complete,
    `BackwardError.theorem_remark_ghost_birth_zero_radius,
    `BackwardError.remark_greenbaum_cluster_band_identification,
    `BackwardError.weylEssSpec_subset_spectrum,
    `BackwardError.weylEssSpec_add_finiteRank,
    `BackwardError.weylEssSpec_add_rankTwo,
    `BackwardError.weylEssSpec_eq_fredholmEssSpec,
    `BackwardError.fredholmEssSpec_add_finiteRank,
    `BackwardError.weylEssSpec_of_accPt_spectrum,
    `BackwardError.weylEssSpec_prodDiagCLM,
    `BackwardError.weylEssSpec_prodDiagCLM_finite_left,
    `BackwardError.weylEssSpec_piDiagCLM,
    `BackwardError.sheet_coupled_essSpec_eq,
    `BackwardError.mulAffineCLM_essSpec_eq,
    `BackwardError.mulAffineCLM_spectrum_eq,
    `BackwardError.mulCoordCLM_endpoint_inverse_moment,
    `BackwardError.channelModel_essSpec_eq,
    `BackwardError.channelModel_full_width_spectrum_eq,
    `BackwardError.channelModel_coupled_admissible,
    `BackwardError.channelModel_upperHalfPlane_resolvent,
    `BackwardError.channelModel_transfer_finite_zeros,
    `BackwardError.spectralMeasure_support_subset,
    `BackwardError.spectralMeasure_univ,
    `BackwardError.spectralMeasure_integral_eq,
    `BackwardError.spectralMeasure_resolvent_eq,
    `BackwardError.spectralMeasure_aeval_norm_sq,
    `BackwardError.spectralMeasure_singular_of_mem_purePoint,
    `BackwardError.not_mem_purePoint_and_nontermination_of_ac_pos,
    `BackwardError.mem_purePointSubspace_of_finite_invariant_subspace,
    `BackwardError.mem_purePointSubspace_of_orbit_subset_finite,
    `BackwardError.borelTransform_im_tendsto_rnDeriv_ae,
    `BackwardError.affine_sum_rnDeriv_ae,
    `BackwardError.diskPoisson_nontangential_tendsto_ae,
    `BackwardError.bounded_holomorphic_disk_poisson_repr,
    `BackwardError.disk_boundary_ae_ne_one,
    `BackwardError.borelTransform_tendsto_finite_ae,
    `BackwardError.borelTransform_re_tendsto_finite_ae,
    `BackwardError.channelModel_coupled_ac_density_formula,
    `BackwardError.corollary_cont_spec_coupled_ac_density_and_nontermination,
    `BackwardError.corollary_cont_spec_strict_alpha_ac_density_and_nontermination,
    `BackwardError.theorem_block_lift_coupled_ac_density_and_nontermination,
    `BackwardError.jacobiEquivℝ,
    `BackwardError.jacobiEquivℂ,
    `BackwardError.sheetJacobiTail_endpoint_inverse_moment,
    `BackwardError.sheetChannelEquiv,
    `BackwardError.sheetChannelEquiv_intertwine,
    `BackwardError.spectralMeasure_eq_of_aeval_inner_eq,
    `BackwardError.sheet_prescribed_essSpec_and_full_width_eq,
    `BackwardError.corollary_cont_spec_sheet_prescribed_complete,
    `BackwardError.corollary_cont_spec_sheet_strict_alpha_complete,
    `BackwardError.theorem_block_lift_sheet_prescribed_complete,
    `BackwardError.mem_purePointSubspace_of_real_head_orbit,
    `BackwardError.corollary_cont_spec_uncoupled_mem_purePoint,
    `BackwardError.corollary_cont_spec_exact_alpha_iff,
    `BackwardError.scalar_prefix_transfer,
    `BackwardError.corollary_cont_spec_sheet_scalar_unsat_exact,
    `BackwardError.corollary_cont_spec_sheet_scalar_strict_alpha,
    `BackwardError.terminal_reach_implies_transfer,
    `BackwardError.theorem_block_lift_sheet_general_escape,
    `BackwardError.theorem_block_lift_sheet_strict_alpha
  ]
  for r in required do
    unless env.contains r do
      throwError "Required headline theorem missing from environment: {r}"
  let mut names : Array Name := #[]
  let mut theoremCount : Nat := 0
  let mut modules : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`BackwardError).isPrefixOf mod do continue
    modules := modules.insert mod
    match ci with
    | .axiomInfo _ => throwError "Forbidden project axiom detected: {n}"
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    names := names.push n
  unless theoremCount > 0 do
    throwError "No certificate theorems were found in BackwardError.*"
  let whitelist : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenAxioms : NameSet := {}
  for n in names do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless whitelist.contains a do
        throwError "Unexpected transitive axiom in {n}: {a}"
      seenAxioms := seenAxioms.insert a
  let axList := seenAxioms.toArray.qsort Name.lt |>.toList
  logInfo m!"AUDIT PASS. {names.size} declarations in {modules.toList.length} modules; {theoremCount} theorem declarations (including auxiliary lemmas); all {required.size} headline theorems verified. Transitive axioms: {axList}."
