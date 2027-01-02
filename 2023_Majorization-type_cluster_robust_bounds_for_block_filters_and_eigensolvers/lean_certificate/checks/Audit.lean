import MajorizationBounds
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-!
Transitive kernel axiom audit for every declaration defined under `MajorizationBounds.*`
(including private auxiliary lemmas and generated definitions), plus explicit verification
that every headline theorem, lemma, remark, sharpness witness, and qualification control
for Zhou–Argentati–Knyazev–Neymeyr (SIAM J. Matrix Anal. Appl. 44(4), 1852–1878, 2023,
doi:10.1137/23M1551729; arXiv:2201.04517) is present in the environment.
Fails immediately if any custom `axiom`, `sorryAx`, non-standard axiom, or missing
headline declaration is detected.
-/
run_cmd do
  let env ← getEnv
  let required : Array Name := #[
    `MajorizationBounds.weakMajorizes_comp_of_convex_monotone,
    `MajorizationBounds.weakMajorizes_of_weakLogMajorizes,
    `MajorizationBounds.weakMajorizes_pow_of_weakLogMajorizes,
    `MajorizationBounds.weakMajorizes_div_one_sub,
    `MajorizationBounds.exists_subspace_flag_inter,
    `MajorizationBounds.prod_singVal_mul_le,
    `MajorizationBounds.prod_singVal_mul_le_right,
    `MajorizationBounds.prod_singVal_mul_mul_le,
    `MajorizationBounds.lemma_2_2_product,
    `MajorizationBounds.lemma_2_2_quotient,
    `MajorizationBounds.lemma_2_1_tangent_singular_values,
    `MajorizationBounds.lemma_2_1_opNorm,
    `MajorizationBounds.lemma_3_1_biorthogonal,
    `MajorizationBounds.lemma_3_2_single_angle,
    `MajorizationBounds.lemma_3_3_aux_subspace,
    `MajorizationBounds.lemma_3_4_single_ritz,
    `MajorizationBounds.theorem_3_5_multi_angle_majorization,
    `MajorizationBounds.theorem_3_5_elim_aux,
    `MajorizationBounds.remark_3_1_abstract_invariant,
    `MajorizationBounds.lemma_3_6_squared_majorization,
    `MajorizationBounds.lemma_3_7_ritz_tangent_majorization,
    `MajorizationBounds.theorem_3_8_ritz_majorization,
    `MajorizationBounds.remark_3_2_abstract_ritz,
    `MajorizationBounds.remark_3_2_interior_sine_to_tangent,
    `MajorizationBounds.lemma_4_1_xi_gamma_identity,
    `MajorizationBounds.lemma_4_1_chebyshev_optimality,
    `MajorizationBounds.krylov_contains_poly_eval,
    `MajorizationBounds.theorem_4_2_block_lanczos_angles,
    `MajorizationBounds.theorem_4_2_block_lanczos_ritz,
    `MajorizationBounds.theorem_4_2_dominates_li_zhang_angles,
    `MajorizationBounds.theorem_4_2_dominates_li_zhang_ritz,
    `MajorizationBounds.shift_and_invert_posDef,
    `MajorizationBounds.shift_and_invert_eigenpair_equiv,
    `MajorizationBounds.shift_and_invert_krylov_pow,
    `MajorizationBounds.sharpness_witness_theorem_3_5,
    `MajorizationBounds.sharpness_witness_theorem_3_8,
    `MajorizationBounds.strict_improvement_over_li_zhang,
    `MajorizationBounds.control_weak_majorizes_not_componentwise,
    `MajorizationBounds.control_weak_majorizes_not_strong,
    `MajorizationBounds.control_reversed_order_breaks_majorization,
    `MajorizationBounds.control_orthogonal_subspaces_singular,
    `MajorizationBounds.control_zero_filter_rank_drop,
    `MajorizationBounds.control_zero_gap_cheb_no_decay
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
    unless (`MajorizationBounds).isPrefixOf mod do continue
    modules := modules.insert mod
    match ci with
    | .axiomInfo _ => throwError "Forbidden project axiom detected: {n}"
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    names := names.push n
  unless theoremCount > 0 do
    throwError "No certificate theorems were found in MajorizationBounds.*"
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
