import Saddle.OriginalCap
import Saddle.SupProfileLink
import Saddle.SupCapIntegral

/-! # Sharp upper-tail data on the original reduced constraint kernel

The universal implication uses the actual projection infima. The same law
determines the root and a saddle operator with equality at every threshold.
In particular there is no hypothesis supplying spectral measures of vectors.
-/

namespace Saddle
open Set MeasureTheory ContinuousLinearMap
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Cap data on the original reduced kernel exclude spectrum of the full
block even when it has common primal null vectors or redundant multipliers. -/
theorem original_cap_curve_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M b : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hsupp : μ (Icc 0 M)ᶜ = 0) (hpos : 0 < μ.real (Ioc 0 M))
    (hB : b ≤ constraintBlockGap B)
    (hc : ∀ t ∈ Ioc 0 M, (∫ x, min x t ∂μ) ≤
      rayleighLower (hilbertCap A ha t) (B.ker ⊓ primalSpace A B)) :
    ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B) := by
  let U := primalSpace A B
  let C := reducedA A B
  let D := reducedB A B
  have hC : C.IsPositive := load_compression_positive A ha U
  let w : U := ⟨v.val,v.property.2⟩
  have hw : D w = 0 :=
    Subtype.ext ((reduction_action A B ha.isSymmetric w 0).2.1.trans v.property.1)
  let u : D.ker := ⟨w,hw⟩
  have hu : ‖u‖ = 1 := hv
  intro s hs
  apply (nonzero_reduction A B ha.isSymmetric hs.1.ne').not.mpr
  refine sample_cap_curve_exclusion C D hC u hu μ hM hb hsupp hpos ?_ ?_ s hs
  · exact fun z hz => (mul_le_mul_of_nonneg_right hB (norm_nonneg z)).trans
      (original_reduced_constraint_bound A B ha z hz)
  · exact fun t ht => (hc t ht).trans_eq (original_cap_infimum A B ha ht.1).symm

omit [CompleteSpace H] [CompleteSpace V] in
/-- A nonempty unit sphere and a scaled isometry on the orthogonal complement
give equality for the original infimum defining the constraint gap. -/
theorem constraint_gap_of_scaled_isometry (B : H →L[ℝ] V) {b : ℝ}
    (hz : ∃ z ∈ B.kerᗮ, ‖z‖ = 1) (hg : ∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) :
    constraintBlockGap B = b := by
  obtain ⟨z,hz,h1⟩ := hz
  unfold constraintBlockGap
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨z,hz,h1,by rw [hg z hz,h1,mul_one]⟩
  · rintro _ ⟨x,hx,hx1,rfl⟩
    rw [hg x hx,hx1,mul_one]

/-- Sharp general-profile endpoint. Its universal assertion holds without
an upper bound on the leading norm. Its attaining operator has norm exactly
M, constraint gap exactly b and the specified profile G at every height. -/
theorem intrinsic_profile_optimum {M b : ℝ} (hM : 0 < M) (hb : 0 < b) {G : ℝ → ℝ}
    (hG_range : ∀ u ∈ Ioc 0 M, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 M))
    (hG_left : ∀ u ∈ Ioc 0 M, ContinuousWithinAt G (Iic u) u)
    (hG_pos : ∃ u ∈ Ioc 0 M, 0 < G u) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), μ = profileMeasure hG_range hG_anti ∧
      μ (Icc 0 M)ᶜ = 0 ∧ 0 < μ.real (Ioc 0 M) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = G u) ∧
      profileEdge μ b ∈ Ioc 0 b ∧
      (∀ s ∈ Ioo 0 b, profileF μ b s = 1 ↔ s = profileEdge μ b) ∧
      (∀ (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive),
        (∃ v : ↥(B.ker ⊓ primalSpace A B), ‖v‖ = 1) → b ≤ constraintBlockGap B →
        (∀ t ∈ Ioc 0 M, have : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A ha t
          G t ≤ (projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t))^2) →
        ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      (let HF := WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))
       let VF := WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))
       ∃ (A : HF →L[ℝ] HF) (B : HF →L[ℝ] VF) (ha : A.IsPositive),
         ‖A‖ = M ∧ Function.Surjective B ∧ A.ker ⊓ B.ker = ⊥ ∧
         (∃ x : ↥(B.ker ⊓ primalSpace A B), ‖x‖ = 1) ∧
         constraintBlockGap B = b ∧
         (∀ t ∈ Ioc 0 M, have : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A ha t
           (projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t))^2 = G t) ∧
         IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (profileEdge μ b) ∧
         ∃ w ≠ 0, block A B w = profileEdge μ b • w) := by
  let μ := profileMeasure hG_range hG_anti
  obtain ⟨hμ,hs,ht⟩ := profileMeasure_spec hM hG_range hG_anti hG_left
  have hp : 0 < μ.real (Ioc 0 M) := by
    obtain ⟨u,hu,hgu⟩ := hG_pos
    have hu' : 0 < μ.real (Icc u M) := hgu.trans_eq (ht u hu).symm
    exact hu'.trans_le (measureReal_mono (fun _ hx => ⟨hu.1.trans_le hx.1,hx.2⟩))
  obtain ⟨h0,hb',hr,_⟩ := profileEdge_spec μ hs hb hp
  refine ⟨μ,hμ,rfl,hs,hp,ht,⟨h0,hb'⟩,?_,?_,?_⟩
  · intro s hs'
    constructor
    · intro he
      have hl : profileEdge μ b < b := by
        classical
        unfold profileEdge
        split_ifs with hex
        · exact hex.choose_spec.1.2
        · exact (hex ⟨s,hs',he⟩).elim
      exact profile_root_unique μ hs hs' ⟨h0,hl⟩ he (hr hl)
    · rintro rfl
      exact hr hs'.2
  · rintro A B ha ⟨v,hv⟩ hB hG
    apply original_cap_curve_exclusion A B ha v hv μ hM hb hs hp hB
    apply profile_cap_link A ha _ v hv μ hs
    exact fun t hu => (ht t hu).trans_le (hG t hu)
  · obtain ⟨A,B,ha,hN,ho,hk,hv,hz,hg,_,hprof,hx,hm,hw⟩ :=
      full_curve_witness μ hM hs hb hp
    have hker : B.ker ⊓ primalSpace A B = B.ker := by simp [primalSpace,hk]
    refine ⟨A,B,ha,hN,ho,hk,?_,constraint_gap_of_scaled_isometry B hz hg,?_,?_,hw⟩
    · rw [hker]
      exact hv
    · intro t hu
      rw [hker]
      exact (hprof t hu).trans (ht t hu)
    · exact ⟨⟨h0,hm⟩,fun s h => le_of_not_gt (fun hlt => hx s ⟨h.1,hlt⟩ h.2)⟩

end
end Saddle
