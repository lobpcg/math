import Saddle.ProfileClosureMeasure

/-! Realize the intrinsic upper projection data as an actual countably
additive scalar Borel measure. The closed upper cut is left continuous
even when a spectral threshold carries positive mass. -/

namespace Saddle
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def profileVectorTail (A : H →L[ℝ] H) (hA : A.IsPositive)
    (x : H) (u : ℝ) : ℝ :=
  let _ := powerThreshold_complete A hA u
  ‖(powerThresholdSpace A u).starProjection x‖ ^ 2

theorem profileVectorTail_mono (A : H →L[ℝ] H) (hA : A.IsPositive) (x : H)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    profileVectorTail A hA x u ≤ profileVectorTail A hA x t := by
  let _ := powerThreshold_complete A hA t
  let _ := powerThreshold_complete A hA u
  have hi := powerThreshold_antitone A hA ht htu
  have h := (powerThresholdSpace A u).norm_starProjection_apply_le
    ((powerThresholdSpace A t).starProjection x)
  rw [nested_proj _ _ hi] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Increasing the lower endpoint up to u retains the eigenspace at u. -/
theorem profile_low_closure (A : H →L[ℝ] H) (hA : A.IsPositive) {u : ℝ} (hu : 0 < u) :
    (⨆ i : Ioo 0 u, (powerThresholdSpace A i)ᗮ).topologicalClosure =
      (powerThresholdSpace A u)ᗮ := by
  let E := fun i : Ioo 0 u => powerThresholdSpace A i
  let _ : ∀ i, CompleteSpace (E i) := fun i => powerThreshold_complete A hA i
  have he : (⨅ i, E i) = powerThresholdSpace A u := by
    apply le_antisymm
    · apply powerThreshold_maximal A hA hu.le
      · intro z hz
        exact (Submodule.mem_iInf E).mpr (fun i =>
          (powerThreshold_spec A hA i.property.1).2.2 z ((Submodule.mem_iInf E).mp hz i))
      · intro z hz
        have ht : Tendsto (fun t : ℝ => t * ‖z‖^2) (𝓝[<] u) (𝓝 (u * ‖z‖^2)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hu] with t h
        exact (powerThreshold_spec A hA h.1).2.1 z
          ((Submodule.mem_iInf E).mp hz (⟨t,h⟩ : Ioo 0 u))
    · exact le_iInf (fun i => powerThreshold_antitone A hA i.property.1 i.property.2.le)
  change (⨆ i, (E i)ᗮ).topologicalClosure = _
  rw [← Submodule.orthogonal_orthogonal_eq_closure,← Submodule.iInf_orthogonal]
  have he' : (fun i => (E i)ᗮᗮ) = E := funext (fun i => (E i).orthogonal_orthogonal)
  rw [he',he]

theorem profileVectorTail_continuous (A : H →L[ℝ] H) (hA : A.IsPositive)
    (x : H) {u : ℝ} (hu : 0 < u) :
    ContinuousWithinAt (profileVectorTail A hA x) (Iic u) u := by
  let E := fun i : Ioo 0 u => powerThresholdSpace A i
  let U := fun i : Ioo 0 u => (E i)ᗮ
  let _ : ∀ i, CompleteSpace (E i) := fun i => powerThreshold_complete A hA i
  let _ : ∀ i, (U i).HasOrthogonalProjection := fun i =>
    inferInstanceAs (E i)ᗮ.HasOrthogonalProjection
  let _ := powerThreshold_complete A hA u
  have hm : Monotone U := fun i _ hij =>
    Submodule.orthogonal_le (powerThreshold_antitone A hA i.property.1 hij)
  have hcl : (⨆ i, U i).topologicalClosure = (powerThresholdSpace A u)ᗮ :=
    profile_low_closure A hA hu
  let _ : CompleteSpace (⨆ i, U i).topologicalClosure :=
    (⨆ i, U i).isClosed_topologicalClosure.completeSpace_coe
  have ht := Submodule.starProjection_tendsto_closure_iSup U hm x
  have htarget : (⨆ i, U i).topologicalClosure.starProjection x =
      x - (powerThresholdSpace A u).starProjection x := by
    exact (show ∀ (V : Submodule ℝ H) [V.HasOrthogonalProjection],
      V = (powerThresholdSpace A u)ᗮ →
      V.starProjection x = x - (powerThresholdSpace A u).starProjection x from
      fun _ _ h => by subst h; exact Submodule.starProjection_orthogonal_val x) _ hcl
  rw [htarget] at ht
  have hlim : Tendsto (fun i : Ioo 0 u => profileVectorTail A hA x i) atTop
      (𝓝 (profileVectorTail A hA x u)) := by
    have h := ((tendsto_const_nhds (x:=x)).sub ht).norm.pow 2
    rw [sub_sub_cancel] at h
    refine h.congr' (Eventually.of_forall ?_)
    intro i
    change ‖x - (E i)ᗮ.starProjection x‖ ^ 2 = ‖(E i).starProjection x‖ ^ 2
    rw [Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  let _ : Nonempty (Ioo 0 u) := (nonempty_Ioo.mpr hu).to_subtype
  apply tendsto_order.mpr
  constructor
  · intro L hL
    filter_upwards [Ioc_mem_nhdsLE hu] with w hw
    exact hL.trans_le (profileVectorTail_mono A hA x hw.1 hw.2)
  · intro R hR
    obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds hR)).exists
    filter_upwards [Ioc_mem_nhdsLE i.property.2] with w hw
    exact (profileVectorTail_mono A hA x i.property.1 hw.1.le).trans_lt hi

/-- The vector law on any prescribed spectral envelope. -/
theorem profileVectorLaw (A : H →L[ℝ] H) (hA : A.IsPositive) {Λ : ℝ}
    (hΛ : 0 < Λ) (_hbound : ‖A‖ ≤ Λ) (x : H) (hx : ‖x‖ = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 Λ)ᶜ = 0 ∧
      ∀ u ∈ Ioc 0 Λ, letI := powerThreshold_complete A hA u
                    μ.real (Icc u Λ) = ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 := by
  let G := profileVectorTail A hA x
  have hr : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1 := by
    intro u _
    let _ := powerThreshold_complete A hA u
    have h := (powerThresholdSpace A u).norm_starProjection_apply_le x
    rw [hx] at h
    exact ⟨sq_nonneg _,by exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)⟩
  have ha : AntitoneOn G (Ioc 0 Λ) :=
    fun _ hv _ _ h => profileVectorTail_mono A hA x hv.1 h
  exact ⟨profileMeasure hr ha, profileMeasure_spec hΛ hr ha
    (fun _ hu => profileVectorTail_continuous A hA x hu.1)⟩

end Saddle
