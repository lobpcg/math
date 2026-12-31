import Saddle.ProfileClosureLaw
import Saddle.LawCap

namespace Saddle
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Squared uniform lower projection, with the inclusive cut at each level. -/
noncomputable def profileGamma (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (u : ℝ) : ℝ :=
  letI := powerThreshold_complete A hA u
  (projectionGap N (powerThresholdSpace A u)) ^ 2

theorem profileGamma_le_tail (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (x : N) (hx : ‖x‖ = 1) (u : ℝ) :
    profileGamma A hA N u ≤ profileVectorTail A hA x u := by
  let _ := powerThreshold_complete A hA u
  have h := gap_properties N (powerThresholdSpace A u) x hx
  have hx' := h.2.2 x
  rw [hx,mul_one] at hx'
  exact pow_le_pow_left₀ h.1 hx' 2

theorem profileVectorTail_above (A : H →L[ℝ] H) (hA : A.IsPositive)
    (x : H) {u : ℝ} (hu : ‖A‖ < u) :
    letI := powerThreshold_complete A hA u
    (powerThresholdSpace A u).starProjection x = 0 := by
  let E := powerThresholdSpace A u
  let _ := powerThreshold_complete A hA u
  let z := E.starProjection x
  have h := (powerThreshold_spec A hA ((norm_nonneg _).trans_lt hu)).2.1
    z (E.orthogonalProjectionOnto x).property
  have h' := (real_inner_le_norm (A z) z).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm z) (norm_nonneg _))
  change z = 0
  by_contra hz
  have hlt := mul_lt_mul_of_pos_right hu (sq_pos_of_pos (norm_pos_iff.mpr hz))
  nlinarith only [h,h',hlt]

theorem profileGamma_above (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H)
    (v : N) (hv : ‖v‖ = 1) {u : ℝ} (hu : ‖A‖ < u) :
    profileGamma A hA N u = 0 := by
  have h := profileGamma_le_tail A hA N v hv u
  unfold profileVectorTail at h
  rw [profileVectorTail_above A hA v hu,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact le_antisymm h (sq_nonneg _)

theorem profileGamma_mono (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) :
    AntitoneOn (profileGamma A hA N) (Ici 0) := by
  intro u hu t _ hut
  let _ := powerThreshold_complete A hA u
  let _ := powerThreshold_complete A hA t
  have hsub : powerThresholdSpace A t ≤ powerThresholdSpace A u := by
    rcases (show 0 ≤ u from hu).eq_or_lt with rfl|hp
    · rw [at_zero_cut A hA]; exact le_top
    exact powerThreshold_antitone A hA hp hut
  exact pow_le_pow_left₀ (gap_properties N _ v hv).1 (gap_mono N _ _ hsub v hv) 2

/-- No measure or functional-calculus hypothesis is an input. -/
theorem profileCap_vector (A : H →L[ℝ] H) (hA : A.IsPositive)
    (x : H) (hx : ‖x‖ = 1) {t : ℝ} (ht : 0 < t) :
    inner ℝ (hilbertCap A hA t x) x = ∫ u in Ioc 0 t, profileVectorTail A hA x u := by
  let M := max t ‖A‖
  have hm : t ≤ M := le_max_left _ _
  obtain ⟨μ,hp,hsupp,htail⟩ := profileVectorLaw A hA (ht.trans_le hm) (le_max_right _ _) x hx
  rw [VectorLaw.capIdentity A hA x hx μ hsupp htail ⟨ht,hm⟩]
  exact setIntegral_congr_fun measurableSet_Ioc (fun u hu => htail u ⟨hu.1,hu.2.trans hm⟩)

/-- The infimum in the cap formula is taken outside the integral. -/
theorem profileCap_complete (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    IsGLB {r : ℝ | ∃ x : N, ‖x‖ = 1 ∧ (∫ u in Ioc 0 t, profileVectorTail A hA x u) = r}
      (rayleighLower (hilbertCap A hA t) N) ∧
    (∫ u in Ioc 0 t, profileGamma A hA N u) ≤ rayleighLower (hilbertCap A hA t) N ∧
    t * profileGamma A hA N t ≤ ∫ u in Ioc 0 t, profileGamma A hA N u := by
  let G := profileGamma A hA N
  have hm := profileGamma_mono A hA N v hv
  have hi : IntegrableOn G (Ioc 0 t) volume :=
    (AntitoneOn.integrableOn_isCompact (μ:=volume) (isCompact_Icc (a:=0) (b:=t))
      (hm.mono Icc_subset_Ici_self)).mono_set Ioc_subset_Icc_self
  have hglb := rayleigh_lower_glb (hilbertCap A hA t) N v hv
  refine ⟨⟨?_,?_⟩,hglb.2 ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hglb.1 ⟨x,hx,profileCap_vector A hA x hx ht⟩
  · intro r hr
    apply hglb.2
    rintro _ ⟨x,hx,rfl⟩
    exact hr ⟨x,hx,(profileCap_vector A hA x hx ht).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    let M := max t ‖A‖
    have hM : t ≤ M := le_max_left _ _
    obtain ⟨μ,hp,hsupp,htail⟩ := profileVectorLaw A hA (ht.trans_le hM)
      (le_max_right _ _) (x:H) hx
    have hm' : Antitone (fun u => μ.real (Icc u M)) := fun _ _ h =>
      measureReal_mono (fun _ ha => ⟨h.trans ha.1,ha.2⟩)
    have hi' : IntegrableOn (fun u => μ.real (Icc u M)) (Ioc 0 t) volume :=
      (hm'.intervalIntegrable (μ:=volume) (a:=0) (b:=t)).1
    rw [VectorLaw.capIdentity A hA x hx μ hsupp htail ⟨ht,hM⟩]
    refine setIntegral_mono_on hi hi' measurableSet_Ioc (fun u hu => ?_)
    rw [htail u ⟨hu.1,hu.2.trans hM⟩]
    exact profileGamma_le_tail A hA N x hx u
  · have hc : IntegrableOn (fun _ : ℝ => G t) (Ioc 0 t) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have h := setIntegral_mono_on hc hi measurableSet_Ioc
      (fun _ hu => hm hu.1.le ht.le hu.2)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal ht.le] at h
    exact h

end Saddle
