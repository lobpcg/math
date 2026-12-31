import Saddle.SupCapSamples

/-! # The intrinsic high spectral profile is bounded by the left cap slope

For each unit vector the increase in its capped form from w to u is at
least (u-w) times its squared projection on the inclusive high space at u.
The same lower estimate passes to the infima without assuming an attaining
vector. Integration then compares arbitrary intrinsic tail data with every
cap on the same operator.
-/

namespace Saddle
open Set MeasureTheory ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A lower bound on a cap increment from the high projector at its right endpoint. -/
theorem sample_cap_increase_lower (A : H →L[ℝ] H) (hA : A.IsPositive)
    {w u : ℝ} (hw : 0 ≤ w) (hwu : w < u) (x : H) :
    letI := powerThreshold_complete A hA u
    (u-w) * ‖(powerThresholdSpace A u).starProjection x‖^2 ≤
      inner ℝ (hilbertCap A hA u x) x - inner ℝ (hilbertCap A hA w x) x := by
  let F := sample_nonnegativeCuts A hA
  let E := F.space u
  let : E.HasOrthogonalProjection := F.projection u
  let p := E.starProjection x
  let y := x - p
  have hu : 0 ≤ u := hw.trans hwu.le
  have split (s : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) :
      inner ℝ (F.cap s x) x = inner ℝ (F.cap s y) y + s * ‖p‖^2 := by
    let := F.projection s
    have hmem : p ∈ E := (E.orthogonalProjectionOnto x).property
    have hP : (F.space s).starProjection p = p :=
      Submodule.starProjection_eq_self_iff.mpr (F.nested s hs u hu hsu hmem)
    have hCp : F.cap s p = s • p := by
      change A (p - (F.space s).starProjection p) + s • (F.space s).starProjection p = _
      rw [hP, sub_self, map_zero, zero_add]
    have horth : inner ℝ y p = 0 := E.starProjection_inner_eq_zero x p hmem
    have hsym : inner ℝ (F.cap s y) p = inner ℝ y (F.cap s p) :=
      (F.bounds hA hs).1.isSymmetric y p
    have hsum : y + p = x := sub_add_cancel _ _
    calc
      inner ℝ (F.cap s x) x = inner ℝ (F.cap s (y+p)) (y+p) := by rw [hsum]
      _ = _ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hCp,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm y p, horth]
        ring
  have hl := (F.form_difference hA hw hu hwu.le y).1
  change (u-w) * ‖p‖^2 ≤ inner ℝ (F.cap u x) x - inner ℝ (F.cap w x) x
  rw [split u hu le_rfl, split w hw hwu.le]
  linarith only [hl]

/-- The actual least high spectral mass never exceeds the left derivative
of the full curve of exact capped energies. -/
theorem sample_projection_sq_le_capLeftSlope (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) {u : ℝ} (hu : 0 < u) :
    letI := powerThreshold_complete A hA u
    (projectionGap N (powerThresholdSpace A u)) ^ 2 ≤
      sample_capLeftSlope (fun t => rayleighLower (hilbertCap A hA t) N) u := by
  let E := powerThresholdSpace A u
  let : CompleteSpace E := powerThreshold_complete A hA u
  rw [sample_capLeftSlope, ite_eq_left hu]
  apply le_csInf ((nonempty_Ico.mpr hu).image _)
  rintro _ ⟨w, hw, rfl⟩
  apply (le_div_iff₀ (sub_pos.mpr hw.2)).mpr
  apply le_sub_iff_add_le.mpr
  apply (rayleigh_lower_glb _ N v hv).2
  rintro _ ⟨x,hx,rfl⟩
  have h0 := gap_properties N E v hv
  have h1 := h0.2.2 x
  rw [hx,mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.1 h1 2)
    (sub_nonneg.mpr hw.2.le)
  have h3 := (rayleigh_lower_glb (hilbertCap A hA w) N v hv).1 ⟨x,hx,rfl⟩
  rw [mul_comm]
  exact add_le_of_le_sub_right ((h2.trans (sample_cap_increase_lower A hA hw.1 hw.2 x)).trans
    (sub_le_sub_left h3 _))

/-- The cap moments of a law whose tails are bounded by the actual high
projection infima are lower bounds on the corresponding capped coercivities. -/
theorem profile_cap_link (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M : ℝ} (hsupp : μ (Icc 0 M)ᶜ = 0)
    (htail : ∀ u ∈ Ioc 0 M, letI := powerThreshold_complete A hA u
                            μ.real (Icc u M) ≤ (projectionGap N (powerThresholdSpace A u)) ^ 2)
    (t : ℝ) (ht : t ∈ Ioc 0 M) :
    (∫ lam, min lam t ∂μ) ≤ rayleighLower (hilbertCap A hA t) N := by
  let a := fun u => rayleighLower (hilbertCap A hA u) N
  obtain ⟨h0,hm,hc,hl⟩ := sample_hilbert_cap_curve_shape A hA N v hv M
  have htailAnti : Antitone (fun u => μ.real (Icc u M)) :=
    fun _ _ h => measureReal_mono (fun _ hx => ⟨h.trans hx.1, hx.2⟩)
  have htailInt : IntegrableOn (fun u => μ.real (Icc u M)) (Ioc 0 t) volume :=
    (htailAnti.intervalIntegrable (a := 0) (b := t) (μ := volume)).1
  have hqAnti : AntitoneOn (sample_capLeftSlope a) (Icc 0 M) := sample_capLeftSlope_antitone hm hc hl
  have hqInt : IntegrableOn (sample_capLeftSlope a) (Ioc 0 t) volume :=
    (hqAnti.integrableOn_isCompact isCompact_Icc).mono_set
      (fun _ hu => ⟨hu.1.le,hu.2.trans ht.2⟩)
  change (∫ lam, min lam t ∂μ) ≤ a t
  rw [(profile_tonelli_cap μ ht.1 hsupp).1]
  apply le_trans _ (sample_capLeftSlope_integral h0 hm hc hl (Ioc_subset_Icc_self ht)).le
  apply setIntegral_mono_on htailInt hqInt measurableSet_Ioc
  intro u hu
  exact (htail u ⟨hu.1,hu.2.trans ht.2⟩).trans
    (sample_projection_sq_le_capLeftSlope A hA N v hv hu.1)

end Saddle
