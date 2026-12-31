import Saddle.Profile
import Saddle.DiscussionDetails
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Saddle
open Set MeasureTheory Filter
open scoped Topology

/-- Differentiate the actual resolvent integral on the full half-open parameter
interval. Even at zero the bound works on a two-sided open neighborhood. -/
theorem profileF_derivative (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b s : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : 0 ≤ s) (hsb : s < b) :
    HasDerivAt (profileF μ b)
      (∫ x, b^2 * ((2*s-x)/(b^2+s*x-s^2)^2) ∂μ) s := by
  let d := (b^2-s^2)/2
  have hd : 0 < d := by dsimp [d]; nlinarith
  let U := {u : ℝ | -b < u ∧ u < b ∧ d < b^2-u^2 ∧ -(d/2) < u*Λ}
  have hU : U ∈ 𝓝 s := by
    have hΛ : 0 ≤ Λ := by
      obtain ⟨_,h⟩ := (ae_mem_Icc_of_compl_zero hsupp).exists
      exact h.1.trans h.2
    have hd1 : ∀ᶠ u in 𝓝 s, d < b^2-u^2 := by
      exact (show Continuous (fun u : ℝ => b^2-u^2) by fun_prop).continuousAt
        (lt_mem_nhds (show d < b^2-s^2 by unfold d; nlinarith))
    have hd2 : ∀ᶠ u in 𝓝 s, -(d/2) < u*Λ := by
      exact (show Continuous (fun u : ℝ => u*Λ) by fun_prop).continuousAt
        (lt_mem_nhds (show -(d/2) < s*Λ by linarith [mul_nonneg hs hΛ]))
    filter_upwards [lt_mem_nhds (show -b < s by linarith),gt_mem_nhds hsb,hd1,hd2]
      with u h1 h2 h3 h4 using ⟨h1,h2,h3,h4⟩
  have hD (x : ℝ) (hx : x ∈ Icc 0 Λ) (u : ℝ) (hu : u ∈ U) :
      d/2 < b^2+u*x-u^2 := by
    rcases le_total u 0 with h|h
    · linarith [hu.2.2.1,hu.2.2.2,mul_le_mul_of_nonpos_left hx.2 h]
    · linarith [hu.2.2.1,mul_nonneg h hx.1]
  let F := fun u x : ℝ => b^2/(b^2-u^2+u*x)
  let D := fun u x : ℝ => b^2*((2*u-x)/(b^2+u*x-u^2)^2)
  have hm (u : ℝ) : AEStronglyMeasurable (F u) μ := by
    exact (measurable_const.div (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hi : Integrable (F s) μ := by
    apply Integrable.of_bound (hm s) (b^2/d)
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    have hx' : d ≤ b^2-s^2+s*x := by unfold d; nlinarith [mul_nonneg hs hx.1]
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg b) (hd.le.trans hx'))]
    exact div_le_div_of_nonneg_left (sq_nonneg b) hd hx'
  have hm' : AEStronglyMeasurable (D s) μ := by
    apply Measurable.aestronglyMeasurable
    unfold D
    fun_prop
  let C := b^2*((2*b+Λ)/(d/2)^2)
  have hbound : ∀ᵐ x ∂μ, ∀ u ∈ U, ‖D u x‖ ≤ C := by
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    intro u hu
    have h := hD x hx u hu
    have hpos : 0 < d/2 := by positivity
    unfold D C
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg b),
        abs_div,abs_of_nonneg (sq_nonneg (b^2+u*x-u^2))]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by linarith [hx.1,hx.2])
        (abs_le.mpr ⟨by linarith [hu.1,hx.2],by linarith [hu.2.1,hx.1,hx.2]⟩)
        (sq_pos_of_pos hpos) (by nlinarith)) (sq_nonneg b)
  have hdiff : ∀ᵐ x ∂μ, ∀ u ∈ U, HasDerivAt (fun z => F z x) (D u x) u := by
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    intro u hu
    have hden : 0 < b^2+u*x-u^2 := by linarith [hD x hx u hu]
    have h := (reciprocal_first_derivative b x u hden.ne').const_mul (b^2)
    convert h using 1
    ext z
    dsimp [F]; rw [show b^2-z^2+z*x = b^2+z*x-z^2 by ring,mul_one_div]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => C) hU (Eventually.of_forall hm) hi hm'
    hbound (integrable_const C) hdiff).2

theorem profileF_initial (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hp : 0 < μ.real (Ioc 0 Λ)) :
    profileF μ b 0 = 1 ∧ HasDerivAt (profileF μ b) (-(∫ x, x ∂μ)/b^2) 0 ∧
    -(∫ x, x ∂μ)/b^2 < 0 := by
  have h := profileF_derivative μ hsupp le_rfl hb
  have he : (fun x : ℝ => b^2*((2*0-x)/(b^2+0*x-0^2)^2)) =
      fun x => (-1/b^2)*x := by
    ext x; simp only [zero_mul, mul_zero, zero_sub, add_zero]; field_simp; ring
  rw [he, integral_const_mul, show -1/b^2*(∫ x, x ∂μ) = -(∫ x, x ∂μ)/b^2 by ring] at h
  refine ⟨?_,h,?_⟩
  · simp [profileF,hb.ne']
  · have hneg := profileSlope_zero_neg μ hsupp hb hp
    have he' : (fun x : ℝ => (0-x)/(b^2-0^2+0*x)) = fun x => (-1/b^2)*x := by
      ext x; ring
    unfold profileSlope at hneg
    rw [he', integral_const_mul] at hneg
    convert hneg using 1
    ring

end Saddle
