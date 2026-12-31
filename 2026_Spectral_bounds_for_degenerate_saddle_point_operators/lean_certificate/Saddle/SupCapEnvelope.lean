import Saddle.SupFullWitness

/-!
# Full cap data versus the best single cap

The witness for the entire curve is tested at its own positive spectral point.
This gives the comparison even if the measure has atoms or the point equals b.
For the uniform model the strict comparison is analytic, with a unique best cap.
-/

namespace Saddle
open ContinuousLinearMap MeasureTheory Set Filter

private theorem cap_integral_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ t : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) (ht : 0 < t) :
    0 < ∫ x, min x t ∂μ := by
  have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => min x t) := by
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx using le_min hx.1 ht.le
  have hi : Integrable (fun x => min x t) μ := by
    refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable t ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact min_le_right _ _
  by_contra! hle
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  have hnull : μ (Ioc 0 Λ) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hzero)
    exact (lt_min hx.1 ht).ne'
  exact hpos_mass.ne' (by simp [Measure.real, hnull])

/-- For the whole range of cap heights, a single sharp realization of the full curve
shows that each cubic endpoint is bounded above by the profile endpoint. -/
theorem full_curve_dominates_cubic (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b)
    (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    ∀ t ∈ Ioc 0 Λ, root b t (∫ x, min x t ∂μ) ≤ profileEdge μ b := by
  obtain ⟨A,B,hA,_,_,_,⟨v,hv⟩,_,hgap,hcap,_,_,hmem,_⟩ :=
    full_curve_witness μ hΛ hsupp hb hpos_mass
  have hs := (profileEdge_spec μ hsupp hb hpos_mass).1
  intro t ht
  have bt := (hilbertCuts A hA).bounds hA (show t ∈ Ioi 0 from ht.1)
  have hc := cap_integral_pos μ hsupp hpos_mass ht.1
  have hct : rayleighLower (hilbertCap A hA t) B.ker ≤ t := by
    have hv' := (bt.2 v).2
    rw [show ‖v.val‖ = 1 from hv, one_pow, mul_one] at hv'
    exact ((rayleigh_lower_glb _ B.ker v hv).1 ⟨v,hv,rfl⟩).trans hv'
  rw [← hcap t ht] at hc ⊢
  by_contra! hsr
  refine positive_exclusion A (hilbertCap A hA t) B hb hc hct hs hsr bt.1
    (fun x => (bt.2 x).1) ?_ ?_ (fun z hz => (hgap z hz).ge) hmem
  · intro x
    rw [real_inner_self_eq_norm_sq]
    exact (bt.2 x).2
  · intro n hn
    rw [real_inner_self_eq_norm_sq]
    exact rayleigh_lower_bound _ B.ker v hv ⟨n,hn⟩

/-- Actual integrated cap curve for the uniform law on the unit interval. -/
theorem uniform_cap_integral {t : ℝ} (ht : t ∈ Ioc 0 1) :
    (∫ x, min x t ∂uniformMeasure 1) = t - t ^ 2 / 2 := by
  have : IsProbabilityMeasure (uniformMeasure 1) := uniformMeasure_isProbability zero_lt_one
  rw [(profile_tonelli_cap _ ht.1 uniformMeasure_supp).1]
  have he : ∫ u in Ioc 0 t, (uniformMeasure 1).real (Icc u 1) =
      ∫ u in Ioc 0 t, (1 - u) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    rw [uniformMeasure_tail zero_lt_one ⟨hu.1, hu.2.trans ht.2⟩, div_one]
  rw [he, ← intervalIntegral.integral_of_le ht.1.le]
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - x) x := by
    intro x _
    convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 t)]
  norm_num

private theorem unit_trial :
    let s := Real.sqrt 2 - 1
    0 < s ∧ 2 * s < 1 ∧ 1 - s ^ 2 = 2 * s := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 2
  dsimp
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The best single cap for the uniform law is attained at precisely twice the
trial point. This also covers heights below the trial point, where the cubic
sign test by itself would be outside its interval of validity. -/
theorem uniform_cap_optimum :
    let s := Real.sqrt 2 - 1
    2 * s ∈ Ioc 0 1 ∧ ∀ t ∈ Ioc 0 1,
      let r := root 1 t (∫ x, min x t ∂uniformMeasure 1)
      r ≤ s ∧ (r = s ↔ t = 2 * s) := by
  intro s
  obtain ⟨hs,hs2,hsq⟩ : 0 < s ∧ 2 * s < 1 ∧ 1 - s ^ 2 = 2 * s := unit_trial
  refine ⟨⟨by linarith, hs2.le⟩, ?_⟩
  intro t ht
  rw [uniform_cap_integral ht]
  have hc : 0 < t - t ^ 2 / 2 := by nlinarith [ht.1, ht.2]
  have hct : t - t ^ 2 / 2 ≤ t := by nlinarith
  have hr := root_spec zero_lt_one hc hct
  have htest : cubic 1 t (t - t ^ 2 / 2) s = -((t - 2 * s) ^ 2 / 2) := by
    unfold cubic
    linear_combination (t - s) * hsq
  have hle : root 1 t (t - t ^ 2 / 2) ≤ s := by
    by_contra! hlt
    have hpos := (root_test zero_lt_one hc hct hs.le (hlt.le.trans hr.1.2)).2.mp hlt
    rw [htest] at hpos
    nlinarith [sq_nonneg (t - 2 * s)]
  refine ⟨hle, ?_, ?_⟩
  · intro heq
    have hzero := hr.2
    rw [heq, htest] at hzero
    nlinarith
  · intro heq
    have hsm : s ≤ min t 1 := le_min (by linarith) (by linarith)
    apply le_antisymm hle
    apply (root_test zero_lt_one hc hct hs.le hsm).1.mpr
    rw [htest, heq]
    norm_num

/-- Strict improvement in the uniform example, with an exact logarithmic
comparison and no numerical enclosure. -/
theorem uniform_cap_strict :
    let s := Real.sqrt 2 - 1
    profileF (uniformMeasure 1) 1 s = Real.log (3 / 2) / s ∧
    Real.log (3 / 2) / s < 1 ∧
    s < profileEdge (uniformMeasure 1) 1 := by
  intro s
  obtain ⟨hs,hs2,hsq⟩ : 0 < s ∧ 2 * s < 1 ∧ 1 - s ^ 2 = 2 * s := unit_trial
  have hs1 : s < 1 := by linarith
  have hF : profileF (uniformMeasure 1) 1 s = Real.log (3 / 2) / s := by
    rw [profileF_uniform zero_lt_one hs hs1, one_pow, mul_one, hsq,
      show (1 : ℝ) + s / (2 * s) = 3 / 2 by field_simp; norm_num]
    ring
  have hlog : Real.log (3 / 2) / s < 1 := by
    rw [div_lt_iff₀ hs, one_mul, Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 3 / 2)]
    have hsum := Real.sum_le_exp_of_nonneg hs.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [pow_pos hs 3]
  refine ⟨hF, hlog, ?_⟩
  have : IsProbabilityMeasure (uniformMeasure 1) := uniformMeasure_isProbability zero_lt_one
  have he := profileEdge_uniform_interior (Λ := 1) (b := 1) zero_lt_one zero_lt_one
  have heq := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp he.1 he.2.1).1
  rw [he.2.2, sub_self] at heq
  have hzero := (mul_eq_zero.mp heq.symm).resolve_left he.1.ne'
  have hrel := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp hs hs1).1
  rw [hF] at hrel
  by_contra! hle
  have hmono := (profileSlope_strictMono (uniformMeasure 1) uniformMeasure_supp zero_lt_one).monotoneOn
    ⟨he.1.le, he.2.1⟩ ⟨hs.le, hs1⟩ hle
  rw [hzero] at hmono
  linarith [mul_nonneg hs.le hmono]

end Saddle
