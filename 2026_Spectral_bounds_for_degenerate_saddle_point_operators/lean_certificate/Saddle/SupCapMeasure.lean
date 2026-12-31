import Saddle.Profile
import Mathlib.Analysis.Convex.Slope

/-! # Recovering a generating probability from the entire cap curve

For a nondecreasing concave 1-Lipschitz curve a, vanishing at zero, the left
derivative is a left-continuous tail. Its value at the upper endpoint
includes the top atom. Integrating the tail recovers all the cap data.
No derivative at zero is assumed.
-/

namespace Saddle

open Set MeasureTheory Filter
open scoped Topology

/-- Left secant infimum of a cap curve. The value 1 at zero is the
mass of the closed tail of the generated probability at zero. -/
noncomputable def sample_capLeftSlope (a : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then sInf ((fun v => (a u - a v) / (u - v)) '' Ico 0 u) else 1

variable {M : ℝ} {a : ℝ → ℝ}

private theorem left_secants_pos (hmono : MonotoneOn a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    ∀ d ∈ (fun v => (a u - a v) / (u - v)) '' Ico 0 u, 0 ≤ d := by
  rintro _ ⟨v, hv, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (hmono ⟨hv.1,hv.2.le.trans hu.2⟩
    ⟨hu.1.le,hu.2⟩ hv.2.le)) (sub_nonneg.mpr hv.2.le)

theorem sample_capLeftSlope_le_secant (hmono : MonotoneOn a (Icc 0 M))
    {u v : ℝ} (hu : u ∈ Ioc 0 M) (hv : v ∈ Ico 0 u) :
    sample_capLeftSlope a u ≤ (a u - a v) / (u - v) := by
  rw [sample_capLeftSlope, ite_eq_left hu.1]
  exact csInf_le ⟨0, left_secants_pos hmono hu⟩ ⟨v, hv, rfl⟩

theorem sample_secant_le_capLeftSlope (hconc : ConcaveOn ℝ (Icc 0 M) a)
    {u v : ℝ} (hu : u ∈ Ioc 0 M) (hv : v ∈ Ioo 0 u) :
    (a u - a v) / (u - v) ≤ sample_capLeftSlope a v := by
  rw [sample_capLeftSlope, ite_eq_left hv.1]
  apply le_csInf ((nonempty_Ico.mpr hv.1).image _)
  rintro _ ⟨w, hw, rfl⟩
  exact hconc.slope_anti_adjacent ⟨hw.1,hw.2.le.trans (hv.2.le.trans hu.2)⟩
    ⟨hu.1.le, hu.2⟩ hw.2 hv.2

theorem sample_capLeftSlope_bounds (hmono : MonotoneOn a (Icc 0 M))
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) {u : ℝ} (hu : u ∈ Ioc 0 M) :
    0 ≤ sample_capLeftSlope a u ∧ sample_capLeftSlope a u ≤ 1 := by
  constructor
  · rw [sample_capLeftSlope, ite_eq_left hu.1]
    exact le_csInf ((nonempty_Ico.mpr hu.1).image _) (left_secants_pos hmono hu)
  · refine (sample_capLeftSlope_le_secant hmono hu (v := 0) ⟨le_rfl,hu.1⟩).trans ?_
    have h := hlip.dist_le_mul u ⟨hu.1.le,hu.2⟩ 0 ⟨le_rfl,hu.1.le.trans hu.2⟩
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero, abs_of_pos hu.1] at h
    rw [sub_zero,div_le_iff₀ hu.1,one_mul]
    exact (le_abs_self _).trans h

theorem sample_capLeftSlope_antitone (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) :
    AntitoneOn (sample_capLeftSlope a) (Icc 0 M) := by
  intro v hv u hu hvu
  rcases hvu.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hu' : u ∈ Ioc 0 M := ⟨hv.1.trans_lt hlt,hu.2⟩
  rcases hv.1.eq_or_lt with h0 | hpos
  · rw [← h0,show sample_capLeftSlope a 0 = 1 by simp [sample_capLeftSlope]]
    exact (sample_capLeftSlope_bounds hmono hlip hu').2
  exact (sample_capLeftSlope_le_secant hmono hu' ⟨hv.1,hlt⟩).trans
    (sample_secant_le_capLeftSlope hconc hu' ⟨hpos,hlt⟩)

/-- Left continuity, including the possible atom at M. -/
theorem sample_capLeftSlope_left_continuous (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    ContinuousWithinAt (sample_capLeftSlope a) (Iic u) u := by
  apply tendsto_order.mpr
  constructor
  · intro L hL
    filter_upwards [Ioc_mem_nhdsLE hu.1] with w hw
    exact hL.trans_le (sample_capLeftSlope_antitone hmono hconc hlip
      ⟨hw.1.le,hw.2.trans hu.2⟩ ⟨hu.1.le,hu.2⟩ hw.2)
  · intro U hU
    rw [sample_capLeftSlope, ite_eq_left hu.1] at hU
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ico.mpr hu.1).image _) hU
    have hcont : ContinuousWithinAt a (Iic u) u := by
      apply (hlip.continuousOn u ⟨hu.1.le,hu.2⟩).mono_of_mem_nhdsWithin
      exact mem_of_superset (Ioc_mem_nhdsLE hu.1) (fun w hw => ⟨hw.1.le,hw.2.trans hu.2⟩)
    have hc : ContinuousWithinAt (fun w => (a w - a v) / (w - v)) (Iic u) u :=
      (hcont.sub continuousWithinAt_const).div
        (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hv.2.ne')
    have he := (tendsto_order.mp hc).2 U hd
    filter_upwards [Ioc_mem_nhdsLE hv.2, he] with w hw h
    exact lt_of_le_of_lt (sample_capLeftSlope_le_secant hmono
      ⟨hv.1.trans_lt hw.1,hw.2.trans hu.2⟩ ⟨hv.1,hw.1⟩) h

/-- The tail represents the actual left derivative, including at M. -/
theorem sample_capLeftSlope_hasDerivWithinAt (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    HasDerivWithinAt a (sample_capLeftSlope a u) (Iio u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Iio, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
  have hc := (sample_capLeftSlope_left_continuous hmono hconc hlip hu).mono Iio_subset_Iic_self
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    rw [slope_comm, slope_def_field]
    exact sample_capLeftSlope_le_secant hmono hu ⟨hv.1.le,hv.2⟩
  · filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    rw [slope_comm, slope_def_field]
    exact sample_secant_le_capLeftSlope hconc hu hv

/-- The secant formula used for the generating tail agrees with the left derivative. -/
theorem sample_capLeftSlope_eq_derivWithin (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    sample_capLeftSlope a u = derivWithin a (Iio u) u :=
  ((sample_capLeftSlope_hasDerivWithinAt hmono hconc hlip hu).derivWithin
    (uniqueDiffWithinAt_Iio u)).symm

/-- Recover the cap curve by integrating the left derivative. Reflecting
the argument allows the right-derivative fundamental theorem to apply. -/
theorem sample_capLeftSlope_integral (ha0 : a 0 = 0)
    (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {t : ℝ} (ht : t ∈ Icc 0 M) :
    (∫ u in Ioc 0 t, sample_capLeftSlope a u) = a t := by
  have hnt : -t ≤ 0 := neg_nonpos.mpr ht.1
  have hmaps : MapsTo Neg.neg (Icc (-t) 0) (Icc 0 M) := by
    intro x hx
    exact ⟨neg_nonneg.mpr hx.2, (neg_le.mp hx.1).trans ht.2⟩
  have hint : IntervalIntegrable (fun u => sample_capLeftSlope a (-u)) volume (-t) 0 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hnt]
    intro u hu v hv huv
    exact sample_capLeftSlope_antitone hmono hconc hlip (hmaps hv) (hmaps hu) (neg_le_neg huv)
  have hcont : ContinuousOn (fun u => -a (-u)) (Icc (-t) 0) :=
    (hlip.continuousOn.comp continuous_neg.continuousOn hmaps).neg
  have hderiv : ∀ x ∈ Ioo (-t) 0,
      HasDerivWithinAt (fun u => -a (-u)) (sample_capLeftSlope a (-x)) (Ioi x) x := by
    intro x hx
    have hxm : -x ∈ Ioc 0 M := ⟨neg_pos.mpr hx.2, (hmaps (Ioo_subset_Icc_self hx)).2⟩
    have h := sample_capLeftSlope_hasDerivWithinAt hmono hconc hlip hxm
    have hmap : MapsTo Neg.neg (Ioi x) (Iio (-x)) :=
      fun y hy => show -y < -x from neg_lt_neg (show x < y from hy)
    simpa [Function.comp_def, Pi.neg_def] using
      (h.comp x (hasDerivAt_neg x).hasDerivWithinAt hmap).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hnt hcont hderiv hint
  simpa only [intervalIntegral.integral_comp_neg, neg_zero, neg_neg,
    intervalIntegral.integral_of_le ht.1, ha0, zero_sub] using hFTC

/-- Every admissible cap curve is the exact capped energy of a single
probability law. The same law realizes all heights and has positive mass
away from zero. Its closed tails agree with the left derivative. -/
theorem sample_cap_curve_representation {M : ℝ} (hM : 0 < M) (a : ℝ → ℝ) (ha0 : a 0 = 0)
    (hmono : MonotoneOn a (Icc 0 M)) (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) (hpos : 0 < a M) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 M)ᶜ = 0 ∧
      0 < μ.real (Ioc 0 M) ∧ (∀ t ∈ Icc 0 M, (∫ lam, min lam t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = sample_capLeftSlope a u) := by
  have hr : ∀ u ∈ Ioc 0 M, 0 ≤ sample_capLeftSlope a u ∧ sample_capLeftSlope a u ≤ 1 :=
    fun _ hu => sample_capLeftSlope_bounds hmono hlip hu
  have ha : AntitoneOn (sample_capLeftSlope a) (Ioc 0 M) :=
    (sample_capLeftSlope_antitone hmono hconc hlip).mono Ioc_subset_Icc_self
  let μ := profileMeasure hr ha
  obtain ⟨hprob, hsupp, htail⟩ := profileMeasure_spec hM hr ha
    (fun _ hu => sample_capLeftSlope_left_continuous hmono hconc hlip hu)
  have : IsProbabilityMeasure μ := hprob
  have hi : ∀ t ∈ Ioc 0 M, (∫ u in Ioc 0 t, μ.real (Icc u M)) = a t := by
    intro t ht
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc
      (g := sample_capLeftSlope a) (fun u hu => htail u ⟨hu.1,hu.2.trans ht.2⟩)) ?_
    exact sample_capLeftSlope_integral ha0 hmono hconc hlip ⟨ht.1.le,ht.2⟩
  refine ⟨μ,hprob,hsupp,?_,?_,htail⟩
  · by_contra! hnot
    have hz : (∫ u in Ioc 0 M, μ.real (Icc u M)) = 0 := by
      have hc : EqOn (fun u => μ.real (Icc u M)) (fun _ => (0 : ℝ)) (Ioc 0 M) := by
        intro u hu
        have hsub : Icc u M ⊆ Ioc 0 M := fun _ hx => ⟨hu.1.trans_le hx.1,hx.2⟩
        exact le_antisymm ((measureReal_mono hsub).trans hnot) measureReal_nonneg
      rw [setIntegral_congr_fun measurableSet_Ioc hc]
      simp
    rw [hi M ⟨hM,le_rfl⟩] at hz
    exact hpos.ne' hz
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · rw [ha0]
      calc
        _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
          exact min_eq_right hlam.1
        _ = 0 := by simp
    exact (profile_tonelli_cap μ htpos hsupp).1.trans (hi t ⟨htpos,ht.2⟩)

end Saddle
