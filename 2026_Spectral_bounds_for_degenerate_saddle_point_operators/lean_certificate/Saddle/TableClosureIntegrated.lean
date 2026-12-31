import Saddle.TableClosureKernel
import Saddle.CombinedCaps

/-! The integral test stated in terms of the entire measured cap curve. -/
namespace Saddle
open MeasureTheory Set

private theorem table_cap_pair_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b s : ℝ} (hsupp : μ (Icc 0 M)ᶜ = 0) (hs : 0 < s) (hsb : s < b) :
    Integrable (Function.uncurry (fun x t => tableCapDensity b s t * min x t))
      (μ.prod (volume.restrict (Ioc 0 M))) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 M)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have h₁ : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Icc 0 M :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (ae_mem_Icc_of_compl_zero hsupp)
  have h₂ : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Ioc 0 M :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_restrict_mem measurableSet_Ioc)
  have hmeas : Measurable (Function.uncurry (fun x t => tableCapDensity b s t * min x t)) :=
    (measurable_const.div
      ((measurable_const.add (measurable_const.mul measurable_snd)).pow_const 3)).mul
      (measurable_fst.min measurable_snd)
  refine Integrable.of_bound (μ := μ.prod ν) hmeas.aestronglyMeasurable
    (tableCapDensity b s 0 * M) ?_
  filter_upwards [h₁,h₂] with p hx ht
  have hpos := (table_cap_density hs hsb ht.1.le).2
  change ‖tableCapDensity b s p.2 * min p.1 p.2‖ ≤ _
  have hmin := le_min hx.1 ht.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos.le hmin)]
  refine mul_le_mul ?_ ((min_le_left _ _).trans hx.2) hmin
    (table_cap_density hs hsb le_rfl).2.le
  unfold tableCapDensity
  have hd : 0 < b^2 - s^2 := by nlinarith
  have hb := hs.trans hsb
  apply div_le_div_of_nonneg_left (by positivity)
    (pow_pos (profile_denom_pos hs hsb le_rfl) 3)
  exact pow_le_pow_left₀ (profile_denom_pos hs hsb le_rfl).le
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.1.le hs.le)) 3

/-- Integrate the second-derivative formula against the same law that gives
    the cap measurements. Ties or atoms at either endpoint are allowed. -/
theorem table_integrated_cap_formula (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b s : ℝ} (hM : 0 ≤ M) (hsupp : μ (Icc 0 M)ᶜ = 0) (hs : 0 < s) (hsb : s < b)
    (a : ℝ → ℝ) (hcap : ∀ t ∈ Icc 0 M, (∫ x, min x t ∂μ) = a t) :
    (∫ u in Ioc 0 M, profilePhiDeriv b s u * μ.real (Icc u M)) =
      profilePhiDeriv b s M * a M + ∫ t in Ioc 0 M, tableCapDensity b s t * a t := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 M)
  let K := fun x t => tableCapDensity b s t * min x t
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hk : Integrable (Function.uncurry K) (μ.prod ν) :=
    table_cap_pair_integrable μ hsupp hs hsb
  have hi : Integrable (fun x => min x M) μ := by
    refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable M ?_
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx.1 hM)]
    exact min_le_right _ _
  have point : (∫ x, profilePhi b s x ∂μ) =
      ∫ x, (profilePhiDeriv b s M * min x M + ∫ t, K x t ∂ν) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    rw [table_curve_representation hs hsb hx.1 hx.2,min_eq_left hx.2,
      intervalIntegral.integral_of_le hM]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [(table_cap_density hs hsb ht.1.le).1.deriv, neg_neg]
  have swap : (∫ t, ∫ x, K x t ∂μ ∂ν) = ∫ t in Ioc 0 M, tableCapDensity b s t * a t := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    unfold K
    rw [integral_const_mul,hcap t ⟨ht.1.le,ht.2⟩]
  have hiK : Integrable (fun x => ∫ t, K x t ∂ν) μ := hk.integral_prod_left
  rw [←profile_tonelli_phi μ hsupp hs hsb,point,
    integral_add (hi.const_mul (profilePhiDeriv b s M)) hiK,integral_const_mul,
    hcap M ⟨hM,le_rfl⟩,integral_integral_swap hk,swap]

/-- An admissible entire curve determines a single law. For every shift
    the integrated-data inequality is equivalent to lying below its edge. -/
theorem table_full_curve_test {M b : ℝ} (hM : 0 < M) (hb : 0 < b)
    (a : ℝ → ℝ) (ha0 : a 0 = 0)
    (hmono : MonotoneOn a (Icc 0 M)) (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) (hpos : 0 < a M) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 M)ᶜ = 0 ∧
      0 < μ.real (Ioc 0 M) ∧ (∀ t ∈ Icc 0 M, (∫ x, min x t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = capLeftSlope a u) ∧
      0 < profileEdge μ b ∧ profileEdge μ b ≤ b ∧
      ∀ s ∈ Ioo 0 b, (s < profilePhiDeriv b s M * a M +
        ∫ t in Ioc 0 M, tableCapDensity b s t * a t) ↔ s < profileEdge μ b := by
  obtain ⟨μ,hp,hsupp,hmass,hcap,htail⟩ :=
    cap_curve_representation hM a ha0 hmono hconc hlip hpos
  obtain ⟨he,hb',_⟩ := profileEdge_spec μ hsupp hb hmass
  refine ⟨μ,hp,hsupp,hmass,hcap,htail,he,hb',?_⟩
  intro s hs
  rw [← table_integrated_cap_formula μ hM.le hsupp hs.1 hs.2 a hcap]
  exact cap_integral_iff μ hsupp hmass hs.1 hs.2

end Saddle
