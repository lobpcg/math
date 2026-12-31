import Saddle.Profile

/-! Uniform test for the general profile in Table 4. -/
namespace Saddle
open MeasureTheory Set

-- Local versions of the private integrability arguments of Saddle.Profile,
-- lines 199–203 and 387–401.
private theorem table_integrable_of_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {Λ C : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hbd : ∀ lam ∈ Icc 0 Λ, ‖f lam‖ ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam using hbd lam hlam
private theorem table_slope_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {Λ b s : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : s ∈ Ico 0 b) :
    Integrable (fun lam => (s - lam) / (b ^ 2 - s ^ 2 + s * lam)) μ := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine table_integrable_of_bound (C := (b + max Λ 0) / (b ^ 2 - s ^ 2)) hsupp ?_ ?_
  · exact (measurable_const.sub measurable_id).div
      (measurable_const.add (measurable_const.mul measurable_id))
  · intro lam hlam
    have hpos : 0 < b ^ 2 - s ^ 2 + s * lam := by linarith [mul_nonneg hs.1 hlam.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    have hnum : |s - lam| ≤ b + max Λ 0 := by
      have h1 : lam ≤ max Λ 0 := hlam.2.trans (le_max_left Λ 0)
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hlam.1, le_max_right Λ 0]
    exact div_le_div₀ (by linarith [hs.1, hs.2, le_max_right Λ 0]) hnum hd
      (by linarith [mul_nonneg hs.1 hlam.1])

/-- The scaled slope decreases as the constraint gain increases. This
    compares the full integrals even when their integrands change sign. -/
theorem table_slope_order (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {Λ b₀ b s : ℝ} (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : 0 < s)
    (hs₀ : s < b₀) (hb : b₀ ≤ b) :
    b^2 * profileSlope μ b s ≤ b₀^2 * profileSlope μ b₀ s := by
  have hsb := hs₀.trans_le hb
  have hbig := table_slope_integrable hsupp (show s ∈ Ico 0 b from ⟨hs.le,hsb⟩)
  have hsmall := table_slope_integrable hsupp (show s ∈ Ico 0 b₀ from ⟨hs.le,hs₀⟩)
  unfold profileSlope
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (hbig.const_mul _) (hsmall.const_mul _) ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
  simp only [← mul_div_assoc]
  rw [div_le_div_iff₀ (profile_denom_pos hs hsb hx.1) (profile_denom_pos hs hs₀ hx.1)]
  have h := mul_nonneg (mul_nonneg hs.le (sq_nonneg (s-x)))
    (sub_nonneg.mpr (pow_le_pow_left₀ (hs.trans hs₀).le hb 2))
  linarith only [h]

/-- The test at fixed s and the smallest allowed gain is sufficient
    for all larger gains. Both the profile and the support may vary. -/
theorem table_profile_bound {Λ b₀ b s : ℝ} {G : ℝ → ℝ}
    (hs : 0 < s) (hs₀ : s < b₀) (hb : b₀ ≤ b)
    (hΛ : 0 < Λ) (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ))
    (hG_left : ∀ u ∈ Ioc 0 Λ, ContinuousWithinAt G (Iic u) u)
    (hG_pos : ∃ u₀ ∈ Ioc 0 Λ, 0 < G u₀)
    (htest : s < ∫ u in Ioc 0 Λ, profilePhiDeriv b₀ s u * G u) :
    s < profileEdge (profileMeasure hG_range hG_anti) b := by
  let μ := profileMeasure hG_range hG_anti
  obtain ⟨hprob,hsupp,htail⟩ := profileMeasure_spec hΛ hG_range hG_anti hG_left
  have hmass : 0 < μ.real (Ioc 0 Λ) := by
    obtain ⟨u,hu,hgu⟩ := hG_pos
    rw [← htail u hu] at hgu
    exact hgu.trans_le (measureReal_mono fun _ hx => ⟨hu.1.trans_le hx.1,hx.2⟩)
  have hsb := hs₀.trans_le hb
  have hb₀ := hs.trans hs₀
  have hb' := hs.trans hsb
  have hdrop : profileSlope μ b₀ s < 0 := by
    have hcongr : ∫ u in Ioc 0 Λ, profilePhiDeriv b₀ s u * μ.real (Icc u Λ) =
        ∫ u in Ioc 0 Λ, profilePhiDeriv b₀ s u * G u :=
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => by rw [htail u hu])
    obtain ⟨h1,h2⟩ := profileF_sub_one_eq μ hsupp hs hs₀
    have hn : s * profileSlope μ b₀ s < 0 := by
      rw [← h1,h2,hcongr]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (sub_neg.mpr htest))
        (by nlinarith)
    exact neg_of_mul_neg_right hn hs.le
  have hneg : profileSlope μ b s < 0 := by
    have hscaled := (table_slope_order μ hsupp hs hs₀ hb).trans_lt
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hb₀) hdrop)
    exact neg_of_mul_neg_right hscaled (sq_nonneg b)
  obtain ⟨he,_,hroot,_⟩ := profileEdge_spec μ hsupp hb' hmass
  by_contra! h
  have he' : profileEdge μ b < b := h.trans_lt hsb
  have hzero : profileSlope μ b (profileEdge μ b) = 0 := by
    have H := (profileF_sub_one_eq μ hsupp he he').1
    rw [hroot he',sub_self] at H
    exact (mul_eq_zero.mp H.symm).resolve_left he.ne'
  have hmon := (profileSlope_strictMono μ hsupp hb').monotoneOn ⟨he.le,he'⟩ ⟨hs.le,hsb⟩ h
  exact hneg.not_ge (hzero.ge.trans hmon)

end Saddle
