import Saddle.SupCapOrder
import Saddle.SupCapSamples
import Saddle.SupFullWitness

/-! The sharp comparison from the full cap curve. The only measure in the
exclusion theorem is the one that generates the supplied *lower data*.
No vector spectral measures or moment identities are assumed for A. -/

namespace Saddle
open Set MeasureTheory ContinuousLinearMap
noncomputable section

theorem integral_cap_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hsupp : μ (Icc 0 M)ᶜ = 0) :
    CapTest M d s (fun t => ∫ x, min x t ∂μ) (∫ x, (d+s*x)⁻¹ ∂μ) := by
  have hae := ae_mem_Icc_of_compl_zero hsupp
  constructor
  · calc
      _ = ∫ _ : ℝ, (0:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx using min_eq_right hx.1
      _ = 0 := by simp
  intro δ hδ n htop
  let g := fun i x => min x (capGrid δ i)
  have intg (i : ℕ) : Integrable (g i) μ := by
    apply Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable M
    filter_upwards [hae] with x hx
    change ‖min x (capGrid δ i)‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.1 (capGrid_nn hδ i))]
    exact (min_le_left _ _).trans hx.2
  have intf : Integrable (fun x => (d+s*x)⁻¹) μ := by
    apply Integrable.of_bound
      (measurable_const.add (measurable_const.mul measurable_id)).inv.aestronglyMeasurable d⁻¹
    filter_upwards [hae] with x hx
    have hw := le_add_of_nonneg_right (mul_nonneg hs.le hx.1) (a := d)
    change ‖(d + s*x)⁻¹‖ ≤ d⁻¹
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hd.trans_le hw))]
    exact inv_anti₀ hd hw
  let p := fun i x => capWeight d s δ i * (g (i+1) x-g i x)
  have ip (i : ℕ) : Integrable (p i) μ := ((intg (i+1)).sub (intg i)).const_mul _
  have pt : ∀ᵐ x ∂μ, d⁻¹-(d+s*x)⁻¹ ≤
      (∑ i ∈ Finset.range n, p i x) + s/(d*d)*δ := by
    filter_upwards [hae] with x hx
    exact capSum_point hd hs hδ n x hx.1 (hx.2.trans_eq htop.symm)
  have is := integrable_finsetSum (Finset.range n) (fun i _ => ip i)
  have h := integral_mono_ae ((integrable_const _).sub intf) (is.add (integrable_const _)) pt
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub (integrable_const _) intf,integral_add is (integrable_const _),
      integral_finsetSum _ (fun i _ => ip i)] at h
  have he : ∀ i, (∫ x, p i x ∂μ) = capWeight d s δ i *
      ((∫ x, min x (capGrid δ (i+1)) ∂μ) - ∫ x, min x (capGrid δ i) ∂μ) := by
    intro i
    unfold p
    rw [integral_const_mul,integral_sub (intg (i+1)) (intg i)]
  simp only [he, integral_const, probReal_univ, one_smul] at h
  exact h

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- An integrated lower condition suffices even if no individual upper-tail
inequality holds. The upper height M need only bound the support of μ. -/
theorem sample_cap_curve_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : B.ker) (hv : ‖v‖=1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (hsupp : μ (Icc 0 M)ᶜ = 0)
    (hpos : 0 < μ.real (Ioc 0 M)) (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hc : ∀ t ∈ Ioc 0 M, (∫ x, min x t ∂μ) ≤ rayleighLower (hilbertCap A ha t) B.ker) :
    ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B) := by
  intro s hs
  have hspec := profileEdge_spec μ hsupp hb hpos
  have hsb := hs.2.trans_le hspec.2.1
  have hd : 0 < b^2-s^2 := sub_pos.mpr (sq_lt_sq' (by linarith [hs.1]) hsb)
  refine cap_test_exclusion A B ha v hv hM hb hs.1 hsb hB _
    (integral_cap_test μ hd hs.1 hsupp) hc ?_
  have h := hspec.2.2.2 s hs.1 hs.2
  unfold profileF at h
  simpa only [div_eq_mul_inv, integral_const_mul] using h

/-- The probability and extremal pair use exactly the same input function.
The witness is available at all heights simultaneously and includes the
endpoint eigenvector for both the interior and no-root branches. -/
theorem sample_whole_curve_optimum {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (a : ℝ → ℝ)
    (ha0 : a 0=0) (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M))
    (hpos : 0 < a M) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Icc 0 M)ᶜ = 0 ∧ 0 < μ.real (Ioc 0 M) ∧
      (∀ t ∈ Icc 0 M, (∫ x, min x t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = sample_capLeftSlope a u) ∧
      (∀ (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive),
        (∃ v : B.ker, ‖v‖ = 1) → (∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖) →
        (∀ t ∈ Ioc 0 M, a t ≤ rayleighLower (hilbertCap A ha t) B.ker) →
        ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      (let HF := WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))
       let VF := WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))
       ∃ (A : HF →L[ℝ] HF) (B : HF →L[ℝ] VF) (hA : A.IsPositive),
         ‖A‖ = M ∧ Function.Surjective B ∧ A.ker ⊓ B.ker = ⊥ ∧
         (∃ x : B.ker, ‖x‖ = 1) ∧ (∃ z ∈ B.kerᗮ, ‖z‖ = 1) ∧
         (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
         (∀ t ∈ Ioc 0 M, rayleighLower (hilbertCap A hA t) B.ker = a t) ∧
         IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (profileEdge μ b) ∧
         ∃ w ≠ 0, block A B w = profileEdge μ b • w) := by
  obtain ⟨μ, hμ, hs, hp, he, ht⟩ :=
    sample_cap_curve_representation hM a ha0 hmono hconc hlip hpos
  refine ⟨μ,hμ,hs,hp,he,ht,?_,?_⟩
  · rintro A B hA ⟨v,hv⟩ hB hc
    apply sample_cap_curve_exclusion A B hA v hv μ hM hb hs hp hB
    intro t ht'
    rw [he t ⟨ht'.1.le,ht'.2⟩]
    exact hc t ht'
  · obtain ⟨A,B,hA,hN,ho,hk,hv,hz,hg,hc,_,hx,hm,hw⟩ :=
      full_curve_witness μ hM hs hb hp
    refine ⟨A,B,hA,hN,ho,hk,hv,hz,hg,?_,?_,hw⟩
    · exact fun t hu => (hc t hu).trans (he t ⟨hu.1.le,hu.2⟩)
    · exact ⟨⟨(profileEdge_spec μ hs hb hp).1,hm⟩,
        fun t h => le_of_not_gt (fun hlt => hx t ⟨h.1,hlt⟩ h.2)⟩

end
end Saddle
