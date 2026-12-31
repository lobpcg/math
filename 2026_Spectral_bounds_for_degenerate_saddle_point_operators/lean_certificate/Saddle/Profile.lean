import Saddle.MultiThreshold
import Saddle.SpectralBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes

namespace Saddle
open BigOperators ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Spectral-mass integral test and general-profile exclusion (Section 4, Theorem 4.6)

Formalizes:
1. Scalar kernel `φ_s(λ) = b^2 λ / (d + s λ)` (`d = b^2 - s^2`), its derivative
   `φ_s'(u) = b^2 d / (d + s u)^2`, the fundamental-theorem representation, exact resolvent
   identities, the capped-cubic inequality `φ_s(λ) ≥ b^2 min(λ, t) / (d + s t)`, and finite
   step-function summation by parts linking eq. (4.7) to `multiEnvelope` (Theorems 4.3 and 4.5).
2. Exact Tonelli identities for any probability measure `μ` supported on `[0, Λ]`:
   `∫ φ_s(λ) dμ = ∫_{(0, Λ]} φ_s'(u) μ([u, Λ]) du` and
   `∫ min(λ, t) dμ = ∫_{(0, t]} μ([u, Λ]) du ≥ t μ([t, Λ])`.
3. Existence of the Borel probability measure `profileMeasure Λ G` with tail `μ([u, Λ]) = G(u)`
   for every nonincreasing left-continuous survival profile `G : (0, Λ] → [0, 1]`.
4. Strict monotonicity of `s ↦ (F_μ(s) - 1) / s` on `[0, b)`, uniqueness of any interior root
   in `(0, b)`, definition of `profileEdge μ b ∈ (0, b]`, and Hilbert-space positive spectral
   exclusion `(0, s] ∩ spec(K) = ∅` from the integral test `∫ φ_s'(u) G(u) du > s`. -/

section ScalarProfile

/-- Spectral-mass test kernel `φ_s(λ) = b^2 λ / (b^2 - s^2 + s λ)`. -/
noncomputable def profilePhi (b s lam : ℝ) : ℝ :=
  b ^ 2 * lam / (b ^ 2 - s ^ 2 + s * lam)

/-- Derivative `φ_s'(u) = b^2 (b^2 - s^2) / (b^2 - s^2 + s u)^2`. -/
noncomputable def profilePhiDeriv (b s u : ℝ) : ℝ :=
  b ^ 2 * (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * u) ^ 2

theorem profile_denom_pos {b s lam : ℝ} (hs : 0 < s) (hsb : s < b) (hlam : 0 ≤ lam) :
    0 < b ^ 2 - s ^ 2 + s * lam := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hterm : 0 ≤ s * lam := mul_nonneg hs.le hlam
  linarith

theorem profilePhi_nonneg {b s lam : ℝ} (hs : 0 < s) (hsb : s < b) (hlam : 0 ≤ lam) :
    0 ≤ profilePhi b s lam := by
  unfold profilePhi
  exact div_nonneg (mul_nonneg (sq_nonneg b) hlam) (profile_denom_pos hs hsb hlam).le

theorem profilePhiDeriv_pos {b s u : ℝ} (hs : 0 < s) (hsb : s < b) (hu : 0 ≤ u) :
    0 < profilePhiDeriv b s u := by
  unfold profilePhiDeriv
  have hb : 0 < b := lt_trans hs hsb
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  exact div_pos (mul_pos (sq_pos_of_pos hb) hd) (sq_pos_of_pos (profile_denom_pos hs hsb hu))

theorem profilePhi_hasDerivAt {b s u : ℝ} (hs : 0 < s) (hsb : s < b) (hu : 0 ≤ u) :
    HasDerivAt (profilePhi b s) (profilePhiDeriv b s u) u := by
  have hden : b ^ 2 - s ^ 2 + s * u ≠ 0 := (profile_denom_pos hs hsb hu).ne'
  have hnum : HasDerivAt (fun x : ℝ => b ^ 2 * x) (b ^ 2 * 1) u :=
    (hasDerivAt_id u).const_mul (b ^ 2)
  have hdenD : HasDerivAt (fun x : ℝ => b ^ 2 - s ^ 2 + s * x) (0 + s * 1) u :=
    (hasDerivAt_const u (b ^ 2 - s ^ 2)).add ((hasDerivAt_id u).const_mul s)
  have hq : HasDerivAt (fun x : ℝ => b ^ 2 * x / (b ^ 2 - s ^ 2 + s * x))
      ((b ^ 2 * 1 * (b ^ 2 - s ^ 2 + s * u) - b ^ 2 * u * (0 + s * 1)) /
        (b ^ 2 - s ^ 2 + s * u) ^ 2) u := hnum.div hdenD hden
  have hval : (b ^ 2 * 1 * (b ^ 2 - s ^ 2 + s * u) - b ^ 2 * u * (0 + s * 1)) /
      (b ^ 2 - s ^ 2 + s * u) ^ 2 = profilePhiDeriv b s u := by
    unfold profilePhiDeriv; ring
  rw [hval] at hq
  exact hq

theorem profilePhi_eq_intervalIntegral {b s lam : ℝ} (hs : 0 < s) (hsb : s < b) (hlam : 0 ≤ lam) :
    profilePhi b s lam = ∫ u in (0 : ℝ)..lam, profilePhiDeriv b s u := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) lam, HasDerivAt (profilePhi b s) (profilePhiDeriv b s u) u := by
    intro u hu
    rw [uIcc_of_le hlam] at hu
    exact profilePhi_hasDerivAt hs hsb hu.1
  have hcont : ContinuousOn (profilePhiDeriv b s) (uIcc 0 lam) := by
    rw [uIcc_of_le hlam]
    intro u hu
    have hden : (b ^ 2 - s ^ 2 + s * u) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (profile_denom_pos hs hsb hu.1)).ne'
    have hca : ContinuousAt (fun x : ℝ => b ^ 2 * (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * x) ^ 2) u :=
      continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) hden
    exact hca.continuousWithinAt
  have hint : IntervalIntegrable (profilePhiDeriv b s) volume 0 lam := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hzero : profilePhi b s 0 = 0 := by simp [profilePhi]
  linarith

theorem profile_resolvent_identity {b s lam : ℝ} (hs : 0 < s) (hsb : s < b) (hlam : 0 ≤ lam) :
    b ^ 2 / (b ^ 2 - s ^ 2 + s * lam) =
      (b ^ 2 - s * profilePhi b s lam) / (b ^ 2 - s ^ 2) ∧
    b ^ 2 / (b ^ 2 - s ^ 2 + s * lam) - 1 =
      s * (s - profilePhi b s lam) / (b ^ 2 - s ^ 2) := by
  have hd : b ^ 2 - s ^ 2 ≠ 0 := by nlinarith
  have hden : b ^ 2 - s ^ 2 + s * lam ≠ 0 := (profile_denom_pos hs hsb hlam).ne'
  unfold profilePhi
  constructor <;> (field_simp [hd, hden]; ring)

theorem profile_capped_cubic_ineq {b s t lam : ℝ} (hs : 0 < s) (hsb : s < b)
    (ht : 0 < t) (hlam : 0 ≤ lam) :
    b ^ 2 * min lam t / (b ^ 2 - s ^ 2 + s * t) ≤ profilePhi b s lam := by
  unfold profilePhi
  have hd_lam : 0 < b ^ 2 - s ^ 2 + s * lam := profile_denom_pos hs hsb hlam
  have hd_t : 0 < b ^ 2 - s ^ 2 + s * t := profile_denom_pos hs hsb ht.le
  rw [div_le_div_iff₀ hd_t hd_lam]
  rcases le_total lam t with hlt | htl
  · rw [min_eq_left hlt]
    have h1 : 0 ≤ b ^ 2 * lam := mul_nonneg (sq_nonneg b) hlam
    have h2 : s * lam ≤ s * t := mul_le_mul_of_nonneg_left hlt hs.le
    nlinarith
  · rw [min_eq_right htl]
    have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith [mul_nonneg hb2 (sub_nonneg.mpr htl)]

theorem profile_capped_cubic_iff {b s t αt : ℝ} :
    s * (b ^ 2 - s ^ 2 + s * t) < b ^ 2 * αt ↔ 0 < cubic b t αt s := by
  unfold cubic
  constructor <;> intro h <;> linarith

/-- Finite step-function summation by parts (eq. (4.7) -> Theorems 4.3 & 4.5). -/
theorem profile_step_sum_by_parts (b s : ℝ) (k : ℕ) (t κ : ℕ → ℝ)
    (ht0 : t 0 = 0) (hkend : κ (k + 1) = 0) :
    (∑ j ∈ Finset.range k, κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) =
      ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (t j) := by
  have htel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) =
        (∑ j ∈ Finset.range (n + 1), multiWeight κ j * profilePhi b s (t j)) +
        κ (n + 1) ^ 2 * profilePhi b s (t n) := by
    intro n
    induction n with
    | zero =>
      simp [multiWeight, profilePhi, ht0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1)]
      unfold multiWeight
      ring
  have h := htel k
  rw [hkend] at h
  simpa using h

/-- Algebraic bridge `multiEnvelope - 1 = s (s - I(s)) / (b^2 - s^2)`. -/
theorem profile_multiEnvelope_sub_one {b s : ℝ} (hs : 0 < s) (hsb : s < b)
    (k : ℕ) (t κ : ℕ → ℝ) (ht0 : ∀ i, 0 ≤ t i) (hκ0 : κ 0 = 1) (hκend : κ (k + 1) = 0) :
    multiEnvelope b k t κ s - 1 =
      s * (s - ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (t j)) /
      (b ^ 2 - s ^ 2) := by
  have hsumw : ∑ j ∈ Finset.range (k + 1), multiWeight κ j = 1 :=
    multiWeight_sum k hκ0 hκend
  have hterm : ∀ j ∈ Finset.range (k + 1),
      b ^ 2 * (multiWeight κ j / (b ^ 2 + s * t j - s ^ 2)) - multiWeight κ j =
      multiWeight κ j * (s * (s - profilePhi b s (t j)) / (b ^ 2 - s ^ 2)) := by
    intro j _
    have hres := (profile_resolvent_identity hs hsb (ht0 j)).2
    have hre : b ^ 2 + s * t j - s ^ 2 = b ^ 2 - s ^ 2 + s * t j := by ring
    rw [hre]
    have h1 : b ^ 2 * (multiWeight κ j / (b ^ 2 - s ^ 2 + s * t j)) - multiWeight κ j =
        multiWeight κ j * (b ^ 2 / (b ^ 2 - s ^ 2 + s * t j) - 1) := by ring
    rw [h1, hres]
  calc
    multiEnvelope b k t κ s - 1
      = (∑ j ∈ Finset.range (k + 1), b ^ 2 * (multiWeight κ j / (b ^ 2 + s * t j - s ^ 2))) -
        ∑ j ∈ Finset.range (k + 1), multiWeight κ j := by
        unfold multiEnvelope; rw [Finset.mul_sum, hsumw]
    _ = ∑ j ∈ Finset.range (k + 1),
          (b ^ 2 * (multiWeight κ j / (b ^ 2 + s * t j - s ^ 2)) - multiWeight κ j) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ j ∈ Finset.range (k + 1),
          multiWeight κ j * (s * (s - profilePhi b s (t j)) / (b ^ 2 - s ^ 2)) :=
        Finset.sum_congr rfl hterm
    _ = s * (s * (∑ j ∈ Finset.range (k + 1), multiWeight κ j) -
          ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (t j)) /
        (b ^ 2 - s ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = s * (s - ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (t j)) /
        (b ^ 2 - s ^ 2) := by rw [hsumw, mul_one]

end ScalarProfile

section MeasureProfile

/-- Scalar resolvent functional `F_μ(s) = ∫ b^2 / (b^2 - s^2 + s λ) dμ(λ)` (eq. (4.20)). -/
noncomputable def profileF (μ : Measure ℝ) (b s : ℝ) : ℝ :=
  ∫ lam, b ^ 2 / (b ^ 2 - s ^ 2 + s * lam) ∂μ

/-- Slope function `(F_μ(s) - 1) / s = ∫ (s - λ) / (b^2 - s^2 + s λ) dμ(λ)` on `[0, b)`. -/
noncomputable def profileSlope (μ : Measure ℝ) (b s : ℝ) : ℝ :=
  ∫ lam, (s - lam) / (b ^ 2 - s ^ 2 + s * lam) ∂μ

theorem ae_mem_Icc_of_compl_zero {μ : Measure ℝ} {Λ : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : ∀ᵐ lam ∂μ, lam ∈ Icc 0 Λ :=
  ae_iff.mpr hsupp

private theorem profile_integrable_of_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {Λ C : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f)
    (hbd : ∀ lam ∈ Icc 0 Λ, ‖f lam‖ ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam using hbd lam hlam

private theorem profile_measure_Ici_eq_Icc {μ : Measure ℝ} {Λ u : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : μ (Ici u) = μ (Icc u Λ) := by
  have hsub : Icc u Λ ⊆ Ici u := fun x hx => hx.1
  have hdiff : Ici u \ Icc u Λ ⊆ (Icc 0 Λ)ᶜ := by
    intro x hx
    simp only [Set.mem_sdiff, mem_Ici, mem_Icc, not_and_or, not_le] at hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
    right
    rcases hx.2 with h1 | h2
    · exact absurd hx.1 (not_le.mpr h1)
    · exact h2
  have hzero : μ (Ici u \ Icc u Λ) = 0 := measure_mono_null hdiff hsupp
  apply le_antisymm
  · calc
      μ (Ici u) ≤ μ (Icc u Λ ∪ (Ici u \ Icc u Λ)) :=
        measure_mono (fun x hx => by by_cases h : x ∈ Icc u Λ <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩])
      _ ≤ μ (Icc u Λ) + μ (Ici u \ Icc u Λ) := measure_union_le _ _
      _ = μ (Icc u Λ) := by rw [hzero, add_zero]
  · exact measure_mono hsub

/-- Exact Tonelli swap for `φ_s` against any probability measure supported on `[0, Λ]` (eq. (4.5)). -/
theorem profile_tonelli_phi (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b s : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : 0 < s) (hsb : s < b) :
    ∫ lam, profilePhi b s lam ∂μ =
      ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 Λ)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let K : ℝ → ℝ → ℝ := fun lam u => if u ≤ lam then profilePhiDeriv b s u else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    unfold profilePhiDeriv
    exact measurable_const.div
      ((measurable_const.add (measurable_const.mul measurable_snd)).pow_const 2)
  have hdpos : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
    have hae2 : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Ioc 0 Λ :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae2] with p hp2
    change ‖K p.1 p.2‖ ≤ b ^ 2 / (b ^ 2 - s ^ 2)
    dsimp only [K]
    split_ifs
    · have hpos := profilePhiDeriv_pos hs hsb hp2.1.le
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      unfold profilePhiDeriv
      have hden_ge : b ^ 2 - s ^ 2 ≤ b ^ 2 - s ^ 2 + s * p.2 := by
        linarith [mul_nonneg hs.le hp2.1.le]
      have hsq_ge : (b ^ 2 - s ^ 2) ^ 2 ≤ (b ^ 2 - s ^ 2 + s * p.2) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (sq_pos_of_pos (profile_denom_pos hs hsb hp2.1.le)) hdpos]
      have h1 : b ^ 2 * (b ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2) = b ^ 2 * (b ^ 2 - s ^ 2) ^ 2 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg b)
    · rw [norm_zero]; exact div_nonneg (sq_nonneg b) hdpos.le
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ lam, ∫ u, K lam u ∂ν ∂μ) = ∫ lam, profilePhi b s lam ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    have h1 : (∫ u, K lam u ∂ν) =
        ∫ u in Ioc 0 Λ, (Iic lam).indicator (profilePhiDeriv b s) u := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
      simp [K, Set.indicator, mem_Iic]
    rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hinter : Ioc (0 : ℝ) Λ ∩ Iic lam = Ioc 0 lam := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlam.2⟩, h.2⟩⟩
    rw [hinter, ← intervalIntegral.integral_of_le hlam.1, ← profilePhi_eq_intervalIntegral hs hsb hlam.1]
  have hrhs : (∫ u, ∫ lam, K lam u ∂μ ∂ν) =
      ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    have hinner : (∫ lam, K lam u ∂μ) =
        ∫ lam, (Ici u).indicator (fun _ => profilePhiDeriv b s u) lam ∂μ := by
      apply integral_congr_ae; filter_upwards with lam
      simp [K, Set.indicator, mem_Ici]
    rw [hinner, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, profile_measure_Ici_eq_Icc hsupp]
  rw [← hlhs, hswap, hrhs]

/-- Exact Tonelli swap for the spectral cap `min(λ, t)` (eq. (4.6)). -/
theorem profile_tonelli_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ t : ℝ}
    (ht : 0 < t) (hsupp : μ (Icc 0 Λ)ᶜ = 0) :
    ∫ lam, min lam t ∂μ = ∫ u in Ioc 0 t, μ.real (Icc u Λ) ∧
    t * μ.real (Icc t Λ) ≤ ∫ lam, min lam t ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let K : ℝ → ℝ → ℝ := fun lam u => if u ≤ lam then (1 : ℝ) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    change ‖K p.1 p.2‖ ≤ 1
    dsimp only [K]; split_ifs <;> simp
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ lam, ∫ u, K lam u ∂ν ∂μ) = ∫ lam, min lam t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    have h1 : (∫ u, K lam u ∂ν) =
        ∫ u in Ioc 0 t, (Iic lam).indicator (fun _ => (1 : ℝ)) u := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
      simp [K, Set.indicator, mem_Iic]
    rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hinter : Ioc (0 : ℝ) t ∩ Iic lam = Ioc 0 (min lam t) := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal (le_min hlam.1 ht.le)]
  have hrhs : (∫ u, ∫ lam, K lam u ∂μ ∂ν) = ∫ u in Ioc 0 t, μ.real (Icc u Λ) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    have hinner : (∫ lam, K lam u ∂μ) =
        ∫ lam, (Ici u).indicator (fun _ => (1 : ℝ)) lam ∂μ := by
      apply integral_congr_ae; filter_upwards with lam
      simp [K, Set.indicator, mem_Ici]
    rw [hinner, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
    simp [Measure.real, profile_measure_Ici_eq_Icc hsupp]
  have heq : ∫ lam, min lam t ∂μ = ∫ u in Ioc 0 t, μ.real (Icc u Λ) := by
    rw [← hlhs, hswap, hrhs]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hint_const : IntegrableOn (fun _ : ℝ => μ.real (Icc t Λ)) (Ioc 0 t) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hint_tail : IntegrableOn (fun u => μ.real (Icc u Λ)) (Ioc 0 t) volume := by
    have hanti : Antitone (fun u => μ.real (Icc u Λ)) := fun u1 u2 h12 =>
      measureReal_mono (fun x hx => ⟨h12.trans hx.1, hx.2⟩)
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hle : ∫ _ in Ioc 0 t, μ.real (Icc t Λ) ≤ ∫ u in Ioc 0 t, μ.real (Icc u Λ) := by
    refine setIntegral_mono_on hint_const hint_tail measurableSet_Ioc (fun u hu => ?_)
    exact measureReal_mono (fun x hx => ⟨hu.2.trans hx.1, hx.2⟩)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht.le] at hle
  exact hle

/-- Exact relation `F_μ(s) - 1 = s * profileSlope μ b s = s (s - I_μ(s)) / (b^2 - s^2)`. -/
theorem profileF_sub_one_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b s : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : 0 < s) (hsb : s < b) :
    profileF μ b s - 1 = s * profileSlope μ b s ∧
    profileF μ b s - 1 =
      s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) / (b ^ 2 - s ^ 2) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hintF : Integrable (fun lam => b ^ 2 / (b ^ 2 - s ^ 2 + s * lam)) μ := by
    refine profile_integrable_of_bound (C := b ^ 2 / (b ^ 2 - s ^ 2)) hsupp ?_ ?_
    · exact measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))
    · intro lam hlam
      have hpos := profile_denom_pos hs hsb hlam.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg b) hpos.le)]
      exact div_le_div_of_nonneg_left (sq_nonneg b) hd (by linarith [mul_nonneg hs.le hlam.1])
  have hsub1 : profileF μ b s - 1 = ∫ lam, (b ^ 2 / (b ^ 2 - s ^ 2 + s * lam) - 1) ∂μ := by
    unfold profileF
    rw [integral_sub hintF (integrable_const 1), integral_const, smul_eq_mul, mul_one, probReal_univ]
  have h1 : profileF μ b s - 1 = s * profileSlope μ b s := by
    rw [hsub1]; unfold profileSlope
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    have hden : b ^ 2 - s ^ 2 + s * lam ≠ 0 := (profile_denom_pos hs hsb hlam.1).ne'
    field_simp [hden]; ring
  have h2 : profileF μ b s - 1 =
      s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) / (b ^ 2 - s ^ 2) := by
    rw [hsub1, ← profile_tonelli_phi μ hsupp hs hsb]
    have hintPhi : Integrable (fun lam => profilePhi b s lam) μ := by
      refine profile_integrable_of_bound (C := b ^ 2 * max Λ 0 / (b ^ 2 - s ^ 2)) hsupp ?_ ?_
      · unfold profilePhi
        exact (measurable_const.mul measurable_id).div
          (measurable_const.add (measurable_const.mul measurable_id))
      · intro lam hlam
        have hpos := profile_denom_pos hs hsb hlam.1
        rw [Real.norm_eq_abs, abs_of_nonneg (profilePhi_nonneg hs hsb hlam.1)]
        unfold profilePhi
        have hnum : b ^ 2 * lam ≤ b ^ 2 * max Λ 0 :=
          mul_le_mul_of_nonneg_left (hlam.2.trans (le_max_left Λ 0)) (sq_nonneg b)
        exact div_le_div₀ (mul_nonneg (sq_nonneg b) (le_max_right Λ 0)) hnum hd
          (by linarith [mul_nonneg hs.le hlam.1])
    have hrhs : s * (s - ∫ lam, profilePhi b s lam ∂μ) / (b ^ 2 - s ^ 2) =
        ∫ lam, s * (s - profilePhi b s lam) / (b ^ 2 - s ^ 2) ∂μ := by
      rw [integral_div, integral_const_mul, integral_sub (integrable_const s) hintPhi,
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hrhs]
    apply integral_congr_ae
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    exact (profile_resolvent_identity hs hsb hlam.1).2
  exact ⟨h1, h2⟩

private theorem profileSlope_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {Λ b s : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : s ∈ Ico 0 b) :
    Integrable (fun lam => (s - lam) / (b ^ 2 - s ^ 2 + s * lam)) μ := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine profile_integrable_of_bound (C := (b + max Λ 0) / (b ^ 2 - s ^ 2)) hsupp ?_ ?_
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

theorem profileSlope_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) :
    StrictMonoOn (profileSlope μ b) (Ico 0 b) := by
  intro s1 hs1 s2 hs2 h12
  have hint1 := profileSlope_integrable hsupp hs1
  have hint2 := profileSlope_integrable hsupp hs2
  let D : ℝ := b ^ 2 + b * max Λ 0
  have hDpos : 0 < D := by dsimp only [D]; nlinarith [le_max_right Λ 0]
  let c : ℝ := (s2 - s1) * (3 * b ^ 2 / 4) / D ^ 2
  have hcpos : 0 < c :=
    div_pos (mul_pos (sub_pos.mpr h12) (by positivity)) (sq_pos_of_pos hDpos)
  have hsub_int : c ≤ profileSlope μ b s2 - profileSlope μ b s1 := by
    unfold profileSlope
    rw [← integral_sub hint2 hint1]
    have hconst : c = ∫ _ : ℝ, c ∂μ := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hconst]
    refine integral_mono_ae (integrable_const c) (hint2.sub hint1) ?_
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    have hd1 : 0 < b ^ 2 - s1 ^ 2 + s1 * lam := by
      nlinarith [hs1.1, hs1.2, mul_nonneg hs1.1 hlam.1]
    have hd2 : 0 < b ^ 2 - s2 ^ 2 + s2 * lam := by
      nlinarith [hs2.1, hs2.2, mul_nonneg hs2.1 hlam.1]
    have halg : (s2 - lam) / (b ^ 2 - s2 ^ 2 + s2 * lam) -
        (s1 - lam) / (b ^ 2 - s1 ^ 2 + s1 * lam) =
        (s2 - s1) * ((lam - (s1 + s2) / 2) ^ 2 + (b ^ 2 - (s2 - s1) ^ 2 / 4)) /
          ((b ^ 2 - s2 ^ 2 + s2 * lam) * (b ^ 2 - s1 ^ 2 + s1 * lam)) := by
      rw [div_sub_div _ _ hd2.ne' hd1.ne']; congr 1; ring
    rw [halg]
    have hnum : 3 * b ^ 2 / 4 ≤ (lam - (s1 + s2) / 2) ^ 2 + (b ^ 2 - (s2 - s1) ^ 2 / 4) := by
      have hsdiff : s2 - s1 ≤ b := by linarith [hs1.1, hs2.2]
      have hsq : (s2 - s1) ^ 2 ≤ b ^ 2 := by nlinarith [sub_nonneg.mpr h12.le]
      nlinarith [sq_nonneg (lam - (s1 + s2) / 2)]
    have hden_le1 : b ^ 2 - s1 ^ 2 + s1 * lam ≤ D := by
      dsimp only [D]
      have h1 : s1 * lam ≤ b * max Λ 0 :=
        mul_le_mul hs1.2.le (hlam.2.trans (le_max_left Λ 0)) hlam.1 hb.le
      nlinarith [sq_nonneg s1]
    have hden_le2 : b ^ 2 - s2 ^ 2 + s2 * lam ≤ D := by
      dsimp only [D]
      have h1 : s2 * lam ≤ b * max Λ 0 :=
        mul_le_mul hs2.2.le (hlam.2.trans (le_max_left Λ 0)) hlam.1 hb.le
      nlinarith [sq_nonneg s2]
    have hprod_le : (b ^ 2 - s2 ^ 2 + s2 * lam) * (b ^ 2 - s1 ^ 2 + s1 * lam) ≤ D ^ 2 := by
      nlinarith
    dsimp only [c]
    rw [div_le_div_iff₀ (sq_pos_of_pos hDpos) (mul_pos hd2 hd1)]
    have hpos_lhs : 0 < (s2 - s1) * (3 * b ^ 2 / 4) :=
      mul_pos (sub_pos.mpr h12) (by positivity)
    calc
      (s2 - s1) * (3 * b ^ 2 / 4) * ((b ^ 2 - s2 ^ 2 + s2 * lam) * (b ^ 2 - s1 ^ 2 + s1 * lam))
        ≤ (s2 - s1) * (3 * b ^ 2 / 4) * D ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_le hpos_lhs.le
      _ ≤ (s2 - s1) * ((lam - (s1 + s2) / 2) ^ 2 + (b ^ 2 - (s2 - s1) ^ 2 / 4)) * D ^ 2 := by
          gcongr
  linarith

theorem profileSlope_zero_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    profileSlope μ b 0 < 0 := by
  unfold profileSlope
  have hrew : (∫ lam, (0 - lam) / (b ^ 2 - 0 ^ 2 + 0 * lam) ∂μ) = -(∫ lam, lam ∂μ) / b ^ 2 := by
    have h1 : (fun lam : ℝ => (0 - lam) / (b ^ 2 - 0 ^ 2 + 0 * lam)) =
        fun lam => (-1 / b ^ 2) * lam := by
      ext lam; ring
    rw [h1, integral_const_mul]; ring
  rw [hrew]
  have hint_id : Integrable (fun lam : ℝ => lam) μ :=
    profile_integrable_of_bound (C := max Λ 0) hsupp measurable_id (fun lam hlam => by
      rw [Real.norm_eq_abs, abs_of_nonneg hlam.1]; exact hlam.2.trans (le_max_left Λ 0))
  have hpos_int : 0 < ∫ lam, lam ∂μ := by
    have hnn : 0 ≤ᵐ[μ] (fun lam : ℝ => lam) := by
      filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam using hlam.1
    have hge : 0 ≤ ∫ lam, lam ∂μ := integral_nonneg_of_ae hnn
    by_contra hle
    have hzero : ∫ lam, lam ∂μ = 0 := le_antisymm (le_of_not_gt hle) hge
    have hae0 : (fun lam : ℝ => lam) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint_id).mp hzero
    have hnull : μ (Ioc 0 Λ) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae0)
      change x ≠ 0; exact hx.1.ne'
    have hreal0 : μ.real (Ioc 0 Λ) = 0 := by simp [Measure.real, hnull]
    linarith
  have hdiv : 0 < (∫ lam, lam ∂μ) / b ^ 2 := div_pos hpos_int (sq_pos_of_pos hb)
  rw [neg_div]; exact neg_lt_zero.mpr hdiv

theorem profileSlope_continuousOn (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) :
    ContinuousOn (profileSlope μ b) (Ico 0 b) := by
  intro s0 hs0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r : ℝ := (s0 + b) / 2
  have hr0 : s0 < r := by dsimp only [r]; linarith [hs0.2]
  have hrb : r < b := by dsimp only [r]; linarith [hs0.2]
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith [hs0.1, hs0.2]
  have hd_min : 0 < b ^ 2 - r ^ 2 := by nlinarith
  let L : ℝ := (b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2) / (b ^ 2 - r ^ 2) ^ 2
  have hLpos : 0 < L := by
    dsimp only [L]
    have h1 : 0 ≤ 2 * b * max Λ 0 := mul_nonneg (by positivity) (le_max_right Λ 0)
    exact div_pos (by nlinarith [sq_pos_of_pos hb, sq_nonneg (max Λ 0)]) (sq_pos_of_pos hd_min)
  refine ⟨min (r - s0) (ε / (2 * L)), lt_min (sub_pos.mpr hr0) (div_pos hε (by positivity)), ?_⟩
  intro s hs hdist
  have hsr : s ≤ r := by
    have h1 : |s - s0| < r - s0 := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hint0 := profileSlope_integrable hsupp hs0
  have hints := profileSlope_integrable hsupp hs
  rw [Real.dist_eq]
  unfold profileSlope
  rw [← integral_sub hints hint0]
  have hbound : ‖∫ lam, ((s - lam) / (b ^ 2 - s ^ 2 + s * lam) -
      (s0 - lam) / (b ^ 2 - s0 ^ 2 + s0 * lam)) ∂μ‖ ≤ L * |s - s0| := by
    calc
      ‖∫ lam, ((s - lam) / (b ^ 2 - s ^ 2 + s * lam) -
          (s0 - lam) / (b ^ 2 - s0 ^ 2 + s0 * lam)) ∂μ‖
        ≤ ∫ lam, ‖(s - lam) / (b ^ 2 - s ^ 2 + s * lam) -
            (s0 - lam) / (b ^ 2 - s0 ^ 2 + s0 * lam)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, L * |s - s0| ∂μ := by
          refine integral_mono_ae (hints.sub hint0).norm (integrable_const _) ?_
          filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
          have hden0 : b ^ 2 - r ^ 2 ≤ b ^ 2 - s0 ^ 2 + s0 * lam := by
            nlinarith [hs0.1, hr0, mul_nonneg hs0.1 hlam.1]
          have hdens : b ^ 2 - r ^ 2 ≤ b ^ 2 - s ^ 2 + s * lam := by
            nlinarith [hs.1, hsr, mul_nonneg hs.1 hlam.1]
          have hd0 : 0 < b ^ 2 - s0 ^ 2 + s0 * lam := lt_of_lt_of_le hd_min hden0
          have hds : 0 < b ^ 2 - s ^ 2 + s * lam := lt_of_lt_of_le hd_min hdens
          have halg : (s - lam) / (b ^ 2 - s ^ 2 + s * lam) -
              (s0 - lam) / (b ^ 2 - s0 ^ 2 + s0 * lam) =
              (s - s0) * (b ^ 2 + s * s0 - (s + s0) * lam + lam ^ 2) /
                ((b ^ 2 - s ^ 2 + s * lam) * (b ^ 2 - s0 ^ 2 + s0 * lam)) := by
            rw [div_sub_div _ _ hds.ne' hd0.ne']; congr 1; ring
          rw [halg, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (mul_pos hds hd0)]
          have hnum_abs : |b ^ 2 + s * s0 - (s + s0) * lam + lam ^ 2| ≤
              b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2 := by
            have hlam_le : lam ≤ max Λ 0 := hlam.2.trans (le_max_left Λ 0)
            have hss0 : s * s0 ≤ b ^ 2 := by nlinarith [hs.1, hs.2, hs0.1, hs0.2]
            have hlam2 : lam ^ 2 ≤ (max Λ 0) ^ 2 := by nlinarith [hlam.1]
            have hcross : (s + s0) * lam ≤ 2 * b * max Λ 0 :=
              mul_le_mul (by linarith [hs.2, hs0.2]) hlam_le hlam.1 (by positivity)
            rw [abs_le]
            constructor <;> nlinarith [mul_nonneg hs.1 hs0.1,
              mul_nonneg (add_nonneg hs.1 hs0.1) hlam.1, sq_nonneg lam, sq_nonneg b]
          have hden_ge : (b ^ 2 - r ^ 2) ^ 2 ≤
              (b ^ 2 - s ^ 2 + s * lam) * (b ^ 2 - s0 ^ 2 + s0 * lam) := by nlinarith
          dsimp only [L]
          rw [mul_comm, div_mul_eq_mul_div,
            div_le_div_iff₀ (mul_pos hds hd0) (sq_pos_of_pos hd_min)]
          have h1 : |s - s0| * |b ^ 2 + s * s0 - (s + s0) * lam + lam ^ 2| ≤
              |s - s0| * (b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2) :=
            mul_le_mul_of_nonneg_left hnum_abs (abs_nonneg _)
          have h2 : |s - s0| * (b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2) *
              (b ^ 2 - r ^ 2) ^ 2 ≤
              |s - s0| * (b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2) *
                ((b ^ 2 - s ^ 2 + s * lam) * (b ^ 2 - s0 ^ 2 + s0 * lam)) :=
            mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (abs_nonneg _) (by
              have h1' : 0 ≤ 2 * b * max Λ 0 := mul_nonneg (by positivity) (le_max_right Λ 0)
              nlinarith [sq_nonneg b, sq_nonneg (max Λ 0)]))
          have h3 : |s - s0| * |b ^ 2 + s * s0 - (s + s0) * lam + lam ^ 2| *
              (b ^ 2 - r ^ 2) ^ 2 ≤
              |s - s0| * (b ^ 2 + b ^ 2 + 2 * b * max Λ 0 + (max Λ 0) ^ 2) *
                (b ^ 2 - r ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          linarith
      _ = L * |s - s0| := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [← Real.norm_eq_abs]
  have hdist2 : |s - s0| < ε / (2 * L) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hLmul : L * |s - s0| < ε / 2 := by
    have := mul_lt_mul_of_pos_left hdist2 hLpos
    have hsimp : L * (ε / (2 * L)) = ε / 2 := by field_simp [hLpos.ne']
    linarith
  linarith

/-- Sharp general-profile endpoint `ℓ_μ ∈ (0, b]`: the unique positive root of `F_μ(s) = 1`
in `(0, b)` if one exists, and `b` otherwise (Theorem 4.6). -/
noncomputable def profileEdge (μ : Measure ℝ) (b : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Ioo 0 b, profileF μ b s = 1 then h.choose else b

theorem profile_root_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b s1 s2 : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0)
    (hs1 : s1 ∈ Ioo 0 b) (hs2 : s2 ∈ Ioo 0 b)
    (h1 : profileF μ b s1 = 1) (h2 : profileF μ b s2 = 1) : s1 = s2 := by
  have hb : 0 < b := lt_trans hs1.1 hs1.2
  have hsm := profileSlope_strictMono μ hsupp hb
  have hg1 : profileSlope μ b s1 = 0 := by
    have := (profileF_sub_one_eq μ hsupp hs1.1 hs1.2).1
    rw [h1, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hs1.1.ne'
  have hg2 : profileSlope μ b s2 = 0 := by
    have := (profileF_sub_one_eq μ hsupp hs2.1 hs2.2).1
    rw [h2, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hs2.1.ne'
  rcases lt_trichotomy s1 s2 with hlt | heq | hgt
  · exact absurd (hg1.trans hg2.symm) (ne_of_lt (hsm ⟨hs1.1.le, hs1.2⟩ ⟨hs2.1.le, hs2.2⟩ hlt))
  · exact heq
  · exact absurd (hg2.trans hg1.symm) (ne_of_lt (hsm ⟨hs2.1.le, hs2.2⟩ ⟨hs1.1.le, hs1.2⟩ hgt))

theorem profileEdge_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    0 < profileEdge μ b ∧ profileEdge μ b ≤ b ∧
    (profileEdge μ b < b → profileF μ b (profileEdge μ b) = 1) ∧
    (∀ s, 0 < s → s < profileEdge μ b → profileF μ b s < 1) := by
  classical
  unfold profileEdge
  split_ifs with hex
  · obtain ⟨⟨hs0, hsb⟩, hroot⟩ := hex.choose_spec
    refine ⟨hs0, hsb.le, fun _ => hroot, fun s hs hslt => ?_⟩
    have hsm := profileSlope_strictMono μ hsupp hb
    have hgr : profileSlope μ b hex.choose = 0 := by
      have := (profileF_sub_one_eq μ hsupp hs0 hsb).1
      rw [hroot, sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hs0.ne'
    have hgs : profileSlope μ b s < 0 := by
      rw [← hgr]
      exact hsm ⟨hs.le, lt_trans hslt hsb⟩ ⟨hs0.le, hsb⟩ hslt
    have heq := (profileF_sub_one_eq μ hsupp hs (lt_trans hslt hsb)).1
    nlinarith
  · refine ⟨hb, le_rfl, fun hlt => absurd hlt (lt_irrefl b), fun s hs hsb => ?_⟩
    by_contra hge
    push Not at hge
    have hgs : 0 ≤ profileSlope μ b s := by
      have heq := (profileF_sub_one_eq μ hsupp hs hsb).1
      nlinarith
    have hg0 : profileSlope μ b 0 < 0 := profileSlope_zero_neg μ hsupp hb hpos_mass
    have hcont : ContinuousOn (profileSlope μ b) (Icc 0 s) :=
      (profileSlope_continuousOn μ hsupp hb).mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hsb⟩)
    have hmem : (0 : ℝ) ∈ Icc (profileSlope μ b 0) (profileSlope μ b s) := ⟨hg0.le, hgs⟩
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc hs.le hcont hmem
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hgr; linarith)
    have hrb : r < b := lt_of_le_of_lt hr.2 hsb
    have hF1 : profileF μ b r = 1 := by
      have heq := (profileF_sub_one_eq μ hsupp hrpos hrb).1
      rw [hgr, mul_zero] at heq; linarith
    exact hex ⟨r, ⟨hrpos, hrb⟩, hF1⟩

/-- Extended survival function `1` on `(-∞, 0]`, `G` on `(0, Λ]`, `0` on `(Λ, ∞)`. -/
noncomputable def profileExt (Λ : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if u ≤ Λ then G u else 0

private theorem profileExt_antitone {Λ : ℝ} {G : ℝ → ℝ}
    (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ)) : Antitone (profileExt Λ G) := by
  intro x y hxy
  unfold profileExt
  by_cases hx0 : x ≤ 0
  · simp only [hx0, ↓reduceIte]
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte, le_rfl]
    · simp only [hy0, ↓reduceIte]
      by_cases hyΛ : y ≤ Λ
      · simp only [hyΛ, ↓reduceIte]; exact (hG_range y ⟨lt_of_not_ge hy0, hyΛ⟩).2
      · simp only [hyΛ, ↓reduceIte]; exact zero_le_one
  · have hy0 : ¬y ≤ 0 := fun h => hx0 (hxy.trans h)
    simp only [hx0, hy0, ↓reduceIte]
    by_cases hxΛ : x ≤ Λ
    · simp only [hxΛ, ↓reduceIte]
      by_cases hyΛ : y ≤ Λ
      · simp only [hyΛ, ↓reduceIte]
        exact hG_anti ⟨lt_of_not_ge hx0, hxΛ⟩ ⟨lt_of_not_ge hy0, hyΛ⟩ hxy
      · simp only [hyΛ, ↓reduceIte]; exact (hG_range x ⟨lt_of_not_ge hx0, hxΛ⟩).1
    · have hyΛ : ¬y ≤ Λ := fun h => hxΛ (hxy.trans h)
      simp only [hxΛ, hyΛ, ↓reduceIte, le_rfl]

/-- Right-continuous Stieltjes CDF associated with a left-continuous survival profile `G`. -/
noncomputable def profileStieltjes {Λ : ℝ} {G : ℝ → ℝ}
    (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ)) : StieltjesFunction ℝ where
  toFun := Function.rightLim (fun x => 1 - profileExt Λ G x)
  mono' := by
    have hmono : Monotone (fun x => 1 - profileExt Λ G x) :=
      fun x y hxy => sub_le_sub_left (profileExt_antitone hG_range hG_anti hxy) 1
    exact hmono.rightLim
  right_continuous' := by
    intro x
    have hmono : Monotone (fun y => 1 - profileExt Λ G y) :=
      fun a b hab => sub_le_sub_left (profileExt_antitone hG_range hG_anti hab) 1
    exact continuousWithinAt_rightLim_Ici (hmono.tendsto_rightLim x)

/-- Unique Borel probability measure on `[0, Λ]` with upper tail `μ([u, Λ]) = G(u)` for `u ∈ (0, Λ]`
(Theorem 4.6). -/
noncomputable def profileMeasure {Λ : ℝ} {G : ℝ → ℝ}
    (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ)) : Measure ℝ :=
  (profileStieltjes hG_range hG_anti).measure

theorem profileMeasure_spec {Λ : ℝ} (hΛ : 0 < Λ) {G : ℝ → ℝ}
    (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ))
    (hG_left : ∀ u ∈ Ioc 0 Λ, ContinuousWithinAt G (Iic u) u) :
    IsProbabilityMeasure (profileMeasure hG_range hG_anti) ∧
    profileMeasure hG_range hG_anti (Icc 0 Λ)ᶜ = 0 ∧
    (∀ u ∈ Ioc 0 Λ, (profileMeasure hG_range hG_anti).real (Icc u Λ) = G u) := by
  let f := profileStieltjes hG_range hG_anti
  let Fraw : ℝ → ℝ := fun x => 1 - profileExt Λ G x
  have hFraw_mono : Monotone Fraw :=
    fun a b hab => sub_le_sub_left (profileExt_antitone hG_range hG_anti hab) 1
  have hf_neg : ∀ x < 0, f x = 0 := by
    intro x hx
    change Function.rightLim Fraw x = 0
    apply rightLim_eq_of_tendsto
    have hev : ∀ᶠ y in 𝓝[>] x, Fraw y = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hx] with y hy
      simp [Fraw, profileExt, hy.2.le]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hf_hi : ∀ x ≥ Λ, f x = 1 := by
    intro x hx
    change Function.rightLim Fraw x = 1
    apply rightLim_eq_of_tendsto
    have hev : ∀ᶠ y in 𝓝[>] x, Fraw y = 1 := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      have hy1 : ¬y ≤ 0 := by linarith
      have hy2 : ¬y ≤ Λ := by linarith
      simp [Fraw, profileExt, hy1, hy2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hbot : Tendsto f atBot (𝓝 0) := by
    have hev : ∀ᶠ x in atBot, f x = 0 :=
      eventually_atBot.mpr ⟨-1, fun x hx => hf_neg x (by linarith)⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have htop : Tendsto f atTop (𝓝 1) := by
    have hev : ∀ᶠ x in atTop, f x = 1 :=
      eventually_atTop.mpr ⟨Λ, fun x hx => hf_hi x hx⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hprob : IsProbabilityMeasure f.measure := by
    constructor
    rw [f.measure_univ hbot htop]; simp
  have hcompl : f.measure (Icc 0 Λ)ᶜ = 0 := by
    have hsub : (Icc (0 : ℝ) Λ)ᶜ = Iio 0 ∪ Ioi Λ := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    rw [hsub, measure_union_null_iff]
    constructor
    · rw [f.measure_Iio hbot 0]
      have hll0 : Function.leftLim f 0 = 0 := by
        apply leftLim_eq_of_tendsto
        have hev : ∀ᶠ x in 𝓝[<] (0 : ℝ), f x = 0 := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
          exact hf_neg x hx
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      rw [hll0]; simp
    · rw [f.measure_Ioi htop Λ, hf_hi Λ le_rfl]; simp
  have htail : ∀ u ∈ Ioc 0 Λ, f.measure.real (Icc u Λ) = G u := by
    intro u hu
    have hll : Function.leftLim f u = 1 - G u := by
      change Function.leftLim (Function.rightLim Fraw) u = 1 - G u
      rw [leftLim_rightLim (hFraw_mono.tendsto_leftLim u)]
      have hFraw_cont : ContinuousWithinAt Fraw (Iic u) u := by
        have hFraw_eq : Fraw =ᶠ[𝓝[≤] u] (fun x => 1 - G x) := by
          filter_upwards [Ioc_mem_nhdsLE hu.1] with x hx
          have hx0 : ¬x ≤ 0 := not_le.mpr hx.1
          have hxΛ : x ≤ Λ := hx.2.trans hu.2
          simp [Fraw, profileExt, hx0, hxΛ]
        have hcontG : ContinuousWithinAt (fun x => 1 - G x) (Iic u) u :=
          continuousWithinAt_const.sub (hG_left u hu)
        have hval : Fraw u = 1 - G u := by
          simp [Fraw, profileExt, not_le.mpr hu.1, hu.2]
        exact hcontG.congr_of_eventuallyEq hFraw_eq hval
      have hval : Fraw u = 1 - G u := by
        simp [Fraw, profileExt, not_le.mpr hu.1, hu.2]
      rw [hFraw_cont.leftLim_eq, hval]
    have hmeas : f.measure (Icc u Λ) = ENNReal.ofReal (G u) := by
      rw [f.measure_Icc u Λ, hf_hi Λ le_rfl, hll]
      congr 1; ring
    simp [Measure.real, hmeas, (hG_range u hu).1]
  exact ⟨hprob, hcompl, htail⟩

end MeasureProfile

section ProfileExclusion

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Positive spectral exclusion on `(0, s]` from the single spectral-mass integral test
`∫_{(0, Λ]} φ_s'(u) G(u) du > s` (eq. (4.4) and measure-based exclusion of Theorem 4.6). -/
theorem profile_integral_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) {b Λ s : ℝ} (hb : 0 < b) (hs : 0 < s) (hsb : s < b)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    {G : ℝ → ℝ} (hG_meas : Measurable G) (hG_le1 : ∀ u ∈ Ioc 0 Λ, G u ≤ 1)
    (hG_nn : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u)
    (hspec : ∀ x ∈ B.ker, ‖x‖ = 1 →
      ∃ (μx : Measure ℝ), IsProbabilityMeasure μx ∧ μx (Icc 0 Λ)ᶜ = 0 ∧
        (∀ u ∈ Ioc 0 Λ, G u ≤ μx.real (Icc u Λ)) ∧
        (∀ y : H, ((b ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ H + s • A) y = x →
          inner ℝ y x = ∫ lam, (b ^ 2 - s ^ 2 + s * lam)⁻¹ ∂μx))
    (htest : s < ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) :
    ∀ s' ∈ Ioc 0 s, s' ∉ spectrum ℝ (block A B) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  let T : H →L[ℝ] H := (b ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ H + s • A
  have hT_coerc : ∀ v : H, (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
    intro v
    change (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • v + s • A v) v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hAv : 0 ≤ inner ℝ (A v) v := hA.2 v
    linarith [mul_nonneg hs.le hAv]
  have hT_bij : Function.Bijective T := coercive_bijective T hd hT_coerc
  have hT_sym : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    change inner ℝ ((b ^ 2 - s ^ 2) • x + s • A x) y =
      inner ℝ x ((b ^ 2 - s ^ 2) • y + s • A y)
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      show inner ℝ (A x) y = inner ℝ x (A y) from hA.1 x y]
  let η : ℝ := (∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) - s
  have hη : 0 < η := sub_pos.mpr htest
  let θ : ℝ := max (1 - s * η / (b ^ 2 - s ^ 2)) 0
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have hθ_lt : θ < 1 := max_lt (by have : 0 < s * η / (b ^ 2 - s ^ 2) := div_pos (mul_pos hs hη) hd; linarith) zero_lt_one
  have hQ_bound : ∀ x ∈ B.ker, ∀ y : H, T y = x → b ^ 2 * inner ℝ y x ≤ θ * ‖x‖ ^ 2 := by
    intro x hx y hy
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y = 0 := hT_bij.1 (hy.trans (map_zero T).symm)
      subst hy0; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : H := ‖x‖⁻¹ • x
      let yu : H := ‖x‖⁻¹ • y
      have hu_ker : u ∈ B.ker := Submodule.smul_mem _ _ hx
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hTyu : T yu = u := by dsimp only [yu, u]; rw [map_smul, hy]
      obtain ⟨μx, hprob, hsupp, htail, hmom⟩ := hspec u hu_ker hu_norm
      have hyu_eq : inner ℝ yu u = ∫ lam, (b ^ 2 - s ^ 2 + s * lam)⁻¹ ∂μx := hmom yu hTyu
      have hbd_deriv : ∀ u0 ∈ Ioc 0 Λ, 0 ≤ profilePhiDeriv b s u0 ∧
          profilePhiDeriv b s u0 ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by
        intro u0 hu0
        have hp := profilePhiDeriv_pos hs hsb hu0.1.le
        refine ⟨hp.le, ?_⟩
        unfold profilePhiDeriv
        have hden_ge : b ^ 2 - s ^ 2 ≤ b ^ 2 - s ^ 2 + s * u0 := by
          linarith [mul_nonneg hs.le hu0.1.le]
        have hsq_ge : (b ^ 2 - s ^ 2) ^ 2 ≤ (b ^ 2 - s ^ 2 + s * u0) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (sq_pos_of_pos (profile_denom_pos hs hsb hu0.1.le)) hd]
        have h1 : b ^ 2 * (b ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2) = b ^ 2 * (b ^ 2 - s ^ 2) ^ 2 := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg b)
      have hmeas_deriv : Measurable (profilePhiDeriv b s) := by
        unfold profilePhiDeriv
        exact measurable_const.div
          ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
      have hInt_ge : ∫ u0 in Ioc 0 Λ, profilePhiDeriv b s u0 * G u0 ≤
          ∫ u0 in Ioc 0 Λ, profilePhiDeriv b s u0 * μx.real (Icc u0 Λ) := by
        have hintG : IntegrableOn (fun u0 => profilePhiDeriv b s u0 * G u0) (Ioc 0 Λ) volume := by
          refine Integrable.of_bound (hmeas_deriv.mul hG_meas).aestronglyMeasurable
            (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u0 hu0
          have hb0 := hbd_deriv u0 hu0
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0.1 (hG_nn u0 hu0))]
          calc
            profilePhiDeriv b s u0 * G u0 ≤ profilePhiDeriv b s u0 * 1 :=
              mul_le_mul_of_nonneg_left (hG_le1 u0 hu0) hb0.1
            _ ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by linarith
        have hintM : IntegrableOn (fun u0 => profilePhiDeriv b s u0 * μx.real (Icc u0 Λ))
            (Ioc 0 Λ) volume := by
          have hanti : Antitone (fun u0 => μx.real (Icc u0 Λ)) := fun a1 a2 h12 =>
            measureReal_mono (fun z hz => ⟨h12.trans hz.1, hz.2⟩)
          refine Integrable.of_bound (hmeas_deriv.mul hanti.measurable).aestronglyMeasurable
            (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u0 hu0
          have hb0 := hbd_deriv u0 hu0
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0.1 measureReal_nonneg)]
          calc
            profilePhiDeriv b s u0 * μx.real (Icc u0 Λ) ≤ profilePhiDeriv b s u0 * 1 :=
              mul_le_mul_of_nonneg_left measureReal_le_one hb0.1
            _ ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by linarith
        refine setIntegral_mono_on hintG hintM measurableSet_Ioc (fun u0 hu0 => ?_)
        exact mul_le_mul_of_nonneg_left (htail u0 hu0) (profilePhiDeriv_pos hs hsb hu0.1.le).le
      have hFu_le : profileF μx b s ≤ θ := by
        have hFsub := (profileF_sub_one_eq μx hsupp hs hsb).2
        have hI_ge : s + η ≤ ∫ u0 in Ioc 0 Λ, profilePhiDeriv b s u0 * μx.real (Icc u0 Λ) := by
          dsimp only [η]; linarith
        have hdiv_le : s * (s - ∫ u0 in Ioc 0 Λ, profilePhiDeriv b s u0 * μx.real (Icc u0 Λ)) /
            (b ^ 2 - s ^ 2) ≤ -(s * η / (b ^ 2 - s ^ 2)) := by
          have hnum : s * (s - ∫ u0 in Ioc 0 Λ, profilePhiDeriv b s u0 * μx.real (Icc u0 Λ)) ≤
              -(s * η) := by nlinarith
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hnum hd.le
        have h1 : profileF μx b s ≤ 1 - s * η / (b ^ 2 - s ^ 2) := by linarith
        exact h1.trans (le_max_left _ _)
      have hFu_eq : b ^ 2 * inner ℝ yu u = profileF μx b s := by
        rw [hyu_eq]; unfold profileF
        rw [← integral_const_mul]
        apply integral_congr_ae; filter_upwards with lam; ring
      have hscale : inner ℝ yu u = (‖x‖ ^ 2)⁻¹ * inner ℝ y x := by
        dsimp only [yu, u]
        rw [real_inner_smul_left, real_inner_smul_right]
        field_simp [hxn.ne']
      rw [hscale] at hFu_eq
      have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxn
      have hle1 : b ^ 2 * ((‖x‖ ^ 2)⁻¹ * inner ℝ y x) ≤ θ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle1 hx2.le
      have hsimp : b ^ 2 * ((‖x‖ ^ 2)⁻¹ * inner ℝ y x) * ‖x‖ ^ 2 = b ^ 2 * inner ℝ y x := by
        field_simp [hx2.ne']
      linarith
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let Q : H →L[ℝ] H := B.ker.starProjection
  have hpencil_s : ∃ ε > 0, ∀ v : H, ε * ‖v‖ ^ 2 ≤ inner ℝ (pencilMap A B s v) v := by
    let ε : ℝ := (1 - θ) * (b ^ 2 - s ^ 2)
    have hε : 0 < ε := mul_pos (sub_pos.mpr hθ_lt) hd
    refine ⟨ε, hε, fun v => ?_⟩
    obtain ⟨y, hy⟩ := hT_bij.2 (Q v)
    have hQ_inner : inner ℝ (Q v) v = ‖Q v‖ ^ 2 := by
      have h1 := B.ker.starProjection_inner_eq_zero v (Q v) (B.ker.orthogonalProjectionOnto v).property
      rw [inner_sub_left] at h1
      change inner ℝ v (Q v) - inner ℝ (Q v) (Q v) = 0 at h1
      rw [real_inner_comm (Q v) v, real_inner_self_eq_norm_sq] at h1
      linarith
    have hTvy : inner ℝ (T v) y = ‖Q v‖ ^ 2 := by
      rw [hT_sym v y, hy, real_inner_comm, hQ_inner]
    have hTv_ge : b ^ 2 * ‖Q v‖ ^ 2 ≤ θ * inner ℝ (T v) v := by
      have hTnn : 0 ≤ inner ℝ (T v) v := le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc v)
      have hcs : (inner ℝ (T v) y) ^ 2 ≤ inner ℝ (T v) v * inner ℝ (T y) y := by
        by_cases hy0 : inner ℝ (T y) y = 0
        · have hny : ‖y‖ ^ 2 = 0 := by have hc := hT_coerc y; rw [hy0] at hc; nlinarith [sq_nonneg ‖y‖]
          have hTy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hny)
          simp [hTy0]
        · have hTypos : 0 < inner ℝ (T y) y :=
            lt_of_le_of_ne (le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc y)) (Ne.symm hy0)
          let c : ℝ := inner ℝ (T v) y / inner ℝ (T y) y
          have hnon : 0 ≤ inner ℝ (T (v - c • y)) (v - c • y) :=
            le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc _)
          have hexp : inner ℝ (T (v - c • y)) (v - c • y) =
              inner ℝ (T v) v - 2 * c * inner ℝ (T v) y + c ^ 2 * inner ℝ (T y) y := by
            rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
              real_inner_smul_right, hT_sym y v, real_inner_comm y (T v)]
            ring
          rw [hexp] at hnon
          have hsimp : -2 * c * inner ℝ (T v) y + c ^ 2 * inner ℝ (T y) y =
              -((inner ℝ (T v) y) ^ 2 / inner ℝ (T y) y) := by
            dsimp only [c]; field_simp [hTypos.ne']; ring
          have hdiv : (inner ℝ (T v) y) ^ 2 / inner ℝ (T y) y ≤ inner ℝ (T v) v := by linarith
          exact (div_le_iff₀ hTypos).mp hdiv
      have hby : b ^ 2 * inner ℝ (T y) y ≤ θ * ‖Q v‖ ^ 2 := by
        rw [hy, real_inner_comm]
        exact hQ_bound (Q v) (B.ker.orthogonalProjectionOnto v).property y hy
      rw [hTvy] at hcs
      by_cases hQv0 : ‖Q v‖ = 0
      · rw [hQv0]; simp; exact mul_nonneg hθ_nn hTnn
      · have hQv2 : 0 < ‖Q v‖ ^ 2 :=
          sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQv0))
        have h1 : b ^ 2 * (‖Q v‖ ^ 2) ^ 2 ≤ inner ℝ (T v) v * (b ^ 2 * inner ℝ (T y) y) := by
          nlinarith [sq_nonneg b]
        have h2 : inner ℝ (T v) v * (b ^ 2 * inner ℝ (T y) y) ≤
            inner ℝ (T v) v * (θ * ‖Q v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hby hTnn
        nlinarith
    have hP_ge : b ^ 2 * (‖v‖ ^ 2 - ‖Q v‖ ^ 2) ≤ inner ℝ (B.adjoint (B v)) v := by
      let z : H := v - Q v
      have hz_orth : z ∈ B.kerᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hBz : B z = B v := by
        dsimp only [z]
        have hBQ : B (Q v) = 0 := (B.ker.orthogonalProjectionOnto v).property
        rw [map_sub, hBQ, sub_zero]
      have hBnorm : b ^ 2 * ‖z‖ ^ 2 ≤ ‖B v‖ ^ 2 := by
        rw [← hBz]
        have h1 := hB z hz_orth
        nlinarith [norm_nonneg (B z), mul_nonneg hb.le (norm_nonneg z)]
      have hpyth : ‖z‖ ^ 2 = ‖v‖ ^ 2 - ‖Q v‖ ^ 2 := by
        have h0 : inner ℝ (Q v) z = 0 := hz_orth (Q v) (B.ker.orthogonalProjectionOnto v).property
        have h0' : inner ℝ z (Q v) = 0 := by rw [real_inner_comm]; exact h0
        have hsplit : v = z + Q v := by dsimp only [z]; abel
        have hnormv : ‖v‖ ^ 2 = ‖z‖ ^ 2 + ‖Q v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (x := v)]
          conv_lhs => rw [hsplit]
          rw [inner_add_left, inner_add_right, inner_add_right, h0, h0',
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          ring
        linarith
      rw [B.adjoint_inner_left, real_inner_self_eq_norm_sq, ← hpyth]
      exact hBnorm
    have hpen_eq : inner ℝ (pencilMap A B s v) v =
        inner ℝ (T v) v - b ^ 2 * ‖v‖ ^ 2 + inner ℝ (B.adjoint (B v)) v := by
      change inner ℝ (s • A v + B.adjoint (B v) - s ^ 2 • v) v =
        inner ℝ ((b ^ 2 - s ^ 2) • v + s • A v) v - b ^ 2 * ‖v‖ ^ 2 + inner ℝ (B.adjoint (B v)) v
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hpen_ge : (1 - θ) * inner ℝ (T v) v ≤ inner ℝ (pencilMap A B s v) v := by linarith
    have h1 : ε * ‖v‖ ^ 2 ≤ (1 - θ) * inner ℝ (T v) v := by
      dsimp only [ε]
      have := mul_le_mul_of_nonneg_left (hT_coerc v) (sub_nonneg.mpr hθ_lt.le)
      linarith
    linarith
  obtain ⟨ε, hε, hpen⟩ := hpencil_s
  intro s' ⟨hs'pos, hs'le⟩
  apply (spectrum_iff_pencil A B hs'pos.ne').mpr
  refine coercive_bijective (pencilMap A B s') (div_pos (mul_pos hs'pos hε) hs) (fun v => ?_)
  have hmon : (s' / s) * inner ℝ (pencilMap A B s v) v ≤ inner ℝ (pencilMap A B s' v) v := by
    have hAv : 0 ≤ inner ℝ (A v) v := hA.2 v
    have hBv : 0 ≤ inner ℝ (B.adjoint (B v)) v := by
      rw [B.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have hp1 : inner ℝ (pencilMap A B s v) v =
        s * inner ℝ (A v) v + inner ℝ (B.adjoint (B v)) v - s ^ 2 * ‖v‖ ^ 2 := by
      change inner ℝ (s • A v + B.adjoint (B v) - s ^ 2 • v) v = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hp2 : inner ℝ (pencilMap A B s' v) v =
        s' * inner ℝ (A v) v + inner ℝ (B.adjoint (B v)) v - s' ^ 2 * ‖v‖ ^ 2 := by
      change inner ℝ (s' • A v + B.adjoint (B v) - s' ^ 2 • v) v = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hp1, hp2]
    have h1 : s' / s * (s * inner ℝ (A v) v) = s' * inner ℝ (A v) v := by field_simp [hs.ne']
    have h2 : s' / s * inner ℝ (B.adjoint (B v)) v ≤ inner ℝ (B.adjoint (B v)) v := by
      have hratio : s' / s ≤ 1 := (div_le_one hs).mpr hs'le
      nlinarith
    have h3 : s' ^ 2 * ‖v‖ ^ 2 ≤ s' / s * (s ^ 2 * ‖v‖ ^ 2) := by
      have hsimp : s' / s * (s ^ 2 * ‖v‖ ^ 2) = s' * s * ‖v‖ ^ 2 := by field_simp [hs.ne']
      rw [hsimp]
      have hss : s' ^ 2 ≤ s' * s := by nlinarith
      exact mul_le_mul_of_nonneg_right hss (sq_nonneg ‖v‖)
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hpen v) (div_nonneg hs'pos.le hs.le)
  have h3 : s' * ε / s * ‖v‖ ^ 2 = s' / s * (ε * ‖v‖ ^ 2) := by ring
  linarith

private theorem multi_lt_edge_of_envelope_lt_one {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hmono : Monotone t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hs : 0 < s) (hsb : s < b) (hF : multiEnvelope b k t κ s < 1) :
    s < multiEdge b k t κ := by
  have ht : ∀ i, 0 ≤ t i := fun i => by rw [← ht0]; exact hmono (Nat.zero_le i)
  classical
  unfold multiEdge
  split_ifs with h
  · obtain ⟨⟨hr0, hrb⟩, hFr⟩ := h.choose_spec
    have hms : multiSlope b k t κ s < 0 := by
      have hid := multiEnvelope_identity ht h0 hend hs.le hsb
      nlinarith
    have hmr : multiSlope b k t κ h.choose = 0 := by
      have hid := multiEnvelope_identity ht h0 hend hr0.le hrb
      have hmul : h.choose * multiSlope b k t κ h.choose = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr0.ne'
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hlt' := multiSlope_strict ht h0 hend hanti hnonneg hr0.le hlt hsb
      linarith
    · rw [heq] at hmr; linarith
  · exact hsb

private theorem setIntegral_Ioc_partition {f : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ m : ℕ, IntegrableOn f (Ioc 0 ((m : ℝ) * Δ)) volume →
      ∫ u in Ioc 0 ((m : ℝ) * Δ), f u =
        ∑ j ∈ Finset.range m, ∫ u in Ioc ((j : ℝ) * Δ) (((j + 1 : ℕ) : ℝ) * Δ), f u := by
  intro m
  induction m with
  | zero =>
    intro _; simp
  | succ m ih =>
    intro hint
    have hm_nn : 0 ≤ (m : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg m) hΔ.le
    have hstep : (m : ℝ) * Δ ≤ ((m + 1 : ℕ) : ℝ) * Δ := by
      push_cast; nlinarith
    have hunion : Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * Δ) =
        Ioc 0 ((m : ℝ) * Δ) ∪ Ioc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ) :=
      (Ioc_union_Ioc_eq_Ioc hm_nn hstep).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) ((m : ℝ) * Δ))
        (Ioc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hint1 : IntegrableOn f (Ioc 0 ((m : ℝ) * Δ)) volume :=
      hint.mono_set (Ioc_subset_Ioc_right hstep)
    have hint2 : IntegrableOn f (Ioc ((m : ℝ) * Δ) (((m + 1 : ℕ) : ℝ) * Δ)) volume :=
      hint.mono_set (Ioc_subset_Ioc_left hm_nn)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      ih hint1, Finset.sum_range_succ]

/-- Unconditional Hilbert-space positive spectral exclusion from ONLY the intrinsic
high-threshold projector profile `G(u) ≤ projectionGap(N_0, powerThresholdSpace A u)^2`
(Theorem 4.6 exclusion without any external spectral-measure hypothesis `hspec`). -/
theorem profile_intrinsic_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) (x₀ : B.ker) (hx₀ : ‖x₀‖ = 1)
    {b Λ s : ℝ} (hb : 0 < b) (hΛ : 0 < Λ) (hs : 0 < s) (hsb : s < b)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    {G : ℝ → ℝ} (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ))
    (hproj : ∀ u ∈ Ioc 0 Λ,
      letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hA u
      G u ≤ (projectionGap B.ker (powerThresholdSpace A u)) ^ 2)
    (htest : s < ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) :
    ∀ s' ∈ Ioc 0 s, s' ∉ spectrum ℝ (block A B) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  let η : ℝ := (∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) - s
  have hη : 0 < η := sub_pos.mpr htest
  obtain ⟨n, hn⟩ := exists_nat_gt (Λ * b ^ 2 / (η * (b ^ 2 - s ^ 2)))
  let k : ℕ := n + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  let Δ : ℝ := Λ / (k : ℝ)
  have hΔ : 0 < Δ := div_pos hΛ hkpos
  have hΔ_small : (b ^ 2 / (b ^ 2 - s ^ 2)) * Δ < η := by
    have hkgt : Λ * b ^ 2 / (η * (b ^ 2 - s ^ 2)) < (k : ℝ) := by
      have : (n : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
      linarith
    have hmul := (div_lt_iff₀ (mul_pos hη hd)).mp hkgt
    have hrew : (b ^ 2 / (b ^ 2 - s ^ 2)) * Δ = Λ * b ^ 2 / ((k : ℝ) * (b ^ 2 - s ^ 2)) := by
      dsimp only [Δ]; field_simp [hd.ne', hkpos.ne']
    rw [hrew, div_lt_iff₀ (mul_pos hkpos hd)]
    linarith
  let t : ℕ → ℝ := fun j => (j : ℝ) * Δ
  have ht0 : t 0 = 0 := by simp [t]
  have htk : t k = Λ := by dsimp only [t, Δ]; field_simp [hkpos.ne']
  have hmono : Monotone t := fun i j hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hΔ.le
  have hp : ∀ i : ℕ, 0 < t (i + 1) := fun i => mul_pos (by positivity) hΔ
  have ht_mem : ∀ j : ℕ, 1 ≤ j → j ≤ k → t j ∈ Ioc 0 Λ := by
    intro j hj1 hjk
    refine ⟨mul_pos (by positivity) hΔ, ?_⟩
    rw [← htk]
    exact hmono hjk
  let κ : ℕ → ℝ := fun j => if j = 0 then 1 else if j ≤ k then Real.sqrt (G (t j)) else 0
  have hκ0 : κ 0 = 1 := by simp [κ]
  have hκend : κ (k + 1) = 0 := by
    dsimp only [κ]
    have h2 : ¬ k + 1 ≤ k := by omega
    simp [h2]
  have hκ_nn : ∀ j, 0 ≤ κ j := by
    intro j; dsimp only [κ]
    split_ifs <;> positivity
  have hκ_anti : Antitone κ := by
    intro i j hij
    dsimp only [κ]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      split_ifs with hj0 hjk
      · exact le_rfl
      · have hle1 : G (t j) ≤ 1 := (hG_range (t j) (ht_mem j (Nat.pos_of_ne_zero hj0) hjk)).2
        calc Real.sqrt (G (t j)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
          _ = 1 := Real.sqrt_one
      · exact zero_le_one
    · have hj0 : j ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      by_cases hjk : j ≤ k
      · have hik : i ≤ k := hij.trans hjk
        simp only [hik, hjk, ↓reduceIte]
        exact Real.sqrt_le_sqrt (hG_anti (ht_mem i (Nat.pos_of_ne_zero hi0) hik)
          (ht_mem j (Nat.pos_of_ne_zero hj0) hjk) (hmono hij))
      · simp only [hjk, ↓reduceIte]
        split_ifs <;> positivity
  have hκ_sq : ∀ j, 1 ≤ j → j ≤ k → κ j ^ 2 = G (t j) := by
    intro j hj1 hjk
    dsimp only [κ]
    simp only [Nat.ne_of_gt hj1, hjk, ↓reduceIte]
    exact Real.sq_sqrt (hG_range (t j) (ht_mem j hj1 hjk)).1
  -- Bound derivative and integrability on (0, Λ]
  have hderiv_bd : ∀ u, 0 ≤ u → 0 ≤ profilePhiDeriv b s u ∧
      profilePhiDeriv b s u ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by
    intro u hu
    refine ⟨(profilePhiDeriv_pos hs hsb hu).le, ?_⟩
    unfold profilePhiDeriv
    have hden_ge : b ^ 2 - s ^ 2 ≤ b ^ 2 - s ^ 2 + s * u := by linarith [mul_nonneg hs.le hu]
    have hsq_ge : (b ^ 2 - s ^ 2) ^ 2 ≤ (b ^ 2 - s ^ 2 + s * u) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos (profile_denom_pos hs hsb hu)) hd]
    have h1 : b ^ 2 * (b ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2) = b ^ 2 * (b ^ 2 - s ^ 2) ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg b)
  have hmeas_deriv : Measurable (profilePhiDeriv b s) := by
    unfold profilePhiDeriv
    exact measurable_const.div
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
  have hG_aemeas : AEStronglyMeasurable G (volume.restrict (Ioc 0 Λ)) := by
    have hm : Measurable (profileExt Λ G) := (profileExt_antitone hG_range hG_anti).measurable
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [profileExt, not_le.mpr hu.1, hu.2]
  have hint_full : IntegrableOn (fun u => profilePhiDeriv b s u * G u) (Ioc 0 Λ) volume := by
    refine Integrable.of_bound (hmeas_deriv.aestronglyMeasurable.mul hG_aemeas)
      (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hb0 := hderiv_bd u hu.1.le
    have hGr := hG_range u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0.1 hGr.1)]
    calc
      profilePhiDeriv b s u * G u ≤ profilePhiDeriv b s u * 1 :=
        mul_le_mul_of_nonneg_left hGr.2 hb0.1
      _ ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by linarith
  have hphi_int : ∀ j < k,
      ∫ u in Ioc (t j) (t (j + 1)), profilePhiDeriv b s u =
        profilePhi b s (t (j + 1)) - profilePhi b s (t j) := by
    intro j _
    have htj_nn : 0 ≤ t j := mul_nonneg (Nat.cast_nonneg j) hΔ.le
    have htj1_nn : 0 ≤ t (j + 1) := mul_nonneg (Nat.cast_nonneg (j + 1)) hΔ.le
    have hle : t j ≤ t (j + 1) := hmono (Nat.le_succ j)
    have hcont : ContinuousOn (profilePhiDeriv b s) (Icc 0 (t (j + 1))) := by
      intro u hu
      have hden : (b ^ 2 - s ^ 2 + s * u) ^ 2 ≠ 0 :=
        (sq_pos_of_pos (profile_denom_pos hs hsb hu.1)).ne'
      exact (continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) hden).continuousWithinAt
    have hint1 : IntervalIntegrable (profilePhiDeriv b s) volume 0 (t j) :=
      (hcont.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc htj_nn
    have hint2 : IntervalIntegrable (profilePhiDeriv b s) volume (t j) (t (j + 1)) :=
      (hcont.mono (Icc_subset_Icc_left htj_nn)).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_of_le hle]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [← profilePhi_eq_intervalIntegral hs hsb htj_nn,
      ← profilePhi_eq_intervalIntegral hs hsb htj1_nn] at hadd
    linarith
  have hphi_diff_le : ∀ j < k,
      profilePhi b s (t (j + 1)) - profilePhi b s (t j) ≤ (b ^ 2 / (b ^ 2 - s ^ 2)) * Δ := by
    intro j hj
    rw [← hphi_int j hj]
    have hle : t j ≤ t (j + 1) := hmono (Nat.le_succ j)
    have hsub : Ioc (t j) (t (j + 1)) ⊆ Ioc 0 Λ :=
      Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg j) hΔ.le) (ht_mem (j + 1) (Nat.succ_pos j) hj).2
    have hint_d : IntegrableOn (profilePhiDeriv b s) (Ioc (t j) (t (j + 1))) volume := by
      refine Integrable.of_bound hmeas_deriv.aestronglyMeasurable (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h0 : 0 ≤ u := le_trans (mul_nonneg (Nat.cast_nonneg j) hΔ.le) hu.1.le
      have hb0 := hderiv_bd u h0
      rw [Real.norm_eq_abs, abs_of_nonneg hb0.1]; exact hb0.2
    have hmono_int := setIntegral_mono_on hint_d
      (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc (fun u hu =>
        (hderiv_bd u (le_trans (mul_nonneg (Nat.cast_nonneg j) hΔ.le) hu.1.le)).2)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at hmono_int
    have hdiff : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
    rw [hdiff, mul_comm] at hmono_int
    exact hmono_int
  let Gtop : ℕ → ℝ := fun j => if j = 0 then 1 else G (t j)
  have hpiece : ∀ j < k,
      ∫ u in Ioc (t j) (t (j + 1)), profilePhiDeriv b s u * G u ≤
        κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) +
        (Gtop j - G (t (j + 1))) * ((b ^ 2 / (b ^ 2 - s ^ 2)) * Δ) := by
    intro j hj
    have hsub : Ioc (t j) (t (j + 1)) ⊆ Ioc 0 Λ :=
      Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg j) hΔ.le) (ht_mem (j + 1) (Nat.succ_pos j) hj).2
    have hint_lhs : IntegrableOn (fun u => profilePhiDeriv b s u * G u)
        (Ioc (t j) (t (j + 1))) volume := hint_full.mono_set hsub
    have hint_d : IntegrableOn (profilePhiDeriv b s) (Ioc (t j) (t (j + 1))) volume := by
      refine Integrable.of_bound hmeas_deriv.aestronglyMeasurable (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hb0 := hderiv_bd u (le_trans (mul_nonneg (Nat.cast_nonneg j) hΔ.le) hu.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg hb0.1]; exact hb0.2
    have hint_rhs : IntegrableOn (fun u => Gtop j * profilePhiDeriv b s u)
        (Ioc (t j) (t (j + 1))) volume := hint_d.const_mul (Gtop j)
    have h1 : ∫ u in Ioc (t j) (t (j + 1)), profilePhiDeriv b s u * G u ≤
        ∫ u in Ioc (t j) (t (j + 1)), Gtop j * profilePhiDeriv b s u := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc (fun u hu => ?_)
      have hGu : G u ≤ Gtop j := by
        dsimp only [Gtop]
        split_ifs with hj0
        · exact (hG_range u (hsub hu)).2
        · exact hG_anti (ht_mem j (Nat.pos_of_ne_zero hj0) (by omega)) (hsub hu) hu.1.le
      have hdp := (profilePhiDeriv_pos hs hsb (hsub hu).1.le).le
      rw [mul_comm (Gtop j)]
      exact mul_le_mul_of_nonneg_left hGu hdp
    rw [integral_const_mul, hphi_int j hj] at h1
    have hgap_nn : 0 ≤ Gtop j - G (t (j + 1)) := by
      dsimp only [Gtop]
      split_ifs with hj0
      · linarith [(hG_range (t (j + 1)) (ht_mem (j + 1) (Nat.succ_pos j) hj)).2]
      · have := hG_anti (ht_mem j (Nat.pos_of_ne_zero hj0) (by omega))
          (ht_mem (j + 1) (Nat.succ_pos j) hj) (hmono (Nat.le_succ j))
        linarith
    have hdiff_le := hphi_diff_le j hj
    have hksq := hκ_sq (j + 1) (Nat.succ_pos j) hj
    rw [hksq]
    have h2 : (Gtop j - G (t (j + 1))) * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) ≤
        (Gtop j - G (t (j + 1))) * ((b ^ 2 / (b ^ 2 - s ^ 2)) * Δ) :=
      mul_le_mul_of_nonneg_left hdiff_le hgap_nn
    linarith
  have htel_G : ∑ j ∈ Finset.range k, (Gtop j - G (t (j + 1))) = 1 - G (t k) := by
    have hrec : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.range m, (Gtop j - G (t (j + 1))) = 1 - G (t m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp [Gtop]
        | succ m' =>
          rw [Finset.sum_range_succ, ih (Nat.succ_pos m')]
          have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
          simp only [Gtop, hne, ↓reduceIte]
          ring
    exact hrec k hk
  have hstep_gt : s < ∑ j ∈ Finset.range k,
      κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) := by
    have hint_k : IntegrableOn (fun u => profilePhiDeriv b s u * G u) (Ioc 0 ((k : ℝ) * Δ)) volume := by
      have hkt : (k : ℝ) * Δ = Λ := htk
      rw [hkt]; exact hint_full
    have hpart := setIntegral_Ioc_partition hΔ k hint_k
    have hkt : (k : ℝ) * Δ = Λ := htk
    rw [hkt] at hpart
    have hsum_le : ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u ≤
        (∑ j ∈ Finset.range k, κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) +
        (1 - G (t k)) * ((b ^ 2 / (b ^ 2 - s ^ 2)) * Δ) := by
      rw [hpart, ← htel_G, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j hj => hpiece j (Finset.mem_range.mp hj))
    have hGk_nn : 0 ≤ G (t k) := (hG_range (t k) (ht_mem k hk le_rfl)).1
    have htail_le : (1 - G (t k)) * ((b ^ 2 / (b ^ 2 - s ^ 2)) * Δ) ≤
        (b ^ 2 / (b ^ 2 - s ^ 2)) * Δ := by
      have hpos : 0 ≤ (b ^ 2 / (b ^ 2 - s ^ 2)) * Δ := by positivity
      nlinarith
    dsimp only [η] at hΔ_small
    linarith
  have hk1_pos : 0 < κ 1 := by
    by_contra hle
    push Not at hle
    have hk1_zero : κ 1 = 0 := le_antisymm hle (hκ_nn 1)
    have hall0 : ∀ j ∈ Finset.range k, κ (j + 1) = 0 := fun j _ =>
      le_antisymm ((hκ_anti (Nat.succ_le_succ (Nat.zero_le j))).trans hk1_zero.le) (hκ_nn (j + 1))
    have hsum0 : ∑ j ∈ Finset.range k,
        κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hall0 j hj]; ring
    linarith
  have hF_lt : multiEnvelope b k t κ s < 1 := by
    have hsub := profile_multiEnvelope_sub_one hs hsb k t κ
      (fun j => mul_nonneg (Nat.cast_nonneg j) hΔ.le) hκ0 hκend
    rw [← profile_step_sum_by_parts b s k t κ ht0 hκend] at hsub
    have hneg : s * (s - ∑ j ∈ Finset.range k,
        κ (j + 1) ^ 2 * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) / (b ^ 2 - s ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (sub_neg.mpr hstep_gt)) hd
    linarith
  have hs_lt_edge : s < multiEdge b k t κ :=
    multi_lt_edge_of_envelope_lt_one hmono ht0 hκ0 hκend hκ_anti hκ_nn hs hsb hF_lt
  have hgap : ∀ i < k,
      letI : CompleteSpace (powerThresholdSpace A (t (i + 1))) :=
        powerThreshold_complete A hA (t (i + 1))
      κ (i + 1) ≤ projectionGap B.ker (powerThresholdSpace A (t (i + 1))) := by
    intro i hi
    let : CompleteSpace (powerThresholdSpace A (t (i + 1))) :=
      powerThreshold_complete A hA (t (i + 1))
    have hpr := hproj (t (i + 1)) (ht_mem (i + 1) (Nat.succ_pos i) hi)
    have hsq := hκ_sq (i + 1) (Nat.succ_pos i) hi
    have hgnn : 0 ≤ projectionGap B.ker (powerThresholdSpace A (t (i + 1))) :=
      (gap_properties B.ker (powerThresholdSpace A (t (i + 1))) x₀ hx₀).1
    rw [← hsq] at hpr
    exact le_of_sq_le_sq hpr hgnn
  intro s' ⟨hs'pos, hs'le⟩
  exact multi_threshold_exclusion A B hA x₀ hx₀ hb hk hmono ht0 hp hκ0 hκend hκ_anti hκ_nn hk1_pos
    hgap hB hs'pos (lt_of_le_of_lt hs'le hs_lt_edge)

/-- Direct Theorem 4.6 intrinsic exclusion up to `profileEdge (profileMeasure ...) b`:
for any left-continuous survival profile `G` with positive mass on `(0, Λ]`, intrinsic
`powerThresholdSpace` bounds `G u ≤ projectionGap(B.ker, powerThresholdSpace A u)^2`
unconditionally exclude `(0, profileEdge μ b)` from `spectrum ℝ (block A B)`. -/
theorem profile_intrinsic_exclusion_edge (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) (x₀ : B.ker) (hx₀ : ‖x₀‖ = 1)
    {b Λ : ℝ} (hb : 0 < b) (hΛ : 0 < Λ)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    {G : ℝ → ℝ} (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ))
    (hG_left : ∀ u ∈ Ioc 0 Λ, ContinuousWithinAt G (Iic u) u)
    (hG_pos : ∃ u₀ ∈ Ioc 0 Λ, 0 < G u₀)
    (hproj : ∀ u ∈ Ioc 0 Λ,
      letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hA u
      G u ≤ (projectionGap B.ker (powerThresholdSpace A u)) ^ 2) :
    ∀ s ∈ Ioo 0 (profileEdge (profileMeasure hG_range hG_anti) b),
      s ∉ spectrum ℝ (block A B) := by
  let μ := profileMeasure hG_range hG_anti
  obtain ⟨hprob, hsupp, htail⟩ := profileMeasure_spec hΛ hG_range hG_anti hG_left
  have hpos_mass : 0 < μ.real (Ioc 0 Λ) := by
    obtain ⟨u₀, hu₀, hGu₀⟩ := hG_pos
    have hsub : Icc u₀ Λ ⊆ Ioc 0 Λ := fun x hx => ⟨hu₀.1.trans_le hx.1, hx.2⟩
    calc
      (0 : ℝ) < G u₀ := hGu₀
      _ = μ.real (Icc u₀ Λ) := (htail u₀ hu₀).symm
      _ ≤ μ.real (Ioc 0 Λ) := measureReal_mono hsub
  have hedge := profileEdge_spec μ hsupp hb hpos_mass
  intro s ⟨hs0, hslt⟩
  have hsb : s < b := lt_of_lt_of_le hslt hedge.2.1
  have hFs : profileF μ b s < 1 := hedge.2.2.2 s hs0 hslt
  have hsub := (profileF_sub_one_eq μ hsupp hs0 hsb).2
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have htest_mu : s < ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ) := by
    have hneg : s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) /
        (b ^ 2 - s ^ 2) < 0 := by linarith
    have hnum : s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) < 0 :=
      ((div_neg_iff.mp hneg).resolve_left (fun h => by linarith)).1
    nlinarith
  have hcongr : ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ) =
      ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u :=
    setIntegral_congr_fun measurableSet_Ioc (fun u hu => by rw [htail u hu])
  rw [hcongr] at htest_mu
  exact profile_intrinsic_exclusion A B hA x₀ hx₀ hb hΛ hs0 hsb hB hG_range hG_anti hproj htest_mu
    s ⟨hs0, le_rfl⟩

end ProfileExclusion

/-! ### Non-step uniform-profile example (`eq:F-uniform` after Theorem 4.6)

For `G(u) = 1 - u / Λ` on `(0, Λ]`, the extremal probability measure is the uniform
distribution `μ = Λ⁻¹ · volume|_{[0, Λ]}` (zero atoms anywhere), for which
`F_μ(s) = (b^2 / (s Λ)) log(1 + s Λ / (b^2 - s^2))` on `(0, b)`, yielding a unique
interior root `ℓ ∈ (0, b)` for every `b, Λ > 0`. At `Λ = b = 1`, we verify
`0.4616 < ℓ < 0.4617` and `p_{t, t - t^2/2}(√2 - 1) ≤ 0` for all `t`, so `ℓ` strictly
exceeds every spectral-cap cubic (`≤ √2 - 1 ≈ 0.4142`). -/

/-- Uniform probability measure `Λ⁻¹ · volume|_{[0, Λ]}` corresponding to `γ(u) = 1 - u / Λ`. -/
noncomputable def uniformMeasure (Λ : ℝ) : Measure ℝ :=
  ENNReal.ofReal Λ⁻¹ • volume.restrict (Icc 0 Λ)

theorem uniformMeasure_isProbability {Λ : ℝ} (hΛ : 0 < Λ) :
    IsProbabilityMeasure (uniformMeasure Λ) := by
  constructor
  simp only [uniformMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΛ.le),
    inv_mul_cancel₀ hΛ.ne', ENNReal.ofReal_one]

theorem uniformMeasure_supp {Λ : ℝ} : uniformMeasure Λ (Icc 0 Λ)ᶜ = 0 := by
  simp [uniformMeasure]

theorem uniformMeasure_tail {Λ u : ℝ} (hΛ : 0 < Λ) (hu : u ∈ Ioc 0 Λ) :
    (uniformMeasure Λ).real (Icc u Λ) = 1 - u / Λ := by
  have hsub : Icc u Λ ∩ Icc 0 Λ = Icc u Λ := inter_eq_left.mpr (fun x hx => ⟨hu.1.le.trans hx.1, hx.2⟩)
  rw [Measure.real, uniformMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, hsub, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hΛ.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
  field_simp [hΛ.ne']

/-- Exact closed-form resolvent integral for the uniform profile `γ(u) = 1 - u / Λ` (`eq:F-uniform`). -/
theorem profileF_uniform {Λ b s : ℝ} (hΛ : 0 < Λ) (hs : 0 < s) (hsb : s < b) :
    profileF (uniformMeasure Λ) b s =
      b ^ 2 / (s * Λ) * Real.log (1 + s * Λ / (b ^ 2 - s ^ 2)) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hdL : 0 < b ^ 2 - s ^ 2 + s * Λ := by nlinarith [mul_pos hs hΛ]
  unfold profileF uniformMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hΛ.le), smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hΛ.le]
  have hderiv : ∀ x ∈ uIcc 0 Λ,
      HasDerivAt (fun t => (b ^ 2 / s) * Real.log (b ^ 2 - s ^ 2 + s * t))
        (b ^ 2 / (b ^ 2 - s ^ 2 + s * x)) x := by
    intro x hx
    rw [uIcc_of_le hΛ.le] at hx
    have hpos : 0 < b ^ 2 - s ^ 2 + s * x := profile_denom_pos hs hsb hx.1
    have hlin : HasDerivAt (fun t => b ^ 2 - s ^ 2 + s * t) s x := by
      have h1 := (hasDerivAt_id x).const_mul s
      simpa using h1.const_add (b ^ 2 - s ^ 2)
    have hlog : HasDerivAt (fun t => Real.log (b ^ 2 - s ^ 2 + s * t))
        (s / (b ^ 2 - s ^ 2 + s * x)) x :=
      hlin.log hpos.ne'
    have hmul := hlog.const_mul (b ^ 2 / s)
    have hval : b ^ 2 / s * (s / (b ^ 2 - s ^ 2 + s * x)) = b ^ 2 / (b ^ 2 - s ^ 2 + s * x) := by
      field_simp [hs.ne', hpos.ne']
    rwa [hval] at hmul
  have hint : IntervalIntegrable (fun x => b ^ 2 / (b ^ 2 - s ^ 2 + s * x)) volume 0 Λ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hΛ.le]
    intro x hx
    have hpos : 0 < b ^ 2 - s ^ 2 + s * x := profile_denom_pos hs hsb hx.1
    exact (continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub : b ^ 2 / s * Real.log (b ^ 2 - s ^ 2 + s * Λ) - b ^ 2 / s * Real.log (b ^ 2 - s ^ 2 + s * 0) =
      b ^ 2 / s * Real.log (1 + s * Λ / (b ^ 2 - s ^ 2)) := by
    rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div hdL.ne' hd.ne']
    congr 2
    field_simp [hd.ne']
  rw [hsub]
  field_simp [hs.ne', hΛ.ne']

/-- For every `b, Λ > 0`, the atom-free uniform measure still admits a unique interior eigenvalue
`ℓ ∈ (0, b)` solving `F_μ(ℓ) = 1`. -/
theorem profileEdge_uniform_interior {Λ b : ℝ} (hΛ : 0 < Λ) (hb : 0 < b) :
    0 < profileEdge (uniformMeasure Λ) b ∧ profileEdge (uniformMeasure Λ) b < b ∧
    profileF (uniformMeasure Λ) b (profileEdge (uniformMeasure Λ) b) = 1 := by
  have : IsProbabilityMeasure (uniformMeasure Λ) := uniformMeasure_isProbability hΛ
  have hpos_mass : 0 < (uniformMeasure Λ).real (Ioc 0 Λ) := by
    rw [Measure.real, uniformMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Icc_self, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hΛ.le),
      ENNReal.toReal_ofReal hΛ.le, inv_mul_cancel₀ hΛ.ne']
    norm_num
  have hspec := profileEdge_spec (uniformMeasure Λ) uniformMeasure_supp hb hpos_mass
  have hlt : profileEdge (uniformMeasure Λ) b < b := by
    rcases lt_or_eq_of_le hspec.2.1 with h | heq
    · exact h
    · exfalso
      let ε : ℝ := min (b ^ 2 / 2) ((b / 2) * Λ / Real.exp (Λ / b))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_le1 : ε ≤ b ^ 2 / 2 := min_le_left _ _
      have hε_le2 : ε ≤ (b / 2) * Λ / Real.exp (Λ / b) := min_le_right _ _
      let s : ℝ := Real.sqrt (b ^ 2 - ε)
      have hbsq : b ^ 2 / 2 ≤ b ^ 2 - ε := by linarith
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hb])
      have hs_sq : s ^ 2 = b ^ 2 - ε := Real.sq_sqrt (by linarith [sq_pos_of_pos hb])
      have hsb : s < b := by nlinarith [hs_pos, hb, hs_sq, hε_pos]
      have hs_half : b / 2 ≤ s := by
        have h1 : (b / 2) ^ 2 ≤ s ^ 2 := by nlinarith [sq_pos_of_pos hb, hbsq, hs_sq]
        nlinarith [hs_pos, hb]
      have harg : Real.exp (Λ / b) < 1 + s * Λ / (b ^ 2 - s ^ 2) := by
        have hden : b ^ 2 - s ^ 2 = ε := by linarith [hs_sq]
        rw [hden]
        have h1 : Real.exp (Λ / b) ≤ (b / 2) * Λ / ε := by
          rw [le_div_iff₀ hε_pos]
          have h2 := (le_div_iff₀ (Real.exp_pos (Λ / b))).mp hε_le2
          linarith
        have h2 : (b / 2) * Λ / ε ≤ s * Λ / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_half hΛ.le) hε_pos.le
        linarith
      have hlog : Λ / b < Real.log (1 + s * Λ / (b ^ 2 - s ^ 2)) := by
        calc
          Λ / b = Real.log (Real.exp (Λ / b)) := (Real.log_exp (Λ / b)).symm
          _ < Real.log (1 + s * Λ / (b ^ 2 - s ^ 2)) := Real.log_lt_log (Real.exp_pos _) harg
      have hcoef : b / Λ < b ^ 2 / (s * Λ) := by
        rw [div_lt_div_iff₀ hΛ (mul_pos hs_pos hΛ)]
        nlinarith [mul_pos hb hΛ, hsb]
      have hF_gt : 1 < profileF (uniformMeasure Λ) b s := by
        rw [profileF_uniform hΛ hs_pos hsb]
        have h1 : (b / Λ) * (Λ / b) = 1 := by field_simp [hb.ne', hΛ.ne']
        have h2 : (b / Λ) * (Λ / b) < b ^ 2 / (s * Λ) * Real.log (1 + s * Λ / (b ^ 2 - s ^ 2)) := by
          nlinarith [div_pos hb hΛ, div_pos hΛ hb, hcoef, hlog]
        linarith
      have hF_lt : profileF (uniformMeasure Λ) b s < 1 := by
        have hs_edge : s < profileEdge (uniformMeasure Λ) b := heq.symm ▸ hsb
        exact hspec.2.2.2 s hs_pos hs_edge
      linarith
  exact ⟨hspec.1, hlt, hspec.2.2.1 hlt⟩

/-- For the uniform unit profile (`Λ = b = 1`), every spectral cap cubic (`α_t = t - t^2/2`)
satisfies `p_{t, α_t}(√2 - 1) ≤ 0` (with equality at `t = 2(√2 - 1)`), while
`0.4616 < profileEdge (uniformMeasure 1) 1 < 0.4617` strictly exceeds `√2 - 1 ≈ 0.4142`. -/
theorem uniform_unit_cap_and_root_bracket :
    (∀ t : ℝ, (Real.sqrt 2 - 1) ^ 3 - t * (Real.sqrt 2 - 1) ^ 2 - (Real.sqrt 2 - 1) +
        (t - t ^ 2 / 2) = -((t - 2 * (Real.sqrt 2 - 1)) ^ 2 / 2)) ∧
    Real.sqrt 2 - 1 < (4616 : ℝ) / 10000 ∧
    (4616 : ℝ) / 10000 < profileEdge (uniformMeasure 1) 1 ∧
    profileEdge (uniformMeasure 1) 1 < (4617 : ℝ) / 10000 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcap : ∀ t : ℝ, (Real.sqrt 2 - 1) ^ 3 - t * (Real.sqrt 2 - 1) ^ 2 - (Real.sqrt 2 - 1) +
      (t - t ^ 2 / 2) = -((t - 2 * (Real.sqrt 2 - 1)) ^ 2 / 2) := by
    intro t
    linear_combination (Real.sqrt 2 - 1 - t) * hsq2
  have hrt : Real.sqrt 2 - 1 < (4616 : ℝ) / 10000 := by
    have h1 : (Real.sqrt 2) ^ 2 < ((14616 : ℝ) / 10000) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hint := profileEdge_uniform_interior (Λ := 1) (b := 1) zero_lt_one zero_lt_one
  have : IsProbabilityMeasure (uniformMeasure 1) := uniformMeasure_isProbability zero_lt_one
  have hval_e : profileSlope (uniformMeasure 1) 1 (profileEdge (uniformMeasure 1) 1) = 0 := by
    have hrel := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp hint.1 hint.2.1).1
    rw [hint.2.2, sub_self] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left hint.1.ne'
  have hlow : (4616 : ℝ) / 10000 < profileEdge (uniformMeasure 1) 1 := by
    let s1 : ℝ := (577 : ℝ) / 1250
    have hs1_eq : (4616 : ℝ) / 10000 = s1 := by norm_num [s1]
    rw [hs1_eq]
    have hs1 : 0 < s1 := by norm_num [s1]
    have hs1b : s1 < 1 := by norm_num [s1]
    have hsum := Real.sum_le_exp_of_nonneg hs1.le 6
    have hexp_eq : (∑ i ∈ Finset.range 6, s1 ^ i / (i.factorial : ℝ)) =
        1 + s1 + s1 ^ 2 / 2 + s1 ^ 3 / 6 + s1 ^ 4 / 24 + s1 ^ 5 / 120 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hexp_gt : 1 + s1 * 1 / (1 ^ 2 - s1 ^ 2) < Real.exp s1 := by
      have hnum : 1 + s1 * 1 / (1 ^ 2 - s1 ^ 2) <
          1 + s1 + s1 ^ 2 / 2 + s1 ^ 3 / 6 + s1 ^ 4 / 24 + s1 ^ 5 / 120 := by
        norm_num [s1]
      linarith [hexp_eq ▸ hsum]
    have hlog_lt : Real.log (1 + s1 * 1 / (1 ^ 2 - s1 ^ 2)) < s1 := by
      calc
        Real.log (1 + s1 * 1 / (1 ^ 2 - s1 ^ 2)) < Real.log (Real.exp s1) :=
          Real.log_lt_log (by norm_num [s1]) hexp_gt
        _ = s1 := Real.log_exp s1
    have hF1 : profileF (uniformMeasure 1) 1 s1 < 1 := by
      rw [profileF_uniform zero_lt_one hs1 hs1b]
      have h1 : (1 : ℝ) ^ 2 / (s1 * 1) * Real.log (1 + s1 * 1 / (1 ^ 2 - s1 ^ 2)) <
          (1 : ℝ) ^ 2 / (s1 * 1) * s1 :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
      have h2 : (1 : ℝ) ^ 2 / (s1 * 1) * s1 = 1 := by field_simp [hs1.ne']
      linarith
    have hval1 : profileSlope (uniformMeasure 1) 1 s1 < 0 := by
      have hrel := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp hs1 hs1b).1
      nlinarith [hs1, hF1, hrel]
    by_contra hle
    push Not at hle
    have hslope_le : profileSlope (uniformMeasure 1) 1 (profileEdge (uniformMeasure 1) 1) ≤
        profileSlope (uniformMeasure 1) 1 s1 :=
      (profileSlope_strictMono (uniformMeasure 1) uniformMeasure_supp zero_lt_one).monotoneOn
        ⟨hint.1.le, hint.2.1⟩ ⟨hs1.le, hs1b⟩ hle
    linarith
  have hhi : profileEdge (uniformMeasure 1) 1 < (4617 : ℝ) / 10000 := by
    let s2 : ℝ := (4617 : ℝ) / 10000
    have hs2 : 0 < s2 := by norm_num [s2]
    have hs2b : s2 < 1 := by norm_num [s2]
    have hbnd := Real.exp_bound' hs2.le (by norm_num [s2] : s2 ≤ 1) (n := 7) (by norm_num)
    have hexp_eq : (∑ m ∈ Finset.range 7, s2 ^ m / (m.factorial : ℝ)) +
          s2 ^ 7 * ((7 : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * (7 : ℝ)) =
        1 + s2 + s2 ^ 2 / 2 + s2 ^ 3 / 6 + s2 ^ 4 / 24 + s2 ^ 5 / 120 +
          s2 ^ 6 / 720 + s2 ^ 7 * 8 / 35280 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hexp_lt : Real.exp s2 < 1 + s2 * 1 / (1 ^ 2 - s2 ^ 2) := by
      have hnum : 1 + s2 + s2 ^ 2 / 2 + s2 ^ 3 / 6 + s2 ^ 4 / 24 + s2 ^ 5 / 120 +
          s2 ^ 6 / 720 + s2 ^ 7 * 8 / 35280 < 1 + s2 * 1 / (1 ^ 2 - s2 ^ 2) := by
        norm_num [s2]
      linarith [hexp_eq ▸ hbnd]
    have hlog_gt : s2 < Real.log (1 + s2 * 1 / (1 ^ 2 - s2 ^ 2)) := by
      calc
        s2 = Real.log (Real.exp s2) := (Real.log_exp s2).symm
        _ < Real.log (1 + s2 * 1 / (1 ^ 2 - s2 ^ 2)) := Real.log_lt_log (Real.exp_pos s2) hexp_lt
    have hF2 : 1 < profileF (uniformMeasure 1) 1 s2 := by
      rw [profileF_uniform zero_lt_one hs2 hs2b]
      have h1 : (1 : ℝ) ^ 2 / (s2 * 1) * s2 <
          (1 : ℝ) ^ 2 / (s2 * 1) * Real.log (1 + s2 * 1 / (1 ^ 2 - s2 ^ 2)) :=
        mul_lt_mul_of_pos_left hlog_gt (by positivity)
      have h2 : (1 : ℝ) ^ 2 / (s2 * 1) * s2 = 1 := by field_simp [hs2.ne']
      linarith
    have hval2 : 0 < profileSlope (uniformMeasure 1) 1 s2 := by
      have hrel := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp hs2 hs2b).1
      nlinarith [hs2, hF2, hrel]
    by_contra hle
    push Not at hle
    have hslope_le : profileSlope (uniformMeasure 1) 1 s2 ≤
        profileSlope (uniformMeasure 1) 1 (profileEdge (uniformMeasure 1) 1) :=
      (profileSlope_strictMono (uniformMeasure 1) uniformMeasure_supp zero_lt_one).monotoneOn
        ⟨hs2.le, hs2b⟩ ⟨hint.1.le, hint.2.1⟩ hle
    linarith
  exact ⟨hcap, hrt, hlow, hhi⟩

end Saddle
