import Saddle.ProfileSharpness
import Saddle.HilbertCap

/-!
# The exact cap curve and upper-tail data of one full Hilbert-space realization

The scalar direct sums, their elementary norm and adjoint calculations and the two
eigenvector branches below are adapted from the author's `Saddle/ProfileSharpness.lean`.
All auxiliary maps are kept separate from the original private definitions.
The new results identify the two intrinsic data sets on the extended operator,
and return those data and the actual eigenvector on the same realization.
-/

namespace Saddle
open BigOperators ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology ENNReal

namespace CurveModel

abbrev ProfileFullH (μ : Measure ℝ) :=
  WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))

abbrev ProfileFullV (μ : Measure ℝ) [IsProbabilityMeasure μ] :=
  WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))

noncomputable def profileFullA (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : ProfileFullH μ →L[ℝ] ProfileFullH μ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (profileMulA μ hΛ hsupp p.ofLp.1,
        WithLp.toLp 2 ((0 : ℝ), Λ * p.ofLp.2.ofLp.2))
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_add (profileMulA μ hΛ hsupp) p.ofLp.1 q.ofLp.1
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · simp
          · change Λ * (p.ofLp.2.ofLp.2 + q.ofLp.2.ofLp.2) =
              Λ * p.ofLp.2.ofLp.2 + Λ * q.ofLp.2.ofLp.2
            ring
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_smul (profileMulA μ hΛ hsupp) c p.ofLp.1
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · simp
          · change Λ * (c * p.ofLp.2.ofLp.2) = c * (Λ * p.ofLp.2.ofLp.2)
            ring }
    Λ
    (fun p => by
      let y : ProfileFullH μ := WithLp.toLp 2 (profileMulA μ hΛ hsupp p.ofLp.1,
        WithLp.toLp 2 ((0 : ℝ), Λ * p.ofLp.2.ofLp.2))
      change ‖y‖ ≤ Λ * ‖p‖
      have hsq : ‖y‖ ^ 2 ≤ (Λ * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have hA1 : ‖profileMulA μ hΛ hsupp p.ofLp.1‖ ≤ Λ * ‖p.ofLp.1‖ :=
          ((profileMulA μ hΛ hsupp).le_opNorm p.ofLp.1).trans
            (mul_le_mul_of_nonneg_right (profileMulA_norm_le μ hΛ hsupp) (norm_nonneg _))
        have hA1sq : ‖profileMulA μ hΛ hsupp p.ofLp.1‖ ^ 2 ≤ Λ ^ 2 * ‖p.ofLp.1‖ ^ 2 := by
          nlinarith [norm_nonneg (profileMulA μ hΛ hsupp p.ofLp.1)]
        change ‖profileMulA μ hΛ hsupp p.ofLp.1‖ ^ 2 +
            (‖(0 : ℝ)‖ ^ 2 + ‖Λ * p.ofLp.2.ofLp.2‖ ^ 2) ≤
          Λ ^ 2 * (‖p.ofLp.1‖ ^ 2 + (‖p.ofLp.2.ofLp.1‖ ^ 2 + ‖p.ofLp.2.ofLp.2‖ ^ 2))
        simp only [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [sq_nonneg p.ofLp.2.ofLp.1, sq_nonneg Λ]
      nlinarith [norm_nonneg y, mul_nonneg hΛ.le (norm_nonneg p), sq_nonneg (‖y‖ - Λ * ‖p‖)])

noncomputable def profileFullB (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) : ProfileFullH μ →L[ℝ] ProfileFullV μ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (profileB μ b p.ofLp.1,
        WithLp.toLp 2 (b * p.ofLp.2.ofLp.1, b * p.ofLp.2.ofLp.2))
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_add (profileB μ b) p.ofLp.1 q.ofLp.1
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change b * (p.ofLp.2.ofLp.1 + q.ofLp.2.ofLp.1) =
              b * p.ofLp.2.ofLp.1 + b * q.ofLp.2.ofLp.1
            ring
          · change b * (p.ofLp.2.ofLp.2 + q.ofLp.2.ofLp.2) =
              b * p.ofLp.2.ofLp.2 + b * q.ofLp.2.ofLp.2
            ring
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact map_smul (profileB μ b) c p.ofLp.1
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change b * (c * p.ofLp.2.ofLp.1) = c * (b * p.ofLp.2.ofLp.1)
            ring
          · change b * (c * p.ofLp.2.ofLp.2) = c * (b * p.ofLp.2.ofLp.2)
            ring }
    b
    (fun p => by
      let y : ProfileFullV μ := WithLp.toLp 2 (profileB μ b p.ofLp.1,
        WithLp.toLp 2 (b * p.ofLp.2.ofLp.1, b * p.ofLp.2.ofLp.2))
      change ‖y‖ ≤ b * ‖p‖
      have hsq : ‖y‖ ^ 2 ≤ (b * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have hB1 : ‖profileB μ b p.ofLp.1‖ ≤ b * ‖p.ofLp.1‖ := by
          change ‖b • (ℝ ∙ profileOne μ)ᗮ.orthogonalProjectionOnto p.ofLp.1‖ ≤ b * ‖p.ofLp.1‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
          have hproj : ‖(ℝ ∙ profileOne μ)ᗮ.orthogonalProjectionOnto p.ofLp.1‖ ≤ ‖p.ofLp.1‖ := by
            change ‖(ℝ ∙ profileOne μ)ᗮ.starProjection p.ofLp.1‖ ≤ ‖p.ofLp.1‖
            exact Submodule.norm_starProjection_apply_le _ _
          exact mul_le_mul_of_nonneg_left hproj hb.le
        have hB1sq : ‖profileB μ b p.ofLp.1‖ ^ 2 ≤ b ^ 2 * ‖p.ofLp.1‖ ^ 2 := by
          nlinarith [norm_nonneg (profileB μ b p.ofLp.1)]
        change ‖profileB μ b p.ofLp.1‖ ^ 2 +
            (‖b * p.ofLp.2.ofLp.1‖ ^ 2 + ‖b * p.ofLp.2.ofLp.2‖ ^ 2) ≤
          b ^ 2 * (‖p.ofLp.1‖ ^ 2 + (‖p.ofLp.2.ofLp.1‖ ^ 2 + ‖p.ofLp.2.ofLp.2‖ ^ 2))
        simp only [Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith
      nlinarith [norm_nonneg y, mul_nonneg hb.le (norm_nonneg p), sq_nonneg (‖y‖ - b * ‖p‖)])

theorem profileFullA_isPositive (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : (profileFullA μ hΛ hsupp).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro p q
    change inner ℝ (profileFullA μ hΛ hsupp p) q = inner ℝ p (profileFullA μ hΛ hsupp q)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have hs1 : inner ℝ (profileMulA μ hΛ hsupp p.ofLp.1) q.ofLp.1 =
        inner ℝ p.ofLp.1 (profileMulA μ hΛ hsupp q.ofLp.1) :=
      (profileMulA_isPositive μ hΛ hsupp).1 p.ofLp.1 q.ofLp.1
    change inner ℝ (profileMulA μ hΛ hsupp p.ofLp.1) q.ofLp.1 +
        (inner ℝ (0 : ℝ) q.ofLp.2.ofLp.1 + inner ℝ (Λ * p.ofLp.2.ofLp.2) q.ofLp.2.ofLp.2) =
      inner ℝ p.ofLp.1 (profileMulA μ hΛ hsupp q.ofLp.1) +
        (inner ℝ p.ofLp.2.ofLp.1 (0 : ℝ) + inner ℝ p.ofLp.2.ofLp.2 (Λ * q.ofLp.2.ofLp.2))
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hs1]; ring
  · intro p
    change 0 ≤ inner ℝ (profileFullA μ hΛ hsupp p) p
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have hp1 : 0 ≤ inner ℝ (profileMulA μ hΛ hsupp p.ofLp.1) p.ofLp.1 :=
      (profileMulA_isPositive μ hΛ hsupp).2 p.ofLp.1
    change 0 ≤ inner ℝ (profileMulA μ hΛ hsupp p.ofLp.1) p.ofLp.1 +
      (inner ℝ (0 : ℝ) p.ofLp.2.ofLp.1 + inner ℝ (Λ * p.ofLp.2.ofLp.2) p.ofLp.2.ofLp.2)
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg p.ofLp.2.ofLp.2]

theorem profileFullA_norm (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : ‖profileFullA μ hΛ hsupp‖ = Λ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ hΛ.le _
  · let e2 : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    have he2 : ‖e2‖ = 1 := by
      have hsq : ‖e2‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp [e2]
      nlinarith [norm_nonneg e2]
    have hAe2 : ‖profileFullA μ hΛ hsupp e2‖ = Λ := by
      have hsq : ‖profileFullA μ hΛ hsupp e2‖ ^ 2 = Λ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp [profileFullA, e2, Real.norm_eq_abs]
      nlinarith [norm_nonneg (profileFullA μ hΛ hsupp e2),
        sq_nonneg (‖profileFullA μ hΛ hsupp e2‖ - Λ)]
    have hle := (profileFullA μ hΛ hsupp).le_opNorm e2
    rw [he2, hAe2, mul_one] at hle
    exact hle

theorem profileFullB_ker (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (p : ProfileFullH μ) :
    p ∈ (profileFullB μ hb).ker ↔
      p.ofLp.1 ∈ ℝ ∙ profileOne μ ∧ p.ofLp.2.ofLp.1 = 0 ∧ p.ofLp.2.ofLp.2 = 0 := by
  have hB1 := (profileB_ker_and_gap μ hb).1
  constructor
  · intro hp
    have hval := congrArg WithLp.ofLp hp
    have h1 : profileB μ b p.ofLp.1 = 0 := congrArg Prod.fst hval
    have h23 := congrArg (WithLp.ofLp ∘ Prod.snd) hval
    have h2 : b * p.ofLp.2.ofLp.1 = 0 := congrArg Prod.fst h23
    have h3 : b * p.ofLp.2.ofLp.2 = 0 := congrArg Prod.snd h23
    have h1m : p.ofLp.1 ∈ ℝ ∙ profileOne μ := by
      rw [← hB1]; exact h1
    exact ⟨h1m, (mul_eq_zero.mp h2).resolve_left hb.ne', (mul_eq_zero.mp h3).resolve_left hb.ne'⟩
  · rintro ⟨h1, h2, h3⟩
    have hB1p : profileB μ b p.ofLp.1 = 0 := by
      change p.ofLp.1 ∈ (profileB μ b).ker
      rw [hB1]; exact h1
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hB1p
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change b * p.ofLp.2.ofLp.1 = 0; rw [h2, mul_zero]
      · change b * p.ofLp.2.ofLp.2 = 0; rw [h3, mul_zero]

theorem profileFullB_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (z : ProfileFullH μ) (hz : z ∈ (profileFullB μ hb).kerᗮ) :
    ‖profileFullB μ hb z‖ = b * ‖z‖ := by
  have hB1_info := profileB_ker_and_gap μ hb
  have hz1 : z.ofLp.1 ∈ (profileB μ b).kerᗮ := by
    intro w hw
    have hwS : w ∈ ℝ ∙ profileOne μ := hB1_info.1 ▸ hw
    have hmem : WithLp.toLp 2 (w, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∈ (profileFullB μ hb).ker :=
      (profileFullB_ker μ hb _).mpr ⟨hwS, rfl, rfl⟩
    have h0 := hz _ hmem
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h0
    simpa using h0
  have hsq : ‖profileFullB μ hb z‖ ^ 2 = (b * ‖z‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have hB1z : ‖profileB μ b z.ofLp.1‖ = b * ‖z.ofLp.1‖ := hB1_info.2 z.ofLp.1 hz1
    change ‖profileB μ b z.ofLp.1‖ ^ 2 +
        (‖b * z.ofLp.2.ofLp.1‖ ^ 2 + ‖b * z.ofLp.2.ofLp.2‖ ^ 2) =
      b ^ 2 * (‖z.ofLp.1‖ ^ 2 + (‖z.ofLp.2.ofLp.1‖ ^ 2 + ‖z.ofLp.2.ofLp.2‖ ^ 2))
    rw [hB1z]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  nlinarith [norm_nonneg (profileFullB μ hb z), mul_nonneg hb.le (norm_nonneg z),
    sq_nonneg (‖profileFullB μ hb z‖ - b * ‖z‖)]

theorem profileFullB_adjoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (q : ProfileFullV μ) :
    (profileFullB μ hb).adjoint q =
      WithLp.toLp 2 ((profileB μ b).adjoint q.ofLp.1,
        WithLp.toLp 2 (b * q.ofLp.2.ofLp.1, b * q.ofLp.2.ofLp.2)) := by
  apply ext_inner_right ℝ
  intro p
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ q.ofLp.1 (profileB μ b p.ofLp.1) +
      (inner ℝ q.ofLp.2.ofLp.1 (b * p.ofLp.2.ofLp.1) + inner ℝ q.ofLp.2.ofLp.2 (b * p.ofLp.2.ofLp.2)) =
    inner ℝ ((profileB μ b).adjoint q.ofLp.1) p.ofLp.1 +
      (inner ℝ (b * q.ofLp.2.ofLp.1) p.ofLp.2.ofLp.1 + inner ℝ (b * q.ofLp.2.ofLp.2) p.ofLp.2.ofLp.2)
  rw [(profileB μ b).adjoint_inner_left]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- The capped energy in the constant direction of the base multiplication model. -/
theorem base_cap_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hu : u ∈ Ioc 0 Λ) :
    let A1 := profileMulA μ hΛ hsupp
    let Eu := powerThresholdSpace A1 u
    have : CompleteSpace Eu := powerThreshold_complete A1 (profileMulA_isPositive μ hΛ hsupp) u
    inner ℝ (A1 (profileOne μ - Eu.starProjection (profileOne μ)) +
      u • Eu.starProjection (profileOne μ)) (profileOne μ) = ∫ x, min x u ∂μ := by
  intro A1 Eu _
  let chi_fn : ℝ → ℝ := (Icc u Λ).indicator (fun _ => 1)
  have hchi_meas : Measurable chi_fn := measurable_const.indicator measurableSet_Icc
  have hchi_mem : MemLp chi_fn 2 μ := by
    refine MemLp.of_bound hchi_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    dsimp only [chi_fn, Set.indicator]; split_ifs <;> simp
  let chi : Lp ℝ 2 μ := hchi_mem.toLp chi_fn
  have hchi_ae : ∀ᵐ x ∂μ, chi x = chi_fn x := hchi_mem.coeFn_toLp
  let Su : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {f | ∀ᵐ x ∂μ, x < u → f x = 0}
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx _
        exact hx
      add_mem' := fun {f g} hf hg => by
        filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hadd hlt
        simp only [Pi.add_apply] at hadd
        rw [hadd, hfx hlt, hgx hlt, add_zero]
      smul_mem' := fun c {f} hf => by
        filter_upwards [hf, Lp.coeFn_smul c f] with x hfx hsmul hlt
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul
        rw [hsmul, hfx hlt, mul_zero] }
  have hSu_le_Eu : Su ≤ Eu := by
    refine powerThreshold_maximal A1 (profileMulA_isPositive μ hΛ hsupp) hu.1.le Su ?_ ?_
    · intro f hf
      filter_upwards [hf, profileMulA_ae μ hΛ hsupp f] with x hfx hAf hlt
      rw [hAf, hfx hlt, mul_zero]
    · intro f hf
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) f f).const_mul u)
        (L2.integrable_inner (𝕜 := ℝ) (A1 f) f) ?_
      filter_upwards [hf, profileMulA_ae μ hΛ hsupp f] with x hfx hAf
      rw [hAf]
      simp only [RCLike.inner_apply, conj_trivial]
      by_cases hlt : x < u
      · rw [hfx hlt]; simp
      · push Not at hlt
        nlinarith [sq_nonneg (f x)]
  have hchi_Eu : chi ∈ Eu := hSu_le_Eu (by
    filter_upwards [hchi_ae] with x hx hlt
    rw [hx]; simp [chi_fn, not_le.mpr hlt])

  have hchi_sq : ‖chi‖ ^ 2 = μ.real (Icc u Λ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ x, inner ℝ (chi x) (chi x) ∂μ = ∫ x, (Icc u Λ).indicator (fun _ => (1 : ℝ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hchi_ae] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [chi_fn, Set.indicator]; split_ifs <;> simp
    rw [heq, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
  have hchi_ip : inner ℝ (profileOne μ) chi = inner ℝ chi chi := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hchi_ae, profileOne_ae μ] with x hx hv
    rw [hx, hv]
    dsimp only [chi_fn, Set.indicator]
    split_ifs <;> simp
  have hproj : Eu.starProjection (profileOne μ) = chi := by
    have hz := Eu.starProjection_inner_eq_zero (profileOne μ) chi hchi_Eu
    rw [inner_sub_left, hchi_ip, real_inner_self_eq_norm_sq, hchi_sq] at hz
    have hn : ‖Eu.starProjection (profileOne μ)‖ ^ 2 = μ.real (Icc u Λ) :=
      profile_L2_spectralMass μ hΛ hsupp hu
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hchi_sq,
      real_inner_comm (Eu.starProjection (profileOne μ)) chi]
    linarith
  rw [hproj,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (A1 (profileOne μ - chi)) (u • chi),
    profileMulA_ae μ hΛ hsupp (profileOne μ - chi), Lp.coeFn_sub (profileOne μ) chi,
    Lp.coeFn_smul u chi, profileOne_ae μ, hchi_ae, ae_mem_Icc_of_compl_zero hsupp]
    with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3 h4
  rw [h1,h2,h3,h4,h5,h6]
  by_cases hx : u ≤ x
  · have hx' : x ∈ Icc u Λ := ⟨hx,h7.2⟩
    simp [chi_fn, hx', min_eq_right hx]
  · simp [chi_fn, hx, min_eq_left (le_of_not_ge hx)]

/-- The upper spectral projector on the three summands respects the original
multiplication-model summand, also at a level charged by an atom. -/
theorem lift_projection (μ : Measure ℝ) {Λ u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hu : u ∈ Ioc 0 Λ)
    (x : Lp ℝ 2 μ) :
    let A1 := profileMulA μ hΛ hsupp
    let A := profileFullA μ hΛ hsupp
    let E1 := powerThresholdSpace A1 u
    let E := powerThresholdSpace A u
    have : CompleteSpace E1 := powerThreshold_complete A1 (profileMulA_isPositive μ hΛ hsupp) u
    have : CompleteSpace E := powerThreshold_complete A (profileFullA_isPositive μ hΛ hsupp) u
    E.starProjection (WithLp.toLp 2 (x, (0 : WithLp 2 (ℝ × ℝ)))) =
      WithLp.toLp 2 (E1.starProjection x, (0 : WithLp 2 (ℝ × ℝ))) := by
  intro A1 A E1 E _ _
  have hA := profileFullA_isPositive μ hΛ hsupp
  have h1 := powerThreshold_spec A1 (profileMulA_isPositive μ hΛ hsupp) hu.1
  have h := powerThreshold_spec A hA hu.1
  let S : Submodule ℝ (ProfileFullH μ) :=
    { carrier := {p | p.ofLp.1 ∈ E1 ∧ p.ofLp.2.ofLp.1 = 0}
      zero_mem' := ⟨E1.zero_mem, rfl⟩
      add_mem' := fun {p q} hp hq => ⟨E1.add_mem hp.1 hq.1, show p.ofLp.2.ofLp.1 +
        q.ofLp.2.ofLp.1 = 0 by rw [hp.2, hq.2, add_zero]⟩
      smul_mem' := fun c {p} hp => ⟨E1.smul_mem c hp.1,
        show c * p.ofLp.2.ofLp.1 = 0 by rw [hp.2, mul_zero]⟩ }
  have hS : S ≤ E := by
    refine powerThreshold_maximal A hA hu.1.le S ?_ ?_
    · intro p hp
      exact ⟨h1.2.2 _ hp.1, rfl⟩
    · intro p hp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change u * (‖p.ofLp.1‖ ^ 2 + (‖p.ofLp.2.ofLp.1‖ ^ 2 + ‖p.ofLp.2.ofLp.2‖ ^ 2)) ≤
        inner ℝ (A1 p.ofLp.1) p.ofLp.1 + (inner ℝ (0 : ℝ) p.ofLp.2.ofLp.1 +
          inner ℝ (Λ * p.ofLp.2.ofLp.2) p.ofLp.2.ofLp.2)
      rw [hp.2]
      simp only [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs,
        RCLike.inner_apply, conj_trivial]
      nlinarith only [h1.2.1 _ hp.1, mul_le_mul_of_nonneg_right hu.2 (sq_nonneg p.ofLp.2.ofLp.2)]
  let fst : ProfileFullH μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun p => p.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : E.map fst ≤ E1 := by
    refine powerThreshold_maximal A1 (profileMulA_isPositive μ hΛ hsupp) hu.1.le (E.map fst) ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨A p, h.2.2 _ hp, rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      let q : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ),
        WithLp.toLp 2 ((0 : ℝ),p.ofLp.2.ofLp.2))
      have hq : q ∈ E := hS ⟨E1.zero_mem,rfl⟩
      have hlow := h.2.1 _ (E.sub_mem hp hq)
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hlow
      change u * (‖p.ofLp.1 - (0 : Lp ℝ 2 μ)‖ ^ 2 +
          (‖p.ofLp.2.ofLp.1 - 0‖ ^ 2 + ‖p.ofLp.2.ofLp.2 - p.ofLp.2.ofLp.2‖ ^ 2)) ≤
        inner ℝ (A1 (p.ofLp.1 - 0)) (p.ofLp.1 - 0) + (inner ℝ (0 : ℝ) (p.ofLp.2.ofLp.1 - 0) +
          inner ℝ (Λ * (p.ofLp.2.ofLp.2 - p.ofLp.2.ofLp.2))
            (p.ofLp.2.ofLp.2 - p.ofLp.2.ofLp.2)) at hlow
      simp only [sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, inner_zero_left,
        inner_zero_right, add_zero] at hlow
      change u * ‖p.ofLp.1‖ ^ 2 ≤ inner ℝ (A1 p.ofLp.1) p.ofLp.1
      nlinarith only [hlow, mul_nonneg hu.1.le (sq_nonneg ‖p.ofLp.2.ofLp.1‖)]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hS ⟨(E1.orthogonalProjectionOnto x).property, rfl⟩
  · intro p hp
    have hm : p.ofLp.1 ∈ E1 := hE ⟨p,hp,rfl⟩
    rw [WithLp.prod_inner_apply]
    change inner ℝ (x - E1.starProjection x) p.ofLp.1 +
      inner ℝ ((0 : WithLp 2 (ℝ × ℝ)) - 0) p.ofLp.2 = 0
    rw [E1.starProjection_inner_eq_zero x _ hm, sub_self, inner_zero_left, add_zero]

noncomputable def liftOne (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProfileFullH μ :=
  WithLp.toLp 2 (profileOne μ, (0 : WithLp 2 (ℝ × ℝ)))

theorem liftOne_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] : ‖liftOne μ‖ = 1 := by
  have hsq : ‖liftOne μ‖^2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [liftOne, profileOne_norm]
  nlinarith [norm_nonneg (liftOne μ)]

theorem liftOne_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) : liftOne μ ∈ (profileFullB μ hb).ker := by
  exact (profileFullB_ker μ hb _).mpr ⟨Submodule.mem_span_singleton_self _, rfl, rfl⟩

theorem liftOne_spans (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (x : ProfileFullH μ) (hx : x ∈ (profileFullB μ hb).ker) :
    ∃ c : ℝ, c • liftOne μ = x := by
  obtain ⟨hx1,hx2,hx3⟩ := (profileFullB_ker μ hb x).mp hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx1
  refine ⟨c, ?_⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext hc ?_
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change c * 0 = x.ofLp.2.ofLp.1
    rw [hx2, mul_zero]
  · change c * 0 = x.ofLp.2.ofLp.2
    rw [hx3, mul_zero]

theorem curve_rayleigh (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (T : ProfileFullH μ →L[ℝ] ProfileFullH μ) :
    rayleighLower T (profileFullB μ hb).ker = inner ℝ (T (liftOne μ)) (liftOne μ) := by
  let v : (profileFullB μ hb).ker := ⟨liftOne μ, liftOne_mem μ hb⟩
  have hv : ‖v‖ = 1 := liftOne_unit μ
  have glb := rayleigh_lower_glb T _ v hv
  refine le_antisymm (glb.1 ⟨v,hv,rfl⟩) (glb.2 ?_)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := liftOne_spans μ hb _ x.property
  have hnorm : ‖(x : ProfileFullH μ)‖ = 1 := hx
  rw [← hc,norm_smul,liftOne_unit,mul_one,Real.norm_eq_abs] at hnorm
  have hc2 : c^2 = 1 := by rw [← sq_abs,hnorm,one_pow]
  rw [← hc,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,hc2,one_mul]

theorem full_cap_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hu : u ∈ Ioc 0 Λ) :
    rayleighLower (hilbertCap (profileFullA μ hΛ hsupp) (profileFullA_isPositive μ hΛ hsupp) u)
      (profileFullB μ hb).ker = ∫ x, min x u ∂μ := by
  let A := profileFullA μ hΛ hsupp
  let E := powerThresholdSpace A u
  let : CompleteSpace E := powerThreshold_complete A (profileFullA_isPositive μ hΛ hsupp) u
  let v := liftOne μ
  rw [curve_rayleigh μ hb]
  change inner ℝ (A (v - E.starProjection v) + u • E.starProjection v) v = _
  have hproj := lift_projection μ hΛ hsupp hu (profileOne μ)
  change E.starProjection v = _ at hproj
  rw [hproj, WithLp.prod_inner_apply]
  have hzero : v.ofLp.2 = 0 := rfl
  rw [hzero,inner_zero_right,add_zero]
  exact base_cap_moment μ hΛ hsupp hu

theorem full_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hu : u ∈ Ioc 0 Λ) :
    let A := profileFullA μ hΛ hsupp
    let E := powerThresholdSpace A u
    have : CompleteSpace E := powerThreshold_complete A (profileFullA_isPositive μ hΛ hsupp) u
    (projectionGap (profileFullB μ hb).ker E)^2 = μ.real (Icc u Λ) := by
  intro A E _
  let v : (profileFullB μ hb).ker := ⟨liftOne μ, liftOne_mem μ hb⟩
  have hv : ‖v‖ = 1 := liftOne_unit μ
  have hp := rayleigh_lower_projector _ E v hv (by exact zero_lt_one)
  rw [one_mul,one_smul,curve_rayleigh μ hb,proj_energy] at hp
  rw [← hp, liftOne, lift_projection μ hΛ hsupp hu (profileOne μ),
    WithLp.prod_norm_sq_eq_of_L2]
  simp
  exact profile_L2_spectralMass μ hΛ hsupp hu

theorem full_surjective (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) : Function.Surjective (profileFullB μ hb) := by
  intro y
  let x : ProfileFullH μ := WithLp.toLp 2 ((y.ofLp.1 : Lp ℝ 2 μ), y.ofLp.2)
  have h : profileFullB μ hb x = b • y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change b • (ℝ ∙ profileOne μ)ᗮ.starProjection (y.ofLp.1 : Lp ℝ 2 μ) =
        b • (y.ofLp.1 : Lp ℝ 2 μ)
      rw [Submodule.starProjection_eq_self_iff.mpr y.ofLp.1.property]
    · rfl
  refine ⟨b⁻¹ • x, ?_⟩
  rw [map_smul,h,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]

theorem full_perp_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) : ∃ z ∈ (profileFullB μ hb).kerᗮ, ‖z‖ = 1 := by
  let z : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ),WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
  refine ⟨z, ?_, ?_⟩
  · intro x hx
    obtain ⟨_,h2,h3⟩ := (profileFullB_ker μ hb x).mp hx
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,h2,h3]
    simp [z]
  · have hsq : ‖z‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
      simp [z]
    nlinarith [norm_nonneg z]

theorem full_no_common_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    (profileFullA μ hΛ hsupp).ker ⊓ (profileFullB μ hb).ker = ⊥ := by
  have hne : profileFullA μ hΛ hsupp (liftOne μ) ≠ 0 := by
    intro hz
    have h1 : profileMulA μ hΛ hsupp (profileOne μ) = 0 := congrArg (Prod.fst ∘ WithLp.ofLp) hz
    have hs := profileSlope_zero_neg μ hsupp hb hpos_mass
    have hzero : profileSlope μ b 0 = 0 := by
      unfold profileSlope
      apply integral_eq_zero_of_ae
      have hp := profileMulA_ae μ hΛ hsupp (profileOne μ)
      rw [h1] at hp
      filter_upwards [hp, profileOne_ae μ, Lp.coeFn_zero ℝ 2 μ] with x he he1 he0
      rw [he1,mul_one,he0] at he
      change 0 = x at he
      simp [←he]
    exact (ne_of_lt hs) hzero
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨c,hc⟩ := liftOne_spans μ hb x hx.2
  have hAx : profileFullA μ hΛ hsupp x = 0 := hx.1
  rw [←hc,map_smul] at hAx
  change x = 0
  rw [←hc,(smul_eq_zero.mp hAx).resolve_right hne,zero_smul]

end CurveModel
open CurveModel

/-- Sharp positive endpoint for the full curve of capped Rayleigh minima. The very same
pair realizes the complete closed upper-tail profile, exact norm and effective constraint
gap. The last clause produces an eigenvector, including when the endpoint equals `b`. -/
theorem full_curve_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    let Hfull := WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))
    let Vfull := WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))
    ∃ (A : Hfull →L[ℝ] Hfull) (B : Hfull →L[ℝ] Vfull) (hA : A.IsPositive),
      ‖A‖ = Λ ∧ Function.Surjective B ∧ A.ker ⊓ B.ker = ⊥ ∧
      (∃ x : B.ker, ‖x‖ = 1) ∧ (∃ z ∈ B.kerᗮ, ‖z‖ = 1) ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
      (∀ t ∈ Ioc 0 Λ, rayleighLower (hilbertCap A hA t) B.ker = ∫ x, min x t ∂μ) ∧
      (∀ t ∈ Ioc 0 Λ,
        have : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
        (projectionGap B.ker (powerThresholdSpace A t))^2 = μ.real (Icc t Λ)) ∧
      (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      profileEdge μ b ∈ spectrum ℝ (block A B) ∧
      ∃ w ≠ 0, block A B w = profileEdge μ b • w := by
  intro Hfull Vfull
  let A := profileFullA μ hΛ hsupp
  let B := profileFullB μ hb
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  have hAnorm : ‖A‖ = Λ := profileFullA_norm μ hΛ hsupp
  have hBgap : ∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖ := profileFullB_gap μ hb
  have hspec_edge := profileEdge_spec μ hsupp hb hpos_mass
  have hexcl : ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B) := by
    intro s hs
    have hsb : s < b := lt_of_lt_of_le hs.2 hspec_edge.2.1
    have hFs : profileF μ b s < 1 := hspec_edge.2.2.2 s hs.1 hs.2
    have htest : s < ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ) := by
      have hsub := (profileF_sub_one_eq μ hsupp hs.1 hsb).2
      have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith [hs.1, hsb]
      have hneg : s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) /
          (b ^ 2 - s ^ 2) < 0 := by linarith
      have hnum : s * (s - ∫ u in Ioc 0 Λ, profilePhiDeriv b s u * μ.real (Icc u Λ)) < 0 :=
        ((div_neg_iff.mp hneg).resolve_left (fun h => by linarith)).1
      nlinarith [hs.1]
    have hanti : Antitone (fun u => μ.real (Icc u Λ)) := fun u1 u2 h12 =>
      measureReal_mono (fun x hx => ⟨h12.trans hx.1, hx.2⟩)
    refine profile_integral_exclusion A B hApos hb hs.1 hsb
      (fun z hz => (hBgap z hz).ge) hanti.measurable
      (fun _ _ => measureReal_le_one) (fun _ _ => measureReal_nonneg) ?_ htest s ⟨hs.1, le_rfl⟩
    intro x hx hxn
    obtain ⟨hx1, hx2, hx3⟩ := (profileFullB_ker μ hb x).mp hx
    rw [Submodule.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have hc2 : c ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [hxn, one_pow]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at h1
      change ‖x.ofLp.1‖ ^ 2 + (‖x.ofLp.2.ofLp.1‖ ^ 2 + ‖x.ofLp.2.ofLp.2‖ ^ 2) = 1 at h1
      rw [← hc, hx2, hx3] at h1
      simp only [norm_smul, profileOne_norm μ, mul_one, Real.norm_eq_abs, sq_abs,
        norm_zero, zero_pow two_ne_zero, add_zero] at h1
      exact h1
    refine ⟨μ, inferInstance, hsupp, fun _ _ => le_rfl, fun y hy => ?_⟩
    have hy1 : (b ^ 2 - s ^ 2) • y.ofLp.1 + s • profileMulA μ hΛ hsupp y.ofLp.1 =
        c • profileOne μ := by
      have hv := congrArg (Prod.fst ∘ WithLp.ofLp) hy
      exact hv.trans hc.symm
    have hy1_ae : ∀ᵐ lam ∂μ, y.ofLp.1 lam = c * (b ^ 2 - s ^ 2 + s * lam)⁻¹ := by
      have hfg : ∀ᵐ lam ∂μ,
          (((b ^ 2 - s ^ 2) • y.ofLp.1 + s • profileMulA μ hΛ hsupp y.ofLp.1 : Lp ℝ 2 μ) lam) =
            ((c • profileOne μ : Lp ℝ 2 μ) lam) := by
        rw [hy1]; exact Eventually.of_forall fun _ => rfl
      have hsum_ae : ∀ᵐ lam ∂μ, (b ^ 2 - s ^ 2 + s * lam) * y.ofLp.1 lam = c := by
        filter_upwards [hfg, Lp.coeFn_add ((b ^ 2 - s ^ 2) • y.ofLp.1) (s • profileMulA μ hΛ hsupp y.ofLp.1),
          Lp.coeFn_smul (b ^ 2 - s ^ 2) y.ofLp.1, Lp.coeFn_smul s (profileMulA μ hΛ hsupp y.ofLp.1),
          profileMulA_ae μ hΛ hsupp y.ofLp.1, Lp.coeFn_smul c (profileOne μ), profileOne_ae μ]
          with lam h0 h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h5
        rw [h1, h2, h3, h4, h5, h6] at h0
        linarith
      filter_upwards [hsum_ae, ae_mem_Icc_of_compl_zero hsupp] with lam hlam hI
      have hden : b ^ 2 - s ^ 2 + s * lam ≠ 0 := (profile_denom_pos hs.1 hsb hI.1).ne'
      field_simp [hden]; linarith
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hx2, hx3]
    simp only [inner_zero_right, add_zero, L2.inner_def]
    rw [← hc]
    apply integral_congr_ae
    filter_upwards [hy1_ae, Lp.coeFn_smul c (profileOne μ), profileOne_ae μ] with lam h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, h2, h3]
    simp only [RCLike.inner_apply, conj_trivial]
    calc
      c * 1 * (c * (b ^ 2 - s ^ 2 + s * lam)⁻¹) = c ^ 2 * (b ^ 2 - s ^ 2 + s * lam)⁻¹ := by ring
      _ = (b ^ 2 - s ^ 2 + s * lam)⁻¹ := by rw [hc2, one_mul]
  have hattain : ∃ w ≠ 0, block A B w = profileEdge μ b • w := by
    rcases lt_or_eq_of_le hspec_edge.2.1 with hlt | heq
    · have hroot : profileF μ b (profileEdge μ b) = 1 := hspec_edge.2.2.1 hlt
      obtain ⟨⟨u, y⟩, hne, heig⟩ := profile_L2_interior_eigen μ hΛ hsupp hspec_edge.1 hlt hroot
      let w : Hfull × Vfull :=
        (WithLp.toLp 2 (u, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))),
         WithLp.toLp 2 (y, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))))
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hne
        have h1 : u = 0 := congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.fst) hw0
        have h2 : y = 0 := congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd) hw0
        exact Prod.ext h1 h2
      have hblock_w : block A B w = profileEdge μ b • w := by
        have h1 : profileMulA μ hΛ hsupp u + (profileB μ b).adjoint y = profileEdge μ b • u :=
          congrArg Prod.fst heig
        have h2 : profileB μ b u = profileEdge μ b • y := congrArg Prod.snd heig
        apply Prod.ext
        · change A w.1 + B.adjoint w.2 = profileEdge μ b • w.1
          rw [profileFullB_adjoint μ hb w.2]
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · exact h1
          · apply WithLp.ofLp_injective 2
            apply Prod.ext
            · change (0 : ℝ) + b * 0 = profileEdge μ b * 0; ring
            · change Λ * 0 + b * 0 = profileEdge μ b * 0; ring
        · change B w.1 = profileEdge μ b • w.2
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · exact h2
          · apply WithLp.ofLp_injective 2
            apply Prod.ext
            · change b * 0 = profileEdge μ b * 0; ring
            · change b * 0 = profileEdge μ b * 0; ring
      exact ⟨w, hw_ne, hblock_w⟩
    · rw [heq]
      let w : Hfull × Vfull :=
        (WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))),
         WithLp.toLp 2 ((0 : (ℝ ∙ profileOne μ)ᗮ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))))
      have hw_ne : w ≠ 0 := by
        intro hw0
        have h1 : (1 : ℝ) = 0 :=
          congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd ∘ WithLp.ofLp ∘ Prod.fst) hw0
        norm_num at h1
      have hblock_w : block A B w = b • w := by
        apply Prod.ext
        · change A w.1 + B.adjoint w.2 = b • w.1
          rw [profileFullB_adjoint μ hb w.2]
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change profileMulA μ hΛ hsupp 0 + (profileB μ b).adjoint 0 = b • (0 : Lp ℝ 2 μ)
            simp
          · apply WithLp.ofLp_injective 2
            apply Prod.ext
            · change (0 : ℝ) + b * 1 = b * 1; ring
            · change Λ * 0 + b * 0 = b * 0; ring
        · change B w.1 = b • w.2
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change profileB μ b 0 = b • (0 : (ℝ ∙ profileOne μ)ᗮ)
            simp
          · apply WithLp.ofLp_injective 2
            apply Prod.ext
            · change b * 1 = b * 1; ring
            · change b * 0 = b * 0; ring
      exact ⟨w, hw_ne, hblock_w⟩
  have hmem : profileEdge μ b ∈ spectrum ℝ (block A B) := by
    obtain ⟨w, hw_ne, hblock_w⟩ := hattain
    rw [spectrum.mem_iff, isUnit_iff_bijective]
    intro hbij
    have hker0 : (algebraMap ℝ _ (profileEdge μ b) - block A B) w = 0 := by
      change profileEdge μ b • w - block A B w = 0
      rw [hblock_w, sub_self]
    exact hw_ne (hbij.1 (hker0.trans (map_zero _).symm))
  exact ⟨A, B, hApos, hAnorm, full_surjective μ hb, full_no_common_kernel μ hΛ hsupp hb hpos_mass,
    ⟨⟨liftOne μ, liftOne_mem μ hb⟩, liftOne_unit μ⟩, full_perp_unit μ hb, hBgap,
    fun _ hu => full_cap_moment μ hΛ hsupp hb hu, fun _ hu => full_tail μ hΛ hsupp hb hu,
    hexcl, hmem, hattain⟩

end Saddle
