import Saddle.Profile
import Saddle.HilbertCap
import Mathlib.MeasureTheory.Function.L2Space

namespace Saddle
open BigOperators ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Infinite-dimensional `L^2(μ)` sharpness construction (Theorem 4.6)

For any Borel probability measure `μ` on `[0, Λ]` with `μ((0, Λ]) > 0` and any `b > 0`:
1. `profileMulA μ hΛ hsupp`: multiplication by `λ` on `L^2(μ)` (`IsPositive`, `‖A_1‖ ≤ Λ`).
2. `profileOne μ`: unit constant vector `v = 1 ∈ L^2(μ)`.
3. `profileB μ b`: `b P_{v^⊥} : L^2(μ) → v^⊥` with `ker(B_1) = span{v}` and gap `b`.
4. `profile_L2_spectralMass`: exact spectral mass `‖E_u v‖^2 = μ.real (Icc u Λ)` for the
   intrinsic high subspace `powerThresholdSpace A_1 u`.
5. `profile_L2_interior_eigen`: exact eigenvector at any interior root `s ∈ (0, b)` of `F_μ(s) = 1`.
6. `profile_L2_full_witness`: direct-sum Hilbert-space extremizer adjoining scalar saddle pairs
   `(0, b)` and `(Λ, b)` so `‖A‖ = Λ`, `‖B^†‖⁻¹ = b` even when `dim L^2(μ) = 1`, `(0, ℓ_μ)` is
   excluded from `spec(K)`, and `ℓ_μ ∈ spec(K)` is attained as an eigenvalue in both cases. -/

private theorem mul_memLp {μ : Measure ℝ} {Λ : ℝ} (hsupp : μ (Icc 0 Λ)ᶜ = 0)
    (f : Lp ℝ 2 μ) : MemLp (fun lam => lam * f lam) 2 μ := by
  have hid_mem : MemLp (fun lam : ℝ => lam) ⊤ μ := by
    refine memLp_top_of_bound (measurable_id.aestronglyMeasurable) (max Λ 0) ?_
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    rw [Real.norm_eq_abs, abs_of_nonneg hlam.1]; exact hlam.2.trans (le_max_left Λ 0)
  have hmul : MemLp (fun lam => f lam * lam) 2 μ := (Lp.memLp f).fun_mul hid_mem
  exact hmul.ae_eq (Eventually.of_forall fun lam => mul_comm (f lam) lam)

/-- Bounded multiplication operator `(A_1 f)(λ) = λ f(λ)` on `L^2(μ)` for `μ` supported on `[0, Λ]`. -/
noncomputable def profileMulA (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (mul_memLp hsupp f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(mul_memLp hsupp (f + g)).coeFn_toLp,
          (mul_memLp hsupp f).coeFn_toLp, (mul_memLp hsupp g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((mul_memLp hsupp f).toLp _) ((mul_memLp hsupp g).toLp _)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h5, h2, h3, h4]; ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(mul_memLp hsupp (c • f)).coeFn_toLp,
          (mul_memLp hsupp f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((mul_memLp hsupp f).toLp _)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h4, h2, h3]; ring }
    Λ
    (fun f => by
      change ‖(mul_memLp hsupp f).toLp _‖ ≤ Λ * ‖f‖
      have hsq : ‖(mul_memLp hsupp f).toLp _‖ ^ 2 ≤ (Λ * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
          L2.inner_def, ← integral_const_mul]
        have hint1 : Integrable (fun x => inner ℝ (((mul_memLp hsupp f).toLp _) x)
            (((mul_memLp hsupp f).toLp _) x)) μ := L2.integrable_inner (𝕜 := ℝ) _ _
        have hint2 : Integrable (fun x => Λ ^ 2 * inner ℝ (f x) (f x)) μ :=
          (L2.integrable_inner (𝕜 := ℝ) f f).const_mul (Λ ^ 2)
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [(mul_memLp hsupp f).coeFn_toLp, ae_mem_Icc_of_compl_zero hsupp]
          with x hx hxI
        rw [hx]
        simp only [RCLike.inner_apply, conj_trivial]
        have h1 : x ^ 2 ≤ Λ ^ 2 := by nlinarith [hxI.1, hxI.2]
        nlinarith [sq_nonneg (f x)]
      nlinarith [norm_nonneg ((mul_memLp hsupp f).toLp _), mul_nonneg hΛ.le (norm_nonneg f),
        sq_nonneg (‖(mul_memLp hsupp f).toLp _‖ - Λ * ‖f‖)])

theorem profileMulA_ae (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0)
    (f : Lp ℝ 2 μ) : ∀ᵐ x ∂μ, (profileMulA μ hΛ hsupp f) x = x * f x :=
  (mul_memLp hsupp f).coeFn_toLp

theorem profileMulA_isPositive (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : (profileMulA μ hΛ hsupp).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro f g
    change inner ℝ (profileMulA μ hΛ hsupp f) g = inner ℝ f (profileMulA μ hΛ hsupp g)
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [profileMulA_ae μ hΛ hsupp f, profileMulA_ae μ hΛ hsupp g] with x hf hg
    rw [hf, hg]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  · intro f
    change 0 ≤ inner ℝ (profileMulA μ hΛ hsupp f) f
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [profileMulA_ae μ hΛ hsupp f, ae_mem_Icc_of_compl_zero hsupp] with x hf hx
    rw [hf]
    simp only [RCLike.inner_apply, conj_trivial]
    have h1 : f x * (x * f x) = x * (f x) ^ 2 := by ring
    rw [h1]
    exact mul_nonneg hx.1 (sq_nonneg (f x))

theorem profileMulA_norm_le (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) : ‖profileMulA μ hΛ hsupp‖ ≤ Λ :=
  LinearMap.mkContinuous_norm_le _ hΛ.le _

/-- Unit constant vector `v = 1 ∈ L^2(μ)`. -/
noncomputable def profileOne (μ : Measure ℝ) [IsProbabilityMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (1 : ℝ)).toLp _

theorem profileOne_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, profileOne μ x = 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

theorem profileOne_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ‖profileOne μ‖ = 1 := by
  have hsq : ‖profileOne μ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : (∫ x, inner ℝ (profileOne μ x) (profileOne μ x) ∂μ) = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [profileOne_ae μ] with x hx
      rw [hx]; simp
    rw [h1, integral_const, smul_eq_mul, probReal_univ, mul_one]
  nlinarith [norm_nonneg (profileOne μ)]

/-- Constraint operator `B_1 = b P_{v^⊥} : L^2(μ) → v^⊥`. -/
noncomputable def profileB (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Lp ℝ 2 μ →L[ℝ] (ℝ ∙ profileOne μ)ᗮ :=
  b • (ℝ ∙ profileOne μ)ᗮ.orthogonalProjectionOnto

theorem profileB_ker_and_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b) :
    (profileB μ b).ker = ℝ ∙ profileOne μ ∧
    ∀ z ∈ (profileB μ b).kerᗮ, ‖profileB μ b z‖ = b * ‖z‖ := by
  let S : Submodule ℝ (Lp ℝ 2 μ) := ℝ ∙ profileOne μ
  have : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  have hker : (profileB μ b).ker = S := by
    ext f
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, profileB, smul_apply,
      smul_eq_zero, hb.ne', false_or]
    constructor
    · intro h
      have h0 : Sᗮ.starProjection f = 0 := congrArg Subtype.val h
      have hmem : f ∈ Sᗮᗮ := Sᗮ.starProjection_apply_eq_zero_iff.mp h0
      rwa [Submodule.orthogonal_orthogonal] at hmem
    · intro hf
      apply Subtype.ext
      change Sᗮ.starProjection f = 0
      rw [Sᗮ.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hf
  refine ⟨hker, ?_⟩
  intro z hz
  rw [hker] at hz
  change ‖b • Sᗮ.orthogonalProjectionOnto z‖ = b * ‖z‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  congr 1
  change ‖Sᗮ.starProjection z‖ = ‖z‖
  rw [Sᗮ.starProjection_eq_self_iff.mpr hz]

private theorem profile_L2_proj_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hu : u ∈ Ioc 0 Λ) :
    let A1 := profileMulA μ hΛ hsupp
    let Eu := powerThresholdSpace A1 u
    have : CompleteSpace Eu := powerThreshold_complete A1 (profileMulA_isPositive μ hΛ hsupp) u
    ∀ᵐ x ∂μ, (Eu.starProjection (profileOne μ)) x = (Icc u Λ).indicator (fun _ => (1 : ℝ)) x := by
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
  have hEu_le_Su : ∀ f ∈ Eu, ∀ᵐ x ∂μ, x < u → f x = 0 := by
    intro f hf
    obtain ⟨C, hC⟩ := hf
    let m : ℝ → ℝ := fun x => (‖A1‖ + 1)⁻¹ * (‖A1‖ + 1 + u - x)
    have hshift_ae : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, (thresholdShift A1 u g) x = m x * g x := by
      intro g
      unfold thresholdShift
      filter_upwards [Lp.coeFn_smul (‖A1‖ + 1)⁻¹ ((‖A1‖ + 1 + u) • g - A1 g),
        Lp.coeFn_sub ((‖A1‖ + 1 + u) • g) (A1 g),
        Lp.coeFn_smul (‖A1‖ + 1 + u) g, profileMulA_ae μ hΛ hsupp g] with x h1 h2 h3 h4
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 h3
      change ((‖A1‖ + 1)⁻¹ • ((‖A1‖ + 1 + u) • g - A1 g) : Lp ℝ 2 μ) x = m x * g x
      rw [h1, h2, h3, h4]; dsimp only [m]; ring
    have hpow_ae : ∀ n : ℕ, ∀ᵐ x ∂μ, ((thresholdShift A1 u ^ n) f) x = m x ^ n * f x := by
      intro n
      induction n with
      | zero => filter_upwards with x; simp
      | succ n ih =>
        have hstep : (thresholdShift A1 u ^ (n + 1)) f =
            thresholdShift A1 u ((thresholdShift A1 u ^ n) f) := by rw [pow_succ']; rfl
        rw [hstep]
        filter_upwards [hshift_ae ((thresholdShift A1 u ^ n) f), ih] with x h1 h2
        rw [h1, h2, pow_succ']; ring
    have hband_zero : ∀ k : ℕ, ∀ᵐ x ∂μ, x ≤ u - ((k : ℝ) + 1)⁻¹ → f x = 0 := by
      intro k
      let ε : ℝ := ((k : ℝ) + 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (by positivity)
      let r : ℝ := 1 + ε / (‖A1‖ + 1)
      have hr : 1 < r := by
        dsimp only [r]
        have : 0 < ε / (‖A1‖ + 1) := div_pos hε (by positivity)
        linarith
      let S_k : Set ℝ := Iic (u - ε)
      have hint_sq : IntegrableOn (fun x => (f x) ^ 2) S_k μ := by
        have h1 : Integrable (fun x => (f x) ^ 2) μ := by
          have h0 := L2.integrable_inner (𝕜 := ℝ) f f
          refine h0.congr (Eventually.of_forall fun x => ?_)
          simp only [RCLike.inner_apply, conj_trivial, sq]
        exact h1.integrableOn
      have hbound_n : ∀ n : ℕ, r ^ (2 * n) * ∫ x in S_k, (f x) ^ 2 ∂μ ≤ max C 0 ^ 2 := by
        intro n
        have hC_n : ‖(thresholdShift A1 u ^ n) f‖ ^ 2 ≤ max C 0 ^ 2 := by
          have h1 : ‖(thresholdShift A1 u ^ n) f‖ ≤ max C 0 := (hC n).trans (le_max_left C 0)
          nlinarith [norm_nonneg ((thresholdShift A1 u ^ n) f), le_max_right C 0]
        rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hC_n
        have hle_int : r ^ (2 * n) * ∫ x in S_k, (f x) ^ 2 ∂μ ≤
            ∫ x, inner ℝ (((thresholdShift A1 u ^ n) f) x) (((thresholdShift A1 u ^ n) f) x) ∂μ := by
          rw [← integral_const_mul]
          have hsub_le : ∫ x in S_k, r ^ (2 * n) * (f x) ^ 2 ∂μ ≤
              ∫ x in S_k, inner ℝ (((thresholdShift A1 u ^ n) f) x)
                (((thresholdShift A1 u ^ n) f) x) ∂μ := by
            refine setIntegral_mono_ae_restrict (hint_sq.const_mul _)
              (L2.integrable_inner (𝕜 := ℝ) _ _).integrableOn ?_
            filter_upwards [ae_restrict_of_ae (hpow_ae n), ae_restrict_mem measurableSet_Iic]
              with x hx hxS
            rw [hx]
            simp only [RCLike.inner_apply, conj_trivial]
            have hmx : r ≤ m x := by
              dsimp only [r, m]
              have hA1pos : 0 < ‖A1‖ + 1 := by positivity
              have hux : ε ≤ u - x := by
                have : x ≤ u - ε := hxS
                linarith
              have hrew : (‖A1‖ + 1)⁻¹ * (‖A1‖ + 1 + u - x) = 1 + (u - x) / (‖A1‖ + 1) := by
                field_simp [hA1pos.ne']; ring
              rw [hrew]
              have hdiv := div_le_div_of_nonneg_right hux hA1pos.le
              linarith
            have hrn : r ^ (2 * n) ≤ (m x ^ n) ^ 2 := by
              have h1 : r ^ 2 ≤ (m x) ^ 2 := by nlinarith [hr]
              have h2 : (r ^ 2) ^ n ≤ ((m x) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) h1 n
              calc
                r ^ (2 * n) = (r ^ 2) ^ n := pow_mul r 2 n
                _ ≤ ((m x) ^ 2) ^ n := h2
                _ = (m x ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
            have heq_rhs : m x ^ n * f x * (m x ^ n * f x) = (m x ^ n) ^ 2 * (f x) ^ 2 := by ring
            rw [heq_rhs]
            exact mul_le_mul_of_nonneg_right hrn (sq_nonneg _)
          have hset_le : ∫ x in S_k, inner ℝ (((thresholdShift A1 u ^ n) f) x)
              (((thresholdShift A1 u ^ n) f) x) ∂μ ≤
              ∫ x, inner ℝ (((thresholdShift A1 u ^ n) f) x)
                (((thresholdShift A1 u ^ n) f) x) ∂μ :=
            setIntegral_le_integral (L2.integrable_inner (𝕜 := ℝ) _ _)
              (Eventually.of_forall fun x => by
                simp only [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _)
          exact hsub_le.trans hset_le
        exact hle_int.trans hC_n
      have hint_zero : ∫ x in S_k, (f x) ^ 2 ∂μ = 0 := by
        have hnn : 0 ≤ ∫ x in S_k, (f x) ^ 2 ∂μ :=
          setIntegral_nonneg measurableSet_Iic (fun x _ => sq_nonneg _)
        by_contra hne
        have hpos : 0 < ∫ x in S_k, (f x) ^ 2 ∂μ := lt_of_le_of_ne hnn (Ne.symm hne)
        have htend : Tendsto (fun n : ℕ => r ^ (2 * n)) atTop atTop := by
          have h1 : 1 < r ^ 2 := by nlinarith
          have h2 := tendsto_pow_atTop_atTop_of_one_lt h1
          simpa [pow_mul] using h2
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (max C 0 ^ 2 / (∫ x in S_k, (f x) ^ 2 ∂μ) + 1)).exists
        have h1 : max C 0 ^ 2 < r ^ (2 * n) * ∫ x in S_k, (f x) ^ 2 ∂μ := by
          have h2 : max C 0 ^ 2 / (∫ x in S_k, (f x) ^ 2 ∂μ) < r ^ (2 * n) := by linarith
          exact (div_lt_iff₀ hpos).mp h2
        linarith [hbound_n n]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => sq_nonneg (f x)) hint_sq).mp hint_zero
      have hae_imp : ∀ᵐ x ∂μ, x ∈ S_k → (f x) ^ 2 = 0 :=
        (ae_restrict_iff' measurableSet_Iic).mp hae0
      filter_upwards [hae_imp] with x hx hxS
      exact sq_eq_zero_iff.mp (hx hxS)
    filter_upwards [ae_all_iff.mpr hband_zero] with x hx hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hxle : x ≤ u - ((k : ℝ) + 1)⁻¹ := by
      rw [one_div] at hk; linarith
    exact hx k hxle
  have hdiff_orth : ∀ f ∈ Eu, inner ℝ (profileOne μ - chi) f = 0 := by
    intro f hf
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_sub (profileOne μ) chi, profileOne_ae μ, hchi_ae,
      ae_mem_Icc_of_compl_zero hsupp, hEu_le_Su f hf] with x hsub h1 hchi hxI hf0
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h1, hchi]
    simp only [RCLike.inner_apply, conj_trivial]
    by_cases hlt : x < u
    · simp [hf0 hlt]
    · push Not at hlt
      have hmem : x ∈ Icc u Λ := ⟨hlt, hxI.2⟩
      simp [chi_fn, hmem]
  have hproj_eq : Eu.starProjection (profileOne μ) = chi :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hchi_Eu
      (fun y hy => hdiff_orth y hy)
  rw [hproj_eq]
  exact hchi_ae

/-- Exact spectral-mass profile of `profileMulA` at `v = 1` equals `u ↦ μ.real (Icc u Λ)`
for the intrinsic high spectral subspace `powerThresholdSpace A_1 u`. -/
theorem profile_L2_spectralMass (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hu : u ∈ Ioc 0 Λ) :
    let A1 := profileMulA μ hΛ hsupp
    let Eu := powerThresholdSpace A1 u
    have : CompleteSpace Eu := powerThreshold_complete A1 (profileMulA_isPositive μ hΛ hsupp) u
    ‖Eu.starProjection (profileOne μ)‖ ^ 2 = μ.real (Icc u Λ) := by
  intro A1 Eu _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have heq : ∫ x, inner ℝ ((Eu.starProjection (profileOne μ)) x)
      ((Eu.starProjection (profileOne μ)) x) ∂μ =
      ∫ x, (Icc u Λ).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [profile_L2_proj_ae μ hΛ hsupp hu] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, Set.indicator]
    split_ifs <;> simp
  rw [heq, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]

/-- Interior-root attainment on `L^2(μ) × v^⊥`: at any `s ∈ (0, b)` with `F_μ(s) = 1`,
`s` is an actual eigenvalue of `block (profileMulA μ) (profileB μ b)` (Theorem 4.6). -/
theorem profile_L2_interior_eigen (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b s : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hs : 0 < s) (hsb : s < b)
    (hroot : profileF μ b s = 1) :
    ∃ w : Lp ℝ 2 μ × (ℝ ∙ profileOne μ)ᗮ, w ≠ 0 ∧
      block (profileMulA μ hΛ hsupp) (profileB μ b) w = s • w := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  let A1 := profileMulA μ hΛ hsupp
  let B1 := profileB μ b
  let v := profileOne μ
  let u_fn : ℝ → ℝ := fun lam => if 0 ≤ lam then (b ^ 2 - s ^ 2 + s * lam)⁻¹ else 0
  have hu_mem : MemLp u_fn 2 μ := by
    have hm : Measurable u_fn := by
      refine Measurable.ite measurableSet_Ici ?_ measurable_const
      exact (measurable_const.add (measurable_const.mul measurable_id)).inv
    refine MemLp.of_bound hm.aestronglyMeasurable (b ^ 2 - s ^ 2)⁻¹ (Eventually.of_forall fun x => ?_)
    dsimp only [u_fn]
    split_ifs with hx
    · have hpos := profile_denom_pos hs hsb hx
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ hd (by linarith [mul_nonneg hs.le hx])
    · rw [norm_zero]; exact inv_nonneg.mpr hd.le
  let u : Lp ℝ 2 μ := hu_mem.toLp u_fn
  have hu_ae : ∀ᵐ x ∂μ, u x = (b ^ 2 - s ^ 2 + s * x)⁻¹ := by
    filter_upwards [hu_mem.coeFn_toLp, ae_mem_Icc_of_compl_zero hsupp] with x hx hxI
    rw [hx]; simp [u_fn, hxI.1]
  let y : (ℝ ∙ v)ᗮ := s⁻¹ • B1 u
  have hvu : b ^ 2 * inner ℝ v u = 1 := by
    rw [L2.inner_def, ← integral_const_mul, ← hroot]
    unfold profileF
    apply integral_congr_ae
    filter_upwards [profileOne_ae μ, hu_ae] with x h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring
  let S : Submodule ℝ (Lp ℝ 2 μ) := ℝ ∙ v
  have : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  have hB1_adj : ∀ z : Sᗮ, B1.adjoint z = b • (z : Lp ℝ 2 μ) := by
    intro z
    apply ext_inner_right ℝ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ z (b • Sᗮ.orthogonalProjectionOnto f) = inner ℝ (b • (z : Lp ℝ 2 μ)) f
    rw [real_inner_smul_right, real_inner_smul_left]
    congr 1
    change inner ℝ (z : Lp ℝ 2 μ) (Sᗮ.starProjection f) = inner ℝ (z : Lp ℝ 2 μ) f
    have h1 := Sᗮ.starProjection_inner_eq_zero f (z : Lp ℝ 2 μ) z.2
    rw [inner_sub_left, real_inner_comm (z : Lp ℝ 2 μ) f,
      real_inner_comm (z : Lp ℝ 2 μ) (Sᗮ.starProjection f)] at h1
    linarith
  have hP_proj : Sᗮ.starProjection u = u - inner ℝ v u • v := by
    have hmem : u - inner ℝ v u • v ∈ Sᗮ := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, profileOne_norm μ, one_pow, mul_one, sub_self, mul_zero]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    intro z hz
    have hsub : u - (u - inner ℝ v u • v) = inner ℝ v u • v := by abel
    rw [hsub, real_inner_smul_left]
    have hzv : inner ℝ v z = 0 := hz v (Submodule.mem_span_singleton_self v)
    rw [hzv, mul_zero]
  have hrow1 : A1 u + B1.adjoint y = s • u := by
    have hBy : B1.adjoint y = (b ^ 2 / s) • (u - inner ℝ v u • v) := by
      dsimp only [y]
      rw [map_smul, hB1_adj]
      change s⁻¹ • (b • (b • Sᗮ.starProjection u)) = _
      rw [hP_proj, smul_smul, smul_smul]
      congr 1; ring
    rw [hBy]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (A1 u) ((b ^ 2 / s) • (u - inner ℝ v u • v)),
      profileMulA_ae μ hΛ hsupp u,
      Lp.coeFn_smul (b ^ 2 / s) (u - inner ℝ v u • v),
      Lp.coeFn_sub u (inner ℝ v u • v),
      Lp.coeFn_smul (inner ℝ v u) v,
      Lp.coeFn_smul s u, hu_ae, profileOne_ae μ, ae_mem_Icc_of_compl_zero hsupp]
      with x h1 h2 h3 h4 h5 h6 hu1 hv1 hxI
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, hu1, hv1]
    have hden : b ^ 2 - s ^ 2 + s * x ≠ 0 := (profile_denom_pos hs hsb hxI.1).ne'
    have hvu' : b ^ 2 / s * (inner ℝ v u * 1) = 1 / s := by
      have : b ^ 2 * inner ℝ v u = 1 := hvu
      field_simp [hs.ne']; linarith
    have halg : (x + b ^ 2 / s) * (b ^ 2 - s ^ 2 + s * x)⁻¹ - 1 / s =
        s * (b ^ 2 - s ^ 2 + s * x)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero hs.ne' hden)
      have hinv : (b ^ 2 - s ^ 2 + s * x)⁻¹ * (s * (b ^ 2 - s ^ 2 + s * x)) = s := by
        rw [mul_left_comm, inv_mul_cancel₀ hden, mul_one]
      calc
        ((x + b ^ 2 / s) * (b ^ 2 - s ^ 2 + s * x)⁻¹ - 1 / s) * (s * (b ^ 2 - s ^ 2 + s * x))
          = (x + b ^ 2 / s) * ((b ^ 2 - s ^ 2 + s * x)⁻¹ * (s * (b ^ 2 - s ^ 2 + s * x))) -
            (1 / s) * (s * (b ^ 2 - s ^ 2 + s * x)) := by ring
        _ = (x + b ^ 2 / s) * s - (b ^ 2 - s ^ 2 + s * x) := by
            rw [hinv, one_div, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
        _ = s ^ 2 := by field_simp [hs.ne']; ring
        _ = s * ((b ^ 2 - s ^ 2 + s * x)⁻¹ * (s * (b ^ 2 - s ^ 2 + s * x))) := by rw [hinv]; ring
        _ = s * (b ^ 2 - s ^ 2 + s * x)⁻¹ * (s * (b ^ 2 - s ^ 2 + s * x)) := by ring
    calc
      x * (b ^ 2 - s ^ 2 + s * x)⁻¹ + b ^ 2 / s * ((b ^ 2 - s ^ 2 + s * x)⁻¹ - inner ℝ v u * 1)
        = (x + b ^ 2 / s) * (b ^ 2 - s ^ 2 + s * x)⁻¹ - b ^ 2 / s * (inner ℝ v u * 1) := by ring
      _ = (x + b ^ 2 / s) * (b ^ 2 - s ^ 2 + s * x)⁻¹ - 1 / s := by rw [hvu']
      _ = s * (b ^ 2 - s ^ 2 + s * x)⁻¹ := halg
  have hrow2 : B1 u = s • y := by
    dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, inner_zero_right, mul_zero] at hvu
    norm_num at hvu
  refine ⟨(u, y), fun h => hu_ne (congrArg Prod.fst h), ?_⟩
  apply Prod.ext
  · exact hrow1
  · exact hrow2

/-! ### Direct-sum Hilbert-space extremizer helpers (Theorem 4.6) -/

abbrev ProfileFullH (μ : Measure ℝ) :=
  WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))

abbrev ProfileFullV (μ : Measure ℝ) [IsProbabilityMeasure μ] :=
  WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))

private noncomputable def profileFullA (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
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

private noncomputable def profileFullB (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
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

private theorem profileFullA_isPositive (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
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

private theorem profileFullA_norm (μ : Measure ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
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

private theorem profileFullB_ker (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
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

private theorem profileFullB_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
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

private theorem profileFullB_adjoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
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

/-- Direct-sum Hilbert-space extremizer attaining `profileEdge μ b` for ANY probability measure
`μ` on `[0, Λ]` with `μ((0, Λ]) > 0` (Theorem 4.6): adjoins scalar saddle pairs `(0, b)` and `(Λ, b)`
so `‖A‖ = Λ`, `‖B^†‖⁻¹ = b` even when `dim L^2(μ) = 1`, `(0, profileEdge μ b)` is excluded from
`spec(block A B)`, and `profileEdge μ b ∈ spec(block A B)` is attained in both cases. -/
theorem profile_L2_full_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    let Hfull := WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))
    let Vfull := WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))
    ∃ (A : Hfull →L[ℝ] Hfull) (B : Hfull →L[ℝ] Vfull),
      A.IsPositive ∧ ‖A‖ = Λ ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
      (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      profileEdge μ b ∈ spectrum ℝ (block A B) := by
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
  have hattain : profileEdge μ b ∈ spectrum ℝ (block A B) := by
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
      rw [spectrum.mem_iff, isUnit_iff_bijective]
      intro hbij
      have hker0 : (algebraMap ℝ _ (profileEdge μ b) - block A B) w = 0 := by
        change profileEdge μ b • w - block A B w = 0
        rw [hblock_w, sub_self]
      exact hw_ne (hbij.1 (hker0.trans (map_zero _).symm))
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
      rw [spectrum.mem_iff, isUnit_iff_bijective]
      intro hbij
      have hker0 : (algebraMap ℝ _ b - block A B) w = 0 := by
        change b • w - block A B w = 0
        rw [hblock_w, sub_self]
      exact hw_ne (hbij.1 (hker0.trans (map_zero _).symm))
  exact ⟨A, B, hApos, hAnorm, hBgap, hexcl, hattain⟩

private theorem profileFullA_powerThreshold_iff (μ : Measure ℝ) {Λ u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hu : u ∈ Ioc 0 Λ) (p : ProfileFullH μ) :
    p ∈ powerThresholdSpace (profileFullA μ hΛ hsupp) u ↔
      p.ofLp.1 ∈ powerThresholdSpace (profileMulA μ hΛ hsupp) u ∧ p.ofLp.2.ofLp.1 = 0 := by
  let A := profileFullA μ hΛ hsupp
  let A1 := profileMulA μ hΛ hsupp
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  have hA1pos : A1.IsPositive := profileMulA_isPositive μ hΛ hsupp
  have hA1spec := powerThreshold_spec A1 hA1pos hu.1
  let Efull : Submodule ℝ (ProfileFullH μ) :=
    { carrier := {q | q.ofLp.1 ∈ powerThresholdSpace A1 u ∧ q.ofLp.2.ofLp.1 = 0}
      zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
      add_mem' := fun {q r} hq hr => ⟨Submodule.add_mem _ hq.1 hr.1, by
        change q.ofLp.2.ofLp.1 + r.ofLp.2.ofLp.1 = 0; rw [hq.2, hr.2, add_zero]⟩
      smul_mem' := fun c {q} hq => ⟨Submodule.smul_mem _ c hq.1, by
        change c * q.ofLp.2.ofLp.1 = 0; rw [hq.2, mul_zero]⟩ }
  have hE_le : Efull ≤ powerThresholdSpace A u := by
    refine powerThreshold_maximal A hApos hu.1.le Efull ?_ ?_
    · intro q hq
      exact ⟨hA1spec.2.2 q.ofLp.1 hq.1, rfl⟩
    · intro q hq
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      have h1 : u * ‖q.ofLp.1‖ ^ 2 ≤ inner ℝ (A1 q.ofLp.1) q.ofLp.1 := hA1spec.2.1 q.ofLp.1 hq.1
      change u * (‖q.ofLp.1‖ ^ 2 + (‖q.ofLp.2.ofLp.1‖ ^ 2 + ‖q.ofLp.2.ofLp.2‖ ^ 2)) ≤
        inner ℝ (A1 q.ofLp.1) q.ofLp.1 +
          (inner ℝ (0 : ℝ) q.ofLp.2.ofLp.1 + inner ℝ (Λ * q.ofLp.2.ofLp.2) q.ofLp.2.ofLp.2)
      rw [hq.2]
      simp only [norm_zero, zero_pow two_ne_zero, zero_add,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [hu.2, sq_nonneg q.ofLp.2.ofLp.2]
  constructor
  · intro hp
    -- First show the 0-eigenvalue coordinate must vanish by orbit boundedness
    have hp21 : p.ofLp.2.ofLp.1 = 0 := by
      obtain ⟨C, hC⟩ := hp
      let cA : ℝ := ‖A‖ + 1
      have hcA : 0 < cA := by dsimp [cA]; positivity
      let r : ℝ := (cA + u) / cA
      have hr : 1 < r := by
        dsimp [r]; rw [one_lt_div hcA]; linarith [hu.1]
      have hpow_coord : ∀ n : ℕ,
          ((thresholdShift A u ^ n) p).ofLp.2.ofLp.1 = r ^ n * p.ofLp.2.ofLp.1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep : (thresholdShift A u ^ (n + 1)) p =
              thresholdShift A u ((thresholdShift A u ^ n) p) := by rw [pow_succ']; rfl
          rw [hstep]
          change cA⁻¹ * ((cA + u) * ((thresholdShift A u ^ n) p).ofLp.2.ofLp.1 - 0) =
            r ^ (n + 1) * p.ofLp.2.ofLp.1
          rw [ih, pow_succ']
          dsimp [r]; field_simp [hcA.ne']; ring
      by_contra hne
      have habs_pos : 0 < |p.ofLp.2.ofLp.1| := abs_pos.mpr hne
      have htend := tendsto_pow_atTop_atTop_of_one_lt hr
      obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend ((max C 0 + 1) / |p.ofLp.2.ofLp.1|)).exists
      have hcoord_le : |((thresholdShift A u ^ n) p).ofLp.2.ofLp.1| ≤ ‖(thresholdShift A u ^ n) p‖ := by
        have h1 : |((thresholdShift A u ^ n) p).ofLp.2.ofLp.1| ^ 2 ≤
            ‖(thresholdShift A u ^ n) p‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          change |((thresholdShift A u ^ n) p).ofLp.2.ofLp.1| ^ 2 ≤
            ‖((thresholdShift A u ^ n) p).ofLp.1‖ ^ 2 +
              (‖((thresholdShift A u ^ n) p).ofLp.2.ofLp.1‖ ^ 2 +
                ‖((thresholdShift A u ^ n) p).ofLp.2.ofLp.2‖ ^ 2)
          simp only [Real.norm_eq_abs]
          nlinarith [sq_nonneg ‖((thresholdShift A u ^ n) p).ofLp.1‖,
            sq_nonneg |((thresholdShift A u ^ n) p).ofLp.2.ofLp.2|]
        nlinarith [abs_nonneg (((thresholdShift A u ^ n) p).ofLp.2.ofLp.1),
          norm_nonneg ((thresholdShift A u ^ n) p)]
      rw [hpow_coord n, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hr) n)] at hcoord_le
      have hmul := (div_le_iff₀ habs_pos).mp hn
      have hCn : ‖(thresholdShift A u ^ n) p‖ ≤ max C 0 := (hC n).trans (le_max_left C 0)
      linarith
    -- Next lift to F1 = {f | (f, (0, 0)) ∈ powerThresholdSpace A u}
    let F1 : Submodule ℝ (Lp ℝ 2 μ) :=
      { carrier := {f | WithLp.toLp 2 (f, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∈ powerThresholdSpace A u}
        zero_mem' := by
          have h0 : WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
              (0 : ProfileFullH μ) := by
            apply WithLp.ofLp_injective 2; apply Prod.ext
            · rfl
            · apply WithLp.ofLp_injective 2; rfl
          change WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∈ powerThresholdSpace A u
          rw [h0]; exact (powerThresholdSpace A u).zero_mem
        add_mem' := fun {f g} hf hg => by
          have heq : WithLp.toLp 2 (f + g, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
              WithLp.toLp 2 (f, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) +
              WithLp.toLp 2 (g, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
            apply WithLp.ofLp_injective 2; apply Prod.ext
            · rfl
            · apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
          change WithLp.toLp 2 (f + g, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∈ powerThresholdSpace A u
          rw [heq]; exact (powerThresholdSpace A u).add_mem hf hg
        smul_mem' := fun c {f} hf => by
          have heq : WithLp.toLp 2 (c • f, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
              c • WithLp.toLp 2 (f, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
            apply WithLp.ofLp_injective 2; apply Prod.ext
            · rfl
            · apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
          change WithLp.toLp 2 (c • f, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∈ powerThresholdSpace A u
          rw [heq]; exact (powerThresholdSpace A u).smul_mem c hf }
    have hAspec := powerThreshold_spec A hApos hu.1
    have hF1_le : F1 ≤ powerThresholdSpace A1 u := by
      refine powerThreshold_maximal A1 hA1pos hu.1.le F1 ?_ ?_
      · intro f hf
        have hAf := hAspec.2.2 _ hf
        simpa [F1, A, profileFullA] using hAf
      · intro f hf
        have hlow := hAspec.2.1 _ hf
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hlow
        simpa [A, profileFullA] using hlow
    have hp1_mem : p.ofLp.1 ∈ F1 := by
      let e2 : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((0 : ℝ), p.ofLp.2.ofLp.2))
      have he2 : e2 ∈ powerThresholdSpace A u := hE_le ⟨Submodule.zero_mem _, rfl⟩
      have hsub : p - e2 = WithLp.toLp 2 (p.ofLp.1, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change p.ofLp.1 - 0 = p.ofLp.1; abel
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change p.ofLp.2.ofLp.1 - 0 = 0; rw [hp21, sub_zero]
          · change p.ofLp.2.ofLp.2 - p.ofLp.2.ofLp.2 = 0; ring
      have hmem := Submodule.sub_mem (powerThresholdSpace A u) hp he2
      rwa [hsub] at hmem
    exact ⟨hF1_le hp1_mem, hp21⟩
  · intro hp
    exact hE_le hp

private theorem profileFull_exact_profile (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hu : u ∈ Ioc 0 Λ)
    {x : ProfileFullH μ} (hx : x ∈ (profileFullB μ hb).ker) (hxn : ‖x‖ = 1) :
    let : CompleteSpace (powerThresholdSpace (profileFullA μ hΛ hsupp) u) :=
      powerThreshold_complete _ (profileFullA_isPositive μ hΛ hsupp) u
    ‖(powerThresholdSpace (profileFullA μ hΛ hsupp) u).starProjection x‖ ^ 2 = μ.real (Icc u Λ) := by
  intro _
  let A := profileFullA μ hΛ hsupp
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  let Eu := powerThresholdSpace (profileMulA μ hΛ hsupp) u
  let : CompleteSpace Eu := powerThreshold_complete _ (profileMulA_isPositive μ hΛ hsupp) u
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
  let p_u : ProfileFullH μ := WithLp.toLp 2 (Eu.starProjection x.ofLp.1, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  have hp_mem : p_u ∈ powerThresholdSpace A u :=
    (profileFullA_powerThreshold_iff μ hΛ hsupp hu p_u).mpr
      ⟨(Eu.orthogonalProjectionOnto x.ofLp.1).property, rfl⟩
  have hproj_eq : (powerThresholdSpace A u).starProjection x = p_u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem (fun q hq => ?_)
    have hq1 := ((profileFullA_powerThreshold_iff μ hΛ hsupp hu q).mp hq).1
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have horth1 := Eu.starProjection_inner_eq_zero x.ofLp.1 q.ofLp.1 hq1
    change inner ℝ (x.ofLp.1 - Eu.starProjection x.ofLp.1) q.ofLp.1 +
        (inner ℝ (x.ofLp.2.ofLp.1 - 0) q.ofLp.2.ofLp.1 +
         inner ℝ (x.ofLp.2.ofLp.2 - 0) q.ofLp.2.ofLp.2) = 0
    rw [horth1, hx2, hx3]; simp
  rw [hproj_eq, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖Eu.starProjection x.ofLp.1‖ ^ 2 + (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = μ.real (Icc u Λ)
  rw [← hc, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc2, one_mul,
    norm_zero, zero_pow two_ne_zero, add_zero, add_zero]
  exact profile_L2_spectralMass μ hΛ hsupp hu

private theorem profileFull_eigenvector (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    ∃ w : ProfileFullH μ × ProfileFullV μ, w ≠ 0 ∧
      block (profileFullA μ hΛ hsupp) (profileFullB μ hb) w = profileEdge μ b • w := by
  let A := profileFullA μ hΛ hsupp
  let B := profileFullB μ hb
  have hspec_edge := profileEdge_spec μ hsupp hb hpos_mass
  rcases lt_or_eq_of_le hspec_edge.2.1 with hlt | heq
  · have hroot : profileF μ b (profileEdge μ b) = 1 := hspec_edge.2.2.1 hlt
    obtain ⟨⟨u, y⟩, hne, heig⟩ := profile_L2_interior_eigen μ hΛ hsupp hspec_edge.1 hlt hroot
    let w : ProfileFullH μ × ProfileFullV μ :=
      (WithLp.toLp 2 (u, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))),
       WithLp.toLp 2 (y, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))))
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hne
      exact Prod.ext (congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.fst) hw0)
        (congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd) hw0)
    · have h1 : profileMulA μ hΛ hsupp u + (profileB μ b).adjoint y = profileEdge μ b • u :=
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
  · rw [heq]
    let w : ProfileFullH μ × ProfileFullV μ :=
      (WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))),
       WithLp.toLp 2 ((0 : (ℝ ∙ profileOne μ)ᗮ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))))
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      have h1 : (1 : ℝ) = 0 :=
        congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd ∘ WithLp.ofLp ∘ Prod.fst) hw0
      norm_num at h1
    · apply Prod.ext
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

/-- Complete unified Theorem 4.6 sharpness witness on the SAME extended Hilbert-space pair
`(A, B)`: simultaneously establishes positivity, `‖A‖ = Λ`, constraint gap `b` with a nonzero
complementary direction, nontrivial reduced kernel (`ker A ∩ ker B = {0}`), exact intrinsic
spectral-mass profile `‖(powerThresholdSpace A u).starProjection x‖^2 = μ([u, Λ])` on the
extended operator `A` for every `u ∈ (0, Λ]` and unit `x ∈ B.ker`, open-interval exclusion
`(0, profileEdge μ b) ∩ spec(block A B) = ∅`, and an EXPLICIT nonzero block eigenvector at
`profileEdge μ b` in both interior and fallback cases. -/
theorem profile_L2_complete_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    ∃ (A : ProfileFullH μ →L[ℝ] ProfileFullH μ) (B : ProfileFullH μ →L[ℝ] ProfileFullV μ)
      (hApos : A.IsPositive),
      ‖A‖ = Λ ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
      (∃ z ∈ B.kerᗮ, z ≠ 0) ∧
      (∃ x₀ : B.ker, ‖x₀‖ = 1) ∧
      (∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0) ∧
      (∀ u ∈ Ioc 0 Λ, ∀ x ∈ B.ker, ‖x‖ = 1 →
        letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
        ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 = μ.real (Icc u Λ)) ∧
      (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      (∃ w : ProfileFullH μ × ProfileFullV μ, w ≠ 0 ∧ block A B w = profileEdge μ b • w) := by
  let A := profileFullA μ hΛ hsupp
  let B := profileFullB μ hb
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  have hAnorm : ‖A‖ = Λ := profileFullA_norm μ hΛ hsupp
  have hBgap : ∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖ := profileFullB_gap μ hb
  have hBperp_ne : ∃ z ∈ B.kerᗮ, z ≠ 0 := by
    let e1 : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
    refine ⟨e1, ?_, ?_⟩
    · intro p hp
      obtain ⟨_, hp2, hp3⟩ := (profileFullB_ker μ hb p).mp hp
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hp2, hp3]
      simp [e1]
    · intro h0
      have h1 : (1 : ℝ) = 0 := congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd ∘ WithLp.ofLp) h0
      norm_num at h1
  let v0 : ProfileFullH μ := WithLp.toLp 2 (profileOne μ, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  have hv0_ker : v0 ∈ B.ker :=
    (profileFullB_ker μ hb v0).mpr ⟨Submodule.mem_span_singleton_self _, rfl, rfl⟩
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [v0, profileOne_norm μ]
    nlinarith [norm_nonneg v0]
  have hreduced : ∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0 := by
    intro x hx hxne hAx
    obtain ⟨hx1, hx2, hx3⟩ := (profileFullB_ker μ hb x).mp hx
    rw [Submodule.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have hc0 : c ≠ 0 := by
      intro hc_eq
      apply hxne
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rw [← hc, hc_eq, zero_smul]; rfl
      · apply WithLp.ofLp_injective 2
        exact Prod.ext hx2 hx3
    have hA1v : profileMulA μ hΛ hsupp (profileOne μ) = 0 := by
      have h1 : profileMulA μ hΛ hsupp x.ofLp.1 = 0 := congrArg (Prod.fst ∘ WithLp.ofLp) hAx
      rw [← hc, map_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left hc0
    have hae0 : ∀ᵐ lam ∂μ, lam = 0 := by
      have hfn : ∀ᵐ lam ∂μ, (profileMulA μ hΛ hsupp (profileOne μ)) lam = (0 : Lp ℝ 2 μ) lam := by
        rw [hA1v]; exact Eventually.of_forall fun _ => rfl
      filter_upwards [hfn, profileMulA_ae μ hΛ hsupp (profileOne μ), profileOne_ae μ,
        Lp.coeFn_zero ℝ 2 μ] with lam h0 h1 h2 h3
      rw [h1, h2, h3, mul_one] at h0
      exact h0
    have hnull : μ (Ioc 0 Λ) = 0 :=
      measure_mono_null (fun lam hlam => hlam.1.ne') (ae_iff.mp hae0)
    have hreal0 : μ.real (Ioc 0 Λ) = 0 := by simp [Measure.real, hnull]
    linarith
  have hprofile : ∀ u ∈ Ioc 0 Λ, ∀ x ∈ B.ker, ‖x‖ = 1 →
      letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
      ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 = μ.real (Icc u Λ) :=
    fun u hu _ hx hxn => profileFull_exact_profile μ hΛ hsupp hb hu hx hxn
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
    have hanti : AntitoneOn (fun u => μ.real (Icc u Λ)) (Ioc 0 Λ) := fun u1 _ u2 _ h12 =>
      measureReal_mono (fun x hx => ⟨h12.trans hx.1, hx.2⟩)
    have hproj_gap : ∀ u ∈ Ioc 0 Λ,
        letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
        μ.real (Icc u Λ) ≤ (projectionGap B.ker (powerThresholdSpace A u)) ^ 2 := by
      intro u hu
      let : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
      have hgle : Real.sqrt (μ.real (Icc u Λ)) ≤ projectionGap B.ker (powerThresholdSpace A u) := by
        unfold projectionGap
        refine le_csInf ⟨_, ⟨v0, hv0_ker⟩, hv0_norm, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hprofile u hu (x : ProfileFullH μ) x.2 hx
        rw [← h1, Real.sqrt_sq (norm_nonneg _)]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgle 2
      rwa [Real.sq_sqrt measureReal_nonneg] at hsq
    exact profile_intrinsic_exclusion A B hApos ⟨v0, hv0_ker⟩ hv0_norm hb hΛ hs.1 hsb
      (fun z hz => (hBgap z hz).ge) (fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
      hanti hproj_gap htest s ⟨hs.1, le_rfl⟩
  exact ⟨A, B, hApos, hAnorm, hBgap, hBperp_ne, ⟨⟨v0, hv0_ker⟩, hv0_norm⟩, hreduced,
    hprofile, hexcl, profileFull_eigenvector μ hΛ hsupp hb hpos_mass⟩

/-- Direct Theorem 4.6 sharpness instantiation from any left-continuous survival profile `G`:
constructs the extended Hilbert-space operator pair attaining `profileEdge μ b` with exact
intrinsic profile `‖E_u x‖^2 = G u` for every `u ∈ (0, Λ]` and unit `x ∈ B.ker`. -/
theorem profile_complete_from_G {Λ b : ℝ} (hΛ : 0 < Λ) (hb : 0 < b)
    {G : ℝ → ℝ} (hG_range : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (hG_anti : AntitoneOn G (Ioc 0 Λ))
    (hG_left : ∀ u ∈ Ioc 0 Λ, ContinuousWithinAt G (Iic u) u)
    (hG_pos : ∃ u₀ ∈ Ioc 0 Λ, 0 < G u₀) :
    let μ := profileMeasure hG_range hG_anti
    ∃ (hprob : IsProbabilityMeasure μ),
      ∃ (A : ProfileFullH μ →L[ℝ] ProfileFullH μ)
        (B : ProfileFullH μ →L[ℝ] @ProfileFullV μ hprob) (hApos : A.IsPositive),
        ‖A‖ = Λ ∧
        (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
        (∃ z ∈ B.kerᗮ, z ≠ 0) ∧
        (∃ x₀ : B.ker, ‖x₀‖ = 1) ∧
        (∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0) ∧
        (∀ u ∈ Ioc 0 Λ, ∀ x ∈ B.ker, ‖x‖ = 1 →
          letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
          ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 = G u) ∧
        (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
        (∃ w : ProfileFullH μ × @ProfileFullV μ hprob,
          w ≠ 0 ∧ block A B w = profileEdge μ b • w) := by
  intro μ
  obtain ⟨hprob, hsupp, htail⟩ := profileMeasure_spec hΛ hG_range hG_anti hG_left
  have hpos_mass : 0 < μ.real (Ioc 0 Λ) := by
    obtain ⟨u₀, hu₀, hGu₀⟩ := hG_pos
    calc
      (0 : ℝ) < G u₀ := hGu₀
      _ = μ.real (Icc u₀ Λ) := (htail u₀ hu₀).symm
      _ ≤ μ.real (Ioc 0 Λ) := measureReal_mono (fun x hx => ⟨hu₀.1.trans_le hx.1, hx.2⟩)
  obtain ⟨A, B, hApos, hAnorm, hBgap, hBperp_ne, hker_ne, hred, hprof, hexcl, heig⟩ :=
    @profile_L2_complete_witness μ hprob Λ b hΛ hsupp hb hpos_mass
  refine ⟨hprob, A, B, hApos, hAnorm, hBgap, hBperp_ne, hker_ne, hred, ?_, hexcl, heig⟩
  intro u hu x hx hxn
  rw [← htail u hu]
  exact hprof u hu x hx hxn

/-- Exact capped quadratic form on `profileFullA` for every unit vector in `ker(profileFullB)`. -/
private theorem profileFull_cap_energy (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b u : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hu : u ∈ Ioc 0 Λ)
    {x : ProfileFullH μ} (hx : x ∈ (profileFullB μ hb).ker) (hxn : ‖x‖ = 1) :
    inner ℝ (hilbertCap (profileFullA μ hΛ hsupp) (profileFullA_isPositive μ hΛ hsupp) u x) x =
      ∫ lam, min lam u ∂μ := by
  let A := profileFullA μ hΛ hsupp
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  let A1 := profileMulA μ hΛ hsupp
  let Eu := powerThresholdSpace A1 u
  let : CompleteSpace Eu := powerThreshold_complete A1 (profileMulA_isPositive μ hΛ hsupp) u
  let : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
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
  let p_u : ProfileFullH μ := WithLp.toLp 2 (Eu.starProjection x.ofLp.1, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  have hp_mem : p_u ∈ powerThresholdSpace A u :=
    (profileFullA_powerThreshold_iff μ hΛ hsupp hu p_u).mpr
      ⟨(Eu.orthogonalProjectionOnto x.ofLp.1).property, rfl⟩
  have hproj_eq : (powerThresholdSpace A u).starProjection x = p_u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem (fun q hq => ?_)
    have hq1 := ((profileFullA_powerThreshold_iff μ hΛ hsupp hu q).mp hq).1
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have horth1 := Eu.starProjection_inner_eq_zero x.ofLp.1 q.ofLp.1 hq1
    change inner ℝ (x.ofLp.1 - Eu.starProjection x.ofLp.1) q.ofLp.1 +
        (inner ℝ (x.ofLp.2.ofLp.1 - 0) q.ofLp.2.ofLp.1 +
         inner ℝ (x.ofLp.2.ofLp.2 - 0) q.ofLp.2.ofLp.2) = 0
    rw [horth1, hx2, hx3]; simp
  change inner ℝ (A (x - (powerThresholdSpace A u).starProjection x) +
      u • (powerThresholdSpace A u).starProjection x) x = ∫ lam, min lam u ∂μ
  rw [hproj_eq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ (A1 (x.ofLp.1 - Eu.starProjection x.ofLp.1) + u • Eu.starProjection x.ofLp.1) x.ofLp.1 +
      (inner ℝ ((0 : ℝ) + u * 0) x.ofLp.2.ofLp.1 +
       inner ℝ (Λ * (x.ofLp.2.ofLp.2 - 0) + u * 0) x.ofLp.2.ofLp.2) = ∫ lam, min lam u ∂μ
  rw [hx2, hx3, inner_zero_right, inner_zero_right, add_zero, add_zero, ← hc, map_smul,
    ← smul_sub, map_smul, smul_comm u c, ← smul_add, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, hc2, one_mul, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (A1 (profileOne μ - Eu.starProjection (profileOne μ)))
      (u • Eu.starProjection (profileOne μ)),
    profileMulA_ae μ hΛ hsupp (profileOne μ - Eu.starProjection (profileOne μ)),
    Lp.coeFn_sub (profileOne μ) (Eu.starProjection (profileOne μ)),
    Lp.coeFn_smul u (Eu.starProjection (profileOne μ)),
    profileOne_ae μ, profile_L2_proj_ae μ hΛ hsupp hu,
    ae_mem_Icc_of_compl_zero hsupp] with lam hadd hA1 hsub hsmul h1 hproj hlam
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial] at hadd hsub hsmul ⊢
  rw [hadd, hA1, hsub, hsmul, h1, hproj, one_mul]
  by_cases hlt : lam < u
  · have hnot : lam ∉ Icc u Λ := fun h => (not_le_of_gt hlt) h.1
    rw [Set.indicator_of_notMem hnot, sub_zero, mul_one, mul_zero, add_zero, min_eq_left hlt.le]
  · push Not at hlt
    have hmem : lam ∈ Icc u Λ := ⟨hlt, hlam.2⟩
    rw [Set.indicator_of_mem hmem, sub_self, mul_zero, zero_add, mul_one, min_eq_right hlt]

/-- Extended `L^2(μ)` witness that simultaneously attains exact cap energies
`rayleighLower (hilbertCap A hApos t) B.ker = ∫ min(λ, t) dμ` and exact intrinsic spectral masses
`μ([u, Λ])`, with exact norm `Λ`, gap `b`, open-interval exclusion, and endpoint eigenvector. -/
theorem profile_L2_cap_complete_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hΛ : 0 < Λ) (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) (hpos_mass : 0 < μ.real (Ioc 0 Λ)) :
    ∃ (A : ProfileFullH μ →L[ℝ] ProfileFullH μ) (B : ProfileFullH μ →L[ℝ] ProfileFullV μ)
      (hApos : A.IsPositive),
      ‖A‖ = Λ ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
      (∃ z ∈ B.kerᗮ, z ≠ 0) ∧
      (∃ x₀ : B.ker, ‖x₀‖ = 1) ∧
      (∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0) ∧
      (∀ t ∈ Ioc 0 Λ, rayleighLower (hilbertCap A hApos t) B.ker = ∫ lam, min lam t ∂μ) ∧
      (∀ u ∈ Ioc 0 Λ, ∀ x ∈ B.ker, ‖x‖ = 1 →
        letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
        ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 = μ.real (Icc u Λ)) ∧
      IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (profileEdge μ b) ∧
      (∃ w : ProfileFullH μ × ProfileFullV μ, w ≠ 0 ∧ block A B w = profileEdge μ b • w) := by
  let A := profileFullA μ hΛ hsupp
  let B := profileFullB μ hb
  have hApos : A.IsPositive := profileFullA_isPositive μ hΛ hsupp
  have hAnorm : ‖A‖ = Λ := profileFullA_norm μ hΛ hsupp
  have hBgap : ∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖ := profileFullB_gap μ hb
  let v0 : ProfileFullH μ := WithLp.toLp 2 (profileOne μ, WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  have hv0_ker : v0 ∈ B.ker :=
    (profileFullB_ker μ hb v0).mpr ⟨Submodule.mem_span_singleton_self _, rfl, rfl⟩
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [v0, profileOne_norm μ]
    nlinarith [norm_nonneg v0]
  have hcap : ∀ t ∈ Ioc 0 Λ, rayleighLower (hilbertCap A hApos t) B.ker = ∫ lam, min lam t ∂μ := by
    intro t ht
    apply le_antisymm
    · refine (rayleigh_lower_glb (hilbertCap A hApos t) B.ker ⟨v0, hv0_ker⟩ hv0_norm).1 ?_
      exact ⟨⟨v0, hv0_ker⟩, hv0_norm, profileFull_cap_energy μ hΛ hsupp hb ht hv0_ker hv0_norm⟩
    · refine (rayleigh_lower_glb (hilbertCap A hApos t) B.ker ⟨v0, hv0_ker⟩ hv0_norm).2 ?_
      rintro _ ⟨x, hxn, rfl⟩
      exact (profileFull_cap_energy μ hΛ hsupp hb ht x.2 hxn).ge
  obtain ⟨hBperp_ne, hred, hprof, hexcl, heig⟩ :
      (∃ z ∈ B.kerᗮ, z ≠ 0) ∧
      (∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0) ∧
      (∀ u ∈ Ioc 0 Λ, ∀ x ∈ B.ker, ‖x‖ = 1 →
        letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
        ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 = μ.real (Icc u Λ)) ∧
      (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      (∃ w : ProfileFullH μ × ProfileFullV μ, w ≠ 0 ∧ block A B w = profileEdge μ b • w) := by
    refine ⟨?_, ?_, fun u hu _ hx hxn => profileFull_exact_profile μ hΛ hsupp hb hu hx hxn,
      ?_, profileFull_eigenvector μ hΛ hsupp hb hpos_mass⟩
    · let e1 : ProfileFullH μ := WithLp.toLp 2 ((0 : Lp ℝ 2 μ), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
      refine ⟨e1, fun p hp => ?_, fun h0 => by
        have h1 : (1 : ℝ) = 0 := congrArg (Prod.fst ∘ WithLp.ofLp ∘ Prod.snd ∘ WithLp.ofLp) h0
        norm_num at h1⟩
      obtain ⟨_, hp2, hp3⟩ := (profileFullB_ker μ hb p).mp hp
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hp2, hp3]; simp [e1]
    · intro x hx hxne hAx
      obtain ⟨hx1, hx2, hx3⟩ := (profileFullB_ker μ hb x).mp hx
      rw [Submodule.mem_span_singleton] at hx1
      obtain ⟨c, hc⟩ := hx1
      have hc0 : c ≠ 0 := by
        intro hc_eq; apply hxne; apply WithLp.ofLp_injective 2; apply Prod.ext
        · rw [← hc, hc_eq, zero_smul]; rfl
        · apply WithLp.ofLp_injective 2; exact Prod.ext hx2 hx3
      have hA1v : profileMulA μ hΛ hsupp (profileOne μ) = 0 := by
        have h1 : profileMulA μ hΛ hsupp x.ofLp.1 = 0 := congrArg (Prod.fst ∘ WithLp.ofLp) hAx
        rw [← hc, map_smul] at h1
        exact (smul_eq_zero.mp h1).resolve_left hc0
      have hae0 : ∀ᵐ lam ∂μ, lam = 0 := by
        have hfn : ∀ᵐ lam ∂μ, (profileMulA μ hΛ hsupp (profileOne μ)) lam = (0 : Lp ℝ 2 μ) lam := by
          rw [hA1v]; exact Eventually.of_forall fun _ => rfl
        filter_upwards [hfn, profileMulA_ae μ hΛ hsupp (profileOne μ), profileOne_ae μ,
          Lp.coeFn_zero ℝ 2 μ] with lam h0 h1 h2 h3
        rw [h1, h2, h3, mul_one] at h0; exact h0
      have hnull : μ (Ioc 0 Λ) = 0 :=
        measure_mono_null (fun lam hlam => hlam.1.ne') (ae_iff.mp hae0)
      have hreal0 : μ.real (Ioc 0 Λ) = 0 := by simp [Measure.real, hnull]
      linarith
    · intro s hs
      have hspec_edge := profileEdge_spec μ hsupp hb hpos_mass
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
      have hanti : AntitoneOn (fun u => μ.real (Icc u Λ)) (Ioc 0 Λ) := fun u1 _ u2 _ h12 =>
        measureReal_mono (fun x hx => ⟨h12.trans hx.1, hx.2⟩)
      have hproj_gap : ∀ u ∈ Ioc 0 Λ,
          letI : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
          μ.real (Icc u Λ) ≤ (projectionGap B.ker (powerThresholdSpace A u)) ^ 2 := by
        intro u hu
        let : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hApos u
        have hgle : Real.sqrt (μ.real (Icc u Λ)) ≤ projectionGap B.ker (powerThresholdSpace A u) := by
          unfold projectionGap
          refine le_csInf ⟨_, ⟨v0, hv0_ker⟩, hv0_norm, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          have h1 := profileFull_exact_profile μ hΛ hsupp hb hu x.2 hx
          rw [← h1, Real.sqrt_sq (norm_nonneg _)]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgle 2
        rwa [Real.sq_sqrt measureReal_nonneg] at hsq
      exact profile_intrinsic_exclusion A B hApos ⟨v0, hv0_ker⟩ hv0_norm hb hΛ hs.1 hsb
        (fun z hz => (hBgap z hz).ge) (fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
        hanti hproj_gap htest s ⟨hs.1, le_rfl⟩
  have hmem : profileEdge μ b ∈ spectrum ℝ (block A B) := by
    obtain ⟨w, hw_ne, hw_eq⟩ := heig
    intro hinv
    have hker : (algebraMap ℝ _ (profileEdge μ b) - block A B) w = 0 := by
      change profileEdge μ b • w - block A B w = 0
      rw [hw_eq, sub_self]
    have h0 : w = 0 := by
      have h1 := congrArg (fun f => f w) (hinv.unit.inv_mul)
      change (hinv.unit⁻¹).val ((algebraMap ℝ _ (profileEdge μ b) - block A B) w) = w at h1
      rw [hker, map_zero] at h1
      exact h1.symm
    exact hw_ne h0
  refine ⟨A, B, hApos, hAnorm, hBgap, hBperp_ne, ⟨⟨v0, hv0_ker⟩, hv0_norm⟩, hred, hcap, hprof,
    ⟨⟨(profileEdge_spec μ hsupp hb hpos_mass).1, hmem⟩,
      fun s hs => le_of_not_gt (fun hlt => hexcl s ⟨hs.1, hlt⟩ hs.2)⟩, heig⟩

end Saddle
