module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ArithmeticCertificates

Formalization of the Appendix B floating-point kernel-model error derivation and
machine-precision conversion from Proposition 3.1 (`prop:finite-known`) in
*Repeated Lanczos eigenvectors as reflections in Plato's cave*:
1. Exact `6 g_*` normalization polynomial bounds (`0 ≤ g_* ≤ 1/99`, `0 ≤ u ≤ g_*`),
2. Coefficient-growth induction (`β_j ≤ 4 j a`, `‖w_j‖ ≤ 5 j a`, `|α_j| ≤ 6 j a`,
   `‖z_j‖ ≤ 7 j a`),
3. Kernel residual (`22.05 j ε a`), local orthogonality (`29.15 j ε a`),
   normalization ratio (`1.0076 ε`), normalized residual (`32 j ε a`),
   adjacent-product (`p ≤ 30 k ε a`), `μ² ≤ 2048 k³ (k + 1) ε² a²`, and the
   explicit *a priori* admissible certificate
   `δ_k = 64 k² (1 + 4 √(2/3) k (k + 1)) ε a`.
-/

@[expose] public section

namespace PlatosCave

section NormalizationPolynomials

/-- Appendix B upper normalization polynomial identity and nonnegativity on `0 ≤ g_* ≤ 1/99`:
`(1 + 6 g_*)(1 - g_*)³ - (1 + g_*)² = g_*(1 - 16 g_* + 17 g_*² - 6 g_*³) ≥ 0`. -/
theorem norm_upper_poly {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 99) :
    (1 + 6 * g) * (1 - g) ^ 3 - (1 + g) ^ 2 = g * (1 - 16 * g + 17 * g ^ 2 - 6 * g ^ 3) ∧
    0 ≤ (1 + 6 * g) * (1 - g) ^ 3 - (1 + g) ^ 2 := by
  have hid : (1 + 6 * g) * (1 - g) ^ 3 - (1 + g) ^ 2 =
      g * (1 - 16 * g + 17 * g ^ 2 - 6 * g ^ 3) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hinner : 0 ≤ 1 - 16 * g + 17 * g ^ 2 - 6 * g ^ 3 := by
    have hg2 : g ^ 2 ≤ (1 / 99) ^ 2 := by nlinarith
    have hg3 : g ^ 3 ≤ (1 / 99) ^ 3 := by nlinarith
    nlinarith
  exact mul_nonneg hg0 hinner

/-- Appendix B lower normalization polynomial identity and nonnegativity on `0 ≤ g_*`:
`(1 - g_*)² - (1 - 6 g_*)(1 + g_*)³ = g_*(1 + 16 g_* + 17 g_*² + 6 g_*³) ≥ 0`. -/
theorem norm_lower_poly {g : ℝ} (hg0 : 0 ≤ g) :
    (1 - g) ^ 2 - (1 - 6 * g) * (1 + g) ^ 3 = g * (1 + 16 * g + 17 * g ^ 2 + 6 * g ^ 3) ∧
    0 ≤ (1 - g) ^ 2 - (1 - 6 * g) * (1 + g) ^ 3 := by
  have hid : (1 - g) ^ 2 - (1 - 6 * g) * (1 + g) ^ 3 =
      g * (1 + 16 * g + 17 * g ^ 2 + 6 * g ^ 3) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  positivity

/-- Appendix B endpoint enclosure for `‖q̂‖²` under sequential floating-point normalization:
if `0 ≤ u ≤ g ≤ 1/99`, then
`1 - 6 g ≤ (1 - u)² / ((1 + g)(1 + u)²) ≤ (1 + u)² / ((1 - g)(1 - u)²) ≤ 1 + 6 g`. -/
theorem norm_sq_six_g_enclosure {u g : ℝ} (hu0 : 0 ≤ u) (hug : u ≤ g) (hg1 : g ≤ 1 / 99) :
    1 - 6 * g ≤ (1 - u) ^ 2 / ((1 + g) * (1 + u) ^ 2) ∧
    (1 + u) ^ 2 / ((1 - g) * (1 - u) ^ 2) ≤ 1 + 6 * g := by
  have hg0 : 0 ≤ g := hu0.trans hug
  have h1mg_pos : 0 < 1 - g := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have h1pg_pos : 0 < 1 + g := by linarith
  have h1pu_pos : 0 < 1 + u := by linarith
  constructor
  · have hden : 0 < (1 + g) * (1 + u) ^ 2 := mul_pos h1pg_pos (pow_pos h1pu_pos 2)
    rw [le_div_iff₀ hden]
    have hlow := (norm_lower_poly hg0).2
    have hmono1 : (1 - g) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
    have hmono2 : (1 + u) ^ 2 ≤ (1 + g) ^ 2 := by nlinarith
    have h1m6g : 0 ≤ 1 - 6 * g := by linarith
    have hstep : (1 - 6 * g) * ((1 + g) * (1 + u) ^ 2) ≤ (1 - 6 * g) * (1 + g) ^ 3 := by
      have : (1 + g) * (1 + u) ^ 2 ≤ (1 + g) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left this h1m6g
    linarith
  · have hden : 0 < (1 - g) * (1 - u) ^ 2 := mul_pos h1mg_pos (pow_pos h1mu_pos 2)
    rw [div_le_iff₀ hden]
    have hup := (norm_upper_poly hg0 hg1).2
    have hmono1 : (1 + u) ^ 2 ≤ (1 + g) ^ 2 := by nlinarith
    have hmono2 : (1 - g) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
    have h1p6g : 0 ≤ 1 + 6 * g := by linarith
    have hstep : (1 + 6 * g) * (1 - g) ^ 3 ≤ (1 + 6 * g) * ((1 - g) * (1 - u) ^ 2) := by
      have : (1 - g) ^ 3 ≤ (1 - g) * (1 - u) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this h1p6g
    linarith

end NormalizationPolynomials

section KernelGrowthAndCertificate

/-- Helper: `h = √(1 + ε) ≤ 1 + ε / 2 < 1.005` for `0 ≤ ε ≤ 1 / 100`. -/
lemma sqrt_one_add_eps_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100) :
    Real.sqrt (1 + ε) ≤ 1 + ε / 2 ∧ Real.sqrt (1 + ε) ≤ 1.005 := by
  have hle : Real.sqrt (1 + ε) ≤ 1 + ε / 2 := by
    have hsq : 1 + ε ≤ (1 + ε / 2) ^ 2 := by nlinarith
    calc Real.sqrt (1 + ε) ≤ Real.sqrt ((1 + ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + ε / 2 := Real.sqrt_sq (by linarith)
  exact ⟨hle, by linarith⟩

/-- Coefficient-growth step inequality (Appendix B, line 533):
if `0 ≤ ε ≤ 1/100` and `h = √(1 + ε)`, then
`(1 + 2 ε)(1 + 5 ε)(1 + ε) h ≤ 1 + 10 ε` and `(1 + 2 ε)(1 + 5 ε)(1 + ε)² h ≤ 2`. -/
lemma kernel_growth_factors {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100) :
    (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) * Real.sqrt (1 + ε) ≤ 1 + 10 * ε ∧
    (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 * Real.sqrt (1 + ε) ≤ 2 := by
  have hh := (sqrt_one_add_eps_bounds hε0 hε1).1
  have hpos1 : 0 ≤ (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) := by positivity
  have hpos2 : 0 ≤ (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 := by positivity
  constructor
  · have h1 : (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) * Real.sqrt (1 + ε) ≤
        (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) * (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left hh hpos1
    have hpoly : (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) * (1 + ε / 2) ≤ 1 + 10 * ε := by
      have hε2 : ε ^ 2 ≤ ε / 100 := by nlinarith
      have hε3 : ε ^ 3 ≤ ε / 10000 := by nlinarith
      have hε4 : ε ^ 4 ≤ ε / 1000000 := by nlinarith
      nlinarith
    exact h1.trans hpoly
  · have h1 : (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 * Real.sqrt (1 + ε) ≤
        (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 * (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left hh hpos2
    have hpoly : (1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 * (1 + ε / 2) ≤ 2 := by
      have : 1 + 2 * ε ≤ 1.02 := by linarith
      have : 1 + 5 * ε ≤ 1.05 := by linarith
      have : 1 + ε ≤ 1.01 := by linarith
      have : 1 + ε / 2 ≤ 1.005 := by linarith
      have hA : (1 + 2 * ε) * (1 + 5 * ε) ≤ 1.02 * 1.05 := by nlinarith
      have hB : (1 + ε) ^ 2 * (1 + ε / 2) ≤ 1.01 ^ 2 * 1.005 := by nlinarith
      nlinarith
    exact h1.trans hpoly

/-- **Appendix B coefficient-growth induction** (`β_j ≤ 4 j a`, `‖w_j‖ ≤ 5 j a`,
`|α_j| ≤ 6 j a`, `‖z_j‖ ≤ 7 j a` for `1 ≤ j ≤ k`):
assuming `k ≥ 1`, `a > 0`, `0 ≤ ε ≤ 1 / (100 k)`, `β 0 = 0`, and for each `1 ≤ j ≤ k`
the kernel inequalities hold, all four growth bounds hold simultaneously. -/
theorem kernel_coefficient_growth {k : ℕ} (hk : 1 ≤ k) {a ε : ℝ}
    (ha : 0 < a) (hε0 : 0 ≤ ε) (hεk : ε ≤ 1 / (100 * (k : ℝ)))
    (β wNorm αAbs zNorm : ℕ → ℝ) (hβ0 : β 0 = 0)
    (hβ_nn : ∀ j, 0 ≤ β j)
    (hw : ∀ j, 1 ≤ j → j ≤ k →
      wNorm j ≤ (1 + ε) ^ 2 * Real.sqrt (1 + ε) * a + (1 + ε) * Real.sqrt (1 + ε) * β (j - 1))
    (hz : ∀ j, 1 ≤ j → j ≤ k → zNorm j ≤ (1 + 5 * ε) * wNorm j)
    (hβ : ∀ j, 1 ≤ j → j ≤ k → β j ≤ (1 + 2 * ε) * zNorm j)
    (hα : ∀ j, 1 ≤ j → j ≤ k → αAbs j ≤ (1 + ε) * Real.sqrt (1 + ε) * wNorm j) :
    (∀ j, j ≤ k → β j ≤ 4 * (j : ℝ) * a) ∧
    (∀ j, 1 ≤ j → j ≤ k → wNorm j ≤ 5 * (j : ℝ) * a ∧
      αAbs j ≤ 6 * (j : ℝ) * a ∧ zNorm j ≤ 7 * (j : ℝ) * a) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε1 : ε ≤ 1 / 100 := by
    have : (100 : ℝ) ≤ 100 * (k : ℝ) := by linarith
    calc ε ≤ 1 / (100 * (k : ℝ)) := hεk
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) this
  obtain ⟨hf1, hf2⟩ := kernel_growth_factors hε0 hε1
  have hβ_bound : ∀ j, j ≤ k → β j ≤ 4 * (j : ℝ) * a := by
    intro j
    induction j with
    | zero => intro _; simp [hβ0]
    | succ j ih =>
      intro hjk
      have h1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hrec : β (j + 1) ≤ (1 + 10 * ε) * β j + 2 * a := by
        have hwj := hw (j + 1) h1 hjk
        have hzj := hz (j + 1) h1 hjk
        have hβj := hβ (j + 1) h1 hjk
        have hcomb : β (j + 1) ≤ (1 + 2 * ε) * (1 + 5 * ε) *
            ((1 + ε) ^ 2 * Real.sqrt (1 + ε) * a + (1 + ε) * Real.sqrt (1 + ε) * β j) := by
          have h12 : 0 ≤ 1 + 2 * ε := by linarith
          have h15 : 0 ≤ 1 + 5 * ε := by linarith
          calc β (j + 1) ≤ (1 + 2 * ε) * zNorm (j + 1) := hβj
            _ ≤ (1 + 2 * ε) * ((1 + 5 * ε) * wNorm (j + 1)) :=
                mul_le_mul_of_nonneg_left hzj h12
            _ = (1 + 2 * ε) * (1 + 5 * ε) * wNorm (j + 1) := by ring
            _ ≤ (1 + 2 * ε) * (1 + 5 * ε) *
                ((1 + ε) ^ 2 * Real.sqrt (1 + ε) * a + (1 + ε) * Real.sqrt (1 + ε) * β j) :=
                mul_le_mul_of_nonneg_left hwj (mul_nonneg h12 h15)
        have hβj_nn : 0 ≤ β j := hβ_nn j
        have hA : (1 + 2 * ε) * (1 + 5 * ε) * ((1 + ε) ^ 2 * Real.sqrt (1 + ε) * a) ≤ 2 * a := by
          have : (1 + 2 * ε) * (1 + 5 * ε) * ((1 + ε) ^ 2 * Real.sqrt (1 + ε) * a) =
              ((1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) ^ 2 * Real.sqrt (1 + ε)) * a := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hf2 ha.le
        have hB : (1 + 2 * ε) * (1 + 5 * ε) * ((1 + ε) * Real.sqrt (1 + ε) * β j) ≤
            (1 + 10 * ε) * β j := by
          have : (1 + 2 * ε) * (1 + 5 * ε) * ((1 + ε) * Real.sqrt (1 + ε) * β j) =
              ((1 + 2 * ε) * (1 + 5 * ε) * (1 + ε) * Real.sqrt (1 + ε)) * β j := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hf1 hβj_nn
        linarith
      have hih := ih (by omega)
      have hj_le_k : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have hεj : ε * (j : ℝ) ≤ 1 / 100 := by
        have hk_pos : (0 : ℝ) < k := by linarith
        have hmul : ε * (100 * (k : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hεk (by positivity : (0 : ℝ) ≤ 100 * (k : ℝ))
          rwa [one_div_mul_cancel (by positivity)] at this
        have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have hstep : (1 + 10 * ε) * β j ≤ (1 + 10 * ε) * (4 * (j : ℝ) * a) :=
        mul_le_mul_of_nonneg_left hih (by linarith)
      push_cast
      nlinarith
  refine ⟨hβ_bound, fun j hj1 hjk => ?_⟩
  have hh := (sqrt_one_add_eps_bounds hε0 hε1).2
  have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  have hβ_prev : β (j - 1) ≤ 4 * ((j : ℝ) - 1) * a := by
    rw [← hjm1]; exact hβ_bound (j - 1) (by omega)
  have hj1_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h1e_le : (1 + ε) * Real.sqrt (1 + ε) ≤ 1.01 * 1.005 := by
    have : 0 ≤ Real.sqrt (1 + ε) := Real.sqrt_nonneg _
    nlinarith
  have h1e2_le : (1 + ε) ^ 2 * Real.sqrt (1 + ε) ≤ 1.01 ^ 2 * 1.005 := by
    have : 0 ≤ Real.sqrt (1 + ε) := Real.sqrt_nonneg _
    have hsq : (1 + ε) ^ 2 ≤ 1.01 ^ 2 := by nlinarith
    nlinarith
  have hw_le : wNorm j ≤ 5 * (j : ℝ) * a := by
    have hwj := hw j hj1 hjk
    have h1 : (1 + ε) ^ 2 * Real.sqrt (1 + ε) * a ≤ 1.01 ^ 2 * 1.005 * a :=
      mul_le_mul_of_nonneg_right h1e2_le ha.le
    have h2 : (1 + ε) * Real.sqrt (1 + ε) * β (j - 1) ≤
        (1.01 * 1.005) * (4 * ((j : ℝ) - 1) * a) := by
      calc (1 + ε) * Real.sqrt (1 + ε) * β (j - 1)
          ≤ (1 + ε) * Real.sqrt (1 + ε) * (4 * ((j : ℝ) - 1) * a) :=
              mul_le_mul_of_nonneg_left hβ_prev (by positivity)
        _ ≤ (1.01 * 1.005) * (4 * ((j : ℝ) - 1) * a) :=
              mul_le_mul_of_nonneg_right h1e_le (by nlinarith)
    nlinarith
  have hα_le : αAbs j ≤ 6 * (j : ℝ) * a := by
    have hαj := hα j hj1 hjk
    calc αAbs j ≤ (1 + ε) * Real.sqrt (1 + ε) * wNorm j := hαj
      _ ≤ (1 + ε) * Real.sqrt (1 + ε) * (5 * (j : ℝ) * a) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ (1.01 * 1.005) * (5 * (j : ℝ) * a) :=
          mul_le_mul_of_nonneg_right h1e_le (by positivity)
      _ ≤ 6 * (j : ℝ) * a := by nlinarith
  have hz_le : zNorm j ≤ 7 * (j : ℝ) * a := by
    have hzj := hz j hj1 hjk
    calc zNorm j ≤ (1 + 5 * ε) * wNorm j := hzj
      _ ≤ (1 + 5 * ε) * (5 * (j : ℝ) * a) := mul_le_mul_of_nonneg_left hw_le (by linarith)
      _ ≤ 1.05 * (5 * (j : ℝ) * a) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 7 * (j : ℝ) * a := by nlinarith
  exact ⟨hw_le, hα_le, hz_le⟩

/-- Normalization ratio bound (Appendix B, line 537):
if `|d₁² - 1| ≤ ε` and `|d₂² - 1| ≤ ε` (`d₁, d₂ > 0`, `0 ≤ ε ≤ 1/100`), then
`d₁ ≥ √0.99`, `d₁ * d₂ ≥ 0.99`, and `|d₂ / d₁ - 1| ≤ 1.0076 * ε`. -/
theorem normalization_ratio_bound {d₁ d₂ ε : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (h1 : |d₁ ^ 2 - 1| ≤ ε) (h2 : |d₂ ^ 2 - 1| ≤ ε) :
    Real.sqrt 0.99 ≤ d₁ ∧
    0.99 ≤ d₁ * d₂ ∧
    |d₂ / d₁ - 1| ≤ 1.0076 * ε := by
  have hd₁_lo : 1 - ε ≤ d₁ ^ 2 := by linarith [(abs_le.mp h1).1]
  have hd₁_hi : d₁ ^ 2 ≤ 1 + ε := by linarith [(abs_le.mp h1).2]
  have hd₂_lo : 1 - ε ≤ d₂ ^ 2 := by linarith [(abs_le.mp h2).1]
  have hd₂_hi : d₂ ^ 2 ≤ 1 + ε := by linarith [(abs_le.mp h2).2]
  have hsqrt : Real.sqrt 0.99 ≤ d₁ := by
    have h99 : (0.99 : ℝ) ≤ d₁ ^ 2 := by linarith
    calc Real.sqrt 0.99 ≤ Real.sqrt (d₁ ^ 2) := Real.sqrt_le_sqrt h99
      _ = d₁ := Real.sqrt_sq hd₁.le
  have hprod : 0.99 ≤ d₁ * d₂ := by
    have hsq : (0.99 : ℝ) ^ 2 ≤ (d₁ * d₂) ^ 2 := by
      rw [mul_pow]
      have h1' : (0.99 : ℝ) ≤ d₁ ^ 2 := by linarith
      have h2' : (0.99 : ℝ) ≤ d₂ ^ 2 := by linarith
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hd₁.le hd₂.le)
  have hratio : |d₂ / d₁ - 1| ≤ 1.0076 * ε := by
    rw [abs_le]
    have hup : d₂ / d₁ ≤ 1 + 1.0076 * ε := by
      have hsq : (d₂ / d₁) ^ 2 ≤ (1 + 1.0076 * ε) ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos hd₁ 2)]
        have hpoly : 1 + ε ≤ (1 + 1.0076 * ε) ^ 2 * (1 - ε) := by
          have hε2 : ε ^ 2 ≤ ε / 100 := by nlinarith
          have hε3 : ε ^ 3 ≤ ε / 10000 := by nlinarith
          nlinarith
        nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    have hlo : 1 - 1.0076 * ε ≤ d₂ / d₁ := by
      have hsq : (1 - 1.0076 * ε) ^ 2 ≤ (d₂ / d₁) ^ 2 := by
        rw [div_pow, le_div_iff₀ (pow_pos hd₁ 2)]
        have hpoly : (1 - 1.0076 * ε) ^ 2 * (1 + ε) ≤ 1 - ε := by
          have hε2 : ε ^ 2 ≤ ε / 100 := by nlinarith
          have hε3 : ε ^ 3 ≤ ε / 10000 := by nlinarith
          nlinarith
        nlinarith
      exact le_of_sq_le_sq hsq (div_nonneg hd₂.le hd₁.le)
    exact ⟨by linarith, by linarith⟩
  exact ⟨hsqrt, hprod, hratio⟩

/-- **Appendix B explicit *a priori* certificate assembly** (Proposition 3.1, lines 534–543):
combining the raw residual bound `22.05 j ε a`, local-orthogonality bound `29.15 j ε a`,
normalization ratio `1.0076 ε`, `d_j ≥ √0.99`, and `d_j d_{j+1} ≥ 0.99` yields:
1. Raw bounds `((12 + 10 h) j - (2 - ε) h) ε a ≤ 22.05 j ε a` and
   `(6 + 17 h + 6 h²) j ε a ≤ 29.15 j ε a`,
2. Normalized bounds `f ≤ 32 k ε a` and `p ≤ 30 k ε a`,
3. `μ² = 4 k p² + 2 k (k - 1) f² ≤ 2048 k³ (k + 1) ε² a²`,
4. Explicit *a priori* admissible certificate:
   `2 k f + 4 k √((4 k² + 3 k - 1) / 3) μ ≤ 64 k² (1 + 4 √(2 / 3) k (k + 1)) ε a`. -/
theorem apriori_certificate_constant {k : ℕ} (hk : 1 ≤ k) {a ε f p : ℝ}
    (ha : 0 < a) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hf0 : 0 ≤ f) (hp0 : 0 ≤ p)
    (hf : f ≤ 22.05 * (k : ℝ) * ε * a / Real.sqrt 0.99 +
      8 * (k : ℝ) * a * (1.0076 * ε))
    (hp : p ≤ 29.15 * (k : ℝ) * ε * a / 0.99) :
    let h := Real.sqrt (1 + ε)
    let μ := Real.sqrt (4 * (k : ℝ) * p ^ 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2)
    -- (1) Raw kernel constants
    (∀ j : ℕ, 1 ≤ j →
      ε * a * ((12 + 10 * h) * (j : ℝ) - (2 - ε) * h) ≤ 22.05 * (j : ℝ) * ε * a ∧
      ε * (j : ℝ) * a * (6 + 17 * h + 6 * h ^ 2) ≤ 29.15 * (j : ℝ) * ε * a) ∧
    -- (2) Normalized `f` and `p`
    f ≤ 32 * (k : ℝ) * ε * a ∧
    p ≤ 30 * (k : ℝ) * ε * a ∧
    -- (3) `μ²` bound
    4 * (k : ℝ) * p ^ 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2 ≤
      2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2 ∧
    -- (4) Explicit *a priori* certificate `δ_k` from Proposition 3.1
    2 * (k : ℝ) * f + 4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * μ ≤
      64 * (k : ℝ) ^ 2 * (1 + 4 * Real.sqrt (2 / 3) * (k : ℝ) * ((k : ℝ) + 1)) * ε * a := by
  intro h μ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hh_le : h ≤ 1.005 := (sqrt_one_add_eps_bounds hε0 hε1).2
  have hh_sq : h ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  -- (1) Raw constants
  have hraw : ∀ j : ℕ, 1 ≤ j →
      ε * a * ((12 + 10 * h) * (j : ℝ) - (2 - ε) * h) ≤ 22.05 * (j : ℝ) * ε * a ∧
      ε * (j : ℝ) * a * (6 + 17 * h + 6 * h ^ 2) ≤ 29.15 * (j : ℝ) * ε * a := by
    intro j hj
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hεa : 0 ≤ ε * a := mul_nonneg hε0 ha.le
    constructor
    · have h1 : (12 + 10 * h) * (j : ℝ) - (2 - ε) * h ≤ 22.05 * (j : ℝ) := by nlinarith
      nlinarith
    · have h2 : 6 + 17 * h + 6 * h ^ 2 ≤ 29.15 := by nlinarith [hh_sq]
      have hεja : 0 ≤ ε * (j : ℝ) * a := by positivity
      nlinarith
  -- (2) Normalized `f` and `p`
  have hs99_ge : (0.99 : ℝ) ≤ Real.sqrt 0.99 := by
    have hsq : (0.99 : ℝ) ^ 2 ≤ 0.99 := by norm_num
    calc (0.99 : ℝ) = Real.sqrt ((0.99 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 0.99 := Real.sqrt_le_sqrt hsq
  have hf_le : f ≤ 32 * (k : ℝ) * ε * a := by
    have hdiv : 22.05 * (k : ℝ) * ε * a / Real.sqrt 0.99 ≤ 22.05 * (k : ℝ) * ε * a / 0.99 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs99_ge
    have hrew : 22.05 * (k : ℝ) * ε * a / 0.99 + 8 * (k : ℝ) * a * (1.0076 * ε) =
        (22.05 / 0.99 + 8 * 1.0076) * ((k : ℝ) * ε * a) := by ring
    have hkea : 0 ≤ (k : ℝ) * ε * a := by positivity
    nlinarith
  have hp_le : p ≤ 30 * (k : ℝ) * ε * a := by
    have hrew : 29.15 * (k : ℝ) * ε * a / 0.99 = (29.15 / 0.99) * ((k : ℝ) * ε * a) := by ring
    have hkea : 0 ≤ (k : ℝ) * ε * a := by positivity
    nlinarith
  -- (3) `μ²` bound
  have hmu_sq : 4 * (k : ℝ) * p ^ 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2 ≤
      2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2 := by
    have hp2 : p ^ 2 ≤ (30 * (k : ℝ) * ε * a) ^ 2 := pow_le_pow_left₀ hp0 hp_le 2
    have hf2 : f ^ 2 ≤ (32 * (k : ℝ) * ε * a) ^ 2 := pow_le_pow_left₀ hf0 hf_le 2
    have h1 : 4 * (k : ℝ) * p ^ 2 ≤ 4 * (k : ℝ) * (30 * (k : ℝ) * ε * a) ^ 2 :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    have h2 : 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2 ≤
        2 * (k : ℝ) * ((k : ℝ) - 1) * (32 * (k : ℝ) * ε * a) ^ 2 :=
      mul_le_mul_of_nonneg_left hf2 (by nlinarith)
    have h3 : 4 * (k : ℝ) * (30 * (k : ℝ) * ε * a) ^ 2 +
        2 * (k : ℝ) * ((k : ℝ) - 1) * (32 * (k : ℝ) * ε * a) ^ 2 =
        (k : ℝ) ^ 3 * (2048 * (k : ℝ) + 1552) * ε ^ 2 * a ^ 2 := by ring
    have h4 : (k : ℝ) ^ 3 * (2048 * (k : ℝ) + 1552) * ε ^ 2 * a ^ 2 ≤
        2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2 := by
      have hnn : 0 ≤ (k : ℝ) ^ 3 * ε ^ 2 * a ^ 2 := by positivity
      nlinarith
    linarith
  -- (4) Final certificate `δ_k`
  have hfinal : 2 * (k : ℝ) * f + 4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * μ ≤
      64 * (k : ℝ) ^ 2 * (1 + 4 * Real.sqrt (2 / 3) * (k : ℝ) * ((k : ℝ) + 1)) * ε * a := by
    have hterm1 : 2 * (k : ℝ) * f ≤ 64 * (k : ℝ) ^ 2 * ε * a := by nlinarith
    have hterm2 : 4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * μ ≤
        256 * Real.sqrt (2 / 3) * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε * a := by
      have hquad_nn : 0 ≤ (4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3 := by nlinarith
      have hmu_nn : 0 ≤ 4 * (k : ℝ) * p ^ 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2 := by
        have hksub : 0 ≤ (k : ℝ) - 1 := by linarith
        positivity
      have hsq_lhs :
          (4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * μ) ^ 2 ≤
          (256 * Real.sqrt (2 / 3) * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε * a) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hquad_nn, Real.sq_sqrt hmu_nn]
        have hstep1 : (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) *
            (4 * (k : ℝ) * p ^ 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * f ^ 2) ≤
            (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) * ((k : ℝ) + 1)) / 3) *
              (2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2) := by
          have hq : (4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3 ≤ (4 * (k : ℝ) * ((k : ℝ) + 1)) / 3 := by
            linarith
          have h1 : (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) ≤
              (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) * ((k : ℝ) + 1)) / 3) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          exact mul_le_mul h1 hmu_sq hmu_nn (by positivity)
        have hrhs : (256 * Real.sqrt (2 / 3) * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε * a) ^ 2 =
            (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) * ((k : ℝ) + 1)) / 3) *
              (2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2) := by
          have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
          calc (256 * Real.sqrt (2 / 3) * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε * a) ^ 2
              = 65536 * Real.sqrt (2 / 3) ^ 2 * (k : ℝ) ^ 6 * ((k : ℝ) + 1) ^ 2 * ε ^ 2 * a ^ 2 := by ring
            _ = 65536 * (2 / 3) * (k : ℝ) ^ 6 * ((k : ℝ) + 1) ^ 2 * ε ^ 2 * a ^ 2 := by rw [hs23]
            _ = (4 * (k : ℝ)) ^ 2 * ((4 * (k : ℝ) * ((k : ℝ) + 1)) / 3) *
                  (2048 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) * ε ^ 2 * a ^ 2) := by ring
        rw [hrhs]
        exact hstep1
      exact le_of_sq_le_sq hsq_lhs (by positivity)
    linarith
  exact ⟨hraw, hf_le, hp_le, hmu_sq, hfinal⟩

end KernelGrowthAndCertificate

end PlatosCave
