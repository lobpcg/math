import PlatosCave

/-!
Negative & sharpness controls for `PlatosCave`:
1. Signed scale `c < 0` violates the unsigned Theorem 6.1 transfer `|τ| ≤ 1 / c` (`1 / |c|` is
   strictly required unless `c > 0` is assumed).
2. Zero-block completion `Δ₀` strictly exceeds `‖E‖` on the sharpness witness (`2/√3 > 1`).
3. Single-band (`N = 1`) algebraic runs with nonzero perturbation `ε ∈ (0, t]` still admit exact
   zero-leak realizations with polynomial norm `√(5 (k + 1))` (justifying the multi-band /
   nonzero-polynomial-defect qualification in the Conclusions).
-/
open scoped Matrix.Norms.L2Operator

namespace PlatosCave.Controls

/-- Negative control 1: any `c < 0` breaks unsigned `|τ| ≤ 1 / c`. -/
example (c τ : ℝ) (hc : c < 0) : ¬ (|τ| ≤ 1 / c) :=
  not_le.mpr (obstruction_signed_c_necessity hc)

/-- Negative control 2: `2 / √3 > 1`, so Chen's zero-block bound does not match Davis's optimal `‖E‖`. -/
example : (1 : ℝ) < 2 / Real.sqrt 3 := by
  rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Negative control 3: at `k = 1`, `N = 1`, even arbitrarily small nonzero perturbation `0 < ε ≤ t`
admits a zero-leak realization of norm `√10` (independent of `t`). -/
example (t : ℝ) (ht : 0 < t) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε := t / (1 + ‖pathMat 1‖)
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 1)
    0 < ε ∧ ε ≤ t ∧ ‖matCLM A e0 - ((1 : ℝ) • e0 + ε • e0)‖ = ε ∧
    Real.sqrt (5 * ((1 : ℕ) + 1 : ℝ)) = Real.sqrt 10 := by
  have h := one_band_noisy_zero_leak 1 zero_lt_one t ht
  exact ⟨h.1, h.2.1, h.2.2.1, by norm_num⟩

end PlatosCave.Controls
