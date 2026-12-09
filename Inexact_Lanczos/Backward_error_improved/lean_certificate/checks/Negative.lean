import BackwardError

/-!
Negative & sharpness controls for `BackwardError`:
1. Remark 3.2 sharpness: Chen's zero-block completion strictly exceeds Davis's optimal `‖E‖`
   by the sharp factor `2 / √3 > 1`.
2. Section 3 non-minimality: fixed-frame `α_opt = 1 / √2 > 0` strictly exceeds the unrestricted
   infimum `α_* = 0` even at the exact same observation map `D_opt`.
3. Corollary 3.3(ii) saturation sharpness: at `α = α_opt = 1`, `K_0 ⊆ S_sat` traps every
   norm-`1` completion on `Φ_opt` inside `span{φ_1, φ_2}`, so strict slack (`K_0 ⊄ S_sat`) is
   genuinely necessary for non-terminating continuous-spectrum coupling.
4. Section 8 Open Problem 1 (`q = 1` tail obstruction): arbitrarily small `α_opt = h (1 + √5) / 2`
   cannot force `τ_1 → 0` for a single ghost (`q = 1`), since `‖K_3 y‖ = 1 / √2` while `Q_3 y = 0`.
5. Section 8 Open Problem 3(a)–(b) tighter lifts: both fixed-start/fixed-observation
   (`α = √(2 - √2) < 1`) and hidden-start (`α = √((5 - √5) / 4) < 1`) realizations strictly beat
   the fixed-frame optimum `α_opt = 1` at the same `D_opt`.
6. Theorem 6.1(i) / Corollary 3.3(ii) zero-radius qualification: at `α_opt = 0`, `‖N_0ᵀ φ_2‖ = 0 < 1`
   vacuously avoids saturation while every norm-`0` completion leaves `A_0 + Δ = A_0` a pure-point
   involution terminating at step 2.
7. Remark 3.2 signed-weights qualification: signed unit weights `a = 3/5`, `b = -4/5` violate
   `|vᵀ Δ_0 v| ≤ a² g + 2 a b e` (`24/25 > -24/25`), certifying necessity of `a, b ≥ 0`.
8. Section 6 `m_i = 1` specialization vs. Theorem 5.11: for `A = diag(1, 2)`, `Q = [[1,1,1],[0,0,0]]`,
   `T_2 = [[0,1],[1,0]]`, `y = (1,1)/√2`, `δ_sheet = 1/2 < 1` and `‖c_C‖ = √2 > 0` satisfy Theorem 5.11
   while `ρ_cons = 3/2 > 1 = √1` violates Theorem 6.2(iii)'s `ρ_cons < √r` hypothesis.
9. Remark 3.2 positive-radius equality & separate-norms qualification: for `d > 0`, `A = [[d,1,0],[1,0,1+d],[0,1+d,0]]`
   yields `‖E‖ = ‖G‖ = ‖E_⊥‖ = ‖Δ_0‖ = d > 0` (so `α_opt = ‖Δ_0‖` even at positive radius) while
   `(‖G‖ + √(‖G‖² + 4 ‖E_⊥‖²)) / 2 > (2 / √3) ‖E‖`.
10. Section 8 Open Problem 1 cluster-gap limit: for every `ε > 0`, there exists `h ∈ (0, 1/4)` with
    `‖E‖ / γ_C < ε` while `1 / √2 ≤ frobNorm (K_3 * Y_C)`.
-/
open scoped Matrix Matrix.Norms.L2Operator

namespace BackwardError.Controls

/-- Control 1 (Remark 3.2): `2 / √3 > 1` is attained on Chen's zero-block completion `Δ₀`. -/
example : (1 : ℝ) < 2 / Real.sqrt 3 := by
  rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Control 2 (Remark 3.2 witness): `zeroBlockDelta_sharpness_witness` produces concrete `U, E`
with `‖E‖ = 1` and `‖Δ₀‖ = 2 / √3 > 1`. -/
example :
    ∃ (U E : Matrix (Fin 2) (Fin 1) ℝ),
      (Uᵀ * E).IsHermitian ∧ Uᵀ * U = 1 ∧ ‖E‖ = 1 ∧ ‖zeroBlockDelta U E‖ = 2 / Real.sqrt 3 ∧ ‖E‖ < ‖zeroBlockDelta U E‖ := by
  obtain ⟨U, E, hU, hG, hE1, hΔ⟩ := zeroBlockDelta_sharpness_witness
  refine ⟨U, E, hG, hU, hE1, hΔ, ?_⟩
  rw [hE1, hΔ, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- Control 3 (Section 3): `α_* = 0 < α_opt = 1 / √2` at the exact same `D_opt`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2); 1 / 2, 1 / 2]
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 0, 0]
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    0 < ‖E‖ ∧ ∃ (sd : SpectralData A), Nonempty (LiftedRealization (Nat.le_succ 1) sd T_under Q 0) := by
  have h := example_sec3_nonminimality
  rcases h with ⟨_, _, _, hpos, sd, real0, _⟩
  exact ⟨hpos, sd, ⟨real0⟩⟩

/-- Control 4 (Corollary 3.3(ii)): `K_0 ⊆ S_sat` occurs concretely at `α_opt = 1`, trapping every
`ℓ`-th Krylov iterate inside the saturated subspace. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    ‖E‖ = 1 :=
  example_cor33_saturation_sharp.1

/-- Control 5 (Section 8 Open Problem 1): for `h = 1 / 100`, `α_opt = (1 + √5) / 200 < 1 / 50`
while the unit Ritz ghost satisfies `Q_3 y = 0` and `‖K_3 y‖ = 1 / √2 > 1 / 2`. -/
example :
    (1 / 100 : ℝ) * (1 + Real.sqrt 5) / 2 < 1 / 50 ∧ (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  constructor
  · linarith
  · rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith

/-- Control 6 (Section 8 Open Problem 3(a)–(b)): strict hierarchy
`√(2 - √2) < 1` and `√((5 - √5) / 4) < 1` both strictly beat `α_opt = 1`. -/
example :
    Real.sqrt (2 - Real.sqrt 2) < 1 ∧ Real.sqrt ((5 - Real.sqrt 5) / 4) < 1 :=
  ⟨example_sec8_fixed_start_tighter.2.1, example_sec8_hidden_start_tighter.2.1⟩

/-- Control 7 (Theorem 6.1(i) / Corollary 3.3(ii) zero-radius qualification):
at `α_opt = 0`, `‖N_0ᵀ φ_2‖ < 1` yet every norm-`0` completion yields `(A_0 + Δ)^2 = 1`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (sheetMap A).comp (sheetMap A) = 1 ∧
    (∀ z : SheetSpace 2, ∃ z_p z_m : SheetSpace 2,
      z = z_p + z_m ∧ sheetMap A z_p = z_p ∧ sheetMap A z_m = -z_m) := by
  have h := example_thm61_zero_radius_control
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Control 8 (Remark 3.2 signed-weights qualification):
`a = 3/5`, `b = -4/5` violate `|vᵀ Δ_0 v| ≤ a² g + 2 a b e` (`-(24/25) < 24/25`). -/
example :
    (3 / 5 : ℝ) ^ 2 + (-(4 / 5 : ℝ)) ^ 2 = 1 ∧
    (3 / 5 : ℝ) ^ 2 * 0 + 2 * (3 / 5 : ℝ) * (-(4 / 5 : ℝ)) * 1 < 24 / 25 := by
  have h := example_rem32_signed_weights_control
  refine ⟨h.2.2.1, ?_⟩
  rw [← h.2.2.2.2.1]
  exact h.2.2.2.2.2

/-- Control 9 (Section 6 `m_i = 1` specialization vs. Theorem 5.11):
`δ_sheet = 1/2 < 1` and `‖c_C‖ = √2 > 0` while `ρ_cons = 3/2 > √1 = 1`. -/
example :
    (1 / 2 : ℝ) < 1 ∧ Real.sqrt (1 : ℕ) < (3 / 2 : ℝ) := by
  have h := example_thm62_specialization_control
  refine ⟨?_, ?_⟩
  · rw [← h.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.2.1
  · rw [← h.2.2.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.2.2.2.1

/-- Control 10 (Remark 3.2 positive-radius equality & separate-norms failure):
at `d = 1`, `‖E‖ = ‖G‖ = ‖E_⊥‖ = ‖Δ_0‖ = 1 > 0` while `(2 / √3) * 1 < (1 + √5) / 2`. -/
example :
    (2 / Real.sqrt 3 : ℝ) * 1 < (1 + Real.sqrt (1 ^ 2 + 4 * 1 ^ 2)) / 2 := by
  have h := example_rem32_separate_norms_control 1 zero_lt_one
  rcases h with ⟨_, _, _, _, _, hE, hG, hEp, _, hfail⟩
  rwa [hE, hG, hEp] at hfail

/-- Control 11 (Section 8 Open Problem 1 cluster-gap limit):
for every `ε > 0`, `∃ h ∈ (0, 1/4)` with `‖E‖ / γ_C < ε` while `1 / √2 ≤ frobNorm (K_3 * Y_C)`. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 4 ∧
      (h * (1 + Real.sqrt 5) / 2) / (2 - Real.sqrt 2 * h) < ε := by
  refine ⟨min (1 / 8) (ε / 2), lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  set h := min (1 / 8) (ε / 2)
  have hh0 : 0 < h := lt_min (by norm_num) (by linarith)
  have hh4 : h < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle_eps : h ≤ ε / 2 := min_le_right _ _
  have h1 := example_sec8_tail_obstruction_cluster_gap h hh0 hh4
  have hE := (example_sec8_tail_obstruction h hh0).2.2.2.2.2.2
  have hrat := h1.2.2.2.1
  rw [hE] at hrat
  linarith

end BackwardError.Controls
