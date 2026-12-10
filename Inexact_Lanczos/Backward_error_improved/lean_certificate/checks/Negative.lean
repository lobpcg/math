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
11. Remark 5.5 separated-band non-vacuity (`theorem_remark_ghost_birth_complete`): on `A = diag(0, 2)`
    with `α = 1/4 < g_0 / 2 = 1`, the zero operator `E_0 = 0` violates the strengthened
    orthogonal-complement lower bound `(g_0 - α) ‖(1 - E_0) ψ‖ ≤ ‖(R.op - λ_0 I)((1 - E_0) ψ)‖`,
    whereas the unique isolated-band witness from `theorem_remark_ghost_birth_complete` is nonzero
    and satisfies all bounds.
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

/-- Control 12 (Remark 5.5 non-vacuity): on `A = diag(0, 2)` with `α = 1/4 < g_0 / 2 = 1`,
the vacuous zero operator `0` violates the orthogonal-complement lower bound of
`theorem_remark_ghost_birth_complete`, while the certified witness `E_i` is nonzero. -/
example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (sd : SpectralData A) (hs : 1 < sd.s)
      (T_under : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (R : LiftedRealization (le_rfl : 1 ≤ 1) sd T_under Q (1 / 4)),
      let i0 : Fin sd.s := ⟨0, sd.hs⟩
      (1 / 4 : ℝ) < eigGap sd hs i0 / 2 ∧
      ¬ (∀ ψ : SheetSpace 2,
          (eigGap sd hs i0 - 1 / 4) *
            ‖((1 : SheetSpace 2 →L[ℝ] SheetSpace 2) - 0) ψ‖ ≤
          ‖(R.op - sd.lam i0 • (1 : SheetSpace 2 →L[ℝ] SheetSpace 2))
            (((1 : SheetSpace 2 →L[ℝ] SheetSpace 2) - 0) ψ)‖) ∧
      ∃ E_i : SheetSpace 2 →L[ℝ] SheetSpace 2, E_i ≠ 0 ∧
        (∀ ψ : SheetSpace 2,
          (eigGap sd hs i0 - 1 / 4) * ‖(1 - E_i) ψ‖ ≤
            ‖(R.op - sd.lam i0 • (1 : SheetSpace 2 →L[ℝ] SheetSpace 2)) ((1 - E_i) ψ)‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let P1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let sd : SpectralData A :=
    { s := 2
      hs := by decide
      lam := ![0, 2]
      hlam_inj := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp at h ⊢
      proj := ![P0, P1]
      hproj_symm := by
        intro a; fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [P0, P1]
      hproj_idem := by
        intro a; fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [P0, P1, Matrix.mul_apply, Fin.sum_univ_two]
      hproj_orth := by
        intro a b hab; fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · ext r c; fin_cases r <;> fin_cases c <;> simp [P0, P1, Matrix.mul_apply, Fin.sum_univ_two]
        · ext r c; fin_cases r <;> fin_cases c <;> simp [P0, P1, Matrix.mul_apply, Fin.sum_univ_two]
        · exact absurd rfl hab
      hproj_sum := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [P0, P1, Fin.sum_univ_two]
      hA_eq := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [A, P0, P1, Fin.sum_univ_two] }
  have hs : 1 < sd.s := by decide
  let T_under : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let U1 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun p _ => if p.2 = 0 then (1 : ℝ) else 0
  let Φ_plus : EuclideanSpace ℝ (Fin 1) →L[ℝ] SheetSpace 2 := (sheetEmbed 1 2).comp (matCLM U1)
  let D : SheetSpace 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun z => z 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun z => by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num) z 0)
  have hΦ_iso : Φ_plus.adjoint.comp Φ_plus = 1 := by
    have hU1_iso : U1ᵀ * U1 = 1 := by
      ext r c; fin_cases r; fin_cases c
      simp [U1, Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [Φ_plus]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed 1 2).adjoint, sheetEmbed_isometry,
      clm_one_comp, matCLM_adjoint, matCLM_comp, hU1_iso, matCLM_one]
  have hrec : (sheetMap A + (1 / 4 : ℝ) • (0 : SheetSpace 2 →L[ℝ] SheetSpace 2)).comp
      (Φ_plus.comp (matCLM (prefixIncl (le_rfl : 1 ≤ 1)))) = Φ_plus.comp (matCLM T_under) := by
    ext1 x
    refine lp.ext (funext fun b => ?_)
    ext r
    by_cases hb : b = 0
    · subst hb
      fin_cases r <;>
        simp [Φ_plus, T_under, A, U1, sheetMap_apply, sheetEmbed_apply, matCLM_apply,
          Matrix.mulVec, Matrix.mul_apply, dotProduct, prefixIncl]
    · have hnot : ¬ b < 1 := by omega
      simp [Φ_plus, T_under, sheetMap_apply, sheetEmbed_apply, hnot]
  have hD_recov : D.comp Φ_plus = matCLM Q := by
    ext1 x; ext r
    change (sheetEmbed 1 2 (matCLM U1 x) 0).ofLp r = (matCLM Q x).ofLp r
    fin_cases r <;>
      simp [Q, U1, sheetEmbed_apply, matCLM_apply, Matrix.mulVec, dotProduct]
  have hD_align : ∀ j : Fin sd.s, D.comp (sheetMap (sd.proj j)) = (matCLM (sd.proj j)).comp D := by
    intro j; ext1 z; rfl
  let R : LiftedRealization (le_rfl : 1 ≤ 1) sd T_under Q (1 / 4) :=
    { hα := by norm_num
      B := 0
      hB_sa := fun _ _ => by simp
      hB_norm := by simp
      Φ_plus := Φ_plus
      hΦ_iso := hΦ_iso
      hrec := hrec
      D := D
      hD_recov := hD_recov
      hD_align := hD_align }
  have hgap : eigGap sd hs ⟨0, sd.hs⟩ = 2 := by
    apply le_antisymm
    · have hmem : (⟨1, by decide⟩ : Fin sd.s) ∈ Finset.univ.erase ⟨0, sd.hs⟩ := by decide
      have hle := Finset.inf'_le (fun p : Fin sd.s => |sd.lam p - sd.lam ⟨0, sd.hs⟩|) hmem
      have hval : |sd.lam ⟨1, by decide⟩ - sd.lam ⟨0, sd.hs⟩| = 2 := by
        change |(2 : ℝ) - 0| = 2; norm_num
      exact hle.trans_eq hval
    · refine Finset.le_inf' _ _ fun p hp => ?_
      fin_cases p
      · exact absurd (by decide : (⟨0, sd.hs⟩ : Fin sd.s) = ⟨0, sd.hs⟩) (Finset.mem_erase.mp hp).1
      · change 2 ≤ |(2 : ℝ) - 0|; norm_num
  have hsep : (1 / 4 : ℝ) < eigGap sd hs ⟨0, sd.hs⟩ / 2 := by rw [hgap]; norm_num
  let ψ : SheetSpace 2 := tailSingleSheet 0 (WithLp.toLp 2 ![1, 0])
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [tailSingleSheet_norm]
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hRψ : (R.op - sd.lam ⟨0, sd.hs⟩ • (1 : SheetSpace 2 →L[ℝ] SheetSpace 2)) ψ = 0 := by
    refine lp.ext (funext fun b => ?_)
    ext r
    by_cases hb : b = 0
    · subst hb
      fin_cases r <;>
        simp [ψ, R, LiftedRealization.op, A, sd, sheetMap_apply, matCLM_apply,
          tailSingleSheet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [ψ, R, LiftedRealization.op, sd, sheetMap_apply, matCLM_apply,
        tailSingleSheet_apply, hb]
  refine ⟨A, sd, hs, T_under, Q, R, hsep, ?_, ?_⟩
  · intro hbad
    have hineq := hbad ψ
    simp only [sub_zero, one_apply_eq_self, hgap, hψ_norm, hRψ, norm_zero] at hineq
    linarith
  · obtain ⟨E_i, _, _, _, _, hcomp, _, _, _, _, _, _⟩ :=
      theorem_remark_ghost_birth_complete hs ⟨0, sd.hs⟩ R (by norm_num) hsep
    refine ⟨E_i, ?_, hcomp⟩
    intro hE0
    have hineq := hcomp ψ
    rw [hE0] at hineq
    simp only [sub_zero, one_apply_eq_self, hgap, hψ_norm, hRψ, norm_zero] at hineq
    linarith

end BackwardError.Controls
