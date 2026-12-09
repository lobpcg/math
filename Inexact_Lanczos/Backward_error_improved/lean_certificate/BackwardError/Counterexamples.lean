module

public import BackwardError.BlockLanczos

/-!
# Counterexamples (Section 3, Corollary 3.3(ii), and Section 8 Open Problems 1 & 3)

Exact algebraic proofs of every counterexample and sharpness witness in the manuscript:

1. **Section 3 fixed-frame non-minimality (`example_sec3_nonminimality`, p. 5)**:
   `A = diag(-1, 1)`, `k = 1`, `T_1 = [0]`, `β_1 = 1`, `q_1 = (√3/2, 1/2)`, `q_2 = A q_1`:
   - `α_opt = ‖E‖ = 1 / √2 > 0`,
   - yet under the exact same observation map `D_opt`, there exists an admissible realization
     with `α = 0` (`α_* = 0 < α_opt`).
2. **Corollary 3.3(ii) saturation sharpness (`example_cor33_saturation_sharp`, p. 5 & App. A p. 19)**:
   `A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
   - `α_opt = 1`, `K_0 ⊆ S_sat` (`Ω_sat *ᵥ (B_opt^ℓ *ᵥ φ_1) = 0` for all `ℓ`),
   - every norm-`1` completion on `Φ_opt` leaves `(A_0 + Δ)^ℓ φ_1 = B_opt^ℓ φ_1` trapped in `span{φ_1, φ_2}`.
3. **Section 8 Open Problem 1 `q = 1` tail obstruction (`example_sec8_tail_obstruction`, p. 18)**:
   `A = diag(1, 1, 3, 3, 3)`, `k = j = 3`, `V_1 = V_3 = [e_1, e_3]`, `V_2 = V_4 = [e_4, e_5]`,
   `T_{aa} = V_aᵀ A V_a`, `B_a = h I_2` (`0 < h < 1/4`):
   - `α_opt = ‖E‖ = h * (1 + √5) / 2`,
   - the antisymmetric unit Ritz vector `y = (e_0 - e_4) / √2` obeys `T_3 y = 1 • y`,
     `Q_3 y = 0` (zero physical image), and `‖K_3 y‖ = 1 / √2` (forcing `τ_1 ≥ 1 / √2`
     as `α_opt / γ_C → 0`).
4. **Section 8 Open Problem 3(a) fixed-start/fixed-observation tighter lift (`example_sec8_fixed_start_tighter`, p. 18)**:
   `A = [[0, 1, 1], [1, 0, 0], [1, 0, 0]]`, `q_1 = e_1`, `q_2 = e_2`, `T_1 = [0]`, `β_1 = 1`:
   - `α_opt = 1`, while keeping both `φ_1 = (e_1, 0)` and `D_opt` fixed and taking
     `w = (e_2 + e_3)/√2`, `φ_2 = ((e_2 + w)/2, (e_2 - w)/2)` gives an admissible realization
     with `α = √(2 - √2) < 1`.
5. **Section 8 Open Problem 3(b) hidden-start tighter lift (`example_sec8_hidden_start_tighter`, p. 18)**:
   `A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
   - `α_opt = 1`, while varying the hidden component of `φ_1` at fixed `D_opt` yields an
     admissible realization with `α = √((5 - √5) / 4) < 1`.
6. **Theorem 6.1(i) / Corollary 3.3(ii) zero-radius qualification (`example_thm61_zero_radius_control`, p. 13)**:
   `A = [[0, 1], [1, 0]]`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
   - `α_opt = ‖E‖ = 0`, `N_0 = 0`, and `‖N_0ᵀ φ_2‖ = 0 < 1`, yet every norm-`0` completion
     leaves `A_0 + Δ = A_0` a pure-point involution (`A_0² = I`) terminating at step 2.
7. **Remark 3.2 signed-weights qualification (`example_rem32_signed_weights_control`, p. 5)**:
   On `A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`, signed unit weights `a = 3/5`,
   `b = -4/5` violate `|vᵀ Δ_0 v| ≤ a² g + 2 a b e` (`24/25 > -24/25`), certifying necessity
   of `a, b ≥ 0`.
8. **Section 6 `m_i = 1` specialization vs. Theorem 5.11 (`example_thm62_specialization_control`, p. 14)**:
   `A = diag(1, 2)`, `Q = [[1, 1, 1], [0, 0, 0]]`, `k = j = 2`, `T_2 = [[0, 1], [1, 0]]`,
   `y = (1, 1)/√2`, `r = q = m_i = 1`:
   - `‖c_C‖ = √2 > 0`, `ε_C = 0`, `τ_1 = 1/√2`, `δ_sheet = 1/2 < 1`,
   - `ρ_cons = 3/2 > 1 = √1` fails Theorem 6.2(iii)'s `ρ_cons < √r` hypothesis even while
     Theorem 5.11's signed bright–uniform overlap bound holds (`⟪ψ_unif, ψ_bright⟫ = 1/√2`).
9. **Remark 3.2 positive-radius equality & separate-norms control (`example_rem32_separate_norms_control`, pp. 2, 5)**:
   `A = [[d, 1, 0], [1, 0, 1 + d], [0, 1 + d, 0]]` (`d > 0`), `k = 2`, `Q = I_3`, diagonal `(0, 0)`,
   subdiagonals `(1, 1)`:
   - `‖E‖ = ‖G‖ = ‖E_⊥‖ = ‖Δ_0‖ = d > 0` (certifying positive-radius equality `α_opt = ‖Δ_0‖`),
   - `(‖G‖ + √(‖G‖² + 4‖E_⊥‖²))/2 = ((1 + √5)/2) d > (2 / √3) ‖E‖`, showing separate operator
     norms break the pointwise `2 / √3` bound.
10. **Section 8 Open Problem 1 cluster spectrum and gap limit (`example_sec8_tail_obstruction_cluster_gap`, p. 18)**:
    Exact `6 × 6` orthogonal eigendecomposition of `T_3` for `0 < h < 1 / 4`, yielding cluster
    `C = {1, 2 - √(1 + 2h²)}`, complement `{3 - √2 h, 3, 2 + √(1 + 2h²), 3 + √2 h}`, exact gap
    `γ_C = 2 - √2 h`, cluster Frobenius tail lower bound `1 / √2 ≤ ‖K_3 Y_C‖_F`, and
    `α_opt / γ_C ≤ (4 / 3) h → 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal

namespace BackwardError

noncomputable section

section Helpers

/-- Helper: exact `ℓ²` operator norm of a 1-column matrix `E : Matrix ι (Fin 1) ℝ` equals the
Euclidean norm of its unique column. -/
lemma l2_opNorm_col_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι (Fin 1) ℝ) :
    ‖E‖ = Real.sqrt (∑ i : ι, (E i 0) ^ 2) := by
  have hcol : ∀ x : Fin 1 → ℝ, (E *ᵥ x) ⬝ᵥ (E *ᵥ x) = (∑ i : ι, (E i 0) ^ 2) * (x ⬝ᵥ x) := fun x => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  apply le_antisymm
  · rw [l2_opNorm_le_iff_dotProduct (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    intro x; rw [hcol x]
  · have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg E)).mp le_rfl (fun _ => 1)
    rw [hcol] at hle
    have h1 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 => (1 : ℝ)) = 1 := by simp [dotProduct]
    rw [h1, mul_one, mul_one] at hle
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg E, hle⟩

/-- Helper: explicit formula for `stackedLift m Q 0` (when `R = 0`, all columns sit on sheet `0`). -/
private lemma stackedLift_zero_R {m N M : ℕ} (hm : 0 < m) (Q : Matrix (Fin N) (Fin M) ℝ) :
    stackedLift m Q (0 : Matrix (Fin M) (Fin M) ℝ) =
      Matrix.of fun (p : Fin m × Fin N) j => if p.1.1 = 0 then Q p.2 j else 0 := by
  have hG : paigeGamma m (0 : Matrix (Fin M) (Fin M) ℝ) = 1 := by
    unfold paigeGamma
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [zero_pow hne]
    · simp
  have hK : paigeK m (0 : Matrix (Fin M) (Fin M) ℝ) = 0 := by
    unfold paigeK; rw [hG, sub_self]
  ext ⟨b, a⟩ j
  simp only [stackedLift, hG, hK, Matrix.mul_one, Matrix.of_apply]
  by_cases hb : b.1 = 0
  · simp [hb]
  · simp [hb, zero_pow hb]

/-- Helper: `davisM hG 1 = 1` whenever `G = 0`. -/
private lemma davisM_eq_one_of_zero {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (hG0 : G = 0) {d : ℝ} (hd : d = 1) :
    davisM hG d = 1 := by
  have hev0 : ∀ i : k, hG.eigenvalues i = 0 := fun i => by
    have h := abs_eigenvalue_le_l2_opNorm hG i
    have h0 : ‖G‖ = 0 := by rw [hG0, norm_zero]
    rw [h0] at h
    exact abs_nonpos_iff.mp h
  rw [davisM, hd]
  have hdiag : Matrix.diagonal (fun i : k => Real.sqrt ((1 : ℝ) ^ 2 - (hG.eigenvalues i) ^ 2)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hev0]
  rw [hdiag, Matrix.mul_one]
  have hU := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] using hU

/-- Helper: transport a `LiftedRealization` along an equality `α₁ = α₂` preserving `Φ_plus` and `D`. -/
private lemma liftedRealization_cast {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ}
    {α₁ α₂ : ℝ} (hα : α₁ = α₂) (R : LiftedRealization hM sd T_under Q α₁) :
    ∃ R' : LiftedRealization hM sd T_under Q α₂, R'.Φ_plus = R.Φ_plus ∧ R'.D = R.D := by
  subst hα; exact ⟨R, rfl, rfl⟩

/-- Helper: construct a `LiftedRealization` on `m` sheets with fixed `D_opt` and arbitrary
isometric frame `U_plus : Matrix (Fin m × Fin N) (Fin M) ℝ` obeying `D_sum * U_plus = Q`,
attaining perturbation norm `α = ‖coreMatrix m A * U - U_plus * T_under‖` via Davis completion! -/
lemma liftedRealization_of_frame {m N M_k M : ℕ} (hm : 0 < m) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ}
    (U_plus : Matrix (Fin m × Fin N) (Fin M) ℝ)
    (hU_plus : U_plusᵀ * U_plus = 1)
    (hrecov : blockSumMap m N * U_plus = Q) :
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    ∃ R : LiftedRealization hM sd T_under Q ‖E‖,
      R.Φ_plus = (sheetEmbed m N).comp (matCLM U_plus) ∧
      R.D = Real.sqrt m • ((sheetEmbed m N).comp (matCLM (diagIsometry m N))).adjoint := by
  intro U E
  have hG : (Uᵀ * E).IsHermitian :=
    compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ, hU_plus, Matrix.one_mul,
      prefixIncl_transpose_mul hM]
  set α := ‖E‖
  set Δ_opt := davisDelta U E hG α
  obtain ⟨hΔ_herm, hΔ_interp, hΔ_norm_le, _⟩ := davisDelta_properties hU_iso hG (le_rfl : ‖E‖ ≤ α)
  set Φ_clm : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
  set J_clm : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM (diagIsometry m N))
  set D_clm : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_clm.adjoint
  set B_clm : SheetSpace N →L[ℝ] SheetSpace N := if α = 0 then 0 else α⁻¹ • sheetPadOp Δ_opt
  have hαB : α • B_clm = sheetPadOp Δ_opt := by
    dsimp only [B_clm]
    by_cases h0 : α = 0
    · simp only [h0, ↓reduceIte]
      have hΔ0 : Δ_opt = 0 := by
        have hle : ‖Δ_opt‖ ≤ 0 := by rw [← h0]; exact hΔ_norm_le
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hΔ0]; ext1 x; simp [sheetPadOp_apply, matCLM_zero]
    · simp only [h0, ↓reduceIte, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hB_sa : ∀ x y, ⟪B_clm x, y⟫_ℝ = ⟪x, B_clm y⟫_ℝ := by
    intro x y; dsimp only [B_clm]; split_ifs with h0
    · simp
    · change ⟪α⁻¹ • sheetPadOp Δ_opt x, y⟫_ℝ = ⟪x, α⁻¹ • sheetPadOp Δ_opt y⟫_ℝ
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, sheetPadOp_selfAdj hΔ_herm]
  have hB_norm : ‖B_clm‖ ≤ 1 := by
    dsimp only [B_clm]; split_ifs with h0
    · simp
    · have hα_pos : 0 < α := lt_of_le_of_ne (norm_nonneg E) (Ne.symm h0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), sheetPadOp_norm]
      calc α⁻¹ * ‖Δ_opt‖ ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hΔ_norm_le (inv_pos.mpr hα_pos).le
        _ = 1 := inv_mul_cancel₀ h0
  have hΦ_iso : Φ_clm.adjoint.comp Φ_clm = 1 := by
    dsimp only [Φ_clm]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hU_plus, matCLM_one]
  have hrec : (sheetMap A + α • B_clm).comp (Φ_clm.comp (matCLM (prefixIncl hM))) =
      Φ_clm.comp (matCLM T_under) := by
    rw [hαB, ContinuousLinearMap.add_comp]
    dsimp only [Φ_clm]
    rw [ContinuousLinearMap.comp_assoc (sheetEmbed m N), ← ContinuousLinearMap.comp_assoc (sheetMap A),
      sheetMap_comp_sheetEmbed, ← ContinuousLinearMap.comp_assoc (sheetPadOp Δ_opt),
      sheetPadOp_comp_sheetEmbed, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_add, matCLM_comp, matCLM_comp,
      matCLM_comp, matCLM_comp, ← matCLM_add]
    congr 2
    change coreMatrix m A * U + Δ_opt * U = U_plus * T_under
    rw [hΔ_interp]; dsimp only [E]; abel
  have hD_recov : D_clm.comp Φ_clm = matCLM Q := by
    dsimp only [D_clm, J_clm, Φ_clm]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint,
      sheetEmbed_isometry, clm_one_comp, matCLM_adjoint, matCLM_comp, ← matCLM_smul]
    congr 1
    have hsm : Real.sqrt m • ((diagIsometry m N)ᵀ * U_plus) = blockSumMap m N * U_plus := by
      rw [← Matrix.smul_mul]
      congr 1
      ext a ⟨b, j⟩
      simp only [Matrix.smul_apply, Matrix.transpose_apply, diagIsometry, blockSumMap,
        Matrix.of_apply, smul_eq_mul]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      by_cases haj : a = j
      · subst haj; simp only [↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      · have hne : j ≠ a := Ne.symm haj; simp [hne]
    rw [hsm, hrecov]
  have hD_align : ∀ i : Fin sd.s, D_clm.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D_clm := by
    intro i
    dsimp only [D_clm]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    congr 1
    have h1 : (sheetMap (sd.proj i)).comp J_clm = J_clm.comp (matCLM (sd.proj i)) := by
      dsimp only [J_clm]
      rw [← ContinuousLinearMap.comp_assoc, sheetMap_comp_sheetEmbed, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, matCLM_comp, matCLM_comp]
      congr 2
      ext ⟨b, a⟩ j
      simp only [Matrix.mul_apply, coreMatrix, diagIsometry, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hk; simp [hk]
        · simp
      · intro b' _ hb'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hb']
      · simp
    have h2 := congrArg ContinuousLinearMap.adjoint h1
    rw [ContinuousLinearMap.adjoint_comp (sheetMap (sd.proj i)) J_clm,
      ContinuousLinearMap.adjoint_comp J_clm (matCLM (sd.proj i)), sheetMap_adjoint,
      matCLM_adjoint, sd.hproj_symm i] at h2
    exact h2
  exact ⟨⟨norm_nonneg E, B_clm, hB_sa, hB_norm, Φ_clm, hΦ_iso, hrec, D_clm, hD_recov, hD_align⟩,
    rfl, rfl⟩

end Helpers

section ExampleSec3NonMinimality

/-- **Section 3 fixed-frame non-minimality example (p. 5)**:
`A = diag(-1, 1)`, `k = 1`, `T_1 = [0]`, `β_1 = 1`, `q_1 = (√3/2, 1/2)`, `q_2 = A q_1 = (-√3/2, 1/2)`:
1. The fixed stacked lift `Φ_opt` has exact minimal norm **`α_opt = ‖E‖ = 1 / √2 > 0`**,
2. Yet there exists an admissible `LiftedRealization` on `SheetSpace 2` with the **exact same
   observation map `D_opt`** attaining **`α = 0`** (`α_* = 0 < α_opt`). -/
theorem example_sec3_nonminimality :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2); 1 / 2, 1 / 2]
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 0, 0]
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    Qᵀ * Q = 1 + R_mat + R_matᵀ ∧
    R_mat ^ 2 = 0 ∧
    ‖E‖ = 1 / Real.sqrt 2 ∧
    0 < ‖E‖ ∧
    ∃ (sd : SpectralData A) (real0 : LiftedRealization (Nat.le_succ 1) sd T_under Q 0),
      real0.D = Real.sqrt 2 • ((sheetEmbed 2 2).comp (matCLM (diagIsometry 2 2))).adjoint := by
  intro A T_under Q R_mat U_plus U E
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hGram : Qᵀ * Q = 1 + R_mat + R_matᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, R_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq3]
  have hR2 : R_mat ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_two]
  -- Compute `E` explicitly: `Γ = [[1, 1/2], [0, 1]]`, `K = [[0, -1/2], [0, 0]]`
  have hEnorm : ‖E‖ = 1 / Real.sqrt 2 := by
    rw [l2_opNorm_col_one E]
    have hsum : ∑ p : Fin 2 × Fin 2, (E p 0) ^ 2 = 1 / 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, E, U, U_plus, stackedLift, paigeGamma, paigeK, coreMatrix,
        prefixIncl, T_under, tridiagUnder, A, Q, R_mat, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
      norm_num [pow_zero, pow_one, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [hsq3]
    rw [hsum, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hEpos : 0 < ‖E‖ := by rw [hEnorm]; positivity
  -- Construct exact `α = 0` realization with `h = (1/2, √3/2)` on same `D_opt`!
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  set sd : SpectralData A := SpectralData.ofHermitian (by norm_num : 0 < 2) hA_herm
  set U_alt : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p j =>
      match p.1.1, p.2.1, j.1 with
      | 0, 0, 0 => (Real.sqrt 3 / 2 + 1 / 2) / 2
      | 0, 1, 0 => (1 / 2 + Real.sqrt 3 / 2) / 2
      | 1, 0, 0 => (Real.sqrt 3 / 2 - 1 / 2) / 2
      | 1, 1, 0 => (1 / 2 - Real.sqrt 3 / 2) / 2
      | 0, 0, 1 => (-(Real.sqrt 3 / 2) - 1 / 2) / 2
      | 0, 1, 1 => (1 / 2 + Real.sqrt 3 / 2) / 2
      | 1, 0, 1 => (-(Real.sqrt 3 / 2) + 1 / 2) / 2
      | 1, 1, 1 => (1 / 2 - Real.sqrt 3 / 2) / 2
      | _, _, _ => 0
  have hU_alt_iso : U_altᵀ * U_alt = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, Matrix.mul_apply, Function.swap, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      nlinarith [hsq3]
  have hU_alt_recov : blockSumMap 2 2 * U_alt = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, blockSumMap, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring
  have hE_alt_zero : coreMatrix 2 A * (U_alt * prefixIncl (Nat.le_succ 1)) - U_alt * T_under = 0 := by
    ext ⟨b, a⟩ j; fin_cases b <;> fin_cases a <;> fin_cases j <;>
      simp [U_alt, coreMatrix, A, prefixIncl, T_under, tridiagUnder, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring
  have hTk : ((prefixIncl (Nat.le_succ 1))ᵀ * T_under).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i; fin_cases j; rfl
  obtain ⟨real_alt, _, hD_alt⟩ :=
    liftedRealization_of_frame (by norm_num : 0 < 2) (Nat.le_succ 1) sd hTk U_alt hU_alt_iso hU_alt_recov
  have hnorm0 : ‖coreMatrix 2 A * (U_alt * prefixIncl (Nat.le_succ 1)) - U_alt * T_under‖ = 0 := by
    rw [hE_alt_zero, norm_zero]
  obtain ⟨real0, _, hD0⟩ := liftedRealization_cast hnorm0 real_alt
  refine ⟨hGram, hR2, hEnorm, hEpos, sd, real0, ?_⟩
  rw [hD0, hD_alt]; norm_num

end ExampleSec3NonMinimality

section ExampleCor33Sharpness

/-- **Corollary 3.3(ii) saturation sharpness (p. 5 & App. A p. 19)**:
`A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
- `α_opt = ‖E‖ = 1`,
- `B_opt φ_1 = φ_2 ∈ S_sat` and `B_opt φ_2 = φ_1 + φ_2 ∈ S_sat`, so `K_0 ⊆ S_sat`
  (`Ω_sat *ᵥ (B_opt^ℓ *ᵥ φ_1) = 0` for EVERY `ℓ : ℕ`),
- Consequently, by `corollary_cont_spec_necessity`, EVERY self-adjoint completion `Δ` of norm `≤ 1`
  on `Φ_opt` obeys `(A_0 + Δ)^ℓ φ_1 = B_opt^ℓ φ_1` for all `ℓ`! -/
theorem example_cor33_saturation_sharp :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    have hGram : Qᵀ * Q = 1 + R_mat + R_matᵀ := by simp [Q, R_mat]
    have hR2 : R_mat ^ 2 = 0 := by simp [R_mat]
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hTk : ((prefixIncl (Nat.le_succ 1))ᵀ * T_under).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i; fin_cases j; rfl
    have hG : (Uᵀ * E).IsHermitian :=
      compressedResidual_isHermitian (Nat.le_succ 1) hA_herm
        (stackedLift_isometry (by norm_num : 0 < 2) hGram hR2) hTk
    let N_0 := davisN U E hG ‖E‖
    let Ω_sat := 1 - U * Uᵀ - N_0 * N_0ᵀ
    let B_opt := coreMatrix 2 A + davisDelta U E hG ‖E‖
    let φ₁ : Fin 2 × Fin 2 → ℝ := fun p => U_plus p 0
    ‖E‖ = 1 ∧
    (∀ ℓ : ℕ, Ω_sat *ᵥ ((B_opt ^ ℓ) *ᵥ φ₁) = 0) := by
  intro A T_under Q R_mat U_plus U E hGram hR2 hA_herm hTk hG N_0 Ω_sat B_opt φ₁
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 2 × Fin 2) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 2) Q
  have hE_val : ∀ p : Fin 2 × Fin 2, E p 0 = if p = (0, 1) then -1 else 0 := by
    intro ⟨b, a⟩; fin_cases b <;> fin_cases a <;>
      simp [E, U, hUp_eq, coreMatrix, prefixIncl, T_under, tridiagUnder, A, Q,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  have hEnorm : ‖E‖ = 1 := by
    rw [l2_opNorm_col_one E]
    have hsum : ∑ p : Fin 2 × Fin 2, (E p 0) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, hE_val]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hU_val : ∀ p : Fin 2 × Fin 2, U p 0 = if p = (0, 0) then 1 else 0 := by
    intro ⟨b, a⟩; fin_cases b <;> fin_cases a <;>
      simp [U, hUp_eq, prefixIncl, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hG0 : Uᵀ * E = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    rw [hU_val, hU_val, hU_val, hU_val, hE_val, hE_val, hE_val, hE_val]
    norm_num
  -- `davisM hG 1 = 1` and `N_0 = E`, `Δ_opt = -E Uᵀ - U Eᵀ`
  have hU_iso : Uᵀ * U = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    rw [hU_val, hU_val, hU_val, hU_val]
    norm_num
  obtain ⟨hNM, hUN, _⟩ := davisN_properties hU_iso hG (le_rfl : ‖E‖ ≤ ‖E‖)
  have hM_eq : davisM hG ‖E‖ = 1 := davisM_eq_one_of_zero hG hG0 hEnorm
  have hN0_eq : N_0 = E := by
    dsimp only [N_0]
    have h1 := hNM
    rw [hM_eq, Matrix.mul_one, hG0, Matrix.mul_zero, sub_zero] at h1
    exact h1
  have hΔ_eq : davisDelta U E hG ‖E‖ = -(E * Uᵀ) - U * Eᵀ := by
    unfold davisDelta
    rw [hG0, Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_sub, Matrix.mul_zero, sub_zero,
      Matrix.zero_mul, add_zero]
  -- Explicit vectors: `φ₁ = e_{(0,0)}`, `φ₂ = e_{(0,1)}`, and `Ω_sat` vanishes on `span {φ₁, φ₂}`!
  have hΩ_span : ∀ (a b : ℝ), Ω_sat *ᵥ (fun p : Fin 2 × Fin 2 =>
      if p = (0, 0) then a else if p = (0, 1) then b else 0) = 0 := by
    intro a b
    ext ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
      simp [Ω_sat, hN0_eq, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        hU_val, hE_val]
  have hB_span : ∀ (a b : ℝ),
      B_opt *ᵥ (fun p : Fin 2 × Fin 2 => if p = (0, 0) then a else if p = (0, 1) then b else 0) =
      (fun p : Fin 2 × Fin 2 => if p = (0, 0) then b else if p = (0, 1) then a + b else 0) := by
    intro a b
    ext ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
      simp [B_opt, hΔ_eq, coreMatrix, A, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        hU_val, hE_val]
  have hpow_span : ∀ ℓ : ℕ, ∃ a b : ℝ,
      (B_opt ^ ℓ) *ᵥ φ₁ = fun p : Fin 2 × Fin 2 => if p = (0, 0) then a else if p = (0, 1) then b else 0 := by
    intro ℓ; induction ℓ with
    | zero =>
      refine ⟨1, 0, ?_⟩
      rw [pow_zero, Matrix.one_mulVec]
      ext ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
        simp [φ₁, hUp_eq, Q, Matrix.of_apply, Matrix.one_apply]
    | succ ℓ ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨b, a + b, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, hab, hB_span]
  refine ⟨hEnorm, fun ℓ => ?_⟩
  obtain ⟨a, b, hab⟩ := hpow_span ℓ
  rw [hab]; exact hΩ_span a b

end ExampleCor33Sharpness

section ExampleSec8TailObstruction

private lemma example_sec8_tail_ETE (h : ℝ) :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 3, 3, 3]
    let colIdx : Fin 8 → Fin 5 := ![0, 2, 3, 4, 0, 2, 3, 4]
    let Q : Matrix (Fin 5) (Fin 8) ℝ := Matrix.of fun a c => if a = colIdx c then 1 else 0
    let R_mat : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun r c => if r.1 + 4 = c.1 then 1 else 0
    let T_under : Matrix (Fin 8) (Fin 6) ℝ :=
      Matrix.of fun r c =>
        if r.1 = c.1 then A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩)
        else if r.1 = c.1 + 2 then h
        else if c.1 = r.1 + 2 then h
        else 0
    let U_plus := stackedLift 4 Q R_mat
    let U := U_plus * prefixIncl (by omega : 6 ≤ 8)
    let E := coreMatrix 4 A * U - U_plus * T_under
    Eᵀ * E = Matrix.of fun i j : Fin 6 =>
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then h ^ 2
      else if (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) ∨
              (i.1 = 1 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 1) then h ^ 2
      else if (i.1 = 2 ∧ j.1 = 2) ∨ (i.1 = 3 ∧ j.1 = 3) ∨
              (i.1 = 4 ∧ j.1 = 4) ∨ (i.1 = 5 ∧ j.1 = 5) then 2 * h ^ 2
      else 0 := by
  intro A colIdx Q R_mat T_under U_plus U E
  have hR2 : R_mat ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_eight]
  have hR3 : R_mat ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hR2, Matrix.zero_mul]
  have hG : paigeGamma 4 R_mat = 1 - R_mat := by
    unfold paigeGamma
    rw [Fin.sum_univ_four]
    have hneg2 : (-R_mat) ^ 2 = 0 := by rw [← neg_one_smul ℝ R_mat, smul_pow, hR2, smul_zero]
    have hneg3 : (-R_mat) ^ 3 = 0 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hneg2, Matrix.zero_mul]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one,
      hneg2, hneg3, add_zero]
    abel
  have hK_eq : paigeK 4 R_mat = R_mat := by
    unfold paigeK; rw [hG]; abel
  have hQR_entry : ∀ (a : Fin 5) (c : Fin 8),
      (Q * R_mat) a c = if 4 ≤ c.1 ∧ a = colIdx c then 1 else 0 := by
    intro a c
    have hcol4 : ∀ k : Fin 8, k.1 + 4 = c.1 → colIdx k = colIdx c := by
      intro k hk; fin_cases k <;> fin_cases c <;> simp_all [colIdx]
    simp only [Matrix.mul_apply, Q, R_mat, Matrix.of_apply]
    by_cases hc : 4 ≤ c.1
    · set k0 : Fin 8 := ⟨c.1 - 4, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hk0 : k0.1 + 4 = c.1 := by dsimp only [k0]; omega
        simp [hk0, hcol4 k0 hk0, hc]
      · intro k _ hk
        have hne : k.1 + 4 ≠ c.1 := fun e => hk (Fin.ext (by dsimp only [k0]; omega))
        simp [hne]
      · simp
    · simp only [hc, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k.1 + 4 ≠ c.1 := by omega
      simp [hne]
  have hU_plus_entry : ∀ (b : Fin 4) (a : Fin 5) (c : Fin 8),
      U_plus (b, a) c =
        if b.1 = 0 then (if c.1 < 4 ∧ a = colIdx c then 1 else 0)
        else if b.1 = 1 then (if 4 ≤ c.1 ∧ a = colIdx c then 1 else 0)
        else 0 := by
    intro b a c
    have hUp : U_plus (b, a) c = ((Q * (1 - R_mat) * R_mat ^ b.1 : Matrix (Fin 5) (Fin 8) ℝ) a c) := by
      simp [U_plus, stackedLift, hG, hK_eq]
    rw [hUp]
    fin_cases b
    · simp only [pow_zero, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_apply, hQR_entry, ↓reduceIte]
      simp only [Q, Matrix.of_apply]
      by_cases hc : c.1 < 4
      · have hnot : ¬ (4 ≤ c.1) := by omega
        simp [hc, hnot]
      · have hge : 4 ≤ c.1 := by omega
        simp [hc, hge]
    · have h1 : Q * (1 - R_mat) * R_mat ^ 1 = Q * R_mat := by
        rw [pow_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc,
          ← sq, hR2, Matrix.mul_zero, sub_zero]
      rw [h1, hQR_entry]; simp
    · change ((Q * (1 - R_mat) * R_mat ^ 2 : Matrix (Fin 5) (Fin 8) ℝ) a c) = _
      rw [hR2, Matrix.mul_zero]; rfl
    · change ((Q * (1 - R_mat) * R_mat ^ 3 : Matrix (Fin 5) (Fin 8) ℝ) a c) = _
      rw [hR3, Matrix.mul_zero]; rfl
  have hE_col : ∀ (c : Fin 6) (b : Fin 4) (a : Fin 5),
      E (b, a) c =
        match c.1 with
        | 0 => if b.1 = 0 ∧ a.1 = 3 then -h else 0
        | 1 => if b.1 = 0 ∧ a.1 = 4 then -h else 0
        | 2 => if (b.1 = 0 ∨ b.1 = 1) ∧ a.1 = 0 then -h else 0
        | 3 => if (b.1 = 0 ∨ b.1 = 1) ∧ a.1 = 2 then -h else 0
        | 4 => if (b.1 = 0 ∨ b.1 = 1) ∧ a.1 = 3 then -h else 0
        | _ => if (b.1 = 0 ∨ b.1 = 1) ∧ a.1 = 4 then -h else 0 := by
    intro c b a
    have hAU : (coreMatrix 4 A * U) (b, a) c =
        A a a * U_plus (b, a) ⟨c.1, by omega⟩ := by
      simp only [Matrix.mul_apply, coreMatrix, U, prefixIncl, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · congr 1
          rw [Finset.sum_eq_single (⟨c.1, by omega⟩ : Fin 8)]
          · simp
          · intro r _ hr
            have hne : r.1 ≠ c.1 := fun e => hr (Fin.ext e)
            simp [hne]
          · simp
        · intro a' _ ha'
          have h0 : A a a' = 0 := by
            dsimp only [A]; rw [Matrix.diagonal_apply_ne _ (Ne.symm ha')]
          simp [h0]
        · simp
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a' _ => by simp [Ne.symm hb']
      · simp
    have hE_simp : E (b, a) c =
        A a a * U_plus (b, a) ⟨c.1, by omega⟩ - ∑ r : Fin 8, U_plus (b, a) r * T_under r c := by
      dsimp only [E]; rw [Matrix.sub_apply, hAU, Matrix.mul_apply]
    have hdiag_cancel : A a a * U_plus (b, a) ⟨c.1, by omega⟩ =
        U_plus (b, a) ⟨c.1, by omega⟩ * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) := by
      rw [hU_plus_entry]
      by_cases ha : a = colIdx ⟨c.1, by omega⟩
      · rw [ha]; ring
      · simp [ha]
    have hsum_T : ∑ r : Fin 8, U_plus (b, a) r * T_under r c =
        U_plus (b, a) ⟨c.1, by omega⟩ * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) +
        U_plus (b, a) ⟨c.1 + 2, by omega⟩ * h +
        if hc2 : 2 ≤ c.1 then U_plus (b, a) ⟨c.1 - 2, by omega⟩ * h else 0 := by
      have hT_split : ∀ r : Fin 8,
          U_plus (b, a) r * T_under r c =
            (if r.1 = c.1 then U_plus (b, a) r * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) else 0) +
            (if r.1 = c.1 + 2 then U_plus (b, a) r * h else 0) +
            (if c.1 = r.1 + 2 then U_plus (b, a) r * h else 0) := fun r => by
        dsimp only [T_under]; rw [Matrix.of_apply]
        split_ifs <;> first | omega | ring
      simp_rw [hT_split, Finset.sum_add_distrib]
      have s1 : ∑ r : Fin 8,
          (if r.1 = c.1 then U_plus (b, a) r * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) else 0) =
          U_plus (b, a) ⟨c.1, by omega⟩ * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) := by
        rw [Finset.sum_eq_single ⟨c.1, by omega⟩]
        · simp
        · intro r _ hr
          have hne : r.1 ≠ c.1 := fun e => hr (Fin.ext e)
          simp only [hne, ↓reduceIte]
        · simp
      have s2 : ∑ r : Fin 8, (if r.1 = c.1 + 2 then U_plus (b, a) r * h else 0) =
          U_plus (b, a) ⟨c.1 + 2, by omega⟩ * h := by
        rw [Finset.sum_eq_single ⟨c.1 + 2, by omega⟩]
        · simp
        · intro r _ hr
          have hne : r.1 ≠ c.1 + 2 := fun e => hr (Fin.ext e)
          simp only [hne, ↓reduceIte]
        · simp
      have s3 : ∑ r : Fin 8, (if c.1 = r.1 + 2 then U_plus (b, a) r * h else 0) =
          if hc2 : 2 ≤ c.1 then U_plus (b, a) ⟨c.1 - 2, by omega⟩ * h else 0 := by
        by_cases hc2 : 2 ≤ c.1
        · simp only [hc2, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨c.1 - 2, by omega⟩]
          · split_ifs
            · rfl
            · dsimp at *; omega
          · intro r _ hr
            have hne : c.1 ≠ r.1 + 2 := fun e => hr (Fin.ext (show r.1 = c.1 - 2 by omega))
            simp only [hne, ↓reduceIte]
          · simp
        · simp only [hc2, ↓reduceDIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : c.1 ≠ r.1 + 2 := by omega
          simp only [hne, ↓reduceIte]
      rw [s1, s2, s3]
    rw [hE_simp, hdiag_cancel, hsum_T]
    have hE_clean : U_plus (b, a) ⟨c.1, by omega⟩ * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) -
        (U_plus (b, a) ⟨c.1, by omega⟩ * A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩) +
          U_plus (b, a) ⟨c.1 + 2, by omega⟩ * h +
          if hc2 : 2 ≤ c.1 then U_plus (b, a) ⟨c.1 - 2, by omega⟩ * h else 0) =
        -(U_plus (b, a) ⟨c.1 + 2, by omega⟩ * h) -
        (if hc2 : 2 ≤ c.1 then U_plus (b, a) ⟨c.1 - 2, by omega⟩ * h else 0) := by ring
    rw [hE_clean]
    fin_cases b
    · fin_cases c <;> simp [hU_plus_entry, colIdx] <;> fin_cases a <;> simp
    · fin_cases c <;> simp [hU_plus_entry, colIdx] <;> fin_cases a <;> simp
    · fin_cases c <;> simp [hU_plus_entry]
    · fin_cases c <;> simp [hU_plus_entry]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, Matrix.of_apply, hE_col]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_five] <;> ring

/-- **Section 8 Open Problem 1 — `q = 1` tail obstruction (p. 18)**:
For `A = diag(1, 1, 3, 3, 3)`, `k = j = 3`, block widths `(2, 2, 2, 2)` (`M = 8`, `M_k = 6`),
`V_1 = V_3 = [e_1, e_3]`, `V_2 = V_4 = [e_4, e_5]`, `T_{aa} = V_aᵀ A V_a`, `B_a = h I_2` (`h > 0`):
1. `Qᵀ Q = 1 + R + Rᵀ` with `R^2 = 0` (`K = R`),
2. `‖E‖ = h * (1 + √5) / 2` (exact `α_opt`),
3. The antisymmetric unit vector `y = (e_0 - e_4) / √2 ∈ ℝ^6` is an EXACT Ritz eigenvector
   of `T_3` with eigenvalue `1` (`T_3 *ᵥ y = 1 • y`), has **zero physical image** (`Q_3 *ᵥ y = 0`),
   and obeys **`‖K_3 *ᵥ y‖ = 1 / √2`** (forcing `τ_1 ≥ 1 / √2` while `α_opt = h (1 + √5) / 2 → 0`). -/
theorem example_sec8_tail_obstruction (h : ℝ) (hh : 0 < h) :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 3, 3, 3]
    let colIdx : Fin 8 → Fin 5 := ![0, 2, 3, 4, 0, 2, 3, 4]
    let Q : Matrix (Fin 5) (Fin 8) ℝ := Matrix.of fun a c => if a = colIdx c then 1 else 0
    let R_mat : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun r c => if r.1 + 4 = c.1 then 1 else 0
    let T_under : Matrix (Fin 8) (Fin 6) ℝ :=
      Matrix.of fun r c =>
        if r.1 = c.1 then A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩)
        else if r.1 = c.1 + 2 then h
        else if c.1 = r.1 + 2 then h
        else 0
    let U_plus := stackedLift 4 Q R_mat
    let U := U_plus * prefixIncl (by omega : 6 ≤ 8)
    let E := coreMatrix 4 A * U - U_plus * T_under
    let T_3 : Matrix (Fin 6) (Fin 6) ℝ := (prefixIncl (by omega : 6 ≤ 8))ᵀ * T_under
    let Q_3 : Matrix (Fin 5) (Fin 6) ℝ := Q * prefixIncl (by omega : 6 ≤ 8)
    let K_3 : Matrix (Fin 6) (Fin 6) ℝ :=
      (prefixIncl (by omega : 6 ≤ 8))ᵀ * paigeK 4 R_mat * prefixIncl (by omega : 6 ≤ 8)
    let y : Fin 6 → ℝ := fun i =>
      if i.1 = 0 then 1 / Real.sqrt 2 else if i.1 = 4 then -(1 / Real.sqrt 2) else 0
    Qᵀ * Q = 1 + R_mat + R_matᵀ ∧
    R_mat ^ 4 = 0 ∧
    y ⬝ᵥ y = 1 ∧
    T_3 *ᵥ y = (1 : ℝ) • y ∧
    Q_3 *ᵥ y = 0 ∧
    ‖WithLp.toLp 2 (K_3 *ᵥ y)‖ = 1 / Real.sqrt 2 ∧
    ‖E‖ = h * (1 + Real.sqrt 5) / 2 := by
  intro A colIdx Q R_mat T_under U_plus U E T_3 Q_3 K_3 y
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hGram : Qᵀ * Q = 1 + R_mat + R_matᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, colIdx, R_mat, Matrix.mul_apply]
  have hR2 : R_mat ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_eight]
  have hR3 : R_mat ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hR2, Matrix.zero_mul]
  have hR4 : R_mat ^ 4 = 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hR2, Matrix.zero_mul]
  have hG : paigeGamma 4 R_mat = 1 - R_mat := by
    unfold paigeGamma
    rw [Fin.sum_univ_four]
    have hneg2 : (-R_mat) ^ 2 = 0 := by rw [← neg_one_smul ℝ R_mat, smul_pow, hR2, smul_zero]
    have hneg3 : (-R_mat) ^ 3 = 0 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hneg2, Matrix.zero_mul]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one,
      hneg2, hneg3, add_zero]
    abel
  have hK_eq : paigeK 4 R_mat = R_mat := by
    unfold paigeK; rw [hG]; abel
  have hy1 : y ⬝ᵥ y = 1 := by
    simp only [dotProduct, y, Fin.sum_univ_six]; norm_num; field_simp; linarith [hsq2]
  have hTy : T_3 *ᵥ y = (1 : ℝ) • y := by
    ext i; fin_cases i <;>
      simp [T_3, T_under, prefixIncl, A, colIdx, y, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_six, Fin.sum_univ_eight]
  have hQy : Q_3 *ᵥ y = 0 := by
    ext a; fin_cases a <;>
      simp [Q_3, Q, prefixIncl, colIdx, y, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_six, Fin.sum_univ_eight]
  have hKy_norm : ‖WithLp.toLp 2 (K_3 *ᵥ y)‖ = 1 / Real.sqrt 2 := by
    have hvec : ∀ i : Fin 6, (K_3 *ᵥ y) i = if i.1 = 0 then -(1 / Real.sqrt 2) else 0 := by
      intro i; fin_cases i <;>
        simp [K_3, hK_eq, R_mat, prefixIncl, y, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_six, Fin.sum_univ_eight]
    have hsq : ‖WithLp.toLp 2 (K_3 *ᵥ y)‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [norm_toLp_sq, dotProduct_self_eq_sum_sq, Fin.sum_univ_six]
      simp [hvec]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- Compute `Eᵀ * E = h² * [[1,0,0,0,1,0],[0,1,0,0,0,1],[0,0,2,0,0,0],[0,0,0,2,0,0],[1,0,0,0,2,0],[0,1,0,0,0,2]]`
  have hETE : Eᵀ * E = Matrix.of fun i j : Fin 6 =>
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then h ^ 2
      else if (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) ∨
              (i.1 = 1 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 1) then h ^ 2
      else if (i.1 = 2 ∧ j.1 = 2) ∨ (i.1 = 3 ∧ j.1 = 3) ∨
              (i.1 = 4 ∧ j.1 = 4) ∨ (i.1 = 5 ∧ j.1 = 5) then 2 * h ^ 2
      else 0 := example_sec8_tail_ETE h
  set φ_val : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ_val := by dsimp only [φ_val]; positivity
  have hφ_sq : φ_val ^ 2 = (3 + Real.sqrt 5) / 2 := by
    dsimp only [φ_val]; nlinarith [hsq5]
  have hEnorm : ‖E‖ = h * (1 + Real.sqrt 5) / 2 := by
    have hphi_eq : h * (1 + Real.sqrt 5) / 2 = h * φ_val := by dsimp only [φ_val]; ring
    rw [hphi_eq]
    have hphi_id : φ_val ^ 2 = φ_val + 1 := by dsimp only [φ_val]; nlinarith [hsq5]
    have hphi_inv : φ_val * (φ_val - 1) = 1 := by nlinarith [hphi_id]
    have hquad2 : ∀ u v : ℝ, u ^ 2 + 2 * u * v + 2 * v ^ 2 ≤ φ_val ^ 2 * (u ^ 2 + v ^ 2) := by
      intro u v
      have hmul : φ_val * (φ_val ^ 2 * (u ^ 2 + v ^ 2) - (u ^ 2 + 2 * u * v + 2 * v ^ 2)) =
          (φ_val * u - v) ^ 2 := by
        calc φ_val * (φ_val ^ 2 * (u ^ 2 + v ^ 2) - (u ^ 2 + 2 * u * v + 2 * v ^ 2))
            = φ_val * ((φ_val ^ 2 - 1) * u ^ 2 - 2 * u * v + (φ_val ^ 2 - 2) * v ^ 2) := by ring
          _ = φ_val * (φ_val * u ^ 2 - 2 * u * v + (φ_val - 1) * v ^ 2) := by
              rw [hphi_id]; ring
          _ = φ_val ^ 2 * u ^ 2 - 2 * φ_val * u * v + (φ_val * (φ_val - 1)) * v ^ 2 := by ring
          _ = (φ_val * u - v) ^ 2 := by rw [hphi_inv]; ring
      have hnn : 0 ≤ φ_val * (φ_val ^ 2 * (u ^ 2 + v ^ 2) - (u ^ 2 + 2 * u * v + 2 * v ^ 2)) := by
        rw [hmul]; exact sq_nonneg _
      nlinarith [hφ_pos]
    have hETE_quad : ∀ x : Fin 6 → ℝ, x ⬝ᵥ ((Eᵀ * E) *ᵥ x) =
        h ^ 2 * (((x 0) ^ 2 + 2 * (x 0) * (x 4) + 2 * (x 4) ^ 2) +
          ((x 1) ^ 2 + 2 * (x 1) * (x 5) + 2 * (x 5) ^ 2) + 2 * (x 2) ^ 2 + 2 * (x 3) ^ 2) := by
      intro x; rw [hETE]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_six]; ring
    apply le_antisymm
    · rw [l2_opNorm_le_iff_dotProduct (mul_nonneg hh.le hφ_pos.le)]
      intro x
      rw [dotProduct_mulVec_self, hETE_quad x]
      have h04 := hquad2 (x 0) (x 4)
      have h15 := hquad2 (x 1) (x 5)
      have h2_le : 2 ≤ φ_val ^ 2 := by
        have hgt : (2 : ℝ) < Real.sqrt 5 := by
          have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5]; norm_num
          nlinarith [Real.sqrt_nonneg 5]
        dsimp only [φ_val]; nlinarith [hsq5]
      have h22 : 2 * (x 2) ^ 2 ≤ φ_val ^ 2 * (x 2) ^ 2 := mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
      have h33 : 2 * (x 3) ^ 2 ≤ φ_val ^ 2 * (x 3) ^ 2 := mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
      have htot : ((x 0) ^ 2 + 2 * (x 0) * (x 4) + 2 * (x 4) ^ 2) +
          ((x 1) ^ 2 + 2 * (x 1) * (x 5) + 2 * (x 5) ^ 2) + 2 * (x 2) ^ 2 + 2 * (x 3) ^ 2 ≤
          φ_val ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 + (x 5) ^ 2) := by
        linarith
      have hmul_h := mul_le_mul_of_nonneg_left htot (sq_nonneg h)
      have hxdot : x ⬝ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 + (x 5) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_six]; ring
      rw [hxdot]
      calc h ^ 2 * (((x 0) ^ 2 + 2 * (x 0) * (x 4) + 2 * (x 4) ^ 2) +
              ((x 1) ^ 2 + 2 * (x 1) * (x 5) + 2 * (x 5) ^ 2) + 2 * (x 2) ^ 2 + 2 * (x 3) ^ 2)
          ≤ h ^ 2 * (φ_val ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 + (x 5) ^ 2)) := hmul_h
        _ = (h * φ_val) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 + (x 5) ^ 2) := by ring
    · -- Lower bound achieved at `x = (1, 0, 0, 0, φ_val, 0)`!
      set w : Fin 6 → ℝ := ![1, 0, 0, 0, φ_val, 0]
      have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg E)).mp le_rfl w
      rw [dotProduct_mulVec_self, hETE_quad w] at hle
      have hw_dot : w ⬝ᵥ w = 1 + φ_val ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_six, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      have hw_lhs : h ^ 2 * (((w 0) ^ 2 + 2 * (w 0) * (w 4) + 2 * (w 4) ^ 2) +
            ((w 1) ^ 2 + 2 * (w 1) * (w 5) + 2 * (w 5) ^ 2) + 2 * (w 2) ^ 2 + 2 * (w 3) ^ 2) =
          (h * φ_val) ^ 2 * (1 + φ_val ^ 2) := by
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -(h ^ 2 * (φ_val ^ 2 + φ_val + 1)) * hphi_id
      rw [hw_lhs, hw_dot] at hle
      have hpos : 0 < 1 + φ_val ^ 2 := by positivity
      have hsq : (h * φ_val) ^ 2 ≤ ‖E‖ ^ 2 := le_of_mul_le_mul_right hle hpos
      exact le_of_sq_le_sq hsq (norm_nonneg E)
  exact ⟨hGram, hR4, hy1, hTy, hQy, hKy_norm, hEnorm⟩

private lemma example_sec8_T3_eigendecomp (h : ℝ) (hh0 : 0 < h) :
    let T_3 : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun r c =>
        if r.1 = c.1 then (if r.1 = 0 ∨ r.1 = 4 then 1 else 3)
        else if r.1 = c.1 + 2 ∨ c.1 = r.1 + 2 then h else 0
    let s : ℝ := Real.sqrt (1 + 2 * h ^ 2)
    let θ : Fin 2 → ℝ := ![1, 2 - s]
    let θ' : Fin 4 → ℝ := ![3 - Real.sqrt 2 * h, 3, 2 + s, 3 + Real.sqrt 2 * h]
    ∃ (Y_C : Matrix (Fin 6) (Fin 2) ℝ) (Y_perp : Matrix (Fin 6) (Fin 4) ℝ),
      (∀ r : Fin 6, Y_C r 0 = (![1 / Real.sqrt 2, 0, 0, 0, -(1 / Real.sqrt 2), 0] : Fin 6 → ℝ) r) ∧
      Y_Cᵀ * Y_C = 1 ∧
      Y_perpᵀ * Y_perp = 1 ∧
      Y_C * Y_Cᵀ + Y_perp * Y_perpᵀ = 1 ∧
      T_3 * Y_C = Y_C * Matrix.diagonal θ ∧
      T_3 * Y_perp = Y_perp * Matrix.diagonal θ' := by
  intro T_3 s θ θ'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 1 + 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hn1_pos : 0 < 2 * h ^ 2 + (1 - s) ^ 2 := by positivity
  have hm2_pos : 0 < 2 * h ^ 2 + (1 + s) ^ 2 := by positivity
  set n1 : ℝ := Real.sqrt (2 * h ^ 2 + (1 - s) ^ 2)
  set m2 : ℝ := Real.sqrt (2 * h ^ 2 + (1 + s) ^ 2)
  have hn1_sq : n1 ^ 2 = 2 * h ^ 2 + (1 - s) ^ 2 := Real.sq_sqrt hn1_pos.le
  have hm2_sq : m2 ^ 2 = 2 * h ^ 2 + (1 + s) ^ 2 := Real.sq_sqrt hm2_pos.le
  have hn1_ne : n1 ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  have hm2_ne : m2 ≠ 0 := (Real.sqrt_pos.mpr hm2_pos).ne'
  set u0 : Fin 6 → ℝ := ![1 / Real.sqrt 2, 0, 0, 0, -(1 / Real.sqrt 2), 0]
  set u1 : Fin 6 → ℝ := ![h / n1, 0, (1 - s) / n1, 0, h / n1, 0]
  set w0 : Fin 6 → ℝ := ![0, 1 / 2, 0, -(Real.sqrt 2 / 2), 0, 1 / 2]
  set w1 : Fin 6 → ℝ := ![0, 1 / Real.sqrt 2, 0, 0, 0, -(1 / Real.sqrt 2)]
  set w2 : Fin 6 → ℝ := ![h / m2, 0, (1 + s) / m2, 0, h / m2, 0]
  set w3 : Fin 6 → ℝ := ![0, 1 / 2, 0, Real.sqrt 2 / 2, 0, 1 / 2]
  have hu0_u0 : u0 ⬝ᵥ u0 = 1 := by
    simp [u0, dotProduct, Fin.sum_univ_six]; field_simp [hs2_pos.ne']; linarith [hsq2]
  have hu1_u1 : u1 ⬝ᵥ u1 = 1 := by
    simp [u1, dotProduct, Fin.sum_univ_six]; field_simp [hn1_ne]; linear_combination -hn1_sq
  have hw0_w0 : w0 ⬝ᵥ w0 = 1 := by
    simp [w0, dotProduct, Fin.sum_univ_six]; linear_combination (1 / 4 : ℝ) * hsq2
  have hw1_w1 : w1 ⬝ᵥ w1 = 1 := by
    simp [w1, dotProduct, Fin.sum_univ_six]; field_simp [hs2_pos.ne']; linarith [hsq2]
  have hw2_w2 : w2 ⬝ᵥ w2 = 1 := by
    simp [w2, dotProduct, Fin.sum_univ_six]; field_simp [hm2_ne]; linear_combination -hm2_sq
  have hw3_w3 : w3 ⬝ᵥ w3 = 1 := by
    simp [w3, dotProduct, Fin.sum_univ_six]; linear_combination (1 / 4 : ℝ) * hsq2
  have hu0_u1 : u0 ⬝ᵥ u1 = 0 := by simp [u0, u1, dotProduct, Fin.sum_univ_six]
  have hu0_w2 : u0 ⬝ᵥ w2 = 0 := by simp [u0, w2, dotProduct, Fin.sum_univ_six]
  have hu1_w2 : u1 ⬝ᵥ w2 = 0 := by
    simp [u1, w2, dotProduct, Fin.sum_univ_six]; field_simp [hn1_ne, hm2_ne]; linear_combination -hs_sq
  have hw0_w1 : w0 ⬝ᵥ w1 = 0 := by simp [w0, w1, dotProduct, Fin.sum_univ_six]
  have hw0_w3 : w0 ⬝ᵥ w3 = 0 := by
    simp [w0, w3, dotProduct, Fin.sum_univ_six]; linear_combination -(1 / 4 : ℝ) * hsq2
  have hw1_w3 : w1 ⬝ᵥ w3 = 0 := by simp [w1, w3, dotProduct, Fin.sum_univ_six]
  have hev_odd : ∀ (a b : Fin 6 → ℝ),
      (a 1 = 0 ∧ a 3 = 0 ∧ a 5 = 0) → (b 0 = 0 ∧ b 2 = 0 ∧ b 4 = 0) → a ⬝ᵥ b = 0 := by
    intro a b ha hb
    simp [dotProduct, Fin.sum_univ_six, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  have he_u0 : u0 1 = 0 ∧ u0 3 = 0 ∧ u0 5 = 0 := by simp [u0]
  have he_u1 : u1 1 = 0 ∧ u1 3 = 0 ∧ u1 5 = 0 := by simp [u1]
  have he_w2 : w2 1 = 0 ∧ w2 3 = 0 ∧ w2 5 = 0 := by simp [w2]
  have ho_w0 : w0 0 = 0 ∧ w0 2 = 0 ∧ w0 4 = 0 := by simp [w0]
  have ho_w1 : w1 0 = 0 ∧ w1 2 = 0 ∧ w1 4 = 0 := by simp [w1]
  have ho_w3 : w3 0 = 0 ∧ w3 2 = 0 ∧ w3 4 = 0 := by simp [w3]
  set Y_C : Matrix (Fin 6) (Fin 2) ℝ := Matrix.of fun r c => if c.1 = 0 then u0 r else u1 r
  set Y_perp : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of fun r c =>
    match c.1 with | 0 => w0 r | 1 => w1 r | 2 => w2 r | _ => w3 r
  set V : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r c =>
    match c.1 with | 0 => u0 r | 1 => u1 r | 2 => w0 r | 3 => w1 r | 4 => w2 r | _ => w3 r
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    change (fun r => V r i) ⬝ᵥ (fun r => V r j) = (1 : Matrix (Fin 6) (Fin 6) ℝ) i j
    fin_cases i
    · fin_cases j
      · exact hu0_u0
      · exact hu0_u1
      · exact hev_odd _ _ he_u0 ho_w0
      · exact hev_odd _ _ he_u0 ho_w1
      · exact hu0_w2
      · exact hev_odd _ _ he_u0 ho_w3
    · fin_cases j
      · rw [dotProduct_comm]; exact hu0_u1
      · exact hu1_u1
      · exact hev_odd _ _ he_u1 ho_w0
      · exact hev_odd _ _ he_u1 ho_w1
      · exact hu1_w2
      · exact hev_odd _ _ he_u1 ho_w3
    · fin_cases j
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u0 ho_w0
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u1 ho_w0
      · exact hw0_w0
      · exact hw0_w1
      · rw [dotProduct_comm]; exact hev_odd _ _ he_w2 ho_w0
      · exact hw0_w3
    · fin_cases j
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u0 ho_w1
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u1 ho_w1
      · rw [dotProduct_comm]; exact hw0_w1
      · exact hw1_w1
      · rw [dotProduct_comm]; exact hev_odd _ _ he_w2 ho_w1
      · exact hw1_w3
    · fin_cases j
      · rw [dotProduct_comm]; exact hu0_w2
      · rw [dotProduct_comm]; exact hu1_w2
      · exact hev_odd _ _ he_w2 ho_w0
      · exact hev_odd _ _ he_w2 ho_w1
      · exact hw2_w2
      · exact hev_odd _ _ he_w2 ho_w3
    · fin_cases j
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u0 ho_w3
      · rw [dotProduct_comm]; exact hev_odd _ _ he_u1 ho_w3
      · rw [dotProduct_comm]; exact hw0_w3
      · rw [dotProduct_comm]; exact hw1_w3
      · rw [dotProduct_comm]; exact hev_odd _ _ he_w2 ho_w3
      · exact hw3_w3
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hVtV
  have hYC_iso : Y_Cᵀ * Y_C = 1 := by
    ext i j
    have h := congrFun (congrFun hVtV ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    fin_cases i <;> fin_cases j <;> simpa [Y_C, V, Matrix.mul_apply, Matrix.one_apply, Function.swap] using h
  have hYp_iso : Y_perpᵀ * Y_perp = 1 := by
    ext i j
    have h := congrFun (congrFun hVtV ⟨i.1 + 2, by omega⟩) ⟨j.1 + 2, by omega⟩
    fin_cases i <;> fin_cases j <;> simpa [Y_perp, V, Matrix.mul_apply, Matrix.one_apply, Function.swap] using h
  have hcomp : Y_C * Y_Cᵀ + Y_perp * Y_perpᵀ = 1 := by
    rw [← hVVt]; ext r c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Y_C, Y_perp, V,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_six]
    simp; ring
  have hTu0 : T_3 *ᵥ u0 = (1 : ℝ) • u0 := by
    ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, u0]
  have hTu1 : T_3 *ᵥ u1 = (2 - s) • u1 := by
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, u1]
    · field_simp [hn1_ne]; ring
    · field_simp [hn1_ne]; linear_combination -hs_sq
    · field_simp [hn1_ne]; ring
  have hTw0 : T_3 *ᵥ w0 = (3 - Real.sqrt 2 * h) • w0 := by
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, w0]
    · ring
    · linear_combination -(h / 2) * hsq2
    · ring
  have hTw1 : T_3 *ᵥ w1 = (3 : ℝ) • w1 := by
    ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, w1]
  have hTw2 : T_3 *ᵥ w2 = (2 + s) • w2 := by
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, w2]
    · field_simp [hm2_ne]; ring
    · field_simp [hm2_ne]; linear_combination -hs_sq
    · field_simp [hm2_ne]; ring
  have hTw3 : T_3 *ᵥ w3 = (3 + Real.sqrt 2 * h) • w3 := by
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, T_3, w3]
    · ring
    · linear_combination -(h / 2) * hsq2
    · ring
  have hTYC : T_3 * Y_C = Y_C * Matrix.diagonal θ := by
    ext r c
    rw [Matrix.mul_diagonal]
    change (T_3 *ᵥ (fun k => Y_C k c)) r = Y_C r c * θ c
    fin_cases c
    · simpa [Y_C, θ, mul_comm] using congrFun hTu0 r
    · simpa [Y_C, θ, mul_comm] using congrFun hTu1 r
  have hTYp : T_3 * Y_perp = Y_perp * Matrix.diagonal θ' := by
    ext r c
    rw [Matrix.mul_diagonal]
    change (T_3 *ᵥ (fun k => Y_perp k c)) r = Y_perp r c * θ' c
    fin_cases c
    · simpa [Y_perp, θ', mul_comm] using congrFun hTw0 r
    · simpa [Y_perp, θ', mul_comm] using congrFun hTw1 r
    · simpa [Y_perp, θ', mul_comm] using congrFun hTw2 r
    · simpa [Y_perp, θ', mul_comm] using congrFun hTw3 r
  exact ⟨Y_C, Y_perp, fun _ => rfl, hYC_iso, hYp_iso, hcomp, hTYC, hTYp⟩

/-- **Section 8 Open Problem 1 — exact cluster spectrum, gap `γ_C = 2 - √2 h`, and `α_opt / γ_C → 0` (p. 18)**:
On the same `k = j = 3` family (`A = diag(1, 1, 3, 3, 3)`, `0 < h < 1 / 4`), `T_3` has exact
orthonormal cluster eigenvectors `Y_C ∈ ℝ^{6 × 2}` for `θ = (1, 2 - √(1 + 2h²))` and complementary
orthonormal eigenvectors `Y_perp ∈ ℝ^{6 × 4}` for `θ' = (3 - √2 h, 3, 2 + √(1 + 2h²), 3 + √2 h)`
such that:
1. `Y_Cᵀ Y_C = 1`, `Y_perpᵀ Y_perp = 1`, `Y_C Y_Cᵀ + Y_perp Y_perpᵀ = 1`,
2. `T_3 Y_C = Y_C diag(θ)` and `T_3 Y_perp = Y_perp diag(θ')`,
3. the exact cluster gap is `γ_C = 2 - √2 h > 0` (`∀ ℓ' ℓ, γ_C ≤ |θ' ℓ' - θ ℓ|`, attained at `(0, 0)`),
4. `1 / √2 ≤ frobNorm (K_3 * Y_C)`, and
5. `‖E‖ / γ_C ≤ (4 / 3) * h` (hence `∀ ε > 0, ∃ h ∈ (0, 1/4), ‖E‖ / γ_C < ε`). -/
theorem example_sec8_tail_obstruction_cluster_gap (h : ℝ) (hh0 : 0 < h) (hh4 : h < 1 / 4) :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 3, 3, 3]
    let colIdx : Fin 8 → Fin 5 := ![0, 2, 3, 4, 0, 2, 3, 4]
    let Q : Matrix (Fin 5) (Fin 8) ℝ := Matrix.of fun a c => if a = colIdx c then 1 else 0
    let R_mat : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun r c => if r.1 + 4 = c.1 then 1 else 0
    let T_under : Matrix (Fin 8) (Fin 6) ℝ :=
      Matrix.of fun r c =>
        if r.1 = c.1 then A (colIdx ⟨c.1, by omega⟩) (colIdx ⟨c.1, by omega⟩)
        else if r.1 = c.1 + 2 then h
        else if c.1 = r.1 + 2 then h
        else 0
    let U_plus := stackedLift 4 Q R_mat
    let U := U_plus * prefixIncl (by omega : 6 ≤ 8)
    let E := coreMatrix 4 A * U - U_plus * T_under
    let T_3 : Matrix (Fin 6) (Fin 6) ℝ := (prefixIncl (by omega : 6 ≤ 8))ᵀ * T_under
    let K_3 : Matrix (Fin 6) (Fin 6) ℝ :=
      (prefixIncl (by omega : 6 ≤ 8))ᵀ * paigeK 4 R_mat * prefixIncl (by omega : 6 ≤ 8)
    let s : ℝ := Real.sqrt (1 + 2 * h ^ 2)
    let θ : Fin 2 → ℝ := ![1, 2 - s]
    let θ' : Fin 4 → ℝ := ![3 - Real.sqrt 2 * h, 3, 2 + s, 3 + Real.sqrt 2 * h]
    let γ_C : ℝ := 2 - Real.sqrt 2 * h
    0 < γ_C ∧
    (∀ (ℓ' : Fin 4) (ℓ : Fin 2), γ_C ≤ |θ' ℓ' - θ ℓ|) ∧
    |θ' 0 - θ 0| = γ_C ∧
    ‖E‖ / γ_C ≤ (4 / 3 : ℝ) * h ∧
    ∃ (Y_C : Matrix (Fin 6) (Fin 2) ℝ) (Y_perp : Matrix (Fin 6) (Fin 4) ℝ),
      Y_Cᵀ * Y_C = 1 ∧
      Y_perpᵀ * Y_perp = 1 ∧
      Y_C * Y_Cᵀ + Y_perp * Y_perpᵀ = 1 ∧
      T_3 * Y_C = Y_C * Matrix.diagonal θ ∧
      T_3 * Y_perp = Y_perp * Matrix.diagonal θ' ∧
      1 / Real.sqrt 2 ≤ frobNorm (K_3 * Y_C) := by
  intro A colIdx Q R_mat T_under U_plus U E T_3 K_3 s θ θ' γ_C
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hs_sq : s ^ 2 = 1 + 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by
    have : (1 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith [sq_pos_of_pos hh0]
    nlinarith [Real.sqrt_nonneg (1 + 2 * h ^ 2)]
  have hs_lt : s < 1 + Real.sqrt 2 * h := by
    have : s ^ 2 < (1 + Real.sqrt 2 * h) ^ 2 := by
      rw [hs_sq]
      have h2 : (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 := by rw [mul_pow, hsq2]
      nlinarith [mul_pos hs2_pos hh0, h2]
    nlinarith [Real.sqrt_nonneg (1 + 2 * h ^ 2), mul_pos hs2_pos hh0]
  have hγ_gt : (3 / 2 : ℝ) < γ_C := by dsimp only [γ_C]; nlinarith
  have hγ_pos : 0 < γ_C := by linarith
  have hsep : ∀ (ℓ' : Fin 4) (ℓ : Fin 2), γ_C ≤ |θ' ℓ' - θ ℓ| := by
    intro ℓ' ℓ
    have hdiff_ge : γ_C ≤ θ' ℓ' - θ ℓ := by
      fin_cases ℓ' <;> fin_cases ℓ <;>
        simp [θ', θ, γ_C] <;>
        nlinarith [hs_gt1, hs_lt, mul_pos hs2_pos hh0]
    exact hdiff_ge.trans (le_abs_self _)
  have hsep_att : |θ' 0 - θ 0| = γ_C := by
    simp only [θ', θ, Matrix.cons_val_zero]
    rw [show 3 - Real.sqrt 2 * h - 1 = γ_C by dsimp only [γ_C]; ring, abs_of_pos hγ_pos]
  have hEnorm : ‖E‖ = h * (1 + Real.sqrt 5) / 2 := (example_sec8_tail_obstruction h hh0).2.2.2.2.2.2
  have hratio : ‖E‖ / γ_C ≤ (4 / 3 : ℝ) * h := by
    rw [hEnorm, div_le_iff₀ hγ_pos]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
    nlinarith
  have hT3_eq : T_3 = Matrix.of fun (r c : Fin 6) =>
      if r.1 = c.1 then (if r.1 = 0 ∨ r.1 = 4 then 1 else 3)
      else if r.1 = c.1 + 2 ∨ c.1 = r.1 + 2 then h else 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [T_3, T_under, prefixIncl, A, colIdx, Matrix.mul_apply, Fin.sum_univ_eight]
  have hR2 : R_mat ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_eight]
  have hG : paigeGamma 4 R_mat = 1 - R_mat := by
    unfold paigeGamma; rw [Fin.sum_univ_four]
    have hneg2 : (-R_mat) ^ 2 = 0 := by rw [← neg_one_smul ℝ R_mat, smul_pow, hR2, smul_zero]
    have hneg3 : (-R_mat) ^ 3 = 0 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hneg2, Matrix.zero_mul]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one,
      hneg2, hneg3, add_zero]
    abel
  have hK_eq : paigeK 4 R_mat = R_mat := by unfold paigeK; rw [hG]; abel
  obtain ⟨Y_C, Y_perp, hYC_col0, hYC_iso, hYp_iso, hcomp, hTYC, hTYp⟩ :=
    example_sec8_T3_eigendecomp h hh0
  rw [← hT3_eq] at hTYC hTYp
  have hK3_col0 : (K_3 * Y_C) 0 0 = -(1 / Real.sqrt 2) := by
    simp [K_3, hK_eq, R_mat, prefixIncl, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_eight,
      hYC_col0]
  have htail_lb : 1 / Real.sqrt 2 ≤ frobNorm (K_3 * Y_C) := by
    have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤ frobNormSq (K_3 * Y_C) := by
      unfold frobNormSq
      have hterm : ((K_3 * Y_C) 0 0) ^ 2 ≤ ∑ c : Fin 2, ((K_3 * Y_C) 0 c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
      have hrow : ∑ c : Fin 2, ((K_3 * Y_C) 0 c) ^ 2 ≤
          ∑ r : Fin 6, ∑ c : Fin 2, ((K_3 * Y_C) r c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ (0 : Fin 6))
      rw [hK3_col0, neg_sq] at hterm
      exact hterm.trans hrow
    exact le_of_sq_le_sq (by rw [frobNorm_sq]; exact hsq_le) (frobNorm_nonneg _)
  exact ⟨hγ_pos, hsep, hsep_att, hratio, Y_C, Y_perp, hYC_iso, hYp_iso, hcomp, hTYC, hTYp, htail_lb⟩

end ExampleSec8TailObstruction

section ExampleSec8TighterLifts

/-- **Section 8 Open Problem 3(a) — Fixed-start & fixed-observation tighter lift (p. 18)**:
For `A = [[0, 1, 1], [1, 0, 0], [1, 0, 0]]`, `q_1 = e_0`, `q_2 = e_1`, `T_1 = [0]`, `β_1 = 1`:
1. The fixed stacked lift `Φ_opt` has **`α_opt = ‖E‖ = 1`**,
2. Keeping BOTH `φ_1 = (e_0, 0)` and `D_opt` fixed and setting `w = (e_1 + e_2) / √2`,
   `φ_2 = ((e_1 + w)/2, (e_1 - w)/2)` produces an admissible `LiftedRealization` attaining
   **`α = √(2 - √2) < 1 = α_opt`**! -/
theorem example_sec8_fixed_start_tighter :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    ‖E‖ = 1 ∧
    Real.sqrt (2 - Real.sqrt 2) < 1 ∧
    ∃ (sd : SpectralData A)
      (real_alt : LiftedRealization (Nat.le_succ 1) sd T_under Q (Real.sqrt (2 - Real.sqrt 2))),
      real_alt.D = Real.sqrt 2 • ((sheetEmbed 2 3).comp (matCLM (diagIsometry 2 3))).adjoint ∧
      real_alt.Φ_plus (stdBasisVec 0) = (sheetEmbed 2 3).comp (matCLM U_plus) (stdBasisVec 0) := by
  intro A T_under Q R_mat U_plus U E
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 2 × Fin 3) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 2) Q
  have hEnorm : ‖E‖ = 1 := by
    rw [l2_opNorm_col_one E]
    have hsum : ∑ p : Fin 2 × Fin 3, (E p 0) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, E, U, hUp_eq, coreMatrix,
        prefixIncl, T_under, tridiagUnder, A, Q, Matrix.mul_apply]
    rw [hsum, Real.sqrt_one]
  have hlt1 : Real.sqrt (2 - Real.sqrt 2) < 1 := by
    have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hsq2]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hlt2 : Real.sqrt 2 < 2 := by
      have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [hsq2]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hlt : 2 - Real.sqrt 2 < 1 ^ 2 := by linarith
    calc Real.sqrt (2 - Real.sqrt 2) < Real.sqrt (1 ^ 2) := Real.sqrt_lt_sqrt (by linarith) hlt
      _ = 1 := by simp
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  set sd : SpectralData A := SpectralData.ofHermitian (by norm_num : 0 < 3) hA_herm
  set s := 1 / Real.sqrt 2
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, one_pow, hsq2]
  set U_alt : Matrix (Fin 2 × Fin 3) (Fin 2) ℝ :=
    Matrix.of fun p j =>
      match p.1.1, p.2.1, j.1 with
      | 0, 0, 0 => 1
      | 0, 1, 1 => (1 + s) / 2
      | 0, 2, 1 => s / 2
      | 1, 1, 1 => (1 - s) / 2
      | 1, 2, 1 => -(s / 2)
      | _, _, _ => 0
  have hU_alt_iso : U_altᵀ * U_alt = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, Matrix.mul_apply, Function.swap, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three]
    nlinarith [hs_sq]
  have hU_alt_recov : blockSumMap 2 3 * U_alt = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, blockSumMap, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hE_alt_norm : ‖coreMatrix 2 A * (U_alt * prefixIncl (Nat.le_succ 1)) - U_alt * T_under‖ =
      Real.sqrt (2 - Real.sqrt 2) := by
    rw [l2_opNorm_col_one]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, coreMatrix, A, U_alt, prefixIncl, T_under,
      tridiagUnder, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have hs2 : 2 * s = Real.sqrt 2 := by
      dsimp only [s]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [hsq2]
    norm_num; nlinarith [hs_sq, hs2]
  have hTk : ((prefixIncl (Nat.le_succ 1))ᵀ * T_under).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i; fin_cases j; rfl
  obtain ⟨real_alt, hΦ_alt, hD_alt⟩ :=
    liftedRealization_of_frame (by norm_num : 0 < 2) (Nat.le_succ 1) sd hTk U_alt hU_alt_iso hU_alt_recov
  have hstart : (sheetEmbed 2 3).comp (matCLM U_alt) (stdBasisVec 0) =
      (sheetEmbed 2 3).comp (matCLM U_plus) (stdBasisVec 0) := by
    change sheetEmbed 2 3 (matCLM U_alt (stdBasisVec 0)) =
      sheetEmbed 2 3 (matCLM U_plus (stdBasisVec 0))
    congr 1
    ext p
    rcases p with ⟨b, a⟩
    fin_cases b <;> fin_cases a <;>
      simp [matCLM_apply, stdBasisVec, U_alt, hUp_eq, Q, Function.swap]
  obtain ⟨real_c, hΦ_c, hD_c⟩ := liftedRealization_cast hE_alt_norm real_alt
  refine ⟨hEnorm, hlt1, sd, real_c, ?_, ?_⟩
  · rw [hD_c, hD_alt]; norm_num
  · rw [hΦ_c, hΦ_alt, hstart]

private def hiddenAltFrame (p_a p_b : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p j =>
    match p.1.1, p.2.1, j.1 with
    | 0, 0, 0 => 1 / 2 + p_a
    | 0, 1, 0 => p_b
    | 1, 0, 0 => 1 / 2 - p_a
    | 1, 1, 0 => -p_b
    | 0, 0, 1 => -p_b
    | 0, 1, 1 => 1 / 2 + p_a
    | 1, 0, 1 => p_b
    | 1, 1, 1 => 1 / 2 - p_a
    | _, _, _ => 0

private lemma hiddenAltFrame_props (p_a p_b : ℝ) (hsum_sq : p_a ^ 2 + p_b ^ 2 = 1 / 4) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let U_alt := hiddenAltFrame p_a p_b
    U_altᵀ * U_alt = 1 ∧
    blockSumMap 2 2 * U_alt = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∑ p : Fin 2 × Fin 2,
      ((coreMatrix 2 A * (U_alt * prefixIncl (Nat.le_succ 1)) - U_alt * T_under) p 0) ^ 2 =
      4 * p_b ^ 2 + 2 * p_a ^ 2 + 1 / 2 - 4 * (p_a * p_b) := by
  intro A T_under U_alt
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, hiddenAltFrame, Matrix.mul_apply, Function.swap, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> nlinarith [hsum_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_alt, hiddenAltFrame, blockSumMap, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> ring
  · rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, coreMatrix, A, U_alt, hiddenAltFrame,
      prefixIncl, T_under, tridiagUnder, Matrix.mul_apply]
    ring

/-- **Section 8 Open Problem 3(b) — `N = 2` hidden-start tighter lift (p. 18)**:
For `A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
1. The fixed stacked lift `Φ_opt` has **`α_opt = ‖E‖ = 1`**,
2. Varying the hidden antisymmetric component of `φ_1` at fixed `D_opt` produces an admissible
   `LiftedRealization` attaining **`α = √((5 - √5) / 4) < 1 = α_opt`**! -/
theorem example_sec8_hidden_start_tighter :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    ‖E‖ = 1 ∧
    Real.sqrt ((5 - Real.sqrt 5) / 4) < 1 ∧
    ∃ (sd : SpectralData A)
      (real_alt : LiftedRealization (Nat.le_succ 1) sd T_under Q (Real.sqrt ((5 - Real.sqrt 5) / 4))),
      real_alt.D = Real.sqrt 2 • ((sheetEmbed 2 2).comp (matCLM (diagIsometry 2 2))).adjoint := by
  intro A T_under Q R_mat U_plus U E
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 2 × Fin 2) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 2) Q
  have hEnorm : ‖E‖ = 1 := by
    rw [l2_opNorm_col_one E]
    have hsum : ∑ p : Fin 2 × Fin 2, (E p 0) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, E, U, hUp_eq, coreMatrix, prefixIncl, T_under,
        tridiagUnder, A, Q, Matrix.mul_apply, Matrix.one_apply]
    rw [hsum, Real.sqrt_one]
  have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hlt3 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [hsq5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hlt1 : Real.sqrt ((5 - Real.sqrt 5) / 4) < 1 := by
    calc Real.sqrt ((5 - Real.sqrt 5) / 4) < Real.sqrt (1 ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := by simp
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  set sd : SpectralData A := SpectralData.ofHermitian (by norm_num : 0 < 2) hA_herm
  -- In standard sheets `z_0 = (u + v)/√2, z_1 = (u - v)/√2`:
  -- `u_1 = e_0/√2, v_1 = (a_v, b_v)` with `a_v = √((1 + 1/√5)/4), b_v = √((1 - 1/√5)/4)`,
  -- `u_2 = e_1/√2, v_2 = (-b_v, a_v)`!
  -- So in sheet coordinates, `p_a := a_v / √2`, `p_b := b_v / √2`:
  -- `φ_1 = ((1/2 + p_a, p_b), (1/2 - p_a, -p_b))`
  -- `φ_2 = ((-p_b, 1/2 + p_a), (p_b, 1/2 - p_a))`!
  set p_a : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 5) / 8)
  set p_b : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 5) / 8)
  have hpa_sq : p_a ^ 2 = (1 + 1 / Real.sqrt 5) / 8 := Real.sq_sqrt (by positivity)
  have hpb_sq : p_b ^ 2 = (1 - 1 / Real.sqrt 5) / 8 :=
    Real.sq_sqrt (by
      have : 1 / Real.sqrt 5 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith)
  have hpab : p_a * p_b = 1 / (4 * Real.sqrt 5) := by
    have hsq : (p_a * p_b) ^ 2 = (1 / (4 * Real.sqrt 5)) ^ 2 := by
      rw [mul_pow, hpa_sq, hpb_sq, div_pow, one_pow, mul_pow, hsq5]
      have h5 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, hsq5]
      calc (1 + 1 / Real.sqrt 5) / 8 * ((1 - 1 / Real.sqrt 5) / 8)
          = (1 - (1 / Real.sqrt 5) ^ 2) / 64 := by ring
        _ = (1 - 1 / 5) / 64 := by rw [h5]
        _ = 1 / (4 ^ 2 * 5) := by norm_num
    exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).mp hsq
  set U_alt : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := hiddenAltFrame p_a p_b
  obtain ⟨hU_alt_iso, hU_alt_recov, hE_alt_sum⟩ :=
    hiddenAltFrame_props p_a p_b (by linarith [hpa_sq, hpb_sq])
  have hE_alt_norm : ‖coreMatrix 2 A * (U_alt * prefixIncl (Nat.le_succ 1)) - U_alt * T_under‖ =
      Real.sqrt ((5 - Real.sqrt 5) / 4) := by
    rw [l2_opNorm_col_one, hE_alt_sum]
    congr 1
    have hinv5 : 5 / Real.sqrt 5 = Real.sqrt 5 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; exact hsq5.symm
    rw [hpa_sq, hpb_sq, hpab]
    have h1 : 4 * ((1 - 1 / Real.sqrt 5) / 8) + 2 * ((1 + 1 / Real.sqrt 5) / 8) + 1 / 2 -
        4 * (1 / (4 * Real.sqrt 5)) = 5 / 4 - (5 / Real.sqrt 5) / 4 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']; ring
    rw [h1, hinv5]; ring
  have hTk : ((prefixIncl (Nat.le_succ 1))ᵀ * T_under).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i; fin_cases j; rfl
  obtain ⟨real_alt, _, hD_alt⟩ :=
    liftedRealization_of_frame (by norm_num : 0 < 2) (Nat.le_succ 1) sd hTk U_alt hU_alt_iso hU_alt_recov
  obtain ⟨real_c, _, hD_c⟩ := liftedRealization_cast hE_alt_norm real_alt
  refine ⟨hEnorm, hlt1, sd, real_c, ?_⟩
  rw [hD_c, hD_alt]; norm_num

end ExampleSec8TighterLifts

section QualificationControls

/-- **Theorem 6.1(i) / Corollary 3.3(ii) zero-radius qualification control (p. 13 & p. 17)**:
For the exact 1-step swap run `A = [[0, 1], [1, 0]]`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`:
1. `α_opt = ‖E‖ = 0`, `davisDelta U E hG 0 = 0`, and `davisN U E hG 0 = 0`,
2. Consequently `‖N_0ᵀ φ_2‖ = 0 < 1` (vacuously avoiding saturation `S_sat`),
3. Yet for every completion `Δ` with `‖Δ‖ ≤ α_opt = 0`, `sheetMap A + Δ = sheetMap A` is an
   involution (`(sheetMap A)^2 = 1`), so EVERY vector `z : SheetSpace 2` splits into exact
   `+1` and `-1` eigenvectors (pure-point spectrum, with Lanczos terminating at step 2).
This certifies why the strict positivity hypothesis `α_opt > 0` in Theorem 6.1(i) and
Corollary 3.3(ii) is necessary. -/
theorem example_thm61_zero_radius_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    have hGram : Qᵀ * Q = 1 + R_mat + R_matᵀ := by simp [Q, R_mat]
    have hR2 : R_mat ^ 2 = 0 := by simp [R_mat]
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hTk : ((prefixIncl (Nat.le_succ 1))ᵀ * T_under).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext i j; fin_cases i; fin_cases j; rfl
    have hG : (Uᵀ * E).IsHermitian :=
      compressedResidual_isHermitian (Nat.le_succ 1) hA_herm
        (stackedLift_isometry (by norm_num : 0 < 2) hGram hR2) hTk
    let N_0 := davisN U E hG 0
    let φ₂ : Fin 2 × Fin 2 → ℝ := fun p => U_plus p 1
    E = 0 ∧
    ‖E‖ = 0 ∧
    davisDelta U E hG 0 = 0 ∧
    N_0 = 0 ∧
    ‖WithLp.toLp 2 (N_0ᵀ *ᵥ φ₂)‖ < 1 ∧
    (sheetMap A).comp (sheetMap A) = 1 ∧
    (∀ z : SheetSpace 2, ∃ z_p z_m : SheetSpace 2,
      z = z_p + z_m ∧ sheetMap A z_p = z_p ∧ sheetMap A z_m = -z_m) ∧
    (∀ Δ : SheetSpace 2 →L[ℝ] SheetSpace 2, ‖Δ‖ ≤ ‖E‖ →
      (sheetMap A + Δ) ^ 2 = 1) := by
  intro A T_under Q R_mat U_plus U E hGram hR2 hA_herm hTk hG N_0 φ₂
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 2 × Fin 2) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 2) Q
  have hE0 : E = 0 := by
    ext ⟨b, a⟩ j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    fin_cases b <;> fin_cases a <;>
      simp [E, U, hUp_eq, coreMatrix, prefixIncl, T_under, tridiagUnder, A, Q,
        Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hEnorm : ‖E‖ = 0 := by rw [hE0, norm_zero]
  have hΔ0 : davisDelta U E hG 0 = 0 := by
    unfold davisDelta; simp [hE0]
  have hN0 : N_0 = 0 := by
    dsimp only [N_0]; unfold davisN; simp [hE0]
  have hN0_lt : ‖WithLp.toLp 2 (N_0ᵀ *ᵥ φ₂)‖ < 1 := by
    rw [hN0, Matrix.transpose_zero, Matrix.zero_mulVec]
    have h0 : (WithLp.toLp 2 (0 : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    rw [h0, norm_zero]; norm_num
  have hA2 : A * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hS2 : (sheetMap A).comp (sheetMap A) = 1 := by
    rw [sheetMap_comp, hA2, sheetMap_one]
  have hsplit : ∀ z : SheetSpace 2, ∃ z_p z_m : SheetSpace 2,
      z = z_p + z_m ∧ sheetMap A z_p = z_p ∧ sheetMap A z_m = -z_m := fun z => by
    refine ⟨(1 / 2 : ℝ) • (z + sheetMap A z), (1 / 2 : ℝ) • (z - sheetMap A z), ?_, ?_, ?_⟩
    · rw [← smul_add]
      have hsum : (z + sheetMap A z) + (z - sheetMap A z) = (2 : ℝ) • z := by
        rw [two_smul]; abel
      rw [hsum, smul_smul]; norm_num
    · rw [map_smul, map_add, ← ContinuousLinearMap.comp_apply, hS2, one_apply_eq_self, add_comm]
    · rw [map_smul, map_sub, ← ContinuousLinearMap.comp_apply, hS2, one_apply_eq_self,
        ← neg_sub, smul_neg]
  have hpow2 : ∀ Δ : SheetSpace 2 →L[ℝ] SheetSpace 2, ‖Δ‖ ≤ ‖E‖ → (sheetMap A + Δ) ^ 2 = 1 := by
    intro Δ hΔ
    rw [hEnorm] at hΔ
    have hΔz : Δ = 0 := norm_eq_zero.mp (le_antisymm hΔ (norm_nonneg Δ))
    rw [hΔz, add_zero, sq]
    exact hS2
  exact ⟨hE0, hEnorm, hΔ0, hN0, hN0_lt, hS2, hsplit, hpow2⟩

/-- **Remark 3.2 signed-weights qualification control (p. 5)**:
On `A = diag(0, 1)`, `Q = I_2`, `T_1 = [0]`, `β_1 = 1`, with `g = 0` and `e = 1`, taking signed
unit weights `a = 3 / 5`, `b = -(4 / 5)` (`a² + b² = 1`) yields a unit vector `v = a u + b (-e_⊥)`
satisfying `|vᵀ Δ_0 v| = 24 / 25 > -(24 / 25) = a² g + 2 a b e`. This certifies why the
nonnegativity constraint `a, b ≥ 0` in Remark 3.2 is required. -/
theorem example_rem32_signed_weights_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let T_under : Matrix (Fin 2) (Fin 1) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U_plus := stackedLift 2 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 1)
    let E := coreMatrix 2 A * U - U_plus * T_under
    let Δ_0 := zeroBlockDelta U E
    let a : ℝ := 3 / 5
    let b : ℝ := -(4 / 5)
    let v : Fin 2 × Fin 2 → ℝ := fun p => a * U p 0 + b * (-E p 0)
    Uᵀ * E = 0 ∧
    ‖E‖ = 1 ∧
    a ^ 2 + b ^ 2 = 1 ∧
    v ⬝ᵥ v = 1 ∧
    |v ⬝ᵥ (Δ_0 *ᵥ v)| = 24 / 25 ∧
    a ^ 2 * 0 + 2 * a * b * 1 < |v ⬝ᵥ (Δ_0 *ᵥ v)| := by
  intro A T_under Q R_mat U_plus U E Δ_0 a b v
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 2 × Fin 2) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 2) Q
  have hU_val : ∀ p : Fin 2 × Fin 2, U p 0 = if p = (0, 0) then 1 else 0 := by
    intro ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
      simp [U, hUp_eq, prefixIncl, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hE_val : ∀ p : Fin 2 × Fin 2, E p 0 = if p = (0, 1) then -1 else 0 := by
    intro ⟨r, s⟩; fin_cases r <;> fin_cases s <;>
      simp [E, U, hUp_eq, coreMatrix, prefixIncl, T_under, tridiagUnder, A, Q,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  have hG0 : Uᵀ * E = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, hU_val, hE_val]
    norm_num
  have hEnorm : ‖E‖ = 1 := by
    rw [l2_opNorm_col_one E]
    have hsum : ∑ p : Fin 2 × Fin 2, (E p 0) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, hE_val]; norm_num
    rw [hsum, Real.sqrt_one]
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp only [a, b]; norm_num
  have hv_unit : v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v, a, b, hU_val, hE_val]
    norm_num
  have hΔ_eq : Δ_0 = -(E * Uᵀ) - U * Eᵀ := by
    dsimp only [Δ_0, zeroBlockDelta]; rw [hG0, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hray : v ⬝ᵥ (Δ_0 *ᵥ v) = -(24 / 25 : ℝ) := by
    rw [hΔ_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      v, a, b, hU_val, hE_val]
    norm_num
  have habs : |v ⬝ᵥ (Δ_0 *ᵥ v)| = 24 / 25 := by rw [hray]; norm_num
  have hlt : a ^ 2 * 0 + 2 * a * b * 1 < |v ⬝ᵥ (Δ_0 *ᵥ v)| := by
    rw [habs]; dsimp only [a, b]; norm_num
  exact ⟨hG0, hEnorm, hab, hv_unit, habs, hlt⟩

/-- **Section 6 `m_i = 1` specialization vs. Theorem 5.11 qualification control (p. 14)**:
For `A = diag(1, 2)`, `m = 3`, `Q = [[1, 1, 1], [0, 0, 0]]`, `R = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]`,
`k = j = 2`, `T_2 = [[0, 1], [1, 0]]`, and unit `+1` Ritz vector `y = (1/√2, 1/√2)` (`r = q = m_i = 1`):
1. `Qᵀ Q = 1 + R + Rᵀ`, `R³ = 0`, `T_2 y = 1 • y`, `yᵀ y = 1`,
2. `‖c_C‖ = √2 > 0`, `ε_C = 0`, `τ_1 = 1 / √2`, and `δ_sheet = ε_C² + τ_1² = 1 / 2 < 1`,
3. `ρ_cons = √1 * δ_sheet + √(3 - 1) * τ_1 = 3 / 2 > 1 = √1` (so Theorem 6.2(iii)'s hypothesis
   `ρ_{cons,r} < √r` fails even though Theorem 5.11's hypotheses `‖c_C‖ > 0` and `δ_sheet < 1` hold!),
4. The signed bright–uniform overlap `⟪ψ_unif, ψ_bright⟫ = 1 / √2` obeys Theorem 5.11's bound
   `1 - δ_sheet - 2 √((m - r)/r) τ_r ≤ ⟪ψ_unif, ψ_bright⟫`.
This certifies why Section 6 qualifies the `m_i = 1` specialization of Theorem 6.2(iii) with
`ρ_{cons,r} < √r`. -/
theorem example_thm62_specialization_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Q : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 1; 0, 0, 0]
    let R_mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 0, 0, 1; 0, 0, 0]
    let T_2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let y : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let Y_C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun a _ => y a
    let U_plus := stackedLift 3 Q R_mat
    let Ψ_C : EuclideanSpace ℝ (Fin 1) →L[ℝ] SheetSpace 2 :=
      (sheetEmbed 3 2).comp (matCLM (U_plus * prefixIncl (by omega : 2 ≤ 3) * Y_C))
    let X_C : Matrix (Fin 2) (Fin 1) ℝ := Q * prefixIncl (by omega : 2 ≤ 3) * Y_C
    let v_1 : Fin 2 → ℝ := ![1, 0]
    let P_1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec v_1 v_1
    let c_C : Fin 1 → ℝ := X_Cᵀ *ᵥ v_1
    let τ_1 : ℝ := opFrobNorm (((sheetShift 2) ^ 1).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_1).comp Ψ_C)
    let δ_sheet : ℝ := ε_C ^ 2 + τ_1 ^ 2
    let ρ_cons : ℝ := Real.sqrt (1 : ℕ) * δ_sheet + Real.sqrt ((3 - 1 : ℕ) : ℝ) * τ_1
    let ψ_unif_fun : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun b => if b < 1 then (1 / Real.sqrt (1 : ℕ)) • WithLp.toLp 2 v_1 else 0
    have hψu_mem : Memℓp ψ_unif_fun 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := Finset.range 1) fun b hb => ?_
      have hb0 : b ≠ 0 := by
        have hnot : ¬ b < 1 := by simpa [Finset.mem_range] using hb
        omega
      simp [ψ_unif_fun, hb0]
    let ψ_unif : SheetSpace 2 := ⟨ψ_unif_fun, hψu_mem⟩
    let ψ_bright : SheetSpace 2 := Ψ_C (‖WithLp.toLp 2 c_C‖⁻¹ • WithLp.toLp 2 c_C)
    Qᵀ * Q = 1 + R_mat + R_matᵀ ∧
    R_mat ^ 3 = 0 ∧
    y ⬝ᵥ y = 1 ∧
    T_2 *ᵥ y = (1 : ℝ) • y ∧
    ‖WithLp.toLp 2 c_C‖ = Real.sqrt 2 ∧
    ε_C = 0 ∧
    τ_1 = 1 / Real.sqrt 2 ∧
    δ_sheet = 1 / 2 ∧
    δ_sheet < 1 ∧
    ρ_cons = 3 / 2 ∧
    Real.sqrt (1 : ℕ) < ρ_cons ∧
    ⟪ψ_unif, ψ_bright⟫_ℝ = 1 / Real.sqrt 2 ∧
    1 - δ_sheet - 2 * Real.sqrt (((3 - 1 : ℕ) : ℝ) / (1 : ℝ)) * τ_1 ≤ ⟪ψ_unif, ψ_bright⟫_ℝ ∧
    A *ᵥ v_1 = (1 : ℝ) • v_1 := by
  intro A Q R_mat T_2 y Y_C U_plus Ψ_C X_C v_1 P_1 c_C τ_1 ε_C δ_sheet ρ_cons ψ_unif_fun hψu_mem ψ_unif ψ_bright
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hGram : Qᵀ * Q = 1 + R_mat + R_matᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, R_mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hR2 : R_mat ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hR3 : R_mat ^ 3 = 0 := by
    rw [pow_succ, hR2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hy1 : y ⬝ᵥ y = 1 := by
    simp only [dotProduct, y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs2_pos.ne']; linarith [hsq2]
  have hTy : T_2 *ᵥ y = (1 : ℝ) • y := by
    ext i; fin_cases i <;>
      simp [T_2, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  -- Explicit Paige matrices: `Γ = 1 - R + R^2`, `K = R - R^2 = J_3`
  have hG_eq : paigeGamma 3 R_mat = 1 - R_mat + R_mat ^ 2 := by
    unfold paigeGamma
    rw [Fin.sum_univ_three]
    have hneg2 : (-R_mat) ^ 2 = R_mat ^ 2 := by rw [← neg_one_smul ℝ R_mat, smul_pow]; simp
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hneg2]
    abel
  have hK_eq : paigeK 3 R_mat = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    unfold paigeK; rw [hG_eq, hR2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_mat]
  have hK2 : paigeK 3 R_mat ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    rw [sq, hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hQG : Q * paigeGamma 3 R_mat = !![1, 0, 0; 0, 0, 0] := by
    rw [hG_eq, hR2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, R_mat, Matrix.mul_apply, Fin.sum_univ_three]
  -- `U_plus (b, a) j = if b.1 = j.1 ∧ a.1 = 0 then 1 else 0`
  have hUp_val : ∀ (b : Fin 3) (a : Fin 2) (j : Fin 3),
      U_plus (b, a) j = if b.1 = j.1 ∧ a.1 = 0 then 1 else 0 := by
    intro b a j
    have h1 : U_plus (b, a) j = ((Q * paigeGamma 3 R_mat * paigeK 3 R_mat ^ b.1 : Matrix (Fin 2) (Fin 3) ℝ) a j) := by
      simp [U_plus, stackedLift]
    rw [h1, hQG]
    fin_cases b
    · fin_cases a <;> fin_cases j <;> simp
    · rw [pow_one, hK_eq]; fin_cases a <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hK2]; fin_cases a <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  -- Compute `U_plus * prefixIncl * Y_C`: sheet 0 → `(1/√2, 0)`, sheet 1 → `(1/√2, 0)`, sheet 2 → `(0, 0)`
  have hΨ_vec : ∀ (b : ℕ) (a : Fin 2),
      (Ψ_C (stdBasisVec 0) b).ofLp a = if (b = 0 ∨ b = 1) ∧ a.1 = 0 then 1 / Real.sqrt 2 else 0 := by
    intro b a
    dsimp only [Ψ_C]
    rw [ContinuousLinearMap.comp_apply, sheetEmbed_apply]
    by_cases hb : b < 3
    · simp only [hb, ↓reduceDIte, matCLM_apply]
      have hmul : ((U_plus * prefixIncl (by omega : 2 ≤ 3) * Y_C) *ᵥ (stdBasisVec (0 : Fin 1)).ofLp) (⟨b, hb⟩, a) =
          if (b = 0 ∨ b = 1) ∧ a.1 = 0 then 1 / Real.sqrt 2 else 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, stdBasisVec, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.sum_univ_three, Pi.single_apply, ↓reduceIte, mul_one,
          Y_C, y, prefixIncl, Matrix.of_apply, hUp_val]
        have hb012 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases hb012 with rfl | rfl | rfl <;> fin_cases a <;> simp
      exact hmul
    · simp only [hb, ↓reduceDIte]
      have hnot : ¬ (b = 0 ∨ b = 1) := by omega
      simp [hnot]
  -- `c_C 0 = √2` and `‖c_C‖ = √2`
  have hc_val : c_C 0 = Real.sqrt 2 := by
    dsimp only [c_C, X_C]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Q, prefixIncl, Y_C, y, v_1, Matrix.of_apply]
    norm_num
    field_simp [hs2_pos.ne']; linarith [hsq2]
  have hc_norm : ‖WithLp.toLp 2 c_C‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 c_C‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [norm_toLp_sq, dotProduct_self_eq_sum_sq, Fin.sum_univ_one, hc_val]
    exact (sq_eq_sq₀ (norm_nonneg _) hs2_pos.le).mp hsq
  -- `ε_C = 0`
  have hε0 : ε_C = 0 := by
    dsimp only [ε_C, opFrobNorm, opFrobNormSq]
    rw [Fin.sum_univ_one]
    have hzero : ((1 - sheetMap P_1).comp Ψ_C) (stdBasisVec 0) = 0 := by
      refine lp.ext (funext fun b => ?_)
      ext a
      rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, lp.coeFn_sub,
        Pi.sub_apply, sheetMap_apply, matCLM_apply]
      change (Ψ_C (stdBasisVec 0) b).ofLp a - (P_1 *ᵥ (Ψ_C (stdBasisVec 0) b).ofLp) a = 0
      simp only [Matrix.mulVec, dotProduct, P_1, Matrix.vecMulVec_apply, v_1, Fin.sum_univ_two, hΨ_vec]
      fin_cases a <;> simp
    rw [hzero, norm_zero, zero_pow two_ne_zero, Real.sqrt_zero]
  -- `τ_1 = 1 / √2`
  have hτ1 : τ_1 = 1 / Real.sqrt 2 := by
    dsimp only [τ_1, opFrobNorm, opFrobNormSq]
    rw [Fin.sum_univ_one]
    have hnorm_sq : ‖(((sheetShift 2) ^ 1).comp Ψ_C) (stdBasisVec 0)‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, tsum_eq_single 0]
      · rw [ContinuousLinearMap.comp_apply, sheetShift_pow_apply, norm_sq_eq_dotProduct,
          dotProduct_self_eq_sum_sq, Fin.sum_univ_two]
        simp [hΨ_vec]
      · intro b hb
        rw [ContinuousLinearMap.comp_apply, sheetShift_pow_apply, norm_sq_eq_dotProduct,
          dotProduct_self_eq_sum_sq, Fin.sum_univ_two]
        simp [hΨ_vec, hb]
    rw [hnorm_sq, Real.sqrt_sq (by positivity)]
  have hδ_eq : δ_sheet = 1 / 2 := by
    dsimp only [δ_sheet]; rw [hε0, hτ1, zero_pow two_ne_zero, zero_add, div_pow, one_pow, hsq2]
  have hδ_lt : δ_sheet < 1 := by rw [hδ_eq]; norm_num
  have hρ_eq : ρ_cons = 3 / 2 := by
    dsimp only [ρ_cons]; rw [hδ_eq, hτ1]
    simp only [Nat.cast_one, Real.sqrt_one, one_mul, show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
    field_simp [hs2_pos.ne']; ring
  have hρ_gt : Real.sqrt (1 : ℕ) < ρ_cons := by rw [hρ_eq]; norm_num
  -- `⟪ψ_unif, ψ_bright⟫_ℝ = 1 / √2`
  have hbright_eq : ψ_bright = Ψ_C (stdBasisVec 0) := by
    dsimp only [ψ_bright]
    congr 1; ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [hc_norm, hc_val, stdBasisVec]
  have hoverlap : ⟪ψ_unif, ψ_bright⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [hbright_eq, lp.inner_eq_tsum, tsum_eq_single 0]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      change (Ψ_C (stdBasisVec 0) 0).ofLp 0 * (ψ_unif 0).ofLp 0 +
          (Ψ_C (stdBasisVec 0) 0).ofLp 1 * (ψ_unif 0).ofLp 1 = 1 / Real.sqrt 2
      simp [ψ_unif, ψ_unif_fun, v_1, hΨ_vec]
    · intro b hb
      have h0 : ψ_unif b = 0 := by
        change (if b < 1 then (1 / Real.sqrt (1 : ℕ)) • WithLp.toLp 2 v_1 else 0) = 0
        have hnot : ¬ b < 1 := by omega
        simp [hnot]
      rw [h0, inner_zero_left]
  have hbound : 1 - δ_sheet - 2 * Real.sqrt (((3 - 1 : ℕ) : ℝ) / (1 : ℝ)) * τ_1 ≤ ⟪ψ_unif, ψ_bright⟫_ℝ := by
    rw [hδ_eq, hτ1, hoverlap]
    have h2 : ((3 - 1 : ℕ) : ℝ) / (1 : ℝ) = 2 := by norm_num
    rw [h2]
    have hcancel : 2 * Real.sqrt 2 * (1 / Real.sqrt 2) = 2 := by
      field_simp [hs2_pos.ne']
    rw [hcancel]
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  have hAv1 : A *ᵥ v_1 = (1 : ℝ) • v_1 := by
    ext i; fin_cases i <;> simp [A, v_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hGram, hR3, hy1, hTy, hc_norm, hε0, hτ1, hδ_eq, hδ_lt, hρ_eq, hρ_gt, hoverlap, hbound, hAv1⟩

/-- **Remark 3.2 positive-radius equality & separate-norms qualification control (pp. 2, 5)**:
For any `d > 0`, taking `N = 3`, `k = 2`, `Q = I_3`, diagonal `(0, 0)`, subdiagonals `(1, 1)`, and
`A = [[d, 1, 0], [1, 0, 1 + d], [0, 1 + d, 0]]`:
1. `A.IsHermitian`, `U_plusᵀ U_plus = 1`, `Uᵀ U = 1`, `G.IsHermitian`, `Uᵀ E_perp = 0`,
2. `‖E‖ = d`, `‖G‖ = d`, `‖E_perp‖ = d`, and `‖Δ_0‖ = d` (hence `α_opt = ‖E‖ = ‖Δ_0‖ = d > 0`,
   showing equality with Chen's zero-block completion occurs even at positive radius),
3. `(‖G‖ + √(‖G‖² + 4 ‖E_perp‖²)) / 2 = ((1 + √5) / 2) * d > (2 / √3) * ‖E‖`, showing that
   replacing pointwise `(g, e)` on a single vector with separate operator norms `(‖G‖, ‖E_perp‖)`
   violates the `(2 / √3) ‖E‖` bound because `G` and `E_perp` attain their norms on orthogonal
   directions. -/
theorem example_rem32_separate_norms_control (d : ℝ) (hd : 0 < d) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![d, 1, 0; 1, 0, 1 + d; 0, 1 + d, 0]
    let T_under : Matrix (Fin 3) (Fin 2) ℝ := tridiagUnder (fun _ => 0) (fun _ => 1)
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R_mat : Matrix (Fin 3) (Fin 3) ℝ := 0
    let U_plus := stackedLift 3 Q R_mat
    let U := U_plus * prefixIncl (Nat.le_succ 2)
    let E := coreMatrix 3 A * U - U_plus * T_under
    let G := Uᵀ * E
    let E_perp := E - U * G
    let Δ_0 := zeroBlockDelta U E
    A.IsHermitian ∧
    U_plusᵀ * U_plus = 1 ∧
    Uᵀ * U = 1 ∧
    G.IsHermitian ∧
    Uᵀ * E_perp = 0 ∧
    ‖E‖ = d ∧
    ‖G‖ = d ∧
    ‖E_perp‖ = d ∧
    ‖Δ_0‖ = d ∧
    (2 / Real.sqrt 3) * ‖E‖ < (‖G‖ + Real.sqrt (‖G‖ ^ 2 + 4 * ‖E_perp‖ ^ 2)) / 2 := by
  intro A T_under Q R_mat U_plus U E G E_perp Δ_0
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hUp_eq : U_plus = Matrix.of fun (p : Fin 3 × Fin 3) j => if p.1.1 = 0 then Q p.2 j else 0 :=
    stackedLift_zero_R (by norm_num : 0 < 3) Q
  have hU_plus_iso : U_plusᵀ * U_plus = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hUp_eq, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ, hU_plus_iso,
      Matrix.one_mul, prefixIncl_transpose_mul]
  have hU_val : ∀ (b : Fin 3) (a : Fin 3) (j : Fin 2),
      U (b, a) j = if b.1 = 0 ∧ a.1 = j.1 then 1 else 0 := by
    intro b a j; fin_cases b <;> fin_cases a <;> fin_cases j <;>
      simp [U, hUp_eq, prefixIncl, Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hE_val : ∀ (b : Fin 3) (a : Fin 3) (j : Fin 2),
      E (b, a) j = if b.1 = 0 ∧ ((a.1 = 0 ∧ j.1 = 0) ∨ (a.1 = 2 ∧ j.1 = 1)) then d else 0 := by
    intro b a j; fin_cases b <;> fin_cases a <;> fin_cases j <;>
      simp [E, U, hUp_eq, coreMatrix, prefixIncl, T_under, tridiagUnder, A, Q,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hG_val : ∀ (i j : Fin 2), G i j = if i.1 = 0 ∧ j.1 = 0 then d else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, hU_val, hE_val]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG_val]
  have hEp_val : ∀ (b : Fin 3) (a : Fin 3) (j : Fin 2),
      E_perp (b, a) j = if b.1 = 0 ∧ a.1 = 2 ∧ j.1 = 1 then d else 0 := by
    intro b a j; fin_cases b <;> fin_cases a <;> fin_cases j <;>
      simp [E_perp, Matrix.mul_apply, hE_val, hU_val, hG_val]
  have hU_Ep : Uᵀ * E_perp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, hU_val, hEp_val]
  have hΔ_val : ∀ (b1 a1 b2 a2 : Fin 3),
      Δ_0 (b1, a1) (b2, a2) =
        if b1.1 = 0 ∧ b2.1 = 0 ∧ ((a1.1 = 0 ∧ a2.1 = 0) ∨ (a1.1 = 2 ∧ a2.1 = 1) ∨ (a1.1 = 1 ∧ a2.1 = 2))
        then -d else 0 := by
    intro b1 a1 b2 a2
    have hΔ_eq : Δ_0 = -(E * Uᵀ) - U * Eᵀ + U * G * Uᵀ := rfl
    rw [hΔ_eq]
    fin_cases b1 <;> fin_cases a1 <;> fin_cases b2 <;> fin_cases a2 <;>
      simp [Matrix.mul_apply, hU_val, hE_val, hG_val]
  -- Exact operator norms `‖E‖ = d`, `‖G‖ = d`, `‖E_perp‖ = d`, `‖Δ_0‖ = d`
  have hEnorm : ‖E‖ = d := by
    apply le_antisymm
    · rw [l2_opNorm_le_iff_dotProduct hd.le]; intro x
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, hE_val]
      nlinarith
    · have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg E)).mp le_rfl (![1, 0])
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, hE_val] at hle
      exact le_of_sq_le_sq (by nlinarith) (norm_nonneg E)
  have hGnorm : ‖G‖ = d := by
    apply le_antisymm
    · rw [l2_opNorm_le_iff_dotProduct hd.le]; intro x
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hG_val]
      nlinarith [sq_nonneg (x 1)]
    · have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg G)).mp le_rfl (![1, 0])
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hG_val] at hle
      exact le_of_sq_le_sq (by nlinarith) (norm_nonneg G)
  have hEpnorm : ‖E_perp‖ = d := by
    apply le_antisymm
    · rw [l2_opNorm_le_iff_dotProduct hd.le]; intro x
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, hEp_val]
      nlinarith [sq_nonneg (x 0)]
    · have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg E_perp)).mp le_rfl (![0, 1])
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, hEp_val] at hle
      exact le_of_sq_le_sq (by nlinarith) (norm_nonneg E_perp)
  have hΔnorm : ‖Δ_0‖ = d := by
    apply le_antisymm
    · rw [l2_opNorm_le_iff_dotProduct hd.le]; intro x
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, hΔ_val]
      nlinarith [sq_nonneg (x (1, 0)), sq_nonneg (x (1, 1)), sq_nonneg (x (1, 2)),
        sq_nonneg (x (2, 0)), sq_nonneg (x (2, 1)), sq_nonneg (x (2, 2))]
    · have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg Δ_0)).mp le_rfl
        (fun p : Fin 3 × Fin 3 => if p = (0, 0) then 1 else 0)
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, hΔ_val] at hle
      exact le_of_sq_le_sq (by nlinarith) (norm_nonneg Δ_0)
  have hfail : (2 / Real.sqrt 3) * ‖E‖ < (‖G‖ + Real.sqrt (‖G‖ ^ 2 + 4 * ‖E_perp‖ ^ 2)) / 2 := by
    rw [hEnorm, hGnorm, hEpnorm]
    have h5d : Real.sqrt (d ^ 2 + 4 * d ^ 2) = Real.sqrt 5 * d := by
      rw [show d ^ 2 + 4 * d ^ 2 = 5 * d ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hd.le]
    rw [h5d]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    have h2s3_lt : 2 / Real.sqrt 3 < 3 / 2 := by
      rw [div_lt_div_iff₀ hs3_pos (by norm_num)]
      have : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by rw [mul_pow, hsq3]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith
  exact ⟨hA_herm, hU_plus_iso, hU_iso, hG_herm, hU_Ep, hEnorm, hGnorm, hEpnorm, hΔnorm, hfail⟩

end QualificationControls

end

end BackwardError

