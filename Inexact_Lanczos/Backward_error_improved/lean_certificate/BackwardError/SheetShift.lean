module

public import BackwardError.GhostGeometry
public import BackwardError.MinimalLift

/-!
# SheetShift (Section 5.2: Theorems 5.6, 5.8, 5.9, 5.11, Corollaries 5.7, 5.10, Remarks 5.12–5.13, eqs. (5.7)–(5.16))

Unilateral sheet-shift intertwining, exact rigidity, off-cluster near-invariance, orthogonal
`r`-sheet saturation, universal squared-norm conservation, no-total-cancellation floor, explicit
bright uniform state and zero-sum dark subspace alignment, right singular-vector alignment, and
the Gram trace identity / excited-rank detection threshold:

1. **Unilateral sheet-shift operator `S` (eq. (5.7))**: `sheetShift N`, `‖sheetShift N‖ = 1` (`N > 0`),
   commuting with every sheetwise operator `sheetMap M` (hence `S A₀ = A₀ S`, `S E_i^{(0)} = E_i^{(0)} S`).
2. **Theorem 5.6 (`theorem_sheet_shift`, eqs. (5.8)–(5.9) & Theorem 6.1(iii) eq. (6.3))**:
   - global intertwining `S Φ_opt = Φ_opt K` (with `‖K‖ ≤ 1`),
   - prefix intertwining `S Φ_j = Φ_j K_j`, `S Φ_next = Φ_j K_next`,
   - exact backward-error commutator identity `K_j T_j - T_j K_j + K_next B_j_ext = Φ_j* (E_j^{pad} K_j - S E_j^{pad})`
     with operator norm at most `2 ‖E_j‖ ≤ 2 ‖E‖`.
   - **Rigidity converse (`sheet_shift_rigidity`)**: any `Φ_+` satisfying `S Φ_+ = Φ_+ K` and `D_opt Φ_+ = Q`
     equals `Φ_opt`.
3. **Corollary 5.7 (`corollary_off_cluster`, eq. (5.10) & Theorem 6.1(iii))**:
   - exact sheet-tail norm `‖S^b Ψ_C‖_F = ‖K_j^b Y_C‖_F` for every `b : ℕ`,
   - off-cluster coupling bound `‖K_{21}‖_F ≤ (2 √r ‖E_j‖ + ‖Z_C‖_F) / γ_C ≤ (2 √r α_opt + ‖Z_C‖_F) / γ_C`.
4. **Theorem 5.8 (`theorem_sheet_saturation`, eqs. (5.11)–(5.12))**:
   - bilateral near-orthogonality `0 ⪯ I_r - W_Cᵀ W_C ⪯ δ_sheet I_r` and `0 ⪯ I_r - W_C W_Cᵀ ⪯ δ_sheet I_r`,
   - per-sheet energy saturation `1 - δ_sheet ≤ ‖v_iᵀ Ψ_C^{(b)}‖² ≤ 1` and `‖Ψ_C^{(b)}‖_F² ∈ [1 - δ_sheet, 1 + δ_sheet]`,
   - sheet-interference formula `c_Cᵀ = 1_rᵀ W_C + t_Cᵀ` with `‖t_C‖_2 ≤ √(m - r) τ_r`.
5. **Theorem 5.9 (`theorem_energy_conservation`, eqs. (5.13)–(5.14))** and **Corollary 5.10 (`corollary_no_cancel`)**:
   - `|‖c_C‖ - √r| ≤ ρ_cons`, `|σ_1(X_C) - √r| ≤ ρ_cons + ‖ΔX_C‖_2`,
   - `(max 0 (√r - ρ_cons))² ≤ ∑ ‖x_ℓ‖² ≤ (√r + ρ_cons)² + ‖ΔX_C‖_F²`,
   - `max_ℓ ‖x_ℓ‖ ≥ 1 - ρ_cons / √r` and `‖(1 - v_i v_iᵀ) u_1‖ ≤ ‖ΔX_C‖_2 / (√r - ρ_cons)`.
6. **Theorem 5.11 (`theorem_bright_dark_sheets`, eq. (5.15))**:
   - `⟪ψ_unif, ψ_bright⟫ ≥ 1 - δ_sheet - 2 √((m - r)/r) τ_r`,
   - every unit dark state `ψ ∈ L_dark` satisfies `‖(1 - Π_{Z_r}) ψ‖ ≤ √(ε_C² + (m / r) τ_r²)`.
7. **Remark 5.12 (`remark_right_sv_alignment`)**:
   - `‖(1 - ĉ ĉᵀ) w_1‖ ≤ ‖ΔX_C‖_2² / σ_1(X_C)²`.
8. **Remark 5.13 (`remark_gram_trace_identity`, eq. (5.16))**:
   - `∑ ‖x_ℓ‖² = r + 2 tr(R_C)` and excited-rank singular-value count detection.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal

namespace BackwardError

noncomputable section

section UnilateralSheetShift

/-- Unilateral left shift on sheet sequences `z ↦ (z_1, z_2, …)` (eq. (5.7)). -/
def sheetShiftFun {N : ℕ} (z : SheetSpace N) : ℕ → EuclideanSpace ℝ (Fin N) :=
  fun b => z (b + 1)

lemma sheetShiftFun_memℓp {N : ℕ} (z : SheetSpace N) :
    Memℓp (sheetShiftFun z) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sheetShiftFun]
  exact (summable_nat_add_iff 1).mpr (sheet_summable_norm_sq z)

def sheetShiftVal {N : ℕ} (z : SheetSpace N) : SheetSpace N :=
  ⟨sheetShiftFun z, sheetShiftFun_memℓp z⟩

/-- **Unilateral sheet-shift operator `S : H₀ →L H₀`** (eq. (5.7)): `(S z) b = z (b + 1)`. -/
def sheetShift (N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := sheetShiftVal
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change (x + y) (b + 1) = x (b + 1) + y (b + 1)
        simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change (c • x) (b + 1) = c • x (b + 1)
        simp }
    1
    (fun z => by
      change ‖sheetShiftVal z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      have hsq : ‖sheetShiftVal z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
        have hsplit := (sheet_summable_norm_sq z).tsum_eq_zero_add
        rw [hsplit]
        have h0 : 0 ≤ ‖z 0‖ ^ 2 := sq_nonneg _
        change ∑' b : ℕ, ‖z (b + 1)‖ ^ 2 ≤ ‖z 0‖ ^ 2 + ∑' b : ℕ, ‖z (b + 1)‖ ^ 2
        linarith
      exact le_of_sq_le_sq hsq (norm_nonneg z))

@[simp]
lemma sheetShift_apply {N : ℕ} (z : SheetSpace N) (b : ℕ) :
    sheetShift N z b = z (b + 1) := rfl

lemma sheetShift_pow_apply {N : ℕ} (n : ℕ) (z : SheetSpace N) (b : ℕ) :
    ((sheetShift N) ^ n) z b = z (b + n) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, sheetShift_apply, ih, show b + 1 + n = b + (n + 1) by omega]

lemma sheetShift_norm_le (N : ℕ) : ‖sheetShift N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma sheetShift_norm_eq {N : ℕ} (hN : 0 < N) : ‖sheetShift N‖ = 1 := by
  apply le_antisymm (sheetShift_norm_le N)
  set e0 : EuclideanSpace ℝ (Fin N) := stdBasisVec ⟨0, hN⟩
  set f : ℕ → EuclideanSpace ℝ (Fin N) := fun b => if b = 1 then e0 else 0
  have hf_mem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := {1}) fun b hb => ?_
    have hne : b ≠ 1 := by simpa using hb
    simp [f, hne]
  set z : SheetSpace N := ⟨f, hf_mem⟩
  have hz1 : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, tsum_eq_single 1]
      · change ‖f 1‖ ^ 2 = 1 ^ 2
        simp [f, e0, stdBasisVec_norm]
      · intro b hb; change ‖f b‖ ^ 2 = 0; simp [f, hb]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hSz1 : ‖sheetShift N z‖ = 1 := by
    have hsq : ‖sheetShift N z‖ ^ 2 = 1 ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, tsum_eq_single 0]
      · change ‖f 1‖ ^ 2 = 1 ^ 2
        simp [f, e0, stdBasisVec_norm]
      · intro b hb
        change ‖f (b + 1)‖ ^ 2 = 0; simp [f, hb]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have h := (sheetShift N).le_opNorm z
  rwa [hz1, hSz1, mul_one] at h

/-- Sheetwise operators commute with `sheetShift`: `S (I_{ℓ²} ⊗ M) = (I_{ℓ²} ⊗ M) S`. -/
lemma sheetShift_comm_sheetMap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (sheetShift N).comp (sheetMap M) = (sheetMap M).comp (sheetShift N) := by
  ext z b; rfl

end UnilateralSheetShift

section TheoremSheetShift

/-- Paige's shift `K = paigeK m R` is a contraction (`‖K‖ ≤ 1`) whenever `Qᵀ Q = 1 + R + Rᵀ`, `R^m = 0`. -/
lemma paigeK_norm_le_one {m N M : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0) :
    ‖paigeK m R‖ ≤ 1 :=
  (paige_gram_identity hm hGram hR).2.1

/-- **Global sheet-shift intertwining** (`S Φ_opt = Φ_opt K`) on Chen's stacked lift `Φ_opt`. -/
lemma sheetShift_comp_stackedLift {m N M : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin N) (Fin M) ℝ) {R : Matrix (Fin M) (Fin M) ℝ} (hR : R ^ m = 0) :
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (stackedLift m Q R))
    (sheetShift N).comp Φ_opt = Φ_opt.comp (matCLM (paigeK m R)) := by
  intro Φ_opt
  have hKm : (paigeK m R) ^ m = 0 := paigeK_pow_zero hm hR
  ext1 x
  refine lp.ext (funext fun b => ?_)
  change (sheetEmbed m N (matCLM (stackedLift m Q R) x)) (b + 1) =
    (sheetEmbed m N (matCLM (stackedLift m Q R) (matCLM (paigeK m R) x))) b
  simp only [sheetEmbed_apply]
  by_cases hb1 : b + 1 < m
  · have hb : b < m := by omega
    simp only [hb1, hb, ↓reduceDIte]
    ext i
    simp only [WithLp.ofLp_toLp, matCLM_apply, Matrix.mulVec, dotProduct, stackedLift,
      Matrix.of_apply]
    change ∑ j : Fin M, (Q * paigeGamma m R * paigeK m R ^ (b + 1)) i j * x.ofLp j =
      ∑ j : Fin M, (Q * paigeGamma m R * paigeK m R ^ b) i j * (paigeK m R *ᵥ x.ofLp) j
    have h1 : ∑ j : Fin M, (Q * paigeGamma m R * paigeK m R ^ b) i j * (paigeK m R *ᵥ x.ofLp) j =
        ((Q * paigeGamma m R * paigeK m R ^ b) *ᵥ (paigeK m R *ᵥ x.ofLp)) i := rfl
    have h2 : ∑ j : Fin M, (Q * paigeGamma m R * paigeK m R ^ (b + 1)) i j * x.ofLp j =
        ((Q * paigeGamma m R * paigeK m R ^ (b + 1)) *ᵥ x.ofLp) i := rfl
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * paigeGamma m R), ← pow_succ]
  · by_cases hb : b < m
    · have hbm : b + 1 = m := by omega
      simp only [hb1, hb, ↓reduceDIte]
      ext i
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_toLp, matCLM_apply]
      symm
      change ((Q * paigeGamma m R * paigeK m R ^ b) *ᵥ (paigeK m R *ᵥ x.ofLp)) i = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * paigeGamma m R), ← pow_succ, hbm, hKm,
        Matrix.mul_zero, Matrix.zero_mulVec, Pi.zero_apply]
    · simp [hb1, hb]

/-- **Rigidity converse of Theorem 5.6 (p. 11)**:
Any bounded map `Φ_+ : ℝ^M →L H₀` satisfying `S Φ_+ = Φ_+ K` and `D_opt Φ_+ = Q`
(where `K = paigeK m R`, `R^m = 0`, `D_opt = √m • (sheetEmbed m N ∘ diagIsometry m N)*`)
necessarily equals `Φ_opt = sheetEmbed m N ∘ matCLM (stackedLift m Q R)`! -/
theorem sheet_shift_rigidity {m N M : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ} (hR : R ^ m = 0)
    (Φ_plus : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N) :
    let K := paigeK m R
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      Real.sqrt m • ((sheetEmbed m N).comp (matCLM (diagIsometry m N))).adjoint
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (stackedLift m Q R))
    (sheetShift N).comp Φ_plus = Φ_plus.comp (matCLM K) →
    D_opt.comp Φ_plus = matCLM Q →
    Φ_plus = Φ_opt := by
  intro K D_opt Φ_opt hshift hD
  have hKm : K ^ m = 0 := paigeK_pow_zero hm hR
  -- Iterated shift: `(S ^ b) ∘ Φ_plus = Φ_plus ∘ matCLM (K ^ b)`
  have hpow : ∀ b : ℕ, ((sheetShift N) ^ b).comp Φ_plus = Φ_plus.comp (matCLM (K ^ b)) := by
    intro b; induction b with
    | zero => simp [matCLM_one, clm_one_comp, clm_comp_one]
    | succ b ih =>
      rw [pow_succ', pow_succ']
      change (sheetShift N).comp (((sheetShift N) ^ b).comp Φ_plus) = _
      rw [ih, ← ContinuousLinearMap.comp_assoc, hshift, ContinuousLinearMap.comp_assoc, matCLM_comp]
  have hsheet_b : ∀ (x : EuclideanSpace ℝ (Fin M)) (b : ℕ),
      Φ_plus x b = Φ_plus (matCLM (K ^ b) x) 0 := fun x b => by
    have h := congrArg (fun f => f x 0) (hpow b)
    simp only [ContinuousLinearMap.comp_apply, sheetShift_pow_apply, zero_add] at h
    exact h
  -- Express `D_opt z = ∑_{b : Fin m} z b.1`
  have hD_sum : ∀ z : SheetSpace N, D_opt z = ∑ b : Fin m, z b.1 := by
    intro z
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    ext i
    dsimp only [D_opt]
    rw [smul_apply, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      matCLM_adjoint, sheetEmbed_adjoint_apply, matCLM_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, diagIsometry, Matrix.of_apply, Fintype.sum_prod_type,
      WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hsq : Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne'
      calc Real.sqrt (m : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * (z b.1).ofLp i)
          = (Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ))⁻¹) * (z b.1).ofLp i := by ring
        _ = (z b.1).ofLp i := by rw [hsq, one_mul]
    · intro j _ hj; simp [hj]
    · simp
  -- Geometric series `∑_{b : Fin m} K^b = (1 + R)` since `(1 - K) = Γ = (1 + R)⁻¹`
  have hgeom : (∑ b : Fin m, K ^ b.1) * paigeGamma m R = 1 := by
    have h1 : (∑ b ∈ Finset.range m, K ^ b) * (1 - K) = 1 - K ^ m := by
      have hcomm : Commute (1 : Matrix (Fin M) (Fin M) ℝ) K := Commute.one_left K
      simpa [geom_sum_mul] using (geom_sum_mul K m) |> fun h => by
        have h' : (∑ i ∈ Finset.range m, K ^ i) * (K - 1) = K ^ m - 1 := geom_sum_mul K m
        calc (∑ b ∈ Finset.range m, K ^ b) * (1 - K)
            = -((∑ b ∈ Finset.range m, K ^ b) * (K - 1)) := by
              rw [← Matrix.mul_neg]; congr 1; abel
          _ = -(K ^ m - 1) := by rw [h']
          _ = 1 - K ^ m := by abel
    have hK_def : 1 - K = paigeGamma m R := by dsimp only [K, paigeK]; abel
    rw [Fin.sum_univ_eq_sum_range (fun b => K ^ b) m, ← hK_def, h1, hKm, sub_zero]
  -- Sheet 0 of `Φ_plus`: `Φ_plus x 0 = matCLM (Q * Γ) x`
  have hsheet_0 : ∀ x : EuclideanSpace ℝ (Fin M),
      Φ_plus x 0 = matCLM (Q * paigeGamma m R) x := by
    intro x
    set y := matCLM (paigeGamma m R) x
    have hDy : D_opt (Φ_plus y) = matCLM Q y := congrArg (fun f => f y) hD
    rw [hD_sum] at hDy
    have hsum_eq : ∑ b : Fin m, Φ_plus y b.1 = Φ_plus x 0 := by
      calc ∑ b : Fin m, Φ_plus y b.1
          = ∑ b : Fin m, Φ_plus (matCLM (K ^ b.1) y) 0 :=
            Finset.sum_congr rfl fun b _ => hsheet_b y b.1
        _ = (∑ b : Fin m, Φ_plus (matCLM (K ^ b.1) y)) 0 := by
            -- Pull evaluation at sheet 0 outside finite sum
            clear hDy
            induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
        _ = Φ_plus (∑ b : Fin m, matCLM (K ^ b.1) y) 0 := by rw [map_sum]
        _ = Φ_plus ((matCLM (∑ b : Fin m, K ^ b.1)) y) 0 := by
            rw [matCLM_sum, sum_apply]
        _ = Φ_plus x 0 := by
            dsimp only [y]
            rw [← ContinuousLinearMap.comp_apply (matCLM (∑ b : Fin m, K ^ b.1)), matCLM_comp,
              hgeom, matCLM_one, one_apply_eq_self]
    rw [← hsum_eq, hDy]
    dsimp only [y]
    rw [← ContinuousLinearMap.comp_apply, matCLM_comp]
  -- Assemble sheet by sheet
  ext1 x
  refine lp.ext (funext fun b => ?_)
  rw [hsheet_b x b, hsheet_0 (matCLM (K ^ b) x)]
  change matCLM (Q * paigeGamma m R) (matCLM (K ^ b) x) =
    sheetEmbed m N (matCLM (stackedLift m Q R) x) b
  simp only [sheetEmbed_apply]
  by_cases hbm : b < m
  · simp only [hbm, ↓reduceDIte]
    ext i
    rw [← ContinuousLinearMap.comp_apply, matCLM_comp, matCLM_apply, matCLM_apply]
    simp [Matrix.mulVec, dotProduct, stackedLift, K]
  · simp only [hbm, ↓reduceDIte]
    have hKb0 : K ^ b = 0 := by
      have hge : m ≤ b := not_lt.mp hbm
      rw [show b = m + (b - m) by omega, pow_add, hKm, Matrix.zero_mul]
    rw [hKb0, matCLM_zero, zero_apply, map_zero]

/-- **Theorem 5.6 (`thm:sheet-shift`, eqs. (5.8)–(5.9)) & Theorem 6.1(iii) (eq. (6.3))**:
On Chen's stacked lift `Φ_opt = sheetEmbed m N ∘ matCLM (stackedLift m Q R)` with `K = paigeK m R`:
1. `S A₀ = A₀ S` and `S E_i^{(0)} = E_i^{(0)} S` for every `i`,
2. `S Φ_opt = Φ_opt K`, `S Φ_j = Φ_j K_j`, `S Φ_next = Φ_j K_next`,
3. Exact commutator identity (eq. (5.9) & eq. (6.3)):
   `matCLM (K_j * T_j - T_j * K_j + K_next * B_j_ext) = Φ_j* ∘ (E_j^{pad} ∘ K_j - S ∘ E_j^{pad})`,
4. Spectral norm bound: `‖K_j * T_j - T_j * K_j + K_next * B_j_ext‖ ≤ 2 ‖E_j‖ ≤ 2 ‖E‖`. -/
theorem theorem_sheet_shift {m N M_j M_k M p_next : ℕ} (hm : 0 < m)
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    {T_j : Matrix (Fin M_j) (Fin M_j) ℝ}
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (_hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {B_j_ext : Matrix (Fin p_next) (Fin M_j) ℝ}
    (hT_prefix : T_under * prefixIncl hMj = prefixIncl (hMj.trans hM) * T_j + ι_next * B_j_ext)
    {K_j : Matrix (Fin M_j) (Fin M_j) ℝ} {K_next : Matrix (Fin M_j) (Fin p_next) ℝ}
    (hK_prefix : paigeK m R * prefixIncl (hMj.trans hM) = prefixIncl (hMj.trans hM) * K_j)
    (hK_next : paigeK m R * ι_next = prefixIncl (hMj.trans hM) * K_next) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let E_j := E * prefixIncl hMj
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let Φ_j : EuclideanSpace ℝ (Fin M_j) →L[ℝ] SheetSpace N :=
      Φ_opt.comp (matCLM (prefixIncl (hMj.trans hM)))
    let Φ_next : EuclideanSpace ℝ (Fin p_next) →L[ℝ] SheetSpace N := Φ_opt.comp (matCLM ι_next)
    let E_j_pad : EuclideanSpace ℝ (Fin M_j) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM E_j)
    (sheetShift N).comp (sheetMap A) = (sheetMap A).comp (sheetShift N) ∧
    (∀ i : Fin sd.s, (sheetShift N).comp (sheetMap (sd.proj i)) = (sheetMap (sd.proj i)).comp (sheetShift N)) ∧
    (sheetShift N).comp Φ_opt = Φ_opt.comp (matCLM (paigeK m R)) ∧
    (sheetShift N).comp Φ_j = Φ_j.comp (matCLM K_j) ∧
    (sheetShift N).comp Φ_next = Φ_j.comp (matCLM K_next) ∧
    matCLM (K_j * T_j - T_j * K_j + K_next * B_j_ext) =
      Φ_j.adjoint.comp (E_j_pad.comp (matCLM K_j) - (sheetShift N).comp E_j_pad) ∧
    ‖K_j * T_j - T_j * K_j + K_next * B_j_ext‖ ≤ 2 * ‖E_j‖ ∧
    2 * ‖E_j‖ ≤ 2 * ‖E‖ := by
  intro U_plus U E E_j Φ_opt Φ_j Φ_next E_j_pad
  have hS_A : (sheetShift N).comp (sheetMap A) = (sheetMap A).comp (sheetShift N) :=
    sheetShift_comm_sheetMap A
  have hS_E : ∀ i : Fin sd.s, (sheetShift N).comp (sheetMap (sd.proj i)) =
      (sheetMap (sd.proj i)).comp (sheetShift N) := fun i => sheetShift_comm_sheetMap (sd.proj i)
  have hS_opt : (sheetShift N).comp Φ_opt = Φ_opt.comp (matCLM (paigeK m R)) :=
    sheetShift_comp_stackedLift hm Q hR
  have hS_j : (sheetShift N).comp Φ_j = Φ_j.comp (matCLM K_j) := by
    dsimp only [Φ_j]
    rw [← ContinuousLinearMap.comp_assoc, hS_opt, ContinuousLinearMap.comp_assoc, matCLM_comp,
      hK_prefix, ← matCLM_comp, ← ContinuousLinearMap.comp_assoc]
  have hS_next : (sheetShift N).comp Φ_next = Φ_j.comp (matCLM K_next) := by
    dsimp only [Φ_next, Φ_j]
    rw [← ContinuousLinearMap.comp_assoc, hS_opt, ContinuousLinearMap.comp_assoc, matCLM_comp,
      hK_next, ← matCLM_comp, ← ContinuousLinearMap.comp_assoc]
  have hU_plus_iso : U_plusᵀ * U_plus = 1 := stackedLift_isometry hm hGram hR
  have hΦ_opt_iso : Φ_opt.adjoint.comp Φ_opt = 1 := by
    dsimp only [Φ_opt]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hU_plus_iso, matCLM_one]
  have hΦ_j_iso : Φ_j.adjoint.comp Φ_j = 1 := by
    dsimp only [Φ_j]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc Φ_opt.adjoint, hΦ_opt_iso, clm_one_comp,
      matCLM_adjoint, matCLM_comp, prefixIncl_transpose_mul, matCLM_one]
  have hΦ_j_orth : Φ_j.adjoint.comp Φ_next = 0 := by
    dsimp only [Φ_j, Φ_next]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc Φ_opt.adjoint, hΦ_opt_iso, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hι_orth, matCLM_zero]
  have hprefix_comp : prefixIncl hM * prefixIncl hMj = prefixIncl (hMj.trans hM) := by
    ext i j
    simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hMj⟩]
    · simp
    · intro l _ hl; have : l.1 ≠ j.1 := fun h => hl (Fin.ext h); simp [this]
    · simp
  -- Core recurrence on `Φ_j`: `A₀ Φ_j = Φ_j T_j + Φ_next B_j_ext + E_j_pad`
  have hA0_Φj : (sheetMap A).comp Φ_j =
      Φ_j.comp (matCLM T_j) + Φ_next.comp (matCLM B_j_ext) + E_j_pad := by
    have hmat : coreMatrix m A * (U_plus * prefixIncl (hMj.trans hM)) =
        U_plus * prefixIncl (hMj.trans hM) * T_j + U_plus * ι_next * B_j_ext + E_j := by
      dsimp only [E_j, E, U]
      rw [Matrix.sub_mul, Matrix.mul_assoc (coreMatrix m A), Matrix.mul_assoc U_plus (prefixIncl hM),
        hprefix_comp, Matrix.mul_assoc U_plus T_under, hT_prefix, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      abel
    dsimp only [Φ_j, Φ_next, Φ_opt, E_j_pad]
    rw [ContinuousLinearMap.comp_assoc (sheetEmbed m N), ← ContinuousLinearMap.comp_assoc (sheetMap A),
      sheetMap_comp_sheetEmbed, ContinuousLinearMap.comp_assoc, matCLM_comp, matCLM_comp, hmat,
      matCLM_add, matCLM_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      ← matCLM_comp, ← matCLM_comp, ← matCLM_comp, ← matCLM_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  -- Apply `S` on the left vs `K_j` on the right of `hA0_Φj`
  have hlhs_S : (sheetShift N).comp ((sheetMap A).comp Φ_j) =
      Φ_j.comp (matCLM (K_j * T_j)) + Φ_j.comp (matCLM (K_next * B_j_ext)) +
        (sheetShift N).comp E_j_pad := by
    rw [hA0_Φj, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      ← ContinuousLinearMap.comp_assoc (sheetShift N), hS_j,
      ← ContinuousLinearMap.comp_assoc (sheetShift N), hS_next,
      ContinuousLinearMap.comp_assoc Φ_j, ContinuousLinearMap.comp_assoc Φ_j, matCLM_comp, matCLM_comp]
  have hrhs_K : ((sheetMap A).comp Φ_j).comp (matCLM K_j) =
      Φ_j.comp (matCLM (T_j * K_j)) + Φ_next.comp (matCLM (B_j_ext * K_j)) +
        E_j_pad.comp (matCLM K_j) := by
    rw [hA0_Φj, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc Φ_j, ContinuousLinearMap.comp_assoc Φ_next, matCLM_comp, matCLM_comp]
  have heq_SK : (sheetShift N).comp ((sheetMap A).comp Φ_j) =
      ((sheetMap A).comp Φ_j).comp (matCLM K_j) := by
    rw [← ContinuousLinearMap.comp_assoc, hS_A, ContinuousLinearMap.comp_assoc, hS_j,
      ← ContinuousLinearMap.comp_assoc]
  rw [hlhs_S, hrhs_K] at heq_SK
  -- Project with `Φ_j.adjoint` on the left
  have hcomm : matCLM (K_j * T_j - T_j * K_j + K_next * B_j_ext) =
      Φ_j.adjoint.comp (E_j_pad.comp (matCLM K_j) - (sheetShift N).comp E_j_pad) := by
    have hproj := congrArg (ContinuousLinearMap.comp Φ_j.adjoint) heq_SK
    simp only [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc Φ_j.adjoint,
      hΦ_j_iso, hΦ_j_orth, clm_one_comp, ContinuousLinearMap.zero_comp, add_zero] at hproj
    rw [ContinuousLinearMap.comp_assoc Φ_j.adjoint, ContinuousLinearMap.comp_assoc Φ_j.adjoint] at hproj
    rw [ContinuousLinearMap.comp_sub, matCLM_add, matCLM_sub]
    calc matCLM (K_j * T_j) - matCLM (T_j * K_j) + matCLM (K_next * B_j_ext)
        = (matCLM (K_j * T_j) + matCLM (K_next * B_j_ext) +
            Φ_j.adjoint.comp ((sheetShift N).comp E_j_pad)) -
          matCLM (T_j * K_j) - Φ_j.adjoint.comp ((sheetShift N).comp E_j_pad) := by abel
      _ = (matCLM (T_j * K_j) + Φ_j.adjoint.comp (E_j_pad.comp (matCLM K_j))) -
          matCLM (T_j * K_j) - Φ_j.adjoint.comp ((sheetShift N).comp E_j_pad) := by rw [hproj]
      _ = Φ_j.adjoint.comp (E_j_pad.comp (matCLM K_j)) -
          Φ_j.adjoint.comp ((sheetShift N).comp E_j_pad) := by abel
  -- Norm bounds `‖·‖ ≤ 2 ‖E_j‖ ≤ 2 ‖E‖`
  have hK_norm : ‖paigeK m R‖ ≤ 1 := paigeK_norm_le_one hm hGram hR
  have hKj_norm : ‖K_j‖ ≤ 1 := by
    have hKj_eq : K_j = (prefixIncl (hMj.trans hM))ᵀ * (paigeK m R * prefixIncl (hMj.trans hM)) := by
      rw [hK_prefix, ← Matrix.mul_assoc, prefixIncl_transpose_mul, Matrix.one_mul]
    rw [hKj_eq]
    have hI1 : ‖prefixIncl (hMj.trans hM)‖ ≤ 1 :=
      l2_opNorm_le_one_of_isometry (prefixIncl_transpose_mul _)
    have hIt1 : ‖(prefixIncl (hMj.trans hM))ᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hI1
    calc ‖(prefixIncl (hMj.trans hM))ᵀ * (paigeK m R * prefixIncl (hMj.trans hM))‖
        ≤ ‖(prefixIncl (hMj.trans hM))ᵀ‖ * ‖paigeK m R * prefixIncl (hMj.trans hM)‖ := l2_opNorm_mul_le _ _
      _ ≤ ‖(prefixIncl (hMj.trans hM))ᵀ‖ * (‖paigeK m R‖ * ‖prefixIncl (hMj.trans hM)‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * (1 * 1) := mul_le_mul hIt1
          (mul_le_mul hK_norm hI1 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 1 := by ring
  have hΦj_adj_norm : ‖Φ_j.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖Φ_j x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΦ_j_iso,
        one_apply_eq_self]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have hEj_pad_norm : ‖E_j_pad‖ ≤ ‖E_j‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E_j) fun x => ?_
    dsimp only [E_j_pad]
    rw [ContinuousLinearMap.comp_apply, sheetEmbed_norm]
    simpa [matCLM_norm] using (matCLM E_j).le_opNorm x
  have hcomm_norm : ‖K_j * T_j - T_j * K_j + K_next * B_j_ext‖ ≤ 2 * ‖E_j‖ := by
    rw [← matCLM_norm, hcomm]
    calc ‖Φ_j.adjoint.comp (E_j_pad.comp (matCLM K_j) - (sheetShift N).comp E_j_pad)‖
        ≤ ‖Φ_j.adjoint‖ * ‖E_j_pad.comp (matCLM K_j) - (sheetShift N).comp E_j_pad‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖E_j_pad.comp (matCLM K_j)‖ + ‖(sheetShift N).comp E_j_pad‖) :=
          mul_le_mul hΦj_adj_norm (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖E_j_pad‖ * ‖matCLM K_j‖ + ‖sheetShift N‖ * ‖E_j_pad‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)) zero_le_one
      _ ≤ 1 * (‖E_j‖ * 1 + 1 * ‖E_j‖) := by
          rw [matCLM_norm]
          have h1 : ‖E_j_pad‖ * ‖K_j‖ ≤ ‖E_j‖ * 1 :=
            mul_le_mul hEj_pad_norm hKj_norm (norm_nonneg _) (norm_nonneg _)
          have h2 : ‖sheetShift N‖ * ‖E_j_pad‖ ≤ 1 * ‖E_j‖ :=
            mul_le_mul (sheetShift_norm_le N) hEj_pad_norm (norm_nonneg _) zero_le_one
          linarith
      _ = 2 * ‖E_j‖ := by ring
  have hEj_le_E : 2 * ‖E_j‖ ≤ 2 * ‖E‖ := by
    have h1 : ‖E_j‖ ≤ ‖E‖ := by
      dsimp only [E_j]
      calc ‖E * prefixIncl hMj‖ ≤ ‖E‖ * ‖prefixIncl hMj‖ := l2_opNorm_mul_le _ _
        _ ≤ ‖E‖ * 1 := mul_le_mul_of_nonneg_left
            (l2_opNorm_le_one_of_isometry (prefixIncl_transpose_mul hMj)) (norm_nonneg E)
        _ = ‖E‖ := mul_one _
    linarith
  exact ⟨hS_A, hS_E, hS_opt, hS_j, hS_next, hcomm, hcomm_norm, hEj_le_E⟩

/-- **Corollary 5.7 (`cor:off-cluster`, eq. (5.10)) & Theorem 6.1(iii) transfer**:
1. Exact sheet-tail norm: `opFrobNorm ((S ^ b) ∘ Ψ_C) = frobNorm (K_j ^ b * Y_C)` for every `b : ℕ`.
2. Off-cluster invariance & coupling bound: given complementary orthonormal Ritz basis
   `Y_perp : Matrix (Fin M_j) (Fin r_perp) ℝ` (`Y_C Y_Cᵀ + Y_perp Y_perpᵀ = 1`, `T_j Y_perp = Y_perp diag θ'`)
   separated from `θ` by `γ_C > 0`, `S Ψ_C = Ψ_C K_C + Φ_j Y_perp K_{21}` with
   `frobNorm K_{21} ≤ (2 √r ‖E_j‖ + frobNorm Z_C) / γ_C ≤ (2 √r ‖E‖ + frobNorm Z_C) / γ_C`. -/
theorem corollary_off_cluster {m N M_j M_k M p_next r r_perp : ℕ} (hm : 0 < m)
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    {T_j : Matrix (Fin M_j) (Fin M_j) ℝ}
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {B_j_ext : Matrix (Fin p_next) (Fin M_j) ℝ}
    (hT_prefix : T_under * prefixIncl hMj = prefixIncl (hMj.trans hM) * T_j + ι_next * B_j_ext)
    {K_j : Matrix (Fin M_j) (Fin M_j) ℝ} {K_next : Matrix (Fin M_j) (Fin p_next) ℝ}
    (hK_prefix : paigeK m R * prefixIncl (hMj.trans hM) = prefixIncl (hMj.trans hM) * K_j)
    (hK_next : paigeK m R * ι_next = prefixIncl (hMj.trans hM) * K_next)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ) (hTYC : T_j * Y_C = Y_C * Matrix.diagonal θ) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let E_j := E * prefixIncl hMj
    let Φ_j : EuclideanSpace ℝ (Fin M_j) →L[ℝ] SheetSpace N :=
      ((sheetEmbed m N).comp (matCLM U_plus)).comp (matCLM (prefixIncl (hMj.trans hM)))
    let Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N := Φ_j.comp (matCLM Y_C)
    let Z_C := B_j_ext * Y_C
    (∀ b : ℕ, opFrobNorm (((sheetShift N) ^ b).comp Ψ_C) = frobNorm (K_j ^ b * Y_C)) ∧
    (∀ (Y_perp : Matrix (Fin M_j) (Fin r_perp) ℝ) (θ' : Fin r_perp → ℝ) (γ_C : ℝ),
      Y_perpᵀ * Y_perp = 1 →
      Y_C * Y_Cᵀ + Y_perp * Y_perpᵀ = 1 →
      Y_perpᵀ * T_j = Matrix.diagonal θ' * Y_perpᵀ →
      0 < γ_C →
      (∀ (ℓ' : Fin r_perp) (ℓ : Fin r), γ_C ≤ |θ' ℓ' - θ ℓ|) →
      let K_C := Y_Cᵀ * K_j * Y_C
      let K_21 := Y_perpᵀ * K_j * Y_C
      (sheetShift N).comp Ψ_C =
        Ψ_C.comp (matCLM K_C) + (Φ_j.comp (matCLM Y_perp)).comp (matCLM K_21) ∧
      frobNorm K_21 ≤ (2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C) / γ_C ∧
      (2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C) / γ_C ≤
        (2 * Real.sqrt r * ‖E‖ + frobNorm Z_C) / γ_C) := by
  intro U_plus U E E_j Φ_j Ψ_C Z_C
  obtain ⟨_, _, _, hS_j, _, hcomm, hcomm_norm, hEj_le_E⟩ :=
    theorem_sheet_shift hm sd hGram hR hι_iso hι_orth hT_prefix hK_prefix hK_next
  have hU_plus_iso : U_plusᵀ * U_plus = 1 := stackedLift_isometry hm hGram hR
  have hΦ_j_norm : ∀ x : EuclideanSpace ℝ (Fin M_j), ‖Φ_j x‖ = ‖x‖ := fun x => by
    dsimp only [Φ_j]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sheetEmbed_norm]
    have hsq : ‖matCLM U_plus (matCLM (prefixIncl (hMj.trans hM)) x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← ContinuousLinearMap.comp_apply, matCLM_comp, matCLM_apply, norm_toLp_sq,
        norm_sq_eq_dotProduct, dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ, hU_plus_iso, Matrix.one_mul, prefixIncl_transpose_mul,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hS_j_pow : ∀ b : ℕ, ((sheetShift N) ^ b).comp Φ_j = Φ_j.comp (matCLM (K_j ^ b)) := by
    intro b; induction b with
    | zero => simp [matCLM_one, clm_one_comp, clm_comp_one]
    | succ b ih =>
      rw [pow_succ', pow_succ']
      change (sheetShift N).comp (((sheetShift N) ^ b).comp Φ_j) = _
      rw [ih, ← ContinuousLinearMap.comp_assoc, hS_j, ContinuousLinearMap.comp_assoc, matCLM_comp]
  have htail : ∀ b : ℕ, opFrobNorm (((sheetShift N) ^ b).comp Ψ_C) = frobNorm (K_j ^ b * Y_C) := by
    intro b
    dsimp only [Ψ_C]
    rw [← ContinuousLinearMap.comp_assoc, hS_j_pow b, ContinuousLinearMap.comp_assoc, matCLM_comp,
      opFrobNorm_comp_isometry_left hΦ_j_norm, opFrobNorm_matCLM]
  refine ⟨htail, fun Y_perp θ' γ_C hYp hcomp hYpT hγ_pos hsep => ?_⟩
  intro K_C K_21
  -- 1. Decomposition `S Ψ_C = Ψ_C K_C + Φ_j Y_perp K_21`
  have hdecomp : (sheetShift N).comp Ψ_C =
      Ψ_C.comp (matCLM K_C) + (Φ_j.comp (matCLM Y_perp)).comp (matCLM K_21) := by
    dsimp only [Ψ_C, K_C, K_21]
    rw [← ContinuousLinearMap.comp_assoc, hS_j, ContinuousLinearMap.comp_assoc Φ_j,
      ContinuousLinearMap.comp_assoc Φ_j, ContinuousLinearMap.comp_assoc Φ_j,
      matCLM_comp, matCLM_comp, matCLM_comp, ← ContinuousLinearMap.comp_add, ← matCLM_add]
    congr 2
    calc K_j * Y_C = 1 * (K_j * Y_C) := (Matrix.one_mul _).symm
      _ = (Y_C * Y_Cᵀ + Y_perp * Y_perpᵀ) * (K_j * Y_C) := by rw [hcomp]
      _ = Y_C * (Y_Cᵀ * K_j * Y_C) + Y_perp * (Y_perpᵀ * K_j * Y_C) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
  -- 2. Sylvester equation for `K_21`: `K_21 diag(θ) - diag(θ') K_21 = Y_perpᵀ * C * Y_C - (Y_perpᵀ K_next) Z_C`
  set C := K_j * T_j - T_j * K_j + K_next * B_j_ext
  have hsylv : K_21 * Matrix.diagonal θ - Matrix.diagonal θ' * K_21 =
      Y_perpᵀ * C * Y_C - (Y_perpᵀ * K_next) * Z_C := by
    dsimp only [K_21, C, Z_C]
    calc Y_perpᵀ * K_j * Y_C * Matrix.diagonal θ - Matrix.diagonal θ' * (Y_perpᵀ * K_j * Y_C)
        = Y_perpᵀ * K_j * (Y_C * Matrix.diagonal θ) - (Matrix.diagonal θ' * Y_perpᵀ) * K_j * Y_C := by
          simp only [Matrix.mul_assoc]
      _ = Y_perpᵀ * K_j * (T_j * Y_C) - (Y_perpᵀ * T_j) * K_j * Y_C := by rw [hTYC, hYpT]
      _ = Y_perpᵀ * (K_j * T_j - T_j * K_j + K_next * B_j_ext) * Y_C -
            Y_perpᵀ * K_next * (B_j_ext * Y_C) := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
          abel
  have hK21_frob_le : γ_C * frobNorm K_21 ≤ frobNorm (Y_perpᵀ * C * Y_C - (Y_perpᵀ * K_next) * Z_C) := by
    have hsq : (γ_C * frobNorm K_21) ^ 2 ≤
        frobNormSq (K_21 * Matrix.diagonal θ - Matrix.diagonal θ' * K_21) := by
      rw [mul_pow, frobNorm_sq, frobNormSq, frobNormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      have hentry : (K_21 * Matrix.diagonal θ - Matrix.diagonal θ' * K_21) ℓ' ℓ =
          (θ ℓ - θ' ℓ') * K_21 ℓ' ℓ := by
        simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        ring
      rw [hentry, mul_pow]
      have hsep2 : γ_C ^ 2 ≤ (θ ℓ - θ' ℓ') ^ 2 := by
        rw [← sq_abs (θ ℓ - θ' ℓ'), abs_sub_comm]
        exact pow_le_pow_left₀ hγ_pos.le (hsep ℓ' ℓ) 2
      exact mul_le_mul_of_nonneg_right hsep2 (sq_nonneg _)
    rw [hsylv] at hsq
    rw [← frobNorm_sq] at hsq
    exact le_of_sq_le_sq hsq (frobNorm_nonneg _)
  have hYCY_frob : frobNorm (Y_perpᵀ * C * Y_C) ≤ 2 * Real.sqrt r * ‖E_j‖ := by
    rw [← opFrobNorm_matCLM]
    calc opFrobNorm (matCLM (Y_perpᵀ * C * Y_C))
        ≤ Real.sqrt r * ‖matCLM (Y_perpᵀ * C * Y_C)‖ := opFrobNorm_le_sqrt_mul_opNorm _
      _ = Real.sqrt r * ‖Y_perpᵀ * C * Y_C‖ := by rw [matCLM_norm]
      _ ≤ Real.sqrt r * (2 * ‖E_j‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          have hYp_n : ‖Y_perpᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hYp
          have hYC_n : ‖Y_C‖ ≤ 1 := l2_opNorm_le_one_of_isometry hYC
          calc ‖Y_perpᵀ * C * Y_C‖
              ≤ ‖Y_perpᵀ * C‖ * ‖Y_C‖ := l2_opNorm_mul_le _ _
            _ ≤ (‖Y_perpᵀ‖ * ‖C‖) * ‖Y_C‖ :=
                mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
            _ ≤ (1 * (2 * ‖E_j‖)) * 1 :=
                mul_le_mul (mul_le_mul hYp_n hcomm_norm (norm_nonneg _) zero_le_one) hYC_n
                  (norm_nonneg _) (by positivity)
            _ = 2 * ‖E_j‖ := by ring
      _ = 2 * Real.sqrt r * ‖E_j‖ := by ring
  have hKnZ_frob : frobNorm ((Y_perpᵀ * K_next) * Z_C) ≤ frobNorm Z_C := by
    have hK_norm : ‖paigeK m R‖ ≤ 1 := paigeK_norm_le_one hm hGram hR
    have hKn_norm : ‖K_next‖ ≤ 1 := by
      have hKn_eq : K_next = (prefixIncl (hMj.trans hM))ᵀ * (paigeK m R * ι_next) := by
        rw [hK_next, ← Matrix.mul_assoc, prefixIncl_transpose_mul, Matrix.one_mul]
      rw [hKn_eq]
      have hIt1 : ‖(prefixIncl (hMj.trans hM))ᵀ‖ ≤ 1 := by
        rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry (prefixIncl_transpose_mul _)
      have hι1 : ‖ι_next‖ ≤ 1 := l2_opNorm_le_one_of_isometry hι_iso
      calc ‖(prefixIncl (hMj.trans hM))ᵀ * (paigeK m R * ι_next)‖
          ≤ ‖(prefixIncl (hMj.trans hM))ᵀ‖ * ‖paigeK m R * ι_next‖ := l2_opNorm_mul_le _ _
        _ ≤ ‖(prefixIncl (hMj.trans hM))ᵀ‖ * (‖paigeK m R‖ * ‖ι_next‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := mul_le_mul hIt1
            (mul_le_mul hK_norm hι1 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by ring
    have hYp_n : ‖Y_perpᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hYp
    calc frobNorm ((Y_perpᵀ * K_next) * Z_C)
        ≤ ‖Y_perpᵀ * K_next‖ * frobNorm Z_C := frobNorm_mul_le_l2_opNorm_mul_frobNorm _ _
      _ ≤ (‖Y_perpᵀ‖ * ‖K_next‖) * frobNorm Z_C :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (frobNorm_nonneg _)
      _ ≤ (1 * 1) * frobNorm Z_C :=
          mul_le_mul_of_nonneg_right (mul_le_mul hYp_n hKn_norm (norm_nonneg _) zero_le_one)
            (frobNorm_nonneg _)
      _ = frobNorm Z_C := by ring
  have htri : frobNorm (Y_perpᵀ * C * Y_C - (Y_perpᵀ * K_next) * Z_C) ≤
      2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C := by
    rw [sub_eq_add_neg]
    calc frobNorm (Y_perpᵀ * C * Y_C + -((Y_perpᵀ * K_next) * Z_C))
        ≤ frobNorm (Y_perpᵀ * C * Y_C) + frobNorm (-((Y_perpᵀ * K_next) * Z_C)) := frobNorm_add_le _ _
      _ = frobNorm (Y_perpᵀ * C * Y_C) + frobNorm ((Y_perpᵀ * K_next) * Z_C) := by
          congr 1; unfold frobNorm frobNormSq; simp
      _ ≤ 2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C := add_le_add hYCY_frob hKnZ_frob
  have hb1 : frobNorm K_21 ≤ (2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C) / γ_C :=
    (le_div_iff₀ hγ_pos).mpr (by linarith [hK21_frob_le.trans htri])
  have hb2 : (2 * Real.sqrt r * ‖E_j‖ + frobNorm Z_C) / γ_C ≤
      (2 * Real.sqrt r * ‖E‖ + frobNorm Z_C) / γ_C := by
    refine div_le_div_of_nonneg_right ?_ hγ_pos.le
    have : 2 * Real.sqrt r * ‖E_j‖ ≤ 2 * Real.sqrt r * ‖E‖ := by
      have := mul_le_mul_of_nonneg_left hEj_le_E (Real.sqrt_nonneg r)
      linarith
    linarith
  exact ⟨hdecomp, hb1, hb2⟩

end TheoremSheetShift

section SimpleSheetSaturation

/-- Helper: sheet `b` block matrix `Ψ_C^{(b)} : Matrix (Fin N) (Fin r) ℝ` extracted from
an `r`-column lifted cluster `Ψ_C : ℝ^r →L SheetSpace N`. -/
def sheetBlock {N r : ℕ} (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N) (b : ℕ) :
    Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun a ℓ => (Ψ_C (stdBasisVec ℓ) b).ofLp a

/-- Elementary positive-semidefinite trace bound for real symmetric matrices:
if `S` is PSD, then `xᵀ S x ≤ trace S * (xᵀ x)` for every `x`. -/
lemma psd_quad_le_trace {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef)
    (x : Fin r → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ Matrix.trace S * (x ⬝ᵥ x) := by
  have hle := posSemidef_le_trace_smul_one hS
  have h0 := hle.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h0
  linarith

/-- Helper for Theorem 5.8: contraction bound `‖W_C‖ ≤ 1`, rank-1 Pythagorean decomposition,
and sheet-energy/trace identities `τ_r²`, `ε_C²`, `trace (1 - W_Cᵀ W_C) ≤ δ_sheet`. -/
private lemma simple_sheet_sat_core {m N r : ℕ} (hrm : r ≤ m)
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin r)) (b : ℕ), m ≤ b → Ψ_C x b = 0) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let W_C : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun b ℓ => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp
    let τ_r : ℝ := opFrobNorm (((sheetShift N) ^ r).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    ‖W_C‖ ≤ 1 ∧
    (∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ^ 2 = (v_i ⬝ᵥ y.ofLp) ^ 2 + ‖matCLM (1 - P_i) y‖ ^ 2) ∧
    τ_r ^ 2 = ∑ ℓ : Fin r, ∑ b ∈ Finset.Ico r m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 ∧
    ε_C ^ 2 = ∑ ℓ : Fin r, ∑ b ∈ Finset.range m, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 ∧
    Matrix.trace (1 - W_Cᵀ * W_C) ≤ ε_C ^ 2 + τ_r ^ 2 := by
  intro P_i W_C τ_r ε_C
  set P_fun : EuclideanSpace ℝ (Fin r) → ℕ → EuclideanSpace ℝ (Fin N) :=
    fun a b => if hb : b < r then a.ofLp ⟨b, hb⟩ • WithLp.toLp 2 v_i else 0
  have hP_mem : ∀ a : EuclideanSpace ℝ (Fin r), Memℓp (P_fun a) 2 := fun a => by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range r) fun b hb => ?_
    have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
    simp [P_fun, hnot]
  have hv_norm : ‖(WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_toLp_sq, hv_unit, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  set P : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N :=
    LinearMap.mkContinuous
      { toFun := fun a => ⟨P_fun a, hP_mem a⟩
        map_add' := fun x y => by
          refine lp.ext (funext fun b => ?_)
          change P_fun (x + y) b = P_fun x b + P_fun y b
          dsimp only [P_fun]; split_ifs
          · simp [add_smul]
          · simp
        map_smul' := fun c x => by
          refine lp.ext (funext fun b => ?_)
          change P_fun (c • x) b = c • P_fun x b
          dsimp only [P_fun]; split_ifs
          · simp [smul_smul]
          · simp }
      1
      (fun a => by
        change ‖(⟨P_fun a, hP_mem a⟩ : SheetSpace N)‖ ≤ 1 * ‖a‖
        rw [one_mul]
        have hsq : ‖(⟨P_fun a, hP_mem a⟩ : SheetSpace N)‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range r)]
          · rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbr : b < r := Finset.mem_range.mp hb
            change ‖P_fun a b‖ ^ 2 = _
            simp only [P_fun, hbr, ↓reduceDIte, norm_smul, Real.norm_eq_abs, hv_norm, mul_one,
              sq_abs]
          · intro b hb
            have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
            change ‖P_fun a b‖ ^ 2 = 0; simp [P_fun, hnot]
        exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))
  have hP_norm : ∀ a : EuclideanSpace ℝ (Fin r), ‖P a‖ = ‖a‖ := fun a => by
    have hsq : ‖P a‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range r)]
      · rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbr : b < r := Finset.mem_range.mp hb
        change ‖P_fun a b‖ ^ 2 = _
        simp only [P_fun, hbr, ↓reduceDIte, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
      · intro b hb
        have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
        change ‖P_fun a b‖ ^ 2 = 0; simp [P_fun, hnot]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hP_adj : ∀ z : SheetSpace N,
      P.adjoint z = WithLp.toLp 2 (fun b : Fin r => v_i ⬝ᵥ (z b.1).ofLp) := fun z => by
    refine ext_inner_left ℝ fun a => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range r)]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbr : b < r := Finset.mem_range.mp hb
      change ⟪P_fun a b, z b⟫_ℝ = _
      simp only [P_fun, hbr, ↓reduceDIte, inner_smul_left, RCLike.conj_to_real, star_trivial]
      have hin : ⟪(WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N)), z b⟫_ℝ = v_i ⬝ᵥ (z b).ofLp := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hin, mul_comm]
    · intro b hb
      have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
      change ⟪P_fun a b, z b⟫_ℝ = 0; simp [P_fun, hnot]
  have hW_clm : matCLM W_C = P.adjoint.comp Ψ_C := by
    ext1 x
    have hx : x = ∑ ℓ : Fin r, x.ofLp ℓ • stdBasisVec ℓ := eq_sum_stdBasisVec x
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_smul, map_smul]; congr 1
    ext b
    rw [ContinuousLinearMap.comp_apply, hP_adj]
    simp [matCLM_apply, stdBasisVec, dotProduct, W_C]
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hW_norm : ‖W_C‖ ≤ 1 := by
    rw [← matCLM_norm, hW_clm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hPadj : ‖P.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by rw [one_mul, hP_norm]
    calc ‖P.adjoint (Ψ_C x)‖ ≤ ‖P.adjoint‖ * ‖Ψ_C x‖ := P.adjoint.le_opNorm _
      _ ≤ 1 * ‖x‖ := by rw [hΨ_norm]; exact mul_le_mul_of_nonneg_right hPadj (norm_nonneg x)
  have hP_pyth : ∀ y : EuclideanSpace ℝ (Fin N),
      ‖y‖ ^ 2 = (v_i ⬝ᵥ y.ofLp) ^ 2 + ‖matCLM (1 - P_i) y‖ ^ 2 := fun y => by
    have hPy : matCLM P_i y = (v_i ⬝ᵥ y.ofLp) • WithLp.toLp 2 v_i := by
      ext a; simp only [matCLM_apply, P_i, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hsplit : y = matCLM P_i y + matCLM (1 - P_i) y := by
      rw [← add_apply, ← matCLM_add, add_sub_cancel, matCLM_one, one_apply_eq_self]
    have horth : ⟪matCLM P_i y, matCLM (1 - P_i) y⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
        ← ContinuousLinearMap.comp_apply, matCLM_comp]
      have h0 : P_iᵀ * (1 - P_i) = 0 := by
        have hsym : P_iᵀ = P_i := by ext a b; simp [P_i, Matrix.vecMulVec_apply, mul_comm]
        have hidem : P_i * P_i = P_i := by
          ext a b; simp only [Matrix.mul_apply, P_i, Matrix.vecMulVec_apply]
          calc ∑ k, (v_i a * v_i k) * (v_i k * v_i b)
              = v_i a * (v_i ⬝ᵥ v_i) * v_i b := by
                simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => by ring
            _ = v_i a * v_i b := by rw [hv_unit]; ring
        rw [hsym, Matrix.mul_sub, Matrix.mul_one, hidem, sub_self]
      rw [h0, matCLM_zero, zero_apply, inner_zero_right]
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hPy, norm_smul, Real.norm_eq_abs,
      hv_norm, mul_one, sq_abs]
  have hsheet_sum : ∀ ℓ : Fin r,
      ∑ b ∈ Finset.range m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 = 1 := fun ℓ => by
    have h1 : ‖Ψ_C (stdBasisVec ℓ)‖ ^ 2 = 1 := by rw [hΨ_norm, stdBasisVec_norm, one_pow]
    rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range m)] at h1
    · exact h1
    · intro b hb; rw [hΨ_supp _ b (not_lt.mp (by simpa [Finset.mem_range] using hb)), norm_zero,
        zero_pow two_ne_zero]
  have hτ_sq : τ_r ^ 2 = ∑ ℓ : Fin r, ∑ b ∈ Finset.Ico r m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 := by
    dsimp only [τ_r]; rw [opFrobNorm_sq]; unfold opFrobNormSq
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range (m - r))]
    · rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by rw [sheetShift_pow_apply, add_comm]
    · intro j hj
      have hge : m - r ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj)
      rw [sheetShift_pow_apply, hΨ_supp _ (j + r) (by omega), norm_zero, zero_pow two_ne_zero]
  have hε_sq : ε_C ^ 2 =
      ∑ ℓ : Fin r, ∑ b ∈ Finset.range m, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 := by
    dsimp only [ε_C]; rw [opFrobNorm_sq]; unfold opFrobNormSq
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      change ‖Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b‖ ^ 2 = _
      have hsub : Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b =
          matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b) := by
        rw [sheetMap_apply, matCLM_sub, matCLM_one, sub_apply, one_apply_eq_self]
      rw [hsub]
    · intro b hb
      have hge : m ≤ b := not_lt.mp (by simpa [Finset.mem_range] using hb)
      change ‖Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b‖ ^ 2 = 0
      rw [sheetMap_apply, hΨ_supp _ b hge, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
  have htr_le : Matrix.trace (1 - W_Cᵀ * W_C) ≤ ε_C ^ 2 + τ_r ^ 2 := by
    have htr_eq : Matrix.trace (1 - W_Cᵀ * W_C) = (r : ℝ) - frobNormSq W_C := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, frobNormSq_eq_trace_transpose_mul]
    have hfrob_W : frobNormSq W_C =
        ∑ ℓ : Fin r, ∑ b ∈ Finset.range r, (v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) ^ 2 := by
      unfold frobNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbr : b < r := Finset.mem_range.mp hb
      simp [W_C, hbr]
    have hsplit_r : (r : ℝ) =
        ∑ ℓ : Fin r, (∑ b ∈ Finset.range r, (v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) ^ 2 +
          ∑ b ∈ Finset.range r, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 +
          ∑ b ∈ Finset.Ico r m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2) := by
      calc (r : ℝ) = ∑ _ℓ : Fin r, (1 : ℝ) := by simp
        _ = ∑ ℓ : Fin r, ∑ b ∈ Finset.range m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ => (hsheet_sum ℓ).symm
        _ = ∑ ℓ : Fin r, (∑ b ∈ Finset.range r, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 +
              ∑ b ∈ Finset.Ico r m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2) :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_range_add_sum_Ico _ hrm).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            congr 1
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => hP_pyth (Ψ_C (stdBasisVec ℓ) b)
    have hrem_le : ∑ ℓ : Fin r, ∑ b ∈ Finset.range r,
        ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 ≤ ε_C ^ 2 := by
      rw [hε_sq]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrm) (fun _ _ _ => sq_nonneg _)
    rw [htr_eq, hfrob_W]
    simp only [Finset.sum_add_distrib] at hsplit_r
    linarith [hsplit_r, hrem_le, hτ_sq]
  exact ⟨hW_norm, hP_pyth, hτ_sq, hε_sq, htr_le⟩

/-- **Theorem 5.8 (`thm:sheet-saturation`, eqs. (5.11)–(5.12))**:
Orthogonal `r`-sheet saturation and sheet-interference formula for a simple eigenvalue (`m_i = 1`,
unit eigenvector `v_i`, `P_i = v_i v_iᵀ`) and any `m`-sheet supported lifted cluster
`Ψ_C : ℝ^r →L SheetSpace N` (`r ≤ m`, `Ψ_C* Ψ_C = 1`, `(Ψ_C x) b = 0` for `b ≥ m`,
`X_C = D_opt Ψ_C` with `D_opt z = ∑_{b < m} z b`):
1. Bilateral near-orthogonality (eq. (5.11)):
   `0 ⪯ I_r - W_Cᵀ W_C ⪯ δ_sheet I_r` and `0 ⪯ I_r - W_C W_Cᵀ ⪯ δ_sheet I_r`,
2. Sheet-energy saturation for every `b : Fin r`:
   `1 - δ_sheet ≤ ‖v_iᵀ Ψ_C^{(b)}‖² ≤ 1` and `1 - δ_sheet ≤ ‖Ψ_C^{(b)}‖_F² ≤ 1 + δ_sheet`,
3. Sheet-interference formula (eq. (5.12)):
   `c_C = W_Cᵀ 1_r + t_C` with `‖t_C‖_2 ≤ √(m - r) τ_r` (and `c_C ℓ = ∑_{b < r} W_C b ℓ + t_C ℓ`). -/
theorem theorem_sheet_saturation {m N r : ℕ} (hrm : r ≤ m)
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin r)) (b : ℕ), m ≤ b → Ψ_C x b = 0) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let W_C : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun b ℓ => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp
    let τ_r : ℝ := opFrobNorm (((sheetShift N) ^ r).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ_sheet : ℝ := ε_C ^ 2 + τ_r ^ 2
    let c_C : Fin r → ℝ := fun ℓ => ∑ b : Fin m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp
    let t_C : Fin r → ℝ := fun ℓ => ∑ b ∈ Finset.Ico r m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp
    (1 - W_Cᵀ * W_C).PosSemidef ∧
    (δ_sheet • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef ∧
    (1 - W_C * W_Cᵀ).PosSemidef ∧
    (δ_sheet • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef ∧
    (∀ b : Fin r,
      let row_b : Fin r → ℝ := fun ℓ => W_C b ℓ
      1 - δ_sheet ≤ row_b ⬝ᵥ row_b ∧ row_b ⬝ᵥ row_b ≤ 1 ∧
      1 - δ_sheet ≤ frobNormSq (sheetBlock Ψ_C b.1) ∧
      frobNormSq (sheetBlock Ψ_C b.1) ≤ 1 + δ_sheet) ∧
    (c_C = W_Cᵀ *ᵥ (fun _ : Fin r => (1 : ℝ)) + t_C) ∧
    ‖WithLp.toLp 2 t_C‖ ≤ Real.sqrt ((m - r : ℕ) : ℝ) * τ_r := by
  intro P_i W_C τ_r ε_C δ_sheet c_C t_C
  obtain ⟨hW_norm, hP_pyth, hτ_sq, hε_sq, htr_le⟩ :=
    simple_sheet_sat_core hrm hv_unit Ψ_C hΨ_iso hΨ_supp
  have hWTW_psd : (1 - W_Cᵀ * W_C).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        ← dotProduct_mulVec_self]
      have hle := (l2_opNorm_le_iff_dotProduct zero_le_one).mp hW_norm x
      rw [one_pow, one_mul] at hle; linarith
  have hWWT_psd : (1 - W_C * W_Cᵀ).PosSemidef := by
    have hWt_norm : ‖W_Cᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have hle := (l2_opNorm_le_iff_dotProduct zero_le_one).mp hWt_norm x
      rw [one_pow, one_mul, dotProduct_mulVec_self, Matrix.transpose_transpose] at hle
      linarith
  have htr_same : Matrix.trace (1 - W_C * W_Cᵀ) = Matrix.trace (1 - W_Cᵀ * W_C) := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm W_C W_Cᵀ]
  have hWTW_ub : (δ_sheet • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 := psd_quad_le_trace hWTW_psd x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h1
      have h2 : Matrix.trace (1 - W_Cᵀ * W_C) * (x ⬝ᵥ x) ≤ δ_sheet * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right htr_le (dotProduct_self_nonneg x)
      linarith [h1, h2]
  have hWWT_ub : (δ_sheet • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 := psd_quad_le_trace hWWT_psd x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, htr_same] at h1
      have h2 : Matrix.trace (1 - W_Cᵀ * W_C) * (x ⬝ᵥ x) ≤ δ_sheet * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right htr_le (dotProduct_self_nonneg x)
      linarith [h1, h2]
  -- Per-sheet energy saturation for each `b : Fin r`
  have hsheet_sat : ∀ b : Fin r,
      let row_b : Fin r → ℝ := fun ℓ => W_C b ℓ
      1 - δ_sheet ≤ row_b ⬝ᵥ row_b ∧ row_b ⬝ᵥ row_b ≤ 1 ∧
      1 - δ_sheet ≤ frobNormSq (sheetBlock Ψ_C b.1) ∧
      frobNormSq (sheetBlock Ψ_C b.1) ≤ 1 + δ_sheet := by
    intro b row_b
    set e_b : Fin r → ℝ := Pi.single b 1
    have heb1 : e_b ⬝ᵥ e_b = 1 := by
      rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_single b]
      · simp [e_b]
      · intro j _ hj; simp [e_b, Pi.single_eq_of_ne hj]
      · simp
    have hdiag_val : e_b ⬝ᵥ ((W_C * W_Cᵀ) *ᵥ e_b) = row_b ⬝ᵥ row_b := by
      have h1 := dotProduct_mulVec_self W_Cᵀ e_b
      rw [Matrix.transpose_transpose] at h1
      rw [← h1]
      congr 1 <;> (ext ℓ; simp [Matrix.mulVec, dotProduct, e_b, Pi.single_apply, row_b])
    have hlo_b : 1 - δ_sheet ≤ row_b ⬝ᵥ row_b := by
      have h0 := hWWT_ub.dotProduct_mulVec_nonneg e_b
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, heb1, mul_one, hdiag_val] at h0
      linarith
    have hhi_b : row_b ⬝ᵥ row_b ≤ 1 := by
      have h0 := hWWT_psd.dotProduct_mulVec_nonneg e_b
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        heb1, hdiag_val] at h0
      linarith
    have hfrob_b : frobNormSq (sheetBlock Ψ_C b.1) =
        row_b ⬝ᵥ row_b + ∑ ℓ : Fin r, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 := by
      unfold frobNormSq
      rw [Finset.sum_comm]
      have h1 : ∑ ℓ : Fin r, ∑ a : Fin N, (sheetBlock Ψ_C b.1 a ℓ) ^ 2 =
          ∑ ℓ : Fin r, ‖Ψ_C (stdBasisVec ℓ) b.1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]; rfl
      rw [h1, dotProduct_self_eq_sum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => hP_pyth (Ψ_C (stdBasisVec ℓ) b.1)
    have hperp_nn : 0 ≤ ∑ ℓ : Fin r, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hperp_le : ∑ ℓ : Fin r, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 ≤ ε_C ^ 2 := by
      have hsingle : ∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x) → g b.1 ≤ ∑ x ∈ Finset.range m, g x :=
        fun g hg => Finset.single_le_sum (fun x _ => hg x)
          (Finset.mem_range.mpr (lt_of_lt_of_le b.2 hrm))
      dsimp only [P_i]
      rw [hε_sq]
      exact Finset.sum_le_sum fun ℓ _ =>
        hsingle (fun x => ‖matCLM (1 - Matrix.vecMulVec v_i v_i) (Ψ_C (stdBasisVec ℓ) x)‖ ^ 2)
          fun _ => sq_nonneg _
    have hτ_nn : 0 ≤ τ_r ^ 2 := sq_nonneg _
    exact ⟨hlo_b, hhi_b, by linarith [hfrob_b, hlo_b, hperp_nn],
      by dsimp only [δ_sheet]; linarith [hfrob_b, hhi_b, hperp_le, hτ_nn]⟩
  -- Sheet-interference formula `c_C = W_Cᵀ 1_r + t_C` and Cauchy–Schwarz bound on `t_C`
  have hinterf : c_C = W_Cᵀ *ᵥ (fun _ : Fin r => (1 : ℝ)) + t_C := by
    ext ℓ
    dsimp only [c_C, t_C]
    rw [Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eq_sum_range (fun b => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) m,
      ← Finset.sum_range_add_sum_Ico _ hrm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [W_C]
  have htC_le : ‖WithLp.toLp 2 t_C‖ ≤ Real.sqrt ((m - r : ℕ) : ℝ) * τ_r := by
    have hsq : ‖WithLp.toLp 2 t_C‖ ^ 2 ≤ (Real.sqrt ((m - r : ℕ) : ℝ) * τ_r) ^ 2 := by
      rw [norm_toLp_sq, dotProduct_self_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hτ_sq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico r m) (fun _ => (1 : ℝ))
        (fun b => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp)
      simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcs
      have hpt : ∑ b ∈ Finset.Ico r m, (v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) ^ 2 ≤
          ∑ b ∈ Finset.Ico r m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        linarith [hP_pyth (Ψ_C (stdBasisVec ℓ) b), sq_nonneg ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖]
      exact hcs.trans (mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg _))
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (opFrobNorm_nonneg _))
  exact ⟨hWTW_psd, hWTW_ub, hWWT_psd, hWWT_ub, hsheet_sat, hinterf, htC_le⟩

/-- **Theorem 5.9 (`thm:energy-conservation`, eqs. (5.13)–(5.14)) & Corollary 5.10 (`cor:no-cancel`)**:
Universal squared-norm conservation, `√r` bright-state amplification, no-total-cancellation floor,
and denominator-protected bright SVD error floor for a simple eigenvalue (`m_i = 1`). -/
theorem theorem_energy_conservation_and_no_cancel {m N r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin r)) (b : ℕ), m ≤ b → Ψ_C x b = 0)
    (X_C : Matrix (Fin N) (Fin r) ℝ)
    (hX_sum : ∀ (a : Fin N) (ℓ : Fin r), X_C a ℓ = ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let c_C : Fin r → ℝ := X_Cᵀ *ᵥ v_i
    let ΔX_C : Matrix (Fin N) (Fin r) ℝ := (1 - P_i) * X_C
    let τ_r : ℝ := opFrobNorm (((sheetShift N) ^ r).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ_sheet : ℝ := ε_C ^ 2 + τ_r ^ 2
    let ρ_cons : ℝ := Real.sqrt r * δ_sheet + Real.sqrt ((m - r : ℕ) : ℝ) * τ_r
    let σ₁ : ℝ := singVal X_C ⟨0, by simpa using hr⟩
    δ_sheet < 1 →
    |‖WithLp.toLp 2 c_C‖ - Real.sqrt r| ≤ ρ_cons ∧
    |σ₁ - Real.sqrt r| ≤ ρ_cons + ‖ΔX_C‖ ∧
    frobNormSq X_C = ‖WithLp.toLp 2 c_C‖ ^ 2 + frobNormSq ΔX_C ∧
    (max 0 (Real.sqrt r - ρ_cons)) ^ 2 ≤ frobNormSq X_C ∧
    frobNormSq X_C ≤ (Real.sqrt r + ρ_cons) ^ 2 + frobNormSq ΔX_C ∧
    (∃ ℓ : Fin r, 1 - ρ_cons / Real.sqrt r ≤ ‖matCLM X_C (stdBasisVec ℓ)‖) ∧
    (ρ_cons < Real.sqrt r →
      ∀ (w₁ : EuclideanSpace ℝ (Fin r)) (u₁ : EuclideanSpace ℝ (Fin N)),
        ‖w₁‖ = 1 → matCLM X_C w₁ = σ₁ • u₁ →
        ‖matCLM (1 - P_i) u₁‖ ≤ ‖ΔX_C‖ / (Real.sqrt r - ρ_cons)) := by
  intro P_i c_C ΔX_C τ_r ε_C δ_sheet ρ_cons σ₁ hδ_lt
  obtain ⟨_, _, hWWT_psd, hWWT_ub, _, hinterf, htC_le⟩ :=
    theorem_sheet_saturation hrm hv_unit Ψ_C hΨ_iso hΨ_supp
  obtain ⟨_, hgram, _, _, hc_le_σ, hσ_le_add, hsimple_ext⟩ :=
    corollary_svd_extract_simple hr hv_unit X_C Ψ_C hΨ_iso
  set W_C : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun b ℓ => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp
  set t_C : Fin r → ℝ := fun ℓ => ∑ b ∈ Finset.Ico r m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp
  set ones : Fin r → ℝ := fun _ => 1
  -- Show `c_C` agrees with the sheet-sum definition in `theorem_sheet_saturation`
  have hc_eq : c_C = fun ℓ => ∑ b : Fin m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp := by
    ext ℓ
    dsimp only [c_C]
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ a : Fin N, X_Cᵀ ℓ a * v_i a =
        ∑ a : Fin N, ∑ b : Fin m, v_i a * (Ψ_C (stdBasisVec ℓ) b.1).ofLp a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.transpose_apply, hX_sum a ℓ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [h1, Finset.sum_comm]
    rfl
  have hc_split : c_C = W_Cᵀ *ᵥ ones + t_C := hc_eq.trans hinterf
  -- Bounds on `‖W_Cᵀ *ᵥ ones‖`: `√r (1 - δ_sheet) ≤ ‖W_Cᵀ *ᵥ ones‖ ≤ √r`
  have hones_sq : ones ⬝ᵥ ones = (r : ℝ) := by simp [ones, dotProduct]
  have hWTones_sq_ub : (W_Cᵀ *ᵥ ones) ⬝ᵥ (W_Cᵀ *ᵥ ones) ≤ (r : ℝ) := by
    have h0 := hWWT_psd.dotProduct_mulVec_nonneg ones
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hones_sq] at h0
    rw [dotProduct_mulVec_self, Matrix.transpose_transpose]
    linarith
  have hWTones_sq_lb : (1 - δ_sheet) * (r : ℝ) ≤ (W_Cᵀ *ᵥ ones) ⬝ᵥ (W_Cᵀ *ᵥ ones) := by
    have h0 := hWWT_ub.dotProduct_mulVec_nonneg ones
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hones_sq] at h0
    rw [dotProduct_mulVec_self, Matrix.transpose_transpose]
    linarith
  have hWTones_ub : ‖(WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r))‖ ≤ Real.sqrt r := by
    have hsq : ‖(WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤ (Real.sqrt r) ^ 2 := by
      rw [norm_toLp_sq, Real.sq_sqrt (Nat.cast_nonneg r)]; exact hWTones_sq_ub
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hWTones_lb : Real.sqrt r * (1 - δ_sheet) ≤
      ‖(WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r))‖ := by
    have hδ_nn : 0 ≤ δ_sheet := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1m_nn : 0 ≤ 1 - δ_sheet := by linarith
    have hsq : (Real.sqrt r * (1 - δ_sheet)) ^ 2 ≤
        ‖(WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), norm_toLp_sq]
      have hsq_le : (1 - δ_sheet) ^ 2 ≤ 1 - δ_sheet := by nlinarith
      calc (r : ℝ) * (1 - δ_sheet) ^ 2 ≤ (r : ℝ) * (1 - δ_sheet) :=
            mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg r)
        _ = (1 - δ_sheet) * (r : ℝ) := mul_comm _ _
        _ ≤ (W_Cᵀ *ᵥ ones) ⬝ᵥ (W_Cᵀ *ᵥ ones) := hWTones_sq_lb
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  -- 1. Triangle inequality on `c_C = W_Cᵀ ones + t_C`: `|‖c_C‖ - √r| ≤ ρ_cons`
  have hc_abs : |‖WithLp.toLp 2 c_C‖ - Real.sqrt r| ≤ ρ_cons := by
    have hvec_add : (WithLp.toLp 2 c_C : EuclideanSpace ℝ (Fin r)) =
        WithLp.toLp 2 (W_Cᵀ *ᵥ ones) + WithLp.toLp 2 t_C := by
      ext ℓ; exact congrFun hc_split ℓ
    have hub : ‖WithLp.toLp 2 c_C‖ ≤ Real.sqrt r + ρ_cons := by
      rw [hvec_add]
      have h1 := norm_add_le (WithLp.toLp 2 (W_Cᵀ *ᵥ ones)) (WithLp.toLp 2 t_C)
      have hδ_nn : 0 ≤ Real.sqrt r * δ_sheet :=
        mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      dsimp only [ρ_cons]
      linarith [h1, hWTones_ub, htC_le]
    have hlb : Real.sqrt r - ρ_cons ≤ ‖WithLp.toLp 2 c_C‖ := by
      have h1 : ‖(WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r))‖ ≤
          ‖WithLp.toLp 2 c_C‖ + ‖WithLp.toLp 2 t_C‖ := by
        have hsub : (WithLp.toLp 2 (W_Cᵀ *ᵥ ones) : EuclideanSpace ℝ (Fin r)) =
            WithLp.toLp 2 c_C - WithLp.toLp 2 t_C := by rw [hvec_add]; abel
        rw [hsub]; exact norm_sub_le _ _
      dsimp only [ρ_cons]
      linarith [h1, hWTones_lb, htC_le]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- 2. Singular value bound `|σ₁ - √r| ≤ ρ_cons + ‖ΔX_C‖`
  have hσ_abs : |σ₁ - Real.sqrt r| ≤ ρ_cons + ‖ΔX_C‖ := by
    rw [abs_le]
    have h1 := abs_le.mp hc_abs
    constructor <;> linarith [hc_le_σ, hσ_le_add, norm_nonneg ΔX_C]
  -- 3. Exact squared Frobenius identity `‖X_C‖_F² = ‖c_C‖² + ‖ΔX_C‖_F²`
  have hfrob_eq : frobNormSq X_C = ‖WithLp.toLp 2 c_C‖ ^ 2 + frobNormSq ΔX_C := by
    rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul, hgram,
      Matrix.trace_add, norm_toLp_sq, dotProduct_self_eq_sum_sq]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq]
    rfl
  -- 4. Two-sided total squared physical norm (eq. (5.14))
  have hfrob_lb : (max 0 (Real.sqrt r - ρ_cons)) ^ 2 ≤ frobNormSq X_C := by
    have h1 : max 0 (Real.sqrt r - ρ_cons) ≤ ‖WithLp.toLp 2 c_C‖ :=
      max_le (norm_nonneg _) (by linarith [(abs_le.mp hc_abs).1])
    have hsq := pow_le_pow_left₀ (le_max_left _ _) h1 2
    linarith [hfrob_eq, frobNormSq_nonneg ΔX_C]
  have hfrob_ub : frobNormSq X_C ≤ (Real.sqrt r + ρ_cons) ^ 2 + frobNormSq ΔX_C := by
    have h1 : ‖WithLp.toLp 2 c_C‖ ≤ Real.sqrt r + ρ_cons := by linarith [(abs_le.mp hc_abs).2]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [hfrob_eq]
  -- 5. Corollary 5.10: no-total-cancellation floor `∃ ℓ, 1 - ρ_cons / √r ≤ ‖x_ℓ‖`
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hex_max : ∃ ℓ : Fin r, 1 - ρ_cons / Real.sqrt r ≤ ‖matCLM X_C (stdBasisVec ℓ)‖ := by
    by_contra hall; push Not at hall
    have hsum_lt : ∑ ℓ : Fin r, ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 <
        (r : ℝ) * (max 0 (1 - ρ_cons / Real.sqrt r)) ^ 2 := by
      have hpos_m : 0 < 1 - ρ_cons / Real.sqrt r := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (norm_nonneg _) ((hall ⟨0, hr⟩).trans_le hle)
      rw [max_eq_right hpos_m.le]
      calc ∑ ℓ : Fin r, ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2
          < ∑ _ℓ : Fin r, (1 - ρ_cons / Real.sqrt r) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun ℓ _ => ?_
            exact sq_lt_sq' (by linarith [norm_nonneg (matCLM X_C (stdBasisVec ℓ))]) (hall ℓ)
        _ = (r : ℝ) * (1 - ρ_cons / Real.sqrt r) ^ 2 := by simp
    have hsum_eq : ∑ ℓ : Fin r, ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 = frobNormSq X_C := by
      rw [← opFrobNormSq_matCLM]; rfl
    have hrhs_eq : (r : ℝ) * (max 0 (1 - ρ_cons / Real.sqrt r)) ^ 2 =
        (max 0 (Real.sqrt r - ρ_cons)) ^ 2 := by
      have hfactor : Real.sqrt r * max 0 (1 - ρ_cons / Real.sqrt r) =
          max 0 (Real.sqrt r - ρ_cons) := by
        rw [mul_max_of_nonneg _ _ hsqrt_pos.le, mul_zero, mul_sub, mul_one,
          mul_div_cancel₀ _ hsqrt_pos.ne']
      rw [← hfactor, mul_pow, Real.sq_sqrt hr_pos.le]
    rw [hsum_eq, hrhs_eq] at hsum_lt
    linarith [hfrob_lb]
  -- 6. Corollary 5.10: bright SVD angle floor when `ρ_cons < √r`
  refine ⟨hc_abs, hσ_abs, hfrob_eq, hfrob_lb, hfrob_ub, hex_max, fun hρ_lt w₁ u₁ hw1 hXu => ?_⟩
  have hc_ge : Real.sqrt r - ρ_cons ≤ ‖WithLp.toLp 2 c_C‖ := by linarith [(abs_le.mp hc_abs).1]
  have hdiff_pos : 0 < Real.sqrt r - ρ_cons := by linarith
  have hc_pos : 0 < ‖WithLp.toLp 2 c_C‖ := lt_of_lt_of_le hdiff_pos hc_ge
  obtain ⟨_, _, hsvd⟩ := hsimple_ext hc_pos
  obtain ⟨h1, h2⟩ := hsvd w₁ u₁ hw1 hXu
  exact (h1.trans h2).trans (div_le_div_of_nonneg_left (norm_nonneg ΔX_C) hdiff_pos hc_ge)

/-- **Theorem 5.11 (`thm:bright-dark-sheets`, eq. (5.15))**:
Explicit bright uniform state `ψ_unif = r^{-1/2} ∑_{b < r} (e_b ⊗ v_i)` and zero-sum dark
subspace `Z_r = {∑_{b < r} a_b (e_b ⊗ v_i) : ∑ a_b = 0}`:
1. Bright alignment (eq. (5.15)):
   `⟪ψ_unif, ψ_bright⟫ ≥ 1 - δ_sheet - 2 √((m - r)/r) τ_r`,
2. Dark alignment: for every unit `ψ = Ψ_C w` with `c_C ⬝ᵥ w = 0`,
   `‖(1 - Π_{Z_r}) ψ‖ ≤ √(ε_C² + (m / r) τ_r²)`. -/
theorem theorem_bright_dark_sheets {m N r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin r)) (b : ℕ), m ≤ b → Ψ_C x b = 0)
    (X_C : Matrix (Fin N) (Fin r) ℝ)
    (hX_sum : ∀ (a : Fin N) (ℓ : Fin r), X_C a ℓ = ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let c_C : Fin r → ℝ := X_Cᵀ *ᵥ v_i
    let τ_r : ℝ := opFrobNorm (((sheetShift N) ^ r).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ_sheet : ℝ := ε_C ^ 2 + τ_r ^ 2
    let ψ_unif_fun : ℕ → EuclideanSpace ℝ (Fin N) :=
      fun b => if b < r then (1 / Real.sqrt r) • WithLp.toLp 2 v_i else 0
    ∀ (hψu_mem : Memℓp ψ_unif_fun 2),
      let ψ_unif : SheetSpace N := ⟨ψ_unif_fun, hψu_mem⟩
      (0 < ‖WithLp.toLp 2 c_C‖ → δ_sheet < 1 →
        let ψ_bright : SheetSpace N := Ψ_C (‖WithLp.toLp 2 c_C‖⁻¹ • WithLp.toLp 2 c_C)
        1 - δ_sheet - 2 * Real.sqrt (((m - r : ℕ) : ℝ) / (r : ℝ)) * τ_r ≤
          ⟪ψ_unif, ψ_bright⟫_ℝ) ∧
      (∀ w : EuclideanSpace ℝ (Fin r), ‖w‖ = 1 → c_C ⬝ᵥ w.ofLp = 0 →
        let ψ := Ψ_C w
        let z_proj_fun : ℕ → EuclideanSpace ℝ (Fin N) :=
          fun b => if b < r then
            (v_i ⬝ᵥ (ψ b).ofLp - (∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp) / (r : ℝ)) • WithLp.toLp 2 v_i
          else 0
        ∀ (hzp_mem : Memℓp z_proj_fun 2),
          let P_Zr_ψ : SheetSpace N := ⟨z_proj_fun, hzp_mem⟩
          ‖ψ - P_Zr_ψ‖ ≤ Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (r : ℝ)) * τ_r ^ 2)) := by
  intro P_i c_C τ_r ε_C δ_sheet ψ_unif_fun hψu_mem ψ_unif
  obtain ⟨_, hWTW_ub, _, _, _, hinterf, htC_le⟩ :=
    theorem_sheet_saturation hrm hv_unit Ψ_C hΨ_iso hΨ_supp
  set W_C : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun b ℓ => v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp
  set t_C : Fin r → ℝ := fun ℓ => ∑ b ∈ Finset.Ico r m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp
  set ones : Fin r → ℝ := fun _ => 1
  have hc_eq : c_C = fun ℓ => ∑ b : Fin m, v_i ⬝ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp := by
    ext ℓ
    dsimp only [c_C]
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ a : Fin N, X_Cᵀ ℓ a * v_i a =
        ∑ a : Fin N, ∑ b : Fin m, v_i a * (Ψ_C (stdBasisVec ℓ) b.1).ofLp a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.transpose_apply, hX_sum a ℓ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [h1, Finset.sum_comm]
    rfl
  have hc_split : c_C = W_Cᵀ *ᵥ ones + t_C := hc_eq.trans hinterf
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hv_norm : ‖(WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_toLp_sq, hv_unit, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  -- Helper: `v_i ⬝ᵥ (Ψ_C x b).ofLp = (W_C *ᵥ x.ofLp) b` for `b : Fin r`
  have hW_mulVec : ∀ (x : EuclideanSpace ℝ (Fin r)) (b : Fin r),
      v_i ⬝ᵥ (Ψ_C x b.1).ofLp = (W_C *ᵥ x.ofLp) b := fun x b => by
    conv_lhs => rw [eq_sum_stdBasisVec x, map_sum]
    have hsum_b : (∑ ℓ : Fin r, Ψ_C (x.ofLp ℓ • stdBasisVec ℓ)) b.1 =
        ∑ ℓ : Fin r, x.ofLp ℓ • Ψ_C (stdBasisVec ℓ) b.1 := by
      have h : ∀ s : Finset (Fin r), (∑ ℓ ∈ s, Ψ_C (x.ofLp ℓ • stdBasisVec ℓ)) b.1 =
          ∑ ℓ ∈ s, x.ofLp ℓ • Ψ_C (stdBasisVec ℓ) b.1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, map_smul,
            lp.coeFn_smul, Pi.smul_apply, ih]
      exact h Finset.univ
    rw [hsum_b]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, W_C, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
  -- Helper: `⟪ψ_unif, Ψ_C x⟫ = r^{-1/2} (ones ⬝ᵥ (W_C *ᵥ x.ofLp))`
  have hinner_unif : ∀ x : EuclideanSpace ℝ (Fin r),
      ⟪ψ_unif, Ψ_C x⟫_ℝ = (1 / Real.sqrt r) * ((W_Cᵀ *ᵥ ones) ⬝ᵥ x.ofLp) := fun x => by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range r)]
    · rw [← Fin.sum_univ_eq_sum_range]
      have h1 : ∑ b : Fin r, ⟪ψ_unif b.1, Ψ_C x b.1⟫_ℝ =
          (1 / Real.sqrt r) * ∑ b : Fin r, v_i ⬝ᵥ (Ψ_C x b.1).ofLp := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change ⟪ψ_unif_fun b.1, Ψ_C x b.1⟫_ℝ = _
        simp only [ψ_unif_fun, b.2, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
        congr 1
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [h1]
      congr 1
      calc ∑ b : Fin r, v_i ⬝ᵥ (Ψ_C x b.1).ofLp
          = ∑ b : Fin r, ones b * (W_C *ᵥ x.ofLp) b :=
            Finset.sum_congr rfl fun b _ => by rw [hW_mulVec x b]; simp [ones]
        _ = ones ⬝ᵥ (W_C *ᵥ x.ofLp) := rfl
        _ = (W_Cᵀ *ᵥ ones) ⬝ᵥ x.ofLp := by
            rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
    · intro b hb
      have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
      change ⟪ψ_unif_fun b, Ψ_C x b⟫_ℝ = 0
      simp [ψ_unif_fun, hnot]
  constructor
  · -- Part 1: bright state alignment (eq. (5.15))
    intro hc_pos hδ_lt ψ_bright
    obtain ⟨hc_abs, _, _, _, _, _, _⟩ :=
      theorem_energy_conservation_and_no_cancel hr hrm hv_unit Ψ_C hΨ_iso hΨ_supp X_C hX_sum hδ_lt
    have hc_lb : Real.sqrt r - (Real.sqrt r * δ_sheet + Real.sqrt ((m - r : ℕ) : ℝ) * τ_r) ≤
        ‖WithLp.toLp 2 c_C‖ := by linarith [(abs_le.mp hc_abs).1]
    dsimp only [ψ_bright]
    rw [hinner_unif]
    have hWT_eq : W_Cᵀ *ᵥ ones = c_C - t_C := by rw [hc_split]; abel
    have hdot : (W_Cᵀ *ᵥ ones) ⬝ᵥ (‖WithLp.toLp 2 c_C‖⁻¹ • WithLp.toLp 2 c_C).ofLp =
        ‖WithLp.toLp 2 c_C‖ - ‖WithLp.toLp 2 c_C‖⁻¹ * (t_C ⬝ᵥ c_C) := by
      rw [hWT_eq, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, sub_dotProduct,
        ← norm_toLp_sq c_C, mul_sub]
      congr 1
      field_simp [hc_pos.ne']
    have hcs_tc : t_C ⬝ᵥ c_C ≤ ‖WithLp.toLp 2 t_C‖ * ‖WithLp.toLp 2 c_C‖ := by
      have h1 := real_inner_le_norm (WithLp.toLp 2 t_C) (WithLp.toLp 2 c_C)
      have hin : ⟪(WithLp.toLp 2 t_C : EuclideanSpace ℝ (Fin r)), WithLp.toLp 2 c_C⟫_ℝ = t_C ⬝ᵥ c_C := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rwa [hin] at h1
    have hdiv_tc : ‖WithLp.toLp 2 c_C‖⁻¹ * (t_C ⬝ᵥ c_C) ≤ ‖WithLp.toLp 2 t_C‖ := by
      have h1 := mul_le_mul_of_nonneg_left hcs_tc (inv_nonneg.mpr hc_pos.le)
      have h2 : ‖WithLp.toLp 2 c_C‖⁻¹ * (‖WithLp.toLp 2 t_C‖ * ‖WithLp.toLp 2 c_C‖) =
          ‖WithLp.toLp 2 t_C‖ := by field_simp [hc_pos.ne']
      linarith
    have hnum : Real.sqrt r * (1 - δ_sheet) - 2 * Real.sqrt ((m - r : ℕ) : ℝ) * τ_r ≤
        (W_Cᵀ *ᵥ ones) ⬝ᵥ (‖WithLp.toLp 2 c_C‖⁻¹ • WithLp.toLp 2 c_C).ofLp := by
      rw [hdot]; linarith [hc_lb, hdiv_tc, htC_le]
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt r)
    have hsimp : (1 / Real.sqrt r) *
        (Real.sqrt r * (1 - δ_sheet) - 2 * Real.sqrt ((m - r : ℕ) : ℝ) * τ_r) =
        1 - δ_sheet - 2 * Real.sqrt (((m - r : ℕ) : ℝ) / (r : ℝ)) * τ_r := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hsqrt_pos.ne']
    linarith
  · -- Part 2: dark state alignment `‖ψ - Π_{Z_r} ψ‖ ≤ √(ε_C² + (m / r) τ_r²)`
    intro w hw1 hcw ψ z_proj_fun hzp_mem P_Zr_ψ
    -- Compute `‖ψ - Π_{Z_r} ψ‖²` directly by sheets!
    have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖Ψ_C x‖ = ‖x‖ := fun x => by
      have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
          one_apply_eq_self]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    set μ_w : ℝ := (∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp) / (r : ℝ)
    -- Step 2a: relate `∑_{j < r} v_i ⬝ᵥ ψ_j` to `- t_C ⬝ᵥ w` (using `c_C ⬝ᵥ w = 0`)
    have hsum_w : ∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp = -(t_C ⬝ᵥ w.ofLp) := by
      have h1 : ∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp = (W_Cᵀ *ᵥ ones) ⬝ᵥ w.ofLp := by
        calc ∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp
            = ∑ j : Fin r, ones j * (W_C *ᵥ w.ofLp) j :=
              Finset.sum_congr rfl fun j _ => by rw [hW_mulVec w j]; simp [ones]
          _ = ones ⬝ᵥ (W_C *ᵥ w.ofLp) := rfl
          _ = (W_Cᵀ *ᵥ ones) ⬝ᵥ w.ofLp := by
              rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
      have h2 : (W_Cᵀ *ᵥ ones) ⬝ᵥ w.ofLp + t_C ⬝ᵥ w.ofLp = 0 := by
        rw [← add_dotProduct, ← hc_split]; exact hcw
      linarith
    have hμ_sq : (r : ℝ) * μ_w ^ 2 ≤ (((m - r : ℕ) : ℝ) / (r : ℝ)) * τ_r ^ 2 := by
      have hcs : (t_C ⬝ᵥ w.ofLp) ^ 2 ≤ ‖WithLp.toLp 2 t_C‖ ^ 2 * ‖w‖ ^ 2 := by
        have h1 := abs_real_inner_le_norm (WithLp.toLp 2 t_C) w
        have hin : ⟪(WithLp.toLp 2 t_C : EuclideanSpace ℝ (Fin r)), w⟫_ℝ = t_C ⬝ᵥ w.ofLp := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [hin] at h1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs, mul_pow] using h2
      rw [hw1, one_pow, mul_one] at hcs
      have ht_sq : ‖WithLp.toLp 2 t_C‖ ^ 2 ≤ ((m - r : ℕ) : ℝ) * τ_r ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htC_le 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
      dsimp only [μ_w]
      rw [hsum_w, neg_div, neg_sq, div_pow]
      have heq : (r : ℝ) * ((t_C ⬝ᵥ w.ofLp) ^ 2 / (r : ℝ) ^ 2) = (t_C ⬝ᵥ w.ofLp) ^ 2 / (r : ℝ) := by
        field_simp [hr_pos.ne']
      rw [heq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hcs.trans ht_sq) hr_pos.le
    -- Step 2b: `‖ψ - P_Zr_ψ‖² = (1 - ‖W_C *ᵥ w‖²) + r * μ_w²`
    have hpyth_dark : ‖ψ - P_Zr_ψ‖ ^ 2 = (w.ofLp ⬝ᵥ ((1 - W_Cᵀ * W_C) *ᵥ w.ofLp)) + (r : ℝ) * μ_w ^ 2 := by
      have hnorm_ψ : ‖ψ‖ ^ 2 = 1 := by dsimp only [ψ]; rw [hΨ_norm, hw1, one_pow]
      have hinner_eq : ⟪ψ, P_Zr_ψ⟫_ℝ = ‖P_Zr_ψ‖ ^ 2 := by
        rw [lp.inner_eq_tsum, sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range r),
          tsum_eq_sum (s := Finset.range r)]
        · rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
          have hsum_c : ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            dsimp only [μ_w]; field_simp [hr_pos.ne']; ring
          have hl : ∑ b : Fin r, ⟪ψ b.1, P_Zr_ψ b.1⟫_ℝ =
              ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp) * (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change ⟪ψ b.1, z_proj_fun b.1⟫_ℝ = _
            simp only [z_proj_fun, b.2, ↓reduceIte, inner_smul_right]
            have hin : ⟪ψ b.1, (WithLp.toLp 2 v_i : EuclideanSpace ℝ (Fin N))⟫_ℝ = v_i ⬝ᵥ (ψ b.1).ofLp := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            rw [hin]; dsimp only [μ_w]; ring
          have hr_eq : ∑ b : Fin r, ‖P_Zr_ψ b.1‖ ^ 2 =
              ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change ‖z_proj_fun b.1‖ ^ 2 = _
            simp only [z_proj_fun, b.2, ↓reduceIte, norm_smul, Real.norm_eq_abs, hv_norm, mul_one,
              sq_abs]
            rfl
          rw [hl, hr_eq]
          have hdiff : ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp) * (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) -
              ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) ^ 2 =
              μ_w * ∑ b : Fin r, (v_i ⬝ᵥ (ψ b.1).ofLp - μ_w) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hsum_c, mul_zero] at hdiff; linarith
        · intro b hb; have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
          change ‖z_proj_fun b‖ ^ 2 = 0; simp [z_proj_fun, hnot]
        · intro b hb; have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
          change ⟪ψ b, z_proj_fun b⟫_ℝ = 0; simp [z_proj_fun, hnot]
      have hP_norm_Zr : ‖P_Zr_ψ‖ ^ 2 = (W_C *ᵥ w.ofLp) ⬝ᵥ (W_C *ᵥ w.ofLp) - (r : ℝ) * μ_w ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range r), ← Fin.sum_univ_eq_sum_range]
        · have h1 : ∑ b : Fin r, ‖P_Zr_ψ b.1‖ ^ 2 =
              ∑ b : Fin r, ((W_C *ᵥ w.ofLp) b - μ_w) ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change ‖z_proj_fun b.1‖ ^ 2 = _
            simp only [z_proj_fun, b.2, ↓reduceIte, norm_smul, Real.norm_eq_abs, hv_norm, mul_one,
              sq_abs]
            rw [hW_mulVec w b]
          rw [h1, dotProduct_self_eq_sum_sq]
          have hsum_W : ∑ b : Fin r, (W_C *ᵥ w.ofLp) b = (r : ℝ) * μ_w := by
            dsimp only [μ_w]
            have heq : ∑ b : Fin r, (W_C *ᵥ w.ofLp) b = ∑ j : Fin r, v_i ⬝ᵥ (ψ j.1).ofLp :=
              Finset.sum_congr rfl fun b _ => (hW_mulVec w b).symm
            rw [heq]; field_simp [hr_pos.ne']
          calc ∑ b : Fin r, ((W_C *ᵥ w.ofLp) b - μ_w) ^ 2
              = ∑ b : Fin r, ((W_C *ᵥ w.ofLp) b ^ 2 - 2 * μ_w * (W_C *ᵥ w.ofLp) b + μ_w ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ b : Fin r, (W_C *ᵥ w.ofLp) b ^ 2) - 2 * μ_w * (∑ b : Fin r, (W_C *ᵥ w.ofLp) b) +
                (r : ℝ) * μ_w ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (∑ b : Fin r, (W_C *ᵥ w.ofLp) b ^ 2) - (r : ℝ) * μ_w ^ 2 := by rw [hsum_W]; ring
        · intro b hb; have hnot : ¬ b < r := by simpa [Finset.mem_range] using hb
          change ‖z_proj_fun b‖ ^ 2 = 0; simp [z_proj_fun, hnot]
      have hw_dot : w.ofLp ⬝ᵥ w.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hw1, one_pow]
      rw [norm_sub_sq_real, hinner_eq, hnorm_ψ, hP_norm_Zr, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, hw_dot, ← dotProduct_mulVec_self]
      ring
    -- Step 2c: combine `wᵀ (1 - W_Cᵀ W_C) w ≤ δ_sheet` with `r μ_w² ≤ ((m - r)/r) τ_r²`
    have hw_quad : w.ofLp ⬝ᵥ ((1 - W_Cᵀ * W_C) *ᵥ w.ofLp) ≤ δ_sheet := by
      have h0 := hWTW_ub.dotProduct_mulVec_nonneg w.ofLp
      have hw_dot : w.ofLp ⬝ᵥ w.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hw1, one_pow]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hw_dot, mul_one] at h0
      dsimp only [δ_sheet, ε_C, τ_r, P_i]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hw_dot]
      linarith
    have hcoeff : τ_r ^ 2 + (((m - r : ℕ) : ℝ) / (r : ℝ)) * τ_r ^ 2 = ((m : ℝ) / (r : ℝ)) * τ_r ^ 2 := by
      rw [Nat.cast_sub hrm]
      field_simp [hr_pos.ne']; ring
    have hsq : ‖ψ - P_Zr_ψ‖ ^ 2 ≤ ε_C ^ 2 + ((m : ℝ) / (r : ℝ)) * τ_r ^ 2 := by
      rw [hpyth_dark]; dsimp only [δ_sheet]; linarith [hw_quad, hμ_sq, hcoeff]
    exact Real.le_sqrt_of_sq_le hsq

end SimpleSheetSaturation

section Remarks512And513

/-- **Remark 5.12 (`rem:svd-role`)**:
For a simple eigenvalue (`m_i = 1`, `X_C = v_i c_Cᵀ + ΔX_C`, `v_iᵀ ΔX_C = 0`), any leading unit
right singular vector `w₁` of unnormalized `X_C` (`(X_Cᵀ X_C) *ᵥ w₁ = σ₁² • w₁`, `‖w₁‖ = 1`)
with `c_C ≠ 0` and `σ₁ > 0` satisfies
`sin ∠(w₁, c_C) := ‖(1 - ĉ ĉᵀ) *ᵥ w₁‖ ≤ ‖ΔX_C‖² / σ₁²` (where `ĉ = c_C / ‖c_C‖`). -/
theorem remark_right_sv_alignment {N r : ℕ}
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (X_C : Matrix (Fin N) (Fin r) ℝ) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let c_C : Fin r → ℝ := X_Cᵀ *ᵥ v_i
    let ΔX_C : Matrix (Fin N) (Fin r) ℝ := (1 - P_i) * X_C
    ∀ (w₁ : EuclideanSpace ℝ (Fin r)) (σ₁ : ℝ),
      ‖w₁‖ = 1 →
      0 < ‖WithLp.toLp 2 c_C‖ →
      0 < σ₁ →
      (X_Cᵀ * X_C) *ᵥ w₁.ofLp = (σ₁ ^ 2) • w₁.ofLp →
      let c_hat : Fin r → ℝ := ‖WithLp.toLp 2 c_C‖⁻¹ • c_C
      ‖matCLM (1 - Matrix.vecMulVec c_hat c_hat) w₁‖ ≤ ‖ΔX_C‖ ^ 2 / σ₁ ^ 2 := by
  intro P_i c_C ΔX_C w₁ σ₁ hw1 hc_pos hσ_pos heig c_hat
  have hgram : X_Cᵀ * X_C = Matrix.vecMulVec c_C c_C + ΔX_Cᵀ * ΔX_C := by
    have hP_sym : P_iᵀ = P_i := by ext a b; simp [P_i, Matrix.vecMulVec_apply, mul_comm]
    have hP_idem : P_i * P_i = P_i := by
      ext a b; simp only [Matrix.mul_apply, P_i, Matrix.vecMulVec_apply]
      calc ∑ k, (v_i a * v_i k) * (v_i k * v_i b)
          = v_i a * (v_i ⬝ᵥ v_i) * v_i b := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = v_i a * v_i b := by rw [hv_unit]; ring
    have hPX : P_i * X_C = Matrix.vecMulVec v_i c_C := by
      ext a ℓ
      simp only [Matrix.mul_apply, P_i, c_C, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hX_split : X_C = P_i * X_C + ΔX_C := by
      dsimp only [ΔX_C]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have horth : (P_i * X_C)ᵀ * ΔX_C = 0 := by
      dsimp only [ΔX_C]
      rw [Matrix.transpose_mul, hP_sym, Matrix.mul_assoc, ← Matrix.mul_assoc P_i,
        Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, Matrix.zero_mul, Matrix.mul_zero]
    have horth' : ΔX_Cᵀ * (P_i * X_C) = 0 := by
      have := congrArg Matrix.transpose horth; simpa [Matrix.transpose_mul] using this
    have hrank1 : (P_i * X_C)ᵀ * (P_i * X_C) = Matrix.vecMulVec c_C c_C := by
      rw [hPX]; ext j ℓ; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
      calc ∑ k, (v_i k * c_C j) * (v_i k * c_C ℓ)
          = (v_i ⬝ᵥ v_i) * (c_C j * c_C ℓ) := by
            simp only [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = c_C j * c_C ℓ := by rw [hv_unit, one_mul]
    conv_lhs => rw [hX_split]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hrank1, horth, horth',
      add_zero, zero_add]
  set P_perp : Matrix (Fin r) (Fin r) ℝ := 1 - Matrix.vecMulVec c_hat c_hat
  have hc_hat_unit : c_hat ⬝ᵥ c_hat = 1 := by
    dsimp only [c_hat]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_toLp_sq c_C]
    field_simp [hc_pos.ne']
  have hP_c : P_perp *ᵥ c_C = 0 := by
    dsimp only [P_perp]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext j
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hsum : ∑ k : Fin r, c_hat j * c_hat k * c_C k = c_C j := by
      have h1 : ∑ k : Fin r, c_hat j * c_hat k * c_C k =
          c_hat j * (‖WithLp.toLp 2 c_C‖⁻¹ * (c_C ⬝ᵥ c_C)) := by
        symm
        rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [c_hat]; simp [Pi.smul_apply]; ring
      rw [h1, ← norm_toLp_sq c_C]
      dsimp only [c_hat]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_pos.ne']
    rw [hsum, sub_self]
  have hP_proj : P_perpᵀ * P_perp = P_perp := by
    have hsym : P_perpᵀ = P_perp := by
      ext a b; simp [P_perp, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    have hidem : P_perp * P_perp = P_perp := by
      dsimp only [P_perp]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
      have hcc : Matrix.vecMulVec c_hat c_hat * Matrix.vecMulVec c_hat c_hat =
          Matrix.vecMulVec c_hat c_hat := by
        ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k, (c_hat a * c_hat k) * (c_hat k * c_hat b)
            = c_hat a * (c_hat ⬝ᵥ c_hat) * c_hat b := by
              simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => by ring
          _ = c_hat a * c_hat b := by rw [hc_hat_unit]; ring
      rw [hcc]; abel
    rw [hsym, hidem]
  have hP_norm : ‖P_perp‖ ≤ 1 := by
    rw [l2_opNorm_le_iff_dotProduct zero_le_one, one_pow]
    intro x
    rw [one_mul]
    have hpsd : (1 - P_perp).PosSemidef := by
      have heq : 1 - P_perp = Matrix.vecMulVec c_hat c_hat := by dsimp only [P_perp]; abel
      rw [heq]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; ext a b; simp [Matrix.vecMulVec_apply, mul_comm],
         fun y => ?_⟩
      simp only [star_trivial]
      have h1 : y ⬝ᵥ (Matrix.vecMulVec c_hat c_hat *ᵥ y) = (c_hat ⬝ᵥ y) ^ 2 := by
        have hmw : Matrix.vecMulVec c_hat c_hat *ᵥ y = (c_hat ⬝ᵥ y) • c_hat := by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmw, dotProduct_smul, smul_eq_mul, dotProduct_comm y c_hat, sq]
      rw [h1]; exact sq_nonneg _
    have h0 := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h0
    rw [dotProduct_mulVec_self, hP_proj]; linarith
  -- Apply `P_perp` to `(X_Cᵀ X_C) *ᵥ w₁ = σ₁² • w₁`
  have hact : (σ₁ ^ 2) • matCLM P_perp w₁ = matCLM (P_perp * (ΔX_Cᵀ * ΔX_C)) w₁ := by
    ext j
    simp only [WithLp.ofLp_smul, matCLM_apply, WithLp.ofLp_toLp]
    have h1 := congrArg (fun v => (P_perp *ᵥ v) j) heig
    rw [Matrix.mulVec_smul, hgram, Matrix.add_mulVec, Matrix.mulVec_add] at h1
    have h2 : P_perp *ᵥ (Matrix.vecMulVec c_C c_C *ᵥ w₁.ofLp) = 0 := by
      have hmw : Matrix.vecMulVec c_C c_C *ᵥ w₁.ofLp = (c_C ⬝ᵥ w₁.ofLp) • c_C := by
        ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmw, Matrix.mulVec_smul, hP_c, smul_zero]
    rw [h2, zero_add, Matrix.mulVec_mulVec] at h1
    exact h1.symm
  have hnorm_eq : σ₁ ^ 2 * ‖matCLM P_perp w₁‖ = ‖matCLM (P_perp * (ΔX_Cᵀ * ΔX_C)) w₁‖ := by
    rw [← abs_of_pos (sq_pos_of_pos hσ_pos), ← Real.norm_eq_abs, ← norm_smul, hact]
  have hle : ‖matCLM (P_perp * (ΔX_Cᵀ * ΔX_C)) w₁‖ ≤ ‖ΔX_C‖ ^ 2 := by
    have h1 := (matCLM (P_perp * (ΔX_Cᵀ * ΔX_C))).le_opNorm w₁
    rw [matCLM_norm, hw1, mul_one] at h1
    calc ‖matCLM (P_perp * (ΔX_Cᵀ * ΔX_C)) w₁‖
        ≤ ‖P_perp * (ΔX_Cᵀ * ΔX_C)‖ := h1
      _ ≤ ‖P_perp‖ * ‖ΔX_Cᵀ * ΔX_C‖ := l2_opNorm_mul_le _ _
      _ = ‖P_perp‖ * ‖ΔX_C‖ ^ 2 := by rw [l2_opNorm_transpose_mul_self]
      _ ≤ 1 * ‖ΔX_C‖ ^ 2 := mul_le_mul_of_nonneg_right hP_norm (sq_nonneg _)
      _ = ‖ΔX_C‖ ^ 2 := one_mul _
  exact (le_div_iff₀ (sq_pos_of_pos hσ_pos)).mpr (by linarith)

/-- **Remark 5.13 (`rem:mult-energy`, eq. (5.16))**:
1. **Gram trace identity (eq. (5.16))**: If `Q_jᵀ * Q_j = 1 + R_j + R_jᵀ`, `Y_Cᵀ * Y_C = 1`,
   `X_C = Q_j * Y_C`, and `R_C = Y_Cᵀ * R_j * Y_C`, then
   `∑_ℓ ‖x_ℓ‖² = frobNormSq X_C = r + 2 * trace R_C`.
2. **Excited-rank threshold detection**: If `X_C = X_core + ΔX_C` with `h := finrank (ran X_core) ≤ r`,
   and `τ` satisfies `‖ΔX_C‖ < τ` and (when `0 < h`) `τ < σ_{h - 1}(X_core) - ‖ΔX_C‖`, then the
   count of singular values of `X_C` strictly exceeding `τ` equals `h`! -/
theorem remark_gram_trace_identity {N M_j r : ℕ}
    {Q_j : Matrix (Fin N) (Fin M_j) ℝ} {R_j : Matrix (Fin M_j) (Fin M_j) ℝ}
    (hGram_j : Q_jᵀ * Q_j = 1 + R_j + R_jᵀ)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1) :
    let X_C := Q_j * Y_C
    let R_C := Y_Cᵀ * R_j * Y_C
    ∑ ℓ : Fin r, ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 = (r : ℝ) + 2 * Matrix.trace R_C ∧
    frobNormSq X_C = (r : ℝ) + 2 * Matrix.trace R_C := by
  intro X_C R_C
  have hgram_C : X_Cᵀ * X_C = 1 + R_C + R_Cᵀ := by
    dsimp only [X_C, R_C]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_jᵀ, hGram_j,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, hYC,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hfrob : frobNormSq X_C = (r : ℝ) + 2 * Matrix.trace R_C := by
    rw [frobNormSq_eq_trace_transpose_mul, hgram_C, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, Matrix.trace_transpose]
    ring
  have hsum : ∑ ℓ : Fin r, ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 = frobNormSq X_C := by
    rw [← opFrobNormSq_matCLM]; rfl
  exact ⟨hsum.trans hfrob, hfrob⟩

/-- Second half of Remark 5.13: exact excited-rank singular-value threshold detection. -/
theorem remark_excited_rank_detection {N r : ℕ}
    (X_core ΔX_C : Matrix (Fin N) (Fin r) ℝ) (τ : ℝ) :
    let X_C := X_core + ΔX_C
    let h := Module.finrank ℝ (LinearMap.range (matCLM X_core).toLinearMap)
    ‖ΔX_C‖ < τ →
    (∀ hh : 0 < h,
      let hh_le : h - 1 < Fintype.card (Fin r) := by
        have hle : h ≤ r := by
          have := LinearMap.finrank_range_le (matCLM X_core).toLinearMap
          simpa [finrank_euclideanSpace] using this
        simp only [Fintype.card_fin]; omega
      τ < singVal X_core ⟨h - 1, hh_le⟩ - ‖ΔX_C‖) →
    (Finset.univ.filter (fun p : Fin (Fintype.card (Fin r)) => τ < singVal X_C p)).card = h := by
  intro X_C h hτ_lo hτ_hi
  have hh_le_r : h ≤ Fintype.card (Fin r) := by
    have := LinearMap.finrank_range_le (matCLM X_core).toLinearMap
    simpa [finrank_euclideanSpace] using this
  have hiff : ∀ p : Fin (Fintype.card (Fin r)), τ < singVal X_C p ↔ p.1 < h := by
    intro p
    constructor
    · intro hgt
      by_contra hge; push Not at hge
      have hle_h : singVal X_C p ≤ singVal X_C ⟨h, lt_of_le_of_lt hge p.2⟩ :=
        singVal_antitone X_C hge
      have hcol : singVal X_C ⟨h, lt_of_le_of_lt hge p.2⟩ ≤ ‖ΔX_C‖ :=
        singVal_le_l2_opNorm_of_rank_le (lt_of_le_of_lt hge p.2) le_rfl
      linarith
    · intro hlt
      have hh_pos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have htop := hτ_hi hh_pos
      have hweyl := (abs_le.mp (weyl_sorted_singVal X_core ΔX_C p)).1
      have hmono : singVal X_core ⟨h - 1, lt_of_lt_of_le (Nat.sub_lt hh_pos Nat.zero_lt_one) hh_le_r⟩ ≤
          singVal X_core p :=
        singVal_antitone X_core (show p.1 ≤ h - 1 by omega)
      linarith
  have hset : Finset.univ.filter (fun p : Fin (Fintype.card (Fin r)) => τ < singVal X_C p) =
      Finset.univ.filter (fun p : Fin (Fintype.card (Fin r)) => p.1 < h) := by
    ext p; simp [hiff p]
  rw [hset]
  -- Count `{p : Fin |r| | p.1 < h} = h` via bijection with `Fin h`
  have hcard : (Finset.univ.filter (fun p : Fin (Fintype.card (Fin r)) => p.1 < h)).card =
      (Finset.univ : Finset (Fin h)).card := by
    refine Finset.card_bij (fun p hp => ⟨p.1, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
    · intro q _
      exact ⟨⟨q.1, lt_of_lt_of_le q.2 hh_le_r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩,
        Fin.ext rfl⟩
  simpa using hcard

end Remarks512And513

end

end BackwardError
