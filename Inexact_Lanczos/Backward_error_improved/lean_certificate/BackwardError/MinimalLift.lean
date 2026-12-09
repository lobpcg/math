module

public import BackwardError.CoreFramework
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MinimalLift (Section 3 & Appendix A: Lemma A.1, Theorem 3.1, Remark 3.2)

Formalization of:
- **Paige's triangular Gram factorization** (`Paige 2009`, Theorem 2.1) generalized to arbitrary
  nilpotent splitting `Qᵀ Q = I_M + R + Rᵀ`, `R^m = 0` (covering both single-vector `M = m = k+1`
  and Section 6 variable-block `M = ∑ p_j` simultaneously);
- **Chen's stacked lift `U_+`** (`Chen 2026`, eq. (5.6), Lemma 5.3): `U_+ᵀ U_+ = I_M`,
  `D_sum U_+ = Q`, first-block property, and symmetric compressed residual `G = Uᵀ E`;
- **Lemma A.1 (`lem:finite-known`, eq. (A.1))**: Davis's norm-minimal symmetric completion
  `Δ_opt` (and interior `Δ_d`), `Δ_d U = -E`, `‖Δ_d‖ ≤ d`, `‖Δ_opt‖ = ‖E‖`, `rank Δ_d ≤ 2 M_k`,
  exact optimality `min ‖Δ'‖ = ‖E‖`, sorted Weyl pairing `|λ_p(A₀ + Δ_d) - λ_p(A₀)| ≤ d`,
  and the positive-semidefinite slack bound `d I - σ Δ_d ⪰ d (I - U Uᵀ - N_d N_dᵀ)` (`σ = ±1`);
- **Theorem 3.1 (`thm:minimal-Q`, eqs. (3.1)–(3.2))**: infinite-sheet `LiftedRealization` on
  `(H₀, A₀)` with `α_opt = ‖E‖`, `κ_opt = √m`, `rank ≤ 2 M_k`, `spec(A_opt) ⊆ Λ_{α_opt}`, and
  fixed-frame minimality over all bounded perturbations of `A₀` on `H₀`;
- **Remark 3.2 (`rem:chen-davis-u`)**: Chen's zero-block perturbation `Δ₀` obeying
  `‖E‖ ≤ ‖Δ₀‖ ≤ (2 / √3) ‖E‖`, plus the `k = 1` sharpness witness attaining `2 / √3`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace BigOperators

namespace BackwardError

noncomputable section

section PaigeGramAndStackedLift

/-- Closed-form Neumann inverse `Γ = (I + R)⁻¹ = ∑_{t=0}^{m-1} (-R)^t` for any matrix `R`
with `R^m = 0` (covers both scalar strictly upper triangular and variable-block strictly
block upper triangular `R`). -/
def paigeGamma (m : ℕ) {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ t : Fin m, (-R) ^ (t : ℕ)

/-- Paige contraction shift `K = I - Γ`. -/
def paigeK (m : ℕ) {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - paigeGamma m R

lemma paigeGamma_mul_one_add {m M : ℕ} (_hm : 0 < m) {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R ^ m = 0) :
    paigeGamma m R * (1 + R) = 1 ∧ (1 + R) * paigeGamma m R = 1 := by
  have hneg : (-R) ^ m = 0 := by
    rw [← neg_one_smul ℝ R, smul_pow, hR, smul_zero]
  have hL : ∀ n, (1 - (-R)) * ∑ t ∈ Finset.range n, (-R) ^ t = 1 - (-R) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ', sub_mul, one_mul]
      abel
  have hR' : ∀ n, (∑ t ∈ Finset.range n, (-R) ^ t) * (1 - (-R)) = 1 - (-R) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      simp only [pow_succ, mul_sub, mul_one]
      abel
  have hsum : paigeGamma m R = ∑ t ∈ Finset.range m, (-R) ^ t := by
    unfold paigeGamma
    exact Fin.sum_univ_eq_sum_range (fun t => (-R) ^ t) m
  have h1R : 1 - (-R) = 1 + R := by abel
  rw [hsum, ← h1R, hR' m, hL m, hneg, sub_zero]
  exact ⟨rfl, rfl⟩

lemma paigeK_eq_R_mul_Gamma {m M : ℕ} (hm : 0 < m) {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R ^ m = 0) :
    paigeK m R = R * paigeGamma m R ∧ paigeK m R = paigeGamma m R * R := by
  obtain ⟨h1, h2⟩ := paigeGamma_mul_one_add hm hR
  constructor
  · have h : paigeGamma m R + R * paigeGamma m R = 1 := by
      simpa [add_mul, one_mul] using h2
    unfold paigeK
    calc 1 - paigeGamma m R = (paigeGamma m R + R * paigeGamma m R) - paigeGamma m R := by rw [h]
      _ = R * paigeGamma m R := by abel
  · have h : paigeGamma m R + paigeGamma m R * R = 1 := by
      simpa [mul_add, mul_one] using h1
    unfold paigeK
    calc 1 - paigeGamma m R = (paigeGamma m R + paigeGamma m R * R) - paigeGamma m R := by rw [h]
      _ = paigeGamma m R * R := by abel

lemma paigeK_pow_zero {m M : ℕ} (hm : 0 < m) {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R ^ m = 0) :
    paigeK m R ^ m = 0 := by
  obtain ⟨hKR, hRK⟩ := paigeK_eq_R_mul_Gamma hm hR
  have hcomm : Commute R (paigeGamma m R) := hKR.symm.trans hRK
  rw [hKR, hcomm.mul_pow, hR, zero_mul]

/-- **Paige's triangular Gram identity** (`Paige 2009`, Theorem 2.1, used in Lemma A.1 & Thm. 6.1):
if `Qᵀ Q = I + R + Rᵀ` and `R^m = 0`, then `Γᵀ Qᵀ Q Γ = I - Kᵀ K`, `‖K‖ ≤ 1`, and `‖Γ‖ ≤ 2`. -/
theorem paige_gram_identity {m N M : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0) :
    let Γ := paigeGamma m R
    let K := paigeK m R
    Γᵀ * (Qᵀ * Q) * Γ = 1 - Kᵀ * K ∧ ‖K‖ ≤ 1 ∧ ‖Γ‖ ≤ 2 := by
  intro Γ K
  obtain ⟨hG1, hG2⟩ := paigeGamma_mul_one_add hm hR
  have hGt1 : (1 + Rᵀ) * Γᵀ = 1 := by
    have := congrArg Matrix.transpose hG1
    simpa [Matrix.transpose_mul, Matrix.transpose_add] using this
  have hId : Γᵀ * (Qᵀ * Q) * Γ = 1 - Kᵀ * K := by
    have hsplit : Qᵀ * Q = (1 + Rᵀ) + (1 + R) - 1 := by rw [hGram]; abel
    have hKdef : K = 1 - Γ := rfl
    have hKtdef : Kᵀ = 1 - Γᵀ := by rw [hKdef, Matrix.transpose_sub, Matrix.transpose_one]
    calc Γᵀ * (Qᵀ * Q) * Γ
        = Γᵀ * ((1 + Rᵀ) + (1 + R) - 1) * Γ := by rw [hsplit]
      _ = (Γᵀ * (1 + Rᵀ)) * Γ + Γᵀ * ((1 + R) * Γ) - Γᵀ * Γ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = Γ + Γᵀ - Γᵀ * Γ := by
            have hGt2 : Γᵀ * (1 + Rᵀ) = 1 := by
              have := congrArg Matrix.transpose hG2
              simpa [Matrix.transpose_mul, Matrix.transpose_add] using this
            rw [hGt2, hG2, Matrix.one_mul, Matrix.mul_one]
      _ = 1 - (1 - Γᵀ) * (1 - Γ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = 1 - Kᵀ * K := by rw [← hKdef, ← hKtdef]
  have hKnorm : ‖K‖ ≤ 1 := by
    rw [l2_opNorm_le_iff_posSemidef zero_le_one, one_pow, one_smul, ← hId]
    have hpsd : ((Q * Γ)ᴴ * (Q * Γ)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (Q * Γ)
    simpa [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.mul_assoc] using hpsd
  have hGnorm : ‖Γ‖ ≤ 2 := by
    have hGeq : Γ = 1 - K := by dsimp only [K, paigeK]; abel
    rw [hGeq]
    have h1 : ‖(1 : Matrix (Fin M) (Fin M) ℝ)‖ ≤ 1 := l2_opNorm_le_one_of_isometry (by simp)
    calc ‖(1 : Matrix (Fin M) (Fin M) ℝ) - K‖
        ≤ ‖(1 : Matrix (Fin M) (Fin M) ℝ)‖ + ‖K‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 hKnorm
      _ = 2 := by norm_num
  exact ⟨hId, hKnorm, hGnorm⟩

/-- Chen's stacked lift `U_+ = col(Q Γ, Q Γ K, …, Q Γ K^{m-1}) : Matrix (Fin m × Fin N) (Fin M) ℝ`. -/
def stackedLift (m : ℕ) {N M : ℕ} (Q : Matrix (Fin N) (Fin M) ℝ)
    (R : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin m × Fin N) (Fin M) ℝ :=
  Matrix.of fun p j => (Q * paigeGamma m R * paigeK m R ^ (p.1 : ℕ)) p.2 j

/-- Diagonal isometry `J = col(I_N, …, I_N) / √m : Matrix (Fin m × Fin N) (Fin N) ℝ`. -/
def diagIsometry (m N : ℕ) : Matrix (Fin m × Fin N) (Fin N) ℝ :=
  Matrix.of fun p j => if p.2 = j then (Real.sqrt m)⁻¹ else 0

/-- Block-sum observation map `D_sum = √m • Jᵀ : Matrix (Fin N) (Fin m × Fin N) ℝ`. -/
def blockSumMap (m N : ℕ) : Matrix (Fin N) (Fin m × Fin N) ℝ :=
  Matrix.of fun i p => if p.2 = i then 1 else 0

lemma diagIsometry_isometry {m N : ℕ} (hm : 0 < m) :
    (diagIsometry m N)ᵀ * diagIsometry m N = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagIsometry, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hinner : ∀ _b : Fin m, ∑ r : Fin N,
        (if r = i then (Real.sqrt m)⁻¹ else 0) * (if r = i then (Real.sqrt m)⁻¹ else 0) =
        ((Real.sqrt m)⁻¹) ^ 2 := fun _ => by
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro r _ hr; simp [hr]
      · simp
    rw [Finset.sum_congr rfl fun b _ => hinner b]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hm_pos.le]
    exact mul_inv_cancel₀ hm_pos.ne'
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hij (h1.symm.trans h2)
    · simp
    · simp
    · simp

lemma blockSumMap_eq_sqrt_mul_diagIsometry {m N : ℕ} (hm : 0 < m) :
    blockSumMap m N = Real.sqrt m • (diagIsometry m N)ᵀ := by
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  ext i ⟨b, r⟩
  simp only [blockSumMap, diagIsometry, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp [mul_inv_cancel₀ hs_pos.ne']

lemma blockSumMap_l2_opNorm {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ‖blockSumMap m N‖ = Real.sqrt m := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [blockSumMap_eq_sqrt_mul_diagIsometry hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), l2_opNorm_transpose,
    l2_opNorm_eq_one_of_isometry (diagIsometry_isometry hm), mul_one]

lemma blockSumMap_mul_coreMatrix {m N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    blockSumMap m N * coreMatrix m M = M * blockSumMap m N := by
  ext i ⟨b, j⟩
  simp only [Matrix.mul_apply, blockSumMap, coreMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr; simp [hr]
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [hb']
  · simp

/-- **Exact orthonormality of Chen's stacked lift** (Lemma A.1 & Thm. 6.1): `U_+ᵀ * U_+ = I_M`. -/
theorem stackedLift_isometry {m N M : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0) :
    (stackedLift m Q R)ᵀ * stackedLift m Q R = 1 := by
  set Γ := paigeGamma m R
  set K := paigeK m R
  have hId := (paige_gram_identity hm hGram hR).1
  have hKm : K ^ m = 0 := paigeK_pow_zero hm hR
  have hblock : (stackedLift m Q R)ᵀ * stackedLift m Q R =
      ∑ b : Fin m, (K ^ (b : ℕ))ᵀ * (1 - Kᵀ * K) * K ^ (b : ℕ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedLift, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq : (Q * Γ * K ^ (b : ℕ))ᵀ * (Q * Γ * K ^ (b : ℕ)) =
        (K ^ (b : ℕ))ᵀ * (1 - Kᵀ * K) * K ^ (b : ℕ) := by
      rw [← hId]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]; rfl
    have hmul := congrFun (congrFun heq i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hmul
  rw [hblock]
  have htele : ∀ n : ℕ, ∑ b ∈ Finset.range n, (K ^ b)ᵀ * (1 - Kᵀ * K) * K ^ b =
      1 - (K ^ n)ᵀ * K ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (K ^ n)ᵀ * (1 - Kᵀ * K) * K ^ n =
          (K ^ n)ᵀ * K ^ n - (K ^ (n + 1))ᵀ * K ^ (n + 1) := by
        rw [pow_succ', Matrix.transpose_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hterm]; abel
  rw [Fin.sum_univ_eq_sum_range (fun b => (K ^ b)ᵀ * (1 - Kᵀ * K) * K ^ b) m,
    htele m, hKm, Matrix.mul_zero, sub_zero]

/-- **Exact block-sum recovery** (Lemma A.1 & Thm. 6.1): `D_sum * U_+ = Q`. -/
theorem stackedLift_blockSum_recovery {m N M : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R ^ m = 0) :
    blockSumMap m N * stackedLift m Q R = Q := by
  set Γ := paigeGamma m R
  set K := paigeK m R
  have hKm : K ^ m = 0 := paigeK_pow_zero hm hR
  have hsum : blockSumMap m N * stackedLift m Q R = Q * Γ * ∑ b : Fin m, K ^ (b : ℕ) := by
    rw [Matrix.mul_sum]
    ext i j
    simp only [Matrix.mul_apply, blockSumMap, stackedLift, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]; rfl
    · intro r _ hr; simp [hr]
    · simp
  rw [hsum]
  have hgeom : ∀ n, (1 - K) * ∑ b ∈ Finset.range n, K ^ b = 1 - K ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ', sub_mul, one_mul]; abel
  have hΓ_eq : Γ = 1 - K := by dsimp only [K, paigeK]; abel
  rw [Fin.sum_univ_eq_sum_range (fun b => K ^ b) m, Matrix.mul_assoc, hΓ_eq,
    hgeom m, hKm, sub_zero, Matrix.mul_one]

/-- If `R * v = 0`, then `Γ * v = v` and `K * v = 0`, so `U_+ * v` sits purely on sheet `0`
with value `Q * v` (covers both single-vector `U_+ e_1 = col(q_1, 0, …)` and variable-block
`Φ_{opt,[1]} = col(V_1, 0, …)`). -/
lemma stackedLift_first_block {m N M p : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    {V0 : Matrix (Fin M) (Fin p) ℝ} (hR : R ^ m = 0) (hRV : R * V0 = 0) :
    ∀ (b : Fin m) (i : Fin N) (j : Fin p),
      (stackedLift m Q R * V0) (b, i) j = if (b : ℕ) = 0 then (Q * V0) i j else 0 := by
  have hKV : paigeK m R * V0 = 0 := by
    rw [(paigeK_eq_R_mul_Gamma hm hR).2, Matrix.mul_assoc, hRV, Matrix.mul_zero]
  have hΓV : paigeGamma m R * V0 = V0 := by
    have : paigeGamma m R = 1 - paigeK m R := by dsimp only [paigeK]; abel
    rw [this, Matrix.sub_mul, Matrix.one_mul, hKV, sub_zero]
  intro b i j
  have hrow : (stackedLift m Q R * V0) (b, i) j =
      (Q * paigeGamma m R * paigeK m R ^ (b : ℕ) * V0) i j := by
    simp [stackedLift, Matrix.mul_apply]
  rw [hrow]
  cases hb : (b : ℕ) with
  | zero => simp [pow_zero, Matrix.mul_one, Matrix.mul_assoc, hΓV]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    have hzero : Q * paigeGamma m R * (paigeK m R ^ n * paigeK m R) * V0 = 0 := by
      calc Q * paigeGamma m R * (paigeK m R ^ n * paigeK m R) * V0
          = (Q * paigeGamma m R * paigeK m R ^ n) * (paigeK m R * V0) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hKV, Matrix.mul_zero]
    rw [hzero]; rfl

/-- Symmetry of the compressed lifted residual `G = Uᵀ E = Uᵀ A₀ U - T_k`
(Lemma A.1 & Thm. 6.1). -/
theorem compressedResidual_isHermitian {m N M_k M : ℕ} (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {U_plus : Matrix (Fin m × Fin N) (Fin M) ℝ} (hU : U_plusᵀ * U_plus = 1)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian) :
    let U : Matrix (Fin m × Fin N) (Fin M_k) ℝ := U_plus * prefixIncl hM
    let E : Matrix (Fin m × Fin N) (Fin M_k) ℝ := coreMatrix m A * U - U_plus * T_under
    (Uᵀ * E).IsHermitian := by
  intro U E
  have hA0 := coreMatrix_isHermitian m hA
  have hA0t : (coreMatrix m A)ᵀ = coreMatrix m A := by
    simpa [conjTranspose_eq_transpose_real] using hA0.eq
  have hTkt : ((prefixIncl hM)ᵀ * T_under)ᵀ = (prefixIncl hM)ᵀ * T_under := by
    simpa [conjTranspose_eq_transpose_real] using hTk.eq
  have hG_eq : Uᵀ * E = Uᵀ * coreMatrix m A * U - (prefixIncl hM)ᵀ * T_under := by
    dsimp only [E, U]
    rw [Matrix.mul_sub, Matrix.transpose_mul]
    have h1 : (prefixIncl hM)ᵀ * U_plusᵀ * (U_plus * T_under) = (prefixIncl hM)ᵀ * T_under := by
      calc (prefixIncl hM)ᵀ * U_plusᵀ * (U_plus * T_under)
          = (prefixIncl hM)ᵀ * ((U_plusᵀ * U_plus) * T_under) := by simp only [Matrix.mul_assoc]
        _ = (prefixIncl hM)ᵀ * T_under := by rw [hU, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.mul_assoc]
  rw [hG_eq, Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hA0t, hTkt,
    Matrix.mul_assoc]

end PaigeGramAndStackedLift

section DavisCompletion

/-- Spectral square root `M_d = (d² I - G²)¹/²` in the eigenbasis of symmetric `G`. -/
def davisM {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k => Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Explicit Moore–Penrose pseudoinverse `M_d†` in the eigenbasis of `G`. -/
def davisMPinv {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k =>
      if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
        (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹
      else 0) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Orthogonal support projection `P_d = M_d† M_d` in the eigenbasis of `G`. -/
def davisSupportProj {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k => if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then 1 else 0) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Complementary contraction `N_d = E_⊥ M_d†` where `E_⊥ = E - U (Uᵀ E)`. -/
def davisN {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (U E : Matrix n k ℝ) (hG : (Uᵀ * E).IsHermitian) (d : ℝ) : Matrix n k ℝ :=
  (E - U * (Uᵀ * E)) * davisMPinv hG d

/-- Davis's symmetric completion `Δ_d = -U G Uᵀ - E_⊥ Uᵀ - U E_⊥ᵀ + N_d G N_dᵀ` (eq. (A.1)). -/
def davisDelta {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (U E : Matrix n k ℝ) (hG : (Uᵀ * E).IsHermitian) (d : ℝ) : Matrix n n ℝ :=
  -(U * (Uᵀ * E) * Uᵀ) - (E - U * (Uᵀ * E)) * Uᵀ - U * (E - U * (Uᵀ * E))ᵀ +
    davisN U E hG d * (Uᵀ * E) * (davisN U E hG d)ᵀ

lemma rank_add_le_rank_add_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank ℝ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + Module.finrank ℝ (LinearMap.range B.mulVecLin)
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := Matrix.add_mulVec A B x
    rw [hadd]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

private lemma unitary_left_real {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    (hG.eigenvectorUnitary.1)ᵀ * hG.eigenvectorUnitary.1 = 1 := by
  have h := Unitary.star_mul_self_of_mem hG.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma unitary_right_real {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    hG.eigenvectorUnitary.1 * (hG.eigenvectorUnitary.1)ᵀ = 1 := by
  have h := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma spectral_eq_real {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    G = hG.eigenvectorUnitary.1 * Matrix.diagonal hG.eigenvalues * (hG.eigenvectorUnitary.1)ᵀ := by
  have h := hG.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_real] at h
  simpa [Function.comp_def] using h

private lemma conj_diag_mul {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (f g : k → ℝ) :
    (hG.eigenvectorUnitary.1 * Matrix.diagonal f * (hG.eigenvectorUnitary.1)ᵀ) *
      (hG.eigenvectorUnitary.1 * Matrix.diagonal g * (hG.eigenvectorUnitary.1)ᵀ) =
    hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i => f i * g i) * (hG.eigenvectorUnitary.1)ᵀ := by
  set U := hG.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := unitary_left_real hG
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
      = U * Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᵀ := by
          rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f i * g i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma conj_diag_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (f : k → ℝ) :
    (hG.eigenvectorUnitary.1 * Matrix.diagonal f * (hG.eigenvectorUnitary.1)ᵀ)ᵀ =
    hG.eigenvectorUnitary.1 * Matrix.diagonal f * (hG.eigenvectorUnitary.1)ᵀ := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma conj_diag_one {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    hG.eigenvectorUnitary.1 * Matrix.diagonal (fun _ : k => (1 : ℝ)) * (hG.eigenvectorUnitary.1)ᵀ = 1 := by
  have hd : Matrix.diagonal (fun _ : k => (1 : ℝ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_one, unitary_right_real hG]

private lemma conj_diag_sub {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (f g : k → ℝ) :
    hG.eigenvectorUnitary.1 * Matrix.diagonal f * (hG.eigenvectorUnitary.1)ᵀ -
      hG.eigenvectorUnitary.1 * Matrix.diagonal g * (hG.eigenvectorUnitary.1)ᵀ =
    hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i => f i - g i) * (hG.eigenvectorUnitary.1)ᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  simp [Matrix.diagonal_apply]
  split_ifs <;> ring

lemma davisM_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : (davisM hG d)ᵀ = davisM hG d :=
  conj_diag_transpose hG _

lemma davisMPinv_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : (davisMPinv hG d)ᵀ = davisMPinv hG d :=
  conj_diag_transpose hG _

lemma davisSupportProj_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    (davisSupportProj hG d)ᵀ = davisSupportProj hG d :=
  conj_diag_transpose hG _

lemma davisM_comm_G {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisM hG d * G = G * davisM hG d := by
  have hL : davisM hG d * G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 2; rw [spectral_eq_real hG]
    rw [davisM, conj_diag_mul]
  have hR : G * davisM hG d =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => hG.eigenvalues i * Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 1; rw [spectral_eq_real hG]
    rw [davisM, conj_diag_mul]
  rw [hL, hR]; congr 3; ext i; ring

lemma davisMPinv_comm_G {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisMPinv hG d * G = G * davisMPinv hG d := by
  have hL : davisMPinv hG d * G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i =>
          (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
            (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹ else 0) * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 2; rw [spectral_eq_real hG]
    rw [davisMPinv, conj_diag_mul]
  have hR : G * davisMPinv hG d =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i =>
          hG.eigenvalues i * (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
            (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹ else 0)) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 1; rw [spectral_eq_real hG]
    rw [davisMPinv, conj_diag_mul]
  rw [hL, hR]; congr 3; ext i; ring

lemma davisMPinv_mul_davisM {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisMPinv hG d * davisM hG d = davisSupportProj hG d := by
  rw [davisMPinv, davisM, conj_diag_mul, davisSupportProj]
  congr 3; ext i
  by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
  · simp only [h, ↓reduceIte]; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · simp [h]

lemma davisM_mul_davisMPinv {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisM hG d * davisMPinv hG d = davisSupportProj hG d := by
  rw [davisM, davisMPinv, conj_diag_mul, davisSupportProj]
  congr 3; ext i
  by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
  · simp only [h, ↓reduceIte]; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · simp [h]

lemma davisM_mul_one_sub_support {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisM hG d * (1 - davisSupportProj hG d) = 0 := by
  rw [davisM, davisSupportProj, ← conj_diag_one hG, conj_diag_sub, conj_diag_mul]
  have hz : (fun i : k =>
      Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) *
        (1 - if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) = fun _ => 0 := by
    ext i
    by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
    · simp [h]
    · simp only [h, ↓reduceIte, sub_zero, mul_one]
      exact Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)
  rw [hz, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

lemma davisM_sq {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) {d : ℝ} (hdG : ‖G‖ ≤ d) :
    davisM hG d * davisM hG d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := by
  rw [davisM, conj_diag_mul]
  have h1 : d ^ 2 • (1 : Matrix k k ℝ) =
      hG.eigenvectorUnitary.1 * Matrix.diagonal (fun _ : k => d ^ 2) * (hG.eigenvectorUnitary.1)ᵀ := by
    have hd : Matrix.diagonal (fun _ : k => d ^ 2) = d ^ 2 • (1 : Matrix k k ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_right_real hG]
  have hG2 : G * G =
      hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i : k => (hG.eigenvalues i) ^ 2) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => rw [spectral_eq_real hG]
    rw [conj_diag_mul]; congr 3; ext i; ring
  rw [h1, hG2, conj_diag_sub]
  congr 3; ext i
  have hev : (hG.eigenvalues i) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_eigenvalue_le_l2_opNorm hG i).trans hdG) 2
  exact Real.mul_self_sqrt (sub_nonneg.mpr hev)

lemma davisSupportProj_norm_le_one {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    ‖davisSupportProj hG d‖ ≤ 1 := by
  rw [l2_opNorm_le_iff_posSemidef zero_le_one, one_pow, one_smul, davisSupportProj_transpose]
  rw [davisSupportProj, conj_diag_mul, ← conj_diag_one hG, conj_diag_sub]
  have hdiag : (Matrix.diagonal (fun i : k =>
      (1 : ℝ) - (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0) *
        (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num
  simpa [conjTranspose_eq_transpose_real] using hdiag.mul_mul_conjTranspose_same hG.eigenvectorUnitary.1

lemma davis_perp_le_M {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    let G := Uᵀ * E
    let E_perp := E - U * G
    Uᵀ * E_perp = 0 ∧
    Eᵀ * E = G * G + E_perpᵀ * E_perp ∧
    ∀ y : k → ℝ, (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) ≤ (davisM hG d *ᵥ y) ⬝ᵥ (davisM hG d *ᵥ y) := by
  intro G E_perp
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hUperp : Uᵀ * E_perp = 0 := by
    simp only [E_perp, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ U G, hU, Matrix.one_mul, G, sub_self]
  have hperpU : E_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUperp
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    exact this
  have hpyth : Eᵀ * E = G * G + E_perpᵀ * E_perp := by
    have hEeq : E = U * G + E_perp := by simp [E_perp]
    calc Eᵀ * E = (U * G + E_perp)ᵀ * (U * G + E_perp) := by conv_lhs => rw [hEeq]
      _ = (Gᵀ * Uᵀ + E_perpᵀ) * (U * G + E_perp) := by rw [Matrix.transpose_add, Matrix.transpose_mul]
      _ = Gᵀ * (Uᵀ * U) * G + Gᵀ * (Uᵀ * E_perp) + (E_perpᵀ * U) * G + E_perpᵀ * E_perp := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = G * G + E_perpᵀ * E_perp := by
            rw [hU, hUperp, hperpU, hGt, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
              add_zero, add_zero]
  have hGnorm : ‖G‖ ≤ d := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * d := mul_le_mul (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU)
          hd (norm_nonneg E) zero_le_one
      _ = d := one_mul d
  have hMsq : davisM hG d * davisM hG d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := davisM_sq hG hGnorm
  have hd0 : 0 ≤ d := (norm_nonneg E).trans hd
  refine ⟨hUperp, hpyth, fun y => ?_⟩
  have hEy : (E *ᵥ y) ⬝ᵥ (E *ᵥ y) ≤ d ^ 2 * (y ⬝ᵥ y) :=
    (l2_opNorm_le_iff_dotProduct hd0).mp hd y
  have hsplit : (E *ᵥ y) ⬝ᵥ (E *ᵥ y) =
      y ⬝ᵥ ((G * G) *ᵥ y) + (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := by
    rw [dotProduct_mulVec_self, hpyth, Matrix.add_mulVec, dotProduct_add, ← dotProduct_mulVec_self]
  have hMy : (davisM hG d *ᵥ y) ⬝ᵥ (davisM hG d *ᵥ y) =
      d ^ 2 * (y ⬝ᵥ y) - y ⬝ᵥ ((G * G) *ᵥ y) := by
    rw [dotProduct_mulVec_self, davisM_transpose, hMsq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

lemma davisN_properties {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    davisN U E hG d * davisM hG d = E - U * (Uᵀ * E) ∧
    Uᵀ * davisN U E hG d = 0 ∧
    ‖davisN U E hG d‖ ≤ 1 := by
  obtain ⟨hUperp, _, hdom⟩ := davis_perp_le_M hU hG hd
  set E_perp := E - U * (Uᵀ * E)
  have hNM : davisN U E hG d * davisM hG d = E_perp := by
    have hzero : E_perp * (1 - davisSupportProj hG d) = 0 := by
      ext i j
      set y : k → ℝ := (1 - davisSupportProj hG d) *ᵥ Pi.single j 1
      have hMy0 : davisM hG d *ᵥ y = 0 := by
        rw [Matrix.mulVec_mulVec, davisM_mul_one_sub_support, Matrix.zero_mulVec]
      have hle := hdom y
      rw [hMy0, dotProduct_zero] at hle
      have hsq : ∑ r : n, ((E_perp *ᵥ y) r) ^ 2 = 0 := by
        rw [← dotProduct_self_eq_sum_sq]
        exact le_antisymm hle (by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h0 : (E_perp *ᵥ y) i = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun r _ => sq_nonneg ((E_perp *ᵥ y) r))).mp hsq i (Finset.mem_univ i))
      have hentry : (E_perp *ᵥ y) i =
          ((E_perp * (1 - davisSupportProj hG d) : Matrix n k ℝ) i j) := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rwa [← hentry]
    calc davisN U E hG d * davisM hG d
        = E_perp * (davisMPinv hG d * davisM hG d) := by rw [davisN, Matrix.mul_assoc]
      _ = E_perp * davisSupportProj hG d := by rw [davisMPinv_mul_davisM]
      _ = E_perp - E_perp * (1 - davisSupportProj hG d) := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
      _ = E_perp := by rw [hzero, sub_zero]
  have hUN : Uᵀ * davisN U E hG d = 0 := by
    rw [davisN, ← Matrix.mul_assoc, hUperp, Matrix.zero_mul]
  have hNnorm : ‖davisN U E hG d‖ ≤ 1 := by
    rw [l2_opNorm_le_iff_dotProduct zero_le_one]
    intro x
    set y : k → ℝ := davisMPinv hG d *ᵥ x
    have h1 : (davisN U E hG d *ᵥ x) ⬝ᵥ (davisN U E hG d *ᵥ x) = (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := by
      rw [davisN, ← Matrix.mulVec_mulVec]
    have h2 : davisM hG d *ᵥ y = davisSupportProj hG d *ᵥ x := by
      rw [Matrix.mulVec_mulVec, davisM_mul_davisMPinv]
    have h3 : (davisSupportProj hG d *ᵥ x) ⬝ᵥ (davisSupportProj hG d *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) :=
      (l2_opNorm_le_iff_dotProduct zero_le_one).mp (davisSupportProj_norm_le_one hG d) x
    calc (davisN U E hG d *ᵥ x) ⬝ᵥ (davisN U E hG d *ᵥ x)
        = (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := h1
      _ ≤ (davisM hG d *ᵥ y) ⬝ᵥ (davisM hG d *ᵥ y) := hdom y
      _ = (davisSupportProj hG d *ᵥ x) ⬝ᵥ (davisSupportProj hG d *ᵥ x) := by rw [h2]
      _ ≤ 1 ^ 2 * (x ⬝ᵥ x) := h3
  exact ⟨hNM, hUN, hNnorm⟩

/-- **Lemma A.1 (`lem:finite-known`, Davis completion properties & eq. (A.1))**:
`Δ_d` is real symmetric, satisfies `Δ_d U = -E`, `‖Δ_d‖ ≤ d`, and `rank Δ_d ≤ 2 |k|`. -/
theorem davisDelta_properties {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    (davisDelta U E hG d).IsHermitian ∧
    davisDelta U E hG d * U = -E ∧
    ‖davisDelta U E hG d‖ ≤ d ∧
    (davisDelta U E hG d).rank ≤ 2 * Fintype.card k := by
  set G := Uᵀ * E
  set E_perp := E - U * G
  set N_d := davisN U E hG d
  set M_d := davisM hG d
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hMt : M_dᵀ = M_d := davisM_transpose hG d
  obtain ⟨hUperp, _, _⟩ := davis_perp_le_M hU hG hd
  obtain ⟨hNM, hUN, hNnorm⟩ := davisN_properties hU hG hd
  have hUperp' : Uᵀ * E_perp = 0 := hUperp
  have hNM' : N_d * M_d = E_perp := hNM
  have hUN' : Uᵀ * N_d = 0 := hUN
  have hperpU : E_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUperp'
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hNU : N_dᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUN'
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hSymm : (davisDelta U E hG d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    change (-(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ)ᵀ =
      -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hGt, Matrix.mul_assoc]
    abel
  have hInterp : davisDelta U E hG d * U = -E := by
    dsimp only [davisDelta]
    calc (-(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ) * U
        = -(U * G * (Uᵀ * U)) - E_perp * (Uᵀ * U) - U * (E_perpᵀ * U) + N_d * G * (N_dᵀ * U) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(U * G) - E_perp := by
            rw [hU, hperpU, hNU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero,
              sub_zero, add_zero]
      _ = -E := by simp only [E_perp]; abel
  have hGnorm : ‖G‖ ≤ d := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * d := mul_le_mul (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU)
          hd (norm_nonneg E) zero_le_one
      _ = d := one_mul d
  have hMsq : M_d * M_d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := davisM_sq hG hGnorm
  have hMG : M_d * G = G * M_d := davisM_comm_G hG d
  have hd0 : 0 ≤ d := (norm_nonneg E).trans hd
  have hNorm : ‖davisDelta U E hG d‖ ≤ d := by
    rw [l2_opNorm_le_iff_dotProduct hd0]
    intro x
    set u : k → ℝ := Uᵀ *ᵥ x
    set w : k → ℝ := N_dᵀ *ᵥ x
    set a : k → ℝ := G *ᵥ u + M_d *ᵥ w
    set b : k → ℝ := M_d *ᵥ u - G *ᵥ w
    have hΔx : davisDelta U E hG d *ᵥ x = -(U *ᵥ a + N_d *ᵥ b) := by
      have hEpt : E_perpᵀ = M_d * N_dᵀ := by rw [← hNM', Matrix.transpose_mul, hMt]
      have hΔeq : davisDelta U E hG d =
          -(U * G * Uᵀ + U * M_d * N_dᵀ + N_d * M_d * Uᵀ - N_d * G * N_dᵀ) := by
        dsimp only [davisDelta]
        change -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ = _
        rw [hEpt, ← hNM', Matrix.mul_assoc U M_d N_dᵀ]; abel
      rw [hΔeq, Matrix.neg_mulVec]; congr 1
      simp only [a, b, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, u, w]; abel
    have horth : (U *ᵥ a) ⬝ᵥ (N_d *ᵥ b) = 0 := by
      rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, hUN', Matrix.zero_mulVec, dotProduct_zero]
    have hnormΔ : (davisDelta U E hG d *ᵥ x) ⬝ᵥ (davisDelta U E hG d *ᵥ x) ≤ a ⬝ᵥ a + b ⬝ᵥ b := by
      rw [hΔx, neg_dotProduct, dotProduct_neg, neg_neg, add_dotProduct, dotProduct_add,
        dotProduct_add, horth, dotProduct_comm (N_d *ᵥ b) (U *ᵥ a), horth, add_zero, zero_add]
      have hUa : (U *ᵥ a) ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ a := isometry_dotProduct hU a
      have hNb : (N_d *ᵥ b) ⬝ᵥ (N_d *ᵥ b) ≤ b ⬝ᵥ b := by
        simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNnorm b
      linarith
    have hab : a ⬝ᵥ a + b ⬝ᵥ b = d ^ 2 * (u ⬝ᵥ u + w ⬝ᵥ w) := by
      have hcross1 : (G *ᵥ u) ⬝ᵥ (M_d *ᵥ w) = u ⬝ᵥ ((G * M_d) *ᵥ w) := by
        rw [mulVec_dotProduct_transpose, hGt, Matrix.mulVec_mulVec]
      have hcross2 : (M_d *ᵥ u) ⬝ᵥ (G *ᵥ w) = u ⬝ᵥ ((M_d * G) *ᵥ w) := by
        rw [mulVec_dotProduct_transpose, hMt, Matrix.mulVec_mulVec]
      have hGu : (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ ((G * G) *ᵥ u) := by rw [dotProduct_mulVec_self, hGt]
      have hMw : (M_d *ᵥ w) ⬝ᵥ (M_d *ᵥ w) = w ⬝ᵥ ((M_d * M_d) *ᵥ w) := by rw [dotProduct_mulVec_self, hMt]
      have hMu : (M_d *ᵥ u) ⬝ᵥ (M_d *ᵥ u) = u ⬝ᵥ ((M_d * M_d) *ᵥ u) := by rw [dotProduct_mulVec_self, hMt]
      have hGw : (G *ᵥ w) ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ ((G * G) *ᵥ w) := by rw [dotProduct_mulVec_self, hGt]
      have hsum : G * G + M_d * M_d = d ^ 2 • (1 : Matrix k k ℝ) := by rw [hMsq]; abel
      have hu_sum : u ⬝ᵥ ((G * G) *ᵥ u) + u ⬝ᵥ ((M_d * M_d) *ᵥ u) = d ^ 2 * (u ⬝ᵥ u) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
      have hw_sum : w ⬝ᵥ ((M_d * M_d) *ᵥ w) + w ⬝ᵥ ((G * G) *ᵥ w) = d ^ 2 * (w ⬝ᵥ w) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_comm (M_d * M_d), hsum,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      dsimp only [a, b]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, dotProduct_comm (M_d *ᵥ w) (G *ᵥ u), dotProduct_comm (G *ᵥ w) (M_d *ᵥ u),
        hcross1, hcross2, hMG, hGu, hMw, hMu, hGw]
      linarith
    have huw : u ⬝ᵥ u + w ⬝ᵥ w ≤ x ⬝ᵥ x := by
      set x_perp : n → ℝ := x - U *ᵥ u
      have hUxp : Uᵀ *ᵥ x_perp = 0 := by
        dsimp only [x_perp]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
      have hx_pyth : x ⬝ᵥ x = u ⬝ᵥ u + x_perp ⬝ᵥ x_perp := by
        have hx_eq : x = U *ᵥ u + x_perp := by simp [x_perp]
        have horth_x : (U *ᵥ u) ⬝ᵥ x_perp = 0 := by
          rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
        conv_lhs => rw [hx_eq]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, isometry_dotProduct hU,
          horth_x, dotProduct_comm x_perp (U *ᵥ u), horth_x, add_zero, zero_add]
      have hw_eq : w = N_dᵀ *ᵥ x_perp := by
        dsimp only [x_perp]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hNU, Matrix.zero_mulVec, sub_zero]
      have hNtnorm : ‖N_dᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hNnorm
      have hw_le : w ⬝ᵥ w ≤ x_perp ⬝ᵥ x_perp := by
        rw [hw_eq]; simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNtnorm x_perp
      linarith
    calc (davisDelta U E hG d *ᵥ x) ⬝ᵥ (davisDelta U E hG d *ᵥ x)
        ≤ a ⬝ᵥ a + b ⬝ᵥ b := hnormΔ
      _ = d ^ 2 * (u ⬝ᵥ u + w ⬝ᵥ w) := hab
      _ ≤ d ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left huw (sq_nonneg d)
  have hRank : (davisDelta U E hG d).rank ≤ 2 * Fintype.card k := by
    have hsplit : davisDelta U E hG d =
        (-(U * G) - E_perp) * Uᵀ + (-(U * M_d) + N_d * G) * N_dᵀ := by
      have hEpt : E_perpᵀ = M_d * N_dᵀ := by rw [← hNM', Matrix.transpose_mul, hMt]
      dsimp only [davisDelta]
      change -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ = _
      rw [hEpt]; simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
    rw [hsplit]
    calc ((-(U * G) - E_perp) * Uᵀ + (-(U * M_d) + N_d * G) * N_dᵀ).rank
        ≤ ((-(U * G) - E_perp) * Uᵀ).rank + ((-(U * M_d) + N_d * G) * N_dᵀ).rank :=
            rank_add_le_rank_add_rank _ _
      _ ≤ Fintype.card k + Fintype.card k := add_le_add
            ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
            ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
      _ = 2 * Fintype.card k := by omega
  exact ⟨hSymm, hInterp, hNorm, hRank⟩

/-- **Exact fixed-frame optimality of `Δ_opt`** (Lemma A.1):
every matrix `Δ'` with `Δ' U = -E` obeys `‖E‖ ≤ ‖Δ'‖`, and `‖Δ_opt‖ = ‖E‖`. -/
theorem davisDelta_optimal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) :
    (∀ Δ' : Matrix n n ℝ, Δ' * U = -E → ‖E‖ ≤ ‖Δ'‖) ∧
    ‖davisDelta U E hG ‖E‖‖ = ‖E‖ := by
  have hlow : ∀ Δ' : Matrix n n ℝ, Δ' * U = -E → ‖E‖ ≤ ‖Δ'‖ := by
    intro Δ' hΔ'
    calc ‖E‖ = ‖-E‖ := (norm_neg E).symm
      _ = ‖Δ' * U‖ := by rw [hΔ']
      _ ≤ ‖Δ'‖ * ‖U‖ := Matrix.l2_opNorm_mul Δ' U
      _ ≤ ‖Δ'‖ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_le_one_of_isometry hU) (norm_nonneg Δ')
      _ = ‖Δ'‖ := mul_one _
  have hprop := davisDelta_properties hU hG le_rfl
  exact ⟨hlow, le_antisymm hprop.2.2.1 (hlow _ hprop.2.1)⟩

/-- **Davis positive-semidefinite slack inequality** (used in Appendix A proof of Corollary 3.3(ii)):
for every `d ≥ ‖E‖` and `σ ∈ {-1, 1}`,
`xᵀ (d I - σ Δ_d) x ≥ d xᵀ (I - U Uᵀ - N_d N_dᵀ) x` for all `x`. -/
theorem davis_slack_quad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) {σ : ℝ} (hσ : σ ^ 2 = 1) (x : n → ℝ) :
    d * (x ⬝ᵥ ((1 - U * Uᵀ - davisN U E hG d * (davisN U E hG d)ᵀ) *ᵥ x)) ≤
      x ⬝ᵥ ((d • (1 : Matrix n n ℝ) - σ • davisDelta U E hG d) *ᵥ x) := by
  set G := Uᵀ * E
  set E_perp := E - U * G
  set N_d := davisN U E hG d
  set M_d := davisM hG d
  have hd0 : 0 ≤ d := (norm_nonneg E).trans hd
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hMt : M_dᵀ = M_d := davisM_transpose hG d
  obtain ⟨hNM, _, _⟩ := davisN_properties hU hG hd
  have hNM' : N_d * M_d = E_perp := hNM
  have hGnorm : ‖G‖ ≤ d := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * d := mul_le_mul (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU)
          hd (norm_nonneg E) zero_le_one
      _ = d := one_mul d
  have hMsq : M_d * M_d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := davisM_sq hG hGnorm
  have hMG : M_d * G = G * M_d := davisM_comm_G hG d
  set u : k → ℝ := Uᵀ *ᵥ x
  set w : k → ℝ := N_dᵀ *ᵥ x
  set a : k → ℝ := G *ᵥ u + M_d *ᵥ w
  set b : k → ℝ := M_d *ᵥ u - G *ᵥ w
  have hΔ_quad : x ⬝ᵥ (davisDelta U E hG d *ᵥ x) = -(u ⬝ᵥ a + w ⬝ᵥ b) := by
    have hEpt : E_perpᵀ = M_d * N_dᵀ := by rw [← hNM', Matrix.transpose_mul, hMt]
    have hΔeq : davisDelta U E hG d =
        -(U * G * Uᵀ + U * M_d * N_dᵀ + N_d * M_d * Uᵀ - N_d * G * N_dᵀ) := by
      dsimp only [davisDelta]
      change -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + N_d * G * N_dᵀ = _
      rw [hEpt, ← hNM', Matrix.mul_assoc U M_d N_dᵀ]; abel
    have hΔx : davisDelta U E hG d *ᵥ x = -(U *ᵥ a + N_d *ᵥ b) := by
      rw [hΔeq, Matrix.neg_mulVec]; congr 1
      simp only [a, b, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, u, w]; abel
    have h1 : x ⬝ᵥ (U *ᵥ a) = u ⬝ᵥ a := by
      rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
    have h2 : x ⬝ᵥ (N_d *ᵥ b) = w ⬝ᵥ b := by
      rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
    rw [hΔx, dotProduct_neg, dotProduct_add, h1, h2]
  have hab : a ⬝ᵥ a + b ⬝ᵥ b = d ^ 2 * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    have hcross1 : (G *ᵥ u) ⬝ᵥ (M_d *ᵥ w) = u ⬝ᵥ ((G * M_d) *ᵥ w) := by
      rw [mulVec_dotProduct_transpose, hGt, Matrix.mulVec_mulVec]
    have hcross2 : (M_d *ᵥ u) ⬝ᵥ (G *ᵥ w) = u ⬝ᵥ ((M_d * G) *ᵥ w) := by
      rw [mulVec_dotProduct_transpose, hMt, Matrix.mulVec_mulVec]
    have hGu : (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ ((G * G) *ᵥ u) := by rw [dotProduct_mulVec_self, hGt]
    have hMw : (M_d *ᵥ w) ⬝ᵥ (M_d *ᵥ w) = w ⬝ᵥ ((M_d * M_d) *ᵥ w) := by rw [dotProduct_mulVec_self, hMt]
    have hMu : (M_d *ᵥ u) ⬝ᵥ (M_d *ᵥ u) = u ⬝ᵥ ((M_d * M_d) *ᵥ u) := by rw [dotProduct_mulVec_self, hMt]
    have hGw : (G *ᵥ w) ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ ((G * G) *ᵥ w) := by rw [dotProduct_mulVec_self, hGt]
    have hsum : G * G + M_d * M_d = d ^ 2 • (1 : Matrix k k ℝ) := by rw [hMsq]; abel
    have hu_sum : u ⬝ᵥ ((G * G) *ᵥ u) + u ⬝ᵥ ((M_d * M_d) *ᵥ u) = d ^ 2 * (u ⬝ᵥ u) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hw_sum : w ⬝ᵥ ((M_d * M_d) *ᵥ w) + w ⬝ᵥ ((G * G) *ᵥ w) = d ^ 2 * (w ⬝ᵥ w) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, add_comm (M_d * M_d), hsum,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    dsimp only [a, b]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_comm (M_d *ᵥ w) (G *ᵥ u), dotProduct_comm (G *ᵥ w) (M_d *ᵥ u),
      hcross1, hcross2, hMG, hGu, hMw, hMu, hGw]
    linarith
  have hCS : |u ⬝ᵥ a + w ⬝ᵥ b| ≤ d * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    have hsum_nn : 0 ≤ u ⬝ᵥ u + w ⬝ᵥ w := by
      rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcs_sq : (u ⬝ᵥ a + w ⬝ᵥ b) ^ 2 ≤ (u ⬝ᵥ u + w ⬝ᵥ w) * (a ⬝ᵥ a + b ⬝ᵥ b) := by
      have h1 : (∑ s : k ⊕ k, (Sum.elim u w s) * (Sum.elim a b s)) ^ 2 ≤
          (∑ s : k ⊕ k, (Sum.elim u w s) ^ 2) * (∑ s : k ⊕ k, (Sum.elim a b s) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Sum.elim u w) (Sum.elim a b)
      simpa [Fintype.sum_sum_type, dotProduct, sq] using h1
    rw [hab] at hcs_sq
    have hsq : |u ⬝ᵥ a + w ⬝ᵥ b| ^ 2 ≤ (d * (u ⬝ᵥ u + w ⬝ᵥ w)) ^ 2 := by
      rw [sq_abs]; nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hd0 hsum_nn)
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp this
  have hterm : |σ * (x ⬝ᵥ (davisDelta U E hG d *ᵥ x))| ≤ d * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [abs_mul, hσ_abs, one_mul, hΔ_quad, abs_neg]
    exact hCS
  have hLHS : x ⬝ᵥ ((1 - U * Uᵀ - N_d * N_dᵀ) *ᵥ x) = x ⬝ᵥ x - u ⬝ᵥ u - w ⬝ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
    have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = u ⬝ᵥ u := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
    have h2 : x ⬝ᵥ ((N_d * N_dᵀ) *ᵥ x) = w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
    rw [h1, h2]
  have hRHS : x ⬝ᵥ ((d • (1 : Matrix n n ℝ) - σ • davisDelta U E hG d) *ᵥ x) =
      d * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (davisDelta U E hG d *ᵥ x)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hLHS, hRHS]
  linarith [(abs_le.mp hterm).2]

/-- **Sorted Weyl pairing for `B = A₀ + Δ_d`** (Lemma A.1):
every sorted eigenvalue `p` of `B = coreMatrix m A + Δ_d` lies within `d` of the `p`-th
sorted eigenvalue of `coreMatrix m A = I_m ⊗ A`. -/
theorem coreMatrix_add_sorted_weyl {m N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {d : ℝ} (hd : ‖Δ‖ ≤ d) (p : Fin (Fintype.card (Fin m × Fin N))) :
    |((coreMatrix_isHermitian m hA).add hΔ).eigenvalues₀ p -
      (coreMatrix_isHermitian m hA).eigenvalues₀ p| ≤ d := by
  have h := weyl_sorted_eigenvalues (coreMatrix_isHermitian m hA)
    ((coreMatrix_isHermitian m hA).add hΔ) p
  rw [add_sub_cancel_left] at h
  exact h.trans hd

end DavisCompletion

section TheoremMinimalQ

/-- **Theorem 3.1 (`thm:minimal-Q`, eqs. (3.1)–(3.2)) & Theorem 6.1(i)**:
For any nonterminated run (single-vector `M_k = k, M = k + 1` or variable-block `M_k ≤ M`)
with Gram splitting `Qᵀ Q = I_M + R + Rᵀ`, `R^m = 0` (`m ≥ 1`), and symmetric leading block
`T_k = I_underᵀ T_under`, embedding Chen's stacked lift `U_+` and Davis's minimal completion
`Δ_opt` onto sheets `0, …, m - 1` of `SheetSpace N = ℓ²(ℕ) ⊗ ℝ^N` produces an admissible
`LiftedRealization` attaining:
- `α_opt = ‖E‖`, `κ_opt = √m`,
- `‖B_opt‖ ≤ 1`, `rank(Δ_opt) ≤ 2 M_k`, `spec(A_opt) ⊆ Λ_{α_opt}`,
- `D_opt Φ_opt = Q`, `‖D_opt‖ = √m`, `D_opt E_i^{(0)} = Π_i D_opt`,
- exact fixed-frame minimality: for EVERY bounded operator `Δ' : SheetSpace N →L[ℝ] SheetSpace N`
  such that `(A₀ + Δ') Φ_k = Φ_opt T_under`, `α_opt ≤ ‖Δ'‖`. -/
theorem theorem_minimal_Q {m N M_k M : ℕ} (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_opt := davisDelta U E hG ‖E‖
    let α_opt := ‖E‖
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let B_opt : SheetSpace N →L[ℝ] SheetSpace N :=
      if α_opt = 0 then 0 else α_opt⁻¹ • sheetPadOp Δ_opt
    ∃ (real : LiftedRealization hM sd T_under Q α_opt),
      real.B = B_opt ∧ real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      α_opt • B_opt = sheetPadOp Δ_opt ∧
      Δ_opt.rank ≤ 2 * M_k ∧
      ‖D_opt‖ = Real.sqrt m ∧
      J_opt.adjoint.comp J_opt = 1 ∧
      (∀ μ ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α_opt) ∧
      (∀ Δ' : SheetSpace N →L[ℝ] SheetSpace N,
        (sheetMap A + Δ').comp real.Φ_k = Φ_opt.comp (matCLM T_under) → α_opt ≤ ‖Δ'‖) := by
  intro U_plus U E hU_plus hG Δ_opt α_opt Φ_opt J_opt D_opt B_opt
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, hΔ_interp, _, hΔ_rank⟩ := davisDelta_properties hU_iso hG le_rfl
  have hΔ_norm : ‖Δ_opt‖ = α_opt := (davisDelta_optimal hU_iso hG).2
  have hαB_eq : α_opt • B_opt = sheetPadOp Δ_opt := by
    dsimp only [B_opt]
    by_cases h0 : α_opt = 0
    · simp only [h0, ↓reduceIte]
      have hΔ0 : Δ_opt = 0 := norm_eq_zero.mp (hΔ_norm.trans h0)
      ext z b; simp [sheetPadOp_apply, hΔ0, matCLM_zero]
    · simp only [h0, ↓reduceIte, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hB_sa : ∀ x y : SheetSpace N, ⟪B_opt x, y⟫_ℝ = ⟪x, B_opt y⟫_ℝ := by
    intro x y
    dsimp only [B_opt]
    split_ifs
    · simp
    · change ⟪α_opt⁻¹ • sheetPadOp Δ_opt x, y⟫_ℝ = ⟪x, α_opt⁻¹ • sheetPadOp Δ_opt y⟫_ℝ
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, sheetPadOp_selfAdj hΔ_herm]
  have hB_norm : ‖B_opt‖ ≤ 1 := by
    dsimp only [B_opt]
    split_ifs with h0
    · simp
    · have hpos : 0 < α_opt := lt_of_le_of_ne (norm_nonneg E) (Ne.symm h0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), sheetPadOp_norm, hΔ_norm,
        inv_mul_cancel₀ h0]
  have hΦ_iso : Φ_opt.adjoint.comp Φ_opt = 1 := by
    dsimp only [Φ_opt]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry m N,
      clm_one_comp, matCLM_adjoint, matCLM_comp, hU_plus, matCLM_one]
  have hJ_iso : J_opt.adjoint.comp J_opt = 1 := by
    dsimp only [J_opt]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry m N,
      clm_one_comp, matCLM_adjoint, matCLM_comp, diagIsometry_isometry hm, matCLM_one]
  have hD_eq : D_opt = (matCLM (blockSumMap m N)).comp (sheetEmbed m N).adjoint := by
    dsimp only [D_opt, J_opt]
    rw [ContinuousLinearMap.adjoint_comp, matCLM_adjoint, blockSumMap_eq_sqrt_mul_diagIsometry hm,
      matCLM_smul, ContinuousLinearMap.smul_comp]
  have hD_recov : D_opt.comp Φ_opt = matCLM Q := by
    rw [hD_eq]
    dsimp only [Φ_opt]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint,
      sheetEmbed_isometry m N, clm_one_comp, matCLM_comp, stackedLift_blockSum_recovery hm hR]
  have hD_align : ∀ i : Fin sd.s, D_opt.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D_opt := by
    intro i
    rw [hD_eq, ContinuousLinearMap.comp_assoc]
    have hadj : (sheetEmbed m N).adjoint.comp (sheetMap (sd.proj i)) =
        (matCLM (coreMatrix m (sd.proj i))).comp (sheetEmbed m N).adjoint := by
      have h := congrArg ContinuousLinearMap.adjoint (sheetMap_comp_sheetEmbed m (sd.proj i))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        sheetMap_adjoint, matCLM_adjoint] at h
      have hPs : (sd.proj i)ᵀ = sd.proj i := sd.hproj_symm i
      have hcs : (coreMatrix m (sd.proj i))ᵀ = coreMatrix m (sd.proj i) := by
        have hH := coreMatrix_isHermitian m
          (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; exact hPs)
        simpa [conjTranspose_eq_transpose_real] using hH.eq
      rw [hPs, hcs] at h
      exact h
    rw [hadj, ← ContinuousLinearMap.comp_assoc, matCLM_comp, blockSumMap_mul_coreMatrix,
      ← matCLM_comp, ContinuousLinearMap.comp_assoc]
  have hrec : (sheetMap A + α_opt • B_opt).comp (Φ_opt.comp (matCLM (prefixIncl hM))) =
      Φ_opt.comp (matCLM T_under) := by
    rw [hαB_eq, ContinuousLinearMap.add_comp]
    dsimp only [Φ_opt]
    rw [ContinuousLinearMap.comp_assoc (sheetEmbed m N), matCLM_comp]
    rw [← ContinuousLinearMap.comp_assoc (sheetMap A), sheetMap_comp_sheetEmbed m A,
      ← ContinuousLinearMap.comp_assoc (sheetPadOp Δ_opt), sheetPadOp_comp_sheetEmbed Δ_opt,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      matCLM_comp, matCLM_comp, ← ContinuousLinearMap.comp_add, ← matCLM_add]
    have hmat : coreMatrix m A * (U_plus * prefixIncl hM) + Δ_opt * (U_plus * prefixIncl hM) =
        U_plus * T_under := by
      change coreMatrix m A * U + Δ_opt * U = U_plus * T_under
      rw [hΔ_interp]; abel
    rw [hmat, ContinuousLinearMap.comp_assoc, matCLM_comp]
  let real : LiftedRealization hM sd T_under Q α_opt :=
    ⟨norm_nonneg E, B_opt, hB_sa, hB_norm, Φ_opt, hΦ_iso, hrec, D_opt, hD_recov, hD_align⟩
  have hD_norm : ‖D_opt‖ = Real.sqrt m := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hJ_norm : ‖J_opt‖ = 1 := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        have hsq : ‖J_opt x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hJ_iso]
          simp
        rw [one_mul]; exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
      · have h0 : ‖J_opt (WithLp.toLp 2 (Pi.single ⟨0, hN⟩ 1))‖ = 1 := by
          have hsq : ‖J_opt (WithLp.toLp 2 (Pi.single ⟨0, hN⟩ 1))‖ ^ 2 = 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.comp_apply, hJ_iso, one_apply_eq_self,
              real_inner_self_eq_norm_sq, norm_sq_eq_dotProduct]
            simp [dotProduct, Pi.single_apply]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
        have h1 : ‖(WithLp.toLp 2 (Pi.single ⟨0, hN⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin N))‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 (Pi.single ⟨0, hN⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 ^ 2 := by
            rw [norm_sq_eq_dotProduct]; simp [dotProduct, Pi.single_apply]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
        have hle := J_opt.le_opNorm (WithLp.toLp 2 (Pi.single ⟨0, hN⟩ 1))
        rwa [h0, h1, mul_one] at hle
    dsimp only [D_opt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ContinuousLinearMap.adjoint.norm_map, hJ_norm, mul_one]
  have hspec := (lemma_core_identities real).2.2.2.2
  have hmin : ∀ Δ' : SheetSpace N →L[ℝ] SheetSpace N,
      (sheetMap A + Δ').comp real.Φ_k = Φ_opt.comp (matCLM T_under) → α_opt ≤ ‖Δ'‖ := by
    intro Δ' hΔ'
    have hΔ'Φ : Δ'.comp real.Φ_k = -((sheetEmbed m N).comp (matCLM E)) := by
      have h1 : (sheetMap A).comp real.Φ_k = (sheetEmbed m N).comp (matCLM (coreMatrix m A * U)) := by
        change (sheetMap A).comp (((sheetEmbed m N).comp (matCLM U_plus)).comp (matCLM (prefixIncl hM))) = _
        rw [ContinuousLinearMap.comp_assoc (sheetEmbed m N), matCLM_comp,
          ← ContinuousLinearMap.comp_assoc (sheetMap A), sheetMap_comp_sheetEmbed m A,
          ContinuousLinearMap.comp_assoc, matCLM_comp]
      have h2 : Φ_opt.comp (matCLM T_under) = (sheetEmbed m N).comp (matCLM (U_plus * T_under)) := by
        dsimp only [Φ_opt]; rw [ContinuousLinearMap.comp_assoc, matCLM_comp]
      rw [ContinuousLinearMap.add_comp, h1, h2] at hΔ'
      have hsub : Δ'.comp real.Φ_k = (sheetEmbed m N).comp (matCLM (U_plus * T_under)) -
          (sheetEmbed m N).comp (matCLM (coreMatrix m A * U)) := eq_sub_of_add_eq' hΔ'
      rw [hsub, ← ContinuousLinearMap.comp_sub, ← matCLM_sub]
      have hEneg : U_plus * T_under - coreMatrix m A * U = -E := by dsimp only [E]; abel
      rw [hEneg]
      ext1 x
      rw [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.comp_apply,
        matCLM_apply, matCLM_apply, ← map_neg (sheetEmbed m N)]
      congr 1; ext i; simp [Matrix.neg_mulVec]
    rw [show α_opt = ‖matCLM E‖ from (matCLM_norm E).symm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ') fun x => ?_
    have hnorm : ‖matCLM E x‖ = ‖Δ' (real.Φ_k x)‖ := by
      have h := congrArg (fun f => f x) hΔ'Φ
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at h
      rw [h, norm_neg, sheetEmbed_norm]
    rw [hnorm]
    exact (Δ'.le_opNorm (real.Φ_k x)).trans_eq (by rw [real.Φ_k_norm])
  exact ⟨real, rfl, rfl, rfl, hαB_eq, by simpa using hΔ_rank, hD_norm, hJ_iso, hspec, hmin⟩

end TheoremMinimalQ

section ZeroBlockRemark

/-- Chen's zero-block symmetric perturbation `Δ₀ = -E Uᵀ - U Eᵀ + U G Uᵀ` (Remark 3.2). -/
def zeroBlockDelta {n k : Type*} [Fintype n] [Fintype k]
    (U E : Matrix n k ℝ) : Matrix n n ℝ :=
  -(E * Uᵀ) - U * Eᵀ + U * (Uᵀ * E) * Uᵀ

lemma zeroBlockDelta_isHermitian {n k : Type*} [Fintype n] [Fintype k]
    (U E : Matrix n k ℝ) (hG : (Uᵀ * E).IsHermitian) :
    (zeroBlockDelta U E).IsHermitian := by
  have hEtU : Eᵀ * U = Uᵀ * E := by
    have h := hG.eq
    rwa [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  dsimp only [zeroBlockDelta]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hEtU, ← Matrix.mul_assoc U (Uᵀ * E) Uᵀ]; abel

lemma zeroBlockDelta_mul_U {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) :
    zeroBlockDelta U E * U = -E := by
  have hEtU : Eᵀ * U = Uᵀ * E := by
    have h := hG.eq
    rwa [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  dsimp only [zeroBlockDelta]
  calc (-(E * Uᵀ) - U * Eᵀ + U * (Uᵀ * E) * Uᵀ) * U
      = -(E * (Uᵀ * U)) - U * (Eᵀ * U) + U * (Uᵀ * E) * (Uᵀ * U) := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -E - U * (Uᵀ * E) + U * (Uᵀ * E) := by rw [hU, hEtU, Matrix.mul_one, Matrix.mul_one]
    _ = -E := by abel

private lemma two_by_two_quad_bound {a b u v : ℝ} (ha : 0 ≤ a) :
    a * u ^ 2 + 2 * b * u * v ≤ ((a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2) * (u ^ 2 + v ^ 2) := by
  set lam := (a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2
  have hsq : Real.sqrt (a ^ 2 + 4 * b ^ 2) ^ 2 = a ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_ge : a ≤ lam := by
    have h1 : a ≤ Real.sqrt (a ^ 2 + 4 * b ^ 2) := by
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
        _ ≤ Real.sqrt (a ^ 2 + 4 * b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [lam]; linarith
  have hlam_nn : 0 ≤ lam := ha.trans hlam_ge
  have hquad : lam * (lam - a) = b ^ 2 := by dsimp only [lam]; nlinarith [hsq]
  by_cases hlam0 : lam = 0
  · have ha0 : a = 0 := le_antisymm (hlam_ge.trans_eq hlam0) ha
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [← hquad, hlam0, zero_mul])
    simp [hlam0, ha0, hb0]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hdiff : lam * (lam * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * b * u * v)) =
        (b * u - lam * v) ^ 2 := by nlinarith [hquad]
    have hge' : 0 ≤ lam * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * b * u * v) :=
      nonneg_of_mul_nonneg_right (hdiff ▸ sq_nonneg _) hlam_pos
    linarith

private lemma disk_max_two_div_sqrt_three {a b R : ℝ} (hR : 0 ≤ R) (hdisk : a ^ 2 + b ^ 2 ≤ R ^ 2) :
    (a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2 ≤ (2 / Real.sqrt 3) * R := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_le_R : a ≤ R := le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hR
  have hrhs_nn : 0 ≤ (4 / Real.sqrt 3) * R - a := by
    have hs3_le_4 : Real.sqrt 3 ≤ 4 := by
      calc Real.sqrt 3 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := Real.sqrt_sq (by norm_num)
    have h1 : (1 : ℝ) ≤ 4 / Real.sqrt 3 := (one_le_div hs3_pos).mpr hs3_le_4
    nlinarith
  have hsq_bound : a ^ 2 + 4 * b ^ 2 ≤ ((4 / Real.sqrt 3) * R - a) ^ 2 := by
    have h4 : a ^ 2 + 4 * b ^ 2 ≤ 4 * R ^ 2 - 3 * a ^ 2 := by nlinarith
    have hident : ((4 / Real.sqrt 3) * R - a) ^ 2 - (4 * R ^ 2 - 3 * a ^ 2) =
        4 * (a - R / Real.sqrt 3) ^ 2 := by field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
    nlinarith [sq_nonneg (a - R / Real.sqrt 3)]
  have hsqrt : Real.sqrt (a ^ 2 + 4 * b ^ 2) ≤ (4 / Real.sqrt 3) * R - a := by
    calc Real.sqrt (a ^ 2 + 4 * b ^ 2)
        ≤ Real.sqrt (((4 / Real.sqrt 3) * R - a) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = (4 / Real.sqrt 3) * R - a := Real.sqrt_sq hrhs_nn
  have hhalf : ((4 / Real.sqrt 3) * R) / 2 = (2 / Real.sqrt 3) * R := by ring
  linarith

/-- **Remark 3.2 (`rem:chen-davis-u`)**:
Chen's zero-block perturbation `Δ₀` satisfies `‖E‖ ≤ ‖Δ₀‖ ≤ (2 / √3) ‖E‖`. -/
theorem zeroBlockDelta_norm_bounds {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) :
    ‖E‖ ≤ ‖zeroBlockDelta U E‖ ∧ ‖zeroBlockDelta U E‖ ≤ (2 / Real.sqrt 3) * ‖E‖ := by
  have hlo : ‖E‖ ≤ ‖zeroBlockDelta U E‖ :=
    (davisDelta_optimal hU hG).1 _ (zeroBlockDelta_mul_U hU hG)
  set G := Uᵀ * E
  set E_perp := E - U * G
  have hSymm := zeroBlockDelta_isHermitian U E hG
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  obtain ⟨hUperp, hpyth, _⟩ := davis_perp_le_M hU hG le_rfl
  have hUperp' : Uᵀ * E_perp = 0 := hUperp
  have hperpU : E_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUperp'
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  refine ⟨hlo, l2_opNorm_le_of_rayleigh hSymm (by positivity) fun w => ?_⟩
  set x : k → ℝ := Uᵀ *ᵥ w
  set z : n → ℝ := w - U *ᵥ x
  have hUz : Uᵀ *ᵥ z = 0 := by
    dsimp only [z]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
  have hw_eq : w = U *ᵥ x + z := by simp [z]
  have hw_pyth : w ⬝ᵥ w = x ⬝ᵥ x + z ⬝ᵥ z := by
    have horth : (U *ᵥ x) ⬝ᵥ z = 0 := by rw [mulVec_dotProduct_transpose, hUz, dotProduct_zero]
    conv_lhs => rw [hw_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, isometry_dotProduct hU,
      horth, dotProduct_comm z (U *ᵥ x), horth, add_zero, zero_add]
  have hΔ0_alt : zeroBlockDelta U E = -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ := by
    dsimp only [zeroBlockDelta, E_perp]
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.transpose_mul, hGt]
    dsimp only [G]; rw [Matrix.mul_assoc U (Uᵀ * E) Uᵀ]; abel
  have hform : w ⬝ᵥ (zeroBlockDelta U E *ᵥ w) = -(x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (E_perp *ᵥ x))) := by
    have h1 : (U * G * Uᵀ) *ᵥ w = U *ᵥ (G *ᵥ x) := by simp only [← Matrix.mulVec_mulVec, x]
    have h2 : (E_perp * Uᵀ) *ᵥ w = E_perp *ᵥ x := by rw [← Matrix.mulVec_mulVec]
    have h3 : (U * E_perpᵀ) *ᵥ w = U *ᵥ (E_perpᵀ *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, hw_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hperpU, Matrix.zero_mulVec, zero_add]
    have hwU : ∀ y : k → ℝ, w ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun y => by
      rw [dotProduct_comm, mulVec_dotProduct_transpose, dotProduct_comm]
    have hUperp_w : w ⬝ᵥ (E_perp *ᵥ x) = z ⬝ᵥ (E_perp *ᵥ x) := by
      conv_lhs => rw [hw_eq]
      rw [add_dotProduct]
      have h0 : (U *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) = 0 := by
        rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, hUperp', Matrix.zero_mulVec, dotProduct_zero]
      rw [h0, zero_add]
    have hsym : x ⬝ᵥ (E_perpᵀ *ᵥ z) = z ⬝ᵥ (E_perp *ᵥ x) := by
      rw [dotProduct_comm, mulVec_dotProduct_transpose, Matrix.transpose_transpose]
    rw [hΔ0_alt, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
      h1, h2, h3, dotProduct_sub, dotProduct_sub, dotProduct_neg, hwU, hwU, hUperp_w, hsym]; ring
  have hxx_nn : 0 ≤ x ⬝ᵥ x := by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzz_nn : 0 ≤ z ⬝ᵥ z := by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hx0 : x ⬝ᵥ x = 0
  · have hx_zero : x = 0 := by
      ext i; rw [dotProduct_self_eq_sum_sq] at hx0
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp hx0 i (Finset.mem_univ i))
    have hww_nn : 0 ≤ w ⬝ᵥ w := by linarith
    simp only [hform, hx_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, neg_zero, abs_zero]
    positivity
  · have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nn (Ne.symm hx0)
    set rx := Real.sqrt (x ⬝ᵥ x)
    set rz := Real.sqrt (z ⬝ᵥ z)
    have hrx_pos : 0 < rx := Real.sqrt_pos.mpr hxx_pos
    set a_s := |x ⬝ᵥ (G *ᵥ x)| / (x ⬝ᵥ x)
    set b_s := Real.sqrt ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / rx
    have ha_nn : 0 ≤ a_s := by positivity
    have hCS_Gx : |x ⬝ᵥ (G *ᵥ x)| ^ 2 ≤ (x ⬝ᵥ x) * ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) := by
      rw [sq_abs]; simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (G *ᵥ x)
    have ha_sq_le : a_s ^ 2 ≤ ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) / (x ⬝ᵥ x) := by
      dsimp only [a_s]; rw [div_pow, div_le_div_iff₀ (pow_pos hxx_pos 2) hxx_pos]; nlinarith [hCS_Gx]
    have hb_sq : b_s ^ 2 = ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / (x ⬝ᵥ x) := by
      have hEp_nn : 0 ≤ (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) := by
        rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [b_s, rx]; rw [div_pow, Real.sq_sqrt hEp_nn, Real.sq_sqrt hxx_nn]
    have hab_disk : a_s ^ 2 + b_s ^ 2 ≤ ‖E‖ ^ 2 := by
      have hEx := (l2_opNorm_le_iff_dotProduct (norm_nonneg E)).mp le_rfl x
      have hsum_eq : (G *ᵥ x) ⬝ᵥ (G *ᵥ x) + (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) = (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
        rw [dotProduct_mulVec_self, dotProduct_mulVec_self, dotProduct_mulVec_self,
          hGt, hpyth, Matrix.add_mulVec, dotProduct_add]
      calc a_s ^ 2 + b_s ^ 2
          ≤ ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) / (x ⬝ᵥ x) + ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / (x ⬝ᵥ x) := by
              rw [hb_sq]; exact add_le_add ha_sq_le le_rfl
        _ = ((E *ᵥ x) ⬝ᵥ (E *ᵥ x)) / (x ⬝ᵥ x) := by rw [← add_div, hsum_eq]
        _ ≤ (‖E‖ ^ 2 * (x ⬝ᵥ x)) / (x ⬝ᵥ x) := div_le_div_of_nonneg_right hEx hxx_pos.le
        _ = ‖E‖ ^ 2 := mul_div_cancel_right₀ _ hxx_pos.ne'
    have hCS_z : |z ⬝ᵥ (E_perp *ᵥ x)| ≤ b_s * rx * rz := by
      have hcs : (z ⬝ᵥ (E_perp *ᵥ x)) ^ 2 ≤ (z ⬝ᵥ z) * ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (E_perp *ᵥ x)
      have hEp_nn : 0 ≤ (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) := by
        rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrhs : (b_s * rx * rz) ^ 2 = (z ⬝ᵥ z) * ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) := by
        have hbrx : b_s * rx = Real.sqrt ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) := div_mul_cancel₀ _ hrx_pos.ne'
        rw [hbrx, mul_pow, Real.sq_sqrt hEp_nn, Real.sq_sqrt hzz_nn, mul_comm]
      rw [← sq_abs] at hcs
      exact le_of_sq_le_sq (hrhs ▸ hcs) (by positivity)
    have ha_mul : |x ⬝ᵥ (G *ᵥ x)| = a_s * rx ^ 2 := by
      dsimp only [a_s, rx]; rw [Real.sq_sqrt hxx_nn]; exact (div_mul_cancel₀ _ hxx_pos.ne').symm
    have hbw : |w ⬝ᵥ (zeroBlockDelta U E *ᵥ w)| ≤
        ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (w ⬝ᵥ w) := by
      calc |w ⬝ᵥ (zeroBlockDelta U E *ᵥ w)|
          = |x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (E_perp *ᵥ x))| := by rw [hform, abs_neg]
        _ ≤ |x ⬝ᵥ (G *ᵥ x)| + 2 * |z ⬝ᵥ (E_perp *ᵥ x)| := by
              simpa [abs_mul] using abs_add_le (x ⬝ᵥ (G *ᵥ x)) (2 * (z ⬝ᵥ (E_perp *ᵥ x)))
        _ ≤ a_s * rx ^ 2 + 2 * b_s * rx * rz := by linarith [ha_mul, hCS_z]
        _ ≤ ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (rx ^ 2 + rz ^ 2) :=
              two_by_two_quad_bound ha_nn
        _ = ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (w ⬝ᵥ w) := by
              rw [Real.sq_sqrt hxx_nn, Real.sq_sqrt hzz_nn, hw_pyth]
    exact hbw.trans (mul_le_mul_of_nonneg_right
      (disk_max_two_div_sqrt_three (norm_nonneg E) hab_disk) (by linarith))

/-- **Sharpness witness for Remark 3.2 at `k = 1`, `N = 2`** attaining `‖Δ₀‖ = (2 / √3) ‖E‖`. -/
theorem zeroBlockDelta_sharpness_witness :
    ∃ (U E : Matrix (Fin 2) (Fin 1) ℝ),
      Uᵀ * U = 1 ∧ (Uᵀ * E).IsHermitian ∧ ‖E‖ = 1 ∧
      ‖zeroBlockDelta U E‖ = 2 / Real.sqrt 3 := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0
  let E : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ => if (i : ℕ) = 0 then 1 / Real.sqrt 3 else Real.sqrt (2 / 3)
  have hU : Uᵀ * U = 1 := by ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hG : (Uᵀ * E).IsHermitian := by ext i j; fin_cases i; fin_cases j; simp
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hEtE : Eᵀ * E = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have h1 : 1 / Real.sqrt 3 * (1 / Real.sqrt 3) = 1 / 3 := by field_simp [hs3_pos.ne']; linarith [hs3_sq]
    have h2 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hEnorm : ‖E‖ = 1 := l2_opNorm_eq_one_of_isometry hEtE
  have hupper : ‖zeroBlockDelta U E‖ ≤ 2 / Real.sqrt 3 := by
    have h := (zeroBlockDelta_norm_bounds hU hG).2; rwa [hEnorm, mul_one] at h
  have hlower : 2 / Real.sqrt 3 ≤ ‖zeroBlockDelta U E‖ := by
    let w : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then Real.sqrt (2 / 3) else Real.sqrt (1 / 3)
    have hw_norm : w ⬝ᵥ w = 1 := by
      simp only [w, dotProduct, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num
    have hΔw : zeroBlockDelta U E *ᵥ w = (-(2 / Real.sqrt 3)) • w := by
      ext i
      have hs13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hs23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div (by norm_num) 3
      fin_cases i
      · simp only [zeroBlockDelta, U, E, w, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        rw [hs13, hs23]; field_simp [hs3_pos.ne']; ring
      · simp only [zeroBlockDelta, U, E, w, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        rw [hs13, hs23]
        have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hs3_pos.ne']; nlinarith [hs2_sq]
    have hbound := (l2_opNorm_le_iff_dotProduct (norm_nonneg (zeroBlockDelta U E))).mp le_rfl w
    rw [hΔw, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hw_norm,
      mul_one, mul_one] at hbound
    exact le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  exact ⟨U, E, hU, hG, hEnorm, le_antisymm hupper hlower⟩

/-- **Remark 3.2 exact normalized scalar Rayleigh chain (p. 5)**:
For nonnegative component lengths `a, b ≥ 0` with `a² + b² = 1`, `|x| = g`, `|z| ≤ e`, and
`g² + e² ≤ 1`:
`|a² x + 2 a b z| ≤ a² g + 2 a b e ≤ √(a⁴ + 4 a² b²) ≤ 2 / √3`,
with equality in the final bound if and only if `a² = 2 / 3`. -/
theorem remark32_scalar_rayleigh_chain {a b x z g e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1) (hx : |x| = g) (hz : |z| ≤ e) (hdisk : g ^ 2 + e ^ 2 ≤ 1) :
    |a ^ 2 * x + 2 * a * b * z| ≤ a ^ 2 * g + 2 * a * b * e ∧
    a ^ 2 * g + 2 * a * b * e ≤ Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) ∧
    Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) ≤ 2 / Real.sqrt 3 ∧
    (Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) = 2 / Real.sqrt 3 ↔ a ^ 2 = 2 / 3) := by
  have hab : 0 ≤ 2 * a * b := by positivity
  have htri : |a ^ 2 * x + 2 * a * b * z| ≤ a ^ 2 * g + 2 * a * b * e := by
    calc |a ^ 2 * x + 2 * a * b * z|
        ≤ |a ^ 2 * x| + |2 * a * b * z| := abs_add_le _ _
      _ = a ^ 2 * |x| + (2 * a * b) * |z| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg hab]
      _ ≤ a ^ 2 * g + 2 * a * b * e := by
            rw [hx]; linarith [mul_le_mul_of_nonneg_left hz hab]
  have hlag : (a ^ 2 * g + 2 * a * b * e) ^ 2 + (a ^ 2 * e - 2 * a * b * g) ^ 2 =
      (a ^ 4 + 4 * a ^ 2 * b ^ 2) * (g ^ 2 + e ^ 2) := by ring
  have hnn : 0 ≤ a ^ 4 + 4 * a ^ 2 * b ^ 2 := by positivity
  have hcs_sq : (a ^ 2 * g + 2 * a * b * e) ^ 2 ≤ a ^ 4 + 4 * a ^ 2 * b ^ 2 := by
    nlinarith [hlag, sq_nonneg (a ^ 2 * e - 2 * a * b * g), mul_le_mul_of_nonneg_left hdisk hnn]
  have hsq_val : Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) ^ 2 = a ^ 4 + 4 * a ^ 2 * b ^ 2 :=
    Real.sq_sqrt hnn
  have hcs : a ^ 2 * g + 2 * a * b * e ≤ Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) :=
    le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hquot : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
  have hpoly : a ^ 4 + 4 * a ^ 2 * b ^ 2 + 3 * (a ^ 2 - 2 / 3) ^ 2 = 4 / 3 := by
    have h4 : 4 * a ^ 2 * (a ^ 2 + b ^ 2) = 4 * a ^ 2 := by rw [hunit, mul_one]
    nlinarith
  have hub : Real.sqrt (a ^ 4 + 4 * a ^ 2 * b ^ 2) ≤ 2 / Real.sqrt 3 :=
    le_of_sq_le_sq (by nlinarith [hsq_val, hquot, hpoly, sq_nonneg (a ^ 2 - 2 / 3)]) (by positivity)
  refine ⟨htri, hcs, hub, ?_⟩
  constructor
  · intro heq
    rw [heq, hquot] at hsq_val
    nlinarith [hsq_val, hpoly, sq_nonneg (a ^ 2 - 2 / 3)]
  · intro ha2
    apply le_antisymm hub
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hquot, hsq_val]
    nlinarith [hpoly, ha2]

end ZeroBlockRemark

end

end BackwardError
