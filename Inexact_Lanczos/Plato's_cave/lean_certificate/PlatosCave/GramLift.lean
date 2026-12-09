module

public import PlatosCave.MatrixNormHelpers

/-!
# GramLift

Formalization of Proposition 3.2 (Part 1: Paige's triangular Gram factorization,
Chen's stacked lift `U_+`, exact block-sum recovery `D_sum U_+ = Q`, symmetry of
`G = Uᵀ E`, and Appendix B's triangular commutator, exchange recursion, and
explicit local certificate eq. (3.5)) from
*Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PlatosCave

section StrictlyUpperTriangular

/-- A square matrix indexed by `Fin m` is strictly upper triangular if `R i j = 0` for `j ≤ i`. -/
def IsStrictlyUpperTriangular {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, j ≤ i → R i j = 0

/-- Entries of `R ^ p` vanish below the `p`-th superdiagonal. -/
lemma strictlyUpperTriangular_pow_entry_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    ∀ (p : ℕ) (i j : Fin m), (j : ℕ) < (i : ℕ) + p → (R ^ p) i j = 0 := by
  intro p
  induction p with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by omega
    simp [hne]
  | succ p ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hlt : (l : ℕ) < (i : ℕ) + p
    · rw [ih i l hlt, zero_mul]
    · have hle : j ≤ l := by
        change (j : ℕ) ≤ (l : ℕ)
        omega
      rw [hR l j hle, mul_zero]

/-- Any strictly upper triangular `m × m` matrix is nilpotent of index at most `m`. -/
lemma strictlyUpperTriangular_pow_dim_eq_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    R ^ m = 0 := by
  ext i j
  exact strictlyUpperTriangular_pow_entry_zero hR m i j (by omega)

/-- Strictly upper triangular matrices are closed under multiplication by arbitrary
upper-triangular matrices (in particular, their own polynomials). -/
lemma isStrictlyUpperTriangular_mul_pow {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) (p : ℕ) :
    IsStrictlyUpperTriangular (R * (-R) ^ p) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hli : l ≤ i
  · rw [hR i l hli, zero_mul]
  · have hneg : IsStrictlyUpperTriangular (-R) := by
      intro a b hab; simp [hR a b hab]
    by_cases hp : p = 0
    · subst hp
      have hne : l ≠ j := by
        intro h; subst h; exact hli hij
      simp [hne]
    · have hjl : (j : ℕ) < (l : ℕ) + p := by
        have : (i : ℕ) < (l : ℕ) := by omega
        have : (j : ℕ) ≤ (i : ℕ) := hij
        omega
      rw [strictlyUpperTriangular_pow_entry_zero hneg p l j hjl, mul_zero]

/-- Explicit Neumann inverse `C = (I + R)⁻¹ = ∑_{b=0}^{m-1} (-R)^b`. -/
def gramInv {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ b : Fin m, (-R) ^ (b : ℕ)

/-- Paige's nilpotent shift `K = I - C`. -/
def gramShift {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - gramInv R

lemma one_add_mul_gramInv {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    (1 + R) * gramInv R = 1 := by
  have hnil : (-R) ^ m = 0 := by
    have hneg : IsStrictlyUpperTriangular (-R) := fun i j hij => by simp [hR i j hij]
    exact strictlyUpperTriangular_pow_dim_eq_zero hneg
  have hsum : gramInv R = ∑ b ∈ Finset.range m, (-R) ^ b := by
    rw [gramInv, Fin.sum_univ_eq_sum_range]
  have hgeom : (1 - (-R)) * (∑ b ∈ Finset.range m, (-R) ^ b) = 1 - (-R) ^ m := by
    have h1 := mul_geom_sum (-R) m
    calc (1 - (-R)) * ∑ b ∈ Finset.range m, (-R) ^ b
        = -(((-R) - 1) * ∑ b ∈ Finset.range m, (-R) ^ b) := by
            rw [← neg_mul, neg_sub]
      _ = -((-R) ^ m - 1) := by rw [h1]
      _ = 1 - (-R) ^ m := by abel
  rw [hsum]
  calc (1 + R) * ∑ b ∈ Finset.range m, (-R) ^ b
      = (1 - (-R)) * ∑ b ∈ Finset.range m, (-R) ^ b := by rw [sub_neg_eq_add]
    _ = 1 - (-R) ^ m := hgeom
    _ = 1 := by rw [hnil, sub_zero]

lemma gramInv_mul_one_add {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    gramInv R * (1 + R) = 1 := by
  have hcomm : Commute (1 + R) (gramInv R) := by
    rw [gramInv]
    refine Commute.sum_right _ _ _ fun b _ => ?_
    refine Commute.pow_right ?_ _
    exact (Commute.one_left (-R)).add_left (Commute.neg_right (Commute.refl R))
  rw [← hcomm.eq, one_add_mul_gramInv hR]

lemma gramShift_eq_mul_gramInv {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    gramShift R = R * gramInv R := by
  have h := one_add_mul_gramInv hR
  rw [add_mul, one_mul] at h
  rw [gramShift]
  exact eq_sub_of_add_eq' h |>.symm |> fun h' => by
    calc 1 - gramInv R = R * gramInv R := by
          have := eq_sub_of_add_eq' h
          exact this.symm

lemma gramShift_eq_gramInv_mul {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    gramShift R = gramInv R * R := by
  have h := gramInv_mul_one_add hR
  rw [mul_add, mul_one] at h
  rw [gramShift]
  exact (eq_sub_of_add_eq' h).symm

lemma gramShift_isStrictlyUpperTriangular {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    IsStrictlyUpperTriangular (gramShift R) := by
  rw [gramShift_eq_mul_gramInv hR, gramInv, Matrix.mul_sum]
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun b _ => isStrictlyUpperTriangular_mul_pow hR b i j hij

lemma gramShift_pow_dim_eq_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) :
    (gramShift R) ^ m = 0 :=
  strictlyUpperTriangular_pow_dim_eq_zero (gramShift_isStrictlyUpperTriangular hR)

/-- First column of `K = gramShift R` vanishes (`K e₀ = 0`). -/
lemma gramShift_col_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) (hm : 0 < m) (i : Fin m) :
    gramShift R i ⟨0, hm⟩ = 0 :=
  gramShift_isStrictlyUpperTriangular hR i ⟨0, hm⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- First column of `C = gramInv R` equals `e₀`. -/
lemma gramInv_col_zero {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : IsStrictlyUpperTriangular R) (hm : 0 < m) (i : Fin m) :
    gramInv R i ⟨0, hm⟩ = (1 : Matrix (Fin m) (Fin m) ℝ) i ⟨0, hm⟩ := by
  have h0 := gramShift_col_zero hR hm i
  simp [gramShift, sub_eq_zero] at h0
  exact h0.symm

end StrictlyUpperTriangular

section PaigeAndChenLift

/-- **Paige's triangular Gram identity** (`Paige 2009`, Theorem 2.1, used in manuscript Prop. 3.2):
if `Qᵀ * Q = 1 + R + Rᵀ` with `R` strictly upper triangular, then
`Cᵀ * Qᵀ * Q * C = 1 - Kᵀ * K`. -/
theorem paige_gram_identity {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsStrictlyUpperTriangular R)
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) :
    (gramInv R)ᵀ * (Qᵀ * Q) * gramInv R = 1 - (gramShift R)ᵀ * gramShift R := by
  set C := gramInv R
  set K := gramShift R
  have h1 : (1 + R) * C = 1 := one_add_mul_gramInv hR
  have h1t : Cᵀ * (1 + Rᵀ) = 1 := by
    have := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, Matrix.transpose_add] using this
  have hK : K = 1 - C := rfl
  have hKt : Kᵀ = 1 - Cᵀ := by simp [hK]
  have hsplit : Qᵀ * Q = (1 + R) + (1 + Rᵀ) - 1 := by
    rw [hGram]; abel
  calc Cᵀ * (Qᵀ * Q) * C
      = Cᵀ * ((1 + R) + (1 + Rᵀ) - 1) * C := by rw [hsplit]
    _ = Cᵀ * ((1 + R) * C) + (Cᵀ * (1 + Rᵀ)) * C - Cᵀ * C := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.mul_one, Matrix.mul_assoc Cᵀ (1 + R) C]
    _ = Cᵀ + C - Cᵀ * C := by rw [h1, h1t, Matrix.mul_one, Matrix.one_mul]
    _ = 1 - (1 - Cᵀ) * (1 - C) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
    _ = 1 - Kᵀ * K := by rw [hKt, hK]

/-- Universal bounds from Paige's Gram identity: `‖K‖ ≤ 1`, `‖C‖ ≤ 2`, `‖Q * C‖ ≤ 1`. -/
theorem paige_universal_bounds {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsStrictlyUpperTriangular R)
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) :
    ‖gramShift R‖ ≤ 1 ∧ ‖gramInv R‖ ≤ 2 ∧ ‖Q * gramInv R‖ ≤ 1 := by
  set C := gramInv R
  set K := gramShift R
  have hId := paige_gram_identity hR hGram
  have hQC_gram : (Q * C)ᵀ * (Q * C) = 1 - Kᵀ * K := by
    calc (Q * C)ᵀ * (Q * C) = Cᵀ * Qᵀ * (Q * C) := by rw [Matrix.transpose_mul]
      _ = Cᵀ * (Qᵀ * Q) * C := by simp only [Matrix.mul_assoc]
      _ = 1 - Kᵀ * K := hId
  have hK_psd : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - Kᵀ * K).PosSemidef := by
    rw [one_pow, one_smul, ← hQC_gram]
    simpa [conjTranspose_eq_transpose_real] using Matrix.posSemidef_conjTranspose_mul_self (Q * C)
  have hK_norm : ‖K‖ ≤ 1 := (l2_opNorm_le_iff_posSemidef zero_le_one).mpr hK_psd
  have hC_norm : ‖C‖ ≤ 2 := by
    have hC_eq : C = 1 - K := by dsimp only [K, C, gramShift]; abel
    rw [hC_eq]
    have h1_norm : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
      rw [l2_opNorm_le_iff_dotProduct zero_le_one]
      intro x; simp
    calc ‖(1 : Matrix (Fin m) (Fin m) ℝ) - K‖
        ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + ‖K‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1_norm hK_norm
      _ = 2 := by norm_num
  have hQC_psd : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - (Q * C)ᵀ * (Q * C)).PosSemidef := by
    rw [one_pow, one_smul, hQC_gram, sub_sub_cancel]
    simpa [conjTranspose_eq_transpose_real] using Matrix.posSemidef_conjTranspose_mul_self K
  have hQC_norm : ‖Q * C‖ ≤ 1 := (l2_opNorm_le_iff_posSemidef zero_le_one).mpr hQC_psd
  exact ⟨hK_norm, hC_norm, hQC_norm⟩

/-- Chen's stacked lift `U_+ = col(Q C, Q C K, …, Q C K^{m-1})` on `ℝ^{m × N}`. -/
def stackedLift {N m : ℕ} (Q : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m × Fin N) (Fin m) ℝ :=
  fun bi j => (Q * gramInv R * (gramShift R) ^ (bi.1 : ℕ)) bi.2 j

/-- Block-sum observation map `D_sum (x₀,…,x_{m-1}) = ∑ x_b`. -/
def blockSumMap (m N : ℕ) : Matrix (Fin N) (Fin m × Fin N) ℝ :=
  fun i bj => if i = bj.2 then 1 else 0

/-- Normalized diagonal isometry `J x = m^{-1/2} (x,…,x)`. -/
noncomputable def diagIsometry (m N : ℕ) : Matrix (Fin m × Fin N) (Fin N) ℝ :=
  fun bi j => if bi.2 = j then (Real.sqrt m)⁻¹ else 0

/-- `Jᵀ * J = I_N` for `m > 0`. -/
theorem diagIsometry_isometry {m N : ℕ} (hm : 0 < m) :
    (diagIsometry m N)ᵀ * diagIsometry m N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagIsometry, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hij : i = j
  · subst hij
    have hinner : ∀ b : Fin m,
        ∑ r : Fin N, (if (b, r).2 = i then (Real.sqrt m)⁻¹ else 0) *
          (if (b, r).2 = i then (Real.sqrt m)⁻¹ else 0) = ((Real.sqrt m)⁻¹) ^ 2 := by
      intro b
      dsimp only
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro r _ hri; simp [hri]
      · simp
    simp only [↓reduceIte, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hm_pos.le]
    field_simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · simp
    · simp
    · simp

/-- `D_sum = √m • Jᵀ`. -/
theorem blockSumMap_eq_sqrt_mul_diagIsometry {m N : ℕ} (hm : 0 < m) :
    blockSumMap m N = Real.sqrt m • (diagIsometry m N)ᵀ := by
  ext i bj
  have hsqrt : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  simp only [blockSumMap, Matrix.smul_apply, Matrix.transpose_apply, diagIsometry, smul_eq_mul]
  by_cases h : i = bj.2
  · simp [h, mul_inv_cancel₀ hsqrt]
  · have h' : bj.2 ≠ i := Ne.symm h
    simp [h, h']

/-- `‖D_sum‖ = √m` for `m > 0, N > 0`. -/
theorem blockSumMap_l2_opNorm {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ‖blockSumMap m N‖ = Real.sqrt m := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [blockSumMap_eq_sqrt_mul_diagIsometry hm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    l2_opNorm_transpose, l2_opNorm_eq_one_of_isometry (diagIsometry_isometry hm), mul_one]

/-- **Exact orthonormality of Chen's stacked lift** (Prop. 3.2): `U_+ᵀ * U_+ = I_m`. -/
theorem stackedLift_isometry {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsStrictlyUpperTriangular R)
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) :
    (stackedLift Q R)ᵀ * stackedLift Q R = 1 := by
  set C := gramInv R
  set K := gramShift R
  have hId := paige_gram_identity hR hGram
  have hblock : ∀ b : Fin m,
      (Q * C * K ^ (b : ℕ))ᵀ * (Q * C * K ^ (b : ℕ)) =
      (K ^ (b : ℕ))ᵀ * K ^ (b : ℕ) - (K ^ ((b : ℕ) + 1))ᵀ * K ^ ((b : ℕ) + 1) := by
    intro b
    calc (Q * C * K ^ (b : ℕ))ᵀ * (Q * C * K ^ (b : ℕ))
        = (K ^ (b : ℕ))ᵀ * (Cᵀ * (Qᵀ * Q) * C) * K ^ (b : ℕ) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (K ^ (b : ℕ))ᵀ * (1 - Kᵀ * K) * K ^ (b : ℕ) := by rw [hId]
      _ = (K ^ (b : ℕ))ᵀ * K ^ (b : ℕ) - (K ^ (b : ℕ))ᵀ * (Kᵀ * K) * K ^ (b : ℕ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = (K ^ (b : ℕ))ᵀ * K ^ (b : ℕ) - (K ^ ((b : ℕ) + 1))ᵀ * K ^ ((b : ℕ) + 1) := by
            have hpow : K ^ ((b : ℕ) + 1) = K * K ^ (b : ℕ) := pow_succ' K (b : ℕ)
            rw [hpow, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
  have hsum_eq : (stackedLift Q R)ᵀ * stackedLift Q R =
      ∑ b : Fin m, (Q * C * K ^ (b : ℕ))ᵀ * (Q * C * K ^ (b : ℕ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedLift, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  simp_rw [hblock]
  rw [Fin.sum_univ_eq_sum_range (f := fun b => (K ^ b)ᵀ * K ^ b - (K ^ (b + 1))ᵀ * K ^ (b + 1))]
  rw [Finset.sum_range_sub' (f := fun b => (K ^ b)ᵀ * K ^ b)]
  have hnil : K ^ m = 0 := gramShift_pow_dim_eq_zero hR
  simp [hnil]

/-- **Exact block-sum recovery** (Prop. 3.2): `D_sum * U_+ = Q`. -/
theorem stackedLift_blockSum_recovery {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsStrictlyUpperTriangular R) :
    blockSumMap m N * stackedLift Q R = Q := by
  set C := gramInv R
  set K := gramShift R
  have hsum : blockSumMap m N * stackedLift Q R = Q * C * ∑ b : Fin m, K ^ (b : ℕ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ b : Fin m,
        ∑ r : Fin N, blockSumMap m N i (b, r) * stackedLift Q R (b, r) j =
          (Q * C * K ^ (b : ℕ)) i j := by
      intro b
      simp only [blockSumMap, stackedLift]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro r _ hri
        have : i ≠ r := hri.symm
        simp [this]
      · simp
    simp_rw [hinner]
    rw [Matrix.mul_sum, Matrix.sum_apply]
  have hgeom : (1 - K) * ∑ b : Fin m, K ^ (b : ℕ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (f := fun b => K ^ b)]
    have hnil : K ^ m = 0 := gramShift_pow_dim_eq_zero hR
    have h1 := mul_geom_sum K m
    calc (1 - K) * ∑ b ∈ Finset.range m, K ^ b
        = -((K - 1) * ∑ b ∈ Finset.range m, K ^ b) := by rw [← neg_mul, neg_sub]
      _ = -(K ^ m - 1) := by rw [h1]
      _ = 1 := by rw [hnil]; abel
  have h1K : (1 - K : Matrix (Fin m) (Fin m) ℝ) = C := by
    dsimp only [K, C, gramShift]; abel
  rw [h1K] at hgeom
  rw [hsum, Matrix.mul_assoc, hgeom, Matrix.mul_one]

/-- First column of `U_+` is `col(q₁, 0, …, 0)`. -/
theorem stackedLift_first_col {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsStrictlyUpperTriangular R) (hm : 0 < m)
    (b : Fin m) (i : Fin N) :
    stackedLift Q R (b, i) ⟨0, hm⟩ = if (b : ℕ) = 0 then Q i ⟨0, hm⟩ else 0 := by
  simp only [stackedLift]
  by_cases hb : (b : ℕ) = 0
  · rw [hb, pow_zero, Matrix.mul_one, Matrix.mul_apply]
    simp only [↓reduceIte]
    have hC0 : ∀ l : Fin m, gramInv R l ⟨0, hm⟩ = if l = ⟨0, hm⟩ then 1 else 0 := fun l => by
      simpa [Matrix.one_apply] using gramInv_col_zero hR hm l
    simp [hC0]
  · simp only [hb, ↓reduceIte]
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hb
    rw [hp, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [gramShift_col_zero hR hm l, mul_zero]

/-- Multi-sheet block-diagonal core operator `A₀ = I_m ⊗ A`. -/
def coreLift (m : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ :=
  fun bi bj => if bi.1 = bj.1 then A bi.2 bj.2 else 0

lemma coreLift_isHermitian {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (coreLift m A).IsHermitian := by
  ext bi bj
  simp only [Matrix.conjTranspose_apply, coreLift, star_trivial]
  by_cases h : bj.1 = bi.1
  · have hAij := congrFun (congrFun hA.eq bj.2) bi.2
    simp only [h, ↓reduceIte]
    simpa [Matrix.conjTranspose_apply] using hAij.symm
  · have h' : ¬ bi.1 = bj.1 := Ne.symm h
    simp only [h, h', ↓reduceIte]

lemma coreLift_intertwines_blockSum {m N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    blockSumMap m N * coreLift m A = A * blockSumMap m N := by
  ext i bj
  simp only [Matrix.mul_apply, blockSumMap, coreLift]
  rw [Fintype.sum_prod_type]
  have hL : ∑ b : Fin m, ∑ r : Fin N, (if i = r then (1 : ℝ) else 0) *
      (if b = bj.1 then A r bj.2 else 0) = A i bj.2 := by
    simp
  have hR : ∑ r : Fin N, A i r * (if r = bj.2 then (1 : ℝ) else 0) = A i bj.2 := by
    simp
  exact hL.trans hR.symm

lemma coreLift_intertwines_diagIsometry {m N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    coreLift m A * diagIsometry m N = diagIsometry m N * A := by
  ext bi j
  simp only [Matrix.mul_apply, coreLift, diagIsometry]
  rw [Fintype.sum_prod_type]
  have hL : ∑ b : Fin m, ∑ r : Fin N,
      (if bi.1 = b then A bi.2 r else 0) * (if r = j then (Real.sqrt m)⁻¹ else 0) =
      A bi.2 j * (Real.sqrt m)⁻¹ := by
    simp
  have hR : ∑ r : Fin N, (if bi.2 = r then (Real.sqrt m)⁻¹ else 0) * A r j =
      (Real.sqrt m)⁻¹ * A bi.2 j := by
    simp
  rw [hL, hR, mul_comm]

/-- Canonical inclusion `J_k = col(I_k, 0) : ℝ^k → ℝ^{k+1}`. -/
def prefixInclusion (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

lemma prefixInclusion_isometry (k : ℕ) :
    (prefixInclusion k)ᵀ * prefixInclusion k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixInclusion, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (Fin.castSucc i)]
    · simp
    · intro b _ hb
      have hne : (b : ℕ) ≠ (i : ℕ) := by
        intro h; apply hb; exact Fin.ext h
      simp [hne]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.symm.trans h2)) hij
    · simp
    · simp
    · simp

/-- **Symmetry of the compressed lifted residual** `G = Uᵀ E = Uᵀ A₀ U - T_k` (Prop. 3.2). -/
theorem compressedResidual_isHermitian {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {U_plus : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1)) ℝ}
    (hU_iso : U_plusᵀ * U_plus = 1)
    {T_under : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {T_k : Matrix (Fin k) (Fin k) ℝ} (hTk : T_k.IsHermitian)
    (hTop : (prefixInclusion k)ᵀ * T_under = T_k) :
    let U := U_plus * prefixInclusion k
    let E := coreLift (k + 1) A * U - U_plus * T_under
    (Uᵀ * E).IsHermitian := by
  intro U E
  have hG_eq : Uᵀ * E = Uᵀ * coreLift (k + 1) A * U - T_k := by
    have hUU : Uᵀ * U_plus = (prefixInclusion k)ᵀ := by
      calc Uᵀ * U_plus = (prefixInclusion k)ᵀ * U_plusᵀ * U_plus := by
              simp only [U, Matrix.transpose_mul]
        _ = (prefixInclusion k)ᵀ * (U_plusᵀ * U_plus) := by rw [Matrix.mul_assoc]
        _ = (prefixInclusion k)ᵀ := by rw [hU_iso, Matrix.mul_one]
    calc Uᵀ * E = Uᵀ * (coreLift (k + 1) A * U) - Uᵀ * (U_plus * T_under) := by
            rw [Matrix.mul_sub]
      _ = Uᵀ * coreLift (k + 1) A * U - (Uᵀ * U_plus) * T_under := by
            rw [← Matrix.mul_assoc Uᵀ (coreLift (k + 1) A) U, ← Matrix.mul_assoc Uᵀ U_plus T_under]
      _ = Uᵀ * coreLift (k + 1) A * U - T_k := by
            rw [hUU, hTop]
  rw [hG_eq]
  have h1 : (Uᵀ * coreLift (k + 1) A * U).IsHermitian := by
    have hA0 := coreLift_isHermitian (m := k + 1) hA
    ext i j
    have hAt : (coreLift (k + 1) A)ᵀ = coreLift (k + 1) A := by
      simpa [conjTranspose_eq_transpose_real] using hA0.eq
    have htr : (Uᵀ * coreLift (k + 1) A * U)ᵀ = Uᵀ * coreLift (k + 1) A * U := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hAt]
    simpa [conjTranspose_eq_transpose_real] using congrFun (congrFun htr i) j
  exact h1.sub hTk

end PaigeAndChenLift

section ExchangeAndLocalBound

/-- Exact Appendix B sum-of-squares identity:
`∑_{r=0}^{k-1} (2r + 1)^2 + k^2 = k (4k^2 + 3k - 1) / 3`. -/
theorem odd_sq_plus_sq_sum (k : ℕ) :
    (∑ r ∈ Finset.range k, ((2 * (r : ℝ) + 1) ^ 2)) + (k : ℝ) ^ 2 =
      (k : ℝ) * (4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- Recursive exchange matrices `D₀ = 0`, `D_{r+1} = D_r K_k + K_k^r L_M` (Appendix B). -/
def exchangeMatrix {k : ℕ} (K_k L_M : Matrix (Fin k) (Fin k) ℝ) :
    ℕ → Matrix (Fin k) (Fin k) ℝ
  | 0 => 0
  | r + 1 => exchangeMatrix K_k L_M r * K_k + K_k ^ r * L_M

/-- Inductive operator-norm bound `‖D_r‖ ≤ 4 r ‖M‖` when `‖K_k‖ ≤ 1` and `‖L_M‖ ≤ 4 ‖M‖`. -/
theorem exchangeMatrix_norm_le {k : ℕ} {K_k L_M : Matrix (Fin k) (Fin k) ℝ}
    (hK : ‖K_k‖ ≤ 1) {mu : ℝ} (hL : ‖L_M‖ ≤ 4 * mu) (hmu : 0 ≤ mu) :
    ∀ r : ℕ, ‖exchangeMatrix K_k L_M r‖ ≤ 4 * (r : ℝ) * mu := by
  have hKpow : ∀ t : ℕ, ‖K_k ^ t‖ ≤ 1 := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, l2_opNorm_le_iff_dotProduct zero_le_one]
      intro x; simp
    | succ s ihs =>
      calc ‖K_k ^ (s + 1)‖ = ‖K_k ^ s * K_k‖ := by rw [pow_succ]
        _ ≤ ‖K_k ^ s‖ * ‖K_k‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul ihs hK (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  intro r
  induction r with
  | zero => simp [exchangeMatrix]
  | succ r ih =>
    rw [exchangeMatrix]
    calc ‖exchangeMatrix K_k L_M r * K_k + K_k ^ r * L_M‖
        ≤ ‖exchangeMatrix K_k L_M r * K_k‖ + ‖K_k ^ r * L_M‖ := norm_add_le _ _
      _ ≤ ‖exchangeMatrix K_k L_M r‖ * ‖K_k‖ + ‖K_k ^ r‖ * ‖L_M‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ (4 * (r : ℝ) * mu) * 1 + 1 * (4 * mu) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul ih hK (norm_nonneg _) (by positivity)
            · exact mul_le_mul (hKpow r) hL (norm_nonneg _) zero_le_one
      _ = 4 * ((r + 1 : ℕ) : ℝ) * mu := by push_cast; ring

/-- Exact commutator exchange identity `T_under K_k^r - K^r T_under = J_k D_r` (Appendix B),
assuming the one-step commutator `T_under K_k - K T_under = J_k L_M` and `K J_k = J_k K_k`. -/
theorem commutator_exchange_identity {k : ℕ}
    {T_under : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {K : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {K_k L_M : Matrix (Fin k) (Fin k) ℝ}
    (hstep : T_under * K_k - K * T_under = prefixInclusion k * L_M)
    (hKJ : K * prefixInclusion k = prefixInclusion k * K_k) :
    ∀ r : ℕ, T_under * K_k ^ r - K ^ r * T_under = prefixInclusion k * exchangeMatrix K_k L_M r := by
  have hKpowJ : ∀ t : ℕ, K ^ t * prefixInclusion k = prefixInclusion k * K_k ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ s ihs =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hKJ, ← Matrix.mul_assoc, ihs, Matrix.mul_assoc]
  intro r
  induction r with
  | zero => simp [exchangeMatrix]
  | succ r ih =>
    rw [exchangeMatrix, Matrix.mul_add, ← Matrix.mul_assoc, ← ih, ← Matrix.mul_assoc, ← hKpowJ r]
    rw [pow_succ, pow_succ]
    calc T_under * (K_k ^ r * K_k) - (K ^ r * K) * T_under
        = (T_under * K_k ^ r - K ^ r * T_under) * K_k + K ^ r * (T_under * K_k - K * T_under) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = (T_under * K_k ^ r - K ^ r * T_under) * K_k + K ^ r * (prefixInclusion k * L_M) := by
            rw [hstep]
      _ = (T_under * K_k ^ r - K ^ r * T_under) * K_k + K ^ r * prefixInclusion k * L_M := by
            rw [Matrix.mul_assoc]

/-- `r`-th `N × k` block slice of a stacked `(Fin m × Fin N) × Fin k` matrix. -/
def blockSlice {N m k : ℕ} (E : Matrix (Fin m × Fin N) (Fin k) ℝ) (r : Fin m) :
    Matrix (Fin N) (Fin k) ℝ :=
  Matrix.of fun i j => E (r, i) j

/-- Minkowski / stacked-block norm bound for the explicit local certificate eq. (3.5):
if block `r < k` of `E` has norm at most `2 * √k * f + 4 * (2r + 1) * √k * μ` and
block `k` has norm at most `4 * k * √k * μ`, then
`‖E‖ ≤ 2 * k * f + 4 * k * √((4k^2 + 3k - 1)/3) * μ`. -/
theorem local_certificate_from_block_norms {N k : ℕ}
    {E : Matrix (Fin (k + 1) × Fin N) (Fin k) ℝ}
    {f mu : ℝ} (hf : 0 ≤ f) (hmu : 0 ≤ mu)
    (hblock_lt : ∀ r : Fin (k + 1), (r : ℕ) < k →
      ‖blockSlice E r‖ ≤
        2 * Real.sqrt k * f + 4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu)
    (hblock_last :
      ‖blockSlice E (Fin.last k)‖ ≤
        4 * (k : ℝ) * Real.sqrt k * mu) :
    ‖E‖ ≤ 2 * (k : ℝ) * f +
      4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * mu := by
  set a : Fin (k + 1) → ℝ := fun r => if (r : ℕ) < k then 2 * Real.sqrt k * f else 0
  set b : Fin (k + 1) → ℝ := fun r =>
    if (r : ℕ) < k then 4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu
    else 4 * (k : ℝ) * Real.sqrt k * mu
  have hA_nonneg : ∀ r, 0 ≤ a r := fun r => by
    simp only [a]; split_ifs <;> positivity
  have hB_nonneg : ∀ r, 0 ≤ b r := fun r => by
    simp only [b]; split_ifs <;> positivity
  have hA_sum : ∑ r : Fin (k + 1), (a r) ^ 2 = (2 * (k : ℝ) * f) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : a (Fin.last k) = 0 := by simp [a]
    rw [hlast, zero_pow two_ne_zero, add_zero]
    have hlt : ∀ r : Fin k, a (Fin.castSucc r) = 2 * Real.sqrt k * f := fun r => by
      simp [a, r.isLt]
    simp_rw [hlt]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  have hB_sum : ∑ r : Fin (k + 1), (b r) ^ 2 =
      (4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * mu) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : b (Fin.last k) = 4 * (k : ℝ) * Real.sqrt k * mu := by simp [b]
    have hlt : ∀ r : Fin k, b (Fin.castSucc r) = 4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu :=
      fun r => by simp [b, r.isLt]
    rw [hlast]
    simp_rw [hlt]
    have hfactor : ∑ r : Fin k, (4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu) ^ 2 +
        (4 * (k : ℝ) * Real.sqrt k * mu) ^ 2 =
        16 * (k : ℝ) * mu ^ 2 *
          ((∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) ^ 2) + (k : ℝ) ^ 2) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun r => (4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu) ^ 2)]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        calc (4 * (2 * (r : ℝ) + 1) * Real.sqrt k * mu) ^ 2
            = 16 * Real.sqrt k ^ 2 * mu ^ 2 * (2 * (r : ℝ) + 1) ^ 2 := by ring
          _ = 16 * (k : ℝ) * mu ^ 2 * (2 * (r : ℝ) + 1) ^ 2 := by rw [hsq]
      · have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        calc (4 * (k : ℝ) * Real.sqrt k * mu) ^ 2
            = 16 * Real.sqrt k ^ 2 * mu ^ 2 * (k : ℝ) ^ 2 := by ring
          _ = 16 * (k : ℝ) * mu ^ 2 * (k : ℝ) ^ 2 := by rw [hsq]
    rw [hfactor, odd_sq_plus_sq_sum]
    cases k with
    | zero => simp
    | succ k' =>
      have hnonneg : 0 ≤ (4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3 := by
        have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
        nlinarith
      have hsq : Real.sqrt ((4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3) ^ 2 =
          (4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3 :=
        Real.sq_sqrt hnonneg
      calc 16 * ((k' + 1 : ℕ) : ℝ) * mu ^ 2 *
            (((k' + 1 : ℕ) : ℝ) * (4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3)
          = 16 * ((k' + 1 : ℕ) : ℝ) ^ 2 *
              ((4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3) * mu ^ 2 := by ring
        _ = 16 * ((k' + 1 : ℕ) : ℝ) ^ 2 *
              Real.sqrt ((4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3) ^ 2 * mu ^ 2 := by
            rw [hsq]
        _ = (4 * ((k' + 1 : ℕ) : ℝ) *
              Real.sqrt ((4 * ((k' + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k' + 1 : ℕ) : ℝ) - 1) / 3) * mu) ^ 2 := by
            ring
  set A_tot := 2 * (k : ℝ) * f
  set B_tot := 4 * (k : ℝ) * Real.sqrt ((4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1) / 3) * mu
  have hAtot : 0 ≤ A_tot := by positivity
  have hBtot : 0 ≤ B_tot := by positivity
  rw [l2_opNorm_le_iff_dotProduct (add_nonneg hAtot hBtot)]
  intro x
  have hsumE : (E *ᵥ x) ⬝ᵥ (E *ᵥ x) =
      ∑ r : Fin (k + 1), ((blockSlice E r *ᵥ x) ⬝ᵥ (blockSlice E r *ᵥ x)) := by
    rw [dotProduct_self_eq_sum_sq, Fintype.sum_prod_type]
    congr 1; ext r
    rw [dotProduct_self_eq_sum_sq]
    rfl
  rw [hsumE]
  have hstep : ∀ r : Fin (k + 1),
      ((blockSlice E r *ᵥ x) ⬝ᵥ (blockSlice E r *ᵥ x)) ≤
      (a r + b r) ^ 2 * (x ⬝ᵥ x) := by
    intro r
    have hbr : ‖blockSlice E r‖ ≤ a r + b r := by
      by_cases hr : (r : ℕ) < k
      · simpa [a, b, hr] using hblock_lt r hr
      · have hrlast : r = Fin.last k := by
          ext; change (r : ℕ) = k; omega
        subst hrlast
        simpa [a, b] using hblock_last
    exact (l2_opNorm_le_iff_dotProduct (add_nonneg (hA_nonneg r) (hB_nonneg r))).mp hbr x
  have hmink : ∑ r : Fin (k + 1), (a r + b r) ^ 2 ≤ (A_tot + B_tot) ^ 2 := by
    have hcs : (∑ r : Fin (k + 1), a r * b r) ^ 2 ≤
        (∑ r : Fin (k + 1), (a r) ^ 2) * (∑ r : Fin (k + 1), (b r) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hcs' : ∑ r : Fin (k + 1), a r * b r ≤ A_tot * B_tot := by
      rw [hA_sum, hB_sum, ← mul_pow] at hcs
      exact le_of_sq_le_sq hcs (mul_nonneg hAtot hBtot)
    have hexp : ∑ r : Fin (k + 1), (a r + b r) ^ 2 =
        (∑ r : Fin (k + 1), (a r) ^ 2) + 2 * (∑ r : Fin (k + 1), a r * b r) +
        (∑ r : Fin (k + 1), (b r) ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hexp, hA_sum, hB_sum]
    nlinarith
  calc ∑ r : Fin (k + 1), ((blockSlice E r *ᵥ x) ⬝ᵥ (blockSlice E r *ᵥ x))
      ≤ ∑ r : Fin (k + 1), (a r + b r) ^ 2 * (x ⬝ᵥ x) := Finset.sum_le_sum fun r _ => hstep r
    _ = (∑ r : Fin (k + 1), (a r + b r) ^ 2) * (x ⬝ᵥ x) := by rw [Finset.sum_mul]
    _ ≤ (A_tot + B_tot) ^ 2 * (x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_right hmink (by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ExchangeAndLocalBound

end PlatosCave
