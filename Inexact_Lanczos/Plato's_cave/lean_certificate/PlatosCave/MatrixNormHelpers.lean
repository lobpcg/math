module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# MatrixNormHelpers

Reusable Euclidean `L2` operator-norm, Kronecker-core, and spectral-enclosure lemmas
for real matrices, supporting the formal certificates for
*Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PlatosCave

section RealL2Norm

/-- Real dot product equals the sum of squared entries. -/
lemma dotProduct_self_eq_sum_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    x ⬝ᵥ x = ∑ i : n, (x i) ^ 2 := by
  simp [dotProduct, sq]

/-- Squared Euclidean norm of `toLp 2 x` equals `x ⬝ᵥ x`. -/
lemma norm_toLp_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct_self_eq_sum_sq]
  simp

/-- For real matrices, `Aᴴ = Aᵀ`. -/
@[simp]
lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp

/-- `(A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x)`. -/
lemma dotProduct_mulVec_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Transpose preserves the real Euclidean L2 operator norm. -/
lemma l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_real]
  exact Matrix.l2_opNorm_conjTranspose A

/-- `‖Aᵀ * A‖ = ‖A‖ ^ 2` for real matrices. -/
lemma l2_opNorm_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  rw [sq, ← conjTranspose_eq_transpose_real]
  exact Matrix.l2_opNorm_conjTranspose_mul_self A

/-- `‖A * Aᵀ‖ = ‖A‖ ^ 2` for real matrices. -/
lemma l2_opNorm_self_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
  have h := l2_opNorm_transpose_mul_self Aᵀ
  simpa [l2_opNorm_transpose] using h

/-- Quadratic-form characterization of the Euclidean L2 operator norm bound `‖A‖ ≤ c`. -/
lemma l2_opNorm_le_iff_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : n → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x) := by
  constructor
  · intro hA x
    have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
    have h2 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h3 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 ≤
        (c * ‖WithLp.toLp 2 x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, norm_toLp_sq] at h3
    simpa [EuclideanSpace.equiv, norm_toLp_sq] using h3
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    have hx := h (WithLp.ofLp x)
    have hsq : ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
      rw [mul_pow, norm_toLp_sq]
      have hxnorm : ‖x‖ ^ 2 = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp x) := by
        simpa using norm_toLp_sq (WithLp.ofLp x)
      rw [hxnorm]
      exact hx
    exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg x))

/-- `‖A‖ ≤ c` iff `c^2 • 1 - Aᵀ * A` is positive semidefinite (for `c ≥ 0`). -/
lemma l2_opNorm_le_iff_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ (c ^ 2 • (1 : Matrix n n ℝ) - Aᵀ * A).PosSemidef := by
  rw [l2_opNorm_le_iff_dotProduct hc, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · simp [Matrix.IsHermitian]
    · have h2 : x ⬝ᵥ ((c ^ 2 • (1 : Matrix n n ℝ) - Aᵀ * A) *ᵥ x) =
          c ^ 2 * (x ⬝ᵥ x) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_self]
      simp only [star_trivial]
      linarith [h x]
  · intro ⟨_, hpsd⟩ x
    have h0 := hpsd x
    have h2 : x ⬝ᵥ ((c ^ 2 • (1 : Matrix n n ℝ) - Aᵀ * A) *ᵥ x) =
        c ^ 2 * (x ⬝ᵥ x) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_self]
    simp only [star_trivial] at h0
    linarith

/-- Any matrix `U` with `Uᵀ * U = 1` preserves Euclidean vector lengths. -/
lemma isometry_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (x : n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec_self, hU, Matrix.one_mulVec]

/-- Any isometry `U` (`Uᵀ * U = 1`) has operator norm at most `1`. -/
lemma l2_opNorm_le_one_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  rw [l2_opNorm_le_iff_dotProduct zero_le_one]
  intro x
  rw [isometry_dotProduct hU, one_pow, one_mul]

/-- Any isometry `U` (`Uᵀ * U = 1`) on a nonempty domain has operator norm `1`. -/
lemma l2_opNorm_eq_one_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) : ‖U‖ = 1 := by
  apply le_antisymm (l2_opNorm_le_one_of_isometry hU)
  have h1 : (1 : ℝ) ≤ ‖(1 : Matrix n n ℝ)‖ := by
    have hdiag : (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ : n => (1 : ℝ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    obtain ⟨i0⟩ := ‹Nonempty n›
    have h0 : ‖(1 : ℝ)‖ ≤ ‖(fun _ : n => (1 : ℝ))‖ :=
      norm_le_pi_norm (fun _ : n => (1 : ℝ)) i0
    simpa only [norm_one] using h0
  have hsq : ‖U‖ ^ 2 = ‖(1 : Matrix n n ℝ)‖ := by
    rw [← hU, l2_opNorm_transpose_mul_self]
  nlinarith [norm_nonneg U]

/-- Left multiplication by an isometry preserves the L2 operator norm. -/
lemma l2_opNorm_isometry_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (X : Matrix n l ℝ) :
    ‖U * X‖ = ‖X‖ := by
  have hsq : ‖U * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← l2_opNorm_transpose_mul_self, ← l2_opNorm_transpose_mul_self]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U X, hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right multiplication by the transpose of an isometry preserves the L2 operator norm. -/
lemma l2_opNorm_mul_isometry_transpose {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq m] [DecidableEq n] [DecidableEq l]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (X : Matrix l n ℝ) :
    ‖X * Uᵀ‖ = ‖X‖ := by
  rw [← l2_opNorm_transpose (X * Uᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    l2_opNorm_isometry_mul hU, l2_opNorm_transpose]

/-- Real symmetric spectral decomposition `M = U * diagonal (hM.eigenvalues) * Uᵀ`
with orthogonal `U`. -/
lemma real_symm_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix n n ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  refine ⟨hM.eigenvectorUnitary.1, ?_, ?_, ?_⟩
  · have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  · have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  · have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [Function.comp_def] using h

/-- Eigenvector column of the orthogonal spectral basis `U` satisfies `M *ᵥ v = λᵢ • v`. -/
lemma real_symm_eigenvector_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M U : Matrix n n ℝ} {ev : n → ℝ}
    (hU_left : Uᵀ * U = 1) (hM_eq : M = U * Matrix.diagonal ev * Uᵀ) (i : n) :
    M *ᵥ (U *ᵥ Pi.single i 1) = ev i • (U *ᵥ Pi.single i 1) := by
  have h1 : Uᵀ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
  calc M *ᵥ (U *ᵥ Pi.single i 1)
      = U *ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ (U *ᵥ Pi.single i 1))) := by
          rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = U *ᵥ (Matrix.diagonal ev *ᵥ Pi.single i 1) := by rw [h1]
    _ = U *ᵥ (ev i • Pi.single i 1) := by
          congr 1; ext j
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with h
          · simp [h]
          · simp
    _ = ev i • (U *ᵥ Pi.single i 1) := by rw [Matrix.mulVec_smul]

/-- For a real symmetric matrix `M`, `‖M‖ ≤ c` iff `|x ⬝ᵥ (M *ᵥ x)| ≤ c * (x ⬝ᵥ x)` for all `x`. -/
lemma l2_opNorm_le_of_rayleigh {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hray : ∀ x : n → ℝ, |x ⬝ᵥ (M *ᵥ x)| ≤ c * (x ⬝ᵥ x)) :
    ‖M‖ ≤ c := by
  rw [l2_opNorm_le_iff_posSemidef hc]
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_real] using hM.eq
  rw [hMt]
  obtain ⟨U, hU_left, hU_right, hM_eq⟩ := real_symm_spectral_decomp hM
  have heig : ∀ i : n, |hM.eigenvalues i| ≤ c := by
    intro i
    set v : n → ℝ := U *ᵥ Pi.single i 1
    have hv_norm : v ⬝ᵥ v = 1 := by
      rw [isometry_dotProduct hU_left]
      simp [dotProduct, Pi.single_apply]
    have hMv : M *ᵥ v = hM.eigenvalues i • v :=
      real_symm_eigenvector_mulVec hU_left hM_eq i
    have hri := hray v
    rw [hMv, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hri
    exact hri
  have hdiag_psd : (Matrix.diagonal (fun i : n => c ^ 2 - (hM.eigenvalues i) ^ 2)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hsq : (hM.eigenvalues i) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    linarith
  have hconj : c ^ 2 • (1 : Matrix n n ℝ) - M * M =
      U * Matrix.diagonal (fun i : n => c ^ 2 - (hM.eigenvalues i) ^ 2) * Uᵀ := by
    have hM2 : M * M = U * Matrix.diagonal (fun i => (hM.eigenvalues i) ^ 2) * Uᵀ := by
      calc M * M = (U * Matrix.diagonal hM.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal hM.eigenvalues * Uᵀ) := by
              conv_lhs => rw [hM_eq]
        _ = U * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hM.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues) * Uᵀ := by
              rw [hU_left, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hM.eigenvalues i) ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [sq]
    have h1 : c ^ 2 • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n => c ^ 2) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : n => c ^ 2) = c ^ 2 • (1 : Matrix n n ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_right]
    rw [h1, hM2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hconj]
  simpa [conjTranspose_eq_transpose_real] using hdiag_psd.mul_mul_conjTranspose_same U

/-- Every eigenvalue of a real symmetric matrix `M` is bounded by `‖M‖`. -/
lemma abs_eigenvalue_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (i : n) :
    |hM.eigenvalues i| ≤ ‖M‖ := by
  obtain ⟨U, hU_left, _, hM_eq⟩ := real_symm_spectral_decomp hM
  set v : n → ℝ := U *ᵥ Pi.single i 1
  have hv_norm : v ⬝ᵥ v = 1 := by
    rw [isometry_dotProduct hU_left]
    simp [dotProduct, Pi.single_apply]
  have hMv : M *ᵥ v = hM.eigenvalues i • v :=
    real_symm_eigenvector_mulVec hU_left hM_eq i
  have hnorm := (l2_opNorm_le_iff_dotProduct (norm_nonneg M)).mp le_rfl v
  rw [hMv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv_norm, mul_one, mul_one] at hnorm
  have hsq : |hM.eigenvalues i| ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [sq_abs, sq]; exact hnorm
  exact le_of_sq_le_sq hsq (norm_nonneg M)

/-- Weyl spectral enclosure: if `A` and `B` are real symmetric with `‖B - A‖ ≤ δ`,
then every eigenvalue `θ` of `B` lies within `δ` of some eigenvalue of `A`. -/
lemma weyl_eigenvalue_enclosure {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ : ℝ} (hδ : ‖B - A‖ ≤ δ) (i : n) :
    ∃ j : n, |hB.eigenvalues i - hA.eigenvalues j| ≤ δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set θ := hB.eigenvalues i
  obtain ⟨U_B, hUB_left, _, hB_eq⟩ := real_symm_spectral_decomp hB
  set v : n → ℝ := U_B *ᵥ Pi.single i 1
  have hv_norm : v ⬝ᵥ v = 1 := by
    rw [isometry_dotProduct hUB_left]
    simp [dotProduct, Pi.single_apply]
  have hBv : B *ᵥ v = θ • v :=
    real_symm_eigenvector_mulVec hUB_left hB_eq i
  have hres : ((A - θ • (1 : Matrix n n ℝ)) *ᵥ v) ⬝ᵥ ((A - θ • (1 : Matrix n n ℝ)) *ᵥ v) ≤ δ ^ 2 := by
    have hdiff : (A - θ • (1 : Matrix n n ℝ)) *ᵥ v = -((B - A) *ᵥ v) := by
      ext r
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hBv]
    rw [hdiff, neg_dotProduct, dotProduct_neg, neg_neg]
    have hbound := (l2_opNorm_le_iff_dotProduct hδ0).mp hδ v
    simpa [hv_norm] using hbound
  obtain ⟨U_A, hUA_left, hUA_right, hA_eq⟩ := real_symm_spectral_decomp hA
  set c : n → ℝ := U_Aᵀ *ᵥ v
  have hc_sum : ∑ j : n, (c j) ^ 2 = 1 := by
    rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUA_right), hv_norm]
  have hres_eq : ((A - θ • (1 : Matrix n n ℝ)) *ᵥ v) ⬝ᵥ ((A - θ • (1 : Matrix n n ℝ)) *ᵥ v) =
      ∑ j : n, (hA.eigenvalues j - θ) ^ 2 * (c j) ^ 2 := by
    have hvec : (A - θ • (1 : Matrix n n ℝ)) *ᵥ v =
        U_A *ᵥ (fun j => (hA.eigenvalues j - θ) * c j) := by
      have h1 : U_A *ᵥ c = v := by rw [Matrix.mulVec_mulVec, hUA_right, Matrix.one_mulVec]
      calc (A - θ • (1 : Matrix n n ℝ)) *ᵥ v
          = A *ᵥ v - θ • v := by simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        _ = U_A *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c) - θ • (U_A *ᵥ c) := by
              have hAv : A *ᵥ v = U_A *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c) := by
                conv_lhs => rw [hA_eq]
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
              rw [hAv, h1]
        _ = U_A *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c - θ • c) := by
              rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = U_A *ᵥ (fun j => (hA.eigenvalues j - θ) * c j) := by
              congr 1; ext j; simp [Matrix.mulVec_diagonal, sub_mul]
    rw [hvec, isometry_dotProduct hUA_left, dotProduct_self_eq_sum_sq]
    congr 1; ext j; ring
  rw [hres_eq] at hres
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ j : n, δ ^ 2 * (c j) ^ 2 < ∑ j : n, (hA.eigenvalues j - θ) ^ 2 * (c j) ^ 2 := by
    have hex : ∃ j : n, 0 < (c j) ^ 2 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j : n, (c j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (sq_nonneg _)
      linarith
    refine Finset.sum_lt_sum (fun j _ => ?_) ?_
    · have hj := hnone j
      have hsq : δ ^ 2 < (hA.eigenvalues j - θ) ^ 2 := by
        rw [abs_sub_comm] at hj
        rw [← sq_abs (hA.eigenvalues j - θ)]
        exact pow_lt_pow_left₀ hj hδ0 (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq.le (sq_nonneg _)
    · obtain ⟨j0, hj0⟩ := hex
      refine ⟨j0, Finset.mem_univ j0, ?_⟩
      have hj := hnone j0
      have hsq : δ ^ 2 < (hA.eigenvalues j0 - θ) ^ 2 := by
        rw [abs_sub_comm] at hj
        rw [← sq_abs (hA.eigenvalues j0 - θ)]
        exact pow_lt_pow_left₀ hj hδ0 (by norm_num)
      exact mul_lt_mul_of_pos_right hsq hj0
  rw [← Finset.mul_sum, hc_sum, mul_one] at hstrict
  linarith

end RealL2Norm

end PlatosCave
