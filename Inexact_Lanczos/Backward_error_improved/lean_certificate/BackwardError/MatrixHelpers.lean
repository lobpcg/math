module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MatrixHelpers

Reusable Euclidean `ℓ²` operator-norm, Frobenius-norm, trace/Loewner-order, symmetric square-root,
`EuclideanSpace` linear-map bridge, sorted eigenvalue (`eigenvalues₀`), sorted singular-value,
and Courant–Fischer / Weyl perturbation lemmas for real matrices, supporting the Lean 4 formal
certificate suite for
*Two-Sided Bounds on Minimal Lifted Backward Errors and Bright--Dark Geometry of Lanczos Ghost Clusters*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace BigOperators

namespace BackwardError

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

lemma norm_sq_eq_dotProduct {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  simpa using norm_toLp_sq x.ofLp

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

/-- `(A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y)` for real matrices. -/
lemma mulVec_dotProduct_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Transpose preserves the real Euclidean `ℓ²` operator norm. -/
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

/-- Quadratic-form characterization of the Euclidean `ℓ²` operator norm bound `‖A‖ ≤ c`. -/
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

/-- Left multiplication by an isometry preserves the `ℓ²` operator norm. -/
lemma l2_opNorm_isometry_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (X : Matrix n l ℝ) :
    ‖U * X‖ = ‖X‖ := by
  have hsq : ‖U * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← l2_opNorm_transpose_mul_self, ← l2_opNorm_transpose_mul_self]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U X, hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right multiplication by the transpose of an isometry preserves the `ℓ²` operator norm. -/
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

section FrobeniusAndTrace

/-- Squared Frobenius norm of a real matrix `M`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} M_{ij}²)` of a real matrix `M`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq M)

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (frobNorm M) ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

lemma frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq Mᵀ = frobNormSq M := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm Mᵀ = frobNorm M := by
  simp [frobNorm, frobNormSq_transpose]

lemma frobNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

lemma frobNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    frobNormSq M = (M * Mᵀ).trace := by
  rw [← frobNormSq_transpose, frobNormSq_eq_trace_transpose_mul, Matrix.transpose_transpose]

lemma frobNormSq_isometry_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] {U : Matrix l m ℝ} (hU : Uᵀ * U = 1) (X : Matrix m n ℝ) :
    frobNormSq (U * X) = frobNormSq X := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U X, hU, Matrix.one_mul]

lemma frobNorm_isometry_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] {U : Matrix l m ℝ} (hU : Uᵀ * U = 1) (X : Matrix m n ℝ) :
    frobNorm (U * X) = frobNorm X := by
  simp [frobNorm, frobNormSq_isometry_mul hU]

lemma frobNorm_mul_isometry_transpose {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] {U : Matrix l m ℝ} (hU : Uᵀ * U = 1) (X : Matrix n m ℝ) :
    frobNorm (X * Uᵀ) = frobNorm X := by
  rw [← frobNorm_transpose (X * Uᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    frobNorm_isometry_mul hU, frobNorm_transpose]

/-- `‖M‖_2 ≤ ‖M‖_F`. -/
lemma l2_opNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ frobNorm M := by
  rw [l2_opNorm_le_iff_dotProduct (frobNorm_nonneg M), frobNorm_sq]
  intro x
  rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
  calc ∑ i : m, ((M *ᵥ x) i) ^ 2
      = ∑ i : m, (∑ j : n, M i j * x j) ^ 2 := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, (M i j) ^ 2) * (∑ j : n, (x j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x
    _ = frobNormSq M * ∑ j : n, (x j) ^ 2 := by
          rw [← Finset.sum_mul]; rfl

/-- `‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F`. -/
lemma frobNorm_mul_le_l2_opNorm_mul_frobNorm {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ ‖A‖ * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ (‖A‖ * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq]
    have hcol : ∀ j : n, ∑ i : l, ((A * B) i j) ^ 2 ≤ ‖A‖ ^ 2 * ∑ k : m, (B k j) ^ 2 := by
      intro j
      have hvec : (fun i => (A * B) i j) = A *ᵥ (fun k => B k j) := by
        ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have h := (l2_opNorm_le_iff_dotProduct (norm_nonneg A)).mp le_rfl (fun k => B k j)
      rw [← hvec] at h
      simpa [dotProduct_self_eq_sum_sq] using h
    calc frobNormSq (A * B)
        = ∑ j : n, ∑ i : l, ((A * B) i j) ^ 2 := by unfold frobNormSq; exact Finset.sum_comm
      _ ≤ ∑ j : n, ‖A‖ ^ 2 * ∑ k : m, (B k j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = ‖A‖ ^ 2 * ∑ j : n, ∑ k : m, (B k j) ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖A‖ ^ 2 * frobNormSq B := by unfold frobNormSq; rw [Finset.sum_comm]
  rw [← frobNorm_sq] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (frobNorm_nonneg B))

/-- `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_2`. -/
lemma frobNorm_mul_le_frobNorm_mul_l2_opNorm {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * ‖B‖ := by
  rw [← frobNorm_transpose (A * B), Matrix.transpose_mul]
  calc frobNorm (Bᵀ * Aᵀ) ≤ ‖Bᵀ‖ * frobNorm Aᵀ := frobNorm_mul_le_l2_opNorm_mul_frobNorm Bᵀ Aᵀ
    _ = frobNorm A * ‖B‖ := by rw [l2_opNorm_transpose, frobNorm_transpose, mul_comm]

/-- `‖M‖_F ≤ √|n| * ‖M‖_2` for `M : Matrix m n ℝ`. -/
lemma frobNorm_le_sqrt_card_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : frobNorm M ≤ Real.sqrt (Fintype.card n : ℝ) * ‖M‖ := by
  have hsq : frobNormSq M ≤ (Real.sqrt (Fintype.card n : ℝ) * ‖M‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcol : ∀ j : n, ∑ i : m, (M i j) ^ 2 ≤ ‖M‖ ^ 2 := by
      intro j
      have h := (l2_opNorm_le_iff_dotProduct (norm_nonneg M)).mp le_rfl (Pi.single j 1)
      have h1 : M *ᵥ Pi.single j (1 : ℝ) = fun i => M i j := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h2 : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by
        simp [dotProduct, Pi.single_apply]
      rw [h1, h2, mul_one, dotProduct_self_eq_sum_sq] at h
      exact h
    calc frobNormSq M = ∑ j : n, ∑ i : m, (M i j) ^ 2 := by unfold frobNormSq; exact Finset.sum_comm
      _ ≤ ∑ _j : n, ‖M‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (Fintype.card n : ℝ) * ‖M‖ ^ 2 := by simp
  rw [← frobNorm_sq] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M))

/-- Triangle inequality for the Frobenius norm. -/
lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : ∑ p : m × n, A p.1 p.2 * B p.1 p.2 ≤ frobNorm A * frobNorm B := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    have hA : ∑ p : m × n, (A p.1 p.2) ^ 2 = frobNormSq A := by
      unfold frobNormSq; rw [Fintype.sum_prod_type]
    have hB : ∑ p : m × n, (B p.1 p.2) ^ 2 = frobNormSq B := by
      unfold frobNormSq; rw [Fintype.sum_prod_type]
    rw [hA, hB, ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobNormSq (A + B) = frobNormSq A + 2 * ∑ p : m × n, A p.1 p.2 * B p.1 p.2 + frobNormSq B := by
      unfold frobNormSq
      rw [Fintype.sum_prod_type]
      simp only [Matrix.add_apply, add_sq, Finset.sum_add_distrib]
      have hmid : ∑ i : m, ∑ j : n, 2 * A i j * B i j = 2 * ∑ i : m, ∑ j : n, A i j * B i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  rw [← frobNorm_sq] at hsq
  exact le_of_sq_le_sq hsq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

/-- Every real symmetric positive semidefinite matrix `S` obeys `S ⪯ tr(S) I` (used in Theorems 5.8 and 6.2). -/
lemma posSemidef_le_trace_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (S.trace • (1 : Matrix n n ℝ) - S).PosSemidef := by
  obtain ⟨U, hU_left, hU_right, hS_eq⟩ := real_symm_spectral_decomp hS.1
  have hev_nn : ∀ i : n, 0 ≤ hS.1.eigenvalues i := fun i => by
    set v := U *ᵥ Pi.single i 1
    have hv_norm : v ⬝ᵥ v = 1 := by
      rw [isometry_dotProduct hU_left]; simp [dotProduct, Pi.single_apply]
    have hv_eig : S *ᵥ v = hS.1.eigenvalues i • v := real_symm_eigenvector_mulVec hU_left hS_eq i
    have h0 := hS.dotProduct_mulVec_nonneg v
    rw [star_trivial, hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h0
    exact h0
  have htr : S.trace = ∑ i : n, hS.1.eigenvalues i := by
    calc S.trace = (U * Matrix.diagonal hS.1.eigenvalues * Uᵀ).trace := by rw [← hS_eq]
      _ = (Uᵀ * (U * Matrix.diagonal hS.1.eigenvalues)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * U) * Matrix.diagonal hS.1.eigenvalues).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal hS.1.eigenvalues).trace := by rw [hU_left, Matrix.one_mul]
      _ = ∑ i : n, hS.1.eigenvalues i := by simp [Matrix.trace, Matrix.diag]
  have hdiag : (Matrix.diagonal (fun i : n => S.trace - hS.1.eigenvalues i)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [htr]
    have hle : hS.1.eigenvalues i ≤ ∑ j : n, hS.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hev_nn j) (Finset.mem_univ i)
    linarith
  have hconj : S.trace • (1 : Matrix n n ℝ) - S =
      U * Matrix.diagonal (fun i : n => S.trace - hS.1.eigenvalues i) * Uᵀ := by
    have h1 : S.trace • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n => S.trace) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : n => S.trace) = S.trace • (1 : Matrix n n ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_right]
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [hS_eq]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hconj]
  simpa [conjTranspose_eq_transpose_real] using hdiag.mul_mul_conjTranspose_same U

/-- Trace of a real symmetric positive semidefinite matrix equals the sum of its eigenvalues,
and in particular `0 ≤ S.trace`. -/
lemma trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    S.trace = ∑ i : n, hS.eigenvalues i := by
  obtain ⟨U, hU_left, _, hS_eq⟩ := real_symm_spectral_decomp hS
  calc S.trace = (U * Matrix.diagonal hS.eigenvalues * Uᵀ).trace := by rw [← hS_eq]
    _ = (Uᵀ * (U * Matrix.diagonal hS.eigenvalues)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᵀ * U) * Matrix.diagonal hS.eigenvalues).trace := by rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal hS.eigenvalues).trace := by rw [hU_left, Matrix.one_mul]
    _ = ∑ i : n, hS.eigenvalues i := by simp [Matrix.trace, Matrix.diag]

end FrobeniusAndTrace

section MatrixCLMAndSqrt

/-- Symmetric positive semidefinite square root of a real symmetric matrix `M`. -/
noncomputable def symmSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) : Matrix n n ℝ :=
  hM.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : n => Real.sqrt (max 0 (hM.eigenvalues i))) *
    (hM.eigenvectorUnitary.1)ᵀ

lemma symmSqrt_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (symmSqrt hM)ᵀ = symmSqrt hM := by
  simp [symmSqrt, Matrix.transpose_mul, Matrix.mul_assoc]

lemma symmSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (symmSqrt hM).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  exact symmSqrt_transpose hM

lemma symmSqrt_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (symmSqrt hM).PosSemidef := by
  have hd : (Matrix.diagonal (fun i : n => Real.sqrt (max 0 (hM.eigenvalues i)))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact Real.sqrt_nonneg _
  simpa [symmSqrt, conjTranspose_eq_transpose_real] using
    hd.mul_mul_conjTranspose_same hM.eigenvectorUnitary.1

lemma symmSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    symmSqrt hM.1 * symmSqrt hM.1 = M := by
  set U := hM.1.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := by
    have h := Unitary.star_mul_self_of_mem hM.1.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [U, Function.comp_def] using h
  have hev_nn : ∀ i : n, 0 ≤ hM.1.eigenvalues i := fun i => by
    set u := U *ᵥ Pi.single i 1
    have hu_norm : u ⬝ᵥ u = 1 := by
      rw [isometry_dotProduct hUL]; simp [dotProduct, Pi.single_apply]
    have hu_eig : M *ᵥ u = hM.1.eigenvalues i • u := real_symm_eigenvector_mulVec hUL hM_eq i
    have h0 := hM.dotProduct_mulVec_nonneg u
    rw [star_trivial, hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at h0
    exact h0
  calc symmSqrt hM.1 * symmSqrt hM.1
      = U * Matrix.diagonal (fun i => Real.sqrt (max 0 (hM.1.eigenvalues i))) *
          ((Uᵀ * U) * Matrix.diagonal (fun i => Real.sqrt (max 0 (hM.1.eigenvalues i)))) * Uᵀ := by
            simp only [symmSqrt, U, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => Real.sqrt (max 0 (hM.1.eigenvalues i))) *
          Matrix.diagonal (fun i => Real.sqrt (max 0 (hM.1.eigenvalues i)))) * Uᵀ := by
            rw [hUL, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            rw [max_eq_right (hev_nn i), Real.mul_self_sqrt (hev_nn i)]
    _ = M := hM_eq.symm

/-- Continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`
induced by a real matrix `M : Matrix m n ℝ`. -/
noncomputable def matCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun x y => by ext s; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext s; simp [Matrix.mulVec_smul] }
    ‖M‖
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
        rw [norm_toLp_sq, mul_pow]
        have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa using norm_toLp_sq x.ofLp
        rw [hx]
        exact (l2_opNorm_le_iff_dotProduct (norm_nonneg M)).mp le_rfl x.ofLp
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (norm_nonneg x)))

@[simp]
lemma matCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    matCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

lemma matCLM_adjoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) :
    (matCLM M).adjoint = matCLM Mᵀ := by
  ext1 y
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪matCLM M x, y⟫_ℝ = (M *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
    simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h2 : ⟪x, matCLM Mᵀ y⟫_ℝ = x.ofLp ⬝ᵥ (Mᵀ *ᵥ y.ofLp) := by
    simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [h1, h2, mulVec_dotProduct_transpose]

lemma matCLM_comp {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (matCLM M).comp (matCLM N) = matCLM (M * N) := by
  ext1 x; ext s
  simp [matCLM, Matrix.mulVec_mulVec]

lemma matCLM_one {n : Type*} [Fintype n] [DecidableEq n] :
    matCLM (1 : Matrix n n ℝ) = 1 := by
  ext1 x; ext s; simp [matCLM]

lemma matCLM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    matCLM (0 : Matrix m n ℝ) = 0 := by
  ext1 x; ext s; simp [matCLM]

lemma matCLM_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) :
    matCLM (M + N) = matCLM M + matCLM N := by
  ext1 x; ext s; simp [matCLM, Matrix.add_mulVec]

lemma matCLM_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) :
    matCLM (M - N) = matCLM M - matCLM N := by
  ext1 x; ext s; simp [matCLM, Matrix.sub_mulVec]

lemma matCLM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix m n ℝ) :
    matCLM (c • M) = c • matCLM M := by
  ext1 x; ext s; simp [matCLM, Matrix.smul_mulVec]

lemma matCLM_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖matCLM M‖ = ‖M‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg M) _
  · rw [l2_opNorm_le_iff_dotProduct (norm_nonneg (matCLM M))]
    intro x
    have h := (matCLM M).le_opNorm (WithLp.toLp 2 x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, matCLM_apply, norm_toLp_sq, norm_toLp_sq] at hsq
    exact hsq

end MatrixCLMAndSqrt

section CourantFischerAndSingularValues

/-- Orthogonal spectral basis indexed by `Fin (Fintype.card n)` matching `hA.eigenvalues₀`
in non-increasing order. -/
noncomputable def eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

lemma mulVec_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ (eigBasis₀ hA j).ofLp = hA.eigenvalues₀ j • (eigBasis₀ hA j).ofLp := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace j
  have h1 := congrArg WithLp.ofLp h
  simpa only [eigBasis₀, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply,
    RCLike.ofReal_real_eq_id, id_eq, WithLp.ofLp_smul] using h1

/-- Spectral quadratic-form expansion in `eigBasis₀`. -/
lemma dotProduct_mulVec_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
      ∑ j : Fin (Fintype.card n), hA.eigenvalues₀ j * ⟪eigBasis₀ hA j, x⟫_ℝ ^ 2 := by
  set b := eigBasis₀ hA
  have hx : x = ∑ j, ⟪b j, x⟫_ℝ • b j := (b.sum_repr' x).symm
  have hAx : A *ᵥ x.ofLp = ∑ j, (⟪b j, x⟫_ℝ * hA.eigenvalues₀ j) • (b j).ofLp := by
    have hxof : x.ofLp = ∑ j, ⟪b j, x⟫_ℝ • (b j).ofLp := by
      simpa using congrArg WithLp.ofLp hx
    rw [hxof, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, mulVec_eigBasis₀, smul_smul]
  have hinner : ∀ u v : EuclideanSpace ℝ n, u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := fun u v => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hAx_lp : WithLp.toLp 2 (A *ᵥ x.ofLp) = ∑ j, (⟪b j, x⟫_ℝ * hA.eigenvalues₀ j) • b j := by
    ext i; simp [hAx]
  calc x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
      = ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ := hinner x (WithLp.toLp 2 (A *ᵥ x.ofLp))
    _ = ∑ j, (⟪b j, x⟫_ℝ * hA.eigenvalues₀ j) * ⟪x, b j⟫_ℝ := by
          rw [hAx_lp, inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right]
    _ = ∑ j, hA.eigenvalues₀ j * ⟪b j, x⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_comm x (b j)]; ring

/-- Parseval identity for `eigBasis₀`. -/
lemma dotProduct_self_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ x.ofLp = ∑ j : Fin (Fintype.card n), ⟪eigBasis₀ hA j, x⟫_ℝ ^ 2 := by
  have h1 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa using norm_toLp_sq x.ofLp
  rw [← h1, ← (eigBasis₀ hA).sum_sq_inner_right x]

/-- Top subspace `span {b j | j ≤ p}` of dimension `p + 1` where `xᵀ A x ≥ λ_p ‖x‖²`. -/
lemma exists_topSubspace_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ n),
      Module.finrank ℝ V = p.1 + 1 ∧
      ∀ x ∈ V, hA.eigenvalues₀ p * (x.ofLp ⬝ᵥ x.ofLp) ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  set b := eigBasis₀ hA
  set s : Finset (Fin (Fintype.card n)) := Finset.univ.filter (fun j => j ≤ p)
  set V : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (s.image b : Set (EuclideanSpace ℝ n))
  have hcard : s.card = p.1 + 1 := by
    have hs : s = Finset.Iic p := by ext j; simp [s]
    rw [hs, Fin.card_Iic]
  have hfinrank : Module.finrank ℝ V = p.1 + 1 := by
    have hinj : Function.Injective (fun j : s => b j.1) := fun i j hij =>
      Subtype.ext (b.toBasis.injective hij)
    have hli : LinearIndependent ℝ (fun j : s => b j.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℝ (Set.range (fun j : s => b j.1)) = V := by
      congr 1; ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  refine ⟨V, hfinrank, fun x hx => ?_⟩
  have hzero : ∀ j : Fin (Fintype.card n), ¬ j ≤ p → ⟪b j, x⟫_ℝ = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => ⟪b j, y⟫_ℝ = 0) ?_ (by simp)
      (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hx
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_le : i ≤ p := (Finset.mem_filter.mp hi).2
    have hne : j ≠ i := fun heq => hj (heq ▸ hi_le)
    rw [b.orthonormal.2 hne]
  rw [dotProduct_mulVec_eigBasis₀ hA x, dotProduct_self_eigBasis₀ hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hjp : j ≤ p
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hjp) (sq_nonneg _)
  · rw [hzero j hjp, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Bottom subspace `span {b j | p ≤ j}` of dimension `d - p` where `xᵀ A x ≤ λ_p ‖x‖²`. -/
lemma exists_botSubspace_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ n),
      Module.finrank ℝ W = Fintype.card n - p.1 ∧
      ∀ x ∈ W, x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ hA.eigenvalues₀ p * (x.ofLp ⬝ᵥ x.ofLp) := by
  set b := eigBasis₀ hA
  set s : Finset (Fin (Fintype.card n)) := Finset.univ.filter (fun j => p ≤ j)
  set W : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (s.image b : Set (EuclideanSpace ℝ n))
  have hcard : s.card = Fintype.card n - p.1 := by
    have hs : s = Finset.Ici p := by ext j; simp [s]
    rw [hs, Fin.card_Ici]
  have hfinrank : Module.finrank ℝ W = Fintype.card n - p.1 := by
    have hli : LinearIndependent ℝ (fun j : s => b j.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℝ (Set.range (fun j : s => b j.1)) = W := by
      congr 1; ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  refine ⟨W, hfinrank, fun x hx => ?_⟩
  have hzero : ∀ j : Fin (Fintype.card n), ¬ p ≤ j → ⟪b j, x⟫_ℝ = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => ⟪b j, y⟫_ℝ = 0) ?_ (by simp)
      (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hx
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_ge : p ≤ i := (Finset.mem_filter.mp hi).2
    have hne : j ≠ i := fun heq => hj (heq ▸ hi_ge)
    rw [b.orthonormal.2 hne]
  rw [dotProduct_mulVec_eigBasis₀ hA x, dotProduct_self_eigBasis₀ hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hpj : p ≤ j
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hpj) (sq_nonneg _)
  · rw [hzero j hpj, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Dimension-intersection helper: two subspaces whose dimensions sum above `|n|` share a unit vector. -/
lemma exists_unit_mem_inf {n : Type*} [Fintype n]
    {V W : Submodule ℝ (EuclideanSpace ℝ n)}
    (hdim : Fintype.card n < Module.finrank ℝ V + Module.finrank ℝ W) :
    ∃ x : EuclideanSpace ℝ n, x ∈ V ∧ x ∈ W ∧ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have htot : Module.finrank ℝ (V ⊔ W : Submodule ℝ (EuclideanSpace ℝ n)) ≤ Fintype.card n := by
    calc Module.finrank ℝ (V ⊔ W : Submodule ℝ (EuclideanSpace ℝ n))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
      _ = Fintype.card n := finrank_euclideanSpace
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinf_pos : 0 < Module.finrank ℝ (V ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) := by omega
  have hne : (V ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨‖y‖⁻¹ • y, V.smul_mem _ hy.1, W.smul_mem _ hy.2, ?_⟩
  rw [← norm_sq_eq_dotProduct]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne', one_pow]

/-- **Sorted Weyl eigenvalue inequality** (Courant–Fischer):
for any real symmetric `A, B`, `|λ_p(B) - λ_p(A)| ≤ ‖B - A‖` for every sorted index `p`. -/
theorem weyl_sorted_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p : Fin (Fintype.card n)) :
    |hB.eigenvalues₀ p - hA.eigenvalues₀ p| ≤ ‖B - A‖ := by
  have hle : ∀ {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      hY.eigenvalues₀ p - hX.eigenvalues₀ p ≤ ‖Y - X‖ := by
    intro X Y hX hY
    obtain ⟨V, hV_dim, hV⟩ := exists_topSubspace_eigenvalues₀ hY p
    obtain ⟨W, hW_dim, hW⟩ := exists_botSubspace_eigenvalues₀ hX p
    obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf (V := V) (W := W) (by omega)
    have h1 := hV x hxV
    have h2 := hW x hxW
    rw [hx1, mul_one] at h1 h2
    have hdiff : x.ofLp ⬝ᵥ (Y *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (X *ᵥ x.ofLp) =
        x.ofLp ⬝ᵥ ((Y - X) *ᵥ x.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hcs : x.ofLp ⬝ᵥ ((Y - X) *ᵥ x.ofLp) ≤ ‖Y - X‖ := by
      have h3 := real_inner_le_norm x (matCLM (Y - X) x)
      have hin : ⟪x, matCLM (Y - X) x⟫_ℝ = x.ofLp ⬝ᵥ ((Y - X) *ᵥ x.ofLp) := by
        simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hnx : ‖x‖ = 1 := by
        have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_dotProduct, hx1, one_pow]
        exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
      have hop := (matCLM (Y - X)).le_opNorm x
      rw [matCLM_norm, hnx, mul_one] at hop
      rw [hin, hnx, one_mul] at h3
      exact h3.trans hop
    linarith
  rw [abs_le]
  constructor
  · have h := hle hB hA
    rw [show A - B = -(B - A) by abel, norm_neg] at h
    linarith
  · exact hle hA hB

/-- Loewner monotonicity of sorted eigenvalues: if `A ⪯ B`, then `λ_p(A) ≤ λ_p(B)`. -/
lemma eigenvalues₀_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (p : Fin (Fintype.card n)) :
    hA.eigenvalues₀ p ≤ hB.eigenvalues₀ p := by
  obtain ⟨V, hV_dim, hV⟩ := exists_topSubspace_eigenvalues₀ hA p
  obtain ⟨W, hW_dim, hW⟩ := exists_botSubspace_eigenvalues₀ hB p
  obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf (V := V) (W := W) (by omega)
  have h1 := hV x hxV
  have h2 := hW x hxW
  rw [hx1, mul_one] at h1 h2
  have hpsd := hBA.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hpsd
  linarith

/-- Sorted singular values `σ_p(X) = √λ_p(Xᵀ X)` in non-increasing order (`p : Fin |n|`). -/
noncomputable def singVal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (p : Fin (Fintype.card n)) : ℝ :=
  Real.sqrt (max 0 ((Matrix.posSemidef_conjTranspose_mul_self X).1.eigenvalues₀ p))

lemma singVal_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (p : Fin (Fintype.card n)) : 0 ≤ singVal X p :=
  Real.sqrt_nonneg _

lemma singVal_antitone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : Antitone (singVal X) := fun _ _ h =>
  Real.sqrt_le_sqrt (max_le_max_left 0 ((Matrix.posSemidef_conjTranspose_mul_self X).1.eigenvalues₀_antitone h))

lemma singVal_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (p : Fin (Fintype.card n)) :
    (singVal X p) ^ 2 = (Matrix.posSemidef_conjTranspose_mul_self X).1.eigenvalues₀ p := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X
  have hev_nn : 0 ≤ hPSD.1.eigenvalues₀ p := by
    have h0 := hPSD.dotProduct_mulVec_nonneg (eigBasis₀ hPSD.1 p).ofLp
    rw [star_trivial, mulVec_eigBasis₀, dotProduct_smul, smul_eq_mul] at h0
    have hnorm : (eigBasis₀ hPSD.1 p).ofLp ⬝ᵥ (eigBasis₀ hPSD.1 p).ofLp = 1 := by
      rw [← norm_sq_eq_dotProduct, (eigBasis₀ hPSD.1).orthonormal.1 p, one_pow]
    rwa [hnorm, mul_one] at h0
  rw [singVal, Real.sq_sqrt (le_max_left _ _), max_eq_right hev_nn]

/-- Sum of squared singular values equals the squared Frobenius norm. -/
lemma sum_singVal_sq_eq_frobNormSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) :
    ∑ p : Fin (Fintype.card n), (singVal X p) ^ 2 = frobNormSq X := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X
  simp_rw [singVal_sq]
  have heq : ∑ p : Fin (Fintype.card n), hPSD.1.eigenvalues₀ p = ∑ i : n, hPSD.1.eigenvalues i := by
    symm
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl
  rw [heq, ← trace_eq_sum_eigenvalues hPSD.1, conjTranspose_eq_transpose_real,
    frobNormSq_eq_trace_transpose_mul]

/-- Leading singular value `σ_0(X)` equals the `ℓ²` operator norm `‖X‖`. -/
lemma singVal_zero_eq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hcard : 0 < Fintype.card n) (X : Matrix m n ℝ) :
    singVal X ⟨0, hcard⟩ = ‖X‖ := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X
  apply le_antisymm
  · have hsq : (singVal X ⟨0, hcard⟩) ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [singVal_sq]
      set e : n := (Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, hcard⟩
      have he : hPSD.1.eigenvalues e = hPSD.1.eigenvalues₀ ⟨0, hcard⟩ := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [← he]
      calc hPSD.1.eigenvalues e ≤ |hPSD.1.eigenvalues e| := le_abs_self _
        _ ≤ ‖Xᴴ * X‖ := abs_eigenvalue_le_l2_opNorm hPSD.1 e
        _ = ‖X‖ ^ 2 := by rw [conjTranspose_eq_transpose_real, l2_opNorm_transpose_mul_self]
    exact le_of_sq_le_sq hsq (norm_nonneg X)
  · rw [l2_opNorm_le_iff_dotProduct (singVal_nonneg X ⟨0, hcard⟩), singVal_sq]
    intro x
    have hbot := dotProduct_mulVec_eigBasis₀ hPSD.1 (WithLp.toLp 2 x)
    have hpars := dotProduct_self_eigBasis₀ hPSD.1 (WithLp.toLp 2 x)
    rw [dotProduct_mulVec_self, ← conjTranspose_eq_transpose_real]
    change (WithLp.toLp 2 x).ofLp ⬝ᵥ ((Xᴴ * X) *ᵥ (WithLp.toLp 2 x).ofLp) ≤
      hPSD.1.eigenvalues₀ ⟨0, hcard⟩ * ((WithLp.toLp 2 x).ofLp ⬝ᵥ (WithLp.toLp 2 x).ofLp)
    rw [hbot, hpars, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0j : (⟨0, hcard⟩ : Fin (Fintype.card n)) ≤ j := Nat.zero_le j.1
    exact mul_le_mul_of_nonneg_right (hPSD.1.eigenvalues₀_antitone h0j) (sq_nonneg _)

/-- **Weyl singular-value perturbation inequality**: `|σ_p(X + Δ) - σ_p(X)| ≤ ‖Δ‖`. -/
theorem weyl_sorted_singVal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X Δ : Matrix m n ℝ) (p : Fin (Fintype.card n)) :
    |singVal (X + Δ) p - singVal X p| ≤ ‖Δ‖ := by
  have hle : ∀ A B : Matrix m n ℝ, singVal (A + B) p - singVal A p ≤ ‖B‖ := by
    intro A B
    set hA := Matrix.posSemidef_conjTranspose_mul_self A
    set hAB := Matrix.posSemidef_conjTranspose_mul_self (A + B)
    obtain ⟨V, hV_dim, hV⟩ := exists_topSubspace_eigenvalues₀ hAB.1 p
    obtain ⟨W, hW_dim, hW⟩ := exists_botSubspace_eigenvalues₀ hA.1 p
    obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf (V := V) (W := W) (by omega)
    have hnx : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_dotProduct, hx1, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
    have h1 : singVal (A + B) p ≤ ‖matCLM (A + B) x‖ := by
      have hv := hV x hxV
      rw [hx1, mul_one, ← singVal_sq (A + B) p, conjTranspose_eq_transpose_real,
        ← dotProduct_mulVec_self] at hv
      have hsq : (singVal (A + B) p) ^ 2 ≤ ‖matCLM (A + B) x‖ ^ 2 := by
        simpa [matCLM_apply, norm_toLp_sq] using hv
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have h2 : ‖matCLM A x‖ ≤ singVal A p := by
      have hw := hW x hxW
      rw [hx1, mul_one, ← singVal_sq A p, conjTranspose_eq_transpose_real,
        ← dotProduct_mulVec_self] at hw
      have hsq : ‖matCLM A x‖ ^ 2 ≤ (singVal A p) ^ 2 := by
        simpa [matCLM_apply, norm_toLp_sq] using hw
      exact le_of_sq_le_sq hsq (singVal_nonneg A p)
    have h3 : ‖matCLM B x‖ ≤ ‖B‖ := by
      have := (matCLM B).le_opNorm x
      rwa [matCLM_norm, hnx, mul_one] at this
    have htri : ‖matCLM (A + B) x‖ ≤ ‖matCLM A x‖ + ‖matCLM B x‖ := by
      rw [matCLM_add]; exact norm_add_le _ _
    linarith
  rw [abs_le]
  constructor
  · have h := hle (X + Δ) (-Δ)
    rw [add_neg_cancel_right, norm_neg] at h
    linarith
  · exact hle X Δ

/-- **Rank-collapse singular-value bound**: if `rank(X_0) ≤ m_i` (`m_i < |n|`), then
`σ_{m_i}(X_0 + Δ) ≤ ‖Δ‖` (0-indexed `⟨m_i, _⟩`, corresponding to 1-indexed `σ_{m_i + 1}`). -/
theorem singVal_le_l2_opNorm_of_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X0 Δ : Matrix m n ℝ} {mi : ℕ} (hmi : mi < Fintype.card n)
    (hrank : Module.finrank ℝ (LinearMap.range (matCLM X0).toLinearMap) ≤ mi) :
    singVal (X0 + Δ) ⟨mi, hmi⟩ ≤ ‖Δ‖ := by
  set hX := Matrix.posSemidef_conjTranspose_mul_self (X0 + Δ)
  obtain ⟨V, hV_dim, hV⟩ := exists_topSubspace_eigenvalues₀ hX.1 ⟨mi, hmi⟩
  set K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker (matCLM X0).toLinearMap
  have hK_dim : Fintype.card n - mi ≤ Module.finrank ℝ K := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (matCLM X0).toLinearMap
    rw [finrank_euclideanSpace] at hnull
    change Fintype.card n - mi ≤ Module.finrank ℝ (LinearMap.ker (matCLM X0).toLinearMap)
    omega
  have hsum_dim : Fintype.card n < Module.finrank ℝ V + Module.finrank ℝ K := by
    have hV' : Module.finrank ℝ V = mi + 1 := hV_dim
    omega
  obtain ⟨x, hxV, hxK, hx1⟩ := exists_unit_mem_inf (V := V) (W := K) hsum_dim
  have hnx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_dotProduct, hx1, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  have hX0x : matCLM X0 x = 0 := hxK
  have hv := hV x hxV
  rw [hx1, mul_one, ← singVal_sq (X0 + Δ) ⟨mi, hmi⟩, conjTranspose_eq_transpose_real,
    ← dotProduct_mulVec_self] at hv
  have h1 : singVal (X0 + Δ) ⟨mi, hmi⟩ ≤ ‖matCLM (X0 + Δ) x‖ := by
    have hsq : (singVal (X0 + Δ) ⟨mi, hmi⟩) ^ 2 ≤ ‖matCLM (X0 + Δ) x‖ ^ 2 := by
      simpa [matCLM_apply, norm_toLp_sq] using hv
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h2 : matCLM (X0 + Δ) x = matCLM Δ x := by
    simp [matCLM_add, hX0x]
  have h3 : ‖matCLM Δ x‖ ≤ ‖Δ‖ := by
    have := (matCLM Δ).le_opNorm x
    rwa [matCLM_norm, hnx, mul_one] at this
  linarith [h2 ▸ h1]

/-- Orthogonal decomposition singular-value bracket: if `X0ᵀ * Δ = 0`, then
`σ_p(X0) ≤ σ_p(X0 + Δ) ≤ σ_p(X0) + ‖Δ‖` for every `p`. -/
lemma singVal_orth_add_bounds {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X0 Δ : Matrix m n ℝ} (horth : X0ᵀ * Δ = 0) (p : Fin (Fintype.card n)) :
    singVal X0 p ≤ singVal (X0 + Δ) p ∧ singVal (X0 + Δ) p ≤ singVal X0 p + ‖Δ‖ := by
  constructor
  · have hΔX0 : Δᵀ * X0 = 0 := by
      have := congrArg Matrix.transpose horth
      simpa [Matrix.transpose_mul] using this
    have hdiff : (X0 + Δ)ᴴ * (X0 + Δ) - X0ᴴ * X0 = Δᴴ * Δ := by
      simp only [conjTranspose_eq_transpose_real, Matrix.transpose_add, Matrix.add_mul,
        Matrix.mul_add, horth, hΔX0]
      abel
    have hpsd : ((X0 + Δ)ᴴ * (X0 + Δ) - X0ᴴ * X0).PosSemidef := by
      rw [hdiff]; exact Matrix.posSemidef_conjTranspose_mul_self Δ
    have hev := eigenvalues₀_le_of_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self X0).1
      (Matrix.posSemidef_conjTranspose_mul_self (X0 + Δ)).1 hpsd p
    rw [← singVal_sq X0 p, ← singVal_sq (X0 + Δ) p] at hev
    exact le_of_sq_le_sq hev (singVal_nonneg (X0 + Δ) p)
  · have h := (abs_le.mp (weyl_sorted_singVal X0 Δ p)).2
    linarith

end CourantFischerAndSingularValues

end BackwardError
