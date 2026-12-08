module

public import PlatosCave.GramLift
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# DavisCompletion

Formalization of Proposition 3.1 (Part 2: Davis's norm-preserving symmetric
completion `Δ_opt`, interior completion `Δ_d`, rank `≤ 2k`, exact optimality
`min ‖Δ'‖ = ‖E‖`, and Weyl spectral containment `spec(A₀ + Δ_d) ⊆ Λ_d`) and
Remark 3.2 (Chen's zero-block perturbation `Δ₀` with both sharp upper bounds
and the `k = 1` sharpness witness achieving `2 / √3`) from
*Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PlatosCave

section DavisCompletion

/-- Spectral square root `Q_d = (d² I - G²)¹/²` built from the orthogonal spectral
decomposition `G = U_G * diag(ev) * U_Gᵀ`. -/
noncomputable def davisQ {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k => Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Explicit Moore–Penrose pseudoinverse `Q_d†` in the eigenbasis of `G`. -/
noncomputable def davisQPinv {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k =>
      if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
        (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹
      else 0) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Orthogonal support projection `P_d = Q_d† Q_d` in the eigenbasis of `G`. -/
noncomputable def davisSupportProj {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k => if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then 1 else 0) *
    (hG.eigenvectorUnitary.1)ᵀ

/-- Complementary contraction `K_d = E_⊥ Q_d†` where `E_⊥ = E - U * (Uᵀ * E)`. -/
noncomputable def davisK {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (U E : Matrix n k ℝ) (hG : (Uᵀ * E).IsHermitian) (d : ℝ) : Matrix n k ℝ :=
  (E - U * (Uᵀ * E)) * davisQPinv hG d

/-- Davis's symmetric completion
`Δ_d = -U G Uᵀ - E_⊥ Uᵀ - U E_⊥ᵀ + K_d G K_dᵀ` for any radius `d ≥ ‖E‖`.
Setting `d = ‖E‖` gives the norm-optimal completion `Δ_opt` (eq. (3.4)). -/
noncomputable def davisDelta {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (U E : Matrix n k ℝ) (hG : (Uᵀ * E).IsHermitian) (d : ℝ) : Matrix n n ℝ :=
  -(U * (Uᵀ * E) * Uᵀ) - (E - U * (Uᵀ * E)) * Uᵀ - U * (E - U * (Uᵀ * E))ᵀ +
    davisK U E hG d * (Uᵀ * E) * (davisK U E hG d)ᵀ

lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma mulVec_dotProduct_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec_transpose, dotProduct_comm]

lemma rank_add_le_rank_add_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank ℝ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + Module.finrank ℝ (LinearMap.range B.mulVecLin)
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      change (A + B) *ᵥ x = A *ᵥ x + B *ᵥ x
      exact Matrix.add_mulVec A B x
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
      = U * Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᵀ := by
          rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f i * g i) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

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

lemma davisQ_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    (davisQ hG d)ᵀ = davisQ hG d :=
  conj_diag_transpose hG _

lemma davisQPinv_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    (davisQPinv hG d)ᵀ = davisQPinv hG d :=
  conj_diag_transpose hG _

lemma davisSupportProj_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    (davisSupportProj hG d)ᵀ = davisSupportProj hG d :=
  conj_diag_transpose hG _

lemma davisQ_comm_G {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisQ hG d * G = G * davisQ hG d := by
  have hL : davisQ hG d * G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 2; rw [spectral_eq_real hG]
    rw [davisQ, conj_diag_mul]
  have hR : G * davisQ hG d =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => hG.eigenvalues i * Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 1; rw [spectral_eq_real hG]
    rw [davisQ, conj_diag_mul]
  rw [hL, hR]
  congr 3; ext i; ring

lemma davisQPinv_comm_G {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisQPinv hG d * G = G * davisQPinv hG d := by
  have hL : davisQPinv hG d * G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i =>
          (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
            (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹ else 0) * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 2; rw [spectral_eq_real hG]
    rw [davisQPinv, conj_diag_mul]
  have hR : G * davisQPinv hG d =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i =>
          hG.eigenvalues i * (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then
            (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2))⁻¹ else 0)) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => arg 1; rw [spectral_eq_real hG]
    rw [davisQPinv, conj_diag_mul]
  rw [hL, hR]
  congr 3; ext i; ring

lemma davisQPinv_mul_davisQ {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisQPinv hG d * davisQ hG d = davisSupportProj hG d := by
  rw [davisQPinv, davisQ, conj_diag_mul, davisSupportProj]
  congr 3; ext i
  by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
  · simp only [h, ↓reduceIte]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · simp [h]

lemma davisQ_mul_davisQPinv {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisQ hG d * davisQPinv hG d = davisSupportProj hG d := by
  rw [davisQ, davisQPinv, conj_diag_mul, davisSupportProj]
  congr 3; ext i
  by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
  · simp only [h, ↓reduceIte]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · simp [h]

lemma davisQ_mul_one_sub_support {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    davisQ hG d * (1 - davisSupportProj hG d) = 0 := by
  rw [davisQ, davisSupportProj, ← conj_diag_one hG, conj_diag_sub, conj_diag_mul]
  have hz : (fun i : k =>
      Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) *
        (1 - if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) = fun _ => 0 := by
    ext i
    by_cases h : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
    · simp [h]
    · simp only [h, ↓reduceIte, sub_zero, mul_one]
      exact Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)
  rw [hz, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

lemma davisQ_sq {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) {d : ℝ} (hdG : ‖G‖ ≤ d) :
    davisQ hG d * davisQ hG d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := by
  rw [davisQ, conj_diag_mul]
  have h1 : d ^ 2 • (1 : Matrix k k ℝ) =
      hG.eigenvectorUnitary.1 * Matrix.diagonal (fun _ : k => d ^ 2) * (hG.eigenvectorUnitary.1)ᵀ := by
    have hd : Matrix.diagonal (fun _ : k => d ^ 2) = d ^ 2 • (1 : Matrix k k ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_right_real hG]
  have hG2 : G * G =
      hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i : k => (hG.eigenvalues i) ^ 2) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    conv_lhs => rw [spectral_eq_real hG]
    rw [conj_diag_mul]
    congr 3; ext i; ring
  rw [h1, hG2, conj_diag_sub]
  congr 3; ext i
  have hev : (hG.eigenvalues i) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_eigenvalue_le_l2_opNorm hG i).trans hdG) 2
  have hnn : 0 ≤ d ^ 2 - (hG.eigenvalues i) ^ 2 := sub_nonneg.mpr hev
  exact Real.mul_self_sqrt hnn

lemma davisSupportProj_norm_le_one {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d : ℝ) :
    ‖davisSupportProj hG d‖ ≤ 1 := by
  rw [l2_opNorm_le_iff_posSemidef zero_le_one, one_pow, one_smul, davisSupportProj_transpose]
  rw [davisSupportProj, conj_diag_mul, ← conj_diag_one hG, conj_diag_sub]
  have hdiag : (Matrix.diagonal (fun i : k =>
      (1 : ℝ) - (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0) *
        (if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (1 : ℝ) else 0))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> norm_num
  simpa [conjTranspose_eq_transpose_real] using hdiag.mul_mul_conjTranspose_same hG.eigenvectorUnitary.1

/-- Fundamental Pythagorean decomposition of `E = U G + E_⊥` and quadratic dominance
`E_⊥ᵀ E_⊥ ⪯ Q_dᵀ Q_d` whenever `‖E‖ ≤ d`. -/
lemma davis_perp_le_Q {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    let G := Uᵀ * E
    let E_perp := E - U * G
    Uᵀ * E_perp = 0 ∧
    Eᵀ * E = G * G + E_perpᵀ * E_perp ∧
    ∀ y : k → ℝ, (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) ≤ (davisQ hG d *ᵥ y) ⬝ᵥ (davisQ hG d *ᵥ y) := by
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
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
      _ = G * G + E_perpᵀ * E_perp := by
            rw [hU, hUperp, hperpU, hGt, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
              add_zero, add_zero]
  have hGnorm : ‖G‖ ≤ d := by
    have h1 : ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
    have hUt : ‖Uᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := h1
      _ ≤ 1 * d := mul_le_mul hUt hd (norm_nonneg E) zero_le_one
      _ = d := one_mul d
  have hQsq : davisQ hG d * davisQ hG d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := davisQ_sq hG hGnorm
  have hd0 : 0 ≤ d := (norm_nonneg E).trans hd
  refine ⟨hUperp, hpyth, fun y => ?_⟩
  have hEy : (E *ᵥ y) ⬝ᵥ (E *ᵥ y) ≤ d ^ 2 * (y ⬝ᵥ y) :=
    (l2_opNorm_le_iff_dotProduct hd0).mp hd y
  have hsplit : (E *ᵥ y) ⬝ᵥ (E *ᵥ y) =
      y ⬝ᵥ ((G * G) *ᵥ y) + (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := by
    rw [dotProduct_mulVec_self, hpyth, Matrix.add_mulVec, dotProduct_add, ← dotProduct_mulVec_self]
  have hQy : (davisQ hG d *ᵥ y) ⬝ᵥ (davisQ hG d *ᵥ y) =
      d ^ 2 * (y ⬝ᵥ y) - y ⬝ᵥ ((G * G) *ᵥ y) := by
    rw [dotProduct_mulVec_self, davisQ_transpose, hQsq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-- Key identities for `K_d = E_⊥ Q_d†`: `K_d * Q_d = E_⊥`, `Uᵀ * K_d = 0`, and `‖K_d‖ ≤ 1`. -/
lemma davisK_properties {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    davisK U E hG d * davisQ hG d = E - U * (Uᵀ * E) ∧
    Uᵀ * davisK U E hG d = 0 ∧
    ‖davisK U E hG d‖ ≤ 1 := by
  obtain ⟨hUperp, _, hdom⟩ := davis_perp_le_Q hU hG hd
  set E_perp := E - U * (Uᵀ * E)
  have hKQ : davisK U E hG d * davisQ hG d = E_perp := by
    have hzero : E_perp * (1 - davisSupportProj hG d) = 0 := by
      ext i j
      set y : k → ℝ := (1 - davisSupportProj hG d) *ᵥ Pi.single j 1
      have hQy0 : davisQ hG d *ᵥ y = 0 := by
        rw [Matrix.mulVec_mulVec, davisQ_mul_one_sub_support, Matrix.zero_mulVec]
      have hle := hdom y
      rw [hQy0, dotProduct_zero] at hle
      have hsq : ∑ r : n, ((E_perp *ᵥ y) r) ^ 2 = 0 := by
        rw [← dotProduct_self_eq_sum_sq]
        exact le_antisymm hle (by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hterm : ((E_perp *ᵥ y) i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg ((E_perp *ᵥ y) r))).mp hsq i
          (Finset.mem_univ i)
      have h0 : (E_perp *ᵥ y) i = 0 := sq_eq_zero_iff.mp hterm
      have hentry : (E_perp *ᵥ y) i =
          ((E_perp * (1 - davisSupportProj hG d) : Matrix n k ℝ) i j) := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hentry]
      exact h0
    calc davisK U E hG d * davisQ hG d
        = E_perp * (davisQPinv hG d * davisQ hG d) := by rw [davisK, Matrix.mul_assoc]
      _ = E_perp * davisSupportProj hG d := by rw [davisQPinv_mul_davisQ]
      _ = E_perp - E_perp * (1 - davisSupportProj hG d) := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
      _ = E_perp := by rw [hzero, sub_zero]
  have hUK : Uᵀ * davisK U E hG d = 0 := by
    rw [davisK, ← Matrix.mul_assoc, hUperp, Matrix.zero_mul]
  have hKnorm : ‖davisK U E hG d‖ ≤ 1 := by
    rw [l2_opNorm_le_iff_dotProduct zero_le_one]
    intro x
    set y : k → ℝ := davisQPinv hG d *ᵥ x
    have h1 : (davisK U E hG d *ᵥ x) ⬝ᵥ (davisK U E hG d *ᵥ x) =
        (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := by
      rw [davisK, ← Matrix.mulVec_mulVec]
    have h2 : davisQ hG d *ᵥ y = davisSupportProj hG d *ᵥ x := by
      rw [Matrix.mulVec_mulVec, davisQ_mul_davisQPinv]
    have h3 : (davisSupportProj hG d *ᵥ x) ⬝ᵥ (davisSupportProj hG d *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) :=
      (l2_opNorm_le_iff_dotProduct zero_le_one).mp (davisSupportProj_norm_le_one hG d) x
    calc (davisK U E hG d *ᵥ x) ⬝ᵥ (davisK U E hG d *ᵥ x)
        = (E_perp *ᵥ y) ⬝ᵥ (E_perp *ᵥ y) := h1
      _ ≤ (davisQ hG d *ᵥ y) ⬝ᵥ (davisQ hG d *ᵥ y) := hdom y
      _ = (davisSupportProj hG d *ᵥ x) ⬝ᵥ (davisSupportProj hG d *ᵥ x) := by rw [h2]
      _ ≤ 1 ^ 2 * (x ⬝ᵥ x) := h3
  exact ⟨hKQ, hUK, hKnorm⟩

/-- **Proposition 3.1 (Davis norm-preserving symmetric completion)**:
For any isometry `U`, residual `E` with symmetric `G = Uᵀ E`, and radius `d ≥ ‖E‖`,
`Δ_d = davisDelta U E hG d` is real symmetric, satisfies `Δ_d * U = -E`, `‖Δ_d‖ ≤ d`,
and `rank Δ_d ≤ 2 * |k|`. Moreover, for every matrix `Δ'` satisfying `Δ' * U = -E`,
`‖E‖ ≤ ‖Δ'‖`, so `d = ‖E‖` attains the exact minimum `‖Δ_opt‖ = ‖E‖`. -/
theorem davisDelta_properties {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) :
    (davisDelta U E hG d).IsHermitian ∧
    davisDelta U E hG d * U = -E ∧
    ‖davisDelta U E hG d‖ ≤ d ∧
    (davisDelta U E hG d).rank ≤ 2 * Fintype.card k := by
  set G := Uᵀ * E
  set E_perp := E - U * G
  set K_d := davisK U E hG d
  set Q_d := davisQ hG d
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hQt : Q_dᵀ = Q_d := davisQ_transpose hG d
  obtain ⟨hUperp, _, _⟩ := davis_perp_le_Q hU hG hd
  obtain ⟨hKQ, hUK, hKnorm⟩ := davisK_properties hU hG hd
  have hUperp' : Uᵀ * E_perp = 0 := hUperp
  have hKQ' : K_d * Q_d = E_perp := hKQ
  have hUK' : Uᵀ * K_d = 0 := hUK
  have hperpU : E_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUperp'
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    exact this
  have hKU : K_dᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUK'
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    exact this
  -- 1. Symmetry
  have hSymm : (davisDelta U E hG d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    change (-(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + K_d * G * K_dᵀ)ᵀ =
      -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + K_d * G * K_dᵀ
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hGt, Matrix.mul_assoc]
    abel
  -- 2. Interpolation `Δ_d * U = -E`
  have hInterp : davisDelta U E hG d * U = -E := by
    dsimp only [davisDelta]
    calc (-(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + K_d * G * K_dᵀ) * U
        = -(U * G * (Uᵀ * U)) - E_perp * (Uᵀ * U) - U * (E_perpᵀ * U) + K_d * G * (K_dᵀ * U) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(U * G) - E_perp := by
            rw [hU, hperpU, hKU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero,
              sub_zero, add_zero]
      _ = -E := by simp only [E_perp]; abel
  -- 3. Operator norm bound `‖Δ_d‖ ≤ d`
  have hGnorm : ‖G‖ ≤ d := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * d := mul_le_mul (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU)
          hd (norm_nonneg E) zero_le_one
      _ = d := one_mul d
  have hQsq : Q_d * Q_d = d ^ 2 • (1 : Matrix k k ℝ) - G * G := davisQ_sq hG hGnorm
  have hQG : Q_d * G = G * Q_d := davisQ_comm_G hG d
  have hd0 : 0 ≤ d := (norm_nonneg E).trans hd
  have hNorm : ‖davisDelta U E hG d‖ ≤ d := by
    rw [l2_opNorm_le_iff_dotProduct hd0]
    intro x
    set u : k → ℝ := Uᵀ *ᵥ x
    set w : k → ℝ := K_dᵀ *ᵥ x
    set a : k → ℝ := G *ᵥ u + Q_d *ᵥ w
    set b : k → ℝ := Q_d *ᵥ u - G *ᵥ w
    have hΔx : davisDelta U E hG d *ᵥ x = -(U *ᵥ a + K_d *ᵥ b) := by
      have hEpt : E_perpᵀ = Q_d * K_dᵀ := by
        rw [← hKQ', Matrix.transpose_mul, hQt]
      have hΔeq : davisDelta U E hG d =
          -(U * G * Uᵀ + U * Q_d * K_dᵀ + K_d * Q_d * Uᵀ - K_d * G * K_dᵀ) := by
        dsimp only [davisDelta]
        change -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + K_d * G * K_dᵀ = _
        rw [hEpt, ← hKQ', Matrix.mul_assoc U Q_d K_dᵀ]
        abel
      rw [hΔeq, Matrix.neg_mulVec]
      congr 1
      simp only [a, b, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, u, w]
      abel
    have horth : (U *ᵥ a) ⬝ᵥ (K_d *ᵥ b) = 0 := by
      rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, hUK', Matrix.zero_mulVec, dotProduct_zero]
    have hnormΔ : (davisDelta U E hG d *ᵥ x) ⬝ᵥ (davisDelta U E hG d *ᵥ x) ≤
        a ⬝ᵥ a + b ⬝ᵥ b := by
      rw [hΔx, neg_dotProduct, dotProduct_neg, neg_neg, add_dotProduct, dotProduct_add,
        dotProduct_add, horth, dotProduct_comm (K_d *ᵥ b) (U *ᵥ a), horth, add_zero, zero_add]
      have hUa : (U *ᵥ a) ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ a := isometry_dotProduct hU a
      have hKb : (K_d *ᵥ b) ⬝ᵥ (K_d *ᵥ b) ≤ b ⬝ᵥ b := by
        simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hKnorm b
      linarith
    have hab : a ⬝ᵥ a + b ⬝ᵥ b = d ^ 2 * (u ⬝ᵥ u + w ⬝ᵥ w) := by
      have hcross1 : (G *ᵥ u) ⬝ᵥ (Q_d *ᵥ w) = u ⬝ᵥ ((G * Q_d) *ᵥ w) := by
        rw [mulVec_dotProduct_transpose, hGt, Matrix.mulVec_mulVec]
      have hcross2 : (Q_d *ᵥ u) ⬝ᵥ (G *ᵥ w) = u ⬝ᵥ ((Q_d * G) *ᵥ w) := by
        rw [mulVec_dotProduct_transpose, hQt, Matrix.mulVec_mulVec]
      have hGu : (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ ((G * G) *ᵥ u) := by
        rw [dotProduct_mulVec_self, hGt]
      have hQw : (Q_d *ᵥ w) ⬝ᵥ (Q_d *ᵥ w) = w ⬝ᵥ ((Q_d * Q_d) *ᵥ w) := by
        rw [dotProduct_mulVec_self, hQt]
      have hQu : (Q_d *ᵥ u) ⬝ᵥ (Q_d *ᵥ u) = u ⬝ᵥ ((Q_d * Q_d) *ᵥ u) := by
        rw [dotProduct_mulVec_self, hQt]
      have hGw : (G *ᵥ w) ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ ((G * G) *ᵥ w) := by
        rw [dotProduct_mulVec_self, hGt]
      have hsumGGQ : G * G + Q_d * Q_d = d ^ 2 • (1 : Matrix k k ℝ) := by
        rw [hQsq]; abel
      have hu_sum : u ⬝ᵥ ((G * G) *ᵥ u) + u ⬝ᵥ ((Q_d * Q_d) *ᵥ u) = d ^ 2 * (u ⬝ᵥ u) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, hsumGGQ, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
      have hw_sum : w ⬝ᵥ ((Q_d * Q_d) *ᵥ w) + w ⬝ᵥ ((G * G) *ᵥ w) = d ^ 2 * (w ⬝ᵥ w) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_comm (Q_d * Q_d), hsumGGQ,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      dsimp only [a, b]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, dotProduct_comm (Q_d *ᵥ w) (G *ᵥ u), dotProduct_comm (G *ᵥ w) (Q_d *ᵥ u),
        hcross1, hcross2, hQG, hGu, hQw, hQu, hGw]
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
      have hw_eq : w = K_dᵀ *ᵥ x_perp := by
        dsimp only [x_perp]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKU, Matrix.zero_mulVec, sub_zero]
      have hKtnorm : ‖K_dᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hKnorm
      have hw_le : w ⬝ᵥ w ≤ x_perp ⬝ᵥ x_perp := by
        rw [hw_eq]
        simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hKtnorm x_perp
      linarith
    calc (davisDelta U E hG d *ᵥ x) ⬝ᵥ (davisDelta U E hG d *ᵥ x)
        ≤ a ⬝ᵥ a + b ⬝ᵥ b := hnormΔ
      _ = d ^ 2 * (u ⬝ᵥ u + w ⬝ᵥ w) := hab
      _ ≤ d ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left huw (sq_nonneg d)
  -- 4. Rank bound `rank Δ_d ≤ 2 * |k|`
  have hRank : (davisDelta U E hG d).rank ≤ 2 * Fintype.card k := by
    have hsplit : davisDelta U E hG d =
        (-(U * G) - E_perp) * Uᵀ + (-(U * Q_d) + K_d * G) * K_dᵀ := by
      have hEpt : E_perpᵀ = Q_d * K_dᵀ := by rw [← hKQ', Matrix.transpose_mul, hQt]
      dsimp only [davisDelta]
      change -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ + K_d * G * K_dᵀ = _
      rw [hEpt]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rw [hsplit]
    calc ((-(U * G) - E_perp) * Uᵀ + (-(U * Q_d) + K_d * G) * K_dᵀ).rank
        ≤ ((-(U * G) - E_perp) * Uᵀ).rank + ((-(U * Q_d) + K_d * G) * K_dᵀ).rank :=
            rank_add_le_rank_add_rank _ _
      _ ≤ Fintype.card k + Fintype.card k := by
            refine add_le_add ?_ ?_
            · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
            · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
      _ = 2 * Fintype.card k := by omega
  exact ⟨hSymm, hInterp, hNorm, hRank⟩

/-- Exact norm optimality of `Δ_opt = davisDelta U E hG ‖E‖` (Prop. 3.1):
every matrix `Δ'` satisfying `Δ' * U = -E` has `‖E‖ ≤ ‖Δ'‖`, and `‖Δ_opt‖ = ‖E‖`. -/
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

/-- Interior corner formula for `d > ‖E‖` (Prop. 3.1):
`(d² I - G²) * (Q_d† * Q_d†) = 1` and `K_d * G * K_dᵀ = E_⊥ * G * (Q_d† * Q_d†) * E_⊥ᵀ`. -/
theorem davisDelta_interior_corner {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ < d) :
    let G := Uᵀ * E
    let E_perp := E - U * G
    let invM := davisQPinv hG d * davisQPinv hG d
    (d ^ 2 • (1 : Matrix k k ℝ) - G * G) * invM = 1 ∧
    davisK U E hG d * G * (davisK U E hG d)ᵀ = E_perp * G * invM * E_perpᵀ := by
  intro G E_perp invM
  have hGnorm : ‖G‖ < d := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right
          (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU) (norm_nonneg E)
      _ = ‖E‖ := one_mul _
      _ < d := hd
  have hQsq : davisQ hG d * davisQ hG d = d ^ 2 • (1 : Matrix k k ℝ) - G * G :=
    davisQ_sq hG hGnorm.le
  have hP1 : davisSupportProj hG d = 1 := by
    rw [davisSupportProj, ← conj_diag_one hG]
    congr 3; ext i
    have hpos : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 := by
      have hev : |hG.eigenvalues i| < d := (abs_eigenvalue_le_l2_opNorm hG i).trans_lt hGnorm
      have hsq : (hG.eigenvalues i) ^ 2 < d ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ hev (abs_nonneg _) two_ne_zero
      linarith
    simp [hpos]
  have hinv : (d ^ 2 • (1 : Matrix k k ℝ) - G * G) * invM = 1 := by
    calc (d ^ 2 • (1 : Matrix k k ℝ) - G * G) * (davisQPinv hG d * davisQPinv hG d)
        = davisQ hG d * (davisQ hG d * davisQPinv hG d) * davisQPinv hG d := by
            rw [← hQsq]; simp only [Matrix.mul_assoc]
      _ = davisQ hG d * davisQPinv hG d := by
            conv_lhs => rw [davisQ_mul_davisQPinv, hP1, Matrix.mul_one]
      _ = 1 := (davisQ_mul_davisQPinv hG d).trans hP1
  have hcorner : davisK U E hG d * G * (davisK U E hG d)ᵀ = E_perp * G * invM * E_perpᵀ := by
    dsimp only [davisK, invM]
    rw [Matrix.transpose_mul, davisQPinv_transpose]
    calc E_perp * davisQPinv hG d * G * (davisQPinv hG d * E_perpᵀ)
        = E_perp * (davisQPinv hG d * G) * davisQPinv hG d * E_perpᵀ := by
            simp only [Matrix.mul_assoc]
      _ = E_perp * (G * davisQPinv hG d) * davisQPinv hG d * E_perpᵀ := by
            rw [davisQPinv_comm_G]
      _ = E_perp * G * (davisQPinv hG d * davisQPinv hG d) * E_perpᵀ := by
            simp only [Matrix.mul_assoc]
  exact ⟨hinv, hcorner⟩

/-- Every eigenvalue of `coreLift m A = I_m ⊗ A` is an eigenvalue of `A`. -/
lemma coreLift_eigenvalue_mem {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin m × Fin N) :
    ∃ j : Fin N, (coreLift_isHermitian (m := m) hA).eigenvalues i = hA.eigenvalues j := by
  set hA0 := coreLift_isHermitian (m := m) hA
  set μ := hA0.eigenvalues i
  obtain ⟨U0, hU0_left, _, hA0_eq⟩ := real_symm_spectral_decomp hA0
  set v : Fin m × Fin N → ℝ := U0 *ᵥ Pi.single i 1
  have hv_norm : v ⬝ᵥ v = 1 := by
    rw [isometry_dotProduct hU0_left]; simp [dotProduct, Pi.single_apply]
  have hv_eig : coreLift m A *ᵥ v = μ • v := real_symm_eigenvector_mulVec hU0_left hA0_eq i
  have hex_block : ∃ b : Fin m, (fun r : Fin N => v (b, r)) ⬝ᵥ (fun r : Fin N => v (b, r)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : v ⬝ᵥ v = 0 := by
      rw [dotProduct_self_eq_sum_sq, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => ?_
      simpa [dotProduct_self_eq_sum_sq] using hall b
    linarith
  obtain ⟨b, hb_nz⟩ := hex_block
  set w : Fin N → ℝ := fun r => v (b, r)
  have hAw : A *ᵥ w = μ • w := by
    ext r
    have hrow := congrFun hv_eig (b, r)
    simp only [Matrix.mulVec, dotProduct, coreLift, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [Fintype.sum_prod_type] at hrow
    have hsum : ∑ b' : Fin m, ∑ s : Fin N, (if b = b' then A r s else 0) * v (b', s) =
        ∑ s : Fin N, A r s * v (b, s) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        have hne : b ≠ b' := hb'.symm
        simp [hne]
      · simp
    rw [hsum] at hrow
    exact hrow
  obtain ⟨U_A, hUA_left, hUA_right, hA_eq⟩ := real_symm_spectral_decomp hA
  set c : Fin N → ℝ := U_Aᵀ *ᵥ w
  have hc_nz : c ⬝ᵥ c ≠ 0 := by
    rwa [isometry_dotProduct (by simpa using hUA_right)]
  have hex_j : ∃ j : Fin N, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc_nz
    rw [dotProduct_self_eq_sum_sq]
    exact Finset.sum_eq_zero fun j _ => by simp [hall j]
  obtain ⟨j, hcj⟩ := hex_j
  have hdiag : Matrix.diagonal hA.eigenvalues *ᵥ c = μ • c := by
    have h1 : U_Aᵀ *ᵥ (A *ᵥ w) = Matrix.diagonal hA.eigenvalues *ᵥ c := by
      conv_lhs => rw [hA_eq]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc U_Aᵀ (U_A * Matrix.diagonal hA.eigenvalues) U_Aᵀ,
        ← Matrix.mul_assoc U_Aᵀ U_A, hUA_left, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [← h1, hAw, Matrix.mulVec_smul]
  have hj := congrFun hdiag j
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
  exact ⟨j, (mul_right_cancel₀ hcj hj).symm⟩

/-- **Weyl spectral containment for `B = A₀ + Δ_d`** (Prop. 3.1):
every eigenvalue of `B = coreLift (k+1) A + Δ` with `‖Δ‖ ≤ d` lies within `d` of
some eigenvalue of `A` (`spec(B) ⊆ Λ_d`). -/
theorem coreLift_add_eigenvalue_enclosure {m N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {d : ℝ} (hd : ‖Δ‖ ≤ d) (i : Fin m × Fin N) :
    ∃ j : Fin N, |((coreLift_isHermitian (m := m) hA).add hΔ).eigenvalues i - hA.eigenvalues j| ≤ d := by
  set hA0 := coreLift_isHermitian (m := m) hA
  set hB := hA0.add hΔ
  have hdiff : ‖(coreLift m A + Δ) - coreLift m A‖ ≤ d := by
    simpa [add_sub_cancel_left] using hd
  obtain ⟨l, hl⟩ := weyl_eigenvalue_enclosure hA0 hB hdiff i
  obtain ⟨j, hj⟩ := coreLift_eigenvalue_mem hA l
  exact ⟨j, by rwa [← hj]⟩

end DavisCompletion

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
  rw [hEtU, ← Matrix.mul_assoc U (Uᵀ * E) Uᵀ]
  abel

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
    _ = -E - U * (Uᵀ * E) + U * (Uᵀ * E) := by
          rw [hU, hEtU, Matrix.mul_one, Matrix.mul_one]
    _ = -E := by abel

/-- Elementary 2×2 symmetric quadratic-form bound:
for `a ≥ 0` and any `b, u, v ∈ ℝ`, `a u² + 2 b u v ≤ ((a + √(a² + 4 b²)) / 2) (u² + v²)`. -/
lemma two_by_two_quad_bound {a b u v : ℝ} (ha : 0 ≤ a) :
    a * u ^ 2 + 2 * b * u * v ≤ ((a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2) * (u ^ 2 + v ^ 2) := by
  set lam := (a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2
  have hsq : Real.sqrt (a ^ 2 + 4 * b ^ 2) ^ 2 = a ^ 2 + 4 * b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hlam_ge : a ≤ lam := by
    have h1 : a ≤ Real.sqrt (a ^ 2 + 4 * b ^ 2) := by
      have : a ^ 2 ≤ a ^ 2 + 4 * b ^ 2 := by nlinarith
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
        _ ≤ Real.sqrt (a ^ 2 + 4 * b ^ 2) := Real.sqrt_le_sqrt this
    dsimp only [lam]; linarith
  have hlam_nn : 0 ≤ lam := ha.trans hlam_ge
  have hquad : lam * (lam - a) = b ^ 2 := by
    dsimp only [lam]
    nlinarith [hsq]
  by_cases hlam0 : lam = 0
  · have ha0 : a = 0 := le_antisymm (hlam_ge.trans_eq hlam0) ha
    have hb0 : b = 0 := by
      have : b ^ 2 = 0 := by rw [← hquad, hlam0, zero_mul]
      exact sq_eq_zero_iff.mp this
    simp [hlam0, ha0, hb0]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hdiff : lam * (lam * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * b * u * v)) =
        (b * u - lam * v) ^ 2 := by
      nlinarith [hquad]
    have hge : 0 ≤ lam * (lam * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * b * u * v)) := by
      rw [hdiff]; exact sq_nonneg _
    have hge' : 0 ≤ lam * (u ^ 2 + v ^ 2) - (a * u ^ 2 + 2 * b * u * v) :=
      nonneg_of_mul_nonneg_right hge hlam_pos
    linarith

/-- Disk-maximization inequality (Appendix B proof of Remark 3.2):
for `a, b, R ≥ 0` with `a² + b² ≤ R²`,
`(a + √(a² + 4 b²)) / 2 ≤ (2 / √3) * R`. -/
lemma disk_max_two_div_sqrt_three {a b R : ℝ} (hR : 0 ≤ R)
    (hdisk : a ^ 2 + b ^ 2 ≤ R ^ 2) :
    (a + Real.sqrt (a ^ 2 + 4 * b ^ 2)) / 2 ≤ (2 / Real.sqrt 3) * R := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_le_R : a ≤ R := by
    have : a ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg b]
    exact le_of_sq_le_sq this hR
  have hrhs_nn : 0 ≤ (4 / Real.sqrt 3) * R - a := by
    have hs3_le_4 : Real.sqrt 3 ≤ 4 := by
      have : (3 : ℝ) ≤ 4 ^ 2 := by norm_num
      calc Real.sqrt 3 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt this
        _ = 4 := Real.sqrt_sq (by norm_num)
    have h1 : (1 : ℝ) ≤ 4 / Real.sqrt 3 := (one_le_div hs3_pos).mpr hs3_le_4
    nlinarith
  have hsq_bound : a ^ 2 + 4 * b ^ 2 ≤ ((4 / Real.sqrt 3) * R - a) ^ 2 := by
    have h4 : a ^ 2 + 4 * b ^ 2 ≤ 4 * R ^ 2 - 3 * a ^ 2 := by nlinarith
    have hident : ((4 / Real.sqrt 3) * R - a) ^ 2 - (4 * R ^ 2 - 3 * a ^ 2) =
        4 * (a - R / Real.sqrt 3) ^ 2 := by
      field_simp [hs3_pos.ne']
      nlinarith [hs3_sq]
    nlinarith [sq_nonneg (a - R / Real.sqrt 3)]
  have hsqrt : Real.sqrt (a ^ 2 + 4 * b ^ 2) ≤ (4 / Real.sqrt 3) * R - a := by
    calc Real.sqrt (a ^ 2 + 4 * b ^ 2)
        ≤ Real.sqrt (((4 / Real.sqrt 3) * R - a) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = (4 / Real.sqrt 3) * R - a := Real.sqrt_sq hrhs_nn
  have hhalf : (4 / Real.sqrt 3 * R) / 2 = 2 / Real.sqrt 3 * R := by ring
  linarith

/-- **Remark 3.2 (`rem:reduced-zero-block`)**:
Chen's zero-block symmetric perturbation `Δ₀ = -E Uᵀ - U Eᵀ + U G Uᵀ` satisfies both
`‖Δ₀‖ ≤ (‖G‖ + √(‖G‖² + 4 ‖E_⊥‖²)) / 2` and `‖Δ₀‖ ≤ (2 / √3) ‖E‖`. -/
theorem zeroBlockDelta_norm_bounds {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) :
    let G := Uᵀ * E
    let E_perp := E - U * G
    ‖zeroBlockDelta U E‖ ≤ (‖G‖ + Real.sqrt (‖G‖ ^ 2 + 4 * ‖E_perp‖ ^ 2)) / 2 ∧
    ‖zeroBlockDelta U E‖ ≤ (2 / Real.sqrt 3) * ‖E‖ := by
  intro G E_perp
  have hSymm := zeroBlockDelta_isHermitian U E hG
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hEtU : Eᵀ * U = G := by
    have h := hG.eq
    rwa [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  obtain ⟨hUperp, hpyth, _⟩ := davis_perp_le_Q hU hG le_rfl
  have hUperp' : Uᵀ * E_perp = 0 := hUperp
  have hperpU : E_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUperp'
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    exact this
  have hRay : ∀ w : n → ℝ,
      ∃ a_s b_s : ℝ, 0 ≤ a_s ∧ 0 ≤ b_s ∧ a_s ≤ ‖G‖ ∧ b_s ≤ ‖E_perp‖ ∧
        a_s ^ 2 + b_s ^ 2 ≤ ‖E‖ ^ 2 ∧
        |w ⬝ᵥ (zeroBlockDelta U E *ᵥ w)| ≤
          ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (w ⬝ᵥ w) := by
    intro w
    set x : k → ℝ := Uᵀ *ᵥ w
    set z : n → ℝ := w - U *ᵥ x
    have hUz : Uᵀ *ᵥ z = 0 := by
      dsimp only [z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
    have hw_eq : w = U *ᵥ x + z := by simp [z]
    have hw_pyth : w ⬝ᵥ w = x ⬝ᵥ x + z ⬝ᵥ z := by
      have horth : (U *ᵥ x) ⬝ᵥ z = 0 := by
        rw [mulVec_dotProduct_transpose, hUz, dotProduct_zero]
      conv_lhs => rw [hw_eq]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, isometry_dotProduct hU,
        horth, dotProduct_comm z (U *ᵥ x), horth, add_zero, zero_add]
    have hΔ0_alt : zeroBlockDelta U E = -(U * G * Uᵀ) - E_perp * Uᵀ - U * E_perpᵀ := by
      dsimp only [zeroBlockDelta, E_perp]
      rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub, Matrix.transpose_mul, hGt]
      dsimp only [G]
      rw [Matrix.mul_assoc U (Uᵀ * E) Uᵀ]
      abel
    have hform : w ⬝ᵥ (zeroBlockDelta U E *ᵥ w) =
        -(x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (E_perp *ᵥ x))) := by
      have h1 : (U * G * Uᵀ) *ᵥ w = U *ᵥ (G *ᵥ x) := by
        simp only [← Matrix.mulVec_mulVec, x]
      have h2 : (E_perp * Uᵀ) *ᵥ w = E_perp *ᵥ x := by
        rw [← Matrix.mulVec_mulVec]
      have h3 : (U * E_perpᵀ) *ᵥ w = U *ᵥ (E_perpᵀ *ᵥ z) := by
        rw [← Matrix.mulVec_mulVec, hw_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          hperpU, Matrix.zero_mulVec, zero_add]
      have hwU : ∀ y : k → ℝ, w ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun y => by
        rw [dotProduct_mulVec_transpose]
      have hUperp_w : w ⬝ᵥ (E_perp *ᵥ x) = z ⬝ᵥ (E_perp *ᵥ x) := by
        conv_lhs => rw [hw_eq]
        rw [add_dotProduct]
        have h0 : (U *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) = 0 := by
          rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, hUperp', Matrix.zero_mulVec,
            dotProduct_zero]
        rw [h0, zero_add]
      have hsym : x ⬝ᵥ (E_perpᵀ *ᵥ z) = z ⬝ᵥ (E_perp *ᵥ x) := by
        rw [dotProduct_comm, mulVec_dotProduct_transpose, Matrix.transpose_transpose]
      rw [hΔ0_alt, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
        h1, h2, h3, dotProduct_sub, dotProduct_sub, dotProduct_neg, hwU, hwU, hUperp_w, hsym]
      ring
    have hxx_nn : 0 ≤ x ⬝ᵥ x := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hzz_nn : 0 ≤ z ⬝ᵥ z := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hx0 : x ⬝ᵥ x = 0
    · have hx_zero : x = 0 := by
        ext i
        rw [dotProduct_self_eq_sum_sq] at hx0
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp hx0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp this
      refine ⟨0, 0, le_rfl, le_rfl, norm_nonneg _, norm_nonneg _, by simp, ?_⟩
      simp [hform, hx_zero]
    · have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nn (Ne.symm hx0)
      set rx := Real.sqrt (x ⬝ᵥ x)
      set rz := Real.sqrt (z ⬝ᵥ z)
      have hrx_pos : 0 < rx := Real.sqrt_pos.mpr hxx_pos
      set a_s := |x ⬝ᵥ (G *ᵥ x)| / (x ⬝ᵥ x)
      set b_s := Real.sqrt ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / rx
      have ha_nn : 0 ≤ a_s := by positivity
      have hb_nn : 0 ≤ b_s := by positivity
      have hCS_Gx : |x ⬝ᵥ (G *ᵥ x)| ^ 2 ≤ (x ⬝ᵥ x) * ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) := by
        rw [sq_abs]
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (G *ᵥ x)
      have ha_sq_le : a_s ^ 2 ≤ ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) / (x ⬝ᵥ x) := by
        dsimp only [a_s]
        rw [div_pow, div_le_div_iff₀ (pow_pos hxx_pos 2) hxx_pos]
        nlinarith [hCS_Gx]
      have ha_le : a_s ≤ ‖G‖ := by
        have hGx := (l2_opNorm_le_iff_dotProduct (norm_nonneg G)).mp le_rfl x
        have hsq : a_s ^ 2 ≤ ‖G‖ ^ 2 := by
          calc a_s ^ 2 ≤ ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) / (x ⬝ᵥ x) := ha_sq_le
            _ ≤ (‖G‖ ^ 2 * (x ⬝ᵥ x)) / (x ⬝ᵥ x) :=
                div_le_div_of_nonneg_right hGx hxx_pos.le
            _ = ‖G‖ ^ 2 := mul_div_cancel_right₀ _ hxx_pos.ne'
        exact le_of_sq_le_sq hsq (norm_nonneg G)
      have hb_sq : b_s ^ 2 = ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / (x ⬝ᵥ x) := by
        have hEp_nn : 0 ≤ (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) := by
          rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [b_s, rx]
        rw [div_pow, Real.sq_sqrt hEp_nn, Real.sq_sqrt hxx_nn]
      have hb_le : b_s ≤ ‖E_perp‖ := by
        have hEx := (l2_opNorm_le_iff_dotProduct (norm_nonneg E_perp)).mp le_rfl x
        have hsq : b_s ^ 2 ≤ ‖E_perp‖ ^ 2 := by
          rw [hb_sq, div_le_iff₀ hxx_pos]
          exact hEx
        exact le_of_sq_le_sq hsq (norm_nonneg E_perp)
      have hab_disk : a_s ^ 2 + b_s ^ 2 ≤ ‖E‖ ^ 2 := by
        have hEx := (l2_opNorm_le_iff_dotProduct (norm_nonneg E)).mp le_rfl x
        have hsum_eq : (G *ᵥ x) ⬝ᵥ (G *ᵥ x) + (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) =
            (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
          rw [dotProduct_mulVec_self, dotProduct_mulVec_self, dotProduct_mulVec_self,
            hGt, hpyth, Matrix.add_mulVec, dotProduct_add]
        calc a_s ^ 2 + b_s ^ 2
            ≤ ((G *ᵥ x) ⬝ᵥ (G *ᵥ x)) / (x ⬝ᵥ x) + ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) / (x ⬝ᵥ x) := by
                rw [hb_sq]; exact add_le_add ha_sq_le le_rfl
          _ = ((E *ᵥ x) ⬝ᵥ (E *ᵥ x)) / (x ⬝ᵥ x) := by rw [← add_div, hsum_eq]
          _ ≤ (‖E‖ ^ 2 * (x ⬝ᵥ x)) / (x ⬝ᵥ x) := div_le_div_of_nonneg_right hEx hxx_pos.le
          _ = ‖E‖ ^ 2 := mul_div_cancel_right₀ _ hxx_pos.ne'
      have hCS_z : |z ⬝ᵥ (E_perp *ᵥ x)| ≤ b_s * rx * rz := by
        have hcs : (z ⬝ᵥ (E_perp *ᵥ x)) ^ 2 ≤
            (z ⬝ᵥ z) * ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) := by
          simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (E_perp *ᵥ x)
        have hEp_nn : 0 ≤ (E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x) := by
          rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hrhs : (b_s * rx * rz) ^ 2 = (z ⬝ᵥ z) * ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) := by
          have hbrx : b_s * rx = Real.sqrt ((E_perp *ᵥ x) ⬝ᵥ (E_perp *ᵥ x)) :=
            div_mul_cancel₀ _ hrx_pos.ne'
          rw [hbrx, mul_pow, Real.sq_sqrt hEp_nn, Real.sq_sqrt hzz_nn, mul_comm]
        rw [← sq_abs] at hcs
        exact le_of_sq_le_sq (hrhs ▸ hcs) (by positivity)
      have ha_mul : |x ⬝ᵥ (G *ᵥ x)| = a_s * rx ^ 2 := by
        dsimp only [a_s, rx]
        rw [Real.sq_sqrt hxx_nn]
        exact (div_mul_cancel₀ _ hxx_pos.ne').symm
      refine ⟨a_s, b_s, ha_nn, hb_nn, ha_le, hb_le, hab_disk, ?_⟩
      calc |w ⬝ᵥ (zeroBlockDelta U E *ᵥ w)|
          = |x ⬝ᵥ (G *ᵥ x) + 2 * (z ⬝ᵥ (E_perp *ᵥ x))| := by rw [hform, abs_neg]
        _ ≤ |x ⬝ᵥ (G *ᵥ x)| + 2 * |z ⬝ᵥ (E_perp *ᵥ x)| := by
              simpa [abs_mul] using abs_add_le (x ⬝ᵥ (G *ᵥ x)) (2 * (z ⬝ᵥ (E_perp *ᵥ x)))
        _ ≤ a_s * rx ^ 2 + 2 * b_s * rx * rz := by linarith [ha_mul, hCS_z]
        _ ≤ ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (rx ^ 2 + rz ^ 2) :=
              two_by_two_quad_bound ha_nn
        _ = ((a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2) * (w ⬝ᵥ w) := by
              rw [Real.sq_sqrt hxx_nn, Real.sq_sqrt hzz_nn, hw_pyth]
  constructor
  · refine l2_opNorm_le_of_rayleigh hSymm (by positivity) fun w => ?_
    obtain ⟨a_s, b_s, ha_nn, hb_nn, ha_le, hb_le, _, hbw⟩ := hRay w
    have hmon : (a_s + Real.sqrt (a_s ^ 2 + 4 * b_s ^ 2)) / 2 ≤
        (‖G‖ + Real.sqrt (‖G‖ ^ 2 + 4 * ‖E_perp‖ ^ 2)) / 2 := by
      have hsq : a_s ^ 2 + 4 * b_s ^ 2 ≤ ‖G‖ ^ 2 + 4 * ‖E_perp‖ ^ 2 := by
        have h1 : a_s ^ 2 ≤ ‖G‖ ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
        have h2 : b_s ^ 2 ≤ ‖E_perp‖ ^ 2 := pow_le_pow_left₀ hb_nn hb_le 2
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      linarith
    have hww_nn : 0 ≤ w ⬝ᵥ w := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hbw.trans (mul_le_mul_of_nonneg_right hmon hww_nn)
  · refine l2_opNorm_le_of_rayleigh hSymm (by positivity) fun w => ?_
    obtain ⟨a_s, b_s, ha_nn, _, _, _, hdisk, hbw⟩ := hRay w
    have hmon := disk_max_two_div_sqrt_three (norm_nonneg E) hdisk
    have hww_nn : 0 ≤ w ⬝ᵥ w := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hbw.trans (mul_le_mul_of_nonneg_right hmon hww_nn)

/-- **Sharpness witness for Remark 3.2 at `k = 1`, `N = 2`**:
there exist an isometry `U : Matrix (Fin 2) (Fin 1) ℝ` and unit-norm `E : Matrix (Fin 2) (Fin 1) ℝ`
with `‖Δ₀‖ = 2 / √3 = (2 / √3) ‖E‖`. -/
theorem zeroBlockDelta_sharpness_witness :
    ∃ (U E : Matrix (Fin 2) (Fin 1) ℝ),
      Uᵀ * U = 1 ∧ (Uᵀ * E).IsHermitian ∧ ‖E‖ = 1 ∧
      ‖zeroBlockDelta U E‖ = 2 / Real.sqrt 3 := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0
  let E : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ => if (i : ℕ) = 0 then 1 / Real.sqrt 3 else Real.sqrt (2 / 3)
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hG : (Uᵀ * E).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hEtE : Eᵀ * E = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have h1 : 1 / Real.sqrt 3 * (1 / Real.sqrt 3) = 1 / 3 := by
      field_simp [hs3_pos.ne']; linarith [hs3_sq]
    have h2 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hEnorm : ‖E‖ = 1 := l2_opNorm_eq_one_of_isometry hEtE
  have hupper : ‖zeroBlockDelta U E‖ ≤ 2 / Real.sqrt 3 := by
    have h := (zeroBlockDelta_norm_bounds hU hG).2
    rwa [hEnorm, mul_one] at h
  have hlower : 2 / Real.sqrt 3 ≤ ‖zeroBlockDelta U E‖ := by
    let w : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then Real.sqrt (2 / 3) else Real.sqrt (1 / 3)
    have hw_norm : w ⬝ᵥ w = 1 := by
      simp only [w, dotProduct, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hΔw : zeroBlockDelta U E *ᵥ w = (-(2 / Real.sqrt 3)) • w := by
      ext i
      have hs13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hs23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 :=
        Real.sqrt_div (by norm_num) 3
      fin_cases i
      · simp only [zeroBlockDelta, U, E, w, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        rw [hs13, hs23]
        field_simp [hs3_pos.ne']
        ring
      · simp only [zeroBlockDelta, U, E, w, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        rw [hs13, hs23]
        have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hs3_pos.ne']
        nlinarith [hs2_sq]
    have hbound := (l2_opNorm_le_iff_dotProduct (norm_nonneg (zeroBlockDelta U E))).mp le_rfl w
    rw [hΔw, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hw_norm,
      mul_one, mul_one] at hbound
    have hsq : (2 / Real.sqrt 3) ^ 2 ≤ ‖zeroBlockDelta U E‖ ^ 2 := by
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  exact ⟨U, E, hU, hG, hEnorm, le_antisymm hupper hlower⟩

end ZeroBlockRemark

end PlatosCave
