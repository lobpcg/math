module

public import PlatosCave.BalancedDilation

/-!
# RitzTransfer

Formalization of Theorem 4.3 (`thm:ritz-transfer`: Ritz containment eq. (4.5),
lifted and direct physical residual bounds eq. (4.6), and physical eigenvector
acute-angle sine bound eq. (4.7)), the raw-column bound eq. (4.8), and
Corollary 4.4 (`cor:overlap`: near-collinearity of ghost Ritz vectors eq. (4.9))
from *Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PlatosCave

section AngleAndSpectralResidual

/-- Acute-angle sine `sin ∠(x, v) = ‖(I - v vᵀ)(x / ‖x‖)‖₂` for a nonzero vector `x`
and a unit vector `v`. -/
noncomputable def sinAngle {N : ℕ} (x v : Fin N → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((1 - Matrix.vecMulVec v v) *ᵥ ((‖WithLp.toLp 2 x‖)⁻¹ • x))‖

/-- General spectral lower bound on the residual `(A - θ I) x` relative to `sin ∠(x, v_i)`:
if `v_i` is the `i`-th unit eigenvector of symmetric `A`, `‖x‖ > 0`, and
`∀ l ≠ i, γ ≤ |λ_l - θ|` (`γ > 0`), then
`sin ∠(x, v_i) ≤ ‖(A - θ I) x‖ / (‖x‖ * γ)`. -/
theorem sinAngle_le_residual_div_gap {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin N) {θ γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ l : Fin N, l ≠ i → γ ≤ |hA.eigenvalues l - θ|)
    {x : Fin N → ℝ} (hx : 0 < ‖WithLp.toLp 2 x‖) :
    sinAngle x (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1) ≤
      ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ /
        (‖WithLp.toLp 2 x‖ * γ) := by
  set UA := hA.eigenvectorUnitary.1
  have hUA_L : UAᵀ * UA = 1 := by
    have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hUA_R : UA * UAᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hA_eq : A = UA * Matrix.diagonal hA.eigenvalues * UAᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [Function.comp_def] using h
  set vi : Fin N → ℝ := UA *ᵥ Pi.single i 1
  set ν := ‖WithLp.toLp 2 x‖
  set z : Fin N → ℝ := ν⁻¹ • x
  set c : Fin N → ℝ := UAᵀ *ᵥ z
  have hci : c i = vi ⬝ᵥ z := by
    calc c i = Pi.single i (1 : ℝ) ⬝ᵥ c := by simp [dotProduct, Pi.single_apply]
      _ = vi ⬝ᵥ z := by rw [mulVec_dotProduct_transpose]
  have hPi_z : Matrix.vecMulVec vi vi *ᵥ z = (c i) • vi := by
    ext r
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hci]
    simp only [dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hProj_sq : ((1 - Matrix.vecMulVec vi vi) *ᵥ z) ⬝ᵥ ((1 - Matrix.vecMulVec vi vi) *ᵥ z) =
      ∑ l ∈ Finset.univ.erase i, (c l) ^ 2 := by
    have hvec : (1 - Matrix.vecMulVec vi vi) *ᵥ z = UA *ᵥ (fun l => if l = i then 0 else c l) := by
      have hz : z = UA *ᵥ c := by rw [Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
      calc (1 - Matrix.vecMulVec vi vi) *ᵥ z = z - Matrix.vecMulVec vi vi *ᵥ z := by
              simp [Matrix.sub_mulVec]
        _ = UA *ᵥ c - (c i) • (UA *ᵥ Pi.single i 1) := by rw [hPi_z, hz]
        _ = UA *ᵥ (c - (c i) • Pi.single i 1) := by rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = UA *ᵥ (fun l => if l = i then 0 else c l) := by
              congr 1; ext l; by_cases hl : l = i <;> simp [hl]
    rw [hvec, isometry_dotProduct hUA_L, dotProduct_self_eq_sum_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    simp [hli]
  have hRes_sq : ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) ⬝ᵥ
      ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) =
      ∑ l : Fin N, (hA.eigenvalues l - θ) ^ 2 * (c l) ^ 2 := by
    have hvec : (A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z =
        UA *ᵥ (fun l => (hA.eigenvalues l - θ) * c l) := by
      have hz : z = UA *ᵥ c := by rw [Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
      have hAz : A *ᵥ z = UA *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c) := by
        conv_lhs => rw [hA_eq]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc (A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z = A *ᵥ z - θ • z := by
              simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        _ = UA *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c) - θ • (UA *ᵥ c) := by rw [hAz, hz]
        _ = UA *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c - θ • c) := by
              rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = UA *ᵥ (fun l => (hA.eigenvalues l - θ) * c l) := by
              congr 1; ext l; simp [Matrix.mulVec_diagonal, sub_mul]
    rw [hvec, isometry_dotProduct hUA_L, dotProduct_self_eq_sum_sq]
    congr 1; ext l; ring
  have hineq : γ ^ 2 * (((1 - Matrix.vecMulVec vi vi) *ᵥ z) ⬝ᵥ
      ((1 - Matrix.vecMulVec vi vi) *ᵥ z)) ≤
      ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) ⬝ᵥ
      ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) := by
    rw [hProj_sq, hRes_sq, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hfirst : 0 ≤ (hA.eigenvalues i - θ) ^ 2 * (c i) ^ 2 := by positivity
    have hrest : ∑ l ∈ Finset.univ.erase i, γ ^ 2 * (c l) ^ 2 ≤
        ∑ l ∈ Finset.univ.erase i, (hA.eigenvalues l - θ) ^ 2 * (c l) ^ 2 := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      have hsq : γ ^ 2 ≤ (hA.eigenvalues l - θ) ^ 2 := by
        rw [← sq_abs (hA.eigenvalues l - θ)]
        exact pow_le_pow_left₀ hγ.le (hsep l hli) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    linarith
  have hRes_scale : ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) ⬝ᵥ
      ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ z) =
      ν⁻¹ ^ 2 * (((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) ⬝ᵥ
        ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)) := by
    dsimp only [z]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hRes_scale] at hineq
  have hsq_goal : (sinAngle x vi) ^ 2 ≤
      (‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ / (ν * γ)) ^ 2 := by
    dsimp only [sinAngle]
    rw [norm_toLp_sq, div_pow, mul_pow, norm_toLp_sq]
    have hpos : 0 < ν ^ 2 * γ ^ 2 := mul_pos (pow_pos hx 2) (pow_pos hγ 2)
    rw [le_div_iff₀ hpos]
    have hν2 : ν ^ 2 * ν⁻¹ ^ 2 = 1 := by field_simp [hx.ne']
    have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg ν)
    change ((1 - Matrix.vecMulVec vi vi) *ᵥ z) ⬝ᵥ ((1 - Matrix.vecMulVec vi vi) *ᵥ z) *
        (ν ^ 2 * γ ^ 2) ≤ _
    calc ((1 - Matrix.vecMulVec vi vi) *ᵥ z) ⬝ᵥ ((1 - Matrix.vecMulVec vi vi) *ᵥ z) * (ν ^ 2 * γ ^ 2)
        = ν ^ 2 * (γ ^ 2 * (((1 - Matrix.vecMulVec vi vi) *ᵥ z) ⬝ᵥ ((1 - Matrix.vecMulVec vi vi) *ᵥ z))) := by ring
      _ ≤ ν ^ 2 * (ν⁻¹ ^ 2 * (((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) ⬝ᵥ
            ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x))) := hmul
      _ = (ν ^ 2 * ν⁻¹ ^ 2) * (((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) ⬝ᵥ
            ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)) := by ring
      _ = ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) ⬝ᵥ
            ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) := by rw [hν2, one_mul]
  exact le_of_sq_le_sq hsq_goal (div_nonneg (norm_nonneg _) (mul_nonneg hx.le hγ.le))

/-- **Raw-column Ritz eigenvector bound eq. (4.8)** (`eq:raw-ritz`):
if `(A - θ I) x_hat = F_hat_j *ᵥ y + (β_j * y_last) • q_hat_{j+1}` with `x_hat ≠ 0`
and spectral separation `γ_i > 0`, then
`sin ∠(x_hat, v_i) ≤ (‖F_hat_j *ᵥ y‖ + |β_j * y_last| * ‖q_hat_{j+1}‖) / (‖x_hat‖ * γ_i)`. -/
theorem raw_ritz_angle_bound {N j : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin N) {θ γ β_last : ℝ} (hγ : 0 < γ)
    (hsep : ∀ l : Fin N, l ≠ i → γ ≤ |hA.eigenvalues l - θ|)
    {F_hat_j : Matrix (Fin N) (Fin j) ℝ} {y : Fin j → ℝ}
    {x_hat q_hat_next : Fin N → ℝ} (hx : 0 < ‖WithLp.toLp 2 x_hat‖)
    (hrec : (A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x_hat =
      F_hat_j *ᵥ y + β_last • q_hat_next) :
    sinAngle x_hat (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1) ≤
      (‖WithLp.toLp 2 (F_hat_j *ᵥ y)‖ + |β_last| * ‖WithLp.toLp 2 q_hat_next‖) /
        (‖WithLp.toLp 2 x_hat‖ * γ) := by
  have htri : ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x_hat)‖ ≤
      ‖WithLp.toLp 2 (F_hat_j *ᵥ y)‖ + |β_last| * ‖WithLp.toLp 2 q_hat_next‖ := by
    have hvec : WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x_hat) =
        WithLp.toLp 2 (F_hat_j *ᵥ y) + β_last • WithLp.toLp 2 q_hat_next := by
      ext r; exact congrFun hrec r
    rw [hvec]
    calc ‖WithLp.toLp 2 (F_hat_j *ᵥ y) + β_last • WithLp.toLp 2 q_hat_next‖
        ≤ ‖WithLp.toLp 2 (F_hat_j *ᵥ y)‖ + ‖β_last • WithLp.toLp 2 q_hat_next‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 (F_hat_j *ᵥ y)‖ + |β_last| * ‖WithLp.toLp 2 q_hat_next‖ := by
            rw [norm_smul, Real.norm_eq_abs]
  exact (sinAngle_le_residual_div_gap hA i hγ hsep hx).trans
    (div_le_div_of_nonneg_right htri (mul_nonneg hx.le hγ.le))

/-- Rayleigh-quotient eigenvalue enclosure for a real symmetric matrix `M`:
if `ψ` is a unit vector (`ψ ⬝ᵥ ψ = 1`) with `θ = ψ ⬝ᵥ (M *ᵥ ψ)` and
`∀ r, lo ≤ M.eigenvalues r ≤ hi`, then `lo ≤ θ ≤ hi`. -/
lemma rayleigh_mem_Icc_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {ψ : n → ℝ} (hψ : ψ ⬝ᵥ ψ = 1)
    {lo hi : ℝ} (hlo : ∀ r : n, lo ≤ hM.eigenvalues r) (hhi : ∀ r : n, hM.eigenvalues r ≤ hi) :
    lo ≤ ψ ⬝ᵥ (M *ᵥ ψ) ∧ ψ ⬝ᵥ (M *ᵥ ψ) ≤ hi := by
  set U := hM.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := by
    have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hUR : U * Uᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hM_eq : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [Function.comp_def] using h
  set c : n → ℝ := Uᵀ *ᵥ ψ
  have hc_sum : ∑ r : n, (c r) ^ 2 = 1 := by
    rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUR), hψ]
  have hray : ψ ⬝ᵥ (M *ᵥ ψ) = ∑ r : n, hM.eigenvalues r * (c r) ^ 2 := by
    have hMψ : M *ᵥ ψ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c) := by
      conv_lhs => rw [hM_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hMψ, dotProduct_mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hray]
  constructor
  · calc lo = ∑ r : n, lo * (c r) ^ 2 := by rw [← Finset.mul_sum, hc_sum, mul_one]
      _ ≤ ∑ r : n, hM.eigenvalues r * (c r) ^ 2 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hlo r) (sq_nonneg _)
  · calc ∑ r : n, hM.eigenvalues r * (c r) ^ 2
        ≤ ∑ r : n, hi * (c r) ^ 2 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hhi r) (sq_nonneg _)
      _ = hi := by rw [← Finset.mul_sum, hc_sum, mul_one]

/-- Residual-based Ritz containment for a real symmetric matrix `M`:
if `ψ` is a unit vector with `‖(M - θ I) ψ‖ ≤ ζ`, then `∃ r, |θ - M.eigenvalues r| ≤ ζ`. -/
lemma ritz_dist_spec_le_residual {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {ψ : n → ℝ} (hψ : ψ ⬝ᵥ ψ = 1)
    {θ ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hres : ((M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ) ⬝ᵥ ((M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ) ≤ ζ ^ 2) :
    ∃ r : n, |θ - hM.eigenvalues r| ≤ ζ := by
  set U := hM.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := by
    have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hUR : U * Uᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hM_eq : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [Function.comp_def] using h
  set c : n → ℝ := Uᵀ *ᵥ ψ
  have hc_sum : ∑ r : n, (c r) ^ 2 = 1 := by
    rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUR), hψ]
  have hres_eq : ((M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ) ⬝ᵥ ((M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ) =
      ∑ r : n, (hM.eigenvalues r - θ) ^ 2 * (c r) ^ 2 := by
    have hvec : (M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ = U *ᵥ (fun r => (hM.eigenvalues r - θ) * c r) := by
      have h1 : U *ᵥ c = ψ := by rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
      have hMψ : M *ᵥ ψ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c) := by
        conv_lhs => rw [hM_eq]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc (M - θ • (1 : Matrix n n ℝ)) *ᵥ ψ = M *ᵥ ψ - θ • ψ := by
              simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        _ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c) - θ • (U *ᵥ c) := by rw [hMψ, h1]
        _ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c - θ • c) := by
              rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = U *ᵥ (fun r => (hM.eigenvalues r - θ) * c r) := by
              congr 1; ext r; simp [Matrix.mulVec_diagonal, sub_mul]
    rw [hvec, isometry_dotProduct hUL, dotProduct_self_eq_sum_sq]
    congr 1; ext r; ring
  rw [hres_eq] at hres
  by_contra hnone
  push Not at hnone
  have hex : ∃ r : n, 0 < (c r) ^ 2 := by
    by_contra hall; push Not at hall
    have : ∑ r : n, (c r) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ => le_antisymm (hall r) (sq_nonneg _)
    linarith
  have hstrict : ∑ r : n, ζ ^ 2 * (c r) ^ 2 < ∑ r : n, (hM.eigenvalues r - θ) ^ 2 * (c r) ^ 2 := by
    refine Finset.sum_lt_sum (fun r _ => ?_) ?_
    · have hr := hnone r
      rw [abs_sub_comm] at hr
      have hsq : ζ ^ 2 < (hM.eigenvalues r - θ) ^ 2 := by
        rw [← sq_abs (hM.eigenvalues r - θ)]
        exact pow_lt_pow_left₀ hr hζ0 two_ne_zero
      exact mul_le_mul_of_nonneg_right hsq.le (sq_nonneg _)
    · obtain ⟨r0, hr0⟩ := hex
      refine ⟨r0, Finset.mem_univ r0, ?_⟩
      have hr := hnone r0
      rw [abs_sub_comm] at hr
      have hsq : ζ ^ 2 < (hM.eigenvalues r0 - θ) ^ 2 := by
        rw [← sq_abs (hM.eigenvalues r0 - θ)]
        exact pow_lt_pow_left₀ hr hζ0 two_ne_zero
      exact mul_lt_mul_of_pos_right hsq hr0
  rw [← Finset.mul_sum, hc_sum, mul_one] at hstrict
  linarith

/-- **Theorem 4.3 (`thm:ritz-transfer`, Ritz containment and physical Ritz-vector accuracy)**:
Under the balanced dilation of Theorem 4.1, for any unit Ritz vector `y` of `T_j` with
Ritz value `θ`, lifted residual `ζ = |β_j * y_j|`, and physical shadow `x = Q_j y`:
1. `dist(θ, spec A) ≤ δ + ζ` and `lam_min - δ ≤ θ ≤ lam_max + δ` (eq. (4.5)),
2. `‖(A - θ I) x‖ ≤ min (√m * δ + ζ) (‖F_j‖ + ζ)` (eq. (4.6)),
3. If `ν = ‖x‖ > 0` and `γ_i > 0` separates `θ` from `λ_l (l ≠ i)`, then
   `sin ∠(x, v_i) ≤ min (√m * δ + ζ) (‖F_j‖ + ζ) / (ν * γ_i) ≤ (√(2m) * δ + ζ) / (ν * γ_i)` (eq. (4.7)). -/
theorem ritz_transfer {m N j : ℕ} (hm : 0 < m) (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {δ : ℝ} (hδ : ‖Δ‖ ≤ δ)
    {U_j : Matrix (Fin m × Fin N) (Fin j) ℝ} (hUj : U_jᵀ * U_j = 1)
    {u_next : Fin m × Fin N → ℝ} (hu_next : u_next ⬝ᵥ u_next = 1)
    (hU_next_orth : U_jᵀ *ᵥ u_next = 0)
    {q_next : Fin N → ℝ} (hq_next : q_next ⬝ᵥ q_next = 1)
    (hRec_next : blockSumMap m N *ᵥ u_next = q_next)
    {Q_j F_j : Matrix (Fin N) (Fin j) ℝ}
    (hRec_j : blockSumMap m N * U_j = Q_j)
    {T_j : Matrix (Fin j) (Fin j) ℝ} {y : Fin j → ℝ} (hy : y ⬝ᵥ y = 1)
    {θ β_last : ℝ} (hRitz : T_j *ᵥ y = θ • y)
    -- Exact lifted recurrence on `B = coreLift m A + Δ`:
    (hLift_rec : (coreLift m A + Δ) *ᵥ (U_j *ᵥ y) = U_j *ᵥ (T_j *ᵥ y) + β_last • u_next)
    -- Direct physical recurrence on `A`:
    (hPhys_rec : A *ᵥ (Q_j *ᵥ y) = Q_j *ᵥ (T_j *ᵥ y) + β_last • q_next + F_j *ᵥ y)
    {lam_min lam_max : ℝ}
    (hmin : ∀ l : Fin N, lam_min ≤ hA.eigenvalues l)
    (hmax : ∀ l : Fin N, hA.eigenvalues l ≤ lam_max) :
    let ζ := |β_last|
    let x := Q_j *ᵥ y
    -- (1) eq. (4.5): `dist(θ, spec A) ≤ δ + ζ` and `lam_min - δ ≤ θ ≤ lam_max + δ`
    (∃ l : Fin N, |θ - hA.eigenvalues l| ≤ δ + ζ) ∧
    (lam_min - δ ≤ θ ∧ θ ≤ lam_max + δ) ∧
    -- (2) eq. (4.6): `‖(A - θ I) x‖ ≤ min (√m * δ + ζ) (‖F_j‖ + ζ)`
    ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ ≤
      min (Real.sqrt m * δ + ζ) (‖F_j‖ + ζ) ∧
    -- (3) eq. (4.7): physical Ritz-vector angle bound
    (∀ (i : Fin N) {γ : ℝ}, 0 < γ →
      (∀ l : Fin N, l ≠ i → γ ≤ |hA.eigenvalues l - θ|) →
      0 < ‖WithLp.toLp 2 x‖ →
      sinAngle x (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1) ≤
        min (Real.sqrt m * δ + ζ) (‖F_j‖ + ζ) / (‖WithLp.toLp 2 x‖ * γ) ∧
      min (Real.sqrt m * δ + ζ) (‖F_j‖ + ζ) / (‖WithLp.toLp 2 x‖ * γ) ≤
        (Real.sqrt (2 * (m : ℝ)) * δ + ζ) / (‖WithLp.toLp 2 x‖ * γ)) := by
  intro ζ x
  have hδ0 : 0 ≤ δ := (norm_nonneg Δ).trans hδ
  set B := coreLift m A + Δ
  have hB : B.IsHermitian := (coreLift_isHermitian hA).add hΔ
  set ψ : Fin m × Fin N → ℝ := U_j *ᵥ y
  have hψ_norm : ψ ⬝ᵥ ψ = 1 := by rw [isometry_dotProduct hUj, hy]
  have hBψ_res : (B - θ • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ ψ =
      β_last • u_next := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLift_rec, hRitz,
      Matrix.mulVec_smul]
    ext s; simp [ψ]
  have hψ_ray : ψ ⬝ᵥ (B *ᵥ ψ) = θ := by
    have horth : ψ ⬝ᵥ u_next = 0 := by
      dsimp only [ψ]
      rw [mulVec_dotProduct_transpose, hU_next_orth, dotProduct_zero]
    rw [hLift_rec, hRitz, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hψ_norm, horth, mul_one, mul_zero, add_zero]
  -- (1a) `dist(θ, spec A) ≤ δ + ζ`
  have hRes_sq : ((B - θ • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ ψ) ⬝ᵥ
      ((B - θ • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ ψ) ≤ ζ ^ 2 := by
    rw [hBψ_res, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu_next, mul_one,
      ← sq, sq_abs]
  obtain ⟨r, hr⟩ := ritz_dist_spec_le_residual hB hψ_norm (abs_nonneg β_last) hRes_sq
  obtain ⟨l, hl⟩ := coreLift_add_eigenvalue_enclosure hA hΔ hδ r
  have hdist : ∃ l : Fin N, |θ - hA.eigenvalues l| ≤ δ + ζ := by
    refine ⟨l, ?_⟩
    have htri : |θ - hA.eigenvalues l| ≤ |θ - hB.eigenvalues r| +
        |hB.eigenvalues r - hA.eigenvalues l| := by
      have : θ - hA.eigenvalues l = (θ - hB.eigenvalues r) + (hB.eigenvalues r - hA.eigenvalues l) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  -- (1b) `lam_min - δ ≤ θ ≤ lam_max + δ`
  have hrange : lam_min - δ ≤ θ ∧ θ ≤ lam_max + δ := by
    have hlo : ∀ r' : Fin m × Fin N, lam_min - δ ≤ hB.eigenvalues r' := by
      intro r'
      obtain ⟨l', hl'⟩ := coreLift_add_eigenvalue_enclosure hA hΔ hδ r'
      have h1 := (abs_le.mp hl').1
      linarith [hmin l']
    have hhi : ∀ r' : Fin m × Fin N, hB.eigenvalues r' ≤ lam_max + δ := by
      intro r'
      obtain ⟨l', hl'⟩ := coreLift_add_eigenvalue_enclosure hA hΔ hδ r'
      have h2 := (abs_le.mp hl').2
      linarith [hmax l']
    have hray := rayleigh_mem_Icc_of_eigenvalues hB hψ_norm hlo hhi
    rwa [hψ_ray] at hray
  -- (2) Physical residual: both lifted bound `√m * δ + ζ` and direct bound `‖F_j‖ + ζ`
  have hres_lifted : ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ ≤
      Real.sqrt m * δ + ζ := by
    have hx_eq : x = blockSumMap m N *ᵥ ψ := by
      dsimp only [x, ψ]; rw [Matrix.mulVec_mulVec, hRec_j]
    have hsplit : (A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x =
        -(blockSumMap m N *ᵥ (Δ *ᵥ ψ)) + β_last • q_next := by
      have hA_comm : A *ᵥ (blockSumMap m N *ᵥ ψ) = blockSumMap m N *ᵥ (coreLift m A *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec (M := A) (N := blockSumMap m N),
          Matrix.mulVec_mulVec (M := blockSumMap m N) (N := coreLift m A),
          coreLift_intertwines_blockSum]
      have hB_eq : blockSumMap m N *ᵥ (coreLift m A *ᵥ ψ) + blockSumMap m N *ᵥ (Δ *ᵥ ψ) =
          θ • x + β_last • q_next := by
        rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, hLift_rec, hRitz, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hRec_next, hx_eq]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx_eq, hA_comm]
      ext s
      rw [hx_eq] at hB_eq
      have hs := congrFun hB_eq s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
      linarith
    have hvec : WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) =
        -(WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ))) + β_last • WithLp.toLp 2 q_next := by
      ext s; exact congrFun hsplit s
    have hterm1 : ‖WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ))‖ ≤ Real.sqrt m * δ := by
      have hDnorm : ‖blockSumMap m N‖ = Real.sqrt m := blockSumMap_l2_opNorm hm hN
      have hDΔ : ‖blockSumMap m N * Δ‖ ≤ Real.sqrt m * δ := by
        calc ‖blockSumMap m N * Δ‖ ≤ ‖blockSumMap m N‖ * ‖Δ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ Real.sqrt m * δ := by
                rw [hDnorm]; exact mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)
      have hsq : ‖WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ))‖ ^ 2 ≤ (Real.sqrt m * δ) ^ 2 := by
        rw [norm_toLp_sq, Matrix.mulVec_mulVec]
        have h1 := (l2_opNorm_le_iff_dotProduct (by positivity)).mp hDΔ ψ
        rwa [hψ_norm, mul_one] at h1
      exact le_of_sq_le_sq hsq (by positivity)
    have hterm2 : ‖β_last • WithLp.toLp 2 q_next‖ = ζ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hq1 : ‖WithLp.toLp 2 q_next‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 q_next‖ ^ 2 = 1 ^ 2 := by rw [norm_toLp_sq, hq_next, one_pow]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      rw [hq1, mul_one]
    rw [hvec]
    calc ‖-(WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ))) + β_last • WithLp.toLp 2 q_next‖
        ≤ ‖-(WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ)))‖ + ‖β_last • WithLp.toLp 2 q_next‖ :=
            norm_add_le _ _
      _ = ‖WithLp.toLp 2 (blockSumMap m N *ᵥ (Δ *ᵥ ψ))‖ + ζ := by rw [norm_neg, hterm2]
      _ ≤ Real.sqrt m * δ + ζ := by linarith
  have hres_direct : ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ ≤
      ‖F_j‖ + ζ := by
    have hsplit : (A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x =
        F_j *ᵥ y + β_last • q_next := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPhys_rec, hRitz,
        Matrix.mulVec_smul]
      ext s; simp [x]; ring
    have hvec : WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x) =
        WithLp.toLp 2 (F_j *ᵥ y) + β_last • WithLp.toLp 2 q_next := by
      ext s; exact congrFun hsplit s
    have hF : ‖WithLp.toLp 2 (F_j *ᵥ y)‖ ≤ ‖F_j‖ := by
      have hsq : ‖WithLp.toLp 2 (F_j *ᵥ y)‖ ^ 2 ≤ ‖F_j‖ ^ 2 := by
        rw [norm_toLp_sq]
        have h1 := (l2_opNorm_le_iff_dotProduct (norm_nonneg F_j)).mp le_rfl y
        rwa [hy, mul_one] at h1
      exact le_of_sq_le_sq hsq (norm_nonneg F_j)
    have hterm2 : ‖β_last • WithLp.toLp 2 q_next‖ = ζ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hq1 : ‖WithLp.toLp 2 q_next‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 q_next‖ ^ 2 = 1 ^ 2 := by rw [norm_toLp_sq, hq_next, one_pow]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      rw [hq1, mul_one]
    rw [hvec]
    calc ‖WithLp.toLp 2 (F_j *ᵥ y) + β_last • WithLp.toLp 2 q_next‖
        ≤ ‖WithLp.toLp 2 (F_j *ᵥ y)‖ + ‖β_last • WithLp.toLp 2 q_next‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 (F_j *ᵥ y)‖ + ζ := by rw [hterm2]
      _ ≤ ‖F_j‖ + ζ := by linarith
  have hres_min : ‖WithLp.toLp 2 ((A - θ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ x)‖ ≤
      min (Real.sqrt m * δ + ζ) (‖F_j‖ + ζ) := le_min hres_lifted hres_direct
  refine ⟨hdist, hrange, hres_min, fun i γ hγ hsep hx => ?_⟩
  have hden_pos : 0 < ‖WithLp.toLp 2 x‖ * γ := mul_pos hx hγ
  constructor
  · exact (sinAngle_le_residual_div_gap hA i hγ hsep hx).trans
      (div_le_div_of_nonneg_right hres_min hden_pos.le)
  · refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsqrt_le : Real.sqrt m ≤ Real.sqrt (2 * (m : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    calc min (Real.sqrt m * δ + ζ) (‖F_j‖ + ζ)
        ≤ Real.sqrt m * δ + ζ := min_le_left _ _
      _ ≤ Real.sqrt (2 * (m : ℝ)) * δ + ζ := by
            linarith [mul_le_mul_of_nonneg_right hsqrt_le hδ0]

end AngleAndSpectralResidual

section GhostOverlap

/-- **Corollary 4.4 (`cor:overlap`, Collinearity of ghost Ritz vectors)**:
if two unit vectors `z₁, z₂ ∈ ℝ^N` satisfy `‖(I - v vᵀ) z_r‖ ≤ t_r ≤ 1` (`r = 1, 2`)
for a unit vector `v`, then
`|z₁ ⬝ᵥ z₂| ≥ √(1 - t₁²) √(1 - t₂²) - t₁ t₂` (eq. (4.9)),
and whenever `t₁, t₂ ≤ t ≤ 1`, `|z₁ ⬝ᵥ z₂| ≥ 1 - 2 t²`. -/
theorem ghost_collinearity {N : ℕ} {z₁ z₂ v : Fin N → ℝ}
    (hz₁ : z₁ ⬝ᵥ z₁ = 1) (hz₂ : z₂ ⬝ᵥ z₂ = 1) (hv : v ⬝ᵥ v = 1)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₂0 : 0 ≤ t₂) (_ht₁1 : t₁ ≤ 1) (_ht₂1 : t₂ ≤ 1)
    (hsin₁ : ‖WithLp.toLp 2 ((1 - Matrix.vecMulVec v v) *ᵥ z₁)‖ ≤ t₁)
    (hsin₂ : ‖WithLp.toLp 2 ((1 - Matrix.vecMulVec v v) *ᵥ z₂)‖ ≤ t₂) :
    Real.sqrt (1 - t₁ ^ 2) * Real.sqrt (1 - t₂ ^ 2) - t₁ * t₂ ≤ |z₁ ⬝ᵥ z₂| ∧
    ∀ t : ℝ, t₁ ≤ t → t₂ ≤ t → t ≤ 1 → 1 - 2 * t ^ 2 ≤ |z₁ ⬝ᵥ z₂| := by
  set a₁ := v ⬝ᵥ z₁
  set a₂ := v ⬝ᵥ z₂
  set h₁ := (1 - Matrix.vecMulVec v v) *ᵥ z₁
  set h₂ := (1 - Matrix.vecMulVec v v) *ᵥ z₂
  have hdecomp : ∀ z : Fin N → ℝ,
      z = (v ⬝ᵥ z) • v + (1 - Matrix.vecMulVec v v) *ᵥ z ∧
      v ⬝ᵥ ((1 - Matrix.vecMulVec v v) *ᵥ z) = 0 := by
    intro z
    have hPi_ : Matrix.vecMulVec v v *ᵥ z = (v ⬝ᵥ z) • v := by
      ext r
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    have h1 : z = (v ⬝ᵥ z) • v + (1 - Matrix.vecMulVec v v) *ᵥ z := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPi_]; abel
    have h2 : v ⬝ᵥ ((1 - Matrix.vecMulVec v v) *ᵥ z) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPi_, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hv, mul_one, sub_self]
    exact ⟨h1, h2⟩
  have hpyth₁ : a₁ ^ 2 + h₁ ⬝ᵥ h₁ = 1 := by
    obtain ⟨hd, ho⟩ := hdecomp z₁
    have h := hz₁
    conv_lhs at h => rw [hd]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hv, ho, dotProduct_comm h₁ v, ho] at h
    linarith
  have hpyth₂ : a₂ ^ 2 + h₂ ⬝ᵥ h₂ = 1 := by
    obtain ⟨hd, ho⟩ := hdecomp z₂
    have h := hz₂
    conv_lhs at h => rw [hd]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hv, ho, dotProduct_comm h₂ v, ho] at h
    linarith
  have hdot : z₁ ⬝ᵥ z₂ = a₁ * a₂ + h₁ ⬝ᵥ h₂ := by
    obtain ⟨hd₁, ho₁⟩ := hdecomp z₁
    obtain ⟨hd₂, ho₂⟩ := hdecomp z₂
    conv_lhs => rw [hd₁, hd₂]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hv, ho₂, dotProduct_comm h₁ v, ho₁]
    ring
  have hh₁_sq : h₁ ⬝ᵥ h₁ ≤ t₁ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hsin₁ 2
    rwa [norm_toLp_sq] at this
  have hh₂_sq : h₂ ⬝ᵥ h₂ ≤ t₂ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hsin₂ 2
    rwa [norm_toLp_sq] at this
  have ha₁_ge : Real.sqrt (1 - t₁ ^ 2) ≤ |a₁| := by
    have h1 : 1 - t₁ ^ 2 ≤ |a₁| ^ 2 := by rw [sq_abs]; linarith
    calc Real.sqrt (1 - t₁ ^ 2) ≤ Real.sqrt (|a₁| ^ 2) := Real.sqrt_le_sqrt h1
      _ = |a₁| := Real.sqrt_sq (abs_nonneg _)
  have ha₂_ge : Real.sqrt (1 - t₂ ^ 2) ≤ |a₂| := by
    have h2 : 1 - t₂ ^ 2 ≤ |a₂| ^ 2 := by rw [sq_abs]; linarith
    calc Real.sqrt (1 - t₂ ^ 2) ≤ Real.sqrt (|a₂| ^ 2) := Real.sqrt_le_sqrt h2
      _ = |a₂| := Real.sqrt_sq (abs_nonneg _)
  have hCS : |h₁ ⬝ᵥ h₂| ≤ t₁ * t₂ := by
    have h1 : (h₁ ⬝ᵥ h₂) ^ 2 ≤ (h₁ ⬝ᵥ h₁) * (h₂ ⬝ᵥ h₂) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h₁ h₂
    have hnn₁ : 0 ≤ h₁ ⬝ᵥ h₁ := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (h₁ ⬝ᵥ h₁) * (h₂ ⬝ᵥ h₂) ≤ t₁ ^ 2 * t₂ ^ 2 :=
      mul_le_mul hh₁_sq hh₂_sq (by rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hsq : |h₁ ⬝ᵥ h₂| ^ 2 ≤ (t₁ * t₂) ^ 2 := by
      rw [sq_abs, mul_pow]; exact h1.trans h2
    exact le_of_sq_le_sq hsq (mul_nonneg ht₁0 ht₂0)
  have hmain : Real.sqrt (1 - t₁ ^ 2) * Real.sqrt (1 - t₂ ^ 2) - t₁ * t₂ ≤ |z₁ ⬝ᵥ z₂| := by
    have hrev : |a₁ * a₂| - |h₁ ⬝ᵥ h₂| ≤ |a₁ * a₂ + h₁ ⬝ᵥ h₂| := by
      have := abs_sub_abs_le_abs_sub (a₁ * a₂) (-(h₁ ⬝ᵥ h₂))
      simpa [sub_neg_eq_add, abs_neg] using this
    have hprod : Real.sqrt (1 - t₁ ^ 2) * Real.sqrt (1 - t₂ ^ 2) ≤ |a₁ * a₂| := by
      rw [abs_mul]
      exact mul_le_mul ha₁_ge ha₂_ge (Real.sqrt_nonneg _) (abs_nonneg _)
    rw [hdot]
    linarith
  refine ⟨hmain, fun t ht₁ ht₂ ht1 => ?_⟩
  have ht0 : 0 ≤ t := ht₁0.trans ht₁
  have h1 : 1 - t ^ 2 ≤ 1 - t₁ ^ 2 := by nlinarith
  have h2 : 1 - t ^ 2 ≤ 1 - t₂ ^ 2 := by nlinarith
  have hs1 : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - t₁ ^ 2) := Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - t₂ ^ 2) := Real.sqrt_le_sqrt h2
  have hprod : 1 - t ^ 2 ≤ Real.sqrt (1 - t₁ ^ 2) * Real.sqrt (1 - t₂ ^ 2) := by
    have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith
    calc 1 - t ^ 2 = Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) := (Real.mul_self_sqrt hnn).symm
      _ ≤ Real.sqrt (1 - t₁ ^ 2) * Real.sqrt (1 - t₂ ^ 2) :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht12 : t₁ * t₂ ≤ t ^ 2 := by nlinarith
  linarith

end GhostOverlap

end PlatosCave
