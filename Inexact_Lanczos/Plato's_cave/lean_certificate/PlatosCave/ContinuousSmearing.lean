module

public import PlatosCave.PlatoCaveCore
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Continuous Smearing Completion (Proposition A.3, `prop:continuous-balanced`)

This module formalizes Proposition A.3 of
*Repeated Lanczos eigenvectors as reflections in Plato's cave*:
relaxing strict band isolation on a purely absolutely continuous self-adjoint model
over `Λ = ⋃_i [λ_i - r, λ_i + r]` avoids the exponential `(a/r)^k` moment-matrix-inversion
obstruction of Theorem 6.1, achieving exact compression `J_ac^* A_ac J_ac = L_ac^* A_ac L_ac =
D_ac A_ac L_ac = A`, exact recovery `D_ac φ̃_j = V(:, j)`, mild conditioning
`‖P_ac‖ = ‖D_ac‖ = κ_ac = 2(2a + r + η) M_V / η`, strict intertwining
`‖A_ac J_ac - J_ac A‖ < η`, and controlled incoming leakage `< η / (g_i - r)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial BigOperators ENNReal NNReal Interval
open MeasureTheory Polynomial

namespace PlatosCave

noncomputable section

lemma sm_specU_left {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary.1)ᵀ * hM.eigenvectorUnitary.1 = 1 := by
  have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

lemma sm_specU_right {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.eigenvectorUnitary.1 * (hM.eigenvectorUnitary.1)ᵀ = 1 := by
  have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

lemma sm_specU_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.1 * Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary.1)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_real] at h
  simpa [Function.comp_def] using h

/-! ### Section 1: Matrix Helpers (`symmSqrt`, `matCLM_rect`) -/

section MatrixHelpers

/-- Symmetric positive semidefinite square root of a symmetric matrix `M` via spectral decomposition. -/
def symmSqrt {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    Matrix (Fin N) (Fin N) ℝ :=
  hM.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : Fin N => Real.sqrt (max 0 (hM.eigenvalues i))) *
    (hM.eigenvectorUnitary.1)ᵀ

lemma symmSqrt_transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    (symmSqrt hM)ᵀ = symmSqrt hM := by
  simp [symmSqrt, Matrix.transpose_mul, Matrix.mul_assoc]

lemma symmSqrt_mul_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) :
    symmSqrt hM.1 * symmSqrt hM.1 = M := by
  set U := hM.1.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := sm_specU_left hM.1
  have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := sm_specU_decomp hM.1
  have hev_nn : ∀ i : Fin N, 0 ≤ hM.1.eigenvalues i := fun i => by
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

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`
induced by a rectangular matrix `M : Matrix (Fin m) (Fin n) ℝ`. -/
def matCLM_rect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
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

lemma matCLM_rect_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (matCLM_rect M).adjoint = matCLM_rect Mᵀ := by
  ext1 y
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪matCLM_rect M x, y⟫_ℝ = (M *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
    simp [matCLM_rect, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h2 : ⟪x, matCLM_rect Mᵀ y⟫_ℝ = x.ofLp ⬝ᵥ (Mᵀ *ᵥ y.ofLp) := by
    simp [matCLM_rect, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [h1, h2, mulVec_dotProduct_transpose]

lemma matCLM_rect_comp {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin p) ℝ) :
    (matCLM_rect M).comp (matCLM_rect N) = matCLM_rect (M * N) := by
  ext1 x; ext s
  change (M *ᵥ (N *ᵥ x.ofLp)) s = ((M * N) *ᵥ x.ofLp) s
  rw [Matrix.mulVec_mulVec]

lemma matCLM_eq_rect {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matCLM A = matCLM_rect A := by
  ext1 x; rfl

lemma matCLM_norm_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖matCLM A‖ ≤ ‖A‖ := by
  unfold matCLM
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

end MatrixHelpers

/-! ### Section 2: Smeared Spectral Kernel `K(S, ε_*)` -/

section SmearedKernel

/-- One scalar component `L²([μ - ε, μ + ε], dt)` of the smeared kernel `K(S, ε)`. -/
abbrev SmearComp (μ eps : ℝ) := Lp ℝ 2 (volume.restrict (Set.Icc (μ - eps) (μ + eps)))

/-- Multiplication by `t` on `SmearComp μ eps`. -/
def smearCompOp (μ : ℝ) {eps : ℝ} (heps : 0 < eps) :
    SmearComp μ eps →L[ℝ] SmearComp μ eps :=
  mulOp id measurable_id.aestronglyMeasurable
    (add_nonneg (abs_nonneg μ) heps.le)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      change |t| ≤ |μ| + eps
      have h1 : |t - μ| ≤ eps := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : |t| ≤ |t - μ| + |μ| := by simpa using abs_add_le (t - μ) μ
      linarith)

lemma smearCompOp_coeFn (μ : ℝ) {eps : ℝ} (heps : 0 < eps) (f : SmearComp μ eps) :
    (smearCompOp μ heps f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (μ - eps) (μ + eps))]
      fun t => t * f t :=
  mulOp_coeFn _ _ _ _ f

lemma smearCompOp_selfAdj (μ : ℝ) {eps : ℝ} (heps : 0 < eps) (f g : SmearComp μ eps) :
    ⟪smearCompOp μ heps f, g⟫_ℝ = ⟪f, smearCompOp μ heps g⟫_ℝ :=
  mulOp_selfAdj _ _ _ _ f g

lemma smearComp_measure_fin (μ : ℝ) {eps : ℝ} :
    volume.restrict (Set.Icc (μ - eps) (μ + eps)) (Set.Icc (μ - eps) (μ + eps)) ≠ ∞ := by
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- Normalized constant unit function `χ(t) = (2 ε)^{-1/2} 1_{[μ - ε, μ + ε]}(t)`. -/
def smearUnit (μ : ℝ) {eps : ℝ} (_heps : 0 < eps) : SmearComp μ eps :=
  (Real.sqrt (2 * eps))⁻¹ •
    indicatorConstLp 2 measurableSet_Icc (smearComp_measure_fin μ) (1 : ℝ)

lemma smearUnit_coeFn (μ : ℝ) {eps : ℝ} (heps : 0 < eps) :
    (smearUnit μ heps : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (μ - eps) (μ + eps))]
      fun _ => (Real.sqrt (2 * eps))⁻¹ := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 * eps))⁻¹
      (indicatorConstLp 2 measurableSet_Icc (smearComp_measure_fin μ) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Set.Icc (μ - eps) (μ + eps)))
      (hs := measurableSet_Icc) (hμs := smearComp_measure_fin μ) (c := (1 : ℝ)),
    ae_restrict_mem measurableSet_Icc] with t hsm hind ht
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  dsimp only [smearUnit]
  rw [hsm, hind, Set.indicator_of_mem ht, mul_one]

lemma smearUnit_norm (μ : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ‖smearUnit μ heps‖ = 1 := by
  have h2eps : 0 < 2 * eps := by linarith
  have hsq : ‖smearUnit μ heps‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, smearUnit, real_inner_smul_left, real_inner_smul_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Icc measurableSet_Icc
        (smearComp_measure_fin μ) (smearComp_measure_fin μ),
      Set.inter_self, measureReal_def, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hsqrt2 : (Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹ = (2 * eps)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h2eps.le]
    have hdiff : (μ + eps) - (μ - eps) = 2 * eps := by ring
    rw [hdiff, ← mul_assoc, hsqrt2, inv_mul_cancel₀ h2eps.ne', one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma smearUnit_mean (μ : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ⟪smearUnit μ heps, smearCompOp μ heps (smearUnit μ heps)⟫_ℝ = μ := by
  have h2eps : 0 < 2 * eps := by linarith
  have hsqrt2 : (Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹ = (2 * eps)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2eps.le]
  rw [L2.inner_def]
  have hint_eq : ∫ t, ⟪smearUnit μ heps t, smearCompOp μ heps (smearUnit μ heps) t⟫_ℝ
        ∂(volume.restrict (Set.Icc (μ - eps) (μ + eps))) =
      (2 * eps)⁻¹ * ∫ t in Set.Icc (μ - eps) (μ + eps), t := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [smearCompOp_coeFn μ heps (smearUnit μ heps), smearUnit_coeFn μ heps] with t hM hu
    change (smearCompOp μ heps (smearUnit μ heps)) t * (smearUnit μ heps) t = (2 * eps)⁻¹ * t
    rw [hM, hu]
    calc t * (Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹
        = ((Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹) * t := by ring
      _ = (2 * eps)⁻¹ * t := by rw [hsqrt2]
  rw [hint_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : μ - eps ≤ μ + eps), integral_id]
  field_simp [h2eps.ne']; ring

lemma smearUnit_var (μ : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ‖smearCompOp μ heps (smearUnit μ heps) - μ • smearUnit μ heps‖ ^ 2 = eps ^ 2 / 3 := by
  have h2eps : 0 < 2 * eps := by linarith
  have hsqrt2 : (Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹ = (2 * eps)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2eps.le]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint_eq : ∫ t, ⟪(smearCompOp μ heps (smearUnit μ heps) - μ • smearUnit μ heps) t,
        (smearCompOp μ heps (smearUnit μ heps) - μ • smearUnit μ heps) t⟫_ℝ
        ∂(volume.restrict (Set.Icc (μ - eps) (μ + eps))) =
      (2 * eps)⁻¹ * ∫ t in Set.Icc (μ - eps) (μ + eps), (t - μ) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (smearCompOp μ heps (smearUnit μ heps)) (μ • smearUnit μ heps),
      smearCompOp_coeFn μ heps (smearUnit μ heps), Lp.coeFn_smul μ (smearUnit μ heps),
      smearUnit_coeFn μ heps] with t hsub hM hsm hu
    change (smearCompOp μ heps (smearUnit μ heps) - μ • smearUnit μ heps) t *
        (smearCompOp μ heps (smearUnit μ heps) - μ • smearUnit μ heps) t =
      (2 * eps)⁻¹ * (t - μ) ^ 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
    rw [hsub, hM, hsm, hu]
    calc (t * (Real.sqrt (2 * eps))⁻¹ - μ * (Real.sqrt (2 * eps))⁻¹) *
          (t * (Real.sqrt (2 * eps))⁻¹ - μ * (Real.sqrt (2 * eps))⁻¹)
        = ((Real.sqrt (2 * eps))⁻¹ * (Real.sqrt (2 * eps))⁻¹) * (t - μ) ^ 2 := by ring
      _ = (2 * eps)⁻¹ * (t - μ) ^ 2 := by rw [hsqrt2]
  rw [hint_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : μ - eps ≤ μ + eps),
    intervalIntegral.integral_comp_sub_right (fun u => u ^ 2) μ]
  have h1 : μ - eps - μ = -eps := by ring
  have h2 : μ + eps - μ = eps := by ring
  rw [h1, h2, integral_pow]
  field_simp [h2eps.ne']; ring

/-- Orthogonal direct sum `K(S, ε) = ⨁_{l=1}^N L²([μ_l - ε, μ_l + ε], dt)`. -/
abbrev SmearSpace {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian) (eps : ℝ) :=
  PiLp 2 (fun l : Fin N => SmearComp (hS.eigenvalues l) eps)

/-- Componentwise multiplication operator `M_S` on `SmearSpace hS eps`. -/
def smearOp {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) :
    SmearSpace hS eps →L[ℝ] SmearSpace hS eps := by
  let M_bd := maxAbsLam hS.eigenvalues + eps
  have hM_nn : 0 ≤ M_bd := add_nonneg (maxAbsLam_nonneg _) heps.le
  let L : SmearSpace hS eps →ₗ[ℝ] SmearSpace hS eps :=
    { toFun := fun f => WithLp.toLp 2 (fun l => smearCompOp (hS.eigenvalues l) heps (f l))
      map_add' := fun f g => by
        apply PiLp.ext; intro l
        exact map_add (smearCompOp (hS.eigenvalues l) heps) (f l) (g l)
      map_smul' := fun c f => by
        apply PiLp.ext; intro l
        exact map_smul (smearCompOp (hS.eigenvalues l) heps) c (f l) }
  refine LinearMap.mkContinuous L M_bd fun f => ?_
  have hsq : ‖L f‖ ^ 2 ≤ (M_bd * ‖f‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcomp : ‖smearCompOp (hS.eigenvalues l) heps‖ ≤ |hS.eigenvalues l| + eps :=
      mulOp_norm_le _ _ _ _
    have hcomp_le : ‖smearCompOp (hS.eigenvalues l) heps‖ ≤ M_bd :=
      hcomp.trans (by linarith [abs_lam_le_maxAbsLam hS.eigenvalues l])
    have h1 : ‖smearCompOp (hS.eigenvalues l) heps (f l)‖ ≤ M_bd * ‖f l‖ :=
      ((smearCompOp (hS.eigenvalues l) heps).le_opNorm (f l)).trans
        (mul_le_mul_of_nonneg_right hcomp_le (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  exact le_of_sq_le_sq hsq (mul_nonneg hM_nn (norm_nonneg f))

lemma smearOp_selfAdj {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) (f g : SmearSpace hS eps) :
    ⟪smearOp hS heps f, g⟫_ℝ = ⟪f, smearOp hS heps g⟫_ℝ := by
  change ∑ l : Fin N, ⟪smearCompOp (hS.eigenvalues l) heps (f l), g l⟫_ℝ =
    ∑ l : Fin N, ⟪f l, smearCompOp (hS.eigenvalues l) heps (g l)⟫_ℝ
  refine Finset.sum_congr rfl fun l _ => smearCompOp_selfAdj _ heps _ _

/-- Constant isometry `ι : ℝ^N →L[ℝ] SmearSpace hS eps` sending `y ↦ (⟪u_l, y⟫ • χ_l)_l`. -/
def smearIso {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] SmearSpace hS eps := by
  set U := hS.eigenvectorUnitary.1
  let u : Fin N → EuclideanSpace ℝ (Fin N) := fun l => WithLp.toLp 2 (U *ᵥ Pi.single l 1)
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] SmearSpace hS eps :=
    { toFun := fun y => WithLp.toLp 2 (fun l => ⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps)
      map_add' := fun x y => by
        apply PiLp.ext; intro l
        change (⟪u l, x + y⟫_ℝ) • smearUnit _ heps = _
        rw [inner_add_right, add_smul]; rfl
      map_smul' := fun c x => by
        apply PiLp.ext; intro l
        change (⟪u l, c • x⟫_ℝ) • smearUnit _ heps = _
        rw [real_inner_smul_right, mul_smul]; rfl }
  refine LinearMap.mkContinuous L 1 fun y => ?_
  have hsq : ‖L y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hUL : Uᵀ * U = 1 := sm_specU_left hS
    have hUR : U * Uᵀ = 1 := sm_specU_right hS
    have hcoord : ∀ l : Fin N, ⟪u l, y⟫_ℝ = (Uᵀ *ᵥ y.ofLp) l := fun l => by
      have : ⟪u l, y⟫_ℝ = (U *ᵥ Pi.single l 1) ⬝ᵥ y.ofLp := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
    have hsum : ∑ l : Fin N, ‖(L y) l‖ ^ 2 = ∑ l : Fin N, ((Uᵀ *ᵥ y.ofLp) l) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      change ‖⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, smearUnit_norm _ heps, mul_one, sq_abs, hcoord l]
    rw [hsum, ← dotProduct_self_eq_sum_sq]
    have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa using hUR
    rw [isometry_dotProduct hUt]
    simpa using (norm_toLp_sq y.ofLp).symm
  rw [one_mul]
  exact le_of_sq_le_sq hsq.le (norm_nonneg y)

lemma smearIso_isometry {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) :
    (smearIso hS heps).adjoint.comp (smearIso hS heps) = 1 ∧
    ∀ y, ‖smearIso hS heps y‖ = ‖y‖ := by
  set U := hS.eigenvectorUnitary.1
  have hUR : U * Uᵀ = 1 := sm_specU_right hS
  have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa using hUR
  let u : Fin N → EuclideanSpace ℝ (Fin N) := fun l => WithLp.toLp 2 (U *ᵥ Pi.single l 1)
  have hcoord : ∀ (l : Fin N) (y : EuclideanSpace ℝ (Fin N)), ⟪u l, y⟫_ℝ = (Uᵀ *ᵥ y.ofLp) l :=
    fun l y => by
      have : ⟪u l, y⟫_ℝ = (U *ᵥ Pi.single l 1) ⬝ᵥ y.ofLp := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin N),
      ⟪smearIso hS heps x, smearIso hS heps y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    change ∑ l : Fin N, ⟪⟪u l, x⟫_ℝ • smearUnit (hS.eigenvalues l) heps,
      ⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps⟫_ℝ = ⟪x, y⟫_ℝ
    have h1 : (∑ l : Fin N, ⟪⟪u l, x⟫_ℝ • smearUnit (hS.eigenvalues l) heps,
        ⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps⟫_ℝ) = (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ y.ofLp) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        smearUnit_norm _ heps, one_pow, mul_one, hcoord l x, hcoord l y]
    rw [h1, mulVec_dotProduct_transpose, Matrix.mulVec_mulVec (M := Uᵀᵀ) (N := Uᵀ),
      hUt, Matrix.one_mulVec]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  constructor
  · ext1 x
    refine ext_inner_left ℝ fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪smearIso hS heps y, smearIso hS heps x⟫_ℝ = ⟪y, x⟫_ℝ
    exact hinner y x
  · intro y
    have hsq : ‖smearIso hS heps y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma smearIso_compress {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) :
    (smearIso hS heps).adjoint.comp ((smearOp hS heps).comp (smearIso hS heps)) = matCLM S := by
  set U := hS.eigenvectorUnitary.1
  have hS_eq : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := sm_specU_decomp hS
  let u : Fin N → EuclideanSpace ℝ (Fin N) := fun l => WithLp.toLp 2 (U *ᵥ Pi.single l 1)
  have hcoord : ∀ (l : Fin N) (y : EuclideanSpace ℝ (Fin N)), ⟪u l, y⟫_ℝ = (Uᵀ *ᵥ y.ofLp) l :=
    fun l y => by
      have : ⟪u l, y⟫_ℝ = (U *ᵥ Pi.single l 1) ⬝ᵥ y.ofLp := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
  ext1 x
  refine ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ∑ l : Fin N, ⟪⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps,
    smearCompOp (hS.eigenvalues l) heps (⟪u l, x⟫_ℝ • smearUnit (hS.eigenvalues l) heps)⟫_ℝ =
    ⟪y, matCLM S x⟫_ℝ
  have hLHS : (∑ l : Fin N, ⟪⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps,
      smearCompOp (hS.eigenvalues l) heps (⟪u l, x⟫_ℝ • smearUnit (hS.eigenvalues l) heps)⟫_ℝ) =
      ∑ l : Fin N, (Uᵀ *ᵥ y.ofLp) l * (hS.eigenvalues l * (Uᵀ *ᵥ x.ofLp) l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, smearUnit_mean _ heps,
      hcoord l y, hcoord l x]
    ring
  have hRHS : ⟪y, matCLM S x⟫_ℝ = ∑ l : Fin N, (Uᵀ *ᵥ y.ofLp) l * (hS.eigenvalues l * (Uᵀ *ᵥ x.ofLp) l) := by
    have h1 : ⟪y, matCLM S x⟫_ℝ = y.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
      simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [h1]
    conv_lhs => rw [hS_eq]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [hLHS, hRHS]

lemma smearIso_intertwine_sq {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) (y : EuclideanSpace ℝ (Fin N)) :
    ‖smearOp hS heps (smearIso hS heps y) - smearIso hS heps (matCLM S y)‖ ^ 2 =
      (eps ^ 2 / 3) * ‖y‖ ^ 2 := by
  set U := hS.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := sm_specU_left hS
  have hUR : U * Uᵀ = 1 := sm_specU_right hS
  have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa using hUR
  have hS_eq : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := sm_specU_decomp hS
  let u : Fin N → EuclideanSpace ℝ (Fin N) := fun l => WithLp.toLp 2 (U *ᵥ Pi.single l 1)
  have hcoord : ∀ (l : Fin N) (z : EuclideanSpace ℝ (Fin N)), ⟪u l, z⟫_ℝ = (Uᵀ *ᵥ z.ofLp) l :=
    fun l z => by
      have : ⟪u l, z⟫_ℝ = (U *ᵥ Pi.single l 1) ⬝ᵥ z.ofLp := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
  have hcoord_Sy : ∀ l : Fin N, ⟪u l, matCLM S y⟫_ℝ = hS.eigenvalues l * (Uᵀ *ᵥ y.ofLp) l := fun l => by
    rw [hcoord l]
    change (Uᵀ *ᵥ (S *ᵥ y.ofLp)) l = _
    conv_lhs => rw [hS_eq]
    rw [Matrix.mulVec_mulVec (M := Uᵀ) (N := U * Matrix.diagonal hS.eigenvalues * Uᵀ),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUL, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ l : Fin N,
      ‖(smearOp hS heps (smearIso hS heps y) - smearIso hS heps (matCLM S y)) l‖ ^ 2 =
      ∑ l : Fin N, ((Uᵀ *ᵥ y.ofLp) l) ^ 2 * (eps ^ 2 / 3) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    change ‖smearCompOp (hS.eigenvalues l) heps (⟪u l, y⟫_ℝ • smearUnit (hS.eigenvalues l) heps) -
      ⟪u l, matCLM S y⟫_ℝ • smearUnit (hS.eigenvalues l) heps‖ ^ 2 = _
    rw [map_smul, hcoord l y, hcoord_Sy l, mul_comm (hS.eigenvalues l), mul_smul, ← smul_sub,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smearUnit_var (hS.eigenvalues l) heps]
  rw [hsum, ← Finset.sum_mul, ← dotProduct_self_eq_sum_sq, isometry_dotProduct hUt]
  have hy : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by simpa using norm_toLp_sq y.ofLp
  rw [hy, mul_comm]

/-- Spectral band projection onto a measurable set `I ⊆ ℝ` on `SmearSpace hS eps`. -/
def smearBandProj {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (_heps : 0 < eps) (I : Set ℝ) (hI : MeasurableSet I) :
    SmearSpace hS eps →L[ℝ] SmearSpace hS eps := by
  let compProj : ∀ l : Fin N, SmearComp (hS.eigenvalues l) eps →L[ℝ] SmearComp (hS.eigenvalues l) eps :=
    fun _ => mulOp (Set.indicator I (fun _ => (1 : ℝ)))
      (aestronglyMeasurable_const.indicator hI) zero_le_one
      (Filter.Eventually.of_forall fun t => by by_cases ht : t ∈ I <;> simp [ht])
  let L : SmearSpace hS eps →ₗ[ℝ] SmearSpace hS eps :=
    { toFun := fun f => WithLp.toLp 2 (fun l => compProj l (f l))
      map_add' := fun f g => by apply PiLp.ext; intro l; exact map_add (compProj l) (f l) (g l)
      map_smul' := fun c f => by apply PiLp.ext; intro l; exact map_smul (compProj l) c (f l) }
  refine LinearMap.mkContinuous L 1 fun f => ?_
  have hsq : ‖L f‖ ^ 2 ≤ (1 * ‖f‖) ^ 2 := by
    rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun l _ => ?_
    have hle : ‖compProj l (f l)‖ ≤ 1 * ‖f l‖ :=
      ((compProj l).le_opNorm (f l)).trans
        (mul_le_mul_of_nonneg_right (mulOp_norm_le _ _ _ _) (norm_nonneg _))
    rw [one_mul] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact le_of_sq_le_sq hsq (by positivity)

lemma smearBandProj_outside_resolvent {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian)
    {eps : ℝ} (heps : 0 < eps) {I : Set ℝ} (hI : MeasurableSet I)
    {lam_i gap : ℝ} (hgap : 0 ≤ gap)
    (hsep : ∀ l : Fin N, ∀ t ∈ Set.Icc (hS.eigenvalues l - eps) (hS.eigenvalues l + eps),
      t ∉ I → gap ≤ |t - lam_i|)
    (f : SmearSpace hS eps) :
    gap ^ 2 * ‖f - smearBandProj hS heps I hI f‖ ^ 2 ≤ ‖smearOp hS heps f - lam_i • f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  change gap ^ 2 * ‖f l - mulOp (Set.indicator I (fun _ => (1 : ℝ))) _ zero_le_one _ (f l)‖ ^ 2 ≤
    ‖smearCompOp (hS.eigenvalues l) heps (f l) - lam_i • (f l)‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner _ _).const_mul (gap ^ 2))
    (L2.integrable_inner _ _) ?_
  filter_upwards [Lp.coeFn_sub (f l) _, mulOp_coeFn (Set.indicator I (fun _ => (1 : ℝ))) _ zero_le_one _ (f l),
    Lp.coeFn_sub (smearCompOp (hS.eigenvalues l) heps (f l)) (lam_i • f l),
    smearCompOp_coeFn (hS.eigenvalues l) heps (f l), Lp.coeFn_smul lam_i (f l),
    ae_restrict_mem measurableSet_Icc] with t hsubE hE hsubA hM hsm ht
  change gap ^ 2 * ((f l - _) t * (f l - _) t) ≤
    (smearCompOp (hS.eigenvalues l) heps (f l) - lam_i • f l) t *
    (smearCompOp (hS.eigenvalues l) heps (f l) - lam_i • f l) t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsubE hsubA hsm
  rw [hsubE, hE, hsubA, hM, hsm]
  by_cases htI : t ∈ I
  · rw [Set.indicator_of_mem htI, one_mul, sub_self, mul_zero, mul_zero]
    exact mul_self_nonneg _
  · rw [Set.indicator_of_notMem htI, zero_mul, sub_zero]
    have hsq : gap ^ 2 ≤ (t - lam_i) ^ 2 := by
      rw [← sq_abs (t - lam_i)]
      exact pow_le_pow_left₀ hgap (hsep l t ht htI) 2
    calc gap ^ 2 * ((f l) t * (f l) t) ≤ (t - lam_i) ^ 2 * ((f l) t * (f l) t) :=
          mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
      _ = (t * (f l) t - lam_i * (f l) t) * (t * (f l) t - lam_i * (f l) t) := by ring

end SmearedKernel

/-! ### Section 3: Proposition A.3 (`prop:continuous-balanced`) -/

section ContinuousSmearingTheorem

/-- Helper: exact rational inequality `1/4 + (1/(2√3) + 1/6)² < 1` (in fact `≤ 17/36`). -/
lemma smearing_intertwine_const_lt :
    (1 / 4 : ℝ) + (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 < 17 / 36 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    have : (3 / 2 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 hs3_pos.le this
  have hinv_lt : 1 / (6 * Real.sqrt 3) < 1 / 9 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp : (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 = 1 / 9 + 1 / (6 * Real.sqrt 3) := by
    have h1 : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
      rw [div_pow, one_pow, mul_pow, hs3_sq]; norm_num
    calc (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2
        = (1 / (2 * Real.sqrt 3)) ^ 2 + 2 * (1 / (2 * Real.sqrt 3)) * (1 / 6) + (1 / 6) ^ 2 := by ring
      _ = 1 / 12 + 1 / (6 * Real.sqrt 3) + 1 / 36 := by
            rw [h1]; congr 1; field_simp [hs3_pos.ne']; ring
      _ = 1 / 9 + 1 / (6 * Real.sqrt 3) := by ring
  linarith

/-- Helper: constructing `N` mutually orthogonal unit vectors in `H_0 = L²(Λ, dt)` orthogonal
to `φ_0, …, φ_k` via `exists_unit_orth_supported_Icc` on `N` disjoint subintervals of band `0`. -/
lemma exists_orth_isometry_cave {N m : ℕ} (hN : 0 < N) {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (φ : Fin m → CaveSpace lam r) :
    ∃ W0 : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r,
      W0.adjoint.comp W0 = 1 ∧
      (∀ x, ‖W0 x‖ = ‖x‖) ∧
      (∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin N)), ⟪φ j, W0 x⟫_ℝ = 0) := by
  set lam0 := lam ⟨0, hN⟩
  set h : ℝ := 2 * r / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos (by linarith) hN_pos
  have hex_w : ∀ l : Fin N, ∃ w : CaveSpace lam r,
      ‖w‖ = 1 ∧ (∀ j : Fin m, ⟪w, φ j⟫_ℝ = 0) ∧
      (∀ᵐ t ∂(caveMeasure lam r),
        t ∉ Set.Icc (lam0 - r + (l : ℕ) * h) (lam0 - r + ((l : ℕ) + 1) * h) → w t = 0) := by
    intro l
    have hsub : Set.Icc (lam0 - r + (l : ℕ) * h) (lam0 - r + ((l : ℕ) + 1) * h) ⊆ caveSet lam r := by
      refine Set.Subset.trans ?_ (Set.subset_iUnion (bandSet lam r) ⟨0, hN⟩)
      intro t ht
      have h1 : (0 : ℝ) ≤ (l : ℕ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      have hl1 : ((l : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt l.isLt
      have h2 : ((l : ℕ) + 1 : ℝ) * h ≤ 2 * r := by
        calc ((l : ℕ) + 1 : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hl1 hh_pos.le
          _ = 2 * r := mul_div_cancel₀ (2 * r) hN_pos.ne'
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact exists_unit_orth_supported_Icc (volume_caveSet_lt_top lam r) (by linarith) hsub φ
  choose w hw_norm hw_φ hw_supp using hex_w
  have hw_orth : Orthonormal ℝ w := by
    refine ⟨hw_norm, fun l₁ l₂ hne => ?_⟩
    dsimp only
    -- Intervals `[lam0 - r + l₁ h, lam0 - r + (l₁+1) h]` and `[lam0 - r + l₂ h, lam0 - r + (l₂+1) h]`
    -- intersect in at most one point (measure 0)
    have hdisj : ∀ {a₁ b₁ a₂ b₂ : ℝ}, b₁ ≤ a₂ →
        ∀ {f₁ f₂ : CaveSpace lam r},
        (∀ᵐ t ∂(caveMeasure lam r), t ∉ Set.Icc a₁ b₁ → f₁ t = 0) →
        (∀ᵐ t ∂(caveMeasure lam r), t ∉ Set.Icc a₂ b₂ → f₂ t = 0) →
        ⟪f₁, f₂⟫_ℝ = 0 := by
      intro a₁ b₁ a₂ b₂ hba f₁ f₂ hs₁ hs₂
      have hzero_pt : ∀ᵐ t ∂(caveMeasure lam r), t ≠ a₂ := by
        have hμ_sing : caveMeasure lam r {a₂} = 0 :=
          le_antisymm (le_trans (Measure.restrict_le_self _) (by simp)) bot_le
        exact mem_ae_iff.mpr (by simp [hμ_sing])
      rw [L2.inner_def]
      have : ∫ t, ⟪f₁ t, f₂ t⟫_ℝ ∂(caveMeasure lam r) = ∫ _ : ℝ, (0 : ℝ) ∂(caveMeasure lam r) := by
        refine integral_congr_ae ?_
        filter_upwards [hs₁, hs₂, hzero_pt] with t h1 h2 hne'
        change f₂ t * f₁ t = 0
        by_cases ht1 : t ∈ Set.Icc a₁ b₁
        · have ht2 : t ∉ Set.Icc a₂ b₂ := fun ht2 => hne' (le_antisymm (ht1.2.trans hba) ht2.1)
          rw [h2 ht2, zero_mul]
        · rw [h1 ht1, mul_zero]
      rw [this, integral_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((l₁ : ℕ) + 1 : ℝ) ≤ (l₂ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hba : lam0 - r + ((l₁ : ℕ) + 1) * h ≤ lam0 - r + (l₂ : ℕ) * h := by
        linarith [mul_le_mul_of_nonneg_right hle hh_pos.le]
      exact hdisj hba (hw_supp l₁) (hw_supp l₂)
    · have hle : ((l₂ : ℕ) + 1 : ℝ) ≤ (l₁ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hba : lam0 - r + ((l₂ : ℕ) + 1) * h ≤ lam0 - r + (l₁ : ℕ) * h := by
        linarith [mul_le_mul_of_nonneg_right hle hh_pos.le]
      rw [real_inner_comm]
      exact hdisj hba (hw_supp l₂) (hw_supp l₁)
  -- Standard orthonormal basis `e_l = Pi.single l 1` on `EuclideanSpace ℝ (Fin N)`
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun l => WithLp.toLp 2 (Pi.single l 1)
  have he_inner : ∀ l₁ l₂ : Fin N, ⟪e l₁, e l₂⟫_ℝ = if l₁ = l₂ then 1 else 0 := fun l₁ l₂ => by
    simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]
  have he_orth : Orthonormal ℝ e := by
    refine ⟨fun l => ?_, fun l₁ l₂ hne => by dsimp only; simp only [he_inner, hne, ↓reduceIte]⟩
    have hsq : ‖e l‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, he_inner]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have he_expand : ∀ x : EuclideanSpace ℝ (Fin N), ∑ l : Fin N, ⟪e l, x⟫_ℝ • e l = x := fun x => by
    ext s
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      e, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  set W0 := orthFrameMap e he_orth w hw_orth
  have hW0_adj : W0.adjoint = orthFrameMapAdj e he_orth w hw_orth :=
    orthFrameMap_adjoint_eq e he_orth w hw_orth
  have hW0_iso : W0.adjoint.comp W0 = 1 := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, hW0_adj]
    change ∑ l : Fin N, ⟪w l, ∑ s : Fin N, ⟪e s, x⟫_ℝ • w s⟫_ℝ • e l = x
    have hsum : ∀ l : Fin N, ⟪w l, ∑ s : Fin N, ⟪e s, x⟫_ℝ • w s⟫_ℝ = ⟪e l, x⟫_ℝ := fun l => by
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm l, one_pow, mul_one]
      · intro s _ hsl; rw [real_inner_smul_right, hw_orth.2 hsl.symm, mul_zero]
      · simp
    simp_rw [hsum]
    exact he_expand x
  refine ⟨W0, hW0_iso, fun x => ?_, fun j x => ?_⟩
  · have hsq : ‖W0 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left]
      have : W0.adjoint (W0 x) = x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hW0_iso
      rw [this]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · change ⟪φ j, ∑ l : Fin N, ⟪e l, x⟫_ℝ • w l⟫_ℝ = 0
    rw [inner_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [real_inner_smul_right, real_inner_comm (w l) (φ j), hw_φ l j, mul_zero]

private lemma toLp2_norm_sq {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

private lemma toLp2_triple_eq {A B C : Type*} (x y : WithLp 2 (A × WithLp 2 (B × C)))
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2.ofLp.1 = y.ofLp.2.ofLp.1)
    (h3 : x.ofLp.2.ofLp.2 = y.ofLp.2.ofLp.2) : x = y := by
  apply WithLp.ofLp_injective; refine Prod.ext h1 ?_
  apply WithLp.ofLp_injective; exact Prod.ext h2 h3

private def directSum3Op {H0 H1 H2 : Type*}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2]
    (T0 : H0 →L[ℝ] H0) (T1 : H1 →L[ℝ] H1) (T2 : H2 →L[ℝ] H2) :
    WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)) :=
  let C := max ‖T0‖ (max ‖T1‖ ‖T2‖)
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (T0 z.ofLp.1, WithLp.toLp 2 (T1 z.ofLp.2.ofLp.1, T2 z.ofLp.2.ofLp.2))
      map_add' := fun x y =>
        toLp2_triple_eq _ _ (map_add T0 x.ofLp.1 y.ofLp.1)
          (map_add T1 x.ofLp.2.ofLp.1 y.ofLp.2.ofLp.1)
          (map_add T2 x.ofLp.2.ofLp.2 y.ofLp.2.ofLp.2)
      map_smul' := fun c x =>
        toLp2_triple_eq _ _ (map_smul T0 c x.ofLp.1)
          (map_smul T1 c x.ofLp.2.ofLp.1)
          (map_smul T2 c x.ofLp.2.ofLp.2) }
    C
    (fun z => by
      have hC_nn : 0 ≤ C := le_trans (norm_nonneg T0) (le_max_left _ _)
      have hsq : ‖WithLp.toLp 2 (T0 z.ofLp.1, WithLp.toLp 2 (T1 z.ofLp.2.ofLp.1, T2 z.ofLp.2.ofLp.2))‖ ^ 2 ≤
          (C * ‖z‖) ^ 2 := by
        rw [toLp2_norm_sq, toLp2_norm_sq, mul_pow,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        have h0_le : ‖T0 z.ofLp.1‖ ≤ C * ‖z.ofLp.1‖ :=
          (T0.le_opNorm z.ofLp.1).trans (mul_le_mul_of_nonneg_right (le_max_left ‖T0‖ _) (norm_nonneg _))
        have h1_le : ‖T1 z.ofLp.2.ofLp.1‖ ≤ C * ‖z.ofLp.2.ofLp.1‖ :=
          (T1.le_opNorm z.ofLp.2.ofLp.1).trans
            (mul_le_mul_of_nonneg_right ((le_max_left ‖T1‖ ‖T2‖).trans (le_max_right ‖T0‖ _)) (norm_nonneg _))
        have h2_le : ‖T2 z.ofLp.2.ofLp.2‖ ≤ C * ‖z.ofLp.2.ofLp.2‖ :=
          (T2.le_opNorm z.ofLp.2.ofLp.2).trans
            (mul_le_mul_of_nonneg_right ((le_max_right ‖T1‖ ‖T2‖).trans (le_max_right ‖T0‖ _)) (norm_nonneg _))
        have h0 : ‖T0 z.ofLp.1‖ ^ 2 ≤ C ^ 2 * ‖z.ofLp.1‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h0_le 2; rwa [mul_pow] at this
        have h1 : ‖T1 z.ofLp.2.ofLp.1‖ ^ 2 ≤ C ^ 2 * ‖z.ofLp.2.ofLp.1‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h1_le 2; rwa [mul_pow] at this
        have h2 : ‖T2 z.ofLp.2.ofLp.2‖ ^ 2 ≤ C ^ 2 * ‖z.ofLp.2.ofLp.2‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2_le 2; rwa [mul_pow] at this
        change _ ≤ C ^ 2 * (‖z.ofLp.1‖ ^ 2 + (‖z.ofLp.2.ofLp.1‖ ^ 2 + ‖z.ofLp.2.ofLp.2‖ ^ 2))
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg z)))

private lemma continuous_smearing_build_J0 {N k : ℕ} (hN : 0 < N)
    {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {α_rec β_rec : Fin k → ℝ}
    (V : Matrix (Fin N) (Fin (k + 1)) ℝ)
    {w : ℝ → ℝ} {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_meas : AEStronglyMeasurable w (caveMeasure lam r))
    (hw_lo : ∀ t ∈ caveSet lam r, w_min ≤ w t)
    (hw_hi : ∀ t ∈ caveSet lam r, w t ≤ w_max)
    {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc =
      ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • p s)
    (horth_w : ∀ j l : Fin (k + 1),
      ∫ t in caveSet lam r, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0) :
    let M_V := max 1 ‖V‖
    let M_0 := caveOp lam hr
    ∃ (b0 : CaveSpace lam r) (φ0 : Fin (k + 1) → CaveSpace lam r)
      (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r),
      ‖b0‖ = 1 ∧ φ0 0 = b0 ∧ Orthonormal ℝ φ0 ∧
      (∀ j : Fin (k + 1), φ0 j = Polynomial.aeval M_0 (p j) b0) ∧
      (∀ j : Fin k, M_0 (φ0 j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ0 s) ∧
      J0.adjoint.comp J0 = 1 ∧ (∀ x, ‖J0 x‖ = ‖x‖) ∧
      (∀ j : Fin (k + 1), J0.adjoint (φ0 j) = WithLp.toLp 2 (fun s => M_V⁻¹ * V s j)) := by
  intro M_V M_0
  have hM_V_ge1 : 1 ≤ M_V := le_max_left _ _
  have hM_V_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one hM_V_ge1
  set μ := caveMeasure lam r
  have hw_nonneg : ∀ t ∈ caveSet lam r, 0 ≤ w t := fun t ht => hw_min.le.trans (hw_lo t ht)
  have hb0_mem : MemLp (fun t => Real.sqrt (w t)) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun t => Real.sqrt (w t)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hw_meas
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (integrable_const w_max).mono' (hmeas.pow 2) ?_
    rw [ae_restrict_iff' (measurableSet_caveSet lam r)]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (hw_nonneg t ht)]
    exact hw_hi t ht
  set b0 : CaveSpace lam r := hb0_mem.toLp (fun t => Real.sqrt (w t))
  set φ0 : Fin (k + 1) → CaveSpace lam r := fun j => Polynomial.aeval M_0 (p j) b0
  have hφ0_ae : ∀ j : Fin (k + 1), (φ0 j : ℝ → ℝ) =ᵐ[μ] fun t => (p j).eval t * Real.sqrt (w t) :=
    fun j => by
      filter_upwards [caveOp_aeval_coeFn lam hr (p j) b0, MemLp.coeFn_toLp hb0_mem] with t h1 h2
      rw [h1, h2]
  have hφ0_inner : ∀ j l : Fin (k + 1), ⟪φ0 j, φ0 l⟫_ℝ = if j = l then 1 else 0 := fun j l => by
    rw [L2.inner_def, ← horth_w j l]
    refine integral_congr_ae ?_
    filter_upwards [hφ0_ae j, hφ0_ae l, ae_restrict_mem (measurableSet_caveSet lam r)] with t hj hl ht
    change (φ0 l) t * (φ0 j) t = (p j).eval t * (p l).eval t * w t
    rw [hj, hl]
    calc (p l).eval t * Real.sqrt (w t) * ((p j).eval t * Real.sqrt (w t))
        = (p j).eval t * (p l).eval t * (Real.sqrt (w t) * Real.sqrt (w t)) := by ring
      _ = (p j).eval t * (p l).eval t * w t := by rw [Real.mul_self_sqrt (hw_nonneg t ht)]
  have hφ0_orth : Orthonormal ℝ φ0 := by
    refine ⟨fun j => ?_, fun j l hjl => by dsimp only; simp only [hφ0_inner, hjl, ↓reduceIte]⟩
    have hsq : ‖φ0 j‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hφ0_inner]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hφ0_zero : φ0 0 = b0 := by dsimp only [φ0]; rw [hp0]; simp
  have hb0_norm : ‖b0‖ = 1 := by rw [← hφ0_zero]; exact hφ0_orth.1 0
  have hφ0_rec : ∀ j : Fin k, M_0 (φ0 j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ0 s :=
    fun j => by
      have h1 : M_0 (φ0 j.castSucc) = Polynomial.aeval M_0 (Polynomial.X * p j.castSucc) b0 := by
        dsimp only [φ0]; rw [map_mul, Polynomial.aeval_X]; rfl
      rw [h1, hrec j, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]; rfl
  let ek : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun j => WithLp.toLp 2 (Pi.single j 1)
  have hek_inner : ∀ j l : Fin (k + 1), ⟪ek j, ek l⟫_ℝ = if j = l then 1 else 0 := fun j l => by
    simp [ek, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]
  have hek_orth : Orthonormal ℝ ek := by
    refine ⟨fun j => ?_, fun j l hjl => by dsimp only; simp only [hek_inner, hjl, ↓reduceIte]⟩
    have hsq : ‖ek j‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hek_inner]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hek_expand : ∀ c : EuclideanSpace ℝ (Fin (k + 1)), ∑ j : Fin (k + 1), ⟪ek j, c⟫_ℝ • ek j = c :=
    fun c => by
      ext s
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ek, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  set Φ : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] CaveSpace lam r := orthFrameMap ek hek_orth φ0 hφ0_orth
  have hΦ_adj : Φ.adjoint = orthFrameMapAdj ek hek_orth φ0 hφ0_orth :=
    orthFrameMap_adjoint_eq ek hek_orth φ0 hφ0_orth
  have hΦ_iso : Φ.adjoint.comp Φ = 1 := by
    ext1 c
    rw [ContinuousLinearMap.comp_apply, hΦ_adj]
    change ∑ j : Fin (k + 1), ⟪φ0 j, ∑ l : Fin (k + 1), ⟪ek l, c⟫_ℝ • φ0 l⟫_ℝ • ek j = c
    have hsum : ∀ j : Fin (k + 1), ⟪φ0 j, ∑ l : Fin (k + 1), ⟪ek l, c⟫_ℝ • φ0 l⟫_ℝ = ⟪ek j, c⟫_ℝ :=
      fun j => by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_right, hφ0_inner]; simp
        · intro l _ hlj; rw [real_inner_smul_right, hφ0_inner]; simp [hlj.symm]
        · simp
    simp_rw [hsum]; exact hek_expand c
  have hΦ_adj_φ : ∀ j : Fin (k + 1), Φ.adjoint (φ0 j) = ek j := fun j => by
    rw [hΦ_adj]
    change ∑ l : Fin (k + 1), ⟪φ0 l, φ0 j⟫_ℝ • ek l = ek j
    rw [Finset.sum_eq_single j]
    · rw [hφ0_inner]; simp
    · intro l _ hlj; rw [hφ0_inner]; simp [hlj]
    · simp
  obtain ⟨W0, hW0_iso, _hW0_norm, hW0_orth_φ⟩ := exists_orth_isometry_cave hN hr φ0
  have hΦW0 : Φ.adjoint.comp W0 = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hΦ_adj]
    change ∑ j : Fin (k + 1), ⟪φ0 j, W0 x⟫_ℝ • ek j = 0
    refine Finset.sum_eq_zero fun j _ => by rw [hW0_orth_φ j x, zero_smul]
  have hW0Φ : W0.adjoint.comp Φ = 0 := by
    ext1 c; refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪W0 x, ∑ j : Fin (k + 1), ⟪ek j, c⟫_ℝ • φ0 j⟫_ℝ = ⟪x, 0⟫_ℝ
    rw [inner_zero_right, inner_sum]
    refine Finset.sum_eq_zero fun j _ => by
      rw [real_inner_smul_right, real_inner_comm (φ0 j) (W0 x), hW0_orth_φ j x, mul_zero]
  have hW0_adj_φ : ∀ j : Fin (k + 1), W0.adjoint (φ0 j) = 0 := fun j => by
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, real_inner_comm (φ0 j) (W0 x)]
    exact hW0_orth_φ j x
  set X : Matrix (Fin N) (Fin (k + 1)) ℝ := M_V⁻¹ • V
  have hX_norm : ‖X‖ ≤ 1 := by
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_V_pos)]
    have hV_le : ‖V‖ ≤ M_V := le_max_right _ _
    calc M_V⁻¹ * ‖V‖ ≤ M_V⁻¹ * M_V := mul_le_mul_of_nonneg_left hV_le (inv_nonneg.mpr hM_V_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_V_pos.ne'
  have hIXX_psd : (1 - X * Xᵀ).PosSemidef := by
    have hXt_norm : ‖Xᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
    have hHerm : (1 - X * Xᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x => ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose]
    have h1 := (l2_opNorm_le_iff_dotProduct zero_le_one).mp hXt_norm x
    rw [one_pow, one_mul] at h1; linarith
  set S_X : Matrix (Fin N) (Fin N) ℝ := symmSqrt hIXX_psd.1
  have hSX_symm : S_Xᵀ = S_X := symmSqrt_transpose hIXX_psd.1
  have hSX_sq : S_X * S_X = 1 - X * Xᵀ := symmSqrt_mul_self hIXX_psd
  set J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r :=
    Φ.comp (matCLM_rect Xᵀ) + W0.comp (matCLM_rect S_X)
  have hJ0_adj : J0.adjoint =
      (matCLM_rect X).comp Φ.adjoint + (matCLM_rect S_X).comp W0.adjoint := by
    dsimp only [J0]
    rw [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      matCLM_rect_adjoint, matCLM_rect_adjoint, Matrix.transpose_transpose, hSX_symm]
  have hJ0_iso : J0.adjoint.comp J0 = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hJ0_adj]
    have hΦΦ : ∀ c, Φ.adjoint (Φ c) = c := fun c => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T c) hΦ_iso
    have hWW : ∀ y, W0.adjoint (W0 y) = y := fun y => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T y) hW0_iso
    have hΦW : ∀ y, Φ.adjoint (W0 y) = 0 := fun y => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T y) hΦW0
    have hWΦ : ∀ c, W0.adjoint (Φ c) = 0 := fun c => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T c) hW0Φ
    change matCLM_rect X (Φ.adjoint (Φ (matCLM_rect Xᵀ x) + W0 (matCLM_rect S_X x))) +
      matCLM_rect S_X (W0.adjoint (Φ (matCLM_rect Xᵀ x) + W0 (matCLM_rect S_X x))) = x
    simp only [map_add, hΦΦ, hΦW, hWΦ, hWW, add_zero, zero_add]
    ext s
    change (X *ᵥ (Xᵀ *ᵥ x.ofLp)) s + (S_X *ᵥ (S_X *ᵥ x.ofLp)) s = x.ofLp s
    rw [Matrix.mulVec_mulVec (M := X) (N := Xᵀ), Matrix.mulVec_mulVec (M := S_X) (N := S_X),
      hSX_sq, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp
  have hJ0_norm : ∀ x, ‖J0 x‖ = ‖x‖ := fun x => by
    have hsq : ‖J0 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left]
      have : J0.adjoint (J0 x) = x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJ0_iso
      rw [this]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hJ0_φ : ∀ j : Fin (k + 1), J0.adjoint (φ0 j) = WithLp.toLp 2 (fun s => M_V⁻¹ * V s j) := fun j => by
    rw [hJ0_adj]
    change matCLM_rect X (Φ.adjoint (φ0 j)) + matCLM_rect S_X (W0.adjoint (φ0 j)) = _
    rw [hΦ_adj_φ j, hW0_adj_φ j, map_zero, add_zero]
    ext s
    change (X *ᵥ Pi.single j 1) s = M_V⁻¹ * V s j
    simp [X, Matrix.mulVec, dotProduct, Pi.single_apply]
  exact ⟨b0, φ0, J0, hb0_norm, hφ0_zero, hφ0_orth, fun _ => rfl, hφ0_rec, hJ0_iso, hJ0_norm, hJ0_φ⟩

private lemma continuous_smearing_defect_H0 {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 < r)
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace hA.eigenvalues r)
    (hJ0_norm : ∀ x, ‖J0 x‖ = ‖x‖) :
    let a := ‖A‖
    let M_0 := caveOp hA.eigenvalues hr
    ∃ H0 : Matrix (Fin N) (Fin N) ℝ,
      H0.IsHermitian ∧
      matCLM H0 = J0.adjoint.comp (M_0.comp J0) - matCLM A ∧
      ‖H0‖ ≤ 2 * a + r ∧
      (∀ x : EuclideanSpace ℝ (Fin N), ‖M_0 (J0 x) - J0 (matCLM A x)‖ ≤ (2 * a + r) * ‖x‖) := by
  intro a M_0
  have ha_nn : 0 ≤ a := norm_nonneg A
  let eN : Fin N → EuclideanSpace ℝ (Fin N) := fun s => WithLp.toLp 2 (Pi.single s 1)
  set H0 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r_i s_i => ⟪J0 (eN r_i), M_0 (J0 (eN s_i))⟫_ℝ - A r_i s_i
  have hH0_herm : H0.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_real]; exact hA.eq
    ext r_i s_i
    simp only [Matrix.transpose_apply, H0, Matrix.of_apply]
    have h1 : ⟪J0 (eN s_i), M_0 (J0 (eN r_i))⟫_ℝ = ⟪J0 (eN r_i), M_0 (J0 (eN s_i))⟫_ℝ := by
      rw [← caveOp_selfAdj, real_inner_comm]
    have h2 : A s_i r_i = A r_i s_i := by
      have := congrFun (congrFun hAt r_i) s_i; simpa [Matrix.transpose_apply] using this
    rw [h1, h2]
  have hH0_clm : matCLM H0 = J0.adjoint.comp (M_0.comp J0) - matCLM A := by
    ext1 x; refine ext_inner_left ℝ fun y => ?_
    have hexp : ∀ z : EuclideanSpace ℝ (Fin N), z = ∑ s : Fin N, z.ofLp s • eN s := fun z => by
      ext l; simp [eN, Pi.single_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
    have hLHS : ⟪y, matCLM H0 x⟫_ℝ = ∑ r_i : Fin N, ∑ s_i : Fin N, y.ofLp r_i * H0 r_i s_i * x.ofLp s_i := by
      have : ⟪y, matCLM H0 x⟫_ℝ = y.ofLp ⬝ᵥ (H0 *ᵥ x.ofLp) := by
        simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r_i _ => Finset.sum_congr rfl fun s_i _ => by ring
    have hRHS : ⟪y, (J0.adjoint.comp (M_0.comp J0) - matCLM A) x⟫_ℝ =
        ∑ r_i : Fin N, ∑ s_i : Fin N, y.ofLp r_i * H0 r_i s_i * x.ofLp s_i := by
      change ⟪y, J0.adjoint (M_0 (J0 x)) - matCLM A x⟫_ℝ = _
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      have hA_in : ⟪y, matCLM A x⟫_ℝ = ∑ r_i : Fin N, ∑ s_i : Fin N, y.ofLp r_i * A r_i s_i * x.ofLp s_i := by
        have : ⟪y, matCLM A x⟫_ℝ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
          simp [matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [this]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r_i _ => Finset.sum_congr rfl fun s_i _ => by ring
      have hM_in : ⟪J0 y, M_0 (J0 x)⟫_ℝ =
          ∑ r_i : Fin N, ∑ s_i : Fin N, y.ofLp r_i * ⟪J0 (eN r_i), M_0 (J0 (eN s_i))⟫_ℝ * x.ofLp s_i := by
        conv_lhs => rw [hexp y, hexp x]
        rw [map_sum, map_sum, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun r_i _ => ?_
        rw [map_smul, inner_sum]
        refine Finset.sum_congr rfl fun s_i _ => ?_
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hM_in, hA_in, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r_i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s_i _ => by simp only [H0, Matrix.of_apply]; ring
    rw [hLHS, hRHS]
  have hM0_norm : ‖M_0‖ = a + r := caveOp_norm_eq hN hA hr
  have hH0_norm : ‖H0‖ ≤ 2 * a + r := by
    refine l2_opNorm_le_of_rayleigh hH0_herm (by linarith) fun x => ?_
    set y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
    have hray : x ⬝ᵥ (H0 *ᵥ x) = ⟪J0 y, M_0 (J0 y)⟫_ℝ - ⟪y, matCLM A y⟫_ℝ := by
      have h1 : x ⬝ᵥ (H0 *ᵥ x) = ⟪y, matCLM H0 y⟫_ℝ := by
        simp [y, matCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [h1, hH0_clm]
      change ⟪y, J0.adjoint (M_0 (J0 y)) - matCLM A y⟫_ℝ = _
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    rw [hray]
    have h1 : |⟪J0 y, M_0 (J0 y)⟫_ℝ| ≤ (a + r) * (x ⬝ᵥ x) := by
      calc |⟪J0 y, M_0 (J0 y)⟫_ℝ| ≤ ‖J0 y‖ * ‖M_0 (J0 y)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖J0 y‖ * (‖M_0‖ * ‖J0 y‖) := mul_le_mul_of_nonneg_left (M_0.le_opNorm _) (norm_nonneg _)
        _ = (a + r) * ‖y‖ ^ 2 := by rw [hM0_norm, hJ0_norm y]; ring
        _ = (a + r) * (x ⬝ᵥ x) := by rw [norm_toLp_sq]
    have h2 : |⟪y, matCLM A y⟫_ℝ| ≤ a * (x ⬝ᵥ x) := by
      calc |⟪y, matCLM A y⟫_ℝ| ≤ ‖y‖ * ‖matCLM A y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖A‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (((matCLM A).le_opNorm y).trans
              (mul_le_mul_of_nonneg_right (matCLM_norm_le A) (norm_nonneg y))) (norm_nonneg _)
        _ = a * ‖y‖ ^ 2 := by ring
        _ = a * (x ⬝ᵥ x) := by rw [norm_toLp_sq]
    have htri : |⟪J0 y, M_0 (J0 y)⟫_ℝ - ⟪y, matCLM A y⟫_ℝ| ≤
        |⟪J0 y, M_0 (J0 y)⟫_ℝ| + |⟪y, matCLM A y⟫_ℝ| := abs_sub _ _
    linarith
  have hM0J0_inter : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖M_0 (J0 x) - J0 (matCLM A x)‖ ≤ (2 * a + r) * ‖x‖ := fun x => by
    have h1 : ‖M_0 (J0 x)‖ ≤ (a + r) * ‖x‖ := by
      calc ‖M_0 (J0 x)‖ ≤ ‖M_0‖ * ‖J0 x‖ := M_0.le_opNorm _
        _ = (a + r) * ‖x‖ := by rw [hM0_norm, hJ0_norm]
    have h2 : ‖J0 (matCLM A x)‖ ≤ a * ‖x‖ := by
      rw [hJ0_norm]
      exact ((matCLM A).le_opNorm x).trans (mul_le_mul_of_nonneg_right (matCLM_norm_le A) (norm_nonneg x))
    calc ‖M_0 (J0 x) - J0 (matCLM A x)‖ ≤ ‖M_0 (J0 x)‖ + ‖J0 (matCLM A x)‖ := norm_sub_le _ _
      _ ≤ (a + r) * ‖x‖ + a * ‖x‖ := add_le_add h1 h2
      _ = (2 * a + r) * ‖x‖ := by ring
  exact ⟨H0, hH0_herm, hH0_clm, hH0_norm, hM0J0_inter⟩

private lemma continuous_smearing_intertwine {N : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2]
    {A H0_mat Ac : Matrix (Fin N) (Fin N) ℝ}
    {η r α γ : ℝ} (hη : 0 < η) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4) (hγ_pos : 0 < γ)
    (hAc_def : Ac = A - γ • H0_mat)
    (hα_prod_lt : α * (2 * ‖A‖ + r) < η / 2) (hγ_prod_lt : γ * (2 * ‖A‖ + r) < η / 6)
    (hH0_norm : ‖H0_mat‖ ≤ 2 * ‖A‖ + r)
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (A_ac : WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hAac_eq : ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)))
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (J_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hJac_eq : ∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (Real.sqrt (1 - α ^ 2) • J1 x, (0 : H2))))
    (hM0J0_inter : ∀ x : EuclideanSpace ℝ (Fin N), ‖M0 (J0 x) - J0 (matCLM A x)‖ ≤ (2 * ‖A‖ + r) * ‖x‖)
    (hJ1_norm : ∀ x, ‖J1 x‖ = ‖x‖)
    (hJ1_inter : ∀ y, ‖M1 (J1 y) - J1 (matCLM Ac y)‖ ^ 2 = ((η / 2) ^ 2 / 3) * ‖y‖ ^ 2) :
    ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η := by
  have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le]
  set β_ac := Real.sqrt (1 - α ^ 2)
  have hInter_le : ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ ≤ Real.sqrt (17 / 36) * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hsq : ‖(A_ac.comp J_ac - J_ac.comp (matCLM A)) x‖ ^ 2 ≤
        (Real.sqrt (17 / 36) * η * ‖x‖) ^ 2 := by
      have hvec : (A_ac.comp J_ac - J_ac.comp (matCLM A)) x =
          WithLp.toLp 2 (M0 (α • J0 x) - α • J0 (matCLM A x),
            WithLp.toLp 2 (M1 (β_ac • J1 x) - β_ac • J1 (matCLM A x), (0 : H2))) := by
        change A_ac (J_ac x) - J_ac (matCLM A x) = _
        rw [hAac_eq, hJac_eq x, hJac_eq (matCLM A x)]
        exact toLp2_triple_eq _ _ rfl rfl (by change M2 0 - 0 = 0; simp)
      rw [hvec, toLp2_norm_sq, toLp2_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero,
        map_smul, map_smul, ← smul_sub, ← smul_sub,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      have hpart1 : α ^ 2 * ‖M0 (J0 x) - J0 (matCLM A x)‖ ^ 2 ≤ (1 / 4) * η ^ 2 * ‖x‖ ^ 2 := by
        have h1 : α * ‖M0 (J0 x) - J0 (matCLM A x)‖ ≤ (η / 2) * ‖x‖ := by
          calc α * ‖M0 (J0 x) - J0 (matCLM A x)‖
              ≤ α * ((2 * ‖A‖ + r) * ‖x‖) := mul_le_mul_of_nonneg_left (hM0J0_inter x) hα_pos.le
            _ = (α * (2 * ‖A‖ + r)) * ‖x‖ := by ring
            _ ≤ (η / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hα_prod_lt.le (norm_nonneg x)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, mul_pow] at h2; linarith
      have hpart2 : β_ac ^ 2 * ‖M1 (J1 x) - J1 (matCLM A x)‖ ^ 2 ≤
          (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 * η ^ 2 * ‖x‖ ^ 2 := by
        have hsplit : M1 (J1 x) - J1 (matCLM A x) =
            (M1 (J1 x) - J1 (matCLM Ac x)) - γ • J1 (matCLM H0_mat x) := by
          have hAc_x : matCLM Ac x = matCLM A x - γ • matCLM H0_mat x := by
            ext s; change (Ac *ᵥ x.ofLp) s = (A *ᵥ x.ofLp) s - γ * (H0_mat *ᵥ x.ofLp) s
            rw [hAc_def, Matrix.sub_mulVec, Matrix.smul_mulVec]; rfl
          rw [hAc_x, map_sub, map_smul]; abel
        have hterm1 : ‖M1 (J1 x) - J1 (matCLM Ac x)‖ ≤ (1 / (2 * Real.sqrt 3)) * η * ‖x‖ := by
          have hsq1 : ‖M1 (J1 x) - J1 (matCLM Ac x)‖ ^ 2 = ((1 / (2 * Real.sqrt 3)) * η * ‖x‖) ^ 2 := by
            rw [hJ1_inter x]
            have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            field_simp; rw [hs3]; ring
          exact le_of_sq_le_sq hsq1.le (by positivity)
        have hterm2 : ‖γ • J1 (matCLM H0_mat x)‖ ≤ (1 / 6) * η * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, hJ1_norm]
          have hH0x : ‖matCLM H0_mat x‖ ≤ (2 * ‖A‖ + r) * ‖x‖ :=
            ((matCLM H0_mat).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right ((matCLM_norm_le H0_mat).trans hH0_norm) (norm_nonneg x))
          calc γ * ‖matCLM H0_mat x‖ ≤ γ * ((2 * ‖A‖ + r) * ‖x‖) := mul_le_mul_of_nonneg_left hH0x hγ_pos.le
            _ = (γ * (2 * ‖A‖ + r)) * ‖x‖ := by ring
            _ ≤ (η / 6) * ‖x‖ := mul_le_mul_of_nonneg_right hγ_prod_lt.le (norm_nonneg x)
            _ = (1 / 6) * η * ‖x‖ := by ring
        have htri : ‖M1 (J1 x) - J1 (matCLM A x)‖ ≤ (1 / (2 * Real.sqrt 3) + 1 / 6) * η * ‖x‖ := by
          rw [hsplit]
          calc ‖(M1 (J1 x) - J1 (matCLM Ac x)) - γ • J1 (matCLM H0_mat x)‖
              ≤ ‖M1 (J1 x) - J1 (matCLM Ac x)‖ + ‖γ • J1 (matCLM H0_mat x)‖ := norm_sub_le _ _
            _ ≤ (1 / (2 * Real.sqrt 3)) * η * ‖x‖ + (1 / 6) * η * ‖x‖ := add_le_add hterm1 hterm2
            _ = (1 / (2 * Real.sqrt 3) + 1 / 6) * η * ‖x‖ := by ring
        have hsq2 : ‖M1 (J1 x) - J1 (matCLM A x)‖ ^ 2 ≤
            (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 * η ^ 2 * ‖x‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [show ((1 / (2 * Real.sqrt 3) + 1 / 6) * η * ‖x‖) ^ 2 =
            (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 * η ^ 2 * ‖x‖ ^ 2 by ring]
        have hβ2_le : β_ac ^ 2 ≤ 1 := by rw [Real.sq_sqrt h1α2_pos.le]; nlinarith [sq_nonneg α]
        calc β_ac ^ 2 * ‖M1 (J1 x) - J1 (matCLM A x)‖ ^ 2
            ≤ 1 * ‖M1 (J1 x) - J1 (matCLM A x)‖ ^ 2 := mul_le_mul_of_nonneg_right hβ2_le (sq_nonneg _)
          _ = ‖M1 (J1 x) - J1 (matCLM A x)‖ ^ 2 := one_mul _
          _ ≤ (1 / (2 * Real.sqrt 3) + 1 / 6) ^ 2 * η ^ 2 * ‖x‖ ^ 2 := hsq2
      have hconst := smearing_intertwine_const_lt
      have hrhs : (Real.sqrt (17 / 36) * η * ‖x‖) ^ 2 = (17 / 36) * η ^ 2 * ‖x‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hrhs]
      nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖x‖)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt_lt : Real.sqrt (17 / 36) < 1 := by
    have : Real.sqrt (17 / 36) ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  calc ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ ≤ Real.sqrt (17 / 36) * η := hInter_le
    _ < 1 * η := mul_lt_mul_of_pos_right hsqrt_lt hη
    _ = η := one_mul _

private lemma directSum3Op_in0_lanczos {k : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2]
    {α_rec β_rec : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]}
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (hM0_sa : ∀ x y, ⟪M0 x, y⟫_ℝ = ⟪x, M0 y⟫_ℝ)
    (hM1_sa : ∀ x y, ⟪M1 x, y⟫_ℝ = ⟪x, M1 y⟫_ℝ)
    (hM2_sa : ∀ x y, ⟪M2 x, y⟫_ℝ = ⟪x, M2 y⟫_ℝ)
    (A_ac : WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hAac_eq : ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)))
    (b0 : H0) (φ0 : Fin (k + 1) → H0)
    (hb0_norm : ‖b0‖ = 1) (hφ0_zero : φ0 0 = b0) (hφ0_orth : Orthonormal ℝ φ0)
    (hφ0_poly : ∀ j : Fin (k + 1), φ0 j = Polynomial.aeval M0 (p j) b0)
    (hφ0_rec : ∀ j : Fin k, M0 (φ0 j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ0 s) :
    let in0 : H0 → WithLp 2 (H0 × WithLp 2 (H1 × H2)) := fun f => WithLp.toLp 2 (f, WithLp.toLp 2 (0, 0))
    let b_ac := in0 b0
    let φ_ac := fun j : Fin (k + 1) => in0 (φ0 j)
    (∀ x y, ⟪A_ac x, y⟫_ℝ = ⟪x, A_ac y⟫_ℝ) ∧
    ‖b_ac‖ = 1 ∧ φ_ac 0 = b_ac ∧ Orthonormal ℝ φ_ac ∧
    (∀ j : Fin (k + 1), φ_ac j = Polynomial.aeval A_ac (p j) b_ac) ∧
    (∀ j : Fin k, A_ac (φ_ac j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ_ac s) := by
  intro in0 b_ac φ_ac
  have hAac_sa : ∀ x y, ⟪A_ac x, y⟫_ℝ = ⟪x, A_ac y⟫_ℝ := fun x y => by
    rw [hAac_eq x, hAac_eq y]
    change ⟪M0 x.ofLp.1, y.ofLp.1⟫_ℝ + (⟪M1 x.ofLp.2.ofLp.1, y.ofLp.2.ofLp.1⟫_ℝ +
      ⟪M2 x.ofLp.2.ofLp.2, y.ofLp.2.ofLp.2⟫_ℝ) =
      ⟪x.ofLp.1, M0 y.ofLp.1⟫_ℝ + (⟪x.ofLp.2.ofLp.1, M1 y.ofLp.2.ofLp.1⟫_ℝ +
      ⟪x.ofLp.2.ofLp.2, M2 y.ofLp.2.ofLp.2⟫_ℝ)
    rw [hM0_sa, hM1_sa, hM2_sa]
  have hin0_inner : ∀ f g : H0, ⟪in0 f, in0 g⟫_ℝ = ⟪f, g⟫_ℝ := fun f g => by
    change ⟪f, g⟫_ℝ + (⟪(0 : H1), 0⟫_ℝ + ⟪(0 : H2), 0⟫_ℝ) = ⟪f, g⟫_ℝ; simp
  have hin0_norm : ∀ f : H0, ‖in0 f‖ = ‖f‖ := fun f => by
    have hsq : ‖in0 f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hin0_inner]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hin0_pow : ∀ (n : ℕ) (f : H0), (A_ac ^ n) (in0 f) = in0 ((M0 ^ n) f) := by
    intro n f; induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']; change A_ac ((A_ac ^ n) (in0 f)) = in0 (M0 ((M0 ^ n) f)); rw [ih, hAac_eq]
      exact toLp2_triple_eq _ _ rfl (map_zero M1) (map_zero M2)
  have hin0_aeval : ∀ (q : ℝ[X]) (f : H0),
      Polynomial.aeval A_ac q (in0 f) = in0 (Polynomial.aeval M0 q f) := by
    intro q f; induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      change Polynomial.aeval A_ac q₁ (in0 f) + Polynomial.aeval A_ac q₂ (in0 f) =
        in0 (Polynomial.aeval M0 q₁ f + Polynomial.aeval M0 q₂ f)
      rw [ih₁, ih₂]
      exact toLp2_triple_eq _ _ rfl (by change (0 : H1) + 0 = 0; simp) (by change (0 : H2) + 0 = 0; simp)
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change c • (A_ac ^ n) (in0 f) = in0 (c • (M0 ^ n) f); rw [hin0_pow n f]
      exact toLp2_triple_eq _ _ rfl (by change c • (0 : H1) = 0; simp) (by change c • (0 : H2) = 0; simp)
  have hφ_ac_rec : ∀ j : Fin k, A_ac (φ_ac j.castSucc) =
      ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ_ac s := fun j => by
    have h1 : A_ac (φ_ac j.castSucc) = in0 (M0 (φ0 j.castSucc)) := by
      rw [hAac_eq]; exact toLp2_triple_eq _ _ rfl (map_zero M1) (map_zero M2)
    rw [h1, hφ0_rec j]
    have hin0_sum : ∀ (S : Finset (Fin (k + 1))) (g : Fin (k + 1) → H0),
        in0 (∑ s ∈ S, g s) = ∑ s ∈ S, in0 (g s) := by
      intro S g; classical
      induction S using Finset.induction_on with
      | empty => exact toLp2_triple_eq _ _ rfl rfl rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact toLp2_triple_eq _ _ rfl (by change (0 : H1) = 0 + 0; simp) (by change (0 : H2) = 0 + 0; simp)
    rw [hin0_sum]
    refine Finset.sum_congr rfl fun s _ =>
      toLp2_triple_eq _ _ rfl (by change (0 : H1) = _ • (0 : H1); simp)
        (by change (0 : H2) = _ • (0 : H2); simp)
  refine ⟨hAac_sa, by rw [hin0_norm, hb0_norm], by dsimp only [φ_ac, b_ac]; rw [hφ0_zero],
    ⟨fun j => by rw [hin0_norm, hφ0_orth.1 j],
      fun j l hjl => by dsimp only; rw [hin0_inner, hφ0_orth.2 hjl]⟩,
    fun j => by rw [hin0_aeval]; dsimp only [φ_ac, b_ac]; rw [hφ0_poly j], hφ_ac_rec⟩

private lemma clm_smul_add_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (c s : ℝ) (J W : E →L[ℝ] F) :
    (c • J + s • W).adjoint = c • J.adjoint + s • W.adjoint := by
  ext1 y; refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪c • J x + s • W x, y⟫_ℝ = ⟪x, c • J.adjoint y + s • W.adjoint y⟫_ℝ
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

private lemma clm_balanced_JL_props {N : ℕ} (hN : 0 < N)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A_op : H →L[ℝ] H)
    (M : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {κ : ℝ} (hκ_gt1 : 1 < κ)
    (J W : EuclideanSpace ℝ (Fin N) →L[ℝ] H)
    (hJJ : J.adjoint.comp J = 1) (hWW : W.adjoint.comp W = 1)
    (hJW : J.adjoint.comp W = 0) (hWJ : W.adjoint.comp J = 0)
    (hJAJ : J.adjoint.comp (A_op.comp J) = M)
    (hWAW : W.adjoint.comp (A_op.comp W) = M)
    (hJAW : J.adjoint.comp (A_op.comp W) = 0)
    (hWAJ : W.adjoint.comp (A_op.comp J) = 0) :
    let D : H →L[ℝ] EuclideanSpace ℝ (Fin N) := κ • J.adjoint
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] H,
      let P : H →L[ℝ] H := L.comp D
      L.adjoint.comp L = 1 ∧ D.comp L = 1 ∧ P.comp P = P ∧
      ‖D‖ = κ ∧ ‖P‖ = κ ∧
      L.adjoint.comp (A_op.comp L) = M ∧ D.comp (A_op.comp L) = M := by
  intro D
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt1
  set c := κ⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hκ_pos
  have hc_lt1 : c < 1 := inv_lt_one_of_one_lt₀ hκ_gt1
  have h1c_nn : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc_pos, hc_lt1]
  set s := Real.sqrt (1 - c ^ 2)
  have hs_sq : c ^ 2 + s ^ 2 = 1 := by rw [Real.sq_sqrt h1c_nn]; ring
  set L : EuclideanSpace ℝ (Fin N) →L[ℝ] H := c • J + s • W
  have hL_adj : L.adjoint = c • J.adjoint + s • W.adjoint := clm_smul_add_adjoint c s J W
  have hLL : L.adjoint.comp L = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hL_adj]
    have h1 : J.adjoint (J x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJJ
    have h2 : W.adjoint (W x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWW
    have h3 : J.adjoint (W x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJW
    have h4 : W.adjoint (J x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWJ
    change c • J.adjoint (c • J x + s • W x) + s • W.adjoint (c • J x + s • W x) = x
    simp only [map_add, map_smul, h1, h2, h3, h4, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul]
    have : c * c + s * s = 1 := by rw [← sq, ← sq]; exact hs_sq
    rw [this, one_smul]
  have hDL : D.comp L = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply]
    have h1 : J.adjoint (J x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJJ
    have h3 : J.adjoint (W x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJW
    change κ • J.adjoint (c • J x + s • W x) = x
    rw [map_add, map_smul, map_smul, h1, h3, smul_zero, add_zero, smul_smul,
      mul_inv_cancel₀ hκ_pos.ne', one_smul]
  have hPP : (L.comp D).comp (L.comp D) = L.comp D := by
    ext1 x
    change L (D (L (D x))) = L (D x)
    have h1 : D (L (D x)) = D x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (D x)) hDL
    rw [h1]
  have hJ_iso : ∀ x, ‖J x‖ = ‖x‖ := fun x => by
    have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left]
      have : J.adjoint (J x) = x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJJ
      rw [this]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hL_iso : ∀ x, ‖L x‖ = ‖x‖ := fun x => by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left]
      have : L.adjoint (L x) = x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hLL
      rw [this]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hJ_adj_norm : ‖J.adjoint‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hJ_iso x, one_mul]
    · set x0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, hN⟩ 1)
      have hx0 : ‖x0‖ = 1 := by
        have hsq : ‖x0‖ ^ 2 = 1 ^ 2 := by rw [norm_toLp_sq]; simp [dotProduct, Pi.single_apply]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have h1 := J.adjoint.le_opNorm (J x0)
      have h2 : J.adjoint (J x0) = x0 := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x0) hJJ
      rw [h2, hJ_iso x0, hx0, mul_one] at h1; exact h1
  have hD_norm : ‖D‖ = κ := by
    dsimp only [D]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos, hJ_adj_norm, mul_one]
  have hP_norm : ‖L.comp D‖ = κ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ hκ_pos.le fun z => ?_
      change ‖L (D z)‖ ≤ κ * ‖z‖
      rw [hL_iso, ← hD_norm]; exact D.le_opNorm z
    · rw [← hD_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      rw [← hL_iso (D z)]; exact (L.comp D).le_opNorm z
  have hLAL : L.adjoint.comp (A_op.comp L) = M := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_adj]
    have h1 : J.adjoint (A_op (J x)) = M x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAJ
    have h2 : W.adjoint (A_op (W x)) = M x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWAW
    have h3 : J.adjoint (A_op (W x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAW
    have h4 : W.adjoint (A_op (J x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWAJ
    change c • J.adjoint (A_op (c • J x + s • W x)) + s • W.adjoint (A_op (c • J x + s • W x)) = M x
    simp only [map_add, map_smul, h1, h2, h3, h4, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul]; have : c * c + s * s = 1 := by rw [← sq, ← sq]; exact hs_sq
    rw [this, one_smul]
  have hDAL : D.comp (A_op.comp L) = M := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 : J.adjoint (A_op (J x)) = M x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAJ
    have h3 : J.adjoint (A_op (W x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAW
    change κ • J.adjoint (A_op (c • J x + s • W x)) = M x
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h3, smul_zero, add_zero,
      smul_smul, mul_inv_cancel₀ hκ_pos.ne', one_smul]
  exact ⟨L, hLL, hDL, hPP, hD_norm, hP_norm, hLAL, hDAL⟩

private lemma directSum3_build_JW {N : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4)
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (W2 : EuclideanSpace ℝ (Fin N) →L[ℝ] H2)
    (hJ0_iso : J0.adjoint.comp J0 = 1) (hJ0_norm : ∀ x, ‖J0 x‖ = ‖x‖)
    (hJ1_iso : J1.adjoint.comp J1 = 1 ∧ ∀ x, ‖J1 x‖ = ‖x‖)
    (hW2_iso : W2.adjoint.comp W2 = 1 ∧ ∀ x, ‖W2 x‖ = ‖x‖) :
    let H_ac := WithLp 2 (H0 × WithLp 2 (H1 × H2))
    let β_ac := Real.sqrt (1 - α ^ 2)
    ∃ (J_ac W_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac),
      (∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (β_ac • J1 x, 0))) ∧
      (∀ x, W_ac x = WithLp.toLp 2 (0, WithLp.toLp 2 (0, W2 x))) ∧
      (∀ z : H_ac, J_ac.adjoint z = α • J0.adjoint z.ofLp.1 + β_ac • J1.adjoint z.ofLp.2.ofLp.1) ∧
      (∀ z : H_ac, W_ac.adjoint z = W2.adjoint z.ofLp.2.ofLp.2) ∧
      J_ac.adjoint.comp J_ac = 1 ∧ W_ac.adjoint.comp W_ac = 1 ∧
      J_ac.adjoint.comp W_ac = 0 ∧ W_ac.adjoint.comp J_ac = 0 := by
  intro H_ac β_ac
  have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le]
  have hβ_sq : α ^ 2 + β_ac ^ 2 = 1 := by rw [Real.sq_sqrt h1α2_pos.le]; ring
  obtain ⟨J_ac, hJac_eq⟩ : ∃ J_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac,
      ∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (β_ac • J1 x, 0)) :=
    ⟨LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (β_ac • J1 x, 0))
        map_add' := fun x y =>
          toLp2_triple_eq _ _ (by change α • J0 (x + y) = α • J0 x + α • J0 y; rw [map_add, smul_add])
            (by change β_ac • J1 (x + y) = β_ac • J1 x + β_ac • J1 y; rw [map_add, smul_add])
            (by change (0 : H2) = 0 + 0; simp)
        map_smul' := fun c x =>
          toLp2_triple_eq _ _ (by change α • J0 (c • x) = c • (α • J0 x); rw [map_smul, smul_comm])
            (by change β_ac • J1 (c • x) = c • (β_ac • J1 x); rw [map_smul, smul_comm])
            (by change (0 : H2) = c • (0 : H2); simp) }
      1
      (fun x => by
        have hsq : ‖WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (β_ac • J1 x, (0 : H2)))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [toLp2_norm_sq, toLp2_norm_sq, norm_zero, zero_pow two_ne_zero,
            add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
            sq_abs, sq_abs, hJ0_norm x, hJ1_iso.2 x]
          linear_combination ‖x‖ ^ 2 * hβ_sq
        rw [one_mul]; exact le_of_sq_le_sq hsq.le (norm_nonneg x)), fun _ => rfl⟩
  obtain ⟨W_ac, hWac_eq⟩ : ∃ W_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac,
      ∀ x, W_ac x = WithLp.toLp 2 (0, WithLp.toLp 2 (0, W2 x)) :=
    ⟨LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (0, WithLp.toLp 2 (0, W2 x))
        map_add' := fun x y =>
          toLp2_triple_eq _ _ (by change (0 : H0) = 0 + 0; simp)
            (by change (0 : H1) = 0 + 0; simp) (map_add W2 x y)
        map_smul' := fun c x =>
          toLp2_triple_eq _ _ (by change (0 : H0) = c • (0 : H0); simp)
            (by change (0 : H1) = c • (0 : H1); simp) (map_smul W2 c x) }
      1
      (fun x => by
        have hsq : ‖WithLp.toLp 2 ((0 : H0), WithLp.toLp 2 ((0 : H1), W2 x))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [toLp2_norm_sq, toLp2_norm_sq, norm_zero, norm_zero,
            zero_pow two_ne_zero, zero_add, zero_add, hW2_iso.2 x]
        rw [one_mul]; exact le_of_sq_le_sq hsq.le (norm_nonneg x)), fun _ => rfl⟩
  have hJac_adj : ∀ z : H_ac, J_ac.adjoint z = α • J0.adjoint z.ofLp.1 + β_ac • J1.adjoint z.ofLp.2.ofLp.1 := by
    intro z; refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hJac_eq x, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪α • J0 x, z.ofLp.1⟫_ℝ + (⟪β_ac • J1 x, z.ofLp.2.ofLp.1⟫_ℝ + ⟪(0 : H2), z.ofLp.2.ofLp.2⟫_ℝ) = _
    rw [inner_zero_left, add_zero, real_inner_smul_left, real_inner_smul_left]
  have hWac_adj : ∀ z : H_ac, W_ac.adjoint z = W2.adjoint z.ofLp.2.ofLp.2 := by
    intro z; refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hWac_eq x, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(0 : H0), z.ofLp.1⟫_ℝ + (⟪(0 : H1), z.ofLp.2.ofLp.1⟫_ℝ + ⟪W2 x, z.ofLp.2.ofLp.2⟫_ℝ) = _
    rw [inner_zero_left, inner_zero_left, zero_add, zero_add]
  have hJJ : J_ac.adjoint.comp J_ac = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hJac_adj, hJac_eq]
    have h1 : J0.adjoint (J0 x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJ0_iso
    have h2 : J1.adjoint (J1 x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJ1_iso.1
    change α • J0.adjoint (α • J0 x) + β_ac • J1.adjoint (β_ac • J1 x) = x
    rw [map_smul, map_smul, h1, h2, smul_smul, smul_smul, ← add_smul]
    have : α * α + β_ac * β_ac = 1 := by rw [← sq, ← sq]; exact hβ_sq
    rw [this, one_smul]
  have hWW : W_ac.adjoint.comp W_ac = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hWac_adj, hWac_eq]
    change W2.adjoint (W2 x) = x
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hW2_iso.1
  have hJW : J_ac.adjoint.comp W_ac = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hJac_adj, hWac_eq]
    change α • J0.adjoint 0 + β_ac • J1.adjoint 0 = 0; simp
  have hWJ : W_ac.adjoint.comp J_ac = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hWac_adj, hJac_eq]
    change W2.adjoint 0 = 0; simp
  exact ⟨J_ac, W_ac, hJac_eq, hWac_eq, hJac_adj, hWac_adj, hJJ, hWW, hJW, hWJ⟩

private lemma directSum3_compressions {N k : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {A H0_mat Ac : Matrix (Fin N) (Fin N) ℝ}
    {M_V α γ : ℝ} (hM_V_pos : 0 < M_V) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4)
    (hγ_def : γ = α ^ 2 / (1 - α ^ 2)) (hAc_def : Ac = A - γ • H0_mat)
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (A_ac : WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hAac_eq : ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)))
    (φ0 : Fin (k + 1) → H0)
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (W2 : EuclideanSpace ℝ (Fin N) →L[ℝ] H2)
    (hJ0_φ : ∀ j : Fin (k + 1), J0.adjoint (φ0 j) = WithLp.toLp 2 (fun s => M_V⁻¹ * V s j))
    (hH0_clm : matCLM H0_mat = J0.adjoint.comp (M0.comp J0) - matCLM A)
    (hJ1_comp : J1.adjoint.comp (M1.comp J1) = matCLM Ac)
    (hW2_comp : W2.adjoint.comp (M2.comp W2) = matCLM A)
    (J_ac W_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hJac_eq : ∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (Real.sqrt (1 - α ^ 2) • J1 x, 0)))
    (hWac_eq : ∀ x, W_ac x = WithLp.toLp 2 (0, WithLp.toLp 2 (0, W2 x)))
    (hJac_adj : ∀ z, J_ac.adjoint z = α • J0.adjoint z.ofLp.1 + Real.sqrt (1 - α ^ 2) • J1.adjoint z.ofLp.2.ofLp.1)
    (hWac_adj : ∀ z, W_ac.adjoint z = W2.adjoint z.ofLp.2.ofLp.2) :
    let H_ac := WithLp 2 (H0 × WithLp 2 (H1 × H2))
    let κ_ac := M_V / α
    let φ_ac : Fin (k + 1) → H_ac := fun j => WithLp.toLp 2 (φ0 j, WithLp.toLp 2 (0, 0))
    (∀ j : Fin (k + 1), (κ_ac • J_ac.adjoint) (φ_ac j) = WithLp.toLp 2 (fun s => V s j)) ∧
    J_ac.adjoint.comp (A_ac.comp J_ac) = matCLM A ∧
    W_ac.adjoint.comp (A_ac.comp W_ac) = matCLM A ∧
    J_ac.adjoint.comp (A_ac.comp W_ac) = 0 ∧
    W_ac.adjoint.comp (A_ac.comp J_ac) = 0 := by
  intro H_ac κ_ac φ_ac
  have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le]
  set β_ac := Real.sqrt (1 - α ^ 2)
  have hObs_ac : ∀ j : Fin (k + 1), (κ_ac • J_ac.adjoint) (φ_ac j) = WithLp.toLp 2 (fun s => V s j) := by
    intro j; change κ_ac • J_ac.adjoint (φ_ac j) = _; rw [hJac_adj]
    change κ_ac • (α • J0.adjoint (φ0 j) + β_ac • J1.adjoint 0) = _
    rw [map_zero, smul_zero, add_zero, hJ0_φ j, smul_smul]
    ext s; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [κ_ac]; field_simp [hα_pos.ne', hM_V_pos.ne']
  have hJAJ : J_ac.adjoint.comp (A_ac.comp J_ac) = matCLM A := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJac_adj]
    have h0 : J0.adjoint (M0 (J0 x)) = matCLM H0_mat x + matCLM A x := by
      have := congrArg (fun T => T x) hH0_clm
      change matCLM H0_mat x = J0.adjoint (M0 (J0 x)) - matCLM A x at this
      rw [this, sub_add_cancel]
    have h1 : J1.adjoint (M1 (J1 x)) = matCLM Ac x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJ1_comp
    have hAc_clm : matCLM Ac x = matCLM A x - γ • matCLM H0_mat x := by
      ext s; change (Ac *ᵥ x.ofLp) s = (A *ᵥ x.ofLp) s - γ * (H0_mat *ᵥ x.ofLp) s
      rw [hAc_def, Matrix.sub_mulVec, Matrix.smul_mulVec]; rfl
    rw [hAac_eq, hJac_eq]
    change α • J0.adjoint (M0 (α • J0 x)) + β_ac • J1.adjoint (M1 (β_ac • J1 x)) = matCLM A x
    rw [map_smul, map_smul, map_smul, map_smul, h0, h1, hAc_clm, smul_smul, smul_smul]
    have hα2 : α * α = α ^ 2 := by ring
    have hβ2 : β_ac * β_ac = 1 - α ^ 2 := by rw [← sq, Real.sq_sqrt h1α2_pos.le]
    have hcancel : α ^ 2 - (1 - α ^ 2) * γ = 0 := by
      rw [hγ_def]; field_simp [h1α2_pos.ne']; ring
    rw [hα2, hβ2, smul_add, smul_sub, smul_smul]
    ext s; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination ((matCLM H0_mat x).ofLp s) * hcancel
  have hWAW : W_ac.adjoint.comp (A_ac.comp W_ac) = matCLM A := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWac_adj, hAac_eq, hWac_eq]
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hW2_comp
  have hJAW : J_ac.adjoint.comp (A_ac.comp W_ac) = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJac_adj, hAac_eq, hWac_eq]
    change α • J0.adjoint (M0 0) + β_ac • J1.adjoint (M1 0) = 0; simp
  have hWAJ : W_ac.adjoint.comp (A_ac.comp J_ac) = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWac_adj, hAac_eq, hJac_eq]
    change W2.adjoint (M2 0) = 0; simp
  exact ⟨hObs_ac, hJAJ, hWAW, hJAW, hWAJ⟩

private lemma continuous_smearing_combine {N k : ℕ} (hN : 0 < N)
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {A H0_mat Ac : Matrix (Fin N) (Fin N) ℝ}
    {η r M_V α γ : ℝ} (hη : 0 < η) (hM_V_pos : 0 < M_V) (hM_V_ge1 : 1 ≤ M_V)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4) (hγ_pos : 0 < γ)
    (hγ_def : γ = α ^ 2 / (1 - α ^ 2)) (hAc_def : Ac = A - γ • H0_mat)
    (hα_prod_lt : α * (2 * ‖A‖ + r) < η / 2) (hγ_prod_lt : γ * (2 * ‖A‖ + r) < η / 6)
    (hH0_norm : ‖H0_mat‖ ≤ 2 * ‖A‖ + r)
    {α_rec β_rec : Fin k → ℝ} {V : Matrix (Fin N) (Fin (k + 1)) ℝ} {p : Fin (k + 1) → ℝ[X]}
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (hM0_sa : ∀ x y, ⟪M0 x, y⟫_ℝ = ⟪x, M0 y⟫_ℝ)
    (hM1_sa : ∀ x y, ⟪M1 x, y⟫_ℝ = ⟪x, M1 y⟫_ℝ)
    (hM2_sa : ∀ x y, ⟪M2 x, y⟫_ℝ = ⟪x, M2 y⟫_ℝ)
    (A_ac : WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hAac_eq : ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)))
    (b0 : H0) (φ0 : Fin (k + 1) → H0)
    (hb0_norm : ‖b0‖ = 1) (hφ0_zero : φ0 0 = b0) (hφ0_orth : Orthonormal ℝ φ0)
    (hφ0_poly : ∀ j : Fin (k + 1), φ0 j = Polynomial.aeval M0 (p j) b0)
    (hφ0_rec : ∀ j : Fin k, M0 (φ0 j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ0 s)
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (W2 : EuclideanSpace ℝ (Fin N) →L[ℝ] H2)
    (hJ0_iso : J0.adjoint.comp J0 = 1) (hJ0_norm : ∀ x, ‖J0 x‖ = ‖x‖)
    (hJ0_φ : ∀ j : Fin (k + 1), J0.adjoint (φ0 j) = WithLp.toLp 2 (fun s => M_V⁻¹ * V s j))
    (hH0_clm : matCLM H0_mat = J0.adjoint.comp (M0.comp J0) - matCLM A)
    (hM0J0_inter : ∀ x : EuclideanSpace ℝ (Fin N), ‖M0 (J0 x) - J0 (matCLM A x)‖ ≤ (2 * ‖A‖ + r) * ‖x‖)
    (hJ1_iso : J1.adjoint.comp J1 = 1 ∧ ∀ x, ‖J1 x‖ = ‖x‖)
    (hW2_iso : W2.adjoint.comp W2 = 1 ∧ ∀ x, ‖W2 x‖ = ‖x‖)
    (hJ1_comp : J1.adjoint.comp (M1.comp J1) = matCLM Ac)
    (hW2_comp : W2.adjoint.comp (M2.comp W2) = matCLM A)
    (hJ1_inter : ∀ y, ‖M1 (J1 y) - J1 (matCLM Ac y)‖ ^ 2 = ((η / 2) ^ 2 / 3) * ‖y‖ ^ 2) :
    let H_ac := WithLp 2 (H0 × WithLp 2 (H1 × H2))
    let κ_ac := M_V / α
    let β_ac := Real.sqrt (1 - α ^ 2)
    ∃ (b_ac : H_ac) (φ_ac : Fin (k + 1) → H_ac)
      (J_ac L_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac),
      (∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (β_ac • J1 x, 0))) ∧
      let D_ac : H_ac →L[ℝ] EuclideanSpace ℝ (Fin N) := κ_ac • J_ac.adjoint
      let P_ac : H_ac →L[ℝ] H_ac := L_ac.comp D_ac
      (∀ x y : H_ac, ⟪A_ac x, y⟫_ℝ = ⟪x, A_ac y⟫_ℝ) ∧
      ‖b_ac‖ = 1 ∧ φ_ac 0 = b_ac ∧ Orthonormal ℝ φ_ac ∧
      (∀ j : Fin (k + 1), φ_ac j = Polynomial.aeval A_ac (p j) b_ac) ∧
      (∀ j : Fin k, A_ac (φ_ac j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ_ac s) ∧
      J_ac.adjoint.comp J_ac = 1 ∧ L_ac.adjoint.comp L_ac = 1 ∧
      D_ac.comp L_ac = 1 ∧ P_ac.comp P_ac = P_ac ∧
      ‖D_ac‖ = κ_ac ∧ ‖P_ac‖ = κ_ac ∧
      (∀ j : Fin (k + 1), D_ac (φ_ac j) = WithLp.toLp 2 (fun s => V s j)) ∧
      J_ac.adjoint.comp (A_ac.comp J_ac) = matCLM A ∧
      L_ac.adjoint.comp (A_ac.comp L_ac) = matCLM A ∧
      D_ac.comp (A_ac.comp L_ac) = matCLM A ∧
      ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η := by
  intro H_ac κ_ac β_ac
  have hκ_gt1 : 1 < κ_ac := by
    dsimp only [κ_ac]; rw [one_lt_div hα_pos]; linarith only [hM_V_ge1, hα_le]
  let b_ac : H_ac := WithLp.toLp 2 (b0, WithLp.toLp 2 (0, 0))
  let φ_ac : Fin (k + 1) → H_ac := fun j => WithLp.toLp 2 (φ0 j, WithLp.toLp 2 (0, 0))
  have ⟨hAac_sa, hb_ac_norm, hφ_ac_zero, hφ_ac_orth, hφ_ac_poly, hφ_ac_rec⟩ :=
    directSum3Op_in0_lanczos M0 M1 M2 hM0_sa hM1_sa hM2_sa A_ac hAac_eq
      b0 φ0 hb0_norm hφ0_zero hφ0_orth hφ0_poly hφ0_rec
  obtain ⟨J_ac, W_ac, hJac_eq, hWac_eq, hJac_adj, hWac_adj, hJJ, hWW, hJW, hWJ⟩ :=
    directSum3_build_JW hα_pos hα_le J0 J1 W2 hJ0_iso hJ0_norm hJ1_iso hW2_iso
  have ⟨hObs_ac, hJAJ, hWAW, hJAW, hWAJ⟩ :=
    directSum3_compressions hM_V_pos hα_pos hα_le hγ_def hAc_def M0 M1 M2 A_ac hAac_eq
      φ0 J0 J1 W2 hJ0_φ hH0_clm hJ1_comp hW2_comp J_ac W_ac hJac_eq hWac_eq hJac_adj hWac_adj
  obtain ⟨L_ac, hLL, hDL, hPP, hDac_norm, hPac_norm, hLAL, hDAL⟩ :=
    clm_balanced_JL_props hN A_ac (matCLM A) hκ_gt1 J_ac W_ac hJJ hWW hJW hWJ hJAJ hWAW hJAW hWAJ
  have hInter_lt : ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η :=
    continuous_smearing_intertwine hη hα_pos hα_le hγ_pos hAc_def hα_prod_lt hγ_prod_lt hH0_norm
      M0 M1 M2 A_ac hAac_eq J0 J1 J_ac hJac_eq hM0J0_inter hJ1_iso.2 hJ1_inter
  exact ⟨b_ac, φ_ac, J_ac, L_ac, hJac_eq, hAac_sa, hb_ac_norm, hφ_ac_zero, hφ_ac_orth,
    hφ_ac_poly, hφ_ac_rec, hJJ, hLL, hDL, hPP, hDac_norm, hPac_norm,
    hObs_ac, hJAJ, hLAL, hDAL, hInter_lt⟩

private lemma cave_band_resolvent {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (i : Fin N) (gi : ℝ) (hgi : r < gi)
    (hsep : ∀ j : Fin N, j ≠ i → gi ≤ |lam j - lam i|)
    (f0 : CaveSpace lam r) :
    (gi - r) ^ 2 * ‖f0 - bandProj lam hr i f0‖ ^ 2 ≤ ‖caveOp lam hr f0 - lam i • f0‖ ^ 2 := by
  have hgap_pos : 0 < gi - r := sub_pos.mpr hgi
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _) ?_
  filter_upwards [Lp.coeFn_sub f0 (bandProj lam hr i f0), bandProj_coeFn lam hr i f0,
    Lp.coeFn_sub (caveOp lam hr f0) (lam i • f0), caveOp_coeFn lam hr f0, Lp.coeFn_smul (lam i) f0,
    ae_restrict_mem (measurableSet_caveSet lam r)] with t hsubE hE hsubA hM hsm ht
  change (gi - r) ^ 2 * ((f0 - bandProj lam hr i f0) t * (f0 - bandProj lam hr i f0) t) ≤
    (caveOp lam hr f0 - lam i • f0) t * (caveOp lam hr f0 - lam i • f0) t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsubE hsubA hsm
  rw [hsubE, hE, hsubA, hM, hsm]
  by_cases hti : t ∈ bandSet lam r i
  · rw [Set.indicator_of_mem hti, one_mul, sub_self, mul_zero, mul_zero]; exact mul_self_nonneg _
  · rw [Set.indicator_of_notMem hti, zero_mul, sub_zero]
    obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht
    have hji : j ≠ i := fun heq => hti (heq ▸ htj)
    have ht_sep : gi - r ≤ |t - lam i| := by
      have h1 : |t - lam j| ≤ r := abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr htj.2, sub_le_comm.mp htj.1⟩
      have h2 : |lam j - lam i| ≤ |t - lam j| + |t - lam i| := by
        have : lam j - lam i = -(t - lam j) + (t - lam i) := by ring
        rw [this]
        calc |-(t - lam j) + (t - lam i)| ≤ |-(t - lam j)| + |t - lam i| := abs_add_le _ _
          _ = |t - lam j| + |t - lam i| := by rw [abs_neg]
      linarith only [hsep j hji, h1, h2]
    have hsq : (gi - r) ^ 2 ≤ (t - lam i) ^ 2 := by
      rw [← sq_abs (t - lam i)]; exact pow_le_pow_left₀ hgap_pos.le ht_sep 2
    calc (gi - r) ^ 2 * (f0 t * f0 t) ≤ (t - lam i) ^ 2 * (f0 t * f0 t) :=
          mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
      _ = (t * f0 t - lam i * f0 t) * (t * f0 t - lam i * f0 t) := by ring

private lemma smear_band_resolvent {N : ℕ}
    {A Ac : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAc_herm : Ac.IsHermitian)
    {η r : ℝ} (hη : 0 < η) (hη_le_r : η ≤ r) (hη2_pos : 0 < η / 2)
    (hAc_dist : ∀ l : Fin N, ∃ j : Fin N, |hAc_herm.eigenvalues l - hA.eigenvalues j| < η / 6)
    (i : Fin N) (gi : ℝ) (hgi : r < gi)
    (hsep : ∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|)
    (f1 : SmearSpace hAc_herm (η / 2)) :
    (gi - r) ^ 2 *
        ‖f1 - smearBandProj hAc_herm hη2_pos (bandSet hA.eigenvalues r i) measurableSet_Icc f1‖ ^ 2 ≤
      ‖smearOp hAc_herm hη2_pos f1 - hA.eigenvalues i • f1‖ ^ 2 := by
  have hgap_pos : 0 < gi - r := sub_pos.mpr hgi
  have h1_sep : ∀ l : Fin N, ∀ t ∈ Set.Icc (hAc_herm.eigenvalues l - η / 2) (hAc_herm.eigenvalues l + η / 2),
      t ∉ bandSet hA.eigenvalues r i → gi - r ≤ |t - hA.eigenvalues i| := by
    intro l t ht hti
    obtain ⟨j, hj⟩ := hAc_dist l
    have h1 : |t - hAc_herm.eigenvalues l| ≤ η / 2 :=
      abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ht.2, sub_le_comm.mp ht.1⟩
    have h2 : |t - hA.eigenvalues j| ≤ |t - hAc_herm.eigenvalues l| + |hAc_herm.eigenvalues l - hA.eigenvalues j| := by
      have : t - hA.eigenvalues j = (t - hAc_herm.eigenvalues l) + (hAc_herm.eigenvalues l - hA.eigenvalues j) := by ring
      rw [this]; exact abs_add_le _ _
    have hη_sum : η / 2 + η / 6 ≤ η := by linarith only [hη]
    have h3 : |t - hA.eigenvalues j| ≤ r := calc
      |t - hA.eigenvalues j| ≤ |t - hAc_herm.eigenvalues l| + |hAc_herm.eigenvalues l - hA.eigenvalues j| := h2
      _ ≤ η / 2 + η / 6 := add_le_add h1 hj.le
      _ ≤ η := hη_sum
      _ ≤ r := hη_le_r
    have htj : t ∈ bandSet hA.eigenvalues r j :=
      ⟨sub_le_comm.mp (abs_sub_le_iff.mp h3).2, sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h3).1⟩
    have hji : j ≠ i := fun heq => hti (heq ▸ htj)
    have h4 : |hA.eigenvalues j - hA.eigenvalues i| ≤ |t - hA.eigenvalues j| + |t - hA.eigenvalues i| := by
      have : hA.eigenvalues j - hA.eigenvalues i = -(t - hA.eigenvalues j) + (t - hA.eigenvalues i) := by ring
      rw [this]
      calc |-(t - hA.eigenvalues j) + (t - hA.eigenvalues i)|
          ≤ |-(t - hA.eigenvalues j)| + |t - hA.eigenvalues i| := abs_add_le _ _
        _ = |t - hA.eigenvalues j| + |t - hA.eigenvalues i| := by rw [abs_neg]
    linarith only [hsep j hji, h3, h4]
  exact smearBandProj_outside_resolvent hAc_herm hη2_pos (I := bandSet hA.eigenvalues r i)
    measurableSet_Icc hgap_pos.le h1_sep f1

private lemma cave_bandProj_eq_self_of_N1 {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hN1 : N = 1) (i : Fin N) (f0 : CaveSpace lam r) :
    bandProj lam hr i f0 = f0 := by
  have hi_all : ∀ j : Fin N, j = i := fun j => Fin.ext (by omega)
  apply Lp.ext
  filter_upwards [bandProj_coeFn lam hr i f0,
    ae_restrict_mem (measurableSet_caveSet lam r)] with t hE ht
  obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht
  rw [hi_all j] at htj
  rw [hE, Set.indicator_of_mem htj, one_mul]

private lemma smear_bandProj_eq_self_of_N1 {N : ℕ}
    {A Ac : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAc_herm : Ac.IsHermitian)
    {η r : ℝ} (hη : 0 < η) (hη_le_r : η ≤ r) (hη2_pos : 0 < η / 2)
    (hAc_dist : ∀ l : Fin N, ∃ j : Fin N, |hAc_herm.eigenvalues l - hA.eigenvalues j| < η / 6)
    (hN1 : N = 1) (i : Fin N) (f1 : SmearSpace hAc_herm (η / 2)) :
    smearBandProj hAc_herm hη2_pos (bandSet hA.eigenvalues r i) measurableSet_Icc f1 = f1 := by
  have hi_all : ∀ j : Fin N, j = i := fun j => Fin.ext (by omega)
  apply PiLp.ext; intro l
  apply Lp.ext
  change (mulOp (Set.indicator (bandSet hA.eigenvalues r i) (fun _ => (1 : ℝ))) _ zero_le_one _ (f1 l) : ℝ → ℝ) =ᵐ[_] _
  filter_upwards [mulOp_coeFn (Set.indicator (bandSet hA.eigenvalues r i) (fun _ => (1 : ℝ))) _ zero_le_one _ (f1 l),
    ae_restrict_mem measurableSet_Icc] with t hE ht
  obtain ⟨j, hj⟩ := hAc_dist l
  rw [hi_all j] at hj
  have h1 : |t - hAc_herm.eigenvalues l| ≤ η / 2 :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ht.2, sub_le_comm.mp ht.1⟩
  have h2 : |t - hA.eigenvalues i| ≤ |t - hAc_herm.eigenvalues l| + |hAc_herm.eigenvalues l - hA.eigenvalues i| := by
    have : t - hA.eigenvalues i = (t - hAc_herm.eigenvalues l) + (hAc_herm.eigenvalues l - hA.eigenvalues i) := by ring
    rw [this]; exact abs_add_le _ _
  have hη_sum : η / 2 + η / 6 ≤ η := by linarith only [hη]
  have h3 : |t - hA.eigenvalues i| ≤ r := calc
    |t - hA.eigenvalues i| ≤ |t - hAc_herm.eigenvalues l| + |hAc_herm.eigenvalues l - hA.eigenvalues i| := h2
    _ ≤ η / 2 + η / 6 := add_le_add h1 hj.le
    _ ≤ η := hη_sum
    _ ≤ r := hη_le_r
  have hti : t ∈ bandSet hA.eigenvalues r i :=
    ⟨sub_le_comm.mp (abs_sub_le_iff.mp h3).2, sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h3).1⟩
  rw [hE, Set.indicator_of_mem hti, one_mul]

private lemma directSum3_leakage_sep {N : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {η r α : ℝ} (hη : 0 < η)
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (E0 : Fin N → (H0 →L[ℝ] H0)) (E1 : Fin N → (H1 →L[ℝ] H1)) (E2 : Fin N → (H2 →L[ℝ] H2))
    (A_ac : WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hAac_eq : ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)))
    (E_ac : Fin N → (WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2))))
    (hEac_eq : ∀ i z, E_ac i z = WithLp.toLp 2 (E0 i z.ofLp.1, WithLp.toLp 2 (E1 i z.ofLp.2.ofLp.1, E2 i z.ofLp.2.ofLp.2)))
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (J_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hJac_eq : ∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (Real.sqrt (1 - α ^ 2) • J1 x, 0)))
    (hInter_lt : ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η)
    (h0_res : ∀ (i : Fin N) (gi : ℝ), r < gi →
      (∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|) →
      ∀ f0 : H0, (gi - r) ^ 2 * ‖f0 - E0 i f0‖ ^ 2 ≤ ‖M0 f0 - hA.eigenvalues i • f0‖ ^ 2)
    (h1_res : ∀ (i : Fin N) (gi : ℝ), r < gi →
      (∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|) →
      ∀ f1 : H1, (gi - r) ^ 2 * ‖f1 - E1 i f1‖ ^ 2 ≤ ‖M1 f1 - hA.eigenvalues i • f1‖ ^ 2) :
    let lam := hA.eigenvalues
    let v : Fin N → EuclideanSpace ℝ (Fin N) :=
      fun i => WithLp.toLp 2 (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1)
    ∀ (i : Fin N) (gi : ℝ), r < gi →
      (∀ j : Fin N, j ≠ i → gi ≤ |lam j - lam i|) →
      ‖J_ac (v i) - E_ac i (J_ac (v i))‖ < η / (gi - r) := by
  intro lam v i gi hgi hsep
  set β_ac := Real.sqrt (1 - α ^ 2)
  set UA := hA.eigenvectorUnitary.1
  have hUA_L : UAᵀ * UA = 1 := sm_specU_left hA
  have hA_eq : A = UA * Matrix.diagonal lam * UAᵀ := sm_specU_decomp hA
  have hv_norm : ‖v i‖ = 1 := by
    have hsq : ‖v i‖ ^ 2 = 1 ^ 2 := by
      rw [norm_toLp_sq, isometry_dotProduct hUA_L]; simp [dotProduct, Pi.single_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv_eig : matCLM A (v i) = lam i • v i := by
    ext s; change (A *ᵥ (UA *ᵥ Pi.single i 1)) s = lam i * (UA *ᵥ Pi.single i 1) s
    rw [real_symm_eigenvector_mulVec hUA_L hA_eq i]; rfl
  have hgap_pos : 0 < gi - r := sub_pos.mpr hgi
  have hsum_res : (gi - r) ^ 2 * ‖J_ac (v i) - E_ac i (J_ac (v i))‖ ^ 2 ≤
      ‖A_ac (J_ac (v i)) - lam i • J_ac (v i)‖ ^ 2 := by
    have hLHS : ‖J_ac (v i) - E_ac i (J_ac (v i))‖ ^ 2 =
        ‖α • J0 (v i) - E0 i (α • J0 (v i))‖ ^ 2 +
        ‖β_ac • J1 (v i) - E1 i (β_ac • J1 (v i))‖ ^ 2 := by
      have hvec : J_ac (v i) - E_ac i (J_ac (v i)) =
          WithLp.toLp 2 (α • J0 (v i) - E0 i (α • J0 (v i)),
            WithLp.toLp 2 (β_ac • J1 (v i) - E1 i (β_ac • J1 (v i)), (0 : H2))) := by
        rw [hEac_eq i, hJac_eq (v i)]
        exact toLp2_triple_eq _ _ rfl rfl (by
          change (0 : H2) - E2 i 0 = 0
          rw [map_zero, sub_self])
      rw [hvec, toLp2_norm_sq, toLp2_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero]
    have hRHS : ‖A_ac (J_ac (v i)) - lam i • J_ac (v i)‖ ^ 2 =
        ‖M0 (α • J0 (v i)) - lam i • (α • J0 (v i))‖ ^ 2 +
        ‖M1 (β_ac • J1 (v i)) - lam i • (β_ac • J1 (v i))‖ ^ 2 := by
      have hvec : A_ac (J_ac (v i)) - lam i • J_ac (v i) =
          WithLp.toLp 2 (M0 (α • J0 (v i)) - lam i • (α • J0 (v i)),
            WithLp.toLp 2 (M1 (β_ac • J1 (v i)) - lam i • (β_ac • J1 (v i)), (0 : H2))) := by
        rw [hAac_eq, hJac_eq (v i)]
        exact toLp2_triple_eq _ _ rfl rfl (by
          change M2 0 - lam i • (0 : H2) = 0
          rw [map_zero, smul_zero, sub_self])
      rw [hvec, toLp2_norm_sq, toLp2_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [hLHS, hRHS, mul_add]
    exact add_le_add (h0_res i gi hgi hsep (α • J0 (v i))) (h1_res i gi hgi hsep (β_ac • J1 (v i)))
  have hres_lt : ‖A_ac (J_ac (v i)) - lam i • J_ac (v i)‖ < η := by
    have heq : A_ac (J_ac (v i)) - lam i • J_ac (v i) =
        (A_ac.comp J_ac - J_ac.comp (matCLM A)) (v i) := by
      change _ = A_ac (J_ac (v i)) - J_ac (matCLM A (v i))
      rw [hv_eig, map_smul]
    rw [heq]
    calc ‖(A_ac.comp J_ac - J_ac.comp (matCLM A)) (v i)‖
        ≤ ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ * ‖v i‖ :=
          (A_ac.comp J_ac - J_ac.comp (matCLM A)).le_opNorm (v i)
      _ = ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ := by rw [hv_norm, mul_one]
      _ < η := hInter_lt
  have hmul_lt : (gi - r) * ‖J_ac (v i) - E_ac i (J_ac (v i))‖ < η := by
    have hsq_lt : ((gi - r) * ‖J_ac (v i) - E_ac i (J_ac (v i))‖) ^ 2 < η ^ 2 := by
      rw [mul_pow]
      exact lt_of_le_of_lt hsum_res (pow_lt_pow_left₀ hres_lt (norm_nonneg _) two_ne_zero)
    exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq_lt
  exact (lt_div_iff₀ hgap_pos).mpr (by linarith only [hmul_lt])

private lemma directSum3_leakage_zero {N : ℕ}
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {α : ℝ}
    (E0 : Fin N → (H0 →L[ℝ] H0)) (E1 : Fin N → (H1 →L[ℝ] H1)) (E2 : Fin N → (H2 →L[ℝ] H2))
    (E_ac : Fin N → (WithLp 2 (H0 × WithLp 2 (H1 × H2)) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2))))
    (hEac_eq : ∀ i z, E_ac i z = WithLp.toLp 2 (E0 i z.ofLp.1, WithLp.toLp 2 (E1 i z.ofLp.2.ofLp.1, E2 i z.ofLp.2.ofLp.2)))
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (J_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] WithLp 2 (H0 × WithLp 2 (H1 × H2)))
    (hJac_eq : ∀ x, J_ac x = WithLp.toLp 2 (α • J0 x, WithLp.toLp 2 (Real.sqrt (1 - α ^ 2) • J1 x, 0)))
    (h0_eq : ∀ (i : Fin N) (f0 : H0), E0 i f0 = f0)
    (h1_eq : ∀ (i : Fin N) (f1 : H1), E1 i f1 = f1)
    (v : Fin N → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    J_ac (v i) - E_ac i (J_ac (v i)) = 0 := by
  rw [hEac_eq i, hJac_eq (v i)]
  refine toLp2_triple_eq _ _ ?_ ?_ ?_
  · change α • J0 (v i) - E0 i (α • J0 (v i)) = 0
    rw [h0_eq, sub_self]
  · change Real.sqrt (1 - α ^ 2) • J1 (v i) - E1 i (Real.sqrt (1 - α ^ 2) • J1 (v i)) = 0
    rw [h1_eq, sub_self]
  · change (0 : H2) - E2 i 0 = 0
    rw [map_zero, sub_self]

private lemma continuous_smearing_assemble {N k : ℕ} (hN : 0 < N)
    {H0 H1 H2 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℝ H0] [CompleteSpace H0]
    [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]
    {A H0_mat Ac : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {η r M_V α γ : ℝ} (hη : 0 < η) (hM_V_pos : 0 < M_V) (hM_V_ge1 : 1 ≤ M_V)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4) (hγ_pos : 0 < γ)
    (hγ_def : γ = α ^ 2 / (1 - α ^ 2)) (hAc_def : Ac = A - γ • H0_mat)
    (hα_prod_lt : α * (2 * ‖A‖ + r) < η / 2) (hγ_prod_lt : γ * (2 * ‖A‖ + r) < η / 6)
    (hH0_norm : ‖H0_mat‖ ≤ 2 * ‖A‖ + r)
    {α_rec β_rec : Fin k → ℝ} {V : Matrix (Fin N) (Fin (k + 1)) ℝ} {p : Fin (k + 1) → ℝ[X]}
    (M0 : H0 →L[ℝ] H0) (M1 : H1 →L[ℝ] H1) (M2 : H2 →L[ℝ] H2)
    (hM0_sa : ∀ x y, ⟪M0 x, y⟫_ℝ = ⟪x, M0 y⟫_ℝ)
    (hM1_sa : ∀ x y, ⟪M1 x, y⟫_ℝ = ⟪x, M1 y⟫_ℝ)
    (hM2_sa : ∀ x y, ⟪M2 x, y⟫_ℝ = ⟪x, M2 y⟫_ℝ)
    (E0 : Fin N → (H0 →L[ℝ] H0)) (E1 : Fin N → (H1 →L[ℝ] H1)) (E2 : Fin N → (H2 →L[ℝ] H2))
    (b0 : H0) (φ0 : Fin (k + 1) → H0)
    (hb0_norm : ‖b0‖ = 1) (hφ0_zero : φ0 0 = b0) (hφ0_orth : Orthonormal ℝ φ0)
    (hφ0_poly : ∀ j : Fin (k + 1), φ0 j = Polynomial.aeval M0 (p j) b0)
    (hφ0_rec : ∀ j : Fin k, M0 (φ0 j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ0 s)
    (J0 : EuclideanSpace ℝ (Fin N) →L[ℝ] H0)
    (J1 : EuclideanSpace ℝ (Fin N) →L[ℝ] H1)
    (W2 : EuclideanSpace ℝ (Fin N) →L[ℝ] H2)
    (hJ0_iso : J0.adjoint.comp J0 = 1) (hJ0_norm : ∀ x, ‖J0 x‖ = ‖x‖)
    (hJ0_φ : ∀ j : Fin (k + 1), J0.adjoint (φ0 j) = WithLp.toLp 2 (fun s => M_V⁻¹ * V s j))
    (hH0_clm : matCLM H0_mat = J0.adjoint.comp (M0.comp J0) - matCLM A)
    (hM0J0_inter : ∀ x : EuclideanSpace ℝ (Fin N), ‖M0 (J0 x) - J0 (matCLM A x)‖ ≤ (2 * ‖A‖ + r) * ‖x‖)
    (hJ1_iso : J1.adjoint.comp J1 = 1 ∧ ∀ x, ‖J1 x‖ = ‖x‖)
    (hW2_iso : W2.adjoint.comp W2 = 1 ∧ ∀ x, ‖W2 x‖ = ‖x‖)
    (hJ1_comp : J1.adjoint.comp (M1.comp J1) = matCLM Ac)
    (hW2_comp : W2.adjoint.comp (M2.comp W2) = matCLM A)
    (hJ1_inter : ∀ y, ‖M1 (J1 y) - J1 (matCLM Ac y)‖ ^ 2 = ((η / 2) ^ 2 / 3) * ‖y‖ ^ 2)
    (h0_res : ∀ (i : Fin N) (gi : ℝ), r < gi →
      (∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|) →
      ∀ f0 : H0, (gi - r) ^ 2 * ‖f0 - E0 i f0‖ ^ 2 ≤ ‖M0 f0 - hA.eigenvalues i • f0‖ ^ 2)
    (h1_res : ∀ (i : Fin N) (gi : ℝ), r < gi →
      (∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|) →
      ∀ f1 : H1, (gi - r) ^ 2 * ‖f1 - E1 i f1‖ ^ 2 ≤ ‖M1 f1 - hA.eigenvalues i • f1‖ ^ 2)
    (h0_N1 : N = 1 → ∀ (i : Fin N) (f0 : H0), E0 i f0 = f0)
    (h1_N1 : N = 1 → ∀ (i : Fin N) (f1 : H1), E1 i f1 = f1) :
    let κ_ac := M_V / α
    let lam := hA.eigenvalues
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    ∃ (H_ac : Type) (_ : NormedAddCommGroup H_ac) (_ : InnerProductSpace ℝ H_ac) (_ : CompleteSpace H_ac)
      (A_ac : H_ac →L[ℝ] H_ac)
      (E_ac : Fin N → (H_ac →L[ℝ] H_ac))
      (b_ac : H_ac) (φ_ac : Fin (k + 1) → H_ac)
      (J_ac L_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac),
      let D_ac : H_ac →L[ℝ] EuclideanSpace ℝ (Fin N) := κ_ac • J_ac.adjoint
      let P_ac : H_ac →L[ℝ] H_ac := L_ac.comp D_ac
      (∀ x y : H_ac, ⟪A_ac x, y⟫_ℝ = ⟪x, A_ac y⟫_ℝ) ∧
      ‖b_ac‖ = 1 ∧ φ_ac 0 = b_ac ∧ Orthonormal ℝ φ_ac ∧
      (∀ j : Fin (k + 1), φ_ac j = Polynomial.aeval A_ac (p j) b_ac) ∧
      (∀ j : Fin k, A_ac (φ_ac j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ_ac s) ∧
      J_ac.adjoint.comp J_ac = 1 ∧ L_ac.adjoint.comp L_ac = 1 ∧
      D_ac.comp L_ac = 1 ∧ P_ac.comp P_ac = P_ac ∧
      ‖D_ac‖ = κ_ac ∧ ‖P_ac‖ = κ_ac ∧
      (∀ j : Fin (k + 1), D_ac (φ_ac j) = WithLp.toLp 2 (fun s => V s j)) ∧
      J_ac.adjoint.comp (A_ac.comp J_ac) = matCLM A ∧
      L_ac.adjoint.comp (A_ac.comp L_ac) = matCLM A ∧
      D_ac.comp (A_ac.comp L_ac) = matCLM A ∧
      ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η ∧
      (∀ (i : Fin N) (gi : ℝ), r < gi →
        (∀ j : Fin N, j ≠ i → gi ≤ |lam j - lam i|) →
        ‖J_ac (v i) - E_ac i (J_ac (v i))‖ < η / (gi - r)) ∧
      (N = 1 → ∀ i : Fin N, J_ac (v i) - E_ac i (J_ac (v i)) = 0) := by
  intro κ_ac lam UA v
  let H_ac := WithLp 2 (H0 × WithLp 2 (H1 × H2))
  obtain ⟨A_ac, hAac_eq⟩ : ∃ A_ac : H_ac →L[ℝ] H_ac,
      ∀ z, A_ac z = WithLp.toLp 2 (M0 z.ofLp.1, WithLp.toLp 2 (M1 z.ofLp.2.ofLp.1, M2 z.ofLp.2.ofLp.2)) :=
    ⟨directSum3Op M0 M1 M2, fun _ => rfl⟩
  obtain ⟨E_ac, hEac_eq⟩ : ∃ E_ac : Fin N → (H_ac →L[ℝ] H_ac),
      ∀ i z, E_ac i z = WithLp.toLp 2 (E0 i z.ofLp.1, WithLp.toLp 2 (E1 i z.ofLp.2.ofLp.1, E2 i z.ofLp.2.ofLp.2)) :=
    ⟨fun i => directSum3Op (E0 i) (E1 i) (E2 i), fun _ _ => rfl⟩
  obtain ⟨b_ac, φ_ac, J_ac, L_ac, hJac_eq, hAac_sa, hb_ac_norm, hφ_ac_zero, hφ_ac_orth,
      hφ_ac_poly, hφ_ac_rec, hJJ, hLL, hDL, hPP, hDac_norm, hPac_norm,
      hObs_ac, hJAJ, hLAL, hDAL, hInter_lt⟩ :=
    continuous_smearing_combine hN hη hM_V_pos hM_V_ge1 hα_pos hα_le hγ_pos hγ_def hAc_def
      hα_prod_lt hγ_prod_lt hH0_norm M0 M1 M2 hM0_sa hM1_sa hM2_sa A_ac hAac_eq
      b0 φ0 hb0_norm hφ0_zero hφ0_orth hφ0_poly hφ0_rec
      J0 J1 W2 hJ0_iso hJ0_norm hJ0_φ hH0_clm hM0J0_inter
      hJ1_iso hW2_iso hJ1_comp hW2_comp hJ1_inter
  have hLeak := directSum3_leakage_sep hA hη M0 M1 M2 E0 E1 E2
    A_ac hAac_eq E_ac hEac_eq J0 J1 J_ac hJac_eq hInter_lt h0_res h1_res
  have hLeak_N1 : N = 1 → ∀ i : Fin N, J_ac (v i) - E_ac i (J_ac (v i)) = 0 := fun hN1 i =>
    directSum3_leakage_zero E0 E1 E2 E_ac hEac_eq J0 J1 J_ac hJac_eq (h0_N1 hN1) (h1_N1 hN1) v i
  exact ⟨H_ac, inferInstance, inferInstance, inferInstance, A_ac, E_ac, b_ac, φ_ac, J_ac, L_ac,
    hAac_sa, hb_ac_norm, hφ_ac_zero, hφ_ac_orth, hφ_ac_poly, hφ_ac_rec,
    hJJ, hLL, hDL, hPP, hDac_norm, hPac_norm,
    hObs_ac, hJAJ, hLAL, hDAL, hInter_lt, hLeak, hLeak_N1⟩

/-- **Proposition A.3 (`prop:continuous-balanced`, Continuous smearing completion without
moment-matrix inversion)**:
Given symmetric `A ∈ ℝ^{N × N}` (`N > 0`), `η > 0`, `r ≥ η` (`Λ = ⋃_i [λ_i - r, λ_i + r]`),
target `V ∈ ℝ^{N × (k + 1)}`, representing density `w` (`0 < w_min ≤ w ≤ w_max` on `Λ`) with
orthonormal recurrence polynomials `p_0, …, p_k` (`p_0 = 1`, `X p_j = ∑ s, T_under s j • p_s`),
set `a = ‖A‖`, `M_V = max 1 ‖V‖`, `α = η / (2 (2a + r + η))`, and `κ_ac = M_V / α`.
Then there exist a real Hilbert space `H_ac` (an orthogonal direct sum of `L²` spaces on
intervals contained inside `Λ`), a bounded self-adjoint multiplication operator `A_ac`,
band projections `E_i^{ac}` (`1_{I_i}` on every summand), an exact orthonormal Lanczos
sequence `φ̃_0, …, φ̃_k` on `A_ac`, isometries `J_ac, L_ac : ℝ^N →L[ℝ] H_ac`, and
`D_ac = κ_ac • J_ac^*`, `P_ac = L_ac ∘ D_ac` satisfying:
- `D_ac L_ac = I_N`, `P_ac^2 = P_ac`, `‖P_ac‖ = ‖D_ac‖ = κ_ac`,
- exact observation `D_ac φ̃_j = V(:, j)`,
- exact compressions `J_ac^* A_ac J_ac = L_ac^* A_ac L_ac = D_ac A_ac L_ac = A`,
- strict intertwining `‖A_ac J_ac - J_ac A‖ < η` (uniformly `≤ √(17/36) η < η`),
- controlled incoming leakage: whenever `∀ j ≠ i, g_i ≤ |λ_j - λ_i|` with `r < g_i`,
  `‖(I - E_i^{ac}) J_ac v_i‖ < η / (g_i - r)` (and `= 0` when `N = 1`). -/
theorem continuous_smearing_completion {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {η r : ℝ} (hη : 0 < η) (hη_le_r : η ≤ r)
    {α_rec β_rec : Fin k → ℝ}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {w : ℝ → ℝ} {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_meas : AEStronglyMeasurable w (caveMeasure hA.eigenvalues r))
    (hw_lo : ∀ t ∈ caveSet hA.eigenvalues r, w_min ≤ w t)
    (hw_hi : ∀ t ∈ caveSet hA.eigenvalues r, w t ≤ w_max)
    {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc =
      ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • p s)
    (horth_w : ∀ j l : Fin (k + 1),
      ∫ t in caveSet hA.eigenvalues r, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0) :
    let a := ‖A‖
    let M_V := max 1 ‖V‖
    let α := η / (2 * (2 * a + r + η))
    let κ_ac := M_V / α
    let lam := hA.eigenvalues
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    0 < α ∧ α ≤ 1 / 4 ∧ ((0 < a ∨ η < r) → α < 1 / 4) ∧
    ∃ (H_ac : Type) (_ : NormedAddCommGroup H_ac) (_ : InnerProductSpace ℝ H_ac) (_ : CompleteSpace H_ac)
      (A_ac : H_ac →L[ℝ] H_ac)
      (E_ac : Fin N → (H_ac →L[ℝ] H_ac))
      (b_ac : H_ac) (φ_ac : Fin (k + 1) → H_ac)
      (J_ac L_ac : EuclideanSpace ℝ (Fin N) →L[ℝ] H_ac),
      let D_ac : H_ac →L[ℝ] EuclideanSpace ℝ (Fin N) := κ_ac • J_ac.adjoint
      let P_ac : H_ac →L[ℝ] H_ac := L_ac.comp D_ac
      (∀ x y : H_ac, ⟪A_ac x, y⟫_ℝ = ⟪x, A_ac y⟫_ℝ) ∧
      ‖b_ac‖ = 1 ∧ φ_ac 0 = b_ac ∧ Orthonormal ℝ φ_ac ∧
      (∀ j : Fin (k + 1), φ_ac j = Polynomial.aeval A_ac (p j) b_ac) ∧
      (∀ j : Fin k, A_ac (φ_ac j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α_rec β_rec s j • φ_ac s) ∧
      J_ac.adjoint.comp J_ac = 1 ∧ L_ac.adjoint.comp L_ac = 1 ∧
      D_ac.comp L_ac = 1 ∧ P_ac.comp P_ac = P_ac ∧
      ‖D_ac‖ = κ_ac ∧ ‖P_ac‖ = κ_ac ∧
      (∀ j : Fin (k + 1), D_ac (φ_ac j) = WithLp.toLp 2 (fun s => V s j)) ∧
      J_ac.adjoint.comp (A_ac.comp J_ac) = matCLM A ∧
      L_ac.adjoint.comp (A_ac.comp L_ac) = matCLM A ∧
      D_ac.comp (A_ac.comp L_ac) = matCLM A ∧
      ‖A_ac.comp J_ac - J_ac.comp (matCLM A)‖ < η ∧
      (∀ (i : Fin N) (gi : ℝ), r < gi →
        (∀ j : Fin N, j ≠ i → gi ≤ |lam j - lam i|) →
        ‖J_ac (v i) - E_ac i (J_ac (v i))‖ < η / (gi - r)) ∧
      (N = 1 → ∀ i : Fin N, J_ac (v i) - E_ac i (J_ac (v i)) = 0) := by
  intro a M_V α κ_ac lam UA v
  have hr : 0 < r := lt_of_lt_of_le hη hη_le_r
  have ha_nn : 0 ≤ a := norm_nonneg A
  have hden_pos : 0 < 2 * (2 * a + r + η) := by linarith
  have hα_pos : 0 < α := div_pos hη hden_pos
  have hα_le : α ≤ 1 / 4 := by
    dsimp only [α]; rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  have hα_lt_of : (0 < a ∨ η < r) → α < 1 / 4 := fun h => by
    dsimp only [α]; rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    rcases h with ha | hr' <;> linarith
  have hM_V_ge1 : 1 ≤ M_V := le_max_left _ _
  have hM_V_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one hM_V_ge1
  refine ⟨hα_pos, hα_le, hα_lt_of, ?_⟩
  -- Steps 1–3: Base model on `H_0 = CaveSpace lam r`
  obtain ⟨b0, φ0, J0, hb0_norm, hφ0_zero, hφ0_orth, hφ0_poly, hφ0_rec,
      hJ0_iso, hJ0_norm, hJ0_φ⟩ :=
    continuous_smearing_build_J0 hN hr V hw_min hw_meas hw_lo hw_hi hp0 hrec horth_w
  obtain ⟨H0, hH0_herm, hH0_clm, hH0_norm, hM0J0_inter⟩ :=
    continuous_smearing_defect_H0 hN hA hr J0 hJ0_norm
  -- Step 4: `γ = α² / (1 - α²)`, `A_c = A - γ H_0`, `γ (2a + r) < η / 6`, Weyl inclusion
  have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le]
  set γ := α ^ 2 / (1 - α ^ 2)
  have hγ_pos : 0 < γ := div_pos (pow_pos hα_pos 2) h1α2_pos
  have hα_prod_lt : α * (2 * a + r) < η / 2 := by
    dsimp only [α]
    have hlt1 : (2 * a + r) / (2 * (2 * a + r + η)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    calc η / (2 * (2 * a + r + η)) * (2 * a + r)
        = η * ((2 * a + r) / (2 * (2 * a + r + η))) := by ring
      _ < η * (1 / 2) := mul_lt_mul_of_pos_left hlt1 hη
      _ = η / 2 := by ring
  have hγ_prod_lt : γ * (2 * a + r) < η / 6 := by
    have h15 : (15 / 16 : ℝ) ≤ 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le]
    have hγ_le : γ ≤ (16 / 15 : ℝ) * α ^ 2 := by
      dsimp only [γ]; rw [div_le_iff₀ h1α2_pos]; nlinarith only [h15, pow_pos hα_pos 2]
    have h2ar_pos : 0 < 2 * a + r := by linarith only [ha_nn, hr]
    have hstep1 : γ * (2 * a + r) ≤ (16 / 15 : ℝ) * α ^ 2 * (2 * a + r) :=
      mul_le_mul_of_nonneg_right hγ_le h2ar_pos.le
    have hstep2 : (16 / 15 : ℝ) * α ^ 2 * (2 * a + r) < (16 / 15 : ℝ) * (1 / 4) * (η / 2) := by
      have h1 : α * (α * (2 * a + r)) ≤ (1 / 4) * (α * (2 * a + r)) :=
        mul_le_mul_of_nonneg_right hα_le (mul_nonneg hα_pos.le h2ar_pos.le)
      have h2 : (1 / 4 : ℝ) * (α * (2 * a + r)) < (1 / 4) * (η / 2) :=
        mul_lt_mul_of_pos_left hα_prod_lt (by norm_num)
      linarith only [h1, h2]
    linarith only [hstep1, hstep2, hη]
  set Ac : Matrix (Fin N) (Fin N) ℝ := A - γ • H0
  have hAc_herm : Ac.IsHermitian := hA.sub (by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_smul]
    exact congrArg (γ • ·) ((conjTranspose_eq_transpose_real H0).symm.trans hH0_herm.eq))
  have hAc_dist : ∀ l : Fin N, ∃ j : Fin N, |hAc_herm.eigenvalues l - lam j| < η / 6 := by
    intro l
    have hdiff : Ac - A = -(γ • H0) := by dsimp only [Ac]; abel
    have hΔ_norm : ‖Ac - A‖ < η / 6 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos]
      calc γ * ‖H0‖ ≤ γ * (2 * a + r) := mul_le_mul_of_nonneg_left hH0_norm hγ_pos.le
        _ < η / 6 := hγ_prod_lt
    obtain ⟨j, hj⟩ := weyl_eigenvalue_enclosure hA hAc_herm (le_refl ‖Ac - A‖) l
    exact ⟨j, lt_of_le_of_lt hj hΔ_norm⟩
  -- Step 5: Assemble `H_ac = H_0 ⊕ (K(A_c, η/2) ⊕ K(A, η/2))` via abstract Hilbert-space assembly
  have hη2_pos : 0 < η / 2 := by linarith only [hη]
  exact continuous_smearing_assemble hN hA hη hM_V_pos hM_V_ge1 hα_pos hα_le hγ_pos rfl rfl
    hα_prod_lt hγ_prod_lt hH0_norm
    (caveOp lam hr) (smearOp hAc_herm hη2_pos) (smearOp hA hη2_pos)
    (caveOp_selfAdj lam hr) (smearOp_selfAdj hAc_herm hη2_pos) (smearOp_selfAdj hA hη2_pos)
    (bandProj lam hr)
    (fun i => smearBandProj hAc_herm hη2_pos (bandSet lam r i) measurableSet_Icc)
    (fun i => smearBandProj hA hη2_pos (bandSet lam r i) measurableSet_Icc)
    b0 φ0 hb0_norm hφ0_zero hφ0_orth hφ0_poly hφ0_rec
    J0 (smearIso hAc_herm hη2_pos) (smearIso hA hη2_pos)
    hJ0_iso hJ0_norm hJ0_φ hH0_clm hM0J0_inter
    (smearIso_isometry hAc_herm hη2_pos) (smearIso_isometry hA hη2_pos)
    (smearIso_compress hAc_herm hη2_pos) (smearIso_compress hA hη2_pos)
    (smearIso_intertwine_sq hAc_herm hη2_pos)
    (cave_band_resolvent hr)
    (smear_band_resolvent hA hAc_herm hη hη_le_r hη2_pos hAc_dist)
    (cave_bandProj_eq_self_of_N1 hr)
    (smear_bandProj_eq_self_of_N1 hA hAc_herm hη hη_le_r hη2_pos hAc_dist)

end ContinuousSmearingTheorem

end

end PlatosCave
