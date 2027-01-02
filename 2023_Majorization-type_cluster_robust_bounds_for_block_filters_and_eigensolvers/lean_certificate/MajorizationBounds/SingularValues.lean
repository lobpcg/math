module

public import MajorizationBounds.Majorization
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# SingularValues

Complex Hermitian spectral theory, Courant–Fischer min-max, Cauchy interlacing,
Weyl PSD monotonicity, unitary invariance, singular values `singVal`, the Flag
Intersection Lemma, Gel'fand–Naimark / Horn multiplicative singular-value
inequalities, and **Lemma 2.2** (`lm:major`) of:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder

namespace MajorizationBounds

section ComplexL2Helpers

lemma re_star_dotProduct_self {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    (star x.ofLp ⬝ᵥ x.ofLp).re = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, ← sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma star_dotProduct_self_eq_ofReal_norm_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact re_star_dotProduct_self x
  · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ => ?_
    ring

lemma star_mulVec_eq_vecMul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    star (A *ᵥ x) = star x ᵥ* Aᴴ := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]

lemma star_mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
  rw [star_mulVec_eq_vecMul_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma finrank_map_of_injective {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    {f : E →ₗ[ℂ] F} (hf : Function.Injective f) (V : Submodule ℂ E) :
    Module.finrank ℂ (V.map f) = Module.finrank ℂ V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  have hker : LinearMap.ker (f.domRestrict V) = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨x, _⟩ hxK
    exact Subtype.ext (hf (by simpa using hxK))
  have hrange : LinearMap.range (f.domRestrict V) = V.map f := by
    ext y; simp [Submodule.mem_map]
  rw [hrange, hker, finrank_bot, add_zero] at h1
  exact h1

lemma eigenvalues₀_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

lemma norm_sq_toLp_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = (star x ⬝ᵥ ((Aᴴ * A) *ᵥ x)).re := by
  rw [← re_star_dotProduct_self (WithLp.toLp 2 (A *ᵥ x))]
  change (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)).re = _
  rw [star_mulVec_dotProduct_mulVec]

lemma isometry_norm_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (U *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_toLp_mulVec, hU, Matrix.one_mulVec, re_star_dotProduct_self]

lemma isometry_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (U *ᵥ x.ofLp)‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (isometry_norm_sq hU x)

/-- Continuous linear map `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m` induced by `A`. -/
noncomputable def cmatCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

@[simp]
lemma cmatCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    cmatCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

lemma cmatCLM_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖cmatCLM A‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  rfl

lemma re_star_dotProduct_mulVec_eq_inner {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re = (⟪x, cmatCLM A x⟫_ℂ).re := by
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma l2_opNorm_le_iff_re_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : EuclideanSpace ℂ n,
      (star x.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ x.ofLp)).re ≤ c ^ 2 * ‖x‖ ^ 2 := by
  rw [← cmatCLM_norm]
  constructor
  · intro hA x
    rw [← norm_sq_toLp_mulVec]
    have h1 : ‖cmatCLM A x‖ ≤ c * ‖x‖ :=
      ((cmatCLM A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using h2
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    have hsq : ‖cmatCLM A x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
      rw [mul_pow, cmatCLM_apply, norm_sq_toLp_mulVec]
      exact h x
    exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg x))

end ComplexL2Helpers

section HermitianCourantFischer

/-- Orthonormal spectral basis indexed by `Fin (Fintype.card n)` matching `hA.eigenvalues₀`
in nonincreasing order for a complex Hermitian matrix `A`. -/
noncomputable def eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

lemma mulVec_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ (eigBasis₀ hA j).ofLp = (hA.eigenvalues₀ j : ℂ) • (eigBasis₀ hA j).ofLp := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace j
  have h1 := congrArg WithLp.ofLp h
  simpa only [eigBasis₀, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply,
    RCLike.ofReal_eq_complex_ofReal, WithLp.ofLp_smul] using h1

/-- Spectral quadratic-form expansion for complex Hermitian matrices in `eigBasis₀`. -/
lemma re_star_dotProduct_mulVec_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : EuclideanSpace ℂ n) :
    (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re =
      ∑ j : Fin (Fintype.card n), hA.eigenvalues₀ j * ‖⟪eigBasis₀ hA j, x⟫_ℂ‖ ^ 2 := by
  set b := eigBasis₀ hA
  have hx : x = ∑ j, ⟪b j, x⟫_ℂ • b j := (b.sum_repr' x).symm
  have hAx : cmatCLM A x = ∑ j, (⟪b j, x⟫_ℂ * (hA.eigenvalues₀ j : ℂ)) • b j := by
    ext i
    have hxof : x.ofLp = ∑ j, ⟪b j, x⟫_ℂ • (b j).ofLp := by
      simpa using congrArg WithLp.ofLp hx
    simp only [cmatCLM_apply]
    change (A *ᵥ x.ofLp) i = (∑ j, (⟪b j, x⟫_ℂ * (hA.eigenvalues₀ j : ℂ)) • b j).ofLp i
    rw [hxof, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, mulVec_eigBasis₀]
    simp [b, mul_assoc]
  rw [re_star_dotProduct_mulVec_eq_inner, hAx, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  have hconj : ⟪x, b j⟫_ℂ = starRingEnd ℂ ⟪b j, x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj]
  have hmul : (⟪b j, x⟫_ℂ * (hA.eigenvalues₀ j : ℂ)) * starRingEnd ℂ ⟪b j, x⟫_ℂ =
      ((hA.eigenvalues₀ j * ‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    calc (⟪b j, x⟫_ℂ * (hA.eigenvalues₀ j : ℂ)) * starRingEnd ℂ ⟪b j, x⟫_ℂ
        = (hA.eigenvalues₀ j : ℂ) * (⟪b j, x⟫_ℂ * starRingEnd ℂ ⟪b j, x⟫_ℂ) := by ring
      _ = (hA.eigenvalues₀ j : ℂ) * ((‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', Complex.ofReal_pow]
      _ = ((hA.eigenvalues₀ j * ‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  rw [hmul, Complex.ofReal_re]

lemma norm_sq_eigBasis₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ∑ j : Fin (Fintype.card n), ‖⟪eigBasis₀ hA j, x⟫_ℂ‖ ^ 2 := by
  exact ((eigBasis₀ hA).sum_sq_norm_inner_right x).symm

/-- Top subspace `span {b j | j ≤ p}` of dimension `p + 1` where `Re(xᴴ A x) ≥ λ_p ‖x‖²`. -/
lemma exists_topSubspace_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ n),
      Module.finrank ℂ V = p.1 + 1 ∧
      ∀ x ∈ V, hA.eigenvalues₀ p * ‖x‖ ^ 2 ≤ (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re := by
  set b := eigBasis₀ hA
  set s : Finset (Fin (Fintype.card n)) := Finset.Iic p
  set V : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (s.image b : Set (EuclideanSpace ℂ n))
  have hfinrank : Module.finrank ℂ V = p.1 + 1 := by
    have hli : LinearIndependent ℂ (fun j : s => b j.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℂ (Set.range (fun j : s => b j.1)) = V := by
      congr 1; ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Iic]
  refine ⟨V, hfinrank, fun x hx => ?_⟩
  have hzero : ∀ j : Fin (Fintype.card n), ¬ j ≤ p → ⟪b j, x⟫_ℂ = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => ⟪b j, y⟫_ℂ = 0) ?_ (by simp)
      (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hx
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_le : i ≤ p := Finset.mem_Iic.mp hi
    have hne : j ≠ i := fun heq => hj (heq ▸ hi_le)
    rw [b.orthonormal.2 hne]
  rw [re_star_dotProduct_mulVec_eigBasis₀ hA x, norm_sq_eigBasis₀ hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hjp : j ≤ p
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hjp) (sq_nonneg _)
  · rw [hzero j hjp, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Bottom subspace `span {b j | p ≤ j}` of dimension `|n| - p` where `Re(xᴴ A x) ≤ λ_p ‖x‖²`. -/
lemma exists_botSubspace_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ n),
      Module.finrank ℂ W = Fintype.card n - p.1 ∧
      ∀ x ∈ W, (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re ≤ hA.eigenvalues₀ p * ‖x‖ ^ 2 := by
  set b := eigBasis₀ hA
  set s : Finset (Fin (Fintype.card n)) := Finset.Ici p
  set W : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (s.image b : Set (EuclideanSpace ℂ n))
  have hfinrank : Module.finrank ℂ W = Fintype.card n - p.1 := by
    have hli : LinearIndependent ℂ (fun j : s => b j.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℂ (Set.range (fun j : s => b j.1)) = W := by
      congr 1; ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Ici]
  refine ⟨W, hfinrank, fun x hx => ?_⟩
  have hzero : ∀ j : Fin (Fintype.card n), ¬ p ≤ j → ⟪b j, x⟫_ℂ = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => ⟪b j, y⟫_ℂ = 0) ?_ (by simp)
      (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hx
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_ge : p ≤ i := Finset.mem_Ici.mp hi
    have hne : j ≠ i := fun heq => hj (heq ▸ hi_ge)
    rw [b.orthonormal.2 hne]
  rw [re_star_dotProduct_mulVec_eigBasis₀ hA x, norm_sq_eigBasis₀ hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hpj : p ≤ j
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hpj) (sq_nonneg _)
  · rw [hzero j hpj, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

lemma exists_unit_mem_inf {n : Type*} [Fintype n]
    {V W : Submodule ℂ (EuclideanSpace ℂ n)}
    (hdim : Fintype.card n < Module.finrank ℂ V + Module.finrank ℂ W) :
    ∃ x : EuclideanSpace ℂ n, x ∈ V ∧ x ∈ W ∧ ‖x‖ = 1 := by
  have htot : Module.finrank ℂ (V ⊔ W : Submodule ℂ (EuclideanSpace ℂ n)) ≤ Fintype.card n := by
    calc Module.finrank ℂ (V ⊔ W : Submodule ℂ (EuclideanSpace ℂ n))
        ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := Submodule.finrank_le _
      _ = Fintype.card n := finrank_euclideanSpace
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinf_pos : 0 < Module.finrank ℂ (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ n)) := by omega
  have hne : (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ n)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, V.smul_mem _ hy.1, W.smul_mem _ hy.2, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny),
    inv_mul_cancel₀ hny.ne']

/-- Courant–Fischer lower bound: a `(p+1)`-dimensional subspace with Rayleigh quotient `≥ c`
implies `c ≤ λ_p(A)`. -/
lemma le_eigenvalues₀_of_subspace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) {c : ℝ}
    {V : Submodule ℂ (EuclideanSpace ℂ n)} (hVdim : p.1 + 1 ≤ Module.finrank ℂ V)
    (hV : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re) :
    c ≤ hA.eigenvalues₀ p := by
  obtain ⟨W, hWdim, hW⟩ := exists_botSubspace_eigenvalues₀ hA p
  obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf (V := V) (W := W) (by omega)
  have h1 := hV x hxV
  have h2 := hW x hxW
  rw [hx1, one_pow, mul_one] at h1 h2
  linarith

/-- Courant–Fischer upper bound: a `(|n| - p)`-dimensional subspace with Rayleigh quotient `≤ c`
implies `λ_p(A) ≤ c`. -/
lemma eigenvalues₀_le_of_subspace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (p : Fin (Fintype.card n)) {c : ℝ}
    {W : Submodule ℂ (EuclideanSpace ℂ n)} (hWdim : Fintype.card n - p.1 ≤ Module.finrank ℂ W)
    (hW : ∀ x ∈ W, (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re ≤ c * ‖x‖ ^ 2) :
    hA.eigenvalues₀ p ≤ c := by
  obtain ⟨V, hVdim, hV⟩ := exists_topSubspace_eigenvalues₀ hA p
  obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf (V := V) (W := W) (by omega)
  have h1 := hV x hxV
  have h2 := hW x hxW
  rw [hx1, one_pow, mul_one] at h1 h2
  linarith

lemma isHermitian_conjTranspose_mul_mul {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (Q : Matrix (Fin m) (Fin k) ℂ) :
    (Qᴴ * A * Q).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    congrArg (fun M => Qᴴ * M * Q) hA

lemma isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

lemma posSemidef_eigenvalues₀_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (j : Fin (Fintype.card n)) :
    0 ≤ hA.1.eigenvalues₀ j := by
  have h0 := hA.re_dotProduct_nonneg (eigBasis₀ hA.1 j).ofLp
  rw [RCLike.re_to_complex, mulVec_eigBasis₀, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_ofReal_norm_sq, (eigBasis₀ hA.1).orthonormal.1 j,
    one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re] at h0
  exact h0

lemma posDef_eigenvalues₀_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (j : Fin (Fintype.card n)) :
    0 < hA.1.eigenvalues₀ j := by
  have hne : (eigBasis₀ hA.1 j).ofLp ≠ 0 := fun h0 =>
    (eigBasis₀ hA.1).orthonormal.ne_zero j (by ext q; exact congrFun h0 q)
  have h0 := hA.re_dotProduct_pos hne
  rw [RCLike.re_to_complex, mulVec_eigBasis₀, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_ofReal_norm_sq, (eigBasis₀ hA.1).orthonormal.1 j,
    one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re] at h0
  exact h0

/-- **Cauchy interlacing** for Hermitian compression `Qᴴ * A * Q` with `Qᴴ * Q = 1`. -/
lemma eigenvalues₀_conjTranspose_mul_le {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {Q : Matrix (Fin m) (Fin k) ℂ} (hQ : Qᴴ * Q = 1)
    (hkm : k ≤ m) (j : Fin k) :
    (isHermitian_conjTranspose_mul_mul hA Q).eigenvalues₀ (j.cast (Fintype.card_fin k).symm) ≤
      hA.eigenvalues₀ ⟨j.1, lt_of_lt_of_le j.2 (by simpa using hkm)⟩ := by
  set hQAQ := isHermitian_conjTranspose_mul_mul hA Q
  let j' : Fin (Fintype.card (Fin k)) := j.cast (Fintype.card_fin k).symm
  let jm : Fin (Fintype.card (Fin m)) := ⟨j.1, lt_of_lt_of_le j.2 (by simpa using hkm)⟩
  obtain ⟨V, hVdim, hV⟩ := exists_topSubspace_eigenvalues₀ hQAQ j'
  -- Map `V` into `ℂ^m` via the isometry `cmatCLM Q`
  let f : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := (cmatCLM Q).toLinearMap
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hdiff : f (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hnorm := isometry_norm hQ (u - v)
    change ‖f (u - v)‖ = ‖u - v‖ at hnorm
    rw [hdiff, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  have hdim_img : Module.finrank ℂ (V.map f) = j.1 + 1 := by
    rw [finrank_map_of_injective hf_inj V, hVdim]
    rfl
  refine le_eigenvalues₀_of_subspace hA jm (V := V.map f) (by show jm.1 + 1 ≤ _; rw [hdim_img]) fun y hy => ?_
  rcases Submodule.mem_map.mp hy with ⟨x, hxV, rfl⟩
  have hnorm_eq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := isometry_norm_sq hQ x
  have hquad : (star (f x).ofLp ⬝ᵥ (A *ᵥ (f x).ofLp)).re =
      (star x.ofLp ⬝ᵥ ((Qᴴ * A * Q) *ᵥ x.ofLp)).re := by
    congr 1
    change star (Q *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ (Q *ᵥ x.ofLp)) = _
    rw [star_mulVec_eq_vecMul_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hnorm_eq, hquad]
  exact hV x hxV

/-- **Weyl positive-semidefinite monotonicity**: if `B - A` is PSD, then `λ_p(A) ≤ λ_p(B)`. -/
lemma eigenvalues₀_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (p : Fin (Fintype.card n)) :
    hA.eigenvalues₀ p ≤ hB.eigenvalues₀ p := by
  obtain ⟨V, hVdim, hV⟩ := exists_topSubspace_eigenvalues₀ hA p
  refine le_eigenvalues₀_of_subspace hB p (V := V) (by omega) fun x hx => ?_
  have h1 := hV x hx
  have hpsd := hBA.re_dotProduct_nonneg x.ofLp
  simp only [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hpsd
  linarith

/-- Unitary similarity preserves sorted eigenvalues `eigenvalues₀`. -/
lemma eigenvalues₀_unitary_conj {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) :
    (isHermitian_conjTranspose_mul_mul hA U).eigenvalues₀ = hA.eigenvalues₀ := by
  set hUAU := isHermitian_conjTranspose_mul_mul hA U
  ext j
  let j' : Fin n := j.cast (Fintype.card_fin n)
  have h1 : hUAU.eigenvalues₀ j ≤ hA.eigenvalues₀ j := by
    have hci := eigenvalues₀_conjTranspose_mul_le hA hUL le_rfl j'
    have hcast : j'.cast (Fintype.card_fin n).symm = j := Fin.ext rfl
    have hmk : (⟨j'.1, lt_of_lt_of_le j'.2 (by simp)⟩ :
        Fin (Fintype.card (Fin n))) = j := Fin.ext rfl
    rwa [hcast, hmk] at hci
  have hback : U * (Uᴴ * A * U) * Uᴴ = A := by
    calc U * (Uᴴ * A * U) * Uᴴ
        = (U * Uᴴ) * A * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = A := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
  have h2 : hA.eigenvalues₀ j ≤ hUAU.eigenvalues₀ j := by
    have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hUR
    have hci := eigenvalues₀_conjTranspose_mul_le hUAU hU' le_rfl j'
    have hEq : (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = A := by simpa using hback
    have hcongr := congrFun (eigenvalues₀_congr (isHermitian_conjTranspose_mul_mul hUAU Uᴴ) hA hEq)
      (j'.cast (Fintype.card_fin n).symm)
    rw [hcongr] at hci
    have hcast : j'.cast (Fintype.card_fin n).symm = j := Fin.ext rfl
    have hmk : (⟨j'.1, lt_of_lt_of_le j'.2 (by simp)⟩ :
        Fin (Fintype.card (Fin n))) = j := Fin.ext rfl
    rwa [hcast, hmk] at hci
  exact le_antisymm h1 h2

/-- Determinant of a complex Hermitian matrix equals the product of its `eigenvalues₀`. -/
lemma det_eq_prod_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det = ∏ j : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ j : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ => rfl

lemma det_re_eq_prod_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det.re = ∏ j : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ j := by
  rw [det_eq_prod_eigenvalues₀ hA, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Two antitone tuples on `Fin n` with identical value multisets are equal. -/
private lemma eq_of_antitone_of_map_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) : a = b := by
  have hcard : ∀ c : ℝ,
      (Finset.univ.filter fun i : Fin n => c ≤ a i).card =
      (Finset.univ.filter fun i : Fin n => c ≤ b i).card := by
    intro c
    have hf := congrArg (fun m : Multiset ℝ => (m.filter (fun y => c ≤ y)).card) h
    simp only [Multiset.filter_map, Multiset.card_map] at hf
    rw [Finset.card_def, Finset.filter_val, Finset.card_def, Finset.filter_val]
    exact hf
  have hle : ∀ {u v : Fin n → ℝ}, Antitone u → Antitone v →
      (∀ c, (Finset.univ.filter fun i : Fin n => c ≤ u i).card =
            (Finset.univ.filter fun i : Fin n => c ≤ v i).card) →
      ∀ k : Fin n, u k ≤ v k := by
    intro u v hu hv hc k
    by_contra hlt
    push Not at hlt
    have hsub1 : Finset.Iic k ⊆ Finset.univ.filter (fun i : Fin n => u k ≤ u i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu (Finset.mem_Iic.mp hi)⟩
    have hsub2 : Finset.univ.filter (fun i : Fin n => u k ≤ v i) ⊆ Finset.Iio k := by
      intro i hi
      refine Finset.mem_Iio.mpr ?_
      by_contra hge
      have hvi : v i ≤ v k := hv (le_of_not_gt hge)
      have hui : u k ≤ v i := (Finset.mem_filter.mp hi).2
      linarith
    have h1 := Finset.card_le_card hsub1
    have h2 := Finset.card_le_card hsub2
    rw [Fin.card_Iic] at h1
    rw [Fin.card_Iio] at h2
    have heq := hc (u k)
    omega
  ext k
  exact le_antisymm (hle ha hb hcard k) (hle hb ha (fun c => (hcard c).symm) k)

/-- Sorted eigenvalues of a real diagonal matrix `diag(d)` equal `sortDesc d`. -/
lemma eigenvalues₀_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (fun j : Fin n => (isHermitian_diagonal_real d).eigenvalues₀ (j.cast (Fintype.card_fin n).symm)) =
      sortDesc d := by
  set hD := isHermitian_diagonal_real d
  have hanti : Antitone (fun j : Fin n => hD.eigenvalues₀ (j.cast (Fintype.card_fin n).symm)) :=
    fun i j hij => hD.eigenvalues₀_antitone hij
  have hroots1 : (Matrix.diagonal (fun i => (d i : ℂ))).charpoly.roots =
      Multiset.map (fun r : ℝ => (r : ℂ)) (Finset.univ.val.map d) := by
    rw [Matrix.charpoly_diagonal]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i : ℂ))).roots =
        (Finset.univ.val.map fun i : Fin n => (d i : ℂ)) := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hprod, Multiset.map_map]
    rfl
  have hroots2 := hD.roots_charpoly_eq_eigenvalues₀
  rw [hroots1] at hroots2
  have hms_eq : (Finset.univ.val.map d) =
      (Finset.univ.val.map fun j : Fin n => hD.eigenvalues₀ (j.cast (Fintype.card_fin n).symm)) := by
    apply Multiset.map_injective Complex.ofReal_injective
    have hre : Multiset.map (RCLike.ofReal ∘ hD.eigenvalues₀)
          (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val =
        Multiset.map (fun r : ℝ => (r : ℂ))
          (Multiset.map (fun j : Fin n => hD.eigenvalues₀ (j.cast (Fintype.card_fin n).symm))
            (Finset.univ : Finset (Fin n)).val) := by
      let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
      rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map, Multiset.map_map]
      rfl
    exact hroots2.trans hre
  have hms_sort : Finset.univ.val.map (sortDesc d) = Finset.univ.val.map d := by
    unfold sortDesc
    rw [← Multiset.map_map]
    congr 1
    have := Finset.map_univ_equiv (sortDescPerm d)
    simp
  exact eq_of_antitone_of_map_eq hanti (sortDesc_antitone d) (hms_eq.symm.trans hms_sort.symm)

/-- Positive-definite Hermitian square root and its inverse via spectral diagonalization. -/
lemma exists_posDef_sqrt_inv {k : ℕ} {G : Matrix (Fin k) (Fin k) ℂ} (hG : G.PosDef) :
    ∃ R Rinv : Matrix (Fin k) (Fin k) ℂ,
      R.IsHermitian ∧ Rinv.IsHermitian ∧
      R * R = G ∧ R * Rinv = 1 ∧ Rinv * R = 1 := by
  let U : Matrix (Fin k) (Fin k) ℂ := (hG.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  have hUL : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hUR : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.1.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal (fun i => (hG.1.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hG.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa [U, Function.comp_def] using h
  have hpos : ∀ i : Fin k, 0 < hG.1.eigenvalues i := fun i => hG.eigenvalues_pos i
  let Dsqrt : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ)
  let Dinv : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal fun i => ((Real.sqrt (hG.1.eigenvalues i))⁻¹ : ℂ)
  let R : Matrix (Fin k) (Fin k) ℂ := U * Dsqrt * Uᴴ
  let Rinv : Matrix (Fin k) (Fin k) ℂ := U * Dinv * Uᴴ
  have hDsqrt_H : Dsqrt.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [Dsqrt]
    · simp [Dsqrt, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDinv_H : Dinv.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [Dinv]
    · simp [Dinv, Matrix.conjTranspose_apply, h, Ne.symm h]
  refine ⟨R, Rinv, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [R, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun M => U * M * Uᴴ) hDsqrt_H
  · simpa [Rinv, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg (fun M => U * M * Uᴴ) hDinv_H
  · calc R * R = U * Dsqrt * ((Uᴴ * U) * Dsqrt) * Uᴴ := by simp [R, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᴴ := by rw [hUL, Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hG.1.eigenvalues i : ℂ)) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hpos i))]
      _ = G := hspec.symm
  · calc R * Rinv = U * Dsqrt * ((Uᴴ * U) * Dinv) * Uᴴ := by simp [R, Rinv, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dinv) * Uᴴ := by rw [hUL, Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin k) (Fin k) ℂ) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            rw [← Matrix.diagonal_one]
            congr 1; ext i
            exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i)).ne')
      _ = 1 := by rw [Matrix.mul_one, hUR]
  · calc Rinv * R = U * Dinv * ((Uᴴ * U) * Dsqrt) * Uᴴ := by simp [R, Rinv, Matrix.mul_assoc]
      _ = U * (Dinv * Dsqrt) * Uᴴ := by rw [hUL, Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin k) (Fin k) ℂ) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            rw [← Matrix.diagonal_one]
            congr 1; ext i
            exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i)).ne')
      _ = 1 := by rw [Matrix.mul_one, hUR]

end HermitianCourantFischer

section SingularValuesDef

/-- Sorted singular values `S(B) : Fin (min m n) → ℝ` of `B : Matrix (Fin m) (Fin n) ℂ`
in nonincreasing order, defined as `√(λ_k(Bᴴ B))`. -/
noncomputable def singVal {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) : ℝ :=
  Real.sqrt (max 0 ((Matrix.posSemidef_conjTranspose_mul_self B).1.eigenvalues₀
    ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩))

/-- Leading `t`-subtuple `S_t(B)` of the singular values of `B` for `t ≤ min m n`. -/
noncomputable def singValLead {m n t : ℕ} (ht : t ≤ min m n) (B : Matrix (Fin m) (Fin n) ℂ) :
    Fin t → ℝ :=
  fun k => singVal B ⟨k.1, lt_of_lt_of_le k.2 ht⟩

lemma singVal_nonneg {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    0 ≤ singVal B k :=
  Real.sqrt_nonneg _

lemma singVal_antitone {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    Antitone (singVal B) := fun _ _ hij =>
  Real.sqrt_le_sqrt (max_le_max_left 0
    ((Matrix.posSemidef_conjTranspose_mul_self B).1.eigenvalues₀_antitone hij))

lemma singValLead_nonneg {m n t : ℕ} (ht : t ≤ min m n) (B : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin t) : 0 ≤ singValLead ht B k :=
  singVal_nonneg B _

lemma singValLead_antitone {m n t : ℕ} (ht : t ≤ min m n) (B : Matrix (Fin m) (Fin n) ℂ) :
    Antitone (singValLead ht B) := fun _ _ hij =>
  singVal_antitone B hij

lemma singVal_sq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    (singVal B k) ^ 2 =
      (Matrix.posSemidef_conjTranspose_mul_self B).1.eigenvalues₀
        ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩ := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self B
  let kn : Fin (Fintype.card (Fin n)) := ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩
  have hev_nn : 0 ≤ hPSD.1.eigenvalues₀ kn := posSemidef_eigenvalues₀_nonneg hPSD kn
  rw [singVal, Real.sq_sqrt (le_max_left _ _), max_eq_right hev_nn]

/-- For any `B : Matrix (Fin m) (Fin n) ℂ`, `λ_k(Bᴴ B) = λ_k(B Bᴴ)` for all `k < min m n`. -/
lemma eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    (Matrix.posSemidef_conjTranspose_mul_self B).1.eigenvalues₀
      ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩ =
    (Matrix.posSemidef_self_mul_conjTranspose B).1.eigenvalues₀
      ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩ := by
  have hle : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (r : Fin (min p q)),
      (Matrix.posSemidef_conjTranspose_mul_self M).1.eigenvalues₀
        ⟨r.1, lt_of_lt_of_le r.2 (by simp)⟩ ≤
      (Matrix.posSemidef_self_mul_conjTranspose M).1.eigenvalues₀
        ⟨r.1, lt_of_lt_of_le r.2 (by simp)⟩ := by
    intro p q M r
    set h1 := Matrix.posSemidef_conjTranspose_mul_self M
    set h2 := Matrix.posSemidef_self_mul_conjTranspose M
    let rq : Fin (Fintype.card (Fin q)) := ⟨r.1, lt_of_lt_of_le r.2 (by simp)⟩
    let rp : Fin (Fintype.card (Fin p)) := ⟨r.1, lt_of_lt_of_le r.2 (by simp)⟩
    by_cases hpos : 0 < h1.1.eigenvalues₀ rq
    · obtain ⟨V, hVdim, hV⟩ := exists_topSubspace_eigenvalues₀ h1.1 rq
      let f : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p) := (cmatCLM M).toLinearMap
      -- `f` is injective on `V` since `‖M x‖² ≥ λ_r ‖x‖² > 0`
      have hker : V ⊓ LinearMap.ker f = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxV, hxK⟩
        have hfx : ‖f x‖ = 0 := by rw [hxK, norm_zero]
        have hv := hV x hxV
        rw [← norm_sq_toLp_mulVec] at hv
        change h1.1.eigenvalues₀ rq * ‖x‖ ^ 2 ≤ ‖f x‖ ^ 2 at hv
        rw [hfx, zero_pow two_ne_zero] at hv
        have hx0 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hv hpos
        have : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
        exact norm_eq_zero.mp this
      have hdim_img : Module.finrank ℂ (V.map f) = r.1 + 1 := by
        have h1' := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
        have hker' : LinearMap.ker (f.domRestrict V) = ⊥ := by
          rw [eq_bot_iff]
          intro ⟨x, hxV⟩ hxK
          have hx0 : x = 0 := by
            have : x ∈ (V ⊓ LinearMap.ker f : Submodule ℂ _) := ⟨hxV, hxK⟩
            rw [hker] at this
            exact this
          exact Subtype.ext hx0
        have hrange : LinearMap.range (f.domRestrict V) = V.map f := by
          ext y; simp [Submodule.mem_map]
        rw [hrange, hker', finrank_bot, add_zero] at h1'
        rw [h1', hVdim]
      refine le_eigenvalues₀_of_subspace h2.1 rp (V := V.map f) (by show rp.1 + 1 ≤ _; rw [hdim_img]) fun w hw => ?_
      rcases Submodule.mem_map.mp hw with ⟨v, hvV, rfl⟩
      by_cases hv0 : v = 0
      · subst hv0; simp [f]
      · have hnv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        have hv_lb : h1.1.eigenvalues₀ rq * ‖v‖ ^ 2 ≤ ‖f v‖ ^ 2 := by
          have := hV v hvV
          rwa [← norm_sq_toLp_mulVec] at this
        have hcs : ‖⟪v, cmatCLM (Mᴴ * M) v⟫_ℂ‖ ≤ ‖v‖ * ‖cmatCLM (Mᴴ * M) v‖ :=
          norm_inner_le_norm v (cmatCLM (Mᴴ * M) v)
        have hin_eq : (⟪v, cmatCLM (Mᴴ * M) v⟫_ℂ).re = ‖f v‖ ^ 2 := by
          rw [← re_star_dotProduct_mulVec_eq_inner, ← norm_sq_toLp_mulVec]; rfl
        have hre_le : ‖f v‖ ^ 2 ≤ ‖v‖ * ‖cmatCLM (Mᴴ * M) v‖ := by
          calc ‖f v‖ ^ 2 = (⟪v, cmatCLM (Mᴴ * M) v⟫_ℂ).re := hin_eq.symm
            _ ≤ ‖⟪v, cmatCLM (Mᴴ * M) v⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖v‖ * ‖cmatCLM (Mᴴ * M) v‖ := hcs
        have hsq : (‖f v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖cmatCLM (Mᴴ * M) v‖ ^ 2 := by
          have := pow_le_pow_left₀ (sq_nonneg _) hre_le 2
          simpa [mul_pow] using this
        have hrhs : (star (f v).ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ (f v).ofLp)).re = ‖cmatCLM (Mᴴ * M) v‖ ^ 2 := by
          have h2'' : star (M *ᵥ v.ofLp) ⬝ᵥ ((M * Mᴴ) *ᵥ (M *ᵥ v.ofLp)) =
              star ((Mᴴ * M) *ᵥ v.ofLp) ⬝ᵥ ((Mᴴ * M) *ᵥ v.ofLp) := by
            calc star (M *ᵥ v.ofLp) ⬝ᵥ ((M * Mᴴ) *ᵥ (M *ᵥ v.ofLp))
                = star (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ (M *ᵥ v.ofLp))) := by
                    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = (star (M *ᵥ v.ofLp) ᵥ* M) ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v.ofLp)) :=
                    Matrix.dotProduct_mulVec _ _ _
              _ = star (Mᴴ *ᵥ (M *ᵥ v.ofLp)) ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v.ofLp)) := by
                    have hstar : star (Mᴴ *ᵥ (M *ᵥ v.ofLp)) = star (M *ᵥ v.ofLp) ᵥ* M := by
                      rw [star_mulVec_eq_vecMul_conjTranspose, Matrix.conjTranspose_conjTranspose]
                    rw [hstar]
              _ = star ((Mᴴ * M) *ᵥ v.ofLp) ⬝ᵥ ((Mᴴ * M) *ᵥ v.ofLp) := by
                    rw [Matrix.mulVec_mulVec]
          rw [cmatCLM_apply, ← re_star_dotProduct_self (WithLp.toLp 2 ((Mᴴ * M) *ᵥ v.ofLp))]
          exact congrArg Complex.re h2''
        rw [hrhs]
        nlinarith [sq_nonneg ‖f v‖]
    · have hle0 : h1.1.eigenvalues₀ rq ≤ 0 := not_lt.mp hpos
      exact hle0.trans (posSemidef_eigenvalues₀_nonneg h2 rp)
  apply le_antisymm
  · exact hle B k
  · have h := hle Bᴴ (k.cast (min_comm m n))
    have hEq1 : (Bᴴ)ᴴ * Bᴴ = B * Bᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    have hEq2 : Bᴴ * (Bᴴ)ᴴ = Bᴴ * B := by rw [Matrix.conjTranspose_conjTranspose]
    have hc1 := congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_conjTranspose_mul_self Bᴴ).1
      (Matrix.posSemidef_self_mul_conjTranspose B).1 hEq1)
      ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩
    have hc2 := congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_self_mul_conjTranspose Bᴴ).1
      (Matrix.posSemidef_conjTranspose_mul_self B).1 hEq2)
      ⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩
    rw [← hc1, ← hc2]
    exact h

/-- `singVal Bᴴ` coincides with `singVal B`. -/
lemma singVal_conjTranspose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    singVal Bᴴ (k.cast (min_comm m n)) = singVal B k := by
  have h1 := singVal_sq Bᴴ (k.cast (min_comm m n))
  have h2 := singVal_sq B k
  have h3 := eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose B k
  have hsq : (singVal Bᴴ (k.cast (min_comm m n))) ^ 2 = (singVal B k) ^ 2 := by
    rw [h1, h2, h3]
    exact congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_conjTranspose_mul_self Bᴴ).1
      (Matrix.posSemidef_self_mul_conjTranspose B).1
      (by rw [Matrix.conjTranspose_conjTranspose])) _
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp hsq

/-- Right multiplication by an isometry `E` (`Eᴴ * E = 1`) does not increase singular values. -/
lemma singVal_mul_isometry_le {m p t : ℕ}
    (B : Matrix (Fin m) (Fin p) ℂ) {E : Matrix (Fin p) (Fin t) ℂ} (hE : Eᴴ * E = 1)
    (htp : t ≤ p) (k : Fin (min m t)) :
    singVal (B * E) k ≤ singVal B ⟨k.1, lt_of_lt_of_le k.2 (min_le_min_left m htp)⟩ := by
  have hsq : (singVal (B * E) k) ^ 2 ≤
      (singVal B ⟨k.1, lt_of_lt_of_le k.2 (min_le_min_left m htp)⟩) ^ 2 := by
    rw [singVal_sq, singVal_sq]
    have hEq : (B * E)ᴴ * (B * E) = Eᴴ * (Bᴴ * B) * E := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hkt : k.1 < t := lt_of_lt_of_le k.2 (min_le_right m t)
    have hci := eigenvalues₀_conjTranspose_mul_le
      (Matrix.posSemidef_conjTranspose_mul_self B).1 hE htp ⟨k.1, hkt⟩
    have hcg := congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_conjTranspose_mul_self (B * E)).1
      (isHermitian_conjTranspose_mul_mul (Matrix.posSemidef_conjTranspose_mul_self B).1 E) hEq)
      (⟨k.1, lt_of_lt_of_le k.2 (by simp)⟩)
    rw [hcg]
    exact hci
  exact le_of_sq_le_sq hsq (singVal_nonneg _ _)

/-- Left multiplication by an isometry `U` (`Uᴴ * U = 1`) preserves `U * B` singular values. -/
lemma singVal_isometry_mul_eq {m r n : ℕ} (hr : r ≤ m)
    {U : Matrix (Fin m) (Fin r) ℂ} (hU : Uᴴ * U = 1)
    (B : Matrix (Fin r) (Fin n) ℂ) (k : Fin (min r n)) :
    singVal (U * B) ⟨k.1, lt_of_lt_of_le k.2 (min_le_min_right n hr)⟩ = singVal B k := by
  have hEq : (U * B)ᴴ * (U * B) = Bᴴ * B := by
    calc (U * B)ᴴ * (U * B) = Bᴴ * (Uᴴ * U) * B := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hU, Matrix.mul_one]
  have hsq : (singVal (U * B) ⟨k.1, lt_of_lt_of_le k.2 (min_le_min_right n hr)⟩) ^ 2 =
      (singVal B k) ^ 2 := by
    rw [singVal_sq, singVal_sq]
    exact congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_conjTranspose_mul_self (U * B)).1
      (Matrix.posSemidef_conjTranspose_mul_self B).1 hEq) _
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp hsq

/-- Right multiplication by a unitary `Q` preserves all singular values. -/
lemma singVal_mul_unitary {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQL : Qᴴ * Q = 1) (hQR : Q * Qᴴ = 1)
    (k : Fin (min m n)) :
    singVal (B * Q) k = singVal B k := by
  have hEq : (B * Q)ᴴ * (B * Q) = Qᴴ * (Bᴴ * B) * Q := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsq : (singVal (B * Q) k) ^ 2 = (singVal B k) ^ 2 := by
    rw [singVal_sq, singVal_sq]
    have hu := eigenvalues₀_unitary_conj (Matrix.posSemidef_conjTranspose_mul_self B).1 hQL hQR
    have hcg := eigenvalues₀_congr (Matrix.posSemidef_conjTranspose_mul_self (B * Q)).1
      (isHermitian_conjTranspose_mul_mul (Matrix.posSemidef_conjTranspose_mul_self B).1 Q) hEq
    exact congrFun (hcg.trans hu) _
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp hsq

/-- Left multiplication by a unitary `U` preserves all singular values. -/
lemma singVal_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hUL : Uᴴ * U = 1) (B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    singVal (U * B) k = singVal B k :=
  singVal_isometry_mul_eq le_rfl hUL B k

/-- Singular values of a diagonal matrix `diag(d)` equal `sortDesc (fun i => ‖d i‖)`. -/
lemma singVal_diagonal {n : ℕ} (d : Fin n → ℂ) :
    (fun k : Fin n => singVal (Matrix.diagonal d) (k.cast (min_self n).symm)) =
      sortDesc (fun i => ‖d i‖) := by
  have hEq : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp [Complex.conj_mul', Complex.ofReal_pow]
  have hev := eigenvalues₀_diagonal_real (fun i => ‖d i‖ ^ 2)
  have hsort_sq : sortDesc (fun i => ‖d i‖ ^ 2) = fun i => (sortDesc (fun j => ‖d j‖) i) ^ 2 :=
    sortDesc_comp_monotoneOn (a := fun i => ‖d i‖) (f := fun x : ℝ => x ^ 2) (S := Set.Ici 0)
      (fun i => norm_nonneg (d i)) (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2)
  ext k
  have hsq : (singVal (Matrix.diagonal d) (k.cast (min_self n).symm)) ^ 2 =
      (sortDesc (fun i => ‖d i‖) k) ^ 2 := by
    rw [singVal_sq]
    have hidx : (⟨(k.cast (min_self n).symm).1,
        lt_of_lt_of_le (k.cast (min_self n).symm).2 (by simp)⟩ : Fin (Fintype.card (Fin n))) =
        k.cast (Fintype.card_fin n).symm := Fin.ext rfl
    rw [hidx]
    have hcg := congrFun (eigenvalues₀_congr
      (Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal d)).1
      (isHermitian_diagonal_real (fun i => ‖d i‖ ^ 2)) hEq)
      (k.cast (Fintype.card_fin n).symm)
    have hk := congrFun hev k
    rw [hsort_sq] at hk
    exact hcg.trans hk
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (sortDesc_nonneg (fun i => norm_nonneg _) k)).mp hsq

/-- Top singular value `σ_0(B)` equals the Euclidean `ℓ²` operator norm `‖B‖`. -/
lemma singVal_zero_eq_l2_opNorm {m n : ℕ} (hmn : 0 < min m n)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    singVal B ⟨0, hmn⟩ = ‖B‖ := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self B
  have hn0 : 0 < n := lt_of_lt_of_le hmn (min_le_right m n)
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn0⟩
  apply le_antisymm
  · have hsq : (singVal B ⟨0, hmn⟩) ^ 2 ≤ ‖B‖ ^ 2 := by
      rw [singVal_sq]
      set u := eigBasis₀ hPSD.1 k0
      have h1 : (star u.ofLp ⬝ᵥ ((Bᴴ * B) *ᵥ u.ofLp)).re = hPSD.1.eigenvalues₀ k0 := by
        rw [mulVec_eigBasis₀, dotProduct_smul, smul_eq_mul,
          star_dotProduct_self_eq_ofReal_norm_sq, (eigBasis₀ hPSD.1).orthonormal.1 k0,
          one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
      have h2 := (l2_opNorm_le_iff_re_dotProduct (norm_nonneg B)).mp le_rfl u
      rw [h1, (eigBasis₀ hPSD.1).orthonormal.1 k0, one_pow, mul_one] at h2
      exact h2
    exact le_of_sq_le_sq hsq (norm_nonneg B)
  · rw [l2_opNorm_le_iff_re_dotProduct (singVal_nonneg B ⟨0, hmn⟩), singVal_sq]
    intro x
    rw [re_star_dotProduct_mulVec_eigBasis₀ hPSD.1 x, norm_sq_eigBasis₀ hPSD.1 x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (hPSD.1.eigenvalues₀_antitone (Nat.zero_le j.1)) (sq_nonneg _)

/-- For an invertible square matrix `G : Matrix (Fin s) (Fin s) ℂ`,
`σ_k(G⁻¹) = (σ_{s - 1 - k}(G))⁻¹`. -/
lemma singVal_inv_rev {s : ℕ} {G Ginv : Matrix (Fin s) (Fin s) ℂ}
    (hL : Ginv * G = 1) (hR : G * Ginv = 1) (k : Fin s) :
    singVal Ginv (k.cast (min_self s).symm) = (singVal G ((Fin.rev k).cast (min_self s).symm))⁻¹ := by
  set hG := (Matrix.posSemidef_conjTranspose_mul_self G).1
  set hGi := (Matrix.posSemidef_self_mul_conjTranspose Ginv).1
  -- `Ginv * Ginvᴴ = (Gᴴ * G)⁻¹`, so diagonalizing `Gᴴ * G = U diag(σ²) Uᴴ` diagonalizes
  -- `Ginv * Ginvᴴ = U diag(σ⁻²) Uᴴ`!
  let U : Matrix (Fin s) (Fin s) ℂ := (hG.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ)
  have hUL : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hUR : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hspec : Gᴴ * G = U * Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa [U, Function.comp_def] using h
  have hpos : ∀ i : Fin s, 0 < hG.eigenvalues i := by
    intro i
    have hnn : 0 ≤ hG.eigenvalues i :=
      (Matrix.posSemidef_conjTranspose_mul_self G).eigenvalues_nonneg i
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hvec : (Gᴴ * G) *ᵥ (hG.eigenvectorBasis i : Fin s → ℂ) = 0 := by
      rw [hG.mulVec_eigenvectorBasis, ← h0]
      simp
    have hmul : Ginv *ᵥ (Ginvᴴ *ᵥ ((Gᴴ * G) *ᵥ (hG.eigenvectorBasis i : Fin s → ℂ))) = 0 := by
      rw [hvec, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hcancel : Ginv * (Ginvᴴ * (Gᴴ * G)) = 1 := by
      have hGinvH : Ginvᴴ * Gᴴ = 1 := by
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hR
      calc Ginv * (Ginvᴴ * (Gᴴ * G))
          = Ginv * ((Ginvᴴ * Gᴴ) * G) := by simp [Matrix.mul_assoc]
        _ = Ginv * G := by rw [hGinvH, Matrix.one_mul]
        _ = 1 := hL
    have hne : (hG.eigenvectorBasis i : EuclideanSpace ℂ (Fin s)) ≠ 0 :=
      (hG.eigenvectorBasis.orthonormal.ne_zero i)
    have : (hG.eigenvectorBasis i : Fin s → ℂ) = 0 := by
      simpa [Matrix.mulVec_mulVec, hcancel] using hmul
    exact hne (by ext j; exact congrFun this j)
  have hGi_eq : Ginv * Ginvᴴ = U * Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) * Uᴴ := by
    have hprod : (Ginv * Ginvᴴ) * (Gᴴ * G) = 1 := by
      have hGinvH : Ginvᴴ * Gᴴ = 1 := by
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hR
      calc (Ginv * Ginvᴴ) * (Gᴴ * G)
          = Ginv * (Ginvᴴ * Gᴴ) * G := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hGinvH, Matrix.mul_one, hL]
    let M := U * Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) * Uᴴ
    have hMprod : (Gᴴ * G) * M = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ))) * Uᴴ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Uᴴ U, hUL, Matrix.one_mul]
        _ = U * 1 * Uᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
              congr 1; ext i
              exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos i).ne')
        _ = 1 := by rw [Matrix.mul_one, hUR]
    calc Ginv * Ginvᴴ = (Ginv * Ginvᴴ) * ((Gᴴ * G) * M) := by rw [hMprod, Matrix.mul_one]
      _ = ((Ginv * Ginvᴴ) * (Gᴴ * G)) * M := by simp [Matrix.mul_assoc]
      _ = M := by rw [hprod, Matrix.one_mul]
  -- Now compare `eigenvalues₀` of `Ginv * Ginvᴴ` and `diag((hG.eigenvalues i)⁻¹)`
  have hU_conj : Uᴴ * (Ginv * Ginvᴴ) * U = Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) := by
    rw [hGi_eq]
    calc Uᴴ * (U * Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) * (Uᴴ * U) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => ((hG.eigenvalues i)⁻¹ : ℂ)) := by
            rw [hUL, Matrix.one_mul, Matrix.mul_one]
  have hev_unit := eigenvalues₀_unitary_conj hGi hUL hUR
  have hev_diag := eigenvalues₀_diagonal_real (fun i => (hG.eigenvalues i)⁻¹)
  -- `sortDesc ((hG.eigenvalues i)⁻¹) k = (hG.eigenvalues₀ (Fin.rev k))⁻¹`
  have hsort_inv : sortDesc (fun i : Fin s => (hG.eigenvalues i)⁻¹) k =
      (hG.eigenvalues₀ ((Fin.rev k).cast (Fintype.card_fin s).symm))⁻¹ := by
    let e : Fin s ≃ Fin s :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin s)))).symm.trans
        (finCongr (Fintype.card_fin s))
    have hcomp : (fun i : Fin s => (hG.eigenvalues i)⁻¹) =
        (fun j : Fin s => (hG.eigenvalues₀ ((Fin.rev j).cast (Fintype.card_fin s).symm))⁻¹) ∘
          (e.trans Fin.revPerm) := by
      ext i
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hanti : Antitone (fun j : Fin s => (hG.eigenvalues₀ ((Fin.rev j).cast (Fintype.card_fin s).symm))⁻¹) := by
      intro i j hij
      have hrev : (Fin.rev j).cast (Fintype.card_fin s).symm ≤ (Fin.rev i).cast (Fintype.card_fin s).symm :=
        Fin.rev_le_rev.mpr hij
      have hle := hG.eigenvalues₀_antitone hrev
      have hpos_j : 0 < hG.eigenvalues₀ ((Fin.rev i).cast (Fintype.card_fin s).symm) := by
        simpa [Matrix.IsHermitian.eigenvalues] using
          hpos ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin s))))
            ((Fin.rev i).cast (Fintype.card_fin s).symm))
      exact inv_anti₀ hpos_j hle
    rw [hcomp, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hanti]
  have hU_conj' : Uᴴ * (Ginv * Ginvᴴ) * U =
      Matrix.diagonal (fun i => (((hG.eigenvalues i)⁻¹ : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_inv] using hU_conj
  have hsq : (singVal Ginv (k.cast (min_self s).symm)) ^ 2 =
      ((singVal G ((Fin.rev k).cast (min_self s).symm))⁻¹) ^ 2 := by
    rw [singVal_sq, eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose, inv_pow, singVal_sq]
    have h1 := congrFun hev_unit (k.cast (Fintype.card_fin s).symm)
    have h2 := congrFun hev_diag k
    rw [hsort_inv] at h2
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul hGi U)
      (isHermitian_diagonal_real (fun i => (hG.eigenvalues i)⁻¹)) hU_conj')
      (k.cast (Fintype.card_fin s).symm)
    have h3 : hGi.eigenvalues₀ (k.cast (Fintype.card_fin s).symm) =
        (hG.eigenvalues₀ ((Fin.rev k).cast (Fintype.card_fin s).symm))⁻¹ :=
      h1.symm.trans (hcg.trans h2)
    exact h3
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (inv_nonneg.mpr (singVal_nonneg _ _))).mp hsq

end SingularValuesDef

section FlagIntersectionAndGelfandNaimark

/-- **Flag Intersection Lemma** (Horn–Johnson Lemma 3.3.3 / Bhatia Lemma III.4.2):
Given a nondecreasing flag `U_0 ≤ ... ≤ U_{k-1}` and a nonincreasing flag `W_0 ≥ ... ≥ W_{k-1}`
in a finite-dimensional complex vector space `E` of dimension `n`, together with strictly
increasing integers `0 ≤ idx 0 < ... < idx (k-1) < n` such that
`idx j + 1 ≤ finrank (U j)` and `n - idx j ≤ finrank (W j)` for all `j : Fin k`,
there exists a `k`-dimensional subspace `S ≤ E` satisfying
`j + 1 ≤ finrank (S ⊓ U j)` and `k - j ≤ finrank (S ⊓ W j)` for every `j : Fin k`. -/
lemma exists_subspace_flag_inter :
    ∀ {k n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (_hdimE : Module.finrank ℂ E = n)
      (idx : Fin k → ℕ) (_hidx_mono : StrictMono idx) (_hidx_lt : ∀ j, idx j < n)
      (U W : Fin k → Submodule ℂ E)
      (_hU_mono : Monotone U) (_hW_anti : Antitone W)
      (_hU_dim : ∀ j, idx j + 1 ≤ Module.finrank ℂ (U j))
      (_hW_dim : ∀ j, n - idx j ≤ Module.finrank ℂ (W j)),
      ∃ S : Submodule ℂ E,
        Module.finrank ℂ S = k ∧
        (∀ j : Fin k, j.1 + 1 ≤ Module.finrank ℂ (S ⊓ U j : Submodule ℂ E)) ∧
        (∀ j : Fin k, k - j.1 ≤ Module.finrank ℂ (S ⊓ W j : Submodule ℂ E))
  | 0, _, E, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨⊥, finrank_bot ℂ E, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | k + 1, n, E, _, _, _, hdimE, idx, hidx_mono, hidx_lt, U, W, hU_mono, hW_anti, hU_dim, hW_dim => by
      -- Since `U (last k) ⊓ W (last k)` has dimension ≥ 1, there is a smallest `m` with `U m ⊓ W (last k) ≠ ⊥`.
      have hlast_ne : (U (Fin.last k) ⊓ W (Fin.last k) : Submodule ℂ E) ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (U (Fin.last k)) (W (Fin.last k))
        have hsup : Module.finrank ℂ (U (Fin.last k) ⊔ W (Fin.last k) : Submodule ℂ E) ≤ n := by
          rw [← hdimE]; exact Submodule.finrank_le _
        have h1 := hU_dim (Fin.last k)
        have h2 := hW_dim (Fin.last k)
        have h3 := hidx_lt (Fin.last k)
        rw [hbot, finrank_bot, add_zero] at hsum
        omega
      let P : ℕ → Prop := fun m => ∃ hm : m < k + 1, (U ⟨m, hm⟩ ⊓ W (Fin.last k) : Submodule ℂ E) ≠ ⊥
      have hP_ex : ∃ m, P m := ⟨k, Nat.lt_succ_self k, hlast_ne⟩
      classical
      let m : ℕ := Nat.find hP_ex
      have hm_spec : P m := Nat.find_spec hP_ex
      rcases hm_spec with ⟨hm_lt, hm_ne⟩
      have hm_min : ∀ j : Fin (k + 1), j.1 < m → (U j ⊓ W (Fin.last k) : Submodule ℂ E) = ⊥ := by
        intro j hjm
        by_contra hne
        exact Nat.find_min hP_ex hjm ⟨j.2, hne⟩
      obtain ⟨x, hxUW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
      let L : Submodule ℂ E := Submodule.span ℂ ({x} : Set E)
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hx0
      have hx_mem_L : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
      -- Quotient `E / L` has dimension `n - 1`
      let Q := E ⧸ L
      let π : E →ₗ[ℂ] Q := L.mkQ
      have hdimQ : Module.finrank ℂ Q = n - 1 := by
        have hq : Module.finrank ℂ Q + Module.finrank ℂ L = Module.finrank ℂ E :=
          Submodule.finrank_quotient_add_finrank L
        rw [hL_dim, hdimE] at hq
        have hn1 : 1 ≤ n := by have := hidx_lt (Fin.last k); omega
        omega
      -- Helper: `finrank (M.map π) = finrank M - 1` if `x ∈ M`, else `finrank M`
      have hdim_map_of_mem : ∀ M : Submodule ℂ E, x ∈ M →
          Module.finrank ℂ (M.map π) = Module.finrank ℂ M - 1 := by
        intro M hxM
        have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict M)
        have hker : Module.finrank ℂ (LinearMap.ker (π.domRestrict M)) = 1 := by
          have hker_eq : (LinearMap.ker (π.domRestrict M)).map M.subtype = L := by
            ext v
            simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
              Submodule.coe_subtype, π]
            constructor
            · rintro ⟨⟨u, _⟩, huL, rfl⟩
              exact (Submodule.Quotient.mk_eq_zero L).mp huL
            · intro hvL
              have hvM : v ∈ M := by
                rcases Submodule.mem_span_singleton.mp hvL with ⟨c, rfl⟩
                exact M.smul_mem c hxM
              exact ⟨⟨v, hvM⟩, (Submodule.Quotient.mk_eq_zero L).mpr hvL, rfl⟩
          calc Module.finrank ℂ (LinearMap.ker (π.domRestrict M))
              = Module.finrank ℂ ((LinearMap.ker (π.domRestrict M)).map M.subtype) :=
                  (Submodule.finrank_map_subtype_eq M _).symm
            _ = Module.finrank ℂ L := congrArg (fun N : Submodule ℂ E => Module.finrank ℂ N) hker_eq
            _ = 1 := hL_dim
        have hrange : LinearMap.range (π.domRestrict M) = M.map π := by
          ext y; simp [Submodule.mem_map]
        rw [hrange, hker] at h1
        have hM1 : 1 ≤ Module.finrank ℂ M := by
          rw [← hL_dim]
          exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxM))
        omega
      have hdim_map_of_not_mem : ∀ M : Submodule ℂ E, x ∉ M →
          Module.finrank ℂ (M.map π) = Module.finrank ℂ M := by
        intro M hxM
        have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict M)
        have hker : LinearMap.ker (π.domRestrict M) = ⊥ := by
          rw [eq_bot_iff]
          intro ⟨u, huM⟩ huK
          have huL : u ∈ L := (Submodule.Quotient.mk_eq_zero L).mp huK
          rcases Submodule.mem_span_singleton.mp huL with ⟨c, rfl⟩
          by_cases hc : c = 0
          · exact Subtype.ext (by simp [hc])
          · exfalso
            have : x ∈ M := by
              have := M.smul_mem c⁻¹ huM
              rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            exact hxM this
        have hrange : LinearMap.range (π.domRestrict M) = M.map π := by
          ext y; simp [Submodule.mem_map]
        rw [hrange, hker, finrank_bot, add_zero] at h1
        exact h1
      -- Build the reduced `(k)`-flag in `Q` by dropping `U m` and `W (last k)`
      let idx' : Fin k → ℕ := fun r =>
        if r.1 < m then idx r.castSucc else idx r.succ - 1
      let U' : Fin k → Submodule ℂ Q := fun r =>
        if r.1 < m then (U r.castSucc).map π else (U r.succ).map π
      let W' : Fin k → Submodule ℂ Q := fun r =>
        (W r.castSucc).map π
      have hidx'_mono : StrictMono idx' := by
        intro a b hab
        simp only [idx']
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · simp only [ha, hb, ↓reduceIte]; exact hidx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
        · simp only [ha, hb, ↓reduceIte]
          have h1 : idx a.castSucc < idx b.castSucc := hidx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
          have h2 : idx b.castSucc < idx b.succ := hidx_mono Fin.castSucc_lt_succ
          omega
        · exfalso; have : a.1 < b.1 := hab; omega
        · simp only [ha, hb, ↓reduceIte]
          have h1 : idx a.succ < idx b.succ := hidx_mono (Fin.succ_lt_succ_iff.mpr hab)
          have hpos : 0 < idx a.succ := by
            have := hidx_mono (Fin.castSucc_lt_succ (i := a))
            omega
          omega
      have hidx'_lt : ∀ r : Fin k, idx' r < n - 1 := by
        intro r
        simp only [idx']
        by_cases hr : r.1 < m
        · simp only [hr, ↓reduceIte]
          have h1 : idx r.castSucc < idx (Fin.last k) :=
            hidx_mono (Fin.castSucc_lt_last r)
          have h2 := hidx_lt (Fin.last k)
          omega
        · simp only [hr, ↓reduceIte]
          have h2 := hidx_lt r.succ
          have hpos : 0 < idx r.succ := by
            have := hidx_mono (Fin.castSucc_lt_succ (i := r))
            omega
          omega
      have hU'_mono : Monotone U' := by
        intro a b hab
        simp only [U']
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · simp only [ha, hb, ↓reduceIte]
          exact Submodule.map_mono (hU_mono (Fin.castSucc_le_castSucc_iff.mpr hab))
        · simp only [ha, hb, ↓reduceIte]
          exact Submodule.map_mono (hU_mono (le_trans (Fin.castSucc_le_castSucc_iff.mpr hab)
            (le_of_lt Fin.castSucc_lt_succ)))
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · simp only [ha, hb, ↓reduceIte]
          exact Submodule.map_mono (hU_mono (Fin.succ_le_succ_iff.mpr hab))
      have hW'_anti : Antitone W' := fun a b hab =>
        Submodule.map_mono (hW_anti (Fin.castSucc_le_castSucc_iff.mpr hab))
      have hU'_dim : ∀ r : Fin k, idx' r + 1 ≤ Module.finrank ℂ (U' r) := by
        intro r
        by_cases hr : r.1 < m
        · have hUeq : U' r = (U r.castSucc).map π := by simp only [U', hr, ↓reduceIte]
          have hieq : idx' r = idx r.castSucc := by simp only [idx', hr, ↓reduceIte]
          rw [hUeq, hieq]
          have hxnot : x ∉ U r.castSucc := by
            intro hxU
            have hmem : x ∈ (U r.castSucc ⊓ W (Fin.last k) : Submodule ℂ E) := ⟨hxU, hxUW.2⟩
            rw [hm_min r.castSucc hr] at hmem
            exact hx0 hmem
          rw [hdim_map_of_not_mem _ hxnot]
          exact hU_dim r.castSucc
        · have hUeq : U' r = (U r.succ).map π := by simp only [U', hr, ↓reduceIte]
          have hieq : idx' r = idx r.succ - 1 := by simp only [idx', hr, ↓reduceIte]
          rw [hUeq, hieq]
          have hxm : (⟨m, hm_lt⟩ : Fin (k + 1)) ≤ r.succ := by
            change m ≤ r.1 + 1; omega
          have hxU : x ∈ U r.succ := hU_mono hxm hxUW.1
          rw [hdim_map_of_mem _ hxU]
          have h1 := hU_dim r.succ
          have hpos : 0 < idx r.succ := by
            have := hidx_mono (Fin.castSucc_lt_succ (i := r))
            omega
          omega
      have hW'_dim : ∀ r : Fin k, (n - 1) - idx' r ≤ Module.finrank ℂ (W' r) := by
        intro r
        have hxW : x ∈ W r.castSucc := hW_anti (Fin.le_last r.castSucc) hxUW.2
        simp only [W']
        rw [hdim_map_of_mem _ hxW]
        have h1 := hW_dim r.castSucc
        simp only [idx']
        by_cases hr : r.1 < m
        · simp only [hr, ↓reduceIte]; omega
        · simp only [hr, ↓reduceIte]
          have hlt : idx r.castSucc < idx r.succ := hidx_mono Fin.castSucc_lt_succ
          omega
      -- Apply IH in `Q`
      obtain ⟨S', hS'_dim, hS'_U, hS'_W⟩ :=
        exists_subspace_flag_inter hdimQ idx' hidx'_mono hidx'_lt U' W' hU'_mono hW'_anti hU'_dim hW'_dim
      -- Pull back `S'` to `S = S'.comap π` (so `L ≤ S` and `dim S = k + 1`)
      let S : Submodule ℂ E := S'.comap π
      have hS_map : S.map π = S' := Submodule.map_comap_eq_self (by simp [π, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective L)])
      have hL_le_S : L ≤ S := by
        intro v hvL
        show π v ∈ S'
        have : π v = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hvL
        rw [this]; exact S'.zero_mem
      have hS_dim : Module.finrank ℂ S = k + 1 := by
        have h1 := hdim_map_of_mem S (hL_le_S hx_mem_L)
        rw [hS_map, hS'_dim] at h1
        have hS1 : 1 ≤ Module.finrank ℂ S := by rw [← hL_dim]; exact Submodule.finrank_mono hL_le_S
        omega
      -- Helper: `(S ⊓ M).map π = S' ⊓ M.map π` whenever `L ≤ S`!
      have hcomap_inter : ∀ M : Submodule ℂ E, (S ⊓ M).map π = S' ⊓ M.map π := by
        intro M
        ext q
        constructor
        · rintro ⟨v, ⟨hvS, hvM⟩, rfl⟩
          exact ⟨hvS, ⟨v, hvM, rfl⟩⟩
        · rintro ⟨hqS', ⟨v, hvM, rfl⟩⟩
          exact ⟨v, ⟨hqS', hvM⟩, rfl⟩
      refine ⟨S, hS_dim, ?_, ?_⟩
      · intro j
        by_cases hjm : j.1 < m
        · let r : Fin k := ⟨j.1, by omega⟩
          have hr : r.1 < m := hjm
          have hUr : U' r = (U j).map π := by
            simp only [U', hr, ↓reduceIte]
            congr 1
          have hle := hS'_U r
          rw [hUr, ← hcomap_inter (U j)] at hle
          have hnot : x ∉ (S ⊓ U j : Submodule ℂ E) := by
            intro hmem
            have h1 : x ∈ (U j ⊓ W (Fin.last k) : Submodule ℂ E) := ⟨hmem.2, hxUW.2⟩
            rw [hm_min j hjm] at h1
            exact hx0 h1
          rw [hdim_map_of_not_mem _ hnot] at hle
          exact hle
        · by_cases hjeq : j.1 = m
          · -- `x ∈ S ⊓ U j`; if `m = 0` then `finrank ≥ 1`, else `m > 0` and we add `x` to `S ⊓ U (m-1)`!
            have hxSU : x ∈ (S ⊓ U j : Submodule ℂ E) :=
              ⟨hL_le_S hx_mem_L, by
                have hEq : (⟨m, hm_lt⟩ : Fin (k + 1)) = j := Fin.ext hjeq.symm
                exact hEq ▸ hxUW.1⟩
            by_cases hm0 : m = 0
            · have hL_sub : L ≤ S ⊓ U j :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxSU)
              have h1 := Submodule.finrank_mono hL_sub
              rw [hL_dim] at h1
              omega
            · let r : Fin k := ⟨m - 1, by omega⟩
              have hrval : r.1 = m - 1 := rfl
              have hr : r.1 < m := by omega
              have hUr : U' r = (U r.castSucc).map π := by simp only [U', hr, ↓reduceIte]
              have hle := hS'_U r
              rw [hUr, ← hcomap_inter (U r.castSucc)] at hle
              have hmono_img : (S ⊓ U r.castSucc).map π ≤ (S ⊓ U j).map π :=
                Submodule.map_mono (inf_le_inf_left S (hU_mono (show r.castSucc ≤ j by change m - 1 ≤ j.1; omega)))
              have hdim_le := Submodule.finrank_mono hmono_img
              rw [hdim_map_of_mem _ hxSU] at hdim_le
              have h1 : 1 ≤ Module.finrank ℂ (S ⊓ U j : Submodule ℂ E) := by
                rw [← hL_dim]; exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxSU))
              omega
          · -- `m < j.1`, so `j = r.succ` with `r.1 ≥ m`, and `x ∈ S ⊓ U j`
            have hgt : m < j.1 := by omega
            let r : Fin k := ⟨j.1 - 1, by omega⟩
            have hrval : r.1 = j.1 - 1 := rfl
            have hnr : ¬ r.1 < m := by omega
            have hrsucc : r.succ = j := Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
            have hUr : U' r = (U j).map π := by simp only [U', hnr, ↓reduceIte, hrsucc]
            have hxSU : x ∈ (S ⊓ U j : Submodule ℂ E) :=
              ⟨hL_le_S hx_mem_L, hU_mono (show (⟨m, hm_lt⟩ : Fin (k + 1)) ≤ j by change m ≤ j.1; omega) hxUW.1⟩
            have hle := hS'_U r
            rw [hUr, ← hcomap_inter (U j), hdim_map_of_mem _ hxSU] at hle
            have h1 : 1 ≤ Module.finrank ℂ (S ⊓ U j : Submodule ℂ E) := by
              rw [← hL_dim]; exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxSU))
            change j.1 + 1 ≤ Module.finrank ℂ (S ⊓ U j : Submodule ℂ E)
            omega
      · intro j
        have hxSW : x ∈ (S ⊓ W j : Submodule ℂ E) :=
          ⟨hL_le_S hx_mem_L, hW_anti (Fin.le_last j) hxUW.2⟩
        by_cases hlast : j = Fin.last k
        · subst hlast
          have h1 : 1 ≤ Module.finrank ℂ (S ⊓ W (Fin.last k) : Submodule ℂ E) := by
            rw [← hL_dim]; exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxSW))
          change k + 1 - k ≤ Module.finrank ℂ (S ⊓ W (Fin.last k) : Submodule ℂ E)
          omega
        · have hjlt : j.1 < k := by
            have := j.2
            have : j.1 ≠ k := fun h => hlast (Fin.ext h)
            omega
          let r : Fin k := ⟨j.1, hjlt⟩
          have hrval : r.1 = j.1 := rfl
          have hWr : W' r = (W j).map π := by
            simp only [W']
            congr 1
          have hle := hS'_W r
          rw [hWr, ← hcomap_inter (W j), hdim_map_of_mem _ hxSW] at hle
          have h1 : 1 ≤ Module.finrank ℂ (S ⊓ W j : Submodule ℂ E) := by
            rw [← hL_dim]; exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxSW))
          change k + 1 - j.1 ≤ Module.finrank ℂ (S ⊓ W j : Submodule ℂ E)
          omega

/-- **Gel'fand–Naimark / Horn Multiplicative Singular-Value Inequality**:
For any `A : Matrix (Fin m) (Fin r) ℂ`, `B : Matrix (Fin r) (Fin n) ℂ`,
`t ≤ min m (min r n)`, and any strictly increasing `idx : Fin k → Fin t`,
`∏ j, σ_{idx j}(A B) ≤ (∏ j, σ_j(A)) * (∏ j, σ_{idx j}(B))`. -/
theorem prod_singVal_mul_le {m r n t k : ℕ}
    (htm : t ≤ m) (htr : t ≤ r) (htn : t ≤ n) (hkt : k ≤ t)
    (A : Matrix (Fin m) (Fin r) ℂ) (B : Matrix (Fin r) (Fin n) ℂ)
    (idx : Fin k → Fin t) (hidx : StrictMono idx) :
    ∏ j : Fin k, singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩ ≤
      (∏ j : Fin k, singVal A ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htm htr)⟩) *
      (∏ j : Fin k, singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩) := by
  -- Work with squared singular values via determinants on a Flag-Intersection subspace `S`
  have hsq :
      ∏ j : Fin k, (singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2 ≤
      (∏ j : Fin k, (singVal A ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htm htr)⟩) ^ 2) *
      (∏ j : Fin k, (singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩) ^ 2) := by
    set hAB := Matrix.posSemidef_conjTranspose_mul_self (A * B)
    set hB := Matrix.posSemidef_conjTranspose_mul_self B
    set hA := Matrix.posSemidef_conjTranspose_mul_self A
    -- Construct the monotone eigen-flag `U` for `(AB)ᴴ(AB)` and antitone eigen-flag `W` for `Bᴴ B`
    let bAB := eigBasis₀ hAB.1
    let bB := eigBasis₀ hB.1
    let U : Fin k → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun j =>
      Submodule.span ℂ ((Finset.Iic (⟨(idx j).1, by
        have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩ : Fin (Fintype.card (Fin n)))).image bAB :
        Set (EuclideanSpace ℂ (Fin n)))
    let W : Fin k → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun j =>
      Submodule.span ℂ ((Finset.Ici (⟨(idx j).1, by
        have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩ : Fin (Fintype.card (Fin n)))).image bB :
        Set (EuclideanSpace ℂ (Fin n)))
    have hU_mono : Monotone U := fun a b hab =>
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image
        (Finset.Iic_subset_Iic.mpr (show (idx a).1 ≤ (idx b).1 from hidx.monotone hab))))
    have hW_anti : Antitone W := fun a b hab =>
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image
        (Finset.Ici_subset_Ici.mpr (show (idx a).1 ≤ (idx b).1 from hidx.monotone hab))))
    have hU_dim : ∀ j : Fin k, (idx j).1 + 1 ≤ Module.finrank ℂ (U j) := by
      intro j
      let pj : Fin (Fintype.card (Fin n)) := ⟨(idx j).1, by have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩
      have hli : LinearIndependent ℂ (fun q : Finset.Iic pj => bAB q.1) :=
        bAB.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
      have hspan : Submodule.span ℂ (Set.range (fun q : Finset.Iic pj => bAB q.1)) = U j := by
        congr 1; ext x; simp [pj]
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Iic]
    have hW_dim : ∀ j : Fin k, n - (idx j).1 ≤ Module.finrank ℂ (W j) := by
      intro j
      let pj : Fin (Fintype.card (Fin n)) := ⟨(idx j).1, by have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩
      have hli : LinearIndependent ℂ (fun q : Finset.Ici pj => bB q.1) :=
        bB.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
      have hspan : Submodule.span ℂ (Set.range (fun q : Finset.Ici pj => bB q.1)) = W j := by
        congr 1; ext x; simp [pj]
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, Fin.card_Ici]
      simp [pj]
    obtain ⟨S, hS_dim, hS_U, hS_W⟩ :=
      exists_subspace_flag_inter (n := n) (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n))
        (fun j => (idx j).1) (fun a b hab => hidx hab) (fun j => lt_of_lt_of_le (idx j).2 htn)
        U W hU_mono hW_anti hU_dim hW_dim
    -- Take an orthonormal basis of `S` as an isometric matrix `V : Matrix (Fin n) (Fin k) ℂ`
    let bS : OrthonormalBasis (Fin k) ℂ S := stdOrthonormalBasis ℂ S |>.reindex (finCongr hS_dim)
    let V : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j => (bS j : EuclideanSpace ℂ (Fin n)).ofLp i
    have hV_iso : Vᴴ * V = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hin := orthonormal_iff_ite.mp bS.orthonormal a b
      have h1 : ⟪(bS a : EuclideanSpace ℂ (Fin n)), (bS b : EuclideanSpace ℂ (Fin n))⟫_ℂ =
          ∑ i : Fin n, Vᴴ a i * V i b := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Matrix.conjTranspose_apply, V, Matrix.of_apply, Pi.star_apply, mul_comm]
      rw [← h1]
      simpa using hin
    -- Coordinate map `Φ : ℂ^k ≃ₗᵢ S` given by `c ↦ V *ᵥ c`
    let fV : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := (cmatCLM V).toLinearMap
    have hfV_mem : ∀ c : EuclideanSpace ℂ (Fin k), fV c ∈ S := by
      intro c
      have hsum : fV c = ∑ j : Fin k, c.ofLp j • (bS j : EuclideanSpace ℂ (Fin n)) := by
        ext i
        simp [fV, cmatCLM_apply, Matrix.mulVec, dotProduct, V, mul_comm]
      rw [hsum]
      exact S.sum_mem fun j _ => S.smul_mem _ (bS j).2
    have hfV_surj : ∀ x ∈ S, ∃ c : EuclideanSpace ℂ (Fin k), fV c = x := by
      intro x hxS
      let c : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun j => ⟪bS j, ⟨x, hxS⟩⟫_ℂ
      refine ⟨c, ?_⟩
      have hsum : fV c = ∑ j : Fin k, c.ofLp j • (bS j : EuclideanSpace ℂ (Fin n)) := by
        ext i
        simp [fV, cmatCLM_apply, Matrix.mulVec, dotProduct, V, mul_comm]
      rw [hsum]
      have hrepr := bS.sum_repr' ⟨x, hxS⟩
      have := congrArg Subtype.val hrepr
      simpa [c] using this
    have hfV_inj : Function.Injective fV := by
      intro c₁ c₂ hEq
      have hdiff : fV (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hnorm := isometry_norm hV_iso (c₁ - c₂)
      change ‖fV (c₁ - c₂)‖ = ‖c₁ - c₂‖ at hnorm
      rw [hdiff, norm_zero] at hnorm
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
    -- Step 1: Lower-bound eigenvalues of `(ABV)ᴴ(ABV)` by `σ_{idx j}(AB)²`
    set GABV := (A * B * V)ᴴ * (A * B * V)
    have hGABV_psd : GABV.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (A * B * V)
    have hABV_eig : ∀ j : Fin k,
        (singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2 ≤
          hGABV_psd.1.eigenvalues₀ (j.cast (Fintype.card_fin k).symm) := by
      intro j
      rw [singVal_sq]
      let M : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := (S ⊓ U j).comap fV
      have hM_map : M.map fV = S ⊓ U j := by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, M]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hx
          obtain ⟨c, rfl⟩ := hfV_surj x hx.1
          exact ⟨c, hx, rfl⟩
      have hM_dim : j.1 + 1 ≤ Module.finrank ℂ M := by
        have h1 : Module.finrank ℂ (M.map fV) = Module.finrank ℂ M :=
          finrank_map_of_injective hfV_inj M
        rw [hM_map] at h1
        rw [← h1]
        exact hS_U j
      refine le_eigenvalues₀_of_subspace hGABV_psd.1 (j.cast (Fintype.card_fin k).symm)
        (V := M) (by simpa using hM_dim) fun c hcM => ?_
      have hxU : fV c ∈ U j := hcM.2
      -- On `U j`, `Re(xᴴ (AB)ᴴ(AB) x) ≥ λ_{idx j}((AB)ᴴ(AB)) ‖x‖²`
      let pj : Fin (Fintype.card (Fin n)) := ⟨(idx j).1, by have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩
      have hzero : ∀ q : Fin (Fintype.card (Fin n)), ¬ q ≤ pj → ⟪bAB q, fV c⟫_ℂ = 0 := by
        intro q hq
        refine Submodule.span_induction (p := fun y _ => ⟪bAB q, y⟫_ℂ = 0) ?_ (by simp)
          (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
          (fun a u _ hu => by rw [inner_smul_right, hu, mul_zero]) hxU
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have hne : q ≠ i := fun hEq => hq (hEq ▸ Finset.mem_Iic.mp hi)
        rw [bAB.orthonormal.2 hne]
      have hquad : (star c.ofLp ⬝ᵥ (GABV *ᵥ c.ofLp)).re =
          (star (fV c).ofLp ⬝ᵥ (((A * B)ᴴ * (A * B)) *ᵥ (fV c).ofLp)).re := by
        rw [← norm_sq_toLp_mulVec (A * B * V) c.ofLp, ← norm_sq_toLp_mulVec (A * B) (fV c).ofLp]
        simp [fV, Matrix.mulVec_mulVec]
      rw [hquad, re_star_dotProduct_mulVec_eigBasis₀ hAB.1 (fV c),
        ← isometry_norm_sq hV_iso c]
      change hAB.1.eigenvalues₀ pj * ‖fV c‖ ^ 2 ≤ _
      rw [norm_sq_eigBasis₀ hAB.1 (fV c), Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hqp : q ≤ pj
      · exact mul_le_mul_of_nonneg_right (hAB.1.eigenvalues₀_antitone hqp) (sq_nonneg _)
      · rw [hzero q hqp, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    -- Step 2: Upper-bound eigenvalues of `(BV)ᴴ(BV)` by `σ_{idx j}(B)²`
    set GBV := (B * V)ᴴ * (B * V)
    have hGBV_psd : GBV.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (B * V)
    have hBV_eig : ∀ j : Fin k,
        hGBV_psd.1.eigenvalues₀ (j.cast (Fintype.card_fin k).symm) ≤
          (singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩) ^ 2 := by
      intro j
      rw [singVal_sq]
      let M : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := (S ⊓ W j).comap fV
      have hM_map : M.map fV = S ⊓ W j := by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, M]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hx
          obtain ⟨c, rfl⟩ := hfV_surj x hx.1
          exact ⟨c, hx, rfl⟩
      have hM_dim : k - j.1 ≤ Module.finrank ℂ M := by
        have h1 : Module.finrank ℂ (M.map fV) = Module.finrank ℂ M :=
          finrank_map_of_injective hfV_inj M
        rw [hM_map] at h1
        rw [← h1]
        exact hS_W j
      refine eigenvalues₀_le_of_subspace hGBV_psd.1 (j.cast (Fintype.card_fin k).symm)
        (W := M) (by simpa using hM_dim) fun c hcM => ?_
      have hxW : fV c ∈ W j := hcM.2
      let pj : Fin (Fintype.card (Fin n)) := ⟨(idx j).1, by have := lt_of_lt_of_le (idx j).2 htn; simpa using this⟩
      have hzero : ∀ q : Fin (Fintype.card (Fin n)), ¬ pj ≤ q → ⟪bB q, fV c⟫_ℂ = 0 := by
        intro q hq
        refine Submodule.span_induction (p := fun y _ => ⟪bB q, y⟫_ℂ = 0) ?_ (by simp)
          (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
          (fun a u _ hu => by rw [inner_smul_right, hu, mul_zero]) hxW
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have hne : q ≠ i := fun hEq => hq (hEq ▸ Finset.mem_Ici.mp hi)
        rw [bB.orthonormal.2 hne]
      have hquad : (star c.ofLp ⬝ᵥ (GBV *ᵥ c.ofLp)).re =
          (star (fV c).ofLp ⬝ᵥ ((Bᴴ * B) *ᵥ (fV c).ofLp)).re := by
        rw [← norm_sq_toLp_mulVec (B * V) c.ofLp, ← norm_sq_toLp_mulVec B (fV c).ofLp]
        simp [fV, Matrix.mulVec_mulVec]
      rw [hquad, re_star_dotProduct_mulVec_eigBasis₀ hB.1 (fV c),
        ← isometry_norm_sq hV_iso c]
      change _ ≤ hB.1.eigenvalues₀ pj * ‖fV c‖ ^ 2
      rw [norm_sq_eigBasis₀ hB.1 (fV c), Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hpq : pj ≤ q
      · exact mul_le_mul_of_nonneg_right (hB.1.eigenvalues₀_antitone hpq) (sq_nonneg _)
      · rw [hzero q hpq, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    -- Step 3: Take determinants and polar-factor `B * V`
    have hdet_ABV_ge :
        ∏ j : Fin k, (singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2 ≤
          GABV.det.re := by
      rw [det_re_eq_prod_eigenvalues₀ hGABV_psd.1]
      rw [← Fintype.prod_equiv (finCongr (Fintype.card_fin k).symm) _ _ fun _ => rfl]
      exact Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => hABV_eig j
    have hdet_BV_le :
        GBV.det.re ≤
          ∏ j : Fin k, (singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩) ^ 2 := by
      rw [det_re_eq_prod_eigenvalues₀ hGBV_psd.1]
      rw [← Fintype.prod_equiv (finCongr (Fintype.card_fin k).symm) _ _ fun _ => rfl]
      refine Finset.prod_le_prod₀ (fun j _ => posSemidef_eigenvalues₀_nonneg hGBV_psd _) fun j _ => hBV_eig j
    -- Case split on whether `GBV` is positive definite or singular
    by_cases hpd : GBV.PosDef
    · obtain ⟨R, Rinv, hRH, hRinvH, hRR, hRRi, hRiR⟩ := exists_posDef_sqrt_inv hpd
      let Q : Matrix (Fin r) (Fin k) ℂ := (B * V) * Rinv
      have hQ_iso : Qᴴ * Q = 1 := by
        calc Qᴴ * Q = Rinvᴴ * ((B * V)ᴴ * (B * V)) * Rinv := by
                simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rinv * (R * R) * Rinv := by rw [hRinvH.eq]; change Rinv * GBV * Rinv = _; rw [← hRR]
          _ = (Rinv * R) * (R * Rinv) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hRiR, hRRi, Matrix.one_mul]
      have hfactor : A * B * V = (A * Q) * R := by
        calc A * B * V = A * B * V * (Rinv * R) := by rw [hRiR, Matrix.mul_one]
          _ = (A * Q) * R := by simp [Q, Matrix.mul_assoc]
      have hGABV_eq : GABV = Rᴴ * ((A * Q)ᴴ * (A * Q)) * R := by
        change (A * B * V)ᴴ * (A * B * V) = _
        rw [hfactor]
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hdet_mul : GABV.det.re = ((A * Q)ᴴ * (A * Q)).det.re * GBV.det.re := by
        have hdetC : GABV.det = ((A * Q)ᴴ * (A * Q)).det * GBV.det := by
          rw [hGABV_eq, Matrix.det_mul, Matrix.det_mul, ← hRR, Matrix.det_mul, hRH.eq]
          ring
        have hAQ_psd := Matrix.posSemidef_conjTranspose_mul_self (A * Q)
        have h1 : ((A * Q)ᴴ * (A * Q)).det = ((((A * Q)ᴴ * (A * Q)).det.re : ℝ) : ℂ) := by
          calc ((A * Q)ᴴ * (A * Q)).det
              = ∏ j, (hAQ_psd.1.eigenvalues₀ j : ℂ) := det_eq_prod_eigenvalues₀ hAQ_psd.1
            _ = ((∏ j, hAQ_psd.1.eigenvalues₀ j : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
            _ = ((((A * Q)ᴴ * (A * Q)).det.re : ℝ) : ℂ) := by rw [det_re_eq_prod_eigenvalues₀ hAQ_psd.1]
        have h2 : GBV.det = ((GBV.det.re : ℝ) : ℂ) := by
          calc GBV.det
              = ∏ j, (hGBV_psd.1.eigenvalues₀ j : ℂ) := det_eq_prod_eigenvalues₀ hGBV_psd.1
            _ = ((∏ j, hGBV_psd.1.eigenvalues₀ j : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
            _ = ((GBV.det.re : ℝ) : ℂ) := by rw [det_re_eq_prod_eigenvalues₀ hGBV_psd.1]
        rw [hdetC, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
      -- Cauchy interlacing on `(A * Q)ᴴ * (A * Q) = Qᴴ * (Aᴴ * A) * Q`
      have hAQ_psd := Matrix.posSemidef_conjTranspose_mul_self (A * Q)
      have hdet_AQ_le :
          ((A * Q)ᴴ * (A * Q)).det.re ≤
            ∏ j : Fin k, (singVal A ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htm htr)⟩) ^ 2 := by
        rw [det_re_eq_prod_eigenvalues₀ hAQ_psd.1]
        rw [← Fintype.prod_equiv (finCongr (Fintype.card_fin k).symm) _ _ fun _ => rfl]
        refine Finset.prod_le_prod₀ (fun j _ => posSemidef_eigenvalues₀_nonneg hAQ_psd _) fun j _ => ?_
        rw [singVal_sq]
        have hci := eigenvalues₀_conjTranspose_mul_le hA.1 hQ_iso (le_trans hkt htr) j
        have hEq : (A * Q)ᴴ * (A * Q) = Qᴴ * (Aᴴ * A) * Q := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have hcg := congrFun (eigenvalues₀_congr hAQ_psd.1
          (isHermitian_conjTranspose_mul_mul hA.1 Q) hEq) (j.cast (Fintype.card_fin k).symm)
        have hidx : (finCongr (Fintype.card_fin k).symm) j = j.cast (Fintype.card_fin k).symm := Fin.ext rfl
        rw [hidx, hcg]
        exact hci
      have hdet_AQ_nn : 0 ≤ ((A * Q)ᴴ * (A * Q)).det.re := by
        rw [det_re_eq_prod_eigenvalues₀ hAQ_psd.1]
        exact Finset.prod_nonneg fun j _ => posSemidef_eigenvalues₀_nonneg hAQ_psd j
      have hdet_BV_nn : 0 ≤ GBV.det.re := by
        rw [det_re_eq_prod_eigenvalues₀ hGBV_psd.1]
        exact Finset.prod_nonneg fun j _ => posSemidef_eigenvalues₀_nonneg hGBV_psd j
      calc ∏ j : Fin k, (singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2
          ≤ GABV.det.re := hdet_ABV_ge
        _ = ((A * Q)ᴴ * (A * Q)).det.re * GBV.det.re := hdet_mul
        _ ≤ (∏ j : Fin k, (singVal A ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htm htr)⟩) ^ 2) *
            (∏ j : Fin k, (singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩) ^ 2) :=
            mul_le_mul hdet_AQ_le hdet_BV_le hdet_BV_nn (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    · -- `GBV` is PSD but not PosDef ⇒ some eigenvalue is 0 ⇒ `∃ c ≠ 0, B * V * c = 0` ⇒ `GABV.det = 0`!
      have hzero_ev : ∃ i : Fin k, hGBV_psd.1.eigenvalues i = 0 := by
        rw [hGBV_psd.1.posDef_iff_eigenvalues_pos] at hpd
        push Not at hpd
        rcases hpd with ⟨i, hi⟩
        exact ⟨i, le_antisymm hi (hGBV_psd.eigenvalues_nonneg i)⟩
      rcases hzero_ev with ⟨i, hi0⟩
      set c := (hGBV_psd.1.eigenvectorBasis i : EuclideanSpace ℂ (Fin k))
      have hc_ne : c.ofLp ≠ 0 := fun h0 =>
        (hGBV_psd.1.eigenvectorBasis.orthonormal.ne_zero i) (by ext q; exact congrFun h0 q)
      have hGBVc : GBV *ᵥ c.ofLp = 0 := by
        have h := hGBV_psd.1.mulVec_eigenvectorBasis i
        rw [hi0] at h
        simpa [c] using h
      have hBVc : (B * V) *ᵥ c.ofLp = 0 := by
        have hnorm : ‖WithLp.toLp 2 ((B * V) *ᵥ c.ofLp)‖ ^ 2 = 0 := by
          rw [norm_sq_toLp_mulVec]
          change (star c.ofLp ⬝ᵥ (GBV *ᵥ c.ofLp)).re = 0
          rw [hGBVc, dotProduct_zero, Complex.zero_re]
        have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
        ext q; exact congrFun (congrArg WithLp.ofLp h0) q
      have hGABVc : GABV *ᵥ c.ofLp = 0 := by
        change ((A * B * V)ᴴ * (A * B * V)) *ᵥ c.ofLp = 0
        rw [← Matrix.mulVec_mulVec, Matrix.mul_assoc A B V,
          ← Matrix.mulVec_mulVec c.ofLp A (B * V),
          hBVc, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hdet0 : GABV.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c.ofLp, hc_ne, hGABVc⟩
      have hlhs0 : ∏ j : Fin k, (singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2 ≤ 0 := by
        simpa [hdet0] using hdet_ABV_ge
      exact hlhs0.trans (mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
        (Finset.prod_nonneg fun _ _ => sq_nonneg _))
  -- Take square roots of both sides
  have hsq' :
      (∏ j : Fin k, singVal (A * B) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩) ^ 2 ≤
      ((∏ j : Fin k, singVal A ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htm htr)⟩) *
       (∏ j : Fin k, singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htn)⟩)) ^ 2 := by
    simpa [mul_pow, Finset.prod_pow] using hsq
  exact le_of_sq_le_sq hsq' (mul_nonneg
    (Finset.prod_nonneg fun _ _ => singVal_nonneg _ _)
    (Finset.prod_nonneg fun _ _ => singVal_nonneg _ _))

/-- Right-factor symmetric form of Gel'fand–Naimark:
`∏ j, σ_{idx j}(B * C) ≤ (∏ j, σ_{idx j}(B)) * (∏ j, σ_j(C))`. -/
theorem prod_singVal_mul_le_right {m r n t k : ℕ}
    (htm : t ≤ m) (htr : t ≤ r) (htn : t ≤ n) (hkt : k ≤ t)
    (B : Matrix (Fin m) (Fin r) ℂ) (C : Matrix (Fin r) (Fin n) ℂ)
    (idx : Fin k → Fin t) (hidx : StrictMono idx) :
    ∏ j : Fin k, singVal (B * C) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩ ≤
      (∏ j : Fin k, singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htr)⟩) *
      (∏ j : Fin k, singVal C ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htr htn)⟩) := by
  have h := prod_singVal_mul_le htn htr htm hkt Cᴴ Bᴴ idx hidx
  have h1 : ∀ j : Fin k,
      singVal (Cᴴ * Bᴴ) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htn htm)⟩ =
        singVal (B * C) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩ := by
    intro j
    rw [← Matrix.conjTranspose_mul]
    exact singVal_conjTranspose (B * C) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htn)⟩
  have h2 : ∀ j : Fin k,
      singVal Cᴴ ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htn htr)⟩ =
        singVal C ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htr htn)⟩ :=
    fun j => singVal_conjTranspose C ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min htr htn)⟩
  have h3 : ∀ j : Fin k,
      singVal Bᴴ ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htr htm)⟩ =
        singVal B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htr)⟩ :=
    fun j => singVal_conjTranspose B ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min htm htr)⟩
  simpa only [h1, h2, h3, mul_comm] using h

/-- **3-Matrix Multiplicative Singular-Value Inequality** (Knyazev–Argentati 2010 Theorem 4.4):
For any `B₁ ∈ ℂ^{d₁×d₂}`, `B₂ ∈ ℂ^{d₂×d₃}`, `B₃ ∈ ℂ^{d₃×d₄}`, `t ≤ min(d₁, d₂, d₃, d₄)`,
and any strictly increasing `idx : Fin k → Fin t`,
`∏ j, σ_{idx j}(B₁ B₂ B₃) ≤ (∏ j, σ_j(B₁) * σ_j(B₃)) * (∏ j, σ_{idx j}(B₂))`. -/
theorem prod_singVal_mul_mul_le {d1 d2 d3 d4 t k : ℕ}
    (h1 : t ≤ d1) (h2 : t ≤ d2) (h3 : t ≤ d3) (h4 : t ≤ d4) (hkt : k ≤ t)
    (B1 : Matrix (Fin d1) (Fin d2) ℂ) (B2 : Matrix (Fin d2) (Fin d3) ℂ)
    (B3 : Matrix (Fin d3) (Fin d4) ℂ)
    (idx : Fin k → Fin t) (hidx : StrictMono idx) :
    ∏ j : Fin k, singVal (B1 * B2 * B3) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h1 h4)⟩ ≤
      (∏ j : Fin k,
        singVal B1 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h1 h2)⟩ *
        singVal B3 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h3 h4)⟩) *
      (∏ j : Fin k, singVal B2 ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h2 h3)⟩) := by
  have hstep1 := prod_singVal_mul_le h1 h2 h4 hkt B1 (B2 * B3) idx hidx
  have hstep2 := prod_singVal_mul_le_right h2 h3 h4 hkt B2 B3 idx hidx
  rw [← Matrix.mul_assoc] at hstep1
  calc ∏ j : Fin k, singVal (B1 * B2 * B3) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h1 h4)⟩
      ≤ (∏ j : Fin k, singVal B1 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h1 h2)⟩) *
        (∏ j : Fin k, singVal (B2 * B3) ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h2 h4)⟩) := hstep1
    _ ≤ (∏ j : Fin k, singVal B1 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h1 h2)⟩) *
        ((∏ j : Fin k, singVal B2 ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h2 h3)⟩) *
         (∏ j : Fin k, singVal B3 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h3 h4)⟩)) :=
        mul_le_mul_of_nonneg_left hstep2 (Finset.prod_nonneg fun _ _ => singVal_nonneg _ _)
    _ = (∏ j : Fin k,
          singVal B1 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h1 h2)⟩ *
          singVal B3 ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hkt) (le_min h3 h4)⟩) *
        (∏ j : Fin k, singVal B2 ⟨(idx j).1, lt_of_lt_of_le (idx j).2 (le_min h2 h3)⟩) := by
        rw [Finset.prod_mul_distrib]; ring

/-- **Lemma 2.2 (Part 1 — Product Majorization)** (`lm:major` of Zhou–Argentati–Knyazev–Neymeyr 2023):
For any `B₁ ∈ ℂ^{d₁×d₂}`, `B₂ ∈ ℂ^{d₂×d₃}`, `B₃ ∈ ℂ^{d₃×d₄}`, `t ≤ min(d₁, d₂, d₃, d₄)`, and `c : ℕ`,
`S_t^c(B₁ B₂ B₃) ≺_w S_t^c(B₁) S_t^c(B₂) S_t^c(B₃)`. -/
theorem lemma_2_2_product {d1 d2 d3 d4 t : ℕ}
    (h1 : t ≤ d1) (h2 : t ≤ d2) (h3 : t ≤ d3) (h4 : t ≤ d4)
    (B1 : Matrix (Fin d1) (Fin d2) ℂ) (B2 : Matrix (Fin d2) (Fin d3) ℂ)
    (B3 : Matrix (Fin d3) (Fin d4) ℂ) (c : ℕ) :
    (fun i : Fin t => (singValLead (le_min h1 h4) (B1 * B2 * B3) i) ^ c) ≺_w
      (fun i : Fin t =>
        (singValLead (le_min h1 h2) B1 i * singValLead (le_min h2 h3) B2 i *
          singValLead (le_min h3 h4) B3 i) ^ c) := by
  refine weakMajorizes_pow_of_weakLogMajorizes ?_ c
  have hantiL : Antitone (singValLead (le_min h1 h4) (B1 * B2 * B3)) := singValLead_antitone _ _
  have hantiR : Antitone (fun i : Fin t =>
      singValLead (le_min h1 h2) B1 i * singValLead (le_min h2 h3) B2 i *
        singValLead (le_min h3 h4) B3 i) :=
    antitone_mul_of_nonneg
      (antitone_mul_of_nonneg (singValLead_antitone _ _) (singValLead_antitone _ _)
        (singValLead_nonneg _ _) (singValLead_nonneg _ _))
      (singValLead_antitone _ _)
      (fun i => mul_nonneg (singValLead_nonneg _ _ i) (singValLead_nonneg _ _ i))
      (singValLead_nonneg _ _)
  refine ⟨singValLead_nonneg _ _,
    fun i => mul_nonneg (mul_nonneg (singValLead_nonneg _ _ i) (singValLead_nonneg _ _ i))
      (singValLead_nonneg _ _ i), fun k => ?_⟩
  rw [sortDesc_eq_self_of_antitone hantiL, sortDesc_eq_self_of_antitone hantiR]
  let idx : Fin (k.1 + 1) → Fin t := fun j => ⟨j.1, lt_of_lt_of_le j.2 k.2⟩
  have hidx : StrictMono idx := fun _ _ hab => hab
  have hprod := prod_singVal_mul_mul_le h1 h2 h3 h4 k.2 B1 B2 B3 idx hidx
  have hbij : ∀ g : Fin t → ℝ,
      ∏ i ∈ Finset.Iic k, g i = ∏ j : Fin (k.1 + 1), g (idx j) := by
    intro g
    refine Finset.prod_bij (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro j _; exact ⟨idx j, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.2)), Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hbij, hbij]
  calc ∏ j : Fin (k.1 + 1), singValLead (le_min h1 h4) (B1 * B2 * B3) (idx j)
      ≤ (∏ j : Fin (k.1 + 1),
          singValLead (le_min h1 h2) B1 (idx j) * singValLead (le_min h3 h4) B3 (idx j)) *
        (∏ j : Fin (k.1 + 1), singValLead (le_min h2 h3) B2 (idx j)) := by
          simpa [singValLead, idx] using hprod
    _ = ∏ j : Fin (k.1 + 1),
          singValLead (le_min h1 h2) B1 (idx j) * singValLead (le_min h2 h3) B2 (idx j) *
            singValLead (le_min h3 h4) B3 (idx j) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by ring

/-- **Lemma 2.2 (Part 2 — Quotient Majorization)** (`lm:major` of Zhou–Argentati–Knyazev–Neymeyr 2023):
When `S_t(B₂) > 0`, for every `c : ℕ`,
`S_t^c(B₁ B₂ B₃) / S_t^c(B₂) ≺_w S_t^c(B₁) S_t^c(B₃)`. -/
theorem lemma_2_2_quotient {d1 d2 d3 d4 t : ℕ}
    (h1 : t ≤ d1) (h2 : t ≤ d2) (h3 : t ≤ d3) (h4 : t ≤ d4)
    (B1 : Matrix (Fin d1) (Fin d2) ℂ) (B2 : Matrix (Fin d2) (Fin d3) ℂ)
    (B3 : Matrix (Fin d3) (Fin d4) ℂ)
    (hB2_pos : ∀ i : Fin t, 0 < singValLead (le_min h2 h3) B2 i) (c : ℕ) :
    (fun i : Fin t =>
      (singValLead (le_min h1 h4) (B1 * B2 * B3) i / singValLead (le_min h2 h3) B2 i) ^ c) ≺_w
      (fun i : Fin t =>
        (singValLead (le_min h1 h2) B1 i * singValLead (le_min h3 h4) B3 i) ^ c) := by
  refine weakMajorizes_pow_of_weakLogMajorizes ?_ c
  have ha0 : ∀ i : Fin t,
      0 ≤ singValLead (le_min h1 h4) (B1 * B2 * B3) i / singValLead (le_min h2 h3) B2 i :=
    fun i => div_nonneg (singValLead_nonneg _ _ i) (le_of_lt (hB2_pos i))
  have hb0 : ∀ i : Fin t,
      0 ≤ singValLead (le_min h1 h2) B1 i * singValLead (le_min h3 h4) B3 i :=
    fun i => mul_nonneg (singValLead_nonneg _ _ i) (singValLead_nonneg _ _ i)
  have hantiR : Antitone (fun i : Fin t =>
      singValLead (le_min h1 h2) B1 i * singValLead (le_min h3 h4) B3 i) :=
    antitone_mul_of_nonneg (singValLead_antitone _ _) (singValLead_antitone _ _)
      (singValLead_nonneg _ _) (singValLead_nonneg _ _)
  rw [weakLogMajorizes_iff_forall_subset ha0 hb0]
  intro s k hs
  rw [sortDesc_eq_self_of_antitone hantiR]
  -- Order-embed `Fin (k.1 + 1)` onto `s` via `Finset.orderEmbOfFin`
  let emb : Fin (k.1 + 1) ↪o Fin t := s.orderEmbOfFin hs
  have hprod := prod_singVal_mul_mul_le h1 h2 h3 h4 k.2 B1 B2 B3 emb emb.strictMono
  have hprod_s : ∀ g : Fin t → ℝ, ∏ i ∈ s, g i = ∏ j : Fin (k.1 + 1), g (emb j) := by
    intro g
    rw [← Finset.prod_image (f := g) (g := emb) (fun _ _ _ _ h => emb.injective h)]
    congr 1
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin])
  have hprod_k : ∀ g : Fin t → ℝ,
      ∏ i ∈ Finset.Iic k, g i = ∏ j : Fin (k.1 + 1), g ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ := by
    intro g
    refine Finset.prod_bij (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.2 k.2⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.2)), Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hprod_s, hprod_k, Finset.prod_div_distrib]
  have hden_pos : 0 < ∏ j : Fin (k.1 + 1), singValLead (le_min h2 h3) B2 (emb j) :=
    Finset.prod_pos fun j _ => hB2_pos (emb j)
  rw [div_le_iff₀ hden_pos]
  simpa [singValLead] using hprod

end FlagIntersectionAndGelfandNaimark

end MajorizationBounds
