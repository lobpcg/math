module

public import BackwardError.MatrixHelpers
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# CoreFramework (Section 2: Definition 2.1, Lemma 2.2, eq. (2.1))

Formalization of the infinite-sheet Hilbert core `H₀ = ℓ²(ℕ) ⊗ ℝ^N`, core operator
`A₀ = I_{ℓ²} ⊗ A`, core eigenspace projections `E_i^{(0)} = I_{ℓ²} ⊗ Π_i`,
**Definition 2.1** (`def:lifted-be`, lifted self-adjoint backward-error realization), and
**Lemma 2.2** (`lem:core-id`, eq. (2.1)):
- exact core eigenspace alignment `D E_i^{(0)} = Π_i D ↔ D A₀ = A D` (via Lagrange interpolation),
- exact physical residual identity `F = A Q_k - Q T_under = -α D B Φ_k` (eq. (2.1)),
- observation norm floor `‖D‖ ≥ ‖Q‖_2 ≥ 1`,
- quantitative resolvent lower bound and exact infinite-dimensional spectral containment
  `spectrum ℝ A ⊆ ⋃_i [λ_i - α, λ_i + α]`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators Polynomial ENNReal

namespace BackwardError

noncomputable section

section SheetHilbertSpace

/-- Multi-sheet Hilbert space `H₀ = ℓ²(ℕ) ⊗ ℝ^N` represented as `lp (fun _ : ℕ => ℝ^N) 2`. -/
abbrev SheetSpace (N : ℕ) := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin N)) 2

lemma sheet_norm_sq_eq_tsum {N : ℕ} (z : SheetSpace N) :
    ‖z‖ ^ 2 = ∑' b : ℕ, ‖z b‖ ^ 2 := by
  have h : ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
  rw [h, lp.inner_eq_tsum]
  congr 1; funext b
  exact real_inner_self_eq_norm_sq (z b)

lemma sheet_summable_norm_sq {N : ℕ} (z : SheetSpace N) :
    Summable (fun b : ℕ => ‖z b‖ ^ 2) := by
  have h := lp.summable_inner (𝕜 := ℝ) z z
  refine h.congr fun b => ?_
  exact real_inner_self_eq_norm_sq (z b)

lemma sheet_memℓp_of_bound {N : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin N))
    (z : SheetSpace N) {C : ℝ} (hbound : ∀ b : ℕ, ‖f b‖ ≤ C * ‖z b‖) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable (fun b : ℕ => C ^ 2 * ‖z b‖ ^ 2) :=
    (sheet_summable_norm_sq z).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) hsum
  have hsq : ‖f b‖ ^ 2 ≤ (C * ‖z b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound b) 2
  rwa [mul_pow] at hsq

/-- Sheetwise value `I_{ℓ²} ⊗ M` applied to `z : SheetSpace N`. -/
def sheetMapVal {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => matCLM M (z b),
    sheet_memℓp_of_bound (C := ‖M‖) _ z fun b => by
      simpa [matCLM_norm] using (matCLM M).le_opNorm (z b)⟩

/-- Sheetwise operator `I_{ℓ²} ⊗ M` acting by `matCLM M` on every sheet `b : ℕ`. -/
def sheetMap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := sheetMapVal M
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change matCLM M ((x + y) b) = matCLM M (x b) + matCLM M (y b)
        rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change matCLM M ((c • x) b) = c • matCLM M (x b)
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
    ‖M‖
    (fun z => by
      change ‖sheetMapVal M z‖ ≤ ‖M‖ * ‖z‖
      have hsq : ‖sheetMapVal M z‖ ^ 2 ≤ (‖M‖ * ‖z‖) ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, mul_pow, sheet_norm_sq_eq_tsum, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun b => ?_)
          (sheet_summable_norm_sq _)
          ((sheet_summable_norm_sq z).mul_left _)
        change ‖matCLM M (z b)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖z b‖ ^ 2
        have h := (matCLM M).le_opNorm (z b)
        rw [matCLM_norm] at h
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        simpa [mul_pow] using h2
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (norm_nonneg z)))

@[simp]
lemma sheetMap_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : SheetSpace N) (b : ℕ) :
    sheetMap M z b = matCLM M (z b) := rfl

lemma sheetMap_norm_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖sheetMap M‖ ≤ ‖M‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg M) _

lemma sheetMap_comp {N : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ) :
    (sheetMap M).comp (sheetMap K) = sheetMap (M * K) := by
  ext z b; simp [sheetMap_apply, ← matCLM_comp]

lemma sheetMap_one {N : ℕ} : sheetMap (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext z b; simp [sheetMap_apply, matCLM_one]

lemma sheetMap_zero {N : ℕ} : sheetMap (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext z b; simp [sheetMap_apply, matCLM_zero]

lemma sheetMap_add {N : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ) :
    sheetMap (M + K) = sheetMap M + sheetMap K := by
  ext z b; simp [sheetMap_apply, matCLM_add]

lemma sheetMap_sub {N : ℕ} (M K : Matrix (Fin N) (Fin N) ℝ) :
    sheetMap (M - K) = sheetMap M - sheetMap K := by
  ext z b; simp [sheetMap_apply, matCLM_sub]

lemma sheetMap_smul {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    sheetMap (c • M) = c • sheetMap M := by
  ext z b; simp [sheetMap_apply, matCLM_smul]

lemma sheetMap_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℝ) :
    sheetMap (∑ i ∈ s, f i) = ∑ i ∈ s, sheetMap (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sheetMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sheetMap_add, ih, Finset.sum_insert ha]

lemma sheetMap_adjoint {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (sheetMap M).adjoint = sheetMap Mᵀ := by
  ext1 y
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext b
  rw [sheetMap_apply, sheetMap_apply, ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma sheetMap_selfAdj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∀ x y : SheetSpace N, ⟪sheetMap A x, y⟫_ℝ = ⟪x, sheetMap A y⟫_ℝ := by
  intro x y
  have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_real] using hA.eq
  rw [← ContinuousLinearMap.adjoint_inner_right, sheetMap_adjoint, hAt]

/-- Kronecker core `I_m ⊗ M` on `Fin m × Fin N`. -/
def coreMatrix (m : ℕ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

lemma coreMatrix_isHermitian (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (coreMatrix m A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  ext ⟨b1, i1⟩ ⟨b2, i2⟩
  have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_real] using hA.eq
  simp only [Matrix.transpose_apply, coreMatrix, Matrix.of_apply]
  by_cases h : b2 = b1
  · subst h
    simp only [↓reduceIte]
    exact congrFun (congrFun hAt i1) i2
  · have h' : b1 ≠ b2 := Ne.symm h
    simp [h, h']

lemma coreMatrix_mulVec (m : ℕ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin m × Fin N → ℝ) (b : Fin m) (i : Fin N) :
    (coreMatrix m M *ᵥ x) (b, i) = (M *ᵥ fun j => x (b, j)) i := by
  simp only [Matrix.mulVec, dotProduct, coreMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · simp

def sheetEmbedFun (m N : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  fun b => if h : b < m then WithLp.toLp 2 (fun i => x.ofLp (⟨b, h⟩, i)) else 0

lemma sheetEmbedFun_memℓp (m N : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin N)) :
    Memℓp (sheetEmbedFun m N x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range m) fun b hb => ?_
  have hnot : ¬ b < m := by simpa [Finset.mem_range] using hb
  simp [sheetEmbedFun, hnot]

def sheetEmbedVal (m N : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin N)) : SheetSpace N :=
  ⟨sheetEmbedFun m N x, sheetEmbedFun_memℓp m N x⟩

/-- Isometric embedding of finite `m`-sheet space `ℝ^{Nm}` onto sheets `0, …, m - 1` of `SheetSpace N`. -/
def sheetEmbed (m N : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin N) →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := sheetEmbedVal m N
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change sheetEmbedFun m N (x + y) b = sheetEmbedFun m N x b + sheetEmbedFun m N y b
        unfold sheetEmbedFun
        split_ifs
        · ext i; simp
        · simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change sheetEmbedFun m N (c • x) b = c • sheetEmbedFun m N x b
        unfold sheetEmbedFun
        split_ifs
        · ext i; simp
        · simp }
    1
    (fun x => by
      change ‖sheetEmbedVal m N x‖ ≤ 1 * ‖x‖
      have hsq : ‖sheetEmbedVal m N x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq,
          Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
        rw [tsum_eq_sum (s := Finset.range m)]
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbm : b < m := Finset.mem_range.mp hb
          change ‖sheetEmbedFun m N x b‖ ^ 2 = _
          simp only [sheetEmbedFun, hbm, ↓reduceDIte, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
        · intro b hb
          have hnot : ¬ b < m := by simpa [Finset.mem_range] using hb
          change ‖sheetEmbedFun m N x b‖ ^ 2 = 0
          simp [sheetEmbedFun, hnot]
      rw [one_mul]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

@[simp]
lemma sheetEmbed_apply {m N : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin N)) (b : ℕ) :
    sheetEmbed m N x b = if h : b < m then WithLp.toLp 2 (fun i => x.ofLp (⟨b, h⟩, i)) else 0 := rfl

lemma sheetEmbed_norm {m N : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin N)) :
    ‖sheetEmbed m N x‖ = ‖x‖ := by
  have hsq : ‖sheetEmbed m N x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sheet_norm_sq_eq_tsum, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq,
      Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hbm : b < m := Finset.mem_range.mp hb
      simp only [sheetEmbed_apply, hbm, ↓reduceDIte, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
    · intro b hb
      have hnot : ¬ b < m := by simpa [Finset.mem_range] using hb
      simp [sheetEmbed_apply, hnot]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma sheetEmbed_adjoint_apply {m N : ℕ} (z : SheetSpace N) :
    (sheetEmbed m N).adjoint z = WithLp.toLp 2 (fun p : Fin m × Fin N => (z p.1.1).ofLp p.2) := by
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := Finset.range m)]
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbm : b < m := Finset.mem_range.mp hb
    simp [sheetEmbed_apply, hbm]
  · intro b hb
    have hnot : ¬ b < m := by simpa [Finset.mem_range] using hb
    simp [sheetEmbed_apply, hnot]

lemma sheetEmbed_isometry (m N : ℕ) :
    (sheetEmbed m N).adjoint.comp (sheetEmbed m N) = 1 := by
  ext1 x; ext ⟨b, i⟩
  simp [ContinuousLinearMap.comp_apply, sheetEmbed_adjoint_apply, sheetEmbed_apply]

lemma sheetMap_comp_sheetEmbed (m : ℕ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (sheetMap M).comp (sheetEmbed m N) = (sheetEmbed m N).comp (matCLM (coreMatrix m M)) := by
  ext1 x
  refine lp.ext (funext fun b => ?_)
  change sheetMap M (sheetEmbed m N x) b = sheetEmbed m N (matCLM (coreMatrix m M) x) b
  simp only [sheetMap_apply, sheetEmbed_apply]
  split_ifs with hbm
  · ext i; simp [matCLM_apply, coreMatrix_mulVec]
  · simp

/-- Zero-padded operator on `SheetSpace N` extending `Δ` on sheets `0, …, m - 1` by `0` beyond. -/
def sheetPadOp {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) :
    SheetSpace N →L[ℝ] SheetSpace N :=
  (sheetEmbed m N).comp ((matCLM Δ).comp (sheetEmbed m N).adjoint)

lemma sheetPadOp_apply {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (z : SheetSpace N) :
    sheetPadOp Δ z = sheetEmbed m N (matCLM Δ ((sheetEmbed m N).adjoint z)) := rfl

lemma sheetPadOp_comp_sheetEmbed {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) :
    (sheetPadOp Δ).comp (sheetEmbed m N) = (sheetEmbed m N).comp (matCLM Δ) := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, sheetPadOp_apply]
  have h := congrArg (fun f => f x) (sheetEmbed_isometry m N)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]; rfl

lemma sheetPadOp_adjoint {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) :
    (sheetPadOp Δ).adjoint = sheetPadOp Δᵀ := by
  unfold sheetPadOp
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, matCLM_adjoint, ContinuousLinearMap.comp_assoc]

lemma sheetPadOp_selfAdj {m N : ℕ} {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ}
    (hΔ : Δ.IsHermitian) :
    ∀ x y : SheetSpace N, ⟪sheetPadOp Δ x, y⟫_ℝ = ⟪x, sheetPadOp Δ y⟫_ℝ := by
  intro x y
  have hΔt : Δᵀ = Δ := by simpa [conjTranspose_eq_transpose_real] using hΔ.eq
  rw [← ContinuousLinearMap.adjoint_inner_right, sheetPadOp_adjoint, hΔt]

lemma sheetPadOp_norm {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) :
    ‖sheetPadOp Δ‖ = ‖Δ‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun z => ?_
    rw [sheetPadOp_apply, sheetEmbed_norm]
    have h1 := (matCLM Δ).le_opNorm ((sheetEmbed m N).adjoint z)
    rw [matCLM_norm] at h1
    have h2 : ‖(sheetEmbed m N).adjoint z‖ ≤ ‖z‖ := by
      have hadj : ‖(sheetEmbed m N).adjoint‖ = ‖sheetEmbed m N‖ :=
        ContinuousLinearMap.adjoint.norm_map (sheetEmbed m N)
      have hle : ‖sheetEmbed m N‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [sheetEmbed_norm, one_mul]
      exact ((sheetEmbed m N).adjoint.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hadj.trans_le hle) (norm_nonneg z) |>.trans_eq (one_mul _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg Δ))
  · rw [← matCLM_norm Δ]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : ‖matCLM Δ x‖ = ‖sheetPadOp Δ (sheetEmbed m N x)‖ := by
      have h := congrArg (fun f => f x) (sheetPadOp_comp_sheetEmbed Δ)
      simp only [ContinuousLinearMap.comp_apply] at h
      rw [h, sheetEmbed_norm]
    rw [h1]
    exact ((sheetPadOp Δ).le_opNorm (sheetEmbed m N x)).trans_eq (by rw [sheetEmbed_norm])

lemma sheetPadOp_eq_zero_of_ge {m N : ℕ} (Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (z : SheetSpace N) {b : ℕ} (hb : m ≤ b) :
    sheetPadOp Δ z b = 0 := by
  simp [sheetPadOp_apply, sheetEmbed_apply, Nat.not_lt.mpr hb]

end SheetHilbertSpace

section SpectralDecompositionData

/-- Distinct-eigenvalue spectral decomposition `A = ∑_{i=1}^s λ_i Π_i` of a real symmetric matrix
`A ∈ ℝ^{N × N}` with arbitrary multiplicities `m_i = rank Π_i ≥ 1` (Section 1–2). -/
structure SpectralData {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) where
  s : ℕ
  hs : 0 < s
  lam : Fin s → ℝ
  hlam_inj : Function.Injective lam
  proj : Fin s → Matrix (Fin N) (Fin N) ℝ
  hproj_symm : ∀ i, (proj i)ᵀ = proj i
  hproj_idem : ∀ i, proj i * proj i = proj i
  hproj_orth : ∀ i j, i ≠ j → proj i * proj j = 0
  hproj_sum : ∑ i : Fin s, proj i = 1
  hA_eq : A = ∑ i : Fin s, lam i • proj i

lemma SpectralData.isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, sd.hA_eq, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, sd.hproj_symm i]

lemma SpectralData.coreProj_idem {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (i : Fin sd.s) : (sheetMap (sd.proj i)).comp (sheetMap (sd.proj i)) = sheetMap (sd.proj i) := by
  rw [sheetMap_comp, sd.hproj_idem i]

lemma SpectralData.coreProj_orth {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {i j : Fin sd.s} (hij : i ≠ j) :
    (sheetMap (sd.proj i)).comp (sheetMap (sd.proj j)) = 0 := by
  rw [sheetMap_comp, sd.hproj_orth i j hij, sheetMap_zero]

lemma SpectralData.coreProj_selfAdj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (i : Fin sd.s) :
    ∀ x y : SheetSpace N, ⟪sheetMap (sd.proj i) x, y⟫_ℝ = ⟪x, sheetMap (sd.proj i) y⟫_ℝ :=
  sheetMap_selfAdj (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; exact sd.hproj_symm i)

lemma SpectralData.coreProj_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) :
    ∑ i : Fin sd.s, sheetMap (sd.proj i) = 1 := by
  rw [← sheetMap_sum, sd.hproj_sum, sheetMap_one]

lemma SpectralData.coreOp_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) :
    sheetMap A = ∑ i : Fin sd.s, sd.lam i • sheetMap (sd.proj i) := by
  conv_lhs => rw [sd.hA_eq]
  rw [sheetMap_sum]
  refine Finset.sum_congr rfl fun i _ => sheetMap_smul (sd.lam i) (sd.proj i)

/-- Every real symmetric matrix `A ∈ ℝ^{N × N}` (`N > 0`) admits a canonical `SpectralData A`
grouping equal eigenvalues into `s` distinct values and summing their eigenprojections. -/
def SpectralData.ofHermitian {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) : SpectralData A := by
  classical
  set vals : Finset ℝ := Finset.univ.image hA.eigenvalues
  have hvals_ne : vals.Nonempty := ⟨hA.eigenvalues ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e : Fin vals.card ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
  let lam : Fin vals.card → ℝ := fun i => (e i).1
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
  let P : Fin vals.card → Matrix (Fin N) (Fin N) ℝ := fun i =>
    U * Matrix.diagonal (fun j : Fin N => if hA.eigenvalues j = lam i then (1 : ℝ) else 0) * Uᵀ
  have hUL : Uᵀ * U = 1 := by
    have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hUR : U * Uᵀ = 1 := by
    have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hA_spec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_real] at h
    simpa [U, Function.comp_def] using h
  refine ⟨vals.card, Finset.card_pos.mpr hvals_ne, lam, ?_, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro i
    simp [P, Matrix.transpose_mul, Matrix.mul_assoc]
  · intro i
    calc P i * P i
        = U * (Matrix.diagonal (fun j => if hA.eigenvalues j = lam i then (1 : ℝ) else 0) *
            ((Uᵀ * U) * Matrix.diagonal (fun j => if hA.eigenvalues j = lam i then (1 : ℝ) else 0))) * Uᵀ := by
              simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => if hA.eigenvalues j = lam i then (1 : ℝ) else 0) *
            Matrix.diagonal (fun j => if hA.eigenvalues j = lam i then (1 : ℝ) else 0)) * Uᵀ := by
              rw [hUL, Matrix.one_mul]
      _ = P i := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext l r; simp only [Matrix.diagonal_apply]; split_ifs <;> norm_num
  · intro i j hij
    have hne : lam i ≠ lam j := fun h => hij (e.injective (Subtype.ext h))
    calc P i * P j
        = U * (Matrix.diagonal (fun l => if hA.eigenvalues l = lam i then (1 : ℝ) else 0) *
            ((Uᵀ * U) * Matrix.diagonal (fun l => if hA.eigenvalues l = lam j then (1 : ℝ) else 0))) * Uᵀ := by
              simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun l => if hA.eigenvalues l = lam i then (1 : ℝ) else 0) *
            Matrix.diagonal (fun l => if hA.eigenvalues l = lam j then (1 : ℝ) else 0)) * Uᵀ := by
              rw [hUL, Matrix.one_mul]
      _ = U * (0 : Matrix (Fin N) (Fin N) ℝ) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext l r
              simp only [Matrix.diagonal_apply, Matrix.zero_apply]
              split_ifs with h1 h2 h3
              · exfalso; exact hne (h2.symm.trans h3)
              · norm_num
              · norm_num
              · norm_num
              · rfl
      _ = 0 := by simp
  · have hsum_diag : ∑ i : Fin vals.card,
        Matrix.diagonal (fun j : Fin N => if hA.eigenvalues j = lam i then (1 : ℝ) else 0) = 1 := by
      ext j l
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte]
        have hmem : hA.eigenvalues j ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ j)
        set i0 : Fin vals.card := e.symm ⟨hA.eigenvalues j, hmem⟩
        rw [Finset.sum_eq_single i0]
        · have hi0 : lam i0 = hA.eigenvalues j := by simp [lam, i0]
          simp [hi0]
        · intro i _ hi
          have hne : hA.eigenvalues j ≠ lam i := by
            intro heq
            apply hi
            have : e i = ⟨hA.eigenvalues j, hmem⟩ := Subtype.ext heq.symm
            simpa [i0] using congrArg e.symm this
          simp [hne]
        · simp
      · simp [hjl]
    calc ∑ i : Fin vals.card, P i
        = U * (∑ i : Fin vals.card,
            Matrix.diagonal (fun j : Fin N => if hA.eigenvalues j = lam i then (1 : ℝ) else 0)) * Uᵀ := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = U * 1 * Uᵀ := by rw [hsum_diag]
      _ = 1 := by rw [Matrix.mul_one, hUR]
  · have hsum_diag : ∑ i : Fin vals.card,
        lam i • Matrix.diagonal (fun j : Fin N => if hA.eigenvalues j = lam i then (1 : ℝ) else 0) =
        Matrix.diagonal hA.eigenvalues := by
      ext j l
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte]
        have hmem : hA.eigenvalues j ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ j)
        set i0 : Fin vals.card := e.symm ⟨hA.eigenvalues j, hmem⟩
        rw [Finset.sum_eq_single i0]
        · have hi0 : lam i0 = hA.eigenvalues j := by simp [lam, i0]
          simp [hi0]
        · intro i _ hi
          have hne : hA.eigenvalues j ≠ lam i := by
            intro heq
            apply hi
            have : e i = ⟨hA.eigenvalues j, hmem⟩ := Subtype.ext heq.symm
            simpa [i0] using congrArg e.symm this
          simp [hne]
        · simp
      · simp [hjl]
    calc A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := hA_spec
      _ = U * (∑ i : Fin vals.card,
            lam i • Matrix.diagonal (fun j : Fin N => if hA.eigenvalues j = lam i then (1 : ℝ) else 0)) * Uᵀ := by
              rw [hsum_diag]
      _ = ∑ i : Fin vals.card, lam i • P i := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by
                simp only [P, Matrix.mul_smul, Matrix.smul_mul]

/-- Orthogonal projection splitting `‖z‖² = ∑_i ‖E_i^{(0)} z‖²` on `SheetSpace N`. -/
lemma SpectralData.coreProj_norm_sq_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (z : SheetSpace N) :
    ‖z‖ ^ 2 = ∑ i : Fin sd.s, ‖sheetMap (sd.proj i) z‖ ^ 2 := by
  have hdecomp : z = ∑ i : Fin sd.s, sheetMap (sd.proj i) z := by
    have h := congrArg (fun f => f z) sd.coreProj_sum
    simpa using h.symm
  have horth : ∀ i j : Fin sd.s, i ≠ j → ⟪sheetMap (sd.proj i) z, sheetMap (sd.proj j) z⟫_ℝ = 0 := by
    intro i j hij
    rw [sd.coreProj_selfAdj i, ← ContinuousLinearMap.comp_apply, sd.coreProj_orth hij]
    simp
  calc ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
    _ = ∑ i : Fin sd.s, ∑ j : Fin sd.s, ⟪sheetMap (sd.proj i) z, sheetMap (sd.proj j) z⟫_ℝ := by
          conv_lhs => rw [hdecomp]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    _ = ∑ i : Fin sd.s, ‖sheetMap (sd.proj i) z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · exact real_inner_self_eq_norm_sq _
          · intro j _ hji; exact horth i j hji.symm
          · simp

/-- Spectral action of `A₀ - μ I` in `SheetSpace N`:
`‖(A₀ - μ I) z‖² = ∑_i (λ_i - μ)² ‖E_i^{(0)} z‖²`. -/
lemma SpectralData.coreOp_sub_smul_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : ℝ) (z : SheetSpace N) :
    ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ^ 2 =
      ∑ i : Fin sd.s, (sd.lam i - μ) ^ 2 * ‖sheetMap (sd.proj i) z‖ ^ 2 := by
  have hop : sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) =
      ∑ i : Fin sd.s, (sd.lam i - μ) • sheetMap (sd.proj i) := by
    rw [sd.coreOp_eq, ← sd.coreProj_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 w; simp [sub_smul]
  have hev : (sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z =
      ∑ i : Fin sd.s, (sd.lam i - μ) • sheetMap (sd.proj i) z := by
    rw [hop]; simp
  have horth : ∀ i j : Fin sd.s, i ≠ j →
      ⟪(sd.lam i - μ) • sheetMap (sd.proj i) z, (sd.lam j - μ) • sheetMap (sd.proj j) z⟫_ℝ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, sd.coreProj_selfAdj i,
      ← ContinuousLinearMap.comp_apply, sd.coreProj_orth hij]
    simp
  rw [← real_inner_self_eq_norm_sq, hev, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp [sq]; ring
  · intro j _ hji; exact horth i j hji.symm
  · simp

end SpectralDecompositionData

section DefinitionAndCoreLemma

/-- Rectangular `(k + 1) × k` symmetric Lanczos tridiagonal matrix `T_under = col(T_k, β_k e_kᵀ)`. -/
def tridiagUnder {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then α j
    else if i.1 = j.1 + 1 then β j
    else if h : i.1 + 1 = j.1 then β ⟨i.1, by omega⟩
    else 0

/-- Square `k × k` symmetric tridiagonal matrix `T_k`. -/
def tridiagMat {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then α j
    else if i.1 = j.1 + 1 then β j
    else if h : i.1 + 1 = j.1 then β ⟨i.1, by omega⟩
    else 0

/-- Leading `M_k`-column prefix inclusion `I_under = col(I_{M_k}, 0) : Matrix (Fin M) (Fin M_k) ℝ`. -/
def prefixIncl {M_k M : ℕ} (_hM : M_k ≤ M) : Matrix (Fin M) (Fin M_k) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then 1 else 0

lemma prefixIncl_transpose_mul {M_k M : ℕ} (hM : M_k ≤ M) :
    (prefixIncl hM)ᵀ * prefixIncl hM = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.isLt hM⟩]
  · by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
      simp [hne, h]
  · intro l _ hl
    have hne : l.1 ≠ i.1 := fun heq => hl (Fin.ext heq)
    simp [hne]
  · simp

/-- **Definition 2.1 (`def:lifted-be`, Lifted self-adjoint backward-error realization)**:
Formulated cleanly for general block/scalar dimensions `(M_k ≤ M)` on `H₀ = ℓ²(ℕ) ⊗ ℝ^N`
with fixed core `A₀ = I_{ℓ²} ⊗ A`. -/
structure LiftedRealization {N M_k M : ℕ} (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (T_under : Matrix (Fin M) (Fin M_k) ℝ)
    (Q : Matrix (Fin N) (Fin M) ℝ) (α : ℝ) where
  hα : 0 ≤ α
  B : SheetSpace N →L[ℝ] SheetSpace N
  hB_sa : ∀ x y : SheetSpace N, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ
  hB_norm : ‖B‖ ≤ 1
  Φ_plus : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N
  hΦ_iso : Φ_plus.adjoint.comp Φ_plus = 1
  hrec : (sheetMap A + α • B).comp (Φ_plus.comp (matCLM (prefixIncl hM))) =
    Φ_plus.comp (matCLM T_under)
  D : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N)
  hD_recov : D.comp Φ_plus = matCLM Q
  hD_align : ∀ i : Fin sd.s, D.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D

/-- Perturbed operator `A_op = A₀ + α B` of a lifted realization. -/
def LiftedRealization.op {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) : SheetSpace N →L[ℝ] SheetSpace N :=
  sheetMap A + α • R.B

/-- Prefix lifted frame `Φ_k = Φ_+ I_under : ℝ^{M_k} →L H₀`. -/
def LiftedRealization.Φ_k {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) : EuclideanSpace ℝ (Fin M_k) →L[ℝ] SheetSpace N :=
  R.Φ_plus.comp (matCLM (prefixIncl hM))

lemma LiftedRealization.op_selfAdj {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) :
    ∀ x y : SheetSpace N, ⟪R.op x, y⟫_ℝ = ⟪x, R.op y⟫_ℝ := by
  intro x y
  simp only [LiftedRealization.op, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [sheetMap_selfAdj sd.isHermitian, R.hB_sa]

lemma LiftedRealization.Φ_plus_norm {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) (x : EuclideanSpace ℝ (Fin M)) :
    ‖R.Φ_plus x‖ = ‖x‖ := by
  have hsq : ‖R.Φ_plus x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, R.hΦ_iso]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    (1 : F →L[ℝ] F).comp f = f := by
  ext1 x; rfl

lemma clm_comp_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    f.comp (1 : E →L[ℝ] E) = f := by
  ext1 x; rfl

lemma clm_sum_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} (s : Finset ι) (f : ι → F →L[ℝ] G) (g : E →L[ℝ] F) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => ext1 x; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih, Finset.sum_insert ha]

lemma clm_comp_sum {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} (s : Finset ι) (g : F →L[ℝ] G) (f : ι → E →L[ℝ] F) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext1 x; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih, Finset.sum_insert ha]

lemma matCLM_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ) :
    matCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matCLM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matCLM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, matCLM_add, ih, Finset.sum_insert ha]

lemma LiftedRealization.Φ_k_isometry {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) :
    R.Φ_k.adjoint.comp R.Φ_k = 1 := by
  unfold LiftedRealization.Φ_k
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc R.Φ_plus.adjoint, R.hΦ_iso, clm_one_comp,
    matCLM_adjoint, matCLM_comp, prefixIncl_transpose_mul hM, matCLM_one]

lemma LiftedRealization.Φ_k_norm {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) (x : EuclideanSpace ℝ (Fin M_k)) :
    ‖R.Φ_k x‖ = ‖x‖ := by
  have hsq : ‖R.Φ_k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, R.Φ_k_isometry]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Polynomial evaluation on `sheetMap A` equals `∑_i p(λ_i) • sheetMap (Π_i)`. -/
lemma SpectralData.aeval_sheetMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (p : ℝ[X]) :
    Polynomial.aeval (sheetMap A) p = ∑ i : Fin sd.s, p.eval (sd.lam i) • sheetMap (sd.proj i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 w; simp [Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ m : ℕ, (sheetMap A) ^ m = ∑ i : Fin sd.s, (sd.lam i) ^ m • sheetMap (sd.proj i) := by
      intro m; induction m with
      | zero => simp [sd.coreProj_sum]
      | succ m ihm =>
        rw [pow_succ, ihm, sd.coreOp_eq]
        change (∑ i : Fin sd.s, (sd.lam i) ^ m • sheetMap (sd.proj i)).comp
            (∑ j : Fin sd.s, sd.lam j • sheetMap (sd.proj j)) = _
        rw [clm_sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [clm_comp_sum, Finset.sum_eq_single i]
        · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, sd.coreProj_idem i,
            smul_smul, pow_succ]
        · intro j _ hji
          rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            sd.coreProj_orth hji.symm, smul_zero, smul_zero]
        · simp
    rw [hpow n]
    change (c • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp _ = _
    rw [ContinuousLinearMap.smul_comp, clm_one_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, Polynomial.eval_monomial]

/-- Polynomial evaluation on `matCLM A` equals `∑_i p(λ_i) • matCLM (Π_i)`. -/
lemma SpectralData.aeval_matCLM {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (p : ℝ[X]) :
    Polynomial.aeval (matCLM A) p = ∑ i : Fin sd.s, p.eval (sd.lam i) • matCLM (sd.proj i) := by
  have hA_clm : matCLM A = ∑ j : Fin sd.s, sd.lam j • matCLM (sd.proj j) := by
    conv_lhs => rw [sd.hA_eq]
    rw [matCLM_sum]
    refine Finset.sum_congr rfl fun j _ => matCLM_smul (sd.lam j) (sd.proj j)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 w; simp [Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ m : ℕ, (matCLM A) ^ m = ∑ i : Fin sd.s, (sd.lam i) ^ m • matCLM (sd.proj i) := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero, one_smul]
        rw [← matCLM_sum, sd.hproj_sum, matCLM_one]
      | succ m ihm =>
        rw [pow_succ, ihm, hA_clm]
        change (∑ i : Fin sd.s, (sd.lam i) ^ m • matCLM (sd.proj i)).comp
            (∑ j : Fin sd.s, sd.lam j • matCLM (sd.proj j)) = _
        rw [clm_sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [clm_comp_sum, Finset.sum_eq_single i]
        · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, matCLM_comp,
            sd.hproj_idem i, smul_smul, pow_succ]
        · intro j _ hji
          rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, matCLM_comp,
            sd.hproj_orth i j hji.symm, matCLM_zero, smul_zero, smul_zero]
        · simp
    rw [hpow n]
    change (c • (1 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))).comp _ = _
    rw [ContinuousLinearMap.smul_comp, clm_one_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, Polynomial.eval_monomial]

/-- Intertwining `D ∘ S = T ∘ D` transfers to every polynomial `D ∘ p(S) = p(T) ∘ D`. -/
lemma comp_aeval_of_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : E →L[ℝ] E} {T : F →L[ℝ] F} {D : E →L[ℝ] F}
    (h : D.comp S = T.comp D) (p : ℝ[X]) :
    D.comp (Polynomial.aeval S p) = (Polynomial.aeval T p).comp D := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ m : ℕ, D.comp (S ^ m) = (T ^ m).comp D := by
      intro m; induction m with
      | zero => simp [clm_comp_one, clm_one_comp]
      | succ m ihm =>
        rw [pow_succ, pow_succ]
        change D.comp ((S ^ m).comp S) = ((T ^ m).comp T).comp D
        rw [← ContinuousLinearMap.comp_assoc, ihm, ContinuousLinearMap.comp_assoc, h,
          ← ContinuousLinearMap.comp_assoc]
    change D.comp ((c • (1 : E →L[ℝ] E)).comp (S ^ n)) = ((c • (1 : F →L[ℝ] F)).comp (T ^ n)).comp D
    rw [ContinuousLinearMap.smul_comp, clm_one_comp,
      ContinuousLinearMap.smul_comp, clm_one_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hpow n]

/-- **Lemma 2.2(1) (`lem:core-id`)**: Exact core eigenspace alignment `D E_i^{(0)} = Π_i D`
for all `1 ≤ i ≤ s` holds if and only if `D A₀ = A D` (via Lagrange interpolation). -/
theorem core_alignment_iff_intertwine {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (D : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    (∀ i : Fin sd.s, D.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D) ↔
      D.comp (sheetMap A) = (matCLM A).comp D := by
  constructor
  · intro halign
    have hA_clm : matCLM A = ∑ i : Fin sd.s, sd.lam i • matCLM (sd.proj i) := by
      conv_lhs => rw [sd.hA_eq]
      rw [matCLM_sum]
      refine Finset.sum_congr rfl fun i _ => matCLM_smul (sd.lam i) (sd.proj i)
    rw [sd.coreOp_eq, hA_clm, clm_comp_sum, clm_sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, halign i]
  · intro hinter i
    let pi : ℝ[X] := ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((sd.lam i - sd.lam j)⁻¹) * (Polynomial.X - Polynomial.C (sd.lam j))
    have hpi_eval : ∀ l : Fin sd.s, pi.eval (sd.lam l) = if l = i then 1 else 0 := by
      intro l
      dsimp only [pi]
      rw [Polynomial.eval_prod]
      by_cases hli : l = i
      · subst hli
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun j hj => ?_
        have hji : j ≠ l := (Finset.mem_erase.mp hj).1
        have hsub : sd.lam l - sd.lam j ≠ 0 := sub_ne_zero.mpr (fun h => hji (sd.hlam_inj h.symm))
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
          inv_mul_cancel₀ hsub]
      · simp only [hli, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩) ?_
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have hL : Polynomial.aeval (sheetMap A) pi = sheetMap (sd.proj i) := by
      rw [sd.aeval_sheetMap pi, Finset.sum_eq_single i]
      · simp [hpi_eval i]
      · intro l _ hli; ext1 w; simp [hpi_eval l, hli]
      · simp
    have hR : Polynomial.aeval (matCLM A) pi = matCLM (sd.proj i) := by
      rw [sd.aeval_matCLM pi, Finset.sum_eq_single i]
      · simp [hpi_eval i]
      · intro l _ hli; ext1 w; simp [hpi_eval l, hli]
      · simp
    rw [← hL, ← hR]
    exact comp_aeval_of_intertwine hinter pi

/-- Quantitative resolvent lower bound on `SheetSpace N`:
if `d_min ≤ |λ_i - μ|` for all `i`, then `(d_min - α) ‖ψ‖ ≤ ‖(A_op - μ I) ψ‖`. -/
lemma lifted_resolvent_lower_bound {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {μ d_min : ℝ} (hd0 : 0 ≤ d_min) (hd : ∀ i : Fin sd.s, d_min ≤ |sd.lam i - μ|)
    (ψ : SheetSpace N) :
    (d_min - α) * ‖ψ‖ ≤ ‖(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ := by
  have hcore : d_min * ‖ψ‖ ≤ ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ := by
    have hsq : (d_min * ‖ψ‖) ^ 2 ≤ ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ^ 2 := by
      rw [mul_pow, sd.coreProj_norm_sq_sum ψ, sd.coreOp_sub_smul_norm_sq μ ψ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : d_min ^ 2 ≤ (sd.lam i - μ) ^ 2 := by
        rw [← sq_abs (sd.lam i - μ)]
        exact pow_le_pow_left₀ hd0 (hd i) 2
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hpert : ‖(α • R.B) ψ‖ ≤ α * ‖ψ‖ := by
    change ‖α • R.B ψ‖ ≤ α * ‖ψ‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
    have h1 := (R.B.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right R.hB_norm (norm_nonneg ψ))
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 R.hα
  have hsplit : (sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ =
      (R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ - (α • R.B) ψ := by
    change sheetMap A ψ - μ • ψ = (sheetMap A ψ + α • R.B ψ - μ • ψ) - α • R.B ψ
    abel
  have htri : ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ≤
      ‖(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ + ‖(α • R.B) ψ‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  linarith

/-- Self-adjoint bounded-below operator on a real Hilbert space is bijective, hence a unit. -/
lemma isUnit_of_selfAdj_bounded_below {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H}
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) :
    IsUnit T := by
  have hinj : Function.Injective T := by
    intro x y hxy
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [h0, norm_zero] at hle
    have hnx : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnx)
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend => ?_
    choose x hx using hu_mem
    have hx' : ∀ n, T (x n) = u n := hx
    have hu_cau : CauchySeq u := hu_tend.cauchySeq
    have hx_cau : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hu_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu_cau (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm, ← hx' m, ← hx' n, ← map_sub] at h1
      have h2 := hbound (x m - x n)
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hx_cau
    have htend : Filter.Tendsto u Filter.atTop (nhds (T x0)) := by
      have h := T.continuous.continuousAt.tendsto.comp hx0
      have hfun : (fun n => T (x n)) = u := funext hx'
      simpa [Function.comp_def, hfun] using h
    have hy : y = T x0 := tendsto_nhds_unique hu_tend htend
    exact ⟨x0, hy.symm⟩
  have hsurj : Function.Surjective T := by
    have hK_orth_bot : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hTz : T z = 0 := by
        have h0 : ⟪T z, T z⟫_ℝ = 0 := by
          rw [hT_sa z (T z), real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp hz (T (T z)) ⟨T z, rfl⟩
        exact inner_self_eq_zero.mp h0
      have hle := hbound z
      rw [hTz, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
    have : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
    have htop : LinearMap.range T.toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range T.toLinearMap), hK_orth_bot,
        Submodule.bot_orthogonal_eq_top]
    intro y
    have : y ∈ LinearMap.range T.toLinearMap := by rw [htop]; trivial
    exact this
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨T, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩, rfl⟩

/-- **Lemma 2.2 (`lem:core-id`, eq. (2.1))**: Complete bundle of core identities for any
lifted self-adjoint backward-error realization `(B, Φ_+, D)` of norm `α ≥ 0`:
1. `D A₀ = A D`,
2. Exact physical residual identity `F := A Q_k - Q T_under = -α D B Φ_k` (eq. (2.1)),
3. Observation norm floor `‖Q‖ ≤ ‖D‖` (and `1 ≤ ‖Q‖ ≤ ‖D‖` whenever `Q` has a unit column),
4. Spectral containment `spectrum ℝ A_op ⊆ ⋃_i [λ_i - α, λ_i + α]`. -/
theorem lemma_core_identities {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) :
    let Q_k : Matrix (Fin N) (Fin M_k) ℝ := Q * prefixIncl hM
    let F : Matrix (Fin N) (Fin M_k) ℝ := A * Q_k - Q * T_under
    -- (1) Core intertwining `D A₀ = A D`
    R.D.comp (sheetMap A) = (matCLM A).comp R.D ∧
    -- (2) Exact physical residual identity `F = -α D B Φ_k` (eq. (2.1))
    matCLM F = (-α) • R.D.comp (R.B.comp R.Φ_k) ∧
    -- (3) Observation norm floor `‖Q‖ ≤ ‖D‖`
    ‖Q‖ ≤ ‖R.D‖ ∧
    -- (3b) Unit-column lower bound `1 ≤ ‖Q‖`
    ((∃ j : Fin M, (fun i => Q i j) ⬝ᵥ (fun i => Q i j) = 1) → 1 ≤ ‖Q‖) ∧
    -- (4) Exact spectral containment `spec(A_op) ⊆ ⋃_i [λ_i - α, λ_i + α]`
    (∀ μ ∈ spectrum ℝ R.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α) := by
  intro Q_k F
  have hinter : R.D.comp (sheetMap A) = (matCLM A).comp R.D :=
    (core_alignment_iff_intertwine sd R.D).mp R.hD_align
  have hF : matCLM F = (-α) • R.D.comp (R.B.comp R.Φ_k) := by
    have h1 := congrArg (fun f => R.D.comp f) R.hrec
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at h1
    have hL1 : R.D.comp ((sheetMap A).comp R.Φ_k) = matCLM (A * Q_k) := by
      unfold LiftedRealization.Φ_k Q_k
      rw [← ContinuousLinearMap.comp_assoc, hinter, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc R.D, R.hD_recov, matCLM_comp, matCLM_comp]
    have hR1 : R.D.comp (R.Φ_plus.comp (matCLM T_under)) = matCLM (Q * T_under) := by
      rw [← ContinuousLinearMap.comp_assoc, R.hD_recov, matCLM_comp]
    change R.D.comp ((sheetMap A).comp R.Φ_k) + α • R.D.comp (R.B.comp R.Φ_k) =
      R.D.comp (R.Φ_plus.comp (matCLM T_under)) at h1
    rw [hL1, hR1] at h1
    rw [show F = A * Q_k - Q * T_under from rfl, matCLM_sub, ← h1]
    ext1 x; simp [neg_smul]
  have hQ_le_D : ‖Q‖ ≤ ‖R.D‖ := by
    rw [← matCLM_norm Q, ← R.hD_recov]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R.D) fun x => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (R.D.le_opNorm (R.Φ_plus x)).trans_eq (by rw [R.Φ_plus_norm])
  have h1_le_Q : (∃ j : Fin M, (fun i => Q i j) ⬝ᵥ (fun i => Q i j) = 1) → 1 ≤ ‖Q‖ := by
    rintro ⟨j, hj⟩
    have h := (l2_opNorm_le_iff_dotProduct (norm_nonneg Q)).mp le_rfl (Pi.single j 1)
    have hcol : Q *ᵥ Pi.single j (1 : ℝ) = fun i => Q i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hej : (Pi.single j (1 : ℝ) : Fin M → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hcol, hj, hej, mul_one] at h
    have hsq : (1 : ℝ) ^ 2 ≤ ‖Q‖ ^ 2 := by simpa using h
    exact le_of_sq_le_sq hsq (norm_nonneg Q)
  have hspec : ∀ μ ∈ spectrum ℝ R.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α := by
    intro μ hμ
    by_contra hnone
    push Not at hnone
    have hne : (Finset.univ : Finset (Fin sd.s)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, sd.hs⟩⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i : Fin sd.s => |sd.lam i - μ|) hne
    set d_min := |sd.lam i0 - μ|
    have hd_gt : α < d_min := by
      have := hnone i0
      rwa [abs_sub_comm] at this
    have hc : 0 < d_min - α := by linarith
    have hT_sa : ∀ x y : SheetSpace N,
        ⟪(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x, y⟫_ℝ =
        ⟪x, (R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) y⟫_ℝ := by
      intro x y
      change ⟪R.op x - μ • x, y⟫_ℝ = ⟪x, R.op y - μ • y⟫_ℝ
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [R.op_selfAdj]
    have hunit : IsUnit (R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) :=
      isUnit_of_selfAdj_bounded_below hT_sa hc (fun ψ =>
        lifted_resolvent_lower_bound R (abs_nonneg _) (fun i => hi0 i (Finset.mem_univ i)) ψ)
    have hunit' : IsUnit (algebraMap ℝ (SheetSpace N →L[ℝ] SheetSpace N) μ - R.op) := by
      have heq : algebraMap ℝ (SheetSpace N →L[ℝ] SheetSpace N) μ - R.op =
          -(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) := by
        rw [Algebra.algebraMap_eq_smul_one]; abel
      rw [heq]; exact hunit.neg
    exact hμ hunit'
  exact ⟨hinter, hF, hQ_le_D, h1_le_Q, hspec⟩

end DefinitionAndCoreLemma

end

end BackwardError
