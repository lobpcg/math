module

public import PlatosCave.Obstruction
public import PlatosCave.DavisCompletion
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Plato's Cave Core: Universal Scalar Zero-Leak Realization (`L²(Λ, dt)`)

This module formalizes Section 5 and Appendix A (`lem:subinterval`) of
*Repeated Lanczos eigenvectors as reflections in Plato's cave*:

* **Scalar multiplication model** (`CaveSpace`, `caveOp`, `bandProj`, `caveBandSpectralProj`):
  bounded self-adjoint multiplication `(A_* f)(t) = t f(t)` on `H_* = L²(Λ, dt)` with
  `‖A_*‖ = ‖A‖ + r`, pairwise orthogonal band projections `E_i f = 1_{I_i} f`, and direct
  compatibility with Section 6's `SpectralBandProj`.
* **Bandwise polynomial Gram positivity** (`bandGram_posDef`): for any bounded measurable density
  `w ≥ w_min > 0` on `I_i = [λ_i - r, λ_i + r]` (`r > 0`) and linearly independent polynomials
  `p_0, …, p_k`, `G_i = ∫_{I_i} p(t) p(t)ᵀ w(t) dt ≻ 0`.
* **Lemma A.1 (`lem:subinterval`, `scalar_four_subinterval_interpolation`)**: four-subinterval
  band interpolation constructing orthogonal unit functions `h_i, u_i ∈ L²(I_i, dt)` matching
  `⟪h_i, φ_j⟫ = ⟪h_i^0, φ_j⟫`, `⟪u_i, φ_j⟫ = 0`, `⟪h_i, t h_i⟫ = ⟪u_i, t u_i⟫ = λ_i`, and
  `⟪h_i, t u_i⟫ = 0` whenever `‖h_i^0‖² ≤ 1/5`.
* **Theorem 5.1 (`thm:plato`, `platos_cave_theorem`)**: universal scalar zero-leak realization
  on one fixed `(H_*, A_*, {E_i})`, proving all 12 identities eqs. (5.4)–(5.7).
* **Corollary 5.2 (`cor:plato-props`, `platos_cave_intertwining_and_ritz`)**: intertwining
  residuals `‖A_* J - J A‖ ≤ r`, `‖A_* L - L A‖ ≤ r`, `‖D A_* - A D‖ ≤ r / c`,
  `(A D - D A_*) φ_j = f_hat_j`, band shadow collinearity, and eq. (5.9).
* **Remark 5.3 (`rem:plato-optimality`, `platos_cave_sqrt5_optimality`)**: fixed-density
  optimality `M ≤ ‖D‖` and attainment `‖D_s‖ = √5 M` (eq. (5.10)).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial BigOperators ENNReal NNReal
open MeasureTheory Polynomial

namespace PlatosCave

noncomputable section

private lemma specU_left {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary.1)ᵀ * hM.eigenvectorUnitary.1 = 1 := by
  have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma specU_right {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.eigenvectorUnitary.1 * (hM.eigenvectorUnitary.1)ᵀ = 1 := by
  have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma specU_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.1 * Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary.1)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_real] at h
  simpa [Function.comp_def] using h

/-! ### Section 1: Bounded Multiplication Operators and `L²(Λ, dt)` -/

section MultiplicationOperators

variable {μ : Measure ℝ}

lemma mulOp_memLp (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) (f : Lp ℝ 2 μ) :
    MemLp (fun t => φ t * f t) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun t => φ t * f t) μ :=
    hφ_meas.mul (Lp.aestronglyMeasurable f)
  rw [memLp_two_iff_integrable_sq hmeas]
  have hdom : Integrable (fun t => M ^ 2 * (f t) ^ 2) μ :=
    ((Lp.memLp f).integrable_sq).const_mul (M ^ 2)
  refine hdom.mono' (hmeas.pow 2) ?_
  filter_upwards [hφ_bdd] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (sq_nonneg _)

/-- Underlying linear map of bounded multiplication `(M_φ f)(t) = φ(t) * f(t)`. -/
def mulOpLin (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (mulOp_memLp φ hφ_meas hφ_bdd f).toLp (fun t => φ t * f t)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd (f + g)),
      MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd f),
      MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd g), Lp.coeFn_add f g,
      Lp.coeFn_add ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _)
        ((mulOp_memLp φ hφ_meas hφ_bdd g).toLp _)] with t hfg hf hg hadd1 hadd2
    simp only [Pi.add_apply] at hadd1 hadd2 ⊢
    rw [hfg, hadd2, hf, hg, hadd1, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd (c • f)),
      MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd f),
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _)] with t hcf hf hsm1 hsm2
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsm1 hsm2 ⊢
    rw [hcf, hsm2, hf, hsm1]; ring

lemma mulOpLin_bound (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) (f : Lp ℝ 2 μ) :
    ‖mulOpLin φ hφ_meas hφ_bdd f‖ ≤ M * ‖f‖ := by
  set L := mulOpLin φ hφ_meas hφ_bdd
  have hsq : ‖L f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    have hL_ae := MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd f)
    have hLHS : ∫ t, ⟪(L f) t, (L f) t⟫_ℝ ∂μ = ∫ t, (φ t * f t) * (φ t * f t) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hL_ae] with t ht
      change ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _ : ℝ → ℝ) t *
        ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _ : ℝ → ℝ) t = _
      rw [ht]
    rw [hLHS]
    have hint1 : Integrable (fun t => (φ t * f t) * (φ t * f t)) μ := by
      refine (L2.integrable_inner (L f) (L f)).congr ?_
      filter_upwards [hL_ae] with t ht
      change ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _ : ℝ → ℝ) t *
        ((mulOp_memLp φ hφ_meas hφ_bdd f).toLp _ : ℝ → ℝ) t = _
      rw [ht]
    have hint2 : Integrable (fun t => M ^ 2 * ⟪f t, f t⟫_ℝ) μ :=
      (L2.integrable_inner f f).const_mul (M ^ 2)
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hφ_bdd] with t ht
    change (φ t * f t) * (φ t * f t) ≤ M ^ 2 * (f t * f t)
    have hφ2 : (φ t) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hft : 0 ≤ f t * f t := mul_self_nonneg (f t)
    calc (φ t * f t) * (φ t * f t) = (φ t) ^ 2 * (f t * f t) := by ring
      _ ≤ M ^ 2 * (f t * f t) := mul_le_mul_of_nonneg_right hφ2 hft
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg f))

/-- Bounded multiplication operator `(M_φ f)(t) = φ(t) * f(t)` on `Lp ℝ 2 μ`. -/
def mulOp (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous (mulOpLin φ hφ_meas hφ_bdd) M (mulOpLin_bound φ hφ_meas hM hφ_bdd)

lemma mulOp_coeFn (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) (f : Lp ℝ 2 μ) :
    (mulOp φ hφ_meas hM hφ_bdd f : ℝ → ℝ) =ᵐ[μ] fun t => φ t * f t :=
  MemLp.coeFn_toLp (mulOp_memLp φ hφ_meas hφ_bdd f)

lemma mulOp_norm_le (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) :
    ‖mulOp φ hφ_meas hM hφ_bdd‖ ≤ M :=
  LinearMap.mkContinuous_norm_le (mulOpLin φ hφ_meas hφ_bdd) hM (mulOpLin_bound φ hφ_meas hM hφ_bdd)

lemma mulOp_selfAdj (φ : ℝ → ℝ) (hφ_meas : AEStronglyMeasurable φ μ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ᵐ t ∂μ, |φ t| ≤ M) (f g : Lp ℝ 2 μ) :
    ⟪mulOp φ hφ_meas hM hφ_bdd f, g⟫_ℝ = ⟪f, mulOp φ hφ_meas hM hφ_bdd g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coeFn φ hφ_meas hM hφ_bdd f, mulOp_coeFn φ hφ_meas hM hφ_bdd g] with t hf hg
  change g t * (mulOp φ hφ_meas hM hφ_bdd f) t = (mulOp φ hφ_meas hM hφ_bdd g) t * f t
  rw [hf, hg]; ring

end MultiplicationOperators

section CaveL2

/-- Band interval `I_i = [λ_i - r, λ_i + r]`. -/
def bandSet {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (i : Fin N) : Set ℝ :=
  Set.Icc (lam i - r) (lam i + r)

/-- Spectral band union `Λ = ⋃ i, [λ_i - r, λ_i + r]`. -/
def caveSet {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) : Set ℝ :=
  ⋃ i : Fin N, bandSet lam r i

/-- Restricted Lebesgue measure `dt` on `Λ`. -/
abbrev caveMeasure {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) : Measure ℝ :=
  Measure.restrict volume (caveSet lam r)

/-- The universal scalar Hilbert space `H_* = L²(Λ, dt)`. -/
abbrev CaveSpace {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) :=
  Lp ℝ 2 (caveMeasure lam r)

lemma measurableSet_bandSet {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (i : Fin N) :
    MeasurableSet (bandSet lam r i) :=
  measurableSet_Icc

lemma measurableSet_caveSet {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) :
    MeasurableSet (caveSet lam r) :=
  MeasurableSet.iUnion fun i => measurableSet_bandSet lam r i

lemma volume_caveSet_lt_top {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) :
    volume (caveSet lam r) < ∞ := by
  refine lt_of_le_of_lt (measure_iUnion_fintype_le volume (bandSet lam r)) ?_
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [bandSet, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

instance instIsFiniteMeasure_caveMeasure {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) :
    IsFiniteMeasure (caveMeasure lam r) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_caveSet_lt_top lam r⟩

/-- Maximum absolute eigenvalue `max_i |λ_i|` (or `0` when `N = 0`). -/
def maxAbsLam {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    haveI : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty fun i => |lam i|
  else 0

lemma maxAbsLam_nonneg {N : ℕ} (lam : Fin N → ℝ) : 0 ≤ maxAbsLam lam := by
  unfold maxAbsLam
  split_ifs with h
  · have : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
    exact le_trans (abs_nonneg (lam ⟨0, h⟩))
      (Finset.le_sup' (f := fun i => |lam i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

lemma abs_lam_le_maxAbsLam {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    |lam i| ≤ maxAbsLam lam := by
  have h : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  unfold maxAbsLam
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j => |lam j|) (Finset.mem_univ i)

lemma maxAbsLam_eq_opNorm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    maxAbsLam hA.eigenvalues = ‖A‖ := by
  by_cases hN : 0 < N
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    apply le_antisymm
    · unfold maxAbsLam; simp only [hN, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun i _ => abs_eigenvalue_le_l2_opNorm hA i
    · have hM0 : 0 ≤ maxAbsLam hA.eigenvalues := maxAbsLam_nonneg _
      refine l2_opNorm_le_of_rayleigh hA hM0 fun x => ?_
      set U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
      have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := specU_decomp hA
      set c := Uᵀ *ᵥ x
      have hc_norm : c ⬝ᵥ c = x ⬝ᵥ x := by
        have hUR : U * Uᵀ = 1 := specU_right hA
        have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa using hUR
        exact isometry_dotProduct hUt x
      have hray : x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin N, hA.eigenvalues i * (c i) ^ 2 := by
        conv_lhs => rw [hA_eq]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_transpose]
        simp only [c, dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hray]
      calc |∑ i : Fin N, hA.eigenvalues i * (c i) ^ 2|
          ≤ ∑ i : Fin N, |hA.eigenvalues i * (c i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |hA.eigenvalues i| * (c i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (c i))]
        _ ≤ ∑ i : Fin N, maxAbsLam hA.eigenvalues * (c i) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (abs_lam_le_maxAbsLam hA.eigenvalues i) (sq_nonneg _)
        _ = maxAbsLam hA.eigenvalues * ∑ i : Fin N, (c i) ^ 2 := by rw [← Finset.mul_sum]
        _ = maxAbsLam hA.eigenvalues * (x ⬝ᵥ x) := by
              rw [← dotProduct_self_eq_sum_sq, hc_norm]
  · have hN0 : N = 0 := by omega
    subst hN0
    have hA0 : A = 0 := by ext i; exact Fin.elim0 i
    simp [maxAbsLam, hA0]

/-- The fixed scalar multiplication operator `(A_* f)(t) = t * f(t)` on `H_* = L²(Λ, dt)`. -/
def caveOp {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    CaveSpace lam r →L[ℝ] CaveSpace lam r :=
  mulOp id measurable_id.aestronglyMeasurable
    (add_nonneg (maxAbsLam_nonneg lam) hr.le)
    (by
      rw [ae_restrict_iff' (measurableSet_caveSet lam r)]
      refine Filter.Eventually.of_forall fun t ht => ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      have h1 : |t - lam i| ≤ r := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have h2 : |lam i| ≤ maxAbsLam lam := abs_lam_le_maxAbsLam lam i
      have h3 : |t| ≤ |t - lam i| + |lam i| := by
        simpa using abs_add_le (t - lam i) (lam i)
      dsimp only [id]; linarith)

lemma caveOp_coeFn {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (f : CaveSpace lam r) :
    (caveOp lam hr f : ℝ → ℝ) =ᵐ[caveMeasure lam r] fun t => t * f t :=
  mulOp_coeFn _ _ _ _ f

lemma caveOp_selfAdj {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (f g : CaveSpace lam r) :
    ⟪caveOp lam hr f, g⟫_ℝ = ⟪f, caveOp lam hr g⟫_ℝ :=
  mulOp_selfAdj _ _ _ _ f g

lemma caveOp_pow_coeFn {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (f : CaveSpace lam r) :
    (((caveOp lam hr ^ n) f : CaveSpace lam r) : ℝ → ℝ) =ᵐ[caveMeasure lam r]
      fun t => t ^ n * f t := by
  induction n with
  | zero =>
    filter_upwards with t
    simp
  | succ n ih =>
    rw [pow_succ']
    change (caveOp lam hr ((caveOp lam hr ^ n) f) : ℝ → ℝ) =ᵐ[caveMeasure lam r] _
    filter_upwards [caveOp_coeFn lam hr ((caveOp lam hr ^ n) f), ih] with t h1 h2
    rw [h1, h2, pow_succ']; ring

lemma caveOp_aeval_coeFn {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    (q : ℝ[X]) (f : CaveSpace lam r) :
    ((Polynomial.aeval (caveOp lam hr) q f : CaveSpace lam r) : ℝ → ℝ) =ᵐ[caveMeasure lam r]
      fun t => q.eval t * f t := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add]
    change ((Polynomial.aeval (caveOp lam hr) p₁ f + Polynomial.aeval (caveOp lam hr) p₂ f :
      CaveSpace lam r) : ℝ → ℝ) =ᵐ[caveMeasure lam r] _
    filter_upwards [Lp.coeFn_add (Polynomial.aeval (caveOp lam hr) p₁ f)
      (Polynomial.aeval (caveOp lam hr) p₂ f), ih₁, ih₂] with t hadd h1 h2
    simp only [Pi.add_apply, Polynomial.eval_add] at hadd ⊢
    rw [hadd, h1, h2]; ring
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    change ((c • (caveOp lam hr ^ n) f : CaveSpace lam r) : ℝ → ℝ) =ᵐ[caveMeasure lam r] _
    filter_upwards [Lp.coeFn_smul c ((caveOp lam hr ^ n) f), caveOp_pow_coeFn lam hr n f]
      with t hsm hp
    simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_monomial] at hsm ⊢
    rw [hsm, hp]; ring

/-- Exact operator norm `‖A_*‖ = max_i |λ_i| + r` when `0 < N`. -/
theorem caveOp_norm_eq_maxAbs_add {N : ℕ} (hN : 0 < N) (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖caveOp lam hr‖ = maxAbsLam lam + r := by
  apply le_antisymm
  · exact mulOp_norm_le _ _ _ _
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |lam i|)
    have hmax_eq : maxAbsLam lam = |lam i0| := by unfold maxAbsLam; simp only [hN, ↓reduceDIte]; exact hi0
    rw [hmax_eq]
    by_contra hlt
    push Not at hlt
    set gap := (|lam i0| + r) - ‖caveOp lam hr‖
    have hgap : 0 < gap := sub_pos.mpr hlt
    set ε := min (r / 2) (gap / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le_r : ε ≤ r := (min_le_left _ _).trans (by linarith)
    have hε_lt_gap : ε < gap := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set aS : ℝ := if 0 ≤ lam i0 then lam i0 + r - ε else lam i0 - r
    set bS : ℝ := if 0 ≤ lam i0 then lam i0 + r else lam i0 - r + ε
    have hba : bS - aS = ε := by dsimp only [aS, bS]; split_ifs <;> ring
    have hsub_band : Set.Icc aS bS ⊆ bandSet lam r i0 := by
      intro t ht
      dsimp only [aS, bS, bandSet] at ht ⊢
      split_ifs at ht <;> constructor <;> linarith [ht.1, ht.2]
    have hsub_cave : Set.Icc aS bS ⊆ caveSet lam r :=
      hsub_band.trans (Set.subset_iUnion (bandSet lam r) i0)
    have hμS : caveMeasure lam r (Set.Icc aS bS) = ENNReal.ofReal ε := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub_cave,
        Real.volume_Icc, hba]
    have hμS_fin : caveMeasure lam r (Set.Icc aS bS) ≠ ∞ := by
      rw [hμS]; exact ENNReal.ofReal_ne_top
    set f : CaveSpace lam r := indicatorConstLp 2 measurableSet_Icc hμS_fin (1 : ℝ)
    have hf_sq : ‖f‖ ^ 2 = ε := by
      rw [← real_inner_self_eq_norm_sq,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Icc measurableSet_Icc
          hμS_fin hμS_fin, Set.inter_self, measureReal_def, hμS, ENNReal.toReal_ofReal hε_pos.le]
    have ht_lb : ∀ t ∈ Set.Icc aS bS, |lam i0| + r - ε ≤ |t| := by
      intro t ht
      dsimp only [aS, bS] at ht
      split_ifs at ht with hsign
      · rw [abs_of_nonneg hsign]
        have ht0 : 0 ≤ t := by linarith [ht.1]
        rw [abs_of_nonneg ht0]; linarith [ht.1]
      · push Not at hsign
        rw [abs_of_neg hsign]
        have ht0 : t ≤ 0 := by linarith [ht.2]
        rw [abs_of_nonpos ht0]; linarith [ht.2]
    have hM_pos : 0 ≤ |lam i0| + r - ε := by
      have : 0 ≤ |lam i0| := abs_nonneg _
      linarith
    have hAf_lb : (|lam i0| + r - ε) ^ 2 * ε ≤ ‖caveOp lam hr f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hLHS_eq : (|lam i0| + r - ε) ^ 2 * ε =
          ∫ t, (|lam i0| + r - ε) ^ 2 * (f t * f t) ∂(caveMeasure lam r) := by
        rw [integral_const_mul]
        have : ∫ t, f t * f t ∂(caveMeasure lam r) = ε := by
          rw [← hf_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]; rfl
        rw [this]
      rw [hLHS_eq]
      have hint1 : Integrable (fun t => (|lam i0| + r - ε) ^ 2 * (f t * f t)) (caveMeasure lam r) :=
        (L2.integrable_inner f f).const_mul _
      have hint2 : Integrable (fun t => ⟪caveOp lam hr f t, caveOp lam hr f t⟫_ℝ) (caveMeasure lam r) :=
        L2.integrable_inner _ _
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [caveOp_coeFn lam hr f,
        indicatorConstLp_coeFn (p := 2) (μ := caveMeasure lam r) (hs := measurableSet_Icc)
          (hμs := hμS_fin) (c := (1 : ℝ))]
        with t hAf hf_ind
      change (|lam i0| + r - ε) ^ 2 * (f t * f t) ≤ (caveOp lam hr f) t * (caveOp lam hr f) t
      rw [hAf]
      by_cases htS : t ∈ Set.Icc aS bS
      · have hsq_t : (|lam i0| + r - ε) ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ hM_pos (ht_lb t htS) 2
        calc (|lam i0| + r - ε) ^ 2 * (f t * f t) ≤ t ^ 2 * (f t * f t) :=
              mul_le_mul_of_nonneg_right hsq_t (mul_self_nonneg _)
          _ = t * f t * (t * f t) := by ring
      · have hft0 : f t = 0 := by rw [hf_ind, Set.indicator_of_notMem htS]
        simp [hft0]
    have hAf_ub : ‖caveOp lam hr f‖ ^ 2 ≤ ‖caveOp lam hr‖ ^ 2 * ε := by
      rw [← hf_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((caveOp lam hr).le_opNorm f) 2
    have hsq_le : (|lam i0| + r - ε) ^ 2 ≤ ‖caveOp lam hr‖ ^ 2 := by nlinarith
    have hle : |lam i0| + r - ε ≤ ‖caveOp lam hr‖ := le_of_sq_le_sq hsq_le (norm_nonneg _)
    linarith

/-- Exact operator norm `‖A_*‖ = ‖A‖ + r` for symmetric `A` (`N > 0`, `r > 0`). -/
theorem caveOp_norm_eq {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 < r) :
    ‖caveOp hA.eigenvalues hr‖ = ‖A‖ + r := by
  rw [caveOp_norm_eq_maxAbs_add hN hA.eigenvalues hr, maxAbsLam_eq_opNorm hA]

/-- Spectral band projection `E_i f = 1_{I_i} f` on `H_* = L²(Λ, dt)`. -/
def bandProj {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (_hr : 0 < r) (i : Fin N) :
    CaveSpace lam r →L[ℝ] CaveSpace lam r :=
  mulOp (Set.indicator (bandSet lam r i) (fun _ => (1 : ℝ)))
    (aestronglyMeasurable_const.indicator (measurableSet_bandSet lam r i))
    zero_le_one
    (Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ bandSet lam r i <;> simp [ht])

lemma bandProj_coeFn {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin N)
    (f : CaveSpace lam r) :
    (bandProj lam hr i f : ℝ → ℝ) =ᵐ[caveMeasure lam r]
      fun t => Set.indicator (bandSet lam r i) (fun _ => (1 : ℝ)) t * f t :=
  mulOp_coeFn _ _ _ _ f

lemma bandProj_selfAdj {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin N)
    (f g : CaveSpace lam r) :
    ⟪bandProj lam hr i f, g⟫_ℝ = ⟪f, bandProj lam hr i g⟫_ℝ :=
  mulOp_selfAdj _ _ _ _ f g

lemma bandProj_idem {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin N) :
    (bandProj lam hr i).comp (bandProj lam hr i) = bandProj lam hr i := by
  ext1 f
  apply Lp.ext
  filter_upwards [bandProj_coeFn lam hr i (bandProj lam hr i f), bandProj_coeFn lam hr i f]
    with t h1 h2
  change (bandProj lam hr i (bandProj lam hr i f)) t = (bandProj lam hr i f) t
  rw [h1, h2]
  by_cases ht : t ∈ bandSet lam r i <;> simp [ht]

lemma bandProj_comm_caveOp {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin N) :
    (bandProj lam hr i).comp (caveOp lam hr) = (caveOp lam hr).comp (bandProj lam hr i) := by
  ext1 f
  apply Lp.ext
  filter_upwards [bandProj_coeFn lam hr i (caveOp lam hr f), caveOp_coeFn lam hr f,
    caveOp_coeFn lam hr (bandProj lam hr i f), bandProj_coeFn lam hr i f] with t h1 h2 h3 h4
  change (bandProj lam hr i (caveOp lam hr f)) t = (caveOp lam hr (bandProj lam hr i f)) t
  rw [h1, h2, h3, h4]; ring

lemma bandSet_disjoint {N : ℕ} {lam : Fin N → ℝ} {r : ℝ}
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |lam i - lam j|)
    {i j : Fin N} (hij : i ≠ j) :
    Disjoint (bandSet lam r i) (bandSet lam r j) := by
  rw [Set.disjoint_left]
  intro t hti htj
  have h1 : |t - lam i| ≤ r := abs_le.mpr ⟨by linarith [hti.1], by linarith [hti.2]⟩
  have h2 : |t - lam j| ≤ r := abs_le.mpr ⟨by linarith [htj.1], by linarith [htj.2]⟩
  have h3 : |lam i - lam j| ≤ |t - lam i| + |t - lam j| := by
    have : lam i - lam j = -(t - lam i) + (t - lam j) := by ring
    rw [this]
    calc |-(t - lam i) + (t - lam j)| ≤ |-(t - lam i)| + |t - lam j| := abs_add_le _ _
      _ = |t - lam i| + |t - lam j| := by rw [abs_neg]
  linarith [hdisj i j hij]

lemma bandProj_comp_eq_zero {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |lam i - lam j|)
    {i j : Fin N} (hij : i ≠ j) :
    (bandProj lam hr i).comp (bandProj lam hr j) = 0 := by
  ext1 f
  apply Lp.ext
  filter_upwards [bandProj_coeFn lam hr i (bandProj lam hr j f), bandProj_coeFn lam hr j f,
    Lp.coeFn_zero ℝ 2 (caveMeasure lam r)] with t h1 h2 h0
  change (bandProj lam hr i (bandProj lam hr j f)) t = (0 : CaveSpace lam r) t
  rw [h1, h2, h0]
  by_cases hti : t ∈ bandSet lam r i
  · have htj : t ∉ bandSet lam r j := Set.disjoint_left.mp (bandSet_disjoint hdisj hij) hti
    simp [hti, htj]
  · simp [hti]

lemma bandProj_orth {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |lam i - lam j|)
    {i j : Fin N} (hij : i ≠ j) (f g : CaveSpace lam r) :
    ⟪bandProj lam hr i f, bandProj lam hr j g⟫_ℝ = 0 := by
  rw [bandProj_selfAdj]
  have h0 : bandProj lam hr i (bandProj lam hr j g) = 0 := by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun T => T g) (bandProj_comp_eq_zero hr hdisj hij)
  rw [h0, inner_zero_right]

lemma bandProj_eq_self_of_ae_zero {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (i : Fin N) {f : CaveSpace lam r}
    (hsupp : ∀ᵐ t ∂(caveMeasure lam r), t ∉ bandSet lam r i → f t = 0) :
    bandProj lam hr i f = f := by
  apply Lp.ext
  filter_upwards [bandProj_coeFn lam hr i f, hsupp] with t hE hs
  rw [hE]
  by_cases ht : t ∈ bandSet lam r i
  · simp [ht]
  · simp [ht, hs ht]

lemma bandProj_sum {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |lam i - lam j|) (f : CaveSpace lam r) :
    ∑ i : Fin N, bandProj lam hr i f = f := by
  apply Lp.ext
  have hsum_ae : ∀ S : Finset (Fin N),
      ((∑ i ∈ S, bandProj lam hr i f : CaveSpace lam r) : ℝ → ℝ) =ᵐ[caveMeasure lam r]
      fun t => ∑ i ∈ S, (bandProj lam hr i f : ℝ → ℝ) t := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (caveMeasure lam r)] with t ht
      simpa using ht
    | cons a s has ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (bandProj lam hr a f) (∑ i ∈ s, bandProj lam hr i f), ih]
        with t hadd hih
      simp only [Pi.add_apply, Finset.sum_cons] at hadd ⊢
      rw [hadd, hih]
  have hall_ae : ∀ᵐ t ∂(caveMeasure lam r), ∀ i : Fin N,
      (bandProj lam hr i f : ℝ → ℝ) t =
        Set.indicator (bandSet lam r i) (fun _ => (1 : ℝ)) t * f t :=
    ae_all_iff.mpr fun i => bandProj_coeFn lam hr i f
  have hmem_ae : ∀ᵐ t ∂(caveMeasure lam r), t ∈ caveSet lam r :=
    ae_restrict_mem (measurableSet_caveSet lam r)
  filter_upwards [hsum_ae Finset.univ, hall_ae, hmem_ae] with t hsum hall hmem
  rw [hsum]
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hmem
  rw [Finset.sum_eq_single i0]
  · rw [hall i0, Set.indicator_of_mem hi0, one_mul]
  · intro j _ hji
    have htj : t ∉ bandSet lam r j := Set.disjoint_left.mp (bandSet_disjoint hdisj hji.symm) hi0
    rw [hall j, Set.indicator_of_notMem htj, zero_mul]
  · simp

/-- `bandProj lam hr i` satisfies Section 6's `SpectralBandProj (caveOp lam hr) (lam i) r`. -/
def caveBandSpectralProj {N : ℕ} (lam : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin N) :
    SpectralBandProj (caveOp lam hr) (lam i) r where
  proj := bandProj lam hr i
  idem := bandProj_idem lam hr i
  selfAdj := bandProj_selfAdj lam hr i
  comm := bandProj_comm_caveOp lam hr i
  poly_bound := fun h M hM hbdd f => by
    have hsq : ‖Polynomial.aeval (caveOp lam hr) h (bandProj lam hr i f)‖ ^ 2 ≤
        (M * ‖bandProj lam hr i f‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae (L2.integrable_inner _ _)
        ((L2.integrable_inner _ _).const_mul (M ^ 2)) ?_
      filter_upwards [caveOp_aeval_coeFn lam hr h (bandProj lam hr i f),
        bandProj_coeFn lam hr i f] with t hpoly hE
      change (Polynomial.aeval (caveOp lam hr) h (bandProj lam hr i f)) t *
          (Polynomial.aeval (caveOp lam hr) h (bandProj lam hr i f)) t ≤
        M ^ 2 * ((bandProj lam hr i f) t * (bandProj lam hr i f) t)
      rw [hpoly]
      by_cases ht : t ∈ bandSet lam r i
      · have hh : (h.eval t) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd t ht) 2
        calc h.eval t * (bandProj lam hr i f) t * (h.eval t * (bandProj lam hr i f) t)
            = (h.eval t) ^ 2 * ((bandProj lam hr i f) t * (bandProj lam hr i f) t) := by ring
          _ ≤ M ^ 2 * ((bandProj lam hr i f) t * (bandProj lam hr i f) t) :=
                mul_le_mul_of_nonneg_right hh (mul_self_nonneg _)
      · have h0 : (bandProj lam hr i f) t = 0 := by rw [hE, Set.indicator_of_notMem ht, zero_mul]
        simp [h0]
    exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg _))

/-- If `f` is supported on band `i` (`E_i f = f`), then `‖(A_* - λ_i I) f‖ ≤ r ‖f‖`. -/
lemma caveOp_sub_lam_norm_le_of_band {N : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (i : Fin N) {f : CaveSpace lam r} (hf : bandProj lam hr i f = f) :
    ‖caveOp lam hr f - lam i • f‖ ≤ r * ‖f‖ := by
  have h1 := (caveBandSpectralProj lam hr i).poly_bound (Polynomial.X - Polynomial.C (lam i)) r hr.le
    (fun t ht => by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) f
  change ‖Polynomial.aeval (caveOp lam hr) (Polynomial.X - Polynomial.C (lam i)) (bandProj lam hr i f)‖ ≤
    r * ‖bandProj lam hr i f‖ at h1
  rw [hf] at h1
  have heq : Polynomial.aeval (caveOp lam hr) (Polynomial.X - Polynomial.C (lam i)) f =
      caveOp lam hr f - lam i • f := by
    simp [Algebra.algebraMap_eq_smul_one]
  rwa [heq] at h1

end CaveL2

/-! ### Section 2: Bandwise Polynomial Gram Matrix Positivity (`G_i ≻ 0`) -/

section BandwiseGram

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (μ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t => ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (μ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, (∑ i ∈ s, f i t) ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t => ∑ i ∈ s, f i t) μ :=
      integrable_finset_sum_real s f μ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Nonzero polynomials with exact degrees `0, 1, …, m - 1` are linearly independent over `ℝ`. -/
lemma linearIndependent_of_natDegree_eq {m : ℕ} {p : Fin m → ℝ[X]}
    (hne : ∀ j : Fin m, p j ≠ 0) (hdeg : ∀ j : Fin m, (p j).natDegree = j) :
    LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne_c
  have hsupp : (Finset.univ.filter fun j : Fin m => c j ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne_c; intro j
    by_contra hcj
    have : j ∈ Finset.univ.filter fun j : Fin m => c j ≠ 0 := by simp [hcj]
    rw [hemp] at this; simp at this
  set S := Finset.univ.filter fun j : Fin m => c j ≠ 0
  set jmax := S.max' hsupp
  have hjmax_mem : jmax ∈ S := Finset.max'_mem S hsupp
  have hcjmax : c jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
  have hcoeff0 : (∑ j : Fin m, c j • p j).coeff jmax = 0 := by rw [hc, Polynomial.coeff_zero]
  have hcoeff_sum : (∑ j : Fin m, c j • p j).coeff (jmax : ℕ) =
      ∑ j : Fin m, (c j • p j).coeff (jmax : ℕ) :=
    map_sum (Polynomial.lcoeff ℝ (jmax : ℕ)) (fun j : Fin m => c j • p j) Finset.univ
  have hcoeff_smul : ∀ (a : ℝ) (q : ℝ[X]) (n : ℕ), (a • q).coeff n = a * q.coeff n := fun a q n => by
    simp [smul_eq_mul]
  rw [hcoeff_sum, Finset.sum_eq_single jmax] at hcoeff0
  · rw [hcoeff_smul, ← hdeg jmax, Polynomial.coeff_natDegree] at hcoeff0
    exact absurd hcoeff0 (mul_ne_zero hcjmax (Polynomial.leadingCoeff_ne_zero.mpr (hne jmax)))
  · intro j _ hjj
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hjS : j ∈ S := by simp [S, hcj]
      have hlt : (j : ℕ) < (jmax : ℕ) :=
        lt_of_le_of_ne (Finset.le_max' S j hjS) (fun heq => hjj (Fin.ext heq))
      rw [hcoeff_smul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg j]; exact hlt), mul_zero]
  · simp

/-- Polynomials orthonormal in `L²(Λ, w dt)` are linearly independent over `ℝ`. -/
lemma linearIndependent_of_weighted_orthonormal {Λ : Set ℝ} {w : ℝ → ℝ} {m : ℕ}
    {p : Fin m → ℝ[X]}
    (hint : ∀ j l : Fin m, IntegrableOn (fun t => (p j).eval t * (p l).eval t * w t) Λ volume)
    (horth : ∀ j l : Fin m, ∫ t in Λ, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0) :
    LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hzero : ∫ t in Λ, (∑ j : Fin m, c j * (p j).eval t) * (p l).eval t * w t = 0 := by
    have hfn : ∀ t, (∑ j : Fin m, c j * (p j).eval t) * (p l).eval t * w t = 0 := fun t => by
      have hval : (∑ j : Fin m, c j • p j).eval t = 0 := by rw [hc, Polynomial.eval_zero]
      have hsum_eval : (∑ j : Fin m, c j • p j).eval t = ∑ j : Fin m, c j * (p j).eval t := by
        have h1 := map_sum (Polynomial.evalRingHom t) (fun j : Fin m => c j • p j) Finset.univ
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] at h1
        exact h1
      rw [← hsum_eval, hval, zero_mul, zero_mul]
    simp [hfn]
  have hexp : ∫ t in Λ, (∑ j : Fin m, c j * (p j).eval t) * (p l).eval t * w t = c l := by
    have hfn : (fun t => (∑ j : Fin m, c j * (p j).eval t) * (p l).eval t * w t) =
        fun t => ∑ j : Fin m, c j * ((p j).eval t * (p l).eval t * w t) := by
      ext t; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfn, integral_finset_sum_real _ _ _ (fun j _ => (hint j l).const_mul (c j))]
    simp_rw [integral_const_mul, horth]
    simp
  linarith

/-- Bandwise polynomial Gram matrix `G_i(j, l) = ∫_{I_i} p_j(t) p_l(t) w(t) dt`. -/
def bandGram {N m : ℕ} (lam : Fin N → ℝ) (r : ℝ) (w : ℝ → ℝ) (p : Fin m → ℝ[X]) (i : Fin N) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l => ∫ t in bandSet lam r i, (p j).eval t * (p l).eval t * w t

lemma integrableOn_poly_mul_weight {a b : ℝ} {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Icc a b)))
    {w_max : ℝ} (hw_hi : ∀ t ∈ Set.Icc a b, |w t| ≤ w_max) (q : ℝ[X]) :
    IntegrableOn (fun t => q.eval t * w t) (Set.Icc a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) q.continuous.continuousOn
  have hmeas : AEStronglyMeasurable (fun t => q.eval t * w t) (volume.restrict (Set.Icc a b)) :=
    q.continuous.aestronglyMeasurable.mul hw_meas
  refine (integrable_const (max 0 Cq * max 0 w_max)).mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |q.eval t| ≤ max 0 Cq := le_trans (by simpa [Real.norm_eq_abs] using hCq t ht) (le_max_right _ _)
  have h2 : |w t| ≤ max 0 w_max := le_trans (hw_hi t ht) (le_max_right _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_left _ _)

/-- **Bandwise polynomial Gram positivity (`G_i ≻ 0`)**: on any nondegenerate band
`I_i = [λ_i - r, λ_i + r]` (`r > 0`) with bounded measurable weight `0 < w_min ≤ w(t) ≤ w_max`
and linearly independent polynomials `p_0, …, p_{m-1}`, the Gram matrix `G_i` is symmetric
positive definite (hence invertible with `G_i⁻¹` symmetric positive definite). -/
theorem bandGram_posDef {N m : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {w : ℝ → ℝ} {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (i : Fin N)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (bandSet lam r i)))
    (hw_lo : ∀ t ∈ bandSet lam r i, w_min ≤ w t)
    (hw_hi : ∀ t ∈ bandSet lam r i, w t ≤ w_max)
    {p : Fin m → ℝ[X]} (hp_lin : LinearIndependent ℝ p) :
    (bandGram lam r w p i).PosDef := by
  have hw_abs : ∀ t ∈ bandSet lam r i, |w t| ≤ w_max := fun t ht => by
    rw [abs_of_nonneg (hw_min.le.trans (hw_lo t ht))]; exact hw_hi t ht
  have hint_prod : ∀ j l : Fin m,
      IntegrableOn (fun t => (p j).eval t * (p l).eval t * w t) (bandSet lam r i) volume :=
    fun j l => by
      dsimp only [bandSet]
      simpa [Polynomial.eval_mul] using integrableOn_poly_mul_weight hw_meas hw_abs (p j * p l)
  have hHerm : (bandGram lam r w p i).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    ext j l
    simp only [Matrix.transpose_apply, bandGram, Matrix.of_apply]
    refine setIntegral_congr_fun (measurableSet_bandSet lam r i) fun t _ => by ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun c hc => ?_
  set q : ℝ[X] := ∑ j : Fin m, c j • p j
  have hq_ne : q ≠ 0 := fun hq0 => hc (by
    ext j; exact Fintype.linearIndependent_iff.mp hp_lin c hq0 j)
  have hquad : star c ⬝ᵥ (bandGram lam r w p i *ᵥ c) =
      ∫ t in bandSet lam r i, (q.eval t) ^ 2 * w t := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, bandGram, Matrix.of_apply]
    have hq_eval : ∀ t, (q.eval t) ^ 2 * w t =
        ∑ j : Fin m, ∑ l : Fin m, c j * (c l * ((p j).eval t * (p l).eval t * w t)) := fun t => by
      have h1 : q.eval t = ∑ j : Fin m, c j * (p j).eval t := by
        have hsum := map_sum (Polynomial.evalRingHom t) (fun j : Fin m => c j • p j) Finset.univ
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] at hsum
        exact hsum
      rw [h1, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hq_eval]
    rw [integral_finset_sum_real _ _ _ (fun j _ =>
      integrable_finset_sum_real _ _ _ fun l _ =>
        ((hint_prod j l).const_mul (c l)).const_mul (c j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, integral_finset_sum_real _ _ _ (fun l _ => ((hint_prod j l).const_mul (c l)).const_mul (c j))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_const_mul]; ring
  rw [hquad]
  -- Pick an interior point `t₀ ∈ (λ_i - r, λ_i + r)` where `q(t₀) ≠ 0`
  have hroots_fin : {t : ℝ | q.eval t = 0}.Finite := by
    refine (q.roots.toFinset.finite_toSet).subset fun t ht => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
    exact ht
  have hIoo_inf : (Set.Ioo (lam i - r) (lam i + r)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t₀, ht₀_Ioo, ht₀_ne⟩ := (hIoo_inf.sdiff hroots_fin).nonempty
  have hq0_pos : 0 < |q.eval t₀| := abs_pos.mpr ht₀_ne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (q.continuous.continuousAt (x := t₀)) (|q.eval t₀| / 2) (by linarith)
  set δ := min (δ₁ / 2) (min (t₀ - (lam i - r)) ((lam i + r) - t₀)) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < t₀ - (lam i - r) := sub_pos.mpr ht₀_Ioo.1
    have h2 : 0 < (lam i + r) - t₀ := sub_pos.mpr ht₀_Ioo.2
    have h3 : 0 < min (δ₁ / 2) (min (t₀ - (lam i - r)) ((lam i + r) - t₀)) :=
      lt_min (by linarith) (lt_min h1 h2)
    dsimp only [δ]; linarith
  have hsub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ bandSet lam r i := by
    intro t ht
    have hδ_le1 : δ ≤ t₀ - (lam i - r) := by
      have : min (δ₁ / 2) (min (t₀ - (lam i - r)) ((lam i + r) - t₀)) ≤ t₀ - (lam i - r) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [δ] at hδ_pos ⊢; linarith
    have hδ_le2 : δ ≤ (lam i + r) - t₀ := by
      have : min (δ₁ / 2) (min (t₀ - (lam i - r)) ((lam i + r) - t₀)) ≤ (lam i + r) - t₀ :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [δ] at hδ_pos ⊢; linarith
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq_lb : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), (|q.eval t₀| / 2) ^ 2 * w_min ≤ (q.eval t) ^ 2 * w t := by
    intro t ht
    have hdist : dist t t₀ < δ₁ := by
      rw [Real.dist_eq]
      have hδ_lt : δ < δ₁ := by
        have : min (δ₁ / 2) (min (t₀ - (lam i - r)) ((lam i + r) - t₀)) ≤ δ₁ / 2 := min_le_left _ _
        dsimp only [δ]; linarith
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hδ_lt
    have hdiff := hδ₁ hdist
    rw [Real.dist_eq] at hdiff
    have hq_abs : |q.eval t₀| / 2 ≤ |q.eval t| := by
      have := abs_sub_abs_le_abs_sub (q.eval t₀) (q.eval t)
      rw [abs_sub_comm] at this
      linarith
    have hsq_q : (|q.eval t₀| / 2) ^ 2 ≤ (q.eval t) ^ 2 := by
      rw [← sq_abs (q.eval t)]
      exact pow_le_pow_left₀ (by positivity) hq_abs 2
    exact mul_le_mul hsq_q (hw_lo t (hsub ht)) hw_min.le (sq_nonneg _)
  have hint_q : IntegrableOn (fun t => (q.eval t) ^ 2 * w t) (bandSet lam r i) volume := by
    dsimp only [bandSet]
    simpa [sq, Polynomial.eval_mul] using integrableOn_poly_mul_weight hw_meas hw_abs (q * q)
  have hnonneg : ∀ t ∈ bandSet lam r i, 0 ≤ (q.eval t) ^ 2 * w t := fun t ht =>
    mul_nonneg (sq_nonneg _) (hw_min.le.trans (hw_lo t ht))
  have hconst_int : ∫ _ in Set.Icc (t₀ - δ) (t₀ + δ), ((|q.eval t₀| / 2) ^ 2 * w_min) =
      (2 * δ) * ((|q.eval t₀| / 2) ^ 2 * w_min) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hmono1 : ∫ _ in Set.Icc (t₀ - δ) (t₀ + δ), ((|q.eval t₀| / 2) ^ 2 * w_min) ≤
      ∫ t in Set.Icc (t₀ - δ) (t₀ + δ), (q.eval t) ^ 2 * w t := by
    refine setIntegral_mono_on ?_ (hint_q.mono_set hsub) measurableSet_Icc hq_lb
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmono2 : ∫ t in Set.Icc (t₀ - δ) (t₀ + δ), (q.eval t) ^ 2 * w t ≤
      ∫ t in bandSet lam r i, (q.eval t) ^ 2 * w t :=
    setIntegral_mono_set hint_q
      (ae_restrict_of_forall_mem (measurableSet_bandSet lam r i) hnonneg)
      (Filter.Eventually.of_forall hsub)
  have hpos_lb : 0 < (2 * δ) * ((|q.eval t₀| / 2) ^ 2 * w_min) := by positivity
  linarith

end BandwiseGram

/-! ### Section 3: Lemma A.1 (`lem:subinterval`, Four-Subinterval Band Interpolation) -/

section FourSubintervalLemma

/-- On any nondegenerate interval `[a, b] ⊆ Λ` (`a < b`, `volume Λ < ∞`), there exists a unit
function `e ∈ L²(Λ, dt)` supported a.e. on `[a, b]` and orthogonal to any finite family
`g : Fin K → L²(Λ, dt)`. Proved constructively by partitioning `[a, b]` into `K + 1` equal
subintervals and applying finite-dimensional rank-nullity. -/
lemma exists_unit_orth_supported_Icc {Λ : Set ℝ} (_hΛ_fin : volume Λ < ∞)
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc a b ⊆ Λ)
    {K : ℕ} (g : Fin K → Lp ℝ 2 (volume.restrict Λ)) :
    ∃ e : Lp ℝ 2 (volume.restrict Λ),
      ‖e‖ = 1 ∧
      (∀ j : Fin K, ⟪e, g j⟫_ℝ = 0) ∧
      (∀ᵐ t ∂(volume.restrict Λ), t ∉ Set.Icc a b → e t = 0) := by
  let μ : Measure ℝ := volume.restrict Λ
  set h : ℝ := (b - a) / ((K + 1 : ℕ) : ℝ)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hK1_pos
  set J : Fin (K + 1) → Set ℝ := fun s => Set.Ico (a + (s : ℕ) * h) (a + ((s : ℕ) + 1) * h)
  have hJ_meas : ∀ s : Fin (K + 1), MeasurableSet (J s) := fun _ => measurableSet_Ico
  have hJ_sub_Icc : ∀ s : Fin (K + 1), J s ⊆ Set.Icc a b := fun s t ht => by
    constructor
    · have : (0 : ℝ) ≤ (s : ℕ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      linarith [ht.1]
    · have hs1 : ((s : ℕ) + 1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt s.isLt
      have hmul : ((s : ℕ) + 1 : ℝ) * h ≤ b - a := by
        calc ((s : ℕ) + 1 : ℝ) * h ≤ ((K + 1 : ℕ) : ℝ) * h :=
              mul_le_mul_of_nonneg_right hs1 hh_pos.le
          _ = b - a := mul_div_cancel₀ (b - a) hK1_pos.ne'
      linarith [ht.2]
  have hJ_sub_Λ : ∀ s, J s ⊆ Λ := fun s => (hJ_sub_Icc s).trans hsub
  have hJ_μ : ∀ s : Fin (K + 1), μ (J s) = ENNReal.ofReal h := fun s => by
    rw [Measure.restrict_apply (hJ_meas s), Set.inter_eq_left.mpr (hJ_sub_Λ s), Real.volume_Ico]
    congr 1; ring
  have hJ_fin : ∀ s : Fin (K + 1), μ (J s) ≠ ∞ := fun s => by
    rw [hJ_μ s]; exact ENNReal.ofReal_ne_top
  have hJ_disj : ∀ s₁ s₂ : Fin (K + 1), s₁ ≠ s₂ → J s₁ ∩ J s₂ = ∅ := fun s₁ s₂ hne => by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((s₁ : ℕ) + 1 : ℝ) ≤ (s₂ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((s₁ : ℕ) + 1 : ℝ) * h ≤ (s₂ : ℕ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h1.2, h2.1]
    · have hle : ((s₂ : ℕ) + 1 : ℝ) ≤ (s₁ : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : ((s₂ : ℕ) + 1 : ℝ) * h ≤ (s₁ : ℕ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h2.2, h1.1]
  set χ : Fin (K + 1) → Lp ℝ 2 μ := fun s => indicatorConstLp 2 (hJ_meas s) (hJ_fin s) (1 : ℝ)
  have hχ_inner : ∀ s₁ s₂ : Fin (K + 1), ⟪χ s₁, χ s₂⟫_ℝ = if s₁ = s₂ then h else 0 := fun s₁ s₂ => by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hJ_meas s₁) (hJ_meas s₂)
      (hJ_fin s₁) (hJ_fin s₂)]
    by_cases heq : s₁ = s₂
    · subst heq
      simp only [↓reduceIte, Set.inter_self, measureReal_def, hJ_μ s₁, ENNReal.toReal_ofReal hh_pos.le]
    · simp only [heq, ↓reduceIte, hJ_disj s₁ s₂ heq, measureReal_empty]
  -- Rank-nullity on `L : (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin K → ℝ)`
  let L : (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun c j => ⟪∑ s : Fin (K + 1), c s • χ s, g j⟫_ℝ
      map_add' := fun c₁ c₂ => by
        ext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
      map_smul' := fun r c => by
        ext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          real_inner_smul_left] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hdom : Module.finrank ℝ (Fin (K + 1) → ℝ) = K + 1 := Module.finrank_fin_fun ℝ
    have hcod : Module.finrank ℝ (Fin K → ℝ) = K := Module.finrank_fin_fun ℝ
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ K :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hcod
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  set w : Lp ℝ 2 μ := ∑ s : Fin (K + 1), c s • χ s
  have hw_sq : ‖w‖ ^ 2 = (∑ s : Fin (K + 1), (c s) ^ 2) * h := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w]
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hχ_inner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro s' _ hss'; rw [ite_eq_right (fun heq => hss' heq.symm), mul_zero, mul_zero]
    · simp
  have hc_sq_pos : 0 < ∑ s : Fin (K + 1), (c s) ^ 2 := by
    have hex : ∃ s : Fin (K + 1), c s ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    obtain ⟨s0, hs0⟩ := hex
    exact Finset.sum_pos' (fun s _ => sq_nonneg (c s)) ⟨s0, Finset.mem_univ s0, sq_pos_of_ne_zero hs0⟩
  have hw_pos : 0 < ‖w‖ := by
    have hsq_pos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; exact mul_pos hc_sq_pos hh_pos
    exact lt_of_le_of_ne (norm_nonneg w) (fun h0 => by rw [← h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos)
  set e : Lp ℝ 2 μ := ‖w‖⁻¹ • w
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · intro j
    rw [real_inner_smul_left]
    have hLj : L c j = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) j
    change ‖w‖⁻¹ * L c j = 0
    rw [hLj, mul_zero]
  · -- Support a.e. inside `[a, b]`
    have hsum_ae : ∀ S : Finset (Fin (K + 1)),
        ((∑ s ∈ S, c s • χ s : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
        fun t => ∑ s ∈ S, c s * (χ s : ℝ → ℝ) t := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with t ht
        simpa using ht
      | cons s₀ S hs₀ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (c s₀ • χ s₀) (∑ s ∈ S, c s • χ s),
          Lp.coeFn_smul (c s₀) (χ s₀), ih] with t hadd hsm hih
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_cons] at hadd hsm ⊢
        rw [hadd, hsm, hih]
    have hχ_ae : ∀ᵐ t ∂μ, ∀ s : Fin (K + 1), (χ s : ℝ → ℝ) t = (J s).indicator (fun _ => (1 : ℝ)) t :=
      ae_all_iff.mpr fun s => indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hJ_meas s)
        (hμs := hJ_fin s) (c := (1 : ℝ))
    filter_upwards [Lp.coeFn_smul ‖w‖⁻¹ w, hsum_ae Finset.univ, hχ_ae] with t hsm hsum hχ ht_not
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hsum]
    have h0 : ∑ s : Fin (K + 1), c s * (χ s : ℝ → ℝ) t = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have htJ : t ∉ J s := fun htJ => ht_not (hJ_sub_Icc s htJ)
      rw [hχ s, Set.indicator_of_notMem htJ, mul_zero]
    rw [h0, mul_zero]

private lemma hilbert_four_vec_combo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (hM_symm : ∀ x y : H, ⟪x, M y⟫_ℝ = ⟪y, M x⟫_ℝ)
    {m : ℕ} (φ : Fin m → H) (h0 ep em up um : H)
    (hep_n : ‖ep‖ = 1) (hem_n : ‖em‖ = 1) (hup_n : ‖up‖ = 1) (hum_n : ‖um‖ = 1)
    (hep_φ : ∀ j, ⟪ep, φ j⟫_ℝ = 0) (hem_φ : ∀ j, ⟪em, φ j⟫_ℝ = 0)
    (hup_φ : ∀ j, ⟪up, φ j⟫_ℝ = 0) (hum_φ : ∀ j, ⟪um, φ j⟫_ℝ = 0)
    (hep_h0 : ⟪ep, h0⟫_ℝ = 0) (hem_h0 : ⟪em, h0⟫_ℝ = 0)
    (hup_h0 : ⟪up, h0⟫_ℝ = 0) (hum_h0 : ⟪um, h0⟫_ℝ = 0)
    (hep_Mh0 : ⟪ep, M h0⟫_ℝ = 0) (hem_Mh0 : ⟪em, M h0⟫_ℝ = 0)
    (hup_Mh0 : ⟪up, M h0⟫_ℝ = 0) (hum_Mh0 : ⟪um, M h0⟫_ℝ = 0)
    (hem_ep : ⟪em, ep⟫_ℝ = 0) (hem_Mep : ⟪em, M ep⟫_ℝ = 0)
    (hem_um : ⟪em, um⟫_ℝ = 0) (hem_Mum : ⟪em, M um⟫_ℝ = 0)
    (hem_up : ⟪em, up⟫_ℝ = 0) (hem_Mup : ⟪em, M up⟫_ℝ = 0)
    (hum_up : ⟪um, up⟫_ℝ = 0) (hum_Mup : ⟪um, M up⟫_ℝ = 0)
    (hum_ep : ⟪um, ep⟫_ℝ = 0) (hum_Mep : ⟪um, M ep⟫_ℝ = 0)
    (hup_ep : ⟪up, ep⟫_ℝ = 0) (hup_Mep : ⟪up, M ep⟫_ℝ = 0)
    {lam ωp ωm αp αm : ℝ} (hωp : 0 ≤ ωp) (hωm : 0 ≤ ωm) (hαp : 0 ≤ αp) (hαm : 0 ≤ αm)
    (hω_sum : ωp + ωm = 1 - ‖h0‖ ^ 2)
    (hω_mom : (⟪ep, M ep⟫_ℝ - lam) * ωp + (⟪em, M em⟫_ℝ - lam) * ωm = -(⟪h0, M h0⟫_ℝ - lam * ‖h0‖ ^ 2))
    (hα_sum : αp + αm = 1)
    (hα_mom : (⟪up, M up⟫_ℝ - lam) * αp + (⟪um, M um⟫_ℝ - lam) * αm = 0) :
    let h := h0 + Real.sqrt ωp • ep + Real.sqrt ωm • em
    let u := Real.sqrt αp • up + Real.sqrt αm • um
    ‖h‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪h, u⟫_ℝ = 0 ∧
    (∀ j, ⟪h, φ j⟫_ℝ = ⟪h0, φ j⟫_ℝ) ∧ (∀ j, ⟪u, φ j⟫_ℝ = 0) ∧
    ⟪h, M h⟫_ℝ = lam ∧ ⟪u, M u⟫_ℝ = lam ∧ ⟪h, M u⟫_ℝ = 0 := by
  intro h u
  have h1 : ⟪h0, ep⟫_ℝ = 0 := by rw [real_inner_comm]; exact hep_h0
  have h2 : ⟪h0, em⟫_ℝ = 0 := by rw [real_inner_comm]; exact hem_h0
  have h3 : ⟪ep, em⟫_ℝ = 0 := by rw [real_inner_comm]; exact hem_ep
  have h4 : ⟪up, um⟫_ℝ = 0 := by rw [real_inner_comm]; exact hum_up
  have h5 : ⟪h0, up⟫_ℝ = 0 := by rw [real_inner_comm]; exact hup_h0
  have h6 : ⟪h0, um⟫_ℝ = 0 := by rw [real_inner_comm]; exact hum_h0
  have h7 : ⟪ep, up⟫_ℝ = 0 := by rw [real_inner_comm]; exact hup_ep
  have h8 : ⟪ep, um⟫_ℝ = 0 := by rw [real_inner_comm]; exact hum_ep
  have hm1 : ⟪h0, M ep⟫_ℝ = 0 := by rw [hM_symm]; exact hep_Mh0
  have hm2 : ⟪h0, M em⟫_ℝ = 0 := by rw [hM_symm]; exact hem_Mh0
  have hm3 : ⟪ep, M em⟫_ℝ = 0 := by rw [hM_symm]; exact hem_Mep
  have hm4 : ⟪up, M um⟫_ℝ = 0 := by rw [hM_symm]; exact hum_Mup
  have hm5 : ⟪h0, M up⟫_ℝ = 0 := by rw [hM_symm]; exact hup_Mh0
  have hm6 : ⟪h0, M um⟫_ℝ = 0 := by rw [hM_symm]; exact hum_Mh0
  have hm7 : ⟪ep, M up⟫_ℝ = 0 := by rw [hM_symm]; exact hup_Mep
  have hm8 : ⟪ep, M um⟫_ℝ = 0 := by rw [hM_symm]; exact hum_Mep
  have h_norm : ‖h‖ = 1 := by
    have hsq : ‖h‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [h]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h1, h2, h3, hep_h0, hem_h0, hem_ep]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hep_n, hem_n]
      have s1 : Real.sqrt ωp * (Real.sqrt ωp * 1 ^ 2) = ωp := by
        rw [one_pow, mul_one, Real.mul_self_sqrt hωp]
      have s2 : Real.sqrt ωm * (Real.sqrt ωm * 1 ^ 2) = ωm := by
        rw [one_pow, mul_one, Real.mul_self_sqrt hωm]
      rw [s1, s2]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg h) zero_le_one).mp hsq
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [u]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h4, hum_up]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hup_n, hum_n]
      have s1 : Real.sqrt αp * (Real.sqrt αp * 1 ^ 2) = αp := by
        rw [one_pow, mul_one, Real.mul_self_sqrt hαp]
      have s2 : Real.sqrt αm * (Real.sqrt αm * 1 ^ 2) = αm := by
        rw [one_pow, mul_one, Real.mul_self_sqrt hαm]
      rw [s1, s2]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp hsq
  have hhu : ⟪h, u⟫_ℝ = 0 := by
    dsimp only [h, u]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h5, h6, h7, h8, hem_up, hem_um]
    ring
  have hh_φ : ∀ j, ⟪h, φ j⟫_ℝ = ⟪h0, φ j⟫_ℝ := fun j => by
    dsimp only [h]
    simp only [inner_add_left, real_inner_smul_left, hep_φ j, hem_φ j]
    ring
  have hu_φ : ∀ j, ⟪u, φ j⟫_ℝ = 0 := fun j => by
    dsimp only [u]
    simp only [inner_add_left, real_inner_smul_left, hup_φ j, hum_φ j]
    ring
  have hh_M : ⟪h, M h⟫_ℝ = lam := by
    dsimp only [h]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hm1, hm2, hm3, hep_Mh0, hem_Mh0, hem_Mep]
    have s1 : Real.sqrt ωp * (Real.sqrt ωp * ⟪ep, M ep⟫_ℝ) = ωp * ⟪ep, M ep⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt hωp]
    have s2 : Real.sqrt ωm * (Real.sqrt ωm * ⟪em, M em⟫_ℝ) = ωm * ⟪em, M em⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt hωm]
    rw [s1, s2]
    linear_combination hω_mom + lam * hω_sum
  have hu_M : ⟪u, M u⟫_ℝ = lam := by
    dsimp only [u]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hm4, hum_Mup]
    have s1 : Real.sqrt αp * (Real.sqrt αp * ⟪up, M up⟫_ℝ) = αp * ⟪up, M up⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt hαp]
    have s2 : Real.sqrt αm * (Real.sqrt αm * ⟪um, M um⟫_ℝ) = αm * ⟪um, M um⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt hαm]
    rw [s1, s2]
    linear_combination hα_mom + lam * hα_sum
  have hhu_M : ⟪h, M u⟫_ℝ = 0 := by
    dsimp only [h, u]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hm5, hm6, hm7, hm8, hem_Mup, hem_Mum]
    ring
  exact ⟨h_norm, hu_norm, hhu, hh_φ, hu_φ, hh_M, hu_M, hhu_M⟩

private lemma four_subinterval_weights {r σ d μp μm νp νm : ℝ} (hr : 0 < r)
    (hσ : σ ≤ 1 / 5) (hd1 : -r * σ ≤ d) (hd2 : d ≤ r * σ)
    (hμp : r / 4 ≤ μp) (hμm : μm ≤ -r / 4) (hνp : r / 8 ≤ νp) (hνm : νm ≤ -r / 8) :
    ∃ ωp ωm αp αm : ℝ,
      0 ≤ ωp ∧ 0 ≤ ωm ∧ 0 ≤ αp ∧ 0 ≤ αm ∧
      ωp + ωm = 1 - σ ∧ μp * ωp + μm * ωm = -d ∧
      αp + αm = 1 ∧ νp * αp + νm * αm = 0 := by
  have hμ_den : 0 < μp - μm := by linarith
  have hν_den : 0 < νp - νm := by linarith
  refine ⟨(-d - μm * (1 - σ)) / (μp - μm), ((1 - σ) * μp + d) / (μp - μm),
    (-νm) / (νp - νm), νp / (νp - νm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine div_nonneg ?_ hμ_den.le
    have h1 : (r / 4) * (1 - σ) ≤ (-μm) * (1 - σ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · refine div_nonneg ?_ hμ_den.le
    have h1 : (r / 4) * (1 - σ) ≤ μp * (1 - σ) :=
      mul_le_mul_of_nonneg_right hμp (by linarith)
    nlinarith
  · exact div_nonneg (by linarith) hν_den.le
  · exact div_nonneg (by linarith) hν_den.le
  · field_simp [hμ_den.ne']; ring
  · field_simp [hμ_den.ne']; ring
  · field_simp [hν_den.ne']; ring
  · field_simp [hν_den.ne']; ring

/-- **General Lemma A.1 (`lem:subinterval`)** on any bounded measurable set `Λ` containing
`I = [λ - r, λ + r]` (`r > 0`, `volume Λ < ∞`). -/
theorem four_subinterval_band_interpolation {Λ : Set ℝ} (hΛ_meas : MeasurableSet Λ)
    (hΛ_fin : volume Λ < ∞) {R : ℝ} (hR : 0 ≤ R) (hΛ_bdd : ∀ t ∈ Λ, |t| ≤ R)
    {lam r : ℝ} (hr : 0 < r) (hI_sub : Set.Icc (lam - r) (lam + r) ⊆ Λ)
    {m : ℕ} (φ : Fin m → Lp ℝ 2 (volume.restrict Λ))
    {h0 : Lp ℝ 2 (volume.restrict Λ)}
    (hh0_span : h0 ∈ Submodule.span ℝ (Set.range φ))
    (hh0_supp : ∀ᵐ t ∂(volume.restrict Λ), t ∉ Set.Icc (lam - r) (lam + r) → h0 t = 0)
    (hσ : ‖h0‖ ^ 2 ≤ 1 / 5) :
    let μ := volume.restrict Λ
    let M_t : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
      mulOp id measurable_id.aestronglyMeasurable hR
        (by rw [ae_restrict_iff' hΛ_meas]; exact Filter.Eventually.of_forall hΛ_bdd)
    ∃ h u : Lp ℝ 2 μ,
      ‖h‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪h, u⟫_ℝ = 0 ∧
      (∀ j : Fin m, ⟪h, φ j⟫_ℝ = ⟪h0, φ j⟫_ℝ) ∧
      (∀ j : Fin m, ⟪u, φ j⟫_ℝ = 0) ∧
      ⟪h, M_t h⟫_ℝ = lam ∧ ⟪u, M_t u⟫_ℝ = lam ∧ ⟪h, M_t u⟫_ℝ = 0 ∧
      (∀ᵐ t ∂μ, t ∉ Set.Icc (lam - r) (lam + r) → h t = 0) ∧
      (∀ᵐ t ∂μ, t ∉ Set.Icc (lam - r) (lam + r) → u t = 0) := by
  intro μ M_t
  -- Stack `{φ j}` and `{M_t (φ j)}` into a `Fin (m + m)` family
  set g : Fin (m + m) → Lp ℝ 2 μ := fun s =>
    if h : (s : ℕ) < m then φ ⟨(s : ℕ), h⟩ else M_t (φ ⟨(s : ℕ) - m, by omega⟩)
  have hg_orth : ∀ f : Lp ℝ 2 μ, (∀ s : Fin (m + m), ⟪f, g s⟫_ℝ = 0) →
      (∀ j : Fin m, ⟪f, φ j⟫_ℝ = 0) ∧ (∀ j : Fin m, ⟪f, M_t (φ j)⟫_ℝ = 0) ∧
      ⟪f, h0⟫_ℝ = 0 ∧ ⟪f, M_t h0⟫_ℝ = 0 := by
    intro f hf
    have h1 : ∀ j : Fin m, ⟪f, φ j⟫_ℝ = 0 := fun j => by
      have := hf ⟨(j : ℕ), by omega⟩
      simpa [g, j.isLt] using this
    have h2 : ∀ j : Fin m, ⟪f, M_t (φ j)⟫_ℝ = 0 := fun j => by
      have := hf ⟨(j : ℕ) + m, by omega⟩
      have hnot : ¬ ((j : ℕ) + m < m) := by omega
      have hsub_eq : (⟨(j : ℕ) + m - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      simpa [g, hnot, hsub_eq] using this
    have h3_all : ∀ x ∈ Submodule.span ℝ (Set.range φ), ⟪f, x⟫_ℝ = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h1 j
      | zero => exact inner_zero_right f
      | add y z _ _ ihy ihz => rw [inner_add_right, ihy, ihz, add_zero]
      | smul a y _ ihy => rw [real_inner_smul_right, ihy, mul_zero]
    have h4_all : ∀ x ∈ Submodule.span ℝ (Set.range φ), ⟪f, M_t x⟫_ℝ = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h2 j
      | zero => rw [map_zero, inner_zero_right]
      | add y z _ _ ihy ihz => rw [map_add, inner_add_right, ihy, ihz, add_zero]
      | smul a y _ ihy => rw [map_smul, real_inner_smul_right, ihy, mul_zero]
    exact ⟨h1, h2, h3_all h0 hh0_span, h4_all h0 hh0_span⟩
  -- Four subintervals with disjoint interiors (intersections have measure 0)
  have hsub_em : Set.Icc (lam - 3 * r / 4) (lam - r / 4) ⊆ Λ :=
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hI_sub
  have hsub_ep : Set.Icc (lam + r / 4) (lam + 3 * r / 4) ⊆ Λ :=
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hI_sub
  have hsub_um : Set.Icc (lam - r / 4) (lam - r / 8) ⊆ Λ :=
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hI_sub
  have hsub_up : Set.Icc (lam + r / 8) (lam + r / 4) ⊆ Λ :=
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hI_sub
  obtain ⟨em, hem_norm, hem_g, hem_supp⟩ := exists_unit_orth_supported_Icc hΛ_fin (by linarith) hsub_em g
  obtain ⟨ep, hep_norm, hep_g, hep_supp⟩ := exists_unit_orth_supported_Icc hΛ_fin (by linarith) hsub_ep g
  obtain ⟨um, hum_norm, hum_g, hum_supp⟩ := exists_unit_orth_supported_Icc hΛ_fin (by linarith) hsub_um g
  obtain ⟨up, hup_norm, hup_g, hup_supp⟩ := exists_unit_orth_supported_Icc hΛ_fin (by linarith) hsub_up g
  obtain ⟨hem_φ, _, hem_h0, hem_Mh0⟩ := hg_orth em hem_g
  obtain ⟨hep_φ, _, hep_h0, hep_Mh0⟩ := hg_orth ep hep_g
  obtain ⟨hum_φ, _, hum_h0, hum_Mh0⟩ := hg_orth um hum_g
  obtain ⟨hup_φ, _, hup_h0, hup_Mh0⟩ := hg_orth up hup_g
  -- Helper: functions supported on `[a₁, b₁]` and `[a₂, b₂]` with `b₁ ≤ a₂` are orthogonal
  -- both in `L²` and under `M_t` (since `[a₁, b₁] ∩ [a₂, b₂] ⊆ {a₂}` has Lebesgue measure 0)
  have hdisj_orth : ∀ {a₁ b₁ a₂ b₂ : ℝ}, b₁ ≤ a₂ →
      ∀ {f₁ f₂ : Lp ℝ 2 μ},
      (∀ᵐ t ∂μ, t ∉ Set.Icc a₁ b₁ → f₁ t = 0) →
      (∀ᵐ t ∂μ, t ∉ Set.Icc a₂ b₂ → f₂ t = 0) →
      ⟪f₁, f₂⟫_ℝ = 0 ∧ ⟪f₁, M_t f₂⟫_ℝ = 0 := by
    intro a₁ b₁ a₂ b₂ hba f₁ f₂ hs₁ hs₂
    have hzero_pt : ∀ᵐ t ∂μ, t ≠ a₂ := by
      have hμ_sing : μ {a₂} = 0 :=
        le_antisymm (le_trans (Measure.restrict_le_self _) (by simp)) (bot_le)
      exact mem_ae_iff.mpr (by simp [hμ_sing])
    have hprod0 : ∀ᵐ t ∂μ, f₁ t * f₂ t = 0 := by
      filter_upwards [hs₁, hs₂, hzero_pt] with t h1 h2 hne
      by_cases ht1 : t ∈ Set.Icc a₁ b₁
      · have ht2 : t ∉ Set.Icc a₂ b₂ := fun ht2 => hne (le_antisymm (ht1.2.trans hba) ht2.1)
        rw [h2 ht2, mul_zero]
      · rw [h1 ht1, zero_mul]
    constructor
    · rw [L2.inner_def]
      have : ∫ t, ⟪f₁ t, f₂ t⟫_ℝ ∂μ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hprod0] with t ht
        change f₂ t * f₁ t = 0; linarith
      rw [this, integral_zero]
    · rw [L2.inner_def]
      have : ∫ t, ⟪f₁ t, (M_t f₂) t⟫_ℝ ∂μ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hprod0, mulOp_coeFn id _ hR _ f₂] with t ht hM
        change (M_t f₂) t * f₁ t = 0
        rw [hM]; dsimp only [id]
        calc t * f₂ t * f₁ t = t * (f₁ t * f₂ t) := by ring
          _ = 0 := by rw [ht, mul_zero]
      rw [this, integral_zero]
  have hM_symm : ∀ f₁ f₂ : Lp ℝ 2 μ, ⟪f₁, M_t f₂⟫_ℝ = ⟪f₂, M_t f₁⟫_ℝ := fun f₁ f₂ => by
    dsimp only [M_t]; rw [← mulOp_selfAdj, real_inner_comm]
  -- Pairwise orthogonality among `{em, ep, um, up}` (and under `M_t`)
  have ⟨hem_ep, hem_Mep⟩ := hdisj_orth (by linarith : lam - r / 4 ≤ lam + r / 4) hem_supp hep_supp
  have ⟨hem_um, hem_Mum⟩ := hdisj_orth (le_rfl : lam - r / 4 ≤ lam - r / 4) hem_supp hum_supp
  have ⟨hem_up, hem_Mup⟩ := hdisj_orth (by linarith : lam - r / 4 ≤ lam + r / 8) hem_supp hup_supp
  have ⟨hum_up, hum_Mup⟩ := hdisj_orth (by linarith : lam - r / 8 ≤ lam + r / 8) hum_supp hup_supp
  have ⟨hum_ep, hum_Mep⟩ := hdisj_orth (by linarith : lam - r / 8 ≤ lam + r / 4) hum_supp hep_supp
  have ⟨hup_ep, hup_Mep⟩ := hdisj_orth (le_rfl : lam + r / 4 ≤ lam + r / 4) hup_supp hep_supp
  -- Helper: interval moment enclosure for `⟪f, (M_t - lam • 1) f⟫_ℝ`
  have hmoment_bounds : ∀ {a b : ℝ} {f : Lp ℝ 2 μ},
      (∀ᵐ t ∂μ, t ∉ Set.Icc a b → f t = 0) →
      (a - lam) * ‖f‖ ^ 2 ≤ ⟪f, M_t f⟫_ℝ - lam * ‖f‖ ^ 2 ∧
      ⟪f, M_t f⟫_ℝ - lam * ‖f‖ ^ 2 ≤ (b - lam) * ‖f‖ ^ 2 := by
    intro a b f hsupp
    have hmid : ⟪f, M_t f⟫_ℝ - lam * ‖f‖ ^ 2 = ∫ t, (t - lam) * (f t * f t) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul,
        ← integral_sub (L2.integrable_inner f (M_t f)) ((L2.integrable_inner f f).const_mul lam)]
      refine integral_congr_ae ?_
      filter_upwards [mulOp_coeFn id _ hR _ f] with t hM
      change (M_t f) t * f t - lam * (f t * f t) = (t - lam) * (f t * f t)
      rw [hM]; dsimp only [id]; ring
    have hint_mid : Integrable (fun t => (t - lam) * (f t * f t)) μ := by
      refine ((L2.integrable_inner f (M_t f)).sub ((L2.integrable_inner f f).const_mul lam)).congr ?_
      filter_upwards [mulOp_coeFn id _ hR _ f] with t hM
      change (M_t f) t * f t - lam * (f t * f t) = (t - lam) * (f t * f t)
      rw [hM]; dsimp only [id]; ring
    have hnorm_int : ∀ c : ℝ, c * ‖f‖ ^ 2 = ∫ t, c * (f t * f t) ∂μ := fun c => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]; rfl
    rw [hmid]
    constructor
    · rw [hnorm_int (a - lam)]
      refine integral_mono_ae ((L2.integrable_inner f f).const_mul _) hint_mid ?_
      filter_upwards [hsupp] with t hs
      by_cases ht : t ∈ Set.Icc a b
      · exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (mul_self_nonneg _)
      · simp [hs ht]
    · rw [hnorm_int (b - lam)]
      refine integral_mono_ae hint_mid ((L2.integrable_inner f f).const_mul _) ?_
      filter_upwards [hsupp] with t hs
      by_cases ht : t ∈ Set.Icc a b
      · exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (mul_self_nonneg _)
      · simp [hs ht]
  -- Moment constants `σ, d, μ⁺, μ⁻, ν⁺, ν⁻`
  set σ := ‖h0‖ ^ 2
  set d := ⟪h0, M_t h0⟫_ℝ - lam * σ
  set μp := ⟪ep, M_t ep⟫_ℝ - lam
  set μm := ⟪em, M_t em⟫_ℝ - lam
  set νp := ⟪up, M_t up⟫_ℝ - lam
  set νm := ⟪um, M_t um⟫_ℝ - lam
  have hd_bnd : -r * σ ≤ d ∧ d ≤ r * σ := by
    have ⟨h1, h2⟩ := hmoment_bounds hh0_supp
    exact ⟨by linarith, by linarith⟩
  have hμp_bnd : r / 4 ≤ μp ∧ μp ≤ 3 * r / 4 := by
    have ⟨h1, h2⟩ := hmoment_bounds hep_supp
    rw [hep_norm, one_pow, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hμm_bnd : -3 * r / 4 ≤ μm ∧ μm ≤ -r / 4 := by
    have ⟨h1, h2⟩ := hmoment_bounds hem_supp
    rw [hem_norm, one_pow, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hνp_bnd : r / 8 ≤ νp ∧ νp ≤ r / 4 := by
    have ⟨h1, h2⟩ := hmoment_bounds hup_supp
    rw [hup_norm, one_pow, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hνm_bnd : -r / 4 ≤ νm ∧ νm ≤ -r / 8 := by
    have ⟨h1, h2⟩ := hmoment_bounds hum_supp
    rw [hum_norm, one_pow, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Weights `ω⁺, ω⁻ ≥ 0` and `α⁺, α⁻ ≥ 0`
  obtain ⟨ωp, ωm, αp, αm, hωp_nn, hωm_nn, hαp_nn, hαm_nn, hω_sum, hω_mom, hα_sum, hα_mom⟩ :=
    four_subinterval_weights hr hσ hd_bnd.1 hd_bnd.2 hμp_bnd.1 hμm_bnd.2 hνp_bnd.1 hνm_bnd.2
  -- Construct `h` and `u`
  set h : Lp ℝ 2 μ := h0 + Real.sqrt ωp • ep + Real.sqrt ωm • em
  set u : Lp ℝ 2 μ := Real.sqrt αp • up + Real.sqrt αm • um
  have ⟨h_norm, hu_norm, hhu, hh_φ, hu_φ, hh_M, hu_M, hhu_M⟩ :=
    hilbert_four_vec_combo M_t hM_symm φ h0 ep em up um
      hep_norm hem_norm hup_norm hum_norm
      hep_φ hem_φ hup_φ hum_φ
      hep_h0 hem_h0 hup_h0 hum_h0
      hep_Mh0 hem_Mh0 hup_Mh0 hum_Mh0
      hem_ep hem_Mep hem_um hem_Mum hem_up hem_Mup
      hum_up hum_Mup hum_ep hum_Mep hup_ep hup_Mep
      hωp_nn hωm_nn hαp_nn hαm_nn hω_sum hω_mom hα_sum hα_mom
  have hh_supp : ∀ᵐ t ∂μ, t ∉ Set.Icc (lam - r) (lam + r) → h t = 0 := by
    filter_upwards [Lp.coeFn_add (h0 + Real.sqrt ωp • ep) (Real.sqrt ωm • em),
      Lp.coeFn_add h0 (Real.sqrt ωp • ep),
      Lp.coeFn_smul (Real.sqrt ωp) ep, Lp.coeFn_smul (Real.sqrt ωm) em,
      hh0_supp, hep_supp, hem_supp] with t ha1 ha2 hs1 hs2 h0s heps hems ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs1 hs2
    have h1 : t ∉ Set.Icc (lam + r / 4) (lam + 3 * r / 4) := fun hmem =>
      ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 : t ∉ Set.Icc (lam - 3 * r / 4) (lam - r / 4) := fun hmem =>
      ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    change (h0 + Real.sqrt ωp • ep + Real.sqrt ωm • em) t = 0
    rw [ha1, ha2, hs1, hs2, h0s ht, heps h1, hems h2]; ring
  have hu_supp : ∀ᵐ t ∂μ, t ∉ Set.Icc (lam - r) (lam + r) → u t = 0 := by
    filter_upwards [Lp.coeFn_add (Real.sqrt αp • up) (Real.sqrt αm • um),
      Lp.coeFn_smul (Real.sqrt αp) up, Lp.coeFn_smul (Real.sqrt αm) um,
      hup_supp, hum_supp] with t ha hs1 hs2 hups hums ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs2
    have h1 : t ∉ Set.Icc (lam + r / 8) (lam + r / 4) := fun hmem =>
      ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h2 : t ∉ Set.Icc (lam - r / 4) (lam - r / 8) := fun hmem =>
      ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    change (Real.sqrt αp • up + Real.sqrt αm • um) t = 0
    rw [ha, hs1, hs2, hups h1, hums h2]; ring
  exact ⟨h, u, h_norm, hu_norm, hhu, hh_φ, hu_φ, hh_M, hu_M, hhu_M, hh_supp, hu_supp⟩

/-- **Lemma A.1 (`lem:subinterval`, Scalar four-subinterval band interpolation)** directly on
`L²([λ - r, λ + r], dt)`. -/
theorem scalar_four_subinterval_interpolation {lam r : ℝ} (hr : 0 < r)
    {m : ℕ} (φ : Fin m → Lp ℝ 2 (volume.restrict (Set.Icc (lam - r) (lam + r))))
    {h0 : Lp ℝ 2 (volume.restrict (Set.Icc (lam - r) (lam + r)))}
    (hh0_span : h0 ∈ Submodule.span ℝ (Set.range φ))
    (hσ : ‖h0‖ ^ 2 ≤ 1 / 5) :
    let μ := volume.restrict (Set.Icc (lam - r) (lam + r))
    ∃ h u : Lp ℝ 2 μ,
      ‖h‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪h, u⟫_ℝ = 0 ∧
      (∀ j : Fin m, ⟪h, φ j⟫_ℝ = ⟪h0, φ j⟫_ℝ) ∧
      (∀ j : Fin m, ⟪u, φ j⟫_ℝ = 0) ∧
      (∫ t, t * (h t) ^ 2 ∂μ = lam) ∧
      (∫ t, t * (u t) ^ 2 ∂μ = lam) ∧
      (∫ t, t * h t * u t ∂μ = 0) := by
  intro μ
  have hfin : volume (Set.Icc (lam - r) (lam + r)) < ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hR : 0 ≤ |lam| + r := add_nonneg (abs_nonneg lam) hr.le
  have hbdd : ∀ t ∈ Set.Icc (lam - r) (lam + r), |t| ≤ |lam| + r := fun t ht => by
    have h1 : |t - lam| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : |t| ≤ |t - lam| + |lam| := by simpa using abs_add_le (t - lam) lam
    linarith
  have hsupp : ∀ᵐ t ∂μ, t ∉ Set.Icc (lam - r) (lam + r) → h0 t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht hnot
    exact absurd ht hnot
  obtain ⟨h, u, hh1, hu1, hhu, hhφ, huφ, hhM, huM, hhuM, _, _⟩ :=
    four_subinterval_band_interpolation measurableSet_Icc hfin hR hbdd hr Set.Subset.rfl φ
      hh0_span hsupp hσ
  have hint_eq : ∀ f g : Lp ℝ 2 μ,
      ⟪f, mulOp id measurable_id.aestronglyMeasurable hR
        (by rw [ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall hbdd) g⟫_ℝ =
      ∫ t, t * f t * g t ∂μ := fun f g => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_coeFn id measurable_id.aestronglyMeasurable hR _ g] with t hM
    change (mulOp id _ hR _ g) t * f t = t * f t * g t
    rw [hM]; dsimp only [id]; ring
  refine ⟨h, u, hh1, hu1, hhu, hhφ, huφ, ?_, ?_, ?_⟩
  · have := (hint_eq h h).symm.trans hhM
    simpa [sq, mul_assoc] using this
  · have := (hint_eq u u).symm.trans huM
    simpa [sq, mul_assoc] using this
  · exact (hint_eq h u).symm.trans hhuM

end FourSubintervalLemma

/-! ### Section 4: Theorem 5.1, Corollary 5.2, and Remark 5.3 -/

section PlatoCaveTheorem

/-- Continuous linear map `x ↦ ∑ i, ⟪v i, x⟫ • h i` mapping orthonormal eigenvectors `v_i`
in `ℝ^N` to orthonormal vectors `h_i` in a Hilbert space `H`. -/
def orthFrameMap {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin N → EuclideanSpace ℝ (Fin N)) (hv : Orthonormal ℝ v)
    (h : Fin N → H) (hh : Orthonormal ℝ h) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] H := by
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] H :=
    { toFun := fun x => ∑ i : Fin N, ⟪v i, x⟫_ℝ • h i
      map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, real_inner_smul_right, mul_smul, ← Finset.smul_sum] }
  refine LinearMap.mkContinuous L 1 fun x => ?_
  have hsq : ‖L x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
    rw [one_mul, ← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin N, ⟪v i, x⟫_ℝ • h i, ∑ i : Fin N, ⟪v i, x⟫_ℝ • h i⟫_ℝ ≤ ‖x‖ ^ 2
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hlhs : (∑ i : Fin N, ∑ j : Fin N, ⟪v i, x⟫_ℝ * (⟪v j, x⟫_ℝ * ⟪h i, h j⟫_ℝ)) =
        ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hh.1 i, one_pow, mul_one]; ring
      · intro j _ hji; rw [hh.2 hji.symm, mul_zero, mul_zero]
      · simp
    rw [hlhs]
    -- Bessel's inequality for orthonormal `v` (in fact equality since `N = finrank`)
    have hbessel : ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h0 : 0 ≤ ‖x - ∑ i : Fin N, ⟪v i, x⟫_ℝ • v i‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq] at h0
      have hcross : ⟪x, ∑ i : Fin N, ⟪v i, x⟫_ℝ • v i⟫_ℝ = ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [real_inner_smul_right, real_inner_comm]; ring
      have hcross' : ⟪∑ i : Fin N, ⟪v i, x⟫_ℝ • v i, x⟫_ℝ = ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 := by
        rw [real_inner_comm]; exact hcross
      have hself : ⟪∑ i : Fin N, ⟪v i, x⟫_ℝ • v i, ∑ i : Fin N, ⟪v i, x⟫_ℝ • v i⟫_ℝ =
          ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            hv.1 i, one_pow, mul_one]; ring
        · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, hv.2 hji.symm,
            mul_zero, mul_zero]
        · simp
      linarith
    exact hbessel
  exact le_of_sq_le_sq hsq (by positivity)

/-- Adjoint of `orthFrameMap`: `y ↦ ∑ i, ⟪h i, y⟫ • v i`. -/
def orthFrameMapAdj {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin N → EuclideanSpace ℝ (Fin N)) (hv : Orthonormal ℝ v)
    (h : Fin N → H) (hh : Orthonormal ℝ h) :
    H →L[ℝ] EuclideanSpace ℝ (Fin N) := by
  let L : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun y => ∑ i : Fin N, ⟪h i, y⟫_ℝ • v i
      map_add' := fun y z => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, real_inner_smul_right, mul_smul, ← Finset.smul_sum] }
  refine LinearMap.mkContinuous L 1 fun y => ?_
  have hsq : ‖L y‖ ^ 2 ≤ (1 * ‖y‖) ^ 2 := by
    rw [one_mul, ← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin N, ⟪h i, y⟫_ℝ • v i, ∑ i : Fin N, ⟪h i, y⟫_ℝ • v i⟫_ℝ ≤ ‖y‖ ^ 2
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hlhs : (∑ i : Fin N, ∑ j : Fin N, ⟪h i, y⟫_ℝ * (⟪h j, y⟫_ℝ * ⟪v i, v j⟫_ℝ)) =
        ∑ i : Fin N, ⟪h i, y⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one]; ring
      · intro j _ hji; rw [hv.2 hji.symm, mul_zero, mul_zero]
      · simp
    rw [hlhs]
    have h0 : 0 ≤ ‖y - ∑ i : Fin N, ⟪h i, y⟫_ℝ • h i‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq] at h0
    have hcross : ⟪y, ∑ i : Fin N, ⟪h i, y⟫_ℝ • h i⟫_ℝ = ∑ i : Fin N, ⟪h i, y⟫_ℝ ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [real_inner_smul_right, real_inner_comm]; ring
    have hcross' : ⟪∑ i : Fin N, ⟪h i, y⟫_ℝ • h i, y⟫_ℝ = ∑ i : Fin N, ⟪h i, y⟫_ℝ ^ 2 := by
      rw [real_inner_comm]; exact hcross
    have hself : ⟪∑ i : Fin N, ⟪h i, y⟫_ℝ • h i, ∑ i : Fin N, ⟪h i, y⟫_ℝ • h i⟫_ℝ =
        ∑ i : Fin N, ⟪h i, y⟫_ℝ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hh.1 i, one_pow, mul_one]; ring
      · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, hh.2 hji.symm,
          mul_zero, mul_zero]
      · simp
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

lemma orthFrameMap_adjoint_eq {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Fin N → EuclideanSpace ℝ (Fin N)) (hv : Orthonormal ℝ v)
    (h : Fin N → H) (hh : Orthonormal ℝ h) :
    (orthFrameMap v hv h hh).adjoint = orthFrameMapAdj v hv h hh := by
  ext1 y
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪∑ i : Fin N, ⟪v i, x⟫_ℝ • h i, y⟫_ℝ = ⟪x, ∑ i : Fin N, ⟪h i, y⟫_ℝ • v i⟫_ℝ
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v i) x]; ring

/-- Continuous linear map on `EuclideanSpace ℝ (Fin N)` induced by an `N × N` matrix `A`. -/
def matCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y => by ext s; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext s; simp [Matrix.mulVec_smul] }
    ‖A‖
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
        rw [norm_toLp_sq, mul_pow]
        have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
          have := norm_toLp_sq x.ofLp
          simpa using this
        rw [hx]
        exact (l2_opNorm_le_iff_dotProduct (norm_nonneg A)).mp le_rfl x.ofLp
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg x)))

private lemma platos_cave_combine_JW {N k : ℕ} (hN : 0 < N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A_mat : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {A_star : H →L[ℝ] H}
    {E : Fin N → (H →L[ℝ] H)}
    {projA : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {φ : Fin (k + 1) → H}
    {c : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (J W : EuclideanSpace ℝ (Fin N) →L[ℝ] H)
    (hJJ : J.adjoint.comp J = 1) (hWW : W.adjoint.comp W = 1)
    (hJW : J.adjoint.comp W = 0) (hWJ : W.adjoint.comp J = 0)
    (hObs_J : ∀ j : Fin (k + 1), J.adjoint (φ j) = c • WithLp.toLp 2 (fun s => V s j))
    (hJAJ : J.adjoint.comp (A_star.comp J) = A_mat)
    (hWAW : W.adjoint.comp (A_star.comp W) = A_mat)
    (hJAW : J.adjoint.comp (A_star.comp W) = 0)
    (hWAJ : W.adjoint.comp (A_star.comp J) = 0)
    (hEJ : ∀ i : Fin N, (E i).comp J = J.comp (projA i))
    (hEW : ∀ i : Fin N, (E i).comp W = W.comp (projA i))
    (hJadjE : ∀ i : Fin N, J.adjoint.comp (E i) = (projA i).comp J.adjoint) :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] H,
      let D : H →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
      let P : H →L[ℝ] H := L.comp D
      L.adjoint.comp L = 1 ∧
      D.comp L = 1 ∧ P.comp P = P ∧
      ‖D‖ = c⁻¹ ∧ ‖P‖ = c⁻¹ ∧
      (∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j)) ∧
      (∀ j : Fin (k + 1), P (φ j) = L (WithLp.toLp 2 (fun s => V s j))) ∧
      L.adjoint.comp (A_star.comp L) = A_mat ∧
      D.comp (A_star.comp L) = A_mat ∧
      (∀ i : Fin N, (E i).comp L = L.comp (projA i)) ∧
      (∀ i : Fin N, D.comp (E i) = (projA i).comp D) ∧
      (∀ i : Fin N, P.comp (E i) = (E i).comp P) ∧
      (∀ i : Fin N, Set.range (P.comp (E i)) = Set.range (L.comp (projA i))) ∧
      (∀ i : Fin N, Set.range ((J.comp J.adjoint).comp (E i)) = Set.range (J.comp (projA i))) := by
  have h1c_nn : 0 ≤ 1 - c ^ 2 := by nlinarith [hc_pos, hc_lt1]
  set s_coef := Real.sqrt (1 - c ^ 2)
  have hs_sq : c ^ 2 + s_coef ^ 2 = 1 := by rw [Real.sq_sqrt h1c_nn]; ring
  set L : EuclideanSpace ℝ (Fin N) →L[ℝ] H := c • J + s_coef • W
  set D : H →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
  set P : H →L[ℝ] H := L.comp D
  have hL_adj : L.adjoint = c • J.adjoint + s_coef • W.adjoint := by
    ext1 y; refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪c • J x + s_coef • W x, y⟫_ℝ = ⟪x, c • J.adjoint y + s_coef • W.adjoint y⟫_ℝ
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hLL : L.adjoint.comp L = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hL_adj]
    have hJJx : J.adjoint (J x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJJ
    have hWWx : W.adjoint (W x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWW
    have hJWx : J.adjoint (W x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJW
    have hWJx : W.adjoint (J x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWJ
    change c • J.adjoint (c • J x + s_coef • W x) + s_coef • W.adjoint (c • J x + s_coef • W x) = x
    rw [map_add, map_smul, map_smul, hJJx, hJWx, smul_zero, add_zero,
      map_add, map_smul, map_smul, hWJx, hWWx, smul_zero, zero_add,
      smul_smul, smul_smul, ← add_smul]
    have : c * c + s_coef * s_coef = 1 := by linarith [hs_sq]
    rw [this, one_smul]
  have hDL : D.comp L = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply]
    have hJJx : J.adjoint (J x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJJ
    have hJWx : J.adjoint (W x) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJW
    change c⁻¹ • J.adjoint (c • J x + s_coef • W x) = x
    rw [map_add, map_smul, map_smul, hJJx, hJWx, smul_zero, add_zero, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hPP : P.comp P = P := by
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
      rw [h2, hJ_iso x0, hx0, mul_one] at h1
      exact h1
  have hD_norm : ‖D‖ = c⁻¹ := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), hJ_adj_norm, mul_one]
  have hP_norm : ‖P‖ = c⁻¹ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc_pos.le) fun y => ?_
      change ‖L (D y)‖ ≤ c⁻¹ * ‖y‖
      rw [hL_iso, ← hD_norm]; exact D.le_opNorm y
    · rw [← hD_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun y => ?_
      rw [← hL_iso (D y)]; exact P.le_opNorm y
  have hObs_D : ∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j) := fun j => by
    change c⁻¹ • J.adjoint (φ j) = _
    rw [hObs_J j, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hObs_P : ∀ j : Fin (k + 1), P (φ j) = L (WithLp.toLp 2 (fun s => V s j)) := fun j => by
    change L (D (φ j)) = _; rw [hObs_D j]
  have hLAL : L.adjoint.comp (A_star.comp L) = A_mat := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_adj]
    have h1 : J.adjoint (A_star (J x)) = A_mat x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAJ
    have h2 : W.adjoint (A_star (W x)) = A_mat x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWAW
    have h3 : J.adjoint (A_star (W x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAW
    have h4 : W.adjoint (A_star (J x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hWAJ
    change c • J.adjoint (A_star (c • J x + s_coef • W x)) +
      s_coef • W.adjoint (A_star (c • J x + s_coef • W x)) = A_mat x
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h3, smul_zero, add_zero,
      map_add, map_smul, map_smul, h4, h2, smul_zero, zero_add,
      smul_smul, smul_smul, ← add_smul]
    have : c * c + s_coef * s_coef = 1 := by linarith [hs_sq]
    rw [this, one_smul]
  have hDAL : D.comp (A_star.comp L) = A_mat := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 : J.adjoint (A_star (J x)) = A_mat x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAJ
    have h3 : J.adjoint (A_star (W x)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hJAW
    change c⁻¹ • J.adjoint (A_star (c • J x + s_coef • W x)) = A_mat x
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h3, smul_zero, add_zero,
      smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hEL : ∀ i : Fin N, (E i).comp L = L.comp (projA i) := fun i => by
    ext1 x
    have h1 : E i (J x) = J (projA i x) := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) (hEJ i)
    have h2 : E i (W x) = W (projA i x) := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) (hEW i)
    change E i (c • J x + s_coef • W x) = c • J (projA i x) + s_coef • W (projA i x)
    rw [map_add, map_smul, map_smul, h1, h2]
  have hDE : ∀ i : Fin N, D.comp (E i) = (projA i).comp D := fun i => by
    ext1 y
    have h1 : J.adjoint (E i y) = projA i (J.adjoint y) := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T y) (hJadjE i)
    change c⁻¹ • J.adjoint (E i y) = projA i (c⁻¹ • J.adjoint y)
    rw [h1, map_smul]
  have hPE : ∀ i : Fin N, P.comp (E i) = (E i).comp P := fun i => by
    dsimp only [P]
    rw [ContinuousLinearMap.comp_assoc, hDE i, ← ContinuousLinearMap.comp_assoc,
      ← hEL i, ContinuousLinearMap.comp_assoc]
  have hRange_PE : ∀ i : Fin N, Set.range (P.comp (E i)) = Set.range (L.comp (projA i)) := fun i => by
    ext y; constructor
    · rintro ⟨z, rfl⟩; refine ⟨D z, ?_⟩
      change L (projA i (D z)) = L (D (E i z))
      have h1 : D (E i z) = projA i (D z) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T z) (hDE i)
      rw [h1]
    · rintro ⟨x, rfl⟩; refine ⟨L x, ?_⟩
      change L (D (E i (L x))) = L (projA i x)
      have h1 : E i (L x) = L (projA i x) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) (hEL i)
      have h2 : D (L (projA i x)) = projA i x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (projA i x)) hDL
      rw [h1, h2]
  have hRange_JE : ∀ i : Fin N,
      Set.range ((J.comp J.adjoint).comp (E i)) = Set.range (J.comp (projA i)) := fun i => by
    ext y; constructor
    · rintro ⟨z, rfl⟩; refine ⟨J.adjoint z, ?_⟩
      change J (projA i (J.adjoint z)) = J (J.adjoint (E i z))
      have h1 : J.adjoint (E i z) = projA i (J.adjoint z) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T z) (hJadjE i)
      rw [h1]
    · rintro ⟨x, rfl⟩; refine ⟨J x, ?_⟩
      change J (J.adjoint (E i (J x))) = J (projA i x)
      have h1 : E i (J x) = J (projA i x) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) (hEJ i)
      have h2 : J.adjoint (J (projA i x)) = projA i x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (projA i x)) hJJ
      rw [h1, h2]
  exact ⟨L, hLL, hDL, hPP, hD_norm, hP_norm, hObs_D, hObs_P,
    hLAL, hDAL, hEL, hDE, hPE, hRange_PE, hRange_JE⟩

private lemma platos_cave_assemble {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {r c : ℝ} (hr : 0 < r) (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |hA.eigenvalues i - hA.eigenvalues j|)
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {φ : Fin (k + 1) → CaveSpace hA.eigenvalues r}
    {h u : Fin N → CaveSpace hA.eigenvalues r}
    (hh_norm : ∀ i, ‖h i‖ = 1) (hu_norm : ∀ i, ‖u i‖ = 1)
    (hhu : ∀ i, ⟪h i, u i⟫_ℝ = 0)
    (hh_φ : ∀ i j, ⟪h i, φ j⟫_ℝ = c * ((hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1) ⬝ᵥ fun s => V s j))
    (hh_A : ∀ i, ⟪h i, caveOp hA.eigenvalues hr (h i)⟫_ℝ = hA.eigenvalues i)
    (hu_A : ∀ i, ⟪u i, caveOp hA.eigenvalues hr (u i)⟫_ℝ = hA.eigenvalues i)
    (hhu_A : ∀ i, ⟪h i, caveOp hA.eigenvalues hr (u i)⟫_ℝ = 0)
    (hh_E : ∀ i, bandProj hA.eigenvalues hr i (h i) = h i)
    (hu_E : ∀ i, bandProj hA.eigenvalues hr i (u i) = u i) :
    let lam := hA.eigenvalues
    let A_star := caveOp lam hr
    let E := fun i : Fin N => bandProj lam hr i
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let projA : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      fun i => matCLM (Matrix.vecMulVec (v i).ofLp (v i).ofLp)
    ∃ J L : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r,
      let D : CaveSpace lam r →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
      let P : CaveSpace lam r →L[ℝ] CaveSpace lam r := L.comp D
      J.adjoint.comp J = 1 ∧ L.adjoint.comp L = 1 ∧
      D.comp L = 1 ∧ P.comp P = P ∧
      ‖D‖ = c⁻¹ ∧ ‖P‖ = c⁻¹ ∧
      (∀ j : Fin (k + 1), J.adjoint (φ j) = c • WithLp.toLp 2 (fun s => V s j)) ∧
      (∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j)) ∧
      (∀ j : Fin (k + 1), P (φ j) = L (WithLp.toLp 2 (fun s => V s j))) ∧
      J.adjoint.comp (A_star.comp J) = matCLM A ∧
      L.adjoint.comp (A_star.comp L) = matCLM A ∧
      D.comp (A_star.comp L) = matCLM A ∧
      (∀ i : Fin N, (E i).comp J = J.comp (projA i)) ∧
      (∀ i : Fin N, (E i).comp L = L.comp (projA i)) ∧
      (∀ i : Fin N, D.comp (E i) = (projA i).comp D) ∧
      (∀ i : Fin N, P.comp (E i) = (E i).comp P) ∧
      (∀ i : Fin N, Set.range (P.comp (E i)) = Set.range (L.comp (projA i))) ∧
      (∀ i : Fin N, Set.range ((J.comp J.adjoint).comp (E i)) = Set.range (J.comp (projA i))) := by
  intro lam A_star E UA v projA
  have hUA_L : UAᵀ * UA = 1 := specU_left hA
  have hUA_R : UA * UAᵀ = 1 := specU_right hA
  have hA_eq : A = UA * Matrix.diagonal lam * UAᵀ := specU_decomp hA
  have hv_dot : ∀ i j : Fin N, (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := fun i j => by
    change (UA *ᵥ Pi.single i 1) ⬝ᵥ (UA *ᵥ Pi.single j 1) = _
    rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec (M := UAᵀ) (N := UA), hUA_L, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hv_inner : ∀ i j : Fin N, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    have : ⟪v i, v j⟫_ℝ = (v i).ofLp ⬝ᵥ (v j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, hv_dot]
  have hv_orth : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => by dsimp only; rw [hv_inner, ite_eq_right (fun h => absurd h hij)]⟩
    have hsq : ‖v i‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hv_inner]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv_expand : ∀ x : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, ⟪v i, x⟫_ℝ • v i = x := by
    intro x; ext s
    have hcoord : ∀ i : Fin N, ⟪v i, x⟫_ℝ = (UAᵀ *ᵥ x.ofLp) i := fun i => by
      have : ⟪v i, x⟫_ℝ = (UA *ᵥ Pi.single i 1) ⬝ᵥ x.ofLp := by
        simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
    have h1 : (∑ i : Fin N, ⟪v i, x⟫_ℝ • v i).ofLp s = ((UA * UAᵀ) *ᵥ x.ofLp) s := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoord i]
      have hvi : (v i).ofLp s = UA s i := by simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hvi, mul_comm]; rfl
    rw [h1, hUA_R, Matrix.one_mulVec]
  have hv_eig : ∀ i : Fin N, matCLM A (v i) = lam i • v i := fun i => by
    ext s; change (A *ᵥ (UA *ᵥ Pi.single i 1)) s = lam i * (UA *ᵥ Pi.single i 1) s
    rw [real_symm_eigenvector_mulVec hUA_L hA_eq i]; rfl
  have hPi_apply : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin N)), projA i x = ⟪v i, x⟫_ℝ • v i := by
    intro i x; ext s
    change (Matrix.vecMulVec (v i).ofLp (v i).ofLp *ᵥ x.ofLp) s = ⟪v i, x⟫_ℝ * (v i).ofLp s
    have hinner : ⟪v i, x⟫_ℝ = (v i).ofLp ⬝ᵥ x.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hh_orth : Orthonormal ℝ h := ⟨hh_norm, fun i j hij => by
    dsimp only; rw [← hh_E i, ← hh_E j]; exact bandProj_orth hr hdisj hij (h i) (h j)⟩
  have hu_orth : Orthonormal ℝ u := ⟨hu_norm, fun i j hij => by
    dsimp only; rw [← hu_E i, ← hu_E j]; exact bandProj_orth hr hdisj hij (u i) (u j)⟩
  have hhu_all : ∀ i j : Fin N, ⟪h i, u j⟫_ℝ = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact hhu i
    · rw [← hh_E i, ← hu_E j]; exact bandProj_orth hr hdisj hij (h i) (u j)
  have hh_A_all : ∀ i j : Fin N, ⟪h i, A_star (h j)⟫_ℝ = if i = j then lam i else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact hh_A i
    · simp only [hij, ↓reduceIte]; rw [← hh_E i, ← hh_E j]
      have hcomm : A_star (E j (h j)) = E j (A_star (h j)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun T => T (h j)) (bandProj_comm_caveOp lam hr j)).symm
      rw [hcomm]; exact bandProj_orth hr hdisj hij (h i) (A_star (h j))
  have hu_A_all : ∀ i j : Fin N, ⟪u i, A_star (u j)⟫_ℝ = if i = j then lam i else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact hu_A i
    · simp only [hij, ↓reduceIte]; rw [← hu_E i, ← hu_E j]
      have hcomm : A_star (E j (u j)) = E j (A_star (u j)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun T => T (u j)) (bandProj_comm_caveOp lam hr j)).symm
      rw [hcomm]; exact bandProj_orth hr hdisj hij (u i) (A_star (u j))
  have hhu_A_all : ∀ i j : Fin N, ⟪h i, A_star (u j)⟫_ℝ = 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact hhu_A i
    · rw [← hh_E i, ← hu_E j]
      have hcomm : A_star (E j (u j)) = E j (A_star (u j)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun T => T (u j)) (bandProj_comm_caveOp lam hr j)).symm
      rw [hcomm]; exact bandProj_orth hr hdisj hij (h i) (A_star (u j))
  set J : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r := orthFrameMap v hv_orth h hh_orth
  set W : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r := orthFrameMap v hv_orth u hu_orth
  have hJ_adj : J.adjoint = orthFrameMapAdj v hv_orth h hh_orth :=
    orthFrameMap_adjoint_eq v hv_orth h hh_orth
  have hW_adj : W.adjoint = orthFrameMapAdj v hv_orth u hu_orth :=
    orthFrameMap_adjoint_eq v hv_orth u hu_orth
  have hJJ : J.adjoint.comp J = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hJ_adj]
    change ∑ i : Fin N, ⟪h i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • h j⟫_ℝ • v i = x
    have hsum : ∀ i : Fin N, ⟪h i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • h j⟫_ℝ = ⟪v i, x⟫_ℝ := fun i => by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hh_norm i, one_pow, mul_one]
      · intro j _ hji; rw [real_inner_smul_right, hh_orth.2 hji.symm, mul_zero]
      · simp
    simp_rw [hsum]; exact hv_expand x
  have hWW : W.adjoint.comp W = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hW_adj]
    change ∑ i : Fin N, ⟪u i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • u j⟫_ℝ • v i = x
    have hsum : ∀ i : Fin N, ⟪u i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • u j⟫_ℝ = ⟪v i, x⟫_ℝ := fun i => by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm i, one_pow, mul_one]
      · intro j _ hji; rw [real_inner_smul_right, hu_orth.2 hji.symm, mul_zero]
      · simp
    simp_rw [hsum]; exact hv_expand x
  have hJW : J.adjoint.comp W = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hJ_adj]
    change ∑ i : Fin N, ⟪h i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • u j⟫_ℝ • v i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    have : ∑ j : Fin N, ⟪h i, ⟪v j, x⟫_ℝ • u j⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, hhu_all i j, mul_zero]
    rw [this, zero_smul]
  have hWJ : W.adjoint.comp J = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hW_adj]
    change ∑ i : Fin N, ⟪u i, ∑ j : Fin N, ⟪v j, x⟫_ℝ • h j⟫_ℝ • v i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    have : ∑ j : Fin N, ⟪u i, ⟪v j, x⟫_ℝ • h j⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [real_inner_smul_right, real_inner_comm (h j) (u i), hhu_all j i, mul_zero]
    rw [this, zero_smul]
  have hObs_J : ∀ j : Fin (k + 1), J.adjoint (φ j) = c • WithLp.toLp 2 (fun r_i => V r_i j) := fun j => by
    rw [hJ_adj]
    change ∑ i : Fin N, ⟪h i, φ j⟫_ℝ • v i = c • WithLp.toLp 2 (fun r_i => V r_i j)
    have hinner_v : ∀ i : Fin N, (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1) ⬝ᵥ (fun r_i => V r_i j) =
        ⟪v i, WithLp.toLp 2 (fun r_i => V r_i j)⟫_ℝ := fun i => by
      change (UA *ᵥ Pi.single i 1) ⬝ᵥ (fun r_i => V r_i j) =
        ⟪WithLp.toLp 2 (UA *ᵥ Pi.single i 1), WithLp.toLp 2 (fun r_i => V r_i j)⟫_ℝ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hsum_eq : (∑ i : Fin N, ⟪h i, φ j⟫_ℝ • v i) =
        c • ∑ i : Fin N, ⟪v i, WithLp.toLp 2 (fun r_i => V r_i j)⟫_ℝ • v i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hh_φ i j, hinner_v i, smul_smul]
    rw [hsum_eq, hv_expand]
  have hJAJ : J.adjoint.comp (A_star.comp J) = matCLM A := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ_adj]
    change ∑ i : Fin N, ⟪h i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • h j)⟫_ℝ • v i = matCLM A x
    have hcoeff : ∀ i : Fin N, ⟪h i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • h j)⟫_ℝ =
        lam i * ⟪v i, x⟫_ℝ := fun i => by
      rw [map_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, real_inner_smul_right, hh_A_all i i]; simp only [↓reduceIte]; ring
      · intro j _ hji; rw [map_smul, real_inner_smul_right, hh_A_all i j, ite_eq_right (fun h => hji h.symm), mul_zero]
      · simp
    simp_rw [hcoeff]
    conv_rhs => rw [← hv_expand x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hv_eig i, smul_smul, mul_comm]
  have hWAW : W.adjoint.comp (A_star.comp W) = matCLM A := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hW_adj]
    change ∑ i : Fin N, ⟪u i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • u j)⟫_ℝ • v i = matCLM A x
    have hcoeff : ∀ i : Fin N, ⟪u i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • u j)⟫_ℝ =
        lam i * ⟪v i, x⟫_ℝ := fun i => by
      rw [map_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, real_inner_smul_right, hu_A_all i i]; simp only [↓reduceIte]; ring
      · intro j _ hji; rw [map_smul, real_inner_smul_right, hu_A_all i j, ite_eq_right (fun h => hji h.symm), mul_zero]
      · simp
    simp_rw [hcoeff]
    conv_rhs => rw [← hv_expand x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hv_eig i, smul_smul, mul_comm]
  have hJAW : J.adjoint.comp (A_star.comp W) = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ_adj]
    change ∑ i : Fin N, ⟪h i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • u j)⟫_ℝ • v i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum, inner_sum]
    have : ∑ j : Fin N, ⟪h i, A_star (⟪v j, x⟫_ℝ • u j)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_smul, real_inner_smul_right, hhu_A_all i j, mul_zero]
    rw [this, zero_smul]
  have hWAJ : W.adjoint.comp (A_star.comp J) = 0 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hW_adj]
    change ∑ i : Fin N, ⟪u i, A_star (∑ j : Fin N, ⟪v j, x⟫_ℝ • h j)⟫_ℝ • v i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum, inner_sum]
    have : ∑ j : Fin N, ⟪u i, A_star (⟪v j, x⟫_ℝ • h j)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [map_smul, real_inner_smul_right, ← caveOp_selfAdj, real_inner_comm (h j) (A_star (u i)),
          hhu_A_all j i, mul_zero]
    rw [this, zero_smul]
  have hEJ : ∀ i : Fin N, (E i).comp J = J.comp (projA i) := fun i => by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPi_apply i x]
    change E i (∑ j : Fin N, ⟪v j, x⟫_ℝ • h j) = ∑ j : Fin N, ⟪v j, ⟪v i, x⟫_ℝ • v i⟫_ℝ • h j
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hh_E i, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, hv_inner]; simp
      · intro j _ hji; rw [real_inner_smul_right, hv_inner, ite_eq_right hji, mul_zero, zero_smul]
      · simp
    · intro j _ hji
      rw [map_smul, ← hh_E j]
      have h0 : E i (E j (h j)) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T => T (h j)) (bandProj_comp_eq_zero hr hdisj hji.symm)
      rw [h0, smul_zero]
    · simp
  have hEW : ∀ i : Fin N, (E i).comp W = W.comp (projA i) := fun i => by
    ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPi_apply i x]
    change E i (∑ j : Fin N, ⟪v j, x⟫_ℝ • u j) = ∑ j : Fin N, ⟪v j, ⟪v i, x⟫_ℝ • v i⟫_ℝ • u j
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hu_E i, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, hv_inner]; simp
      · intro j _ hji; rw [real_inner_smul_right, hv_inner, ite_eq_right hji, mul_zero, zero_smul]
      · simp
    · intro j _ hji
      rw [map_smul, ← hu_E j]
      have h0 : E i (E j (u j)) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T => T (u j)) (bandProj_comp_eq_zero hr hdisj hji.symm)
      rw [h0, smul_zero]
    · simp
  have hJadjE : ∀ i : Fin N, J.adjoint.comp (E i) = (projA i).comp J.adjoint := fun i => by
    ext1 y; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ_adj, hPi_apply i]
    change ∑ j : Fin N, ⟪h j, E i y⟫_ℝ • v j = ⟪v i, ∑ j : Fin N, ⟪h j, y⟫_ℝ • v j⟫_ℝ • v i
    rw [Finset.sum_eq_single i]
    · rw [← bandProj_selfAdj, hh_E i, inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, hv_inner]; simp
      · intro j _ hji; rw [real_inner_smul_right, hv_inner, ite_eq_right (fun h => hji h.symm), mul_zero]
      · simp
    · intro j _ hji
      rw [← bandProj_selfAdj, ← hh_E j]
      have h0 : E i (E j (h j)) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T => T (h j)) (bandProj_comp_eq_zero hr hdisj hji.symm)
      rw [h0, inner_zero_left, zero_smul]
    · simp
  obtain ⟨L, hLL, hDL, hPP, hD_norm, hP_norm, hObs_D, hObs_P,
      hLAL, hDAL, hEL, hDE, hPE, hRange_PE, hRange_JE⟩ :=
    platos_cave_combine_JW hN hc_pos hc_lt1 J W hJJ hWW hJW hWJ
      hObs_J hJAJ hWAW hJAW hWAJ hEJ hEW hJadjE
  exact ⟨J, L, hJJ, hLL, hDL, hPP, hD_norm, hP_norm, hObs_J, hObs_D, hObs_P,
    hJAJ, hLAL, hDAL, hEJ, hEL, hDE, hPE, hRange_PE, hRange_JE⟩

/-- **Theorem 5.1 (`thm:plato`, Plato's Cave Theorem: universal scalar zero-leak realization)**:
For symmetric `A ∈ ℝ^{N×N}` (`N > 0`) with disjoint spectral bands `I_i = [λ_i - r, λ_i + r]`
(`0 < r`, `∀ i ≠ j, 2r < |λ_i - λ_j|`), the single FIXED scalar multiplication model
`(H_* = L²(Λ, dt), A_* f(t) = t f(t), E_i f = 1_{I_i} f)` has `‖A_*‖ = ‖A‖ + r` and,
for EVERY target matrix `V ∈ ℝ^{N × (k+1)}` and representing density `w` (`0 < w_min ≤ w ≤ w_max`)
with orthonormal recurrence polynomials `p_0, …, p_k` (`p_0 = 1`, `X p_j = ∑ s, T_under s j • p_s`),
admits:
- unit starting vector `b` and exact orthonormal Lanczos sequence `φ_j = p_j(A_*) b`,
- isometries `J, L : ℝ^N →L[ℝ] H_*`, scalar `c = 1 / √(5 max(1, max_i H_i)) ∈ (0, 1/√5]`,
- observation `D = c⁻¹ • J^*` (`D L = I_N`, `‖D‖ = ‖P‖ = c⁻¹`, `P = L D`, `P² = P`),
satisfying **all 12 identities eqs. (5.4)–(5.7)** simultaneously. -/
theorem platos_cave_theorem {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |hA.eigenvalues i - hA.eigenvalues j|)
    {α β : Fin k → ℝ}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {w : ℝ → ℝ} {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_meas : AEStronglyMeasurable w (caveMeasure hA.eigenvalues r))
    (hw_lo : ∀ t ∈ caveSet hA.eigenvalues r, w_min ≤ w t)
    (hw_hi : ∀ t ∈ caveSet hA.eigenvalues r, w t ≤ w_max)
    {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc =
      ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    (horth_w : ∀ j l : Fin (k + 1),
      ∫ t in caveSet hA.eigenvalues r, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0) :
    let lam := hA.eigenvalues
    let A_star := caveOp lam hr
    let E := fun i : Fin N => bandProj lam hr i
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let projA : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      fun i => matCLM (Matrix.vecMulVec (v i).ofLp (v i).ofLp)
    let G : Fin N → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i => bandGram lam r w p i
    let H_val : Fin N → ℝ := fun i =>
      let z := Vᵀ *ᵥ (v i).ofLp
      z ⬝ᵥ ((G i)⁻¹ *ᵥ z)
    let M_H : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) H_val)
    let c : ℝ := (Real.sqrt (5 * M_H))⁻¹
    -- Fixed-operator norm
    ‖A_star‖ = ‖A‖ + r ∧
    -- Positivity of bandwise Gram matrices and `c ∈ (0, 1/√5]`
    (∀ i : Fin N, (G i).PosDef) ∧
    (0 < c ∧ c ≤ (Real.sqrt 5)⁻¹) ∧
    -- Existence of run-dependent `(b, φ, J, L, D, P)` on the FIXED `(H_*, A_*, E_i)`
    ∃ (b : CaveSpace lam r) (φ : Fin (k + 1) → CaveSpace lam r)
      (J L : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r),
      let D : CaveSpace lam r →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
      let P : CaveSpace lam r →L[ℝ] CaveSpace lam r := L.comp D
      -- Exact orthonormal Lanczos sequence on `A_*`
      ‖b‖ = 1 ∧ φ 0 = b ∧ Orthonormal ℝ φ ∧
      (∀ j : Fin (k + 1), φ j = Polynomial.aeval A_star (p j) b) ∧
      (∀ j : Fin k, A_star (φ j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α β s j • φ s) ∧
      -- Isometries, right inverse, oblique projection, norms
      J.adjoint.comp J = 1 ∧ L.adjoint.comp L = 1 ∧
      D.comp L = 1 ∧ P.comp P = P ∧ ‖D‖ = c⁻¹ ∧ ‖P‖ = c⁻¹ ∧
      -- Eq. (5.4): observation
      (∀ j : Fin (k + 1), J.adjoint (φ j) = c • WithLp.toLp 2 (fun s => V s j)) ∧
      (∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j)) ∧
      (∀ j : Fin (k + 1), P (φ j) = L (WithLp.toLp 2 (fun s => V s j))) ∧
      -- Eq. (5.5): exact compressions
      J.adjoint.comp (A_star.comp J) = matCLM A ∧
      L.adjoint.comp (A_star.comp L) = matCLM A ∧
      D.comp (A_star.comp L) = matCLM A ∧
      -- Eq. (5.6): zero-leak band intertwining
      (∀ i : Fin N, (E i).comp J = J.comp (projA i)) ∧
      (∀ i : Fin N, (E i).comp L = L.comp (projA i)) ∧
      (∀ i : Fin N, D.comp (E i) = (projA i).comp D) ∧
      -- Eq. (5.7): projection commutation and bandwise ranges
      (∀ i : Fin N, P.comp (E i) = (E i).comp P) ∧
      (∀ i : Fin N, Set.range (P.comp (E i)) = Set.range (L.comp (projA i))) ∧
      (∀ i : Fin N, Set.range ((J.comp J.adjoint).comp (E i)) = Set.range (J.comp (projA i))) := by
  intro lam A_star E UA v projA G H_val M_H c
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set μ := caveMeasure lam r
  have hnorm_Astar : ‖A_star‖ = ‖A‖ + r := caveOp_norm_eq hN hA hr
  -- Step 1: Construct `b(t) = √(w(t))` and `φ_j(t) = p_j(t) √(w(t))` in `H_* = L²(Λ, dt)`
  have hw_nonneg : ∀ t ∈ caveSet lam r, 0 ≤ w t := fun t ht => hw_min.le.trans (hw_lo t ht)
  have hw_abs : ∀ t ∈ caveSet lam r, |w t| ≤ w_max := fun t ht => by
    rw [abs_of_nonneg (hw_nonneg t ht)]; exact hw_hi t ht
  have hw_max_nn : 0 ≤ w_max := le_trans (hw_min.le) (hw_lo (lam ⟨0, hN⟩)
    (Set.mem_iUnion.mpr ⟨⟨0, hN⟩, ⟨by linarith, by linarith⟩⟩)) |>.trans (hw_hi _
    (Set.mem_iUnion.mpr ⟨⟨0, hN⟩, ⟨by linarith, by linarith⟩⟩))
  have hb_mem : MemLp (fun t => Real.sqrt (w t)) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun t => Real.sqrt (w t)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hw_meas
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (integrable_const w_max).mono' (hmeas.pow 2) ?_
    rw [ae_restrict_iff' (measurableSet_caveSet lam r)]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (hw_nonneg t ht)]
    exact hw_hi t ht
  set b : CaveSpace lam r := hb_mem.toLp (fun t => Real.sqrt (w t))
  set φ : Fin (k + 1) → CaveSpace lam r := fun j => Polynomial.aeval A_star (p j) b
  have hφ_ae : ∀ j : Fin (k + 1), (φ j : ℝ → ℝ) =ᵐ[μ] fun t => (p j).eval t * Real.sqrt (w t) :=
    fun j => by
      filter_upwards [caveOp_aeval_coeFn lam hr (p j) b, MemLp.coeFn_toLp hb_mem] with t h1 h2
      rw [h1, h2]
  have hφ_inner : ∀ j l : Fin (k + 1), ⟪φ j, φ l⟫_ℝ = if j = l then 1 else 0 := fun j l => by
    rw [L2.inner_def, ← horth_w j l]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae j, hφ_ae l, ae_restrict_mem (measurableSet_caveSet lam r)] with t hj hl ht
    change (φ l) t * (φ j) t = (p j).eval t * (p l).eval t * w t
    rw [hj, hl]
    calc (p l).eval t * Real.sqrt (w t) * ((p j).eval t * Real.sqrt (w t))
        = (p j).eval t * (p l).eval t * (Real.sqrt (w t) * Real.sqrt (w t)) := by ring
      _ = (p j).eval t * (p l).eval t * w t := by rw [Real.mul_self_sqrt (hw_nonneg t ht)]
  have hφ_orth : Orthonormal ℝ φ := by
    refine ⟨fun j => ?_, fun j l hjl => by dsimp only; rw [hφ_inner, ite_eq_right (fun h => absurd h hjl)]⟩
    have hsq : ‖φ j‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hφ_inner]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hφ0 : φ 0 = b := by dsimp only [φ]; rw [hp0]; simp
  have hb_norm : ‖b‖ = 1 := by rw [← hφ0]; exact hφ_orth.1 0
  have hφ_rec : ∀ j : Fin k, A_star (φ j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α β s j • φ s :=
    fun j => by
      have h1 : A_star (φ j.castSucc) = Polynomial.aeval A_star (Polynomial.X * p j.castSucc) b := by
        dsimp only [φ]; rw [map_mul, Polynomial.aeval_X]; rfl
      rw [h1, hrec j, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]; rfl
  -- Step 2: Bandwise Gram matrices `G_i` are positive definite
  have hp_lin : LinearIndependent ℝ p := by
    have hint_cave : ∀ j l : Fin (k + 1),
        IntegrableOn (fun t => (p j).eval t * (p l).eval t * w t) (caveSet lam r) volume :=
      fun j l => by
        refine (L2.integrable_inner (φ j) (φ l)).congr ?_
        filter_upwards [hφ_ae j, hφ_ae l, ae_restrict_mem (measurableSet_caveSet lam r)] with t hj hl ht
        change (φ l) t * (φ j) t = (p j).eval t * (p l).eval t * w t
        rw [hj, hl]
        calc (p l).eval t * Real.sqrt (w t) * ((p j).eval t * Real.sqrt (w t))
            = (p j).eval t * (p l).eval t * (Real.sqrt (w t) * Real.sqrt (w t)) := by ring
          _ = (p j).eval t * (p l).eval t * w t := by rw [Real.mul_self_sqrt (hw_nonneg t ht)]
    exact linearIndependent_of_weighted_orthonormal hint_cave horth_w
  have hG_posDef : ∀ i : Fin N, (G i).PosDef := fun i => by
    have hsub_i : bandSet lam r i ⊆ caveSet lam r := Set.subset_iUnion (bandSet lam r) i
    exact bandGram_posDef hr hw_min i (hw_meas.mono_measure (Measure.restrict_mono hsub_i le_rfl))
      (fun t ht => hw_lo t (hsub_i ht)) (fun t ht => hw_hi t (hsub_i ht)) hp_lin
  have hG_inv_mul : ∀ i : Fin N, (G i)⁻¹ * G i = 1 := fun i => by
    let _ := (hG_posDef i).isUnit.invertible
    exact Matrix.inv_mul_of_invertible (G i)
  have hG_mul_inv : ∀ i : Fin N, G i * (G i)⁻¹ = 1 := fun i => by
    let _ := (hG_posDef i).isUnit.invertible
    exact Matrix.mul_inv_of_invertible (G i)
  have hG_inv_symm : ∀ i : Fin N, ((G i)⁻¹)ᵀ = (G i)⁻¹ := fun i => by
    rw [← conjTranspose_eq_transpose_real]; exact (hG_posDef i).inv.1.eq
  -- Step 3: Check `0 < c ≤ 1/√5` and `c² H_i ≤ 1/5`
  have hM_H_ge1 : 1 ≤ M_H := le_max_left _ _
  have hM_H_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one hM_H_ge1
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hc_le : c ≤ (Real.sqrt 5)⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by linarith))
  have hc_sq : c ^ 2 = (5 * M_H)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hHi_le : ∀ i : Fin N, H_val i ≤ M_H := fun i =>
    le_trans (Finset.le_sup' (f := H_val) (Finset.mem_univ i)) (le_max_right _ _)
  -- Step 4: Minimum-norm bandwise interpolant `h_i^0` and Lemma A.1 on each band `I_i`
  have hEφ_inner : ∀ (i : Fin N) (j l : Fin (k + 1)), ⟪E i (φ j), φ l⟫_ℝ = G i j l := fun i j l => by
    rw [L2.inner_def]
    have hsub_i : bandSet lam r i ⊆ caveSet lam r := Set.subset_iUnion (bandSet lam r) i
    have hLHS : ∫ t, ⟪(E i (φ j)) t, (φ l) t⟫_ℝ ∂μ =
        ∫ t, Set.indicator (bandSet lam r i) (fun t => (p j).eval t * (p l).eval t * w t) t ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [bandProj_coeFn lam hr i (φ j), hφ_ae j, hφ_ae l,
        ae_restrict_mem (measurableSet_caveSet lam r)] with t hE hj hl ht
      change (φ l) t * (E i (φ j)) t = _
      rw [hE, hj, hl]
      by_cases hti : t ∈ bandSet lam r i
      · rw [Set.indicator_of_mem hti, Set.indicator_of_mem hti, one_mul]
        calc (p l).eval t * Real.sqrt (w t) * ((p j).eval t * Real.sqrt (w t))
            = (p j).eval t * (p l).eval t * (Real.sqrt (w t) * Real.sqrt (w t)) := by ring
          _ = (p j).eval t * (p l).eval t * w t := by rw [Real.mul_self_sqrt (hw_nonneg t ht)]
      · simp [hti]
    rw [hLHS, integral_indicator (measurableSet_bandSet lam r i),
      Measure.restrict_restrict (measurableSet_bandSet lam r i), Set.inter_eq_left.mpr hsub_i]
    rfl
  have hex_band : ∀ i : Fin N, ∃ h u : CaveSpace lam r,
      ‖h‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪h, u⟫_ℝ = 0 ∧
      (∀ j : Fin (k + 1), ⟪h, φ j⟫_ℝ = c * ((v i).ofLp ⬝ᵥ fun s => V s j)) ∧
      (∀ j : Fin (k + 1), ⟪u, φ j⟫_ℝ = 0) ∧
      ⟪h, A_star h⟫_ℝ = lam i ∧ ⟪u, A_star u⟫_ℝ = lam i ∧ ⟪h, A_star u⟫_ℝ = 0 ∧
      E i h = h ∧ E i u = u := by
    intro i
    set z : Fin (k + 1) → ℝ := Vᵀ *ᵥ (v i).ofLp
    set a_coeff : Fin (k + 1) → ℝ := c • ((G i)⁻¹ *ᵥ z)
    set h0 : CaveSpace lam r := ∑ l : Fin (k + 1), a_coeff l • E i (φ l)
    have hh0_span : h0 ∈ Submodule.span ℝ (Set.range fun l : Fin (k + 1) => E i (φ l)) :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hh0_E : E i h0 = h0 := by
      dsimp only [h0]; rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      have hidem : E i (E i (φ l)) = E i (φ l) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (φ l)) (bandProj_idem lam hr i)
      rw [hidem]
    have hh0_supp : ∀ᵐ t ∂μ, t ∉ bandSet lam r i → h0 t = 0 := by
      rw [← hh0_E]
      filter_upwards [bandProj_coeFn lam hr i h0] with t hEt ht
      rw [hEt, Set.indicator_of_notMem ht, zero_mul]
    have hh0_φ : ∀ j : Fin (k + 1), ⟪h0, φ j⟫_ℝ = c * ((v i).ofLp ⬝ᵥ fun s => V s j) := fun j => by
      dsimp only [h0]
      rw [sum_inner]
      simp_rw [real_inner_smul_left, hEφ_inner i]
      have hsum_eq : ∑ l : Fin (k + 1), a_coeff l * G i l j = (G i *ᵥ a_coeff) j := by
        have hGs : (G i)ᵀ = G i := by rw [← conjTranspose_eq_transpose_real]; exact (hG_posDef i).1.eq
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hsym : G i l j = G i j l := by
          have := congrFun (congrFun hGs j) l; simpa [Matrix.transpose_apply] using this
        rw [hsym, mul_comm]
      rw [hsum_eq]
      dsimp only [a_coeff]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec (M := G i) (N := (G i)⁻¹), hG_mul_inv i,
        Matrix.one_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, z, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    have hh0_sq : ‖h0‖ ^ 2 = c ^ 2 * H_val i := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪h0, h0⟫_ℝ = ∑ l : Fin (k + 1), a_coeff l * ⟪h0, E i (φ l)⟫_ℝ := by
        conv_lhs => dsimp only [h0]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_right]
      have h2 : ∀ l : Fin (k + 1), ⟪h0, E i (φ l)⟫_ℝ = ⟪h0, φ l⟫_ℝ := fun l => by
        rw [← bandProj_selfAdj, hh0_E]
      rw [h1]
      simp_rw [h2, hh0_φ]
      have hz_eq : ∀ l : Fin (k + 1), (v i).ofLp ⬝ᵥ (fun s => V s l) = z l := fun l => by
        simp only [z, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hz_eq]
      have hdot : ∑ l : Fin (k + 1), a_coeff l * (c * z l) = c ^ 2 * (z ⬝ᵥ ((G i)⁻¹ *ᵥ z)) := by
        dsimp only [a_coeff]
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      exact hdot
    have hσ_le : ‖h0‖ ^ 2 ≤ 1 / 5 := by
      rw [hh0_sq, hc_sq]
      calc (5 * M_H)⁻¹ * H_val i ≤ (5 * M_H)⁻¹ * M_H :=
            mul_le_mul_of_nonneg_left (hHi_le i) (inv_nonneg.mpr (by linarith))
        _ = 1 / 5 := by field_simp [hM_H_pos.ne']
    have hΛ_bdd : ∀ t ∈ caveSet lam r, |t| ≤ maxAbsLam lam + r := fun t ht => by
      obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp ht
      have h1 : |t - lam i'| ≤ r := abs_le.mpr ⟨by linarith [hi'.1], by linarith [hi'.2]⟩
      have h2 : |lam i'| ≤ maxAbsLam lam := abs_lam_le_maxAbsLam lam i'
      have h3 : |t| ≤ |t - lam i'| + |lam i'| := by simpa using abs_add_le (t - lam i') (lam i')
      linarith
    obtain ⟨h, u, hh1, hu1, hhu, hh_Eφ, hu_Eφ, hh_M, hu_M, hhu_M, hh_supp, hu_supp⟩ :=
      four_subinterval_band_interpolation (measurableSet_caveSet lam r) (volume_caveSet_lt_top lam r)
        (add_nonneg (maxAbsLam_nonneg lam) hr.le) hΛ_bdd hr
        (Set.subset_iUnion (bandSet lam r) i) (fun l => E i (φ l)) hh0_span hh0_supp hσ_le
    have hh_E : E i h = h := bandProj_eq_self_of_ae_zero hr i hh_supp
    have hu_E : E i u = u := bandProj_eq_self_of_ae_zero hr i hu_supp
    refine ⟨h, u, hh1, hu1, hhu, ?_, ?_, hh_M, hu_M, hhu_M, hh_E, hu_E⟩
    · intro j
      calc ⟪h, φ j⟫_ℝ = ⟪E i h, φ j⟫_ℝ := by rw [hh_E]
        _ = ⟪h, E i (φ j)⟫_ℝ := bandProj_selfAdj lam hr i h (φ j)
        _ = ⟪h0, E i (φ j)⟫_ℝ := hh_Eφ j
        _ = ⟪E i h0, φ j⟫_ℝ := (bandProj_selfAdj lam hr i h0 (φ j)).symm
        _ = ⟪h0, φ j⟫_ℝ := by rw [hh0_E]
        _ = c * ((v i).ofLp ⬝ᵥ fun s => V s j) := hh0_φ j
    · intro j
      calc ⟪u, φ j⟫_ℝ = ⟪E i u, φ j⟫_ℝ := by rw [hu_E]
        _ = ⟪u, E i (φ j)⟫_ℝ := bandProj_selfAdj lam hr i u (φ j)
        _ = 0 := hu_Eφ j
  choose h u hh_norm hu_norm hhu hh_φ _hu_φ hh_A hu_A hhu_A hh_E hu_E using hex_band
  have hc_lt1 : c < 1 := lt_of_le_of_lt hc_le (by
    rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num))
  obtain ⟨J, L, hJJ, hLL, hDL, hPP, hD_norm, hP_norm, hObs_J, hObs_D, hObs_P,
      hJAJ, hLAL, hDAL, hEJ, hEL, hDE, hPE, hRange_PE, hRange_JE⟩ :=
    platos_cave_assemble hN hA hr hc_pos hc_lt1 hdisj hh_norm hu_norm hhu hh_φ hh_A hu_A hhu_A hh_E hu_E
  exact ⟨hnorm_Astar, hG_posDef, ⟨hc_pos, hc_le⟩, b, φ, J, L,
    hb_norm, hφ0, hφ_orth, fun _ => rfl, hφ_rec,
    hJJ, hLL, hDL, hPP, hD_norm, hP_norm,
    hObs_J, hObs_D, hObs_P,
    hJAJ, hLAL, hDAL,
    hEJ, hEL, hDE,
    hPE, hRange_PE, hRange_JE⟩

/-- **Corollary 5.2 (`cor:plato-props`, Intertwining residuals and zero-leak Ritz shadows)**:
Under the structural identities of Theorem 5.1 (`E_i J = J Π_i`, `E_i L = L Π_i`,
`D = c⁻¹ J^*`, `D E_i = Π_i D`, `‖D‖ = c⁻¹`, and isometries `J, L`):
1. `‖A_* J - J A‖ ≤ r`, `‖A_* L - L A‖ ≤ r`, and `‖D A_* - A D‖ ≤ r / c`.
2. For `φ_j` satisfying `A_* φ_j = ∑ s, T_under s j • φ_s` and `D φ_j = V(:,j)` with
   physical residual `A V_k = V T_under + F_hat`: `(A D - D A_*) φ_j = F_hat(:,j)`.
3. Band shadow collinearity: every `z ∈ H_*` satisfies `D (E_i z) ∈ span {v_i}`.
4. Zero-leak Ritz shadow bound **eq. (5.9)**: if `‖(A_* - θ I) ψ‖ ≤ ζ` and
   `s_i > 0` separates `θ` from `Λ \ I_i` (`∀ j ≠ i, ∀ t ∈ I_j, s_i ≤ |t - θ|`), then
   `‖(I - E_i) ψ‖ ≤ ζ / s_i` and (for `D ψ ≠ 0`) `sin ∠(D ψ, v_i) ≤ ζ / (c s_i ‖D ψ‖)`. -/
theorem platos_cave_intertwining_and_ritz {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |hA.eigenvalues i - hA.eigenvalues j|)
    {J L : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace hA.eigenvalues r}
    {c : ℝ} (hc : 0 < c)
    (hJ_iso : ∀ x, ‖J x‖ = ‖x‖) (hL_iso : ∀ x, ‖L x‖ = ‖x‖)
    (hEJ : ∀ i : Fin N, (bandProj hA.eigenvalues hr i).comp J =
      J.comp (matCLM (Matrix.vecMulVec (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1)
        (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1))))
    (hEL : ∀ i : Fin N, (bandProj hA.eigenvalues hr i).comp L =
      L.comp (matCLM (Matrix.vecMulVec (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1)
        (hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1)))) :
    let lam := hA.eigenvalues
    let A_star := caveOp lam hr
    let E := fun i : Fin N => bandProj lam hr i
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let D : CaveSpace lam r →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
    -- (1) Intertwining bounds
    ‖A_star.comp J - J.comp (matCLM A)‖ ≤ r ∧
    ‖A_star.comp L - L.comp (matCLM A)‖ ≤ r ∧
    ‖D.comp A_star - (matCLM A).comp D‖ ≤ r / c ∧
    -- (2) Local residual intertwining
    (∀ {α β : Fin k → ℝ} {φ : Fin (k + 1) → CaveSpace lam r}
      {V : Matrix (Fin N) (Fin (k + 1)) ℝ} {F_hat : Matrix (Fin N) (Fin k) ℝ},
      (∀ j : Fin k, A_star (φ j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α β s j • φ s) →
      (∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j)) →
      (∀ j : Fin k, A *ᵥ (fun s => V s j.castSucc) =
        (∑ s : Fin (k + 1), tridiagUnder α β s j • (fun r => V r s)) + (fun s => F_hat s j)) →
      ∀ j : Fin k, ((matCLM A).comp D - D.comp A_star) (φ j.castSucc) =
        WithLp.toLp 2 (fun s => F_hat s j)) ∧
    -- (3) Band shadow collinearity
    (∀ (i : Fin N) (z : CaveSpace lam r), D (E i z) ∈ Submodule.span ℝ {v i}) ∧
    -- (4) Zero-leak Ritz shadow bound eq. (5.9)
    (∀ (i : Fin N) (ψ : CaveSpace lam r) (θ ζ si : ℝ),
      0 < si →
      ‖A_star ψ - θ • ψ‖ ≤ ζ →
      (∀ j : Fin N, j ≠ i → ∀ t ∈ bandSet lam r j, si ≤ |t - θ|) →
      ‖ψ - E i ψ‖ ≤ ζ / si ∧
      (0 < ‖D ψ‖ →
        ‖WithLp.toLp 2 ((1 - Matrix.vecMulVec (v i).ofLp (v i).ofLp) *ᵥ (‖D ψ‖⁻¹ • (D ψ).ofLp))‖ ≤
          ζ / (c * si * ‖D ψ‖))) := by
  intro lam A_star E UA v D
  have hUA_L : UAᵀ * UA = 1 := specU_left hA
  have hUA_R : UA * UAᵀ = 1 := specU_right hA
  have hA_eq : A = UA * Matrix.diagonal lam * UAᵀ := specU_decomp hA
  set projA : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun i => matCLM (Matrix.vecMulVec (v i).ofLp (v i).ofLp)
  have hPi_apply : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin N)), projA i x = ⟪v i, x⟫_ℝ • v i := by
    intro i x; ext s
    change (Matrix.vecMulVec (v i).ofLp (v i).ofLp *ᵥ x.ofLp) s = ⟪v i, x⟫_ℝ * (v i).ofLp s
    have hinner : ⟪v i, x⟫_ℝ = (v i).ofLp ⬝ᵥ x.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hv_inner : ∀ i j : Fin N, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    have : ⟪v i, v j⟫_ℝ = (UA *ᵥ Pi.single i 1) ⬝ᵥ (UA *ᵥ Pi.single j 1) := by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, mulVec_dotProduct_transpose, Matrix.mulVec_mulVec (M := UAᵀ) (N := UA),
      hUA_L, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hv_expand : ∀ x : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, ⟪v i, x⟫_ℝ • v i = x := by
    intro x; ext s
    have hcoord : ∀ i : Fin N, ⟪v i, x⟫_ℝ = (UAᵀ *ᵥ x.ofLp) i := fun i => by
      have : ⟪v i, x⟫_ℝ = (UA *ᵥ Pi.single i 1) ⬝ᵥ x.ofLp := by
        simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [this, mulVec_dotProduct_transpose]; simp [dotProduct, Pi.single_apply]
    have h1 : (∑ i : Fin N, ⟪v i, x⟫_ℝ • v i).ofLp s = ((UA * UAᵀ) *ᵥ x.ofLp) s := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoord i]
      have hvi : (v i).ofLp s = UA s i := by
        simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hvi, mul_comm]; rfl
    rw [h1, hUA_R, Matrix.one_mulVec]
  have hv_norm_sq : ∀ x : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := fun x => by
    conv_rhs => rw [← hv_expand x, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hv_inner]; simp only [↓reduceIte, mul_one]; ring
    · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, hv_inner,
        ite_eq_right (fun h => hji h.symm), mul_zero, mul_zero]
    · simp
  have hv_eig : ∀ i : Fin N, matCLM A (v i) = lam i • v i := fun i => by
    ext s
    change (A *ᵥ (UA *ᵥ Pi.single i 1)) s = lam i * (UA *ᵥ Pi.single i 1) s
    rw [real_symm_eigenvector_mulVec hUA_L hA_eq i]; rfl
  -- Helper: any band-intertwining isometry `K` obeys `‖A_* K - K A‖ ≤ r`
  have hInter_iso : ∀ (K : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r),
      (∀ x, ‖K x‖ = ‖x‖) →
      (∀ i : Fin N, (E i).comp K = K.comp (projA i)) →
      ‖A_star.comp K - K.comp (matCLM A)‖ ≤ r := by
    intro K hK_iso hEK
    refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun x => ?_
    have hsplit : (A_star.comp K - K.comp (matCLM A)) x =
        ∑ i : Fin N, ⟪v i, x⟫_ℝ • (A_star (K (v i)) - lam i • K (v i)) := by
      change A_star (K x) - K (matCLM A x) = _
      conv_lhs => rw [← hv_expand x]
      rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, hv_eig i, map_smul, map_smul, ← smul_sub]
    have hE_Kvi : ∀ i : Fin N, E i (K (v i)) = K (v i) := fun i => by
      have h1 : E i (K (v i)) = K (projA i (v i)) := congrArg (fun T => T (v i)) (hEK i)
      rw [h1, hPi_apply i (v i), hv_inner]; simp
    have hE_term : ∀ i : Fin N, E i (A_star (K (v i)) - lam i • K (v i)) =
        A_star (K (v i)) - lam i • K (v i) := fun i => by
      rw [map_sub, map_smul, hE_Kvi i]
      have hcomm : E i (A_star (K (v i))) = A_star (E i (K (v i))) := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T => T (K (v i))) (bandProj_comm_caveOp lam hr i)
      rw [hcomm, hE_Kvi i]
    have hsq : ‖(A_star.comp K - K.comp (matCLM A)) x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      rw [hsplit, ← real_inner_self_eq_norm_sq, sum_inner]
      have horth_sum : (∑ i : Fin N, ⟪⟪v i, x⟫_ℝ • (A_star (K (v i)) - lam i • K (v i)),
          ∑ j : Fin N, ⟪v j, x⟫_ℝ • (A_star (K (v j)) - lam j • K (v j))⟫_ℝ) =
          ∑ i : Fin N, ⟪v i, x⟫_ℝ ^ 2 * ‖A_star (K (v i)) - lam i • K (v i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
        · intro j _ hji
          rw [real_inner_smul_left, real_inner_smul_right, ← hE_term i, ← hE_term j,
            bandProj_orth hr hdisj hji.symm, mul_zero, mul_zero]
        · simp
      rw [horth_sum, mul_pow, ← hv_norm_sq x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hterm_le : ‖A_star (K (v i)) - lam i • K (v i)‖ ≤ r := by
        have h1 := caveOp_sub_lam_norm_le_of_band hr i (hE_Kvi i)
        have hvi1 : ‖v i‖ = 1 := by
          have hsq : ‖v i‖ ^ 2 = 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, hv_inner]; simp
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
        rwa [hK_iso (v i), hvi1, mul_one] at h1
      have hterm_sq : ‖A_star (K (v i)) - lam i • K (v i)‖ ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hterm_le 2
      have := mul_le_mul_of_nonneg_left hterm_sq (sq_nonneg ⟪v i, x⟫_ℝ)
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hr.le (norm_nonneg x))
  have hInterJ : ‖A_star.comp J - J.comp (matCLM A)‖ ≤ r := hInter_iso J hJ_iso hEJ
  have hInterL : ‖A_star.comp L - L.comp (matCLM A)‖ ≤ r := hInter_iso L hL_iso hEL
  -- Adjoint bound `‖D A_* - A D‖ ≤ r / c`
  have hA_sa : ∀ x y : EuclideanSpace ℝ (Fin N), ⟪matCLM A x, y⟫_ℝ = ⟪x, matCLM A y⟫_ℝ := fun x y => by
    have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_real]; exact hA.eq
    simp only [matCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm y.ofLp, dotProduct_comm _ x.ofLp, mulVec_dotProduct_transpose, hAt]
  have hInterD : ‖D.comp A_star - (matCLM A).comp D‖ ≤ r / c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr.le hc.le) fun z => ?_
    by_cases hz0 : ‖(D.comp A_star - (matCLM A).comp D) z‖ = 0
    · rw [hz0]; positivity
    set w := (D.comp A_star - (matCLM A).comp D) z
    have hinner : ⟪w, w⟫_ℝ = c⁻¹ * ⟪(A_star.comp J - J.comp (matCLM A)) w, z⟫_ℝ := by
      have hw_eq : w = c⁻¹ • (J.adjoint (A_star z) - matCLM A (J.adjoint z)) := by
        dsimp only [w, D]; change c⁻¹ • J.adjoint (A_star z) - matCLM A (c⁻¹ • J.adjoint z) = _
        rw [map_smul, ← smul_sub]
      conv_lhs => arg 3; rw [hw_eq]
      rw [real_inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
        ← caveOp_selfAdj, ← hA_sa, ContinuousLinearMap.adjoint_inner_right, ← inner_sub_left]
      rfl
    have hsq : ‖w‖ ^ 2 ≤ (r / c) * ‖w‖ * ‖z‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      calc c⁻¹ * ⟪(A_star.comp J - J.comp (matCLM A)) w, z⟫_ℝ
          ≤ c⁻¹ * (‖(A_star.comp J - J.comp (matCLM A)) w‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hc.le)
        _ ≤ c⁻¹ * ((‖A_star.comp J - J.comp (matCLM A)‖ * ‖w‖) * ‖z‖) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ((A_star.comp J - J.comp (matCLM A)).le_opNorm w)
                (norm_nonneg z)) (inv_nonneg.mpr hc.le)
        _ ≤ c⁻¹ * ((r * ‖w‖) * ‖z‖) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInterJ (norm_nonneg w))
                (norm_nonneg z)) (inv_nonneg.mpr hc.le)
        _ = (r / c) * ‖w‖ * ‖z‖ := by ring
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz0)
    nlinarith
  -- Band intertwining for `D`: `D (E i z) = projA i (D z)`
  have hPi_sa : ∀ (i : Fin N) (x y : EuclideanSpace ℝ (Fin N)), ⟪projA i x, y⟫_ℝ = ⟪x, projA i y⟫_ℝ := by
    intro i x y
    rw [hPi_apply i x, hPi_apply i y, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (v i) x, real_inner_comm x (v i)]
    ring
  have hDE : ∀ (i : Fin N) (z : CaveSpace lam r), D (E i z) = projA i (D z) := by
    intro i z
    refine ext_inner_left ℝ fun x => ?_
    change ⟪x, c⁻¹ • J.adjoint (E i z)⟫_ℝ = ⟪x, projA i (c⁻¹ • J.adjoint z)⟫_ℝ
    rw [real_inner_smul_right, map_smul, real_inner_smul_right, ← hPi_sa i,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← bandProj_selfAdj]
    have h1 : E i (J x) = J (projA i x) := congrArg (fun T => T x) (hEJ i)
    rw [h1]
  -- Operator norm bound `‖D‖ ≤ c⁻¹`
  have hD_norm_le : ‖D‖ ≤ c⁻¹ := by
    have hJ_le1 : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [hJ_iso x, one_mul]
    have hJadj_le1 : ‖J.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ_le1
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    calc c⁻¹ * ‖J.adjoint‖ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hJadj_le1 (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _
  refine ⟨hInterJ, hInterL, hInterD, ?_, ?_, ?_⟩
  · -- (2) Local residual intertwining `(A D - D A_*) φ_j = F_hat(:,j)`
    intro α β φ V F_hat hrec_φ hObs_φ hrec_V j
    change matCLM A (D (φ j.castSucc)) - D (A_star (φ j.castSucc)) = _
    rw [hObs_φ j.castSucc, hrec_φ j, map_sum]
    have hsum : ∑ s : Fin (k + 1), D (tridiagUnder α β s j • φ s) =
        WithLp.toLp 2 (∑ s : Fin (k + 1), tridiagUnder α β s j • fun r => V r s) := by
      ext r
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, hObs_φ s]; rfl
    rw [hsum]
    ext r
    change (A *ᵥ fun s => V s j.castSucc) r -
      (∑ s : Fin (k + 1), tridiagUnder α β s j • fun t => V t s) r = F_hat r j
    rw [hrec_V j]
    simp
  · -- (3) Band shadow collinearity `D (E i z) ∈ span {v i}`
    intro i z
    rw [hDE i z, hPi_apply i (D z)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · -- (4) Zero-leak Ritz shadow bound eq. (5.9)
    intro i ψ θ ζ si hsi hres hsep
    have hζ_nn : 0 ≤ ζ := (norm_nonneg _).trans hres
    have hOut : ‖ψ - E i ψ‖ ≤ ζ / si := by
      have hsq : (si * ‖ψ - E i ψ‖) ^ 2 ≤ ζ ^ 2 := by
        have hstep : si ^ 2 * ‖ψ - E i ψ‖ ^ 2 ≤ ‖A_star ψ - θ • ψ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
            ← integral_const_mul]
          refine integral_mono_ae ((L2.integrable_inner _ _).const_mul (si ^ 2))
            (L2.integrable_inner _ _) ?_
          filter_upwards [Lp.coeFn_sub ψ (E i ψ), bandProj_coeFn lam hr i ψ,
            Lp.coeFn_sub (A_star ψ) (θ • ψ), caveOp_coeFn lam hr ψ, Lp.coeFn_smul θ ψ,
            ae_restrict_mem (measurableSet_caveSet lam r)] with t hsubE hE hsubA hA_t hsm ht_mem
          change si ^ 2 * ((ψ - E i ψ) t * (ψ - E i ψ) t) ≤
            (A_star ψ - θ • ψ) t * (A_star ψ - θ • ψ) t
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsubE hsubA hsm
          rw [hsubE, hE, hsubA, hA_t, hsm]
          by_cases hti : t ∈ bandSet lam r i
          · rw [Set.indicator_of_mem hti, one_mul, sub_self, mul_zero, mul_zero]
            exact mul_self_nonneg _
          · rw [Set.indicator_of_notMem hti, zero_mul, sub_zero]
            obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_mem
            have hji : j ≠ i := fun heq => hti (heq ▸ htj)
            have hsi_sq : si ^ 2 ≤ (t - θ) ^ 2 := by
              rw [← sq_abs (t - θ)]
              exact pow_le_pow_left₀ hsi.le (hsep j hji t htj) 2
            calc si ^ 2 * (ψ t * ψ t) ≤ (t - θ) ^ 2 * (ψ t * ψ t) :=
                  mul_le_mul_of_nonneg_right hsi_sq (mul_self_nonneg _)
              _ = (t * ψ t - θ * ψ t) * (t * ψ t - θ * ψ t) := by ring
        calc (si * ‖ψ - E i ψ‖) ^ 2 = si ^ 2 * ‖ψ - E i ψ‖ ^ 2 := by ring
          _ ≤ ‖A_star ψ - θ • ψ‖ ^ 2 := hstep
          _ ≤ ζ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hres 2
      have hmul := le_of_sq_le_sq hsq hζ_nn
      exact (le_div_iff₀ hsi).mpr (by linarith)
    refine ⟨hOut, fun hDψ_pos => ?_⟩
    have hproj_eq : WithLp.toLp 2 ((1 - Matrix.vecMulVec (v i).ofLp (v i).ofLp) *ᵥ (D ψ).ofLp) =
        D (ψ - E i ψ) := by
      rw [map_sub, hDE i ψ]
      ext s
      change ((1 - Matrix.vecMulVec (v i).ofLp (v i).ofLp) *ᵥ (D ψ).ofLp) s =
        (D ψ).ofLp s - (Matrix.vecMulVec (v i).ofLp (v i).ofLp *ᵥ (D ψ).ofLp) s
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    have hscale : WithLp.toLp 2 ((1 - Matrix.vecMulVec (v i).ofLp (v i).ofLp) *ᵥ
        (‖D ψ‖⁻¹ • (D ψ).ofLp)) = ‖D ψ‖⁻¹ • D (ψ - E i ψ) := by
      rw [Matrix.mulVec_smul]
      change ‖D ψ‖⁻¹ • WithLp.toLp 2 ((1 - Matrix.vecMulVec (v i).ofLp (v i).ofLp) *ᵥ (D ψ).ofLp) = _
      rw [hproj_eq]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDψ_pos)]
    calc ‖D ψ‖⁻¹ * ‖D (ψ - E i ψ)‖
        ≤ ‖D ψ‖⁻¹ * (‖D‖ * ‖ψ - E i ψ‖) :=
          mul_le_mul_of_nonneg_left (D.le_opNorm _) (inv_nonneg.mpr hDψ_pos.le)
      _ ≤ ‖D ψ‖⁻¹ * (c⁻¹ * (ζ / si)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hD_norm_le hOut (norm_nonneg _) (inv_nonneg.mpr hc.le))
            (inv_nonneg.mpr hDψ_pos.le)
      _ = ζ / (c * si * ‖D ψ‖) := by field_simp [hc.ne', hsi.ne', hDψ_pos.ne']

/-- **Remark 5.3 (`rem:plato-optimality`, Fixed-density `√5` optimality eq. (5.10))**:
For fixed target `V ∈ ℝ^{N × m}` and any real Hilbert space `H` with self-adjoint idempotent
band projections `E_1, …, E_N`, vectors `φ_1, …, φ_m ∈ H` whose bandwise Gram matrices
`G_i(j, l) = ⟪E_i φ_j, E_i φ_l⟫` are positive definite, and `H_i = z_iᵀ G_i⁻¹ z_i`
(`z_i = Vᵀ v_i`):
1. Every bounded zero-leak observation `D : H →L[ℝ] ℝ^N` satisfying `D φ_j = V(:, j)`,
   `v_iᵀ D = v_iᵀ D E_i`, and admitting an isometric right inverse `L` (`D L = I_N`,
   `‖L x‖ = ‖x‖`) obeys `M ≤ ‖D‖`, where `M = max(1, max_i √H_i)`.
2. Theorem 5.1's attained observation norm `c_s⁻¹ = √(5 max(1, max_i H_i))` satisfies
   `c_s⁻¹ = √5 * M` (eq. (5.10)), within a universal factor `√5` of optimal. -/
theorem platos_cave_sqrt5_optimality {N m : ℕ} (hN : 0 < N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin N → EuclideanSpace ℝ (Fin N)} (hv_norm : ∀ i, ‖v i‖ = 1)
    {E : Fin N → (H →L[ℝ] H)}
    (_hE_idem : ∀ i, (E i).comp (E i) = E i)
    (_hE_sa : ∀ i (x y : H), ⟪E i x, y⟫_ℝ = ⟪x, E i y⟫_ℝ)
    {φ : Fin m → H}
    {V : Matrix (Fin N) (Fin m) ℝ}
    {G : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hG_def : ∀ (i : Fin N) (j l : Fin m), G i j l = ⟪E i (φ j), E i (φ l)⟫_ℝ)
    (hG_pd : ∀ i : Fin N, (G i).PosDef)
    {D : H →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {L : EuclideanSpace ℝ (Fin N) →L[ℝ] H}
    (hDL : D.comp L = 1)
    (hL_iso : ∀ x, ‖L x‖ = ‖x‖)
    (hObs : ∀ j : Fin m, D (φ j) = WithLp.toLp 2 (fun s => V s j))
    (hIso : ∀ (i : Fin N) (x : H), ⟪v i, D x⟫_ℝ = ⟪v i, D (E i x)⟫_ℝ) :
    let H_val : Fin N → ℝ := fun i =>
      let z := Vᵀ *ᵥ (v i).ofLp
      z ⬝ᵥ ((G i)⁻¹ *ᵥ z)
    let M : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i => Real.sqrt (H_val i))
    let M_H : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) H_val)
    M ≤ ‖D‖ ∧ Real.sqrt (5 * M_H) = Real.sqrt 5 * M := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  intro H_val M M_H
  have h1_le_D : 1 ≤ ‖D‖ := by
    have hx := D.le_opNorm (L (v ⟨0, hN⟩))
    have hDLx : D (L (v ⟨0, hN⟩)) = v ⟨0, hN⟩ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (v ⟨0, hN⟩)) hDL
    rw [hDLx, hL_iso, hv_norm ⟨0, hN⟩, mul_one] at hx
    exact hx
  have hHi_nn : ∀ i : Fin N, 0 ≤ H_val i := fun i => by
    have hinv_psd := (hG_pd i).inv.posSemidef
    simpa [H_val] using hinv_psd.dotProduct_mulVec_nonneg (Vᵀ *ᵥ (v i).ofLp)
  have hsqrt_le_D : ∀ i : Fin N, Real.sqrt (H_val i) ≤ ‖D‖ := by
    intro i
    set z : Fin m → ℝ := Vᵀ *ᵥ (v i).ofLp
    set w : Fin m → ℝ := (G i)⁻¹ *ᵥ z
    set ψ : H := ∑ j : Fin m, w j • E i (φ j)
    have hG_mul_inv : G i * (G i)⁻¹ = 1 := by
      let _ := (hG_pd i).isUnit.invertible
      exact Matrix.mul_inv_of_invertible (G i)
    have hGw : G i *ᵥ w = z := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec (M := G i) (N := (G i)⁻¹), hG_mul_inv, Matrix.one_mulVec]
    have hψ_sq : ‖ψ‖ ^ 2 = H_val i := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [ψ]
      rw [sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← hG_def i]
      have h1 : (∑ j : Fin m, ∑ l : Fin m, w j * (w l * G i j l)) = w ⬝ᵥ (G i *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hGw, dotProduct_comm]
    have hψ_norm : ‖ψ‖ = Real.sqrt (H_val i) := by
      rw [← hψ_sq, Real.sqrt_sq (norm_nonneg ψ)]
    have hinner_Dψ : ⟪v i, D ψ⟫_ℝ = H_val i := by
      have hEψ : ψ = E i (∑ j : Fin m, w j • φ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
      rw [hEψ, ← hIso i, map_sum, inner_sum]
      have hterm : ∀ j : Fin m, ⟪v i, D (w j • φ j)⟫_ℝ = z j * w j := fun j => by
        rw [map_smul, real_inner_smul_right, hObs j]
        have hdot : ⟪v i, WithLp.toLp 2 (fun s => V s j)⟫_ℝ = z j := by
          simp only [z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
            Matrix.transpose_apply, star_trivial]
        rw [hdot, mul_comm]
      simp_rw [hterm]
      rfl
    have hcs : H_val i ≤ ‖D‖ * Real.sqrt (H_val i) := by
      calc H_val i = ⟪v i, D ψ⟫_ℝ := hinner_Dψ.symm
        _ ≤ ‖v i‖ * ‖D ψ‖ := real_inner_le_norm _ _
        _ = ‖D ψ‖ := by rw [hv_norm i, one_mul]
        _ ≤ ‖D‖ * ‖ψ‖ := D.le_opNorm ψ
        _ = ‖D‖ * Real.sqrt (H_val i) := by rw [hψ_norm]
    by_cases h0 : H_val i = 0
    · rw [h0, Real.sqrt_zero]; exact norm_nonneg D
    · have hpos : 0 < Real.sqrt (H_val i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hHi_nn i) (Ne.symm h0))
      have hsq : Real.sqrt (H_val i) * Real.sqrt (H_val i) = H_val i := Real.mul_self_sqrt (hHi_nn i)
      nlinarith
  have hM_le : M ≤ ‖D‖ := max_le h1_le_D (Finset.sup'_le _ _ fun i _ => hsqrt_le_D i)
  have hM_sq : M ^ 2 = M_H := by
    have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (H_val i)) ^ 2 =
        Finset.univ.sup' Finset.univ_nonempty H_val := by
      apply le_antisymm
      · have hle : Finset.univ.sup' Finset.univ_nonempty (fun i => Real.sqrt (H_val i)) ≤
            Real.sqrt (Finset.univ.sup' Finset.univ_nonempty H_val) :=
          Finset.sup'_le _ _ fun i _ =>
            Real.sqrt_le_sqrt (Finset.le_sup' (f := H_val) (Finset.mem_univ i))
        have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Real.sqrt (H_val i)) :=
          le_trans (Real.sqrt_nonneg _)
            (Finset.le_sup' (f := fun i => Real.sqrt (H_val i)) (Finset.mem_univ ⟨0, hN⟩))
        have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty H_val :=
          le_trans (hHi_nn ⟨0, hN⟩) (Finset.le_sup' (f := H_val) (Finset.mem_univ ⟨0, hN⟩))
        calc (Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (H_val i)) ^ 2
            ≤ (Real.sqrt (Finset.univ.sup' Finset.univ_nonempty H_val)) ^ 2 :=
              pow_le_pow_left₀ hnn hle 2
          _ = Finset.univ.sup' Finset.univ_nonempty H_val := Real.sq_sqrt hsup_nn
      · refine Finset.sup'_le _ _ fun i _ => ?_
        have h1 : Real.sqrt (H_val i) ≤
            Finset.univ.sup' Finset.univ_nonempty fun j => Real.sqrt (H_val j) :=
          Finset.le_sup' (f := fun j => Real.sqrt (H_val j)) (Finset.mem_univ i)
        calc H_val i = (Real.sqrt (H_val i)) ^ 2 := (Real.sq_sqrt (hHi_nn i)).symm
          _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j => Real.sqrt (H_val j)) ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    dsimp only [M, M_H]
    rw [← hsup_eq]
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Real.sqrt (H_val i)) :=
      le_trans (Real.sqrt_nonneg _)
        (Finset.le_sup' (f := fun i => Real.sqrt (H_val i)) (Finset.mem_univ ⟨0, hN⟩))
    rcases le_total 1 (Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (H_val i)) with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith : (1 : ℝ) ≤ _)]
    · rw [max_eq_left h, one_pow, max_eq_left (by nlinarith : _ ≤ (1 : ℝ))]
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ⟨hM_le, ?_⟩
  rw [← hM_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_nn]

end PlatoCaveTheorem

end

end PlatosCave
