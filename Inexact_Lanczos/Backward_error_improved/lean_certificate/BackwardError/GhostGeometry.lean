module

public import BackwardError.LowerBounds

/-!
# GhostGeometry (Section 5.1: Lemma 5.1, Theorems 5.2–5.3, Corollary 5.4, Remark 5.5, eqs. (5.1)–(5.6))

Simultaneous cluster lifting into the fixed core `(H₀, A₀, {E_i^{(0)}})` for both scalar Lanczos
(`p_next = 1`, `Z_C = ζ_Cᵀ`) and variable-block Lanczos (`p_next = p_{j+1}`, `Z_C = B_j ι_jᵀ Y_C`,
Theorem 6.1(iii)):

1. **Operator Hilbert–Schmidt / Frobenius norm** `opFrobNorm` on finite-rank maps
   `EuclideanSpace ℝ (Fin r) →L[ℝ] H`.
2. **Lemma 5.1 (`lemma_lifted_trapping`, eqs. (5.1)–(5.3))**:
   - scalar Ritz localization `specDist sd (θ ℓ) ≤ α + ζ_ℓ` and `λ_1 - α ≤ θ_ℓ ≤ λ_s + α`,
   - norm-independent lifted core trapping `‖(I - E_i^{(0)}) Ψ_C‖_2 ≤ η_C`,
   - Frobenius trapping `ε_C := ‖(I - E_i^{(0)}) Ψ_C‖_F ≤ η_{C,F}` whenever `γ_i(C) > 0`.
3. **Theorem 5.2 (`theorem_rank_collapse`, eqs. (5.4)–(5.5))**:
   - orthogonal splitting `X_C = X_C^{core} + ΔX_C`, `rank(X_C^{core}) ≤ m_i`,
   - spectral bound `‖ΔX_C‖_2 ≤ ‖D‖ η_C`,
   - two-branch Frobenius bound `‖ΔX_C‖_F ≤ min {‖D‖ η_{C,F}, (‖F_j Y_C‖_F + ‖Z_C‖_F) / γ_i(C)}`,
   - rank collapse `σ_{m_i+1}(X_C) ≤ ‖ΔX_C‖_2 ≤ ‖D‖ η_C` for `r > m_i`.
4. **Theorem 5.3 (`theorem_bright_dark`)**:
   - lifted bright/dark subspace decomposition `L_C = ran Ψ_C`, `L_dark = ker(Π_i D|_{L_C})`,
     `L_bright = L_C ∩ L_darkᗮ`, `dim L_bright ≤ m_i`, `dim L_dark ≥ r - m_i`,
   - dark-state residual, core-trapping, and annihilation bounds `‖D ψ‖ ≤ ‖D‖ η_C`.
5. **Corollary 5.4 (`corollary_svd_extract`, eq. (5.6))**:
   - computable leading `m_i` left singular vector extraction `‖(I - Π_i) U_{m_i}‖_2 ≤ ‖ΔX_C‖_2 / σ_{m_i}(X_C)`,
   - simple-eigenvalue (`m_i = 1`) specialization: `X_C = v_i c_Cᵀ + ΔX_C`,
     `‖c_C‖² ≤ σ_1(X_C)² ≤ ‖c_C‖² + ‖ΔX_C‖²`, unique unit bright state `ψ_bright = Ψ_C (c_C / ‖c_C‖)`,
     component decomposition `x_ℓ = ‖c_C‖ ⟪ψ_ℓ, ψ_bright⟫ v_i + Δx_ℓ`, and `u_1` sine bound.
6. **Remark 5.5 (`remark_ghost_birth`)**:
   - degenerate perturbation core-alignment bound `‖(I - E_i^{(0)}) E_i(A)‖_2 ≤ 2α / g_i` and
     `‖(I - Π_i) D E_i(A)‖_2 ≤ 2α ‖D‖ / g_i`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal

namespace BackwardError

noncomputable section

section OperatorFrobeniusNorm

lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  rw [← norm_toLp_sq]; exact sq_nonneg _

lemma l2_opNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← matCLM_norm, ← matCLM_norm A, ← matCLM_norm B, ← matCLM_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Standard basis vector `e_ℓ` in `EuclideanSpace ℝ (Fin r)`. -/
def stdBasisVec {r : ℕ} (ℓ : Fin r) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (Pi.single ℓ (1 : ℝ))

lemma stdBasisVec_norm {r : ℕ} (ℓ : Fin r) : ‖stdBasisVec ℓ‖ = 1 := by
  have hsq : ‖stdBasisVec ℓ‖ ^ 2 = 1 ^ 2 := by
    rw [stdBasisVec, norm_toLp_sq, dotProduct_self_eq_sum_sq]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma stdBasisVec_inner {r : ℕ} (i j : Fin r) :
    ⟪stdBasisVec i, stdBasisVec j⟫_ℝ = if i = j then 1 else 0 := by
  simp only [stdBasisVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · simp

lemma eq_sum_stdBasisVec {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    x = ∑ ℓ : Fin r, x.ofLp ℓ • stdBasisVec ℓ := by
  ext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stdBasisVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

/-- Squared Hilbert–Schmidt / Frobenius norm of a finite-column linear operator `f : ℝ^r →L H`. -/
def opFrobNormSq {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) : ℝ :=
  ∑ ℓ : Fin r, ‖f (stdBasisVec ℓ)‖ ^ 2

/-- Hilbert–Schmidt / Frobenius norm `‖f‖_F = (∑_ℓ ‖f e_ℓ‖²)^{1/2}`. -/
def opFrobNorm {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) : ℝ :=
  Real.sqrt (opFrobNormSq f)

lemma opFrobNormSq_nonneg {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) : 0 ≤ opFrobNormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma opFrobNorm_nonneg {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) : 0 ≤ opFrobNorm f :=
  Real.sqrt_nonneg _

lemma opFrobNorm_sq {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) : (opFrobNorm f) ^ 2 = opFrobNormSq f :=
  Real.sq_sqrt (opFrobNormSq_nonneg f)

lemma opFrobNormSq_matCLM {N r : ℕ} (X : Matrix (Fin N) (Fin r) ℝ) :
    opFrobNormSq (matCLM X) = frobNormSq X := by
  unfold opFrobNormSq frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [stdBasisVec, matCLM_apply, norm_toLp_sq, dotProduct_self_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma opFrobNorm_matCLM {N r : ℕ} (X : Matrix (Fin N) (Fin r) ℝ) :
    opFrobNorm (matCLM X) = frobNorm X := by
  unfold opFrobNorm frobNorm
  rw [opFrobNormSq_matCLM]

lemma opFrobNorm_comp_le {r : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H₁) :
    opFrobNorm (T.comp f) ≤ ‖T‖ * opFrobNorm f := by
  have hsq : opFrobNormSq (T.comp f) ≤ (‖T‖ * opFrobNorm f) ^ 2 := by
    rw [mul_pow, opFrobNorm_sq, opFrobNormSq, opFrobNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have h := T.le_opNorm (f (stdBasisVec ℓ))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa [ContinuousLinearMap.comp_apply, mul_pow] using h2
  rw [opFrobNorm]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg T) (opFrobNorm_nonneg f), hsq⟩

lemma opFrobNormSq_comp_isometry_left {r : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {V : H₁ →L[ℝ] H₂} (hV : ∀ x, ‖V x‖ = ‖x‖)
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H₁) :
    opFrobNormSq (V.comp f) = opFrobNormSq f := by
  unfold opFrobNormSq
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [ContinuousLinearMap.comp_apply, hV]

lemma opFrobNorm_comp_isometry_left {r : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {V : H₁ →L[ℝ] H₂} (hV : ∀ x, ‖V x‖ = ‖x‖)
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H₁) :
    opFrobNorm (V.comp f) = opFrobNorm f := by
  unfold opFrobNorm
  rw [opFrobNormSq_comp_isometry_left hV]

lemma opFrobNormSq_isometry {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : EuclideanSpace ℝ (Fin r) →L[ℝ] H} (hf : ∀ x, ‖f x‖ = ‖x‖) :
    opFrobNormSq f = (r : ℝ) := by
  unfold opFrobNormSq
  simp [hf, stdBasisVec_norm]

/-- Minkowski / triangle inequality on finite nonnegative real tuples. -/
lemma sqrt_sum_add_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i : ι, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : ι, (a i) ^ 2) + Real.sqrt (∑ i : ι, (b i) ^ 2) := by
  set A := Real.sqrt (∑ i : ι, (a i) ^ 2)
  set B := Real.sqrt (∑ i : ι, (b i) ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hcs : ∑ i : ι, a i * b i ≤ A * B := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hAB : (A * B) ^ 2 = (∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← hAB] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg hA_nn hB_nn)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hA_nn hB_nn, ?_⟩
  have hexp : ∑ i : ι, (a i + b i) ^ 2 =
      (∑ i : ι, (a i) ^ 2) + 2 * (∑ i : ι, a i * b i) + (∑ i : ι, (b i) ^ 2) := by
    calc ∑ i : ι, (a i + b i) ^ 2
        = ∑ i : ι, ((a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : ι, (a i) ^ 2) + (∑ i : ι, 2 * (a i * b i)) + (∑ i : ι, (b i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : ι, (a i) ^ 2) + 2 * (∑ i : ι, a i * b i) + (∑ i : ι, (b i) ^ 2) := by
          rw [Finset.mul_sum]
  have hA2 : A ^ 2 = ∑ i : ι, (a i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∑ i : ι, (b i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn : 0 ≤ ∑ i : ι, a i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
  nlinarith

lemma opFrobNorm_add_le {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    opFrobNorm (f + g) ≤ opFrobNorm f + opFrobNorm g := by
  unfold opFrobNorm opFrobNormSq
  have h1 : ∑ ℓ : Fin r, ‖(f + g) (stdBasisVec ℓ)‖ ^ 2 ≤
      ∑ ℓ : Fin r, (‖f (stdBasisVec ℓ)‖ + ‖g (stdBasisVec ℓ)‖) ^ 2 := by
    refine Finset.sum_le_sum fun ℓ _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f (stdBasisVec ℓ)) (g (stdBasisVec ℓ))) 2
  exact (Real.sqrt_le_sqrt h1).trans
    (sqrt_sum_add_sq_le _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

lemma opFrobNorm_smul {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    opFrobNorm (c • f) = |c| * opFrobNorm f := by
  unfold opFrobNorm opFrobNormSq
  have h : ∑ ℓ : Fin r, ‖(c • f) (stdBasisVec ℓ)‖ ^ 2 =
      |c| ^ 2 * ∑ ℓ : Fin r, ‖f (stdBasisVec ℓ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

lemma opFrobNorm_neg {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    opFrobNorm (-f) = opFrobNorm f := by
  unfold opFrobNorm opFrobNormSq
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => by simp

lemma opFrobNorm_sub_le {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    opFrobNorm (f - g) ≤ opFrobNorm f + opFrobNorm g := by
  rw [sub_eq_add_neg]
  exact (opFrobNorm_add_le f (-g)).trans_eq (by rw [opFrobNorm_neg])

lemma opNorm_le_opFrobNorm {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    ‖f‖ ≤ opFrobNorm f := by
  refine ContinuousLinearMap.opNorm_le_bound f (opFrobNorm_nonneg f) fun x => ?_
  have hx : f x = ∑ ℓ : Fin r, x.ofLp ℓ • f (stdBasisVec ℓ) := by
    conv_lhs => rw [eq_sum_stdBasisVec x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => map_smul f _ _
  have h1 : ‖f x‖ ≤ ∑ ℓ : Fin r, |x.ofLp ℓ| * ‖f (stdBasisVec ℓ)‖ := by
    rw [hx]
    calc ‖∑ ℓ : Fin r, x.ofLp ℓ • f (stdBasisVec ℓ)‖
        ≤ ∑ ℓ : Fin r, ‖x.ofLp ℓ • f (stdBasisVec ℓ)‖ := norm_sum_le _ _
      _ = ∑ ℓ : Fin r, |x.ofLp ℓ| * ‖f (stdBasisVec ℓ)‖ := by
          refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ℓ : Fin r => |x.ofLp ℓ|) (fun ℓ : Fin r => ‖f (stdBasisVec ℓ)‖)
  have hx_sq : ∑ ℓ : Fin r, |x.ofLp ℓ| ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
    refine Finset.sum_congr rfl fun ℓ _ => sq_abs _
  rw [hx_sq] at hcs
  have hsq : (∑ ℓ : Fin r, |x.ofLp ℓ| * ‖f (stdBasisVec ℓ)‖) ^ 2 ≤ (opFrobNorm f * ‖x‖) ^ 2 := by
    rw [mul_pow, opFrobNorm_sq, opFrobNormSq, mul_comm]; exact hcs
  exact h1.trans (le_of_sq_le_sq hsq (mul_nonneg (opFrobNorm_nonneg f) (norm_nonneg x)))

lemma opFrobNorm_le_sqrt_mul_opNorm {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) :
    opFrobNorm f ≤ Real.sqrt r * ‖f‖ := by
  have hsq : opFrobNormSq f ≤ (Real.sqrt r * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), opFrobNormSq]
    calc ∑ ℓ : Fin r, ‖f (stdBasisVec ℓ)‖ ^ 2
        ≤ ∑ _ℓ : Fin r, ‖f‖ ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have h := f.le_opNorm (stdBasisVec ℓ)
          rw [stdBasisVec_norm, mul_one] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (r : ℝ) * ‖f‖ ^ 2 := by simp
  rw [opFrobNorm]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f), hsq⟩

lemma opFrobNormSq_orth_add {r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : EuclideanSpace ℝ (Fin r) →L[ℝ] H}
    (horth : ∀ ℓ : Fin r, ⟪f (stdBasisVec ℓ), g (stdBasisVec ℓ)⟫_ℝ = 0) :
    opFrobNormSq (f + g) = opFrobNormSq f + opFrobNormSq g := by
  unfold opFrobNormSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [add_apply, norm_add_sq_real, horth ℓ]; ring

/-- Right orthogonal invariance of `opFrobNormSq`: if `W * Wᵀ = 1` (i.e. `W` is orthogonal),
then `opFrobNormSq (f ∘ matCLM W) = opFrobNormSq f`. -/
lemma opFrobNormSq_comp_orth_right {r : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : EuclideanSpace ℝ (Fin r) →L[ℝ] H) {W : Matrix (Fin r) (Fin r) ℝ}
    (hW : W * Wᵀ = 1) :
    opFrobNormSq (f.comp (matCLM W)) = opFrobNormSq f := by
  have hexp : ∀ (g : EuclideanSpace ℝ (Fin r) →L[ℝ] H),
      opFrobNormSq g = ∑ ℓ : Fin r, ⟪stdBasisVec ℓ, (g.adjoint.comp g) (stdBasisVec ℓ)⟫_ℝ := fun g => by
    unfold opFrobNormSq
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  -- Represent `f.adjoint.comp f` by its matrix `M i j = ⟪f e_i, f e_j⟫`
  set M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ⟪f (stdBasisVec i), f (stdBasisVec j)⟫_ℝ
  have hM_apply : ∀ (u v : EuclideanSpace ℝ (Fin r)),
      ⟪f u, f v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun u v => by
    have hfu : f u = ∑ i : Fin r, u.ofLp i • f (stdBasisVec i) := by
      conv_lhs => rw [eq_sum_stdBasisVec u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul f _ _
    have hfv : f v = ∑ j : Fin r, v.ofLp j • f (stdBasisVec j) := by
      conv_lhs => rw [eq_sum_stdBasisVec v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul f _ _
    rw [hfu, hfv, sum_inner]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]; ring
  have h1 : opFrobNormSq (f.comp (matCLM W)) = Matrix.trace (Wᵀ * M * W) := by
    unfold opFrobNormSq Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq, hM_apply]
    rw [stdBasisVec, matCLM_apply, WithLp.ofLp_toLp, mulVec_dotProduct_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : opFrobNormSq f = Matrix.trace M := by
    unfold opFrobNormSq Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← real_inner_self_eq_norm_sq]; rfl
  rw [h1, h2, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma frobNorm_mul_isometry_left {N p r : ℕ}
    {V : Matrix (Fin N) (Fin p) ℝ} (hV : Vᵀ * V = 1) (Z : Matrix (Fin p) (Fin r) ℝ) :
    frobNorm (V * Z) = frobNorm Z := by
  rw [← opFrobNorm_matCLM, ← opFrobNorm_matCLM, ← matCLM_comp]
  refine opFrobNorm_comp_isometry_left (fun x => ?_) (matCLM Z)
  have hsq : ‖matCLM V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hV,
      Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end OperatorFrobeniusNorm

section SpectralGapHelpers

/-- Eigenvalue gap `g_i = min_{p ≠ i} |λ_p - λ_i| > 0` for `s ≥ 2`. -/
def eigGap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hs : 1 < sd.s) (i : Fin sd.s) : ℝ :=
  (Finset.univ.erase i).inf'
    (by
      have hcard : 1 < (Finset.univ : Finset (Fin sd.s)).card := by simpa using hs
      have he : 0 < (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; omega
      exact Finset.card_pos.mp he)
    (fun p : Fin sd.s => |sd.lam p - sd.lam i|)

lemma eigGap_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hs : 1 < sd.s) (i p : Fin sd.s) (hpi : p ≠ i) :
    eigGap sd hs i ≤ |sd.lam p - sd.lam i| :=
  Finset.inf'_le (f := fun q : Fin sd.s => |sd.lam q - sd.lam i|)
    (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩)

lemma eigGap_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hs : 1 < sd.s) (i : Fin sd.s) :
    0 < eigGap sd hs i := by
  unfold eigGap
  rw [Finset.lt_inf'_iff]
  intro p hp
  have hne : p ≠ i := (Finset.mem_erase.mp hp).1
  exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (sd.hlam_inj h)))

/-- Cluster spread `δ_C = max_{1 ≤ ℓ ≤ r} |θ_ℓ - λ_i|` (`0 < r`). -/
def clusterSpread {r : ℕ} (hr : 0 < r) (θ : Fin r → ℝ) (lam_i : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun ℓ : Fin r => |θ ℓ - lam_i|)

lemma clusterSpread_nonneg {r : ℕ} (hr : 0 < r) (θ : Fin r → ℝ) (lam_i : ℝ) :
    0 ≤ clusterSpread hr θ lam_i :=
  (abs_nonneg _).trans
    (Finset.le_sup' (f := fun ℓ : Fin r => |θ ℓ - lam_i|) (Finset.mem_univ ⟨0, hr⟩))

lemma abs_sub_le_clusterSpread {r : ℕ} (hr : 0 < r) (θ : Fin r → ℝ) (lam_i : ℝ) (ℓ : Fin r) :
    |θ ℓ - lam_i| ≤ clusterSpread hr θ lam_i :=
  Finset.le_sup' (f := fun j : Fin r => |θ j - lam_i|) (Finset.mem_univ ℓ)

/-- Cluster-to-other-eigenvalues separation `γ_i(C) = min_{p ≠ i, 1 ≤ ℓ ≤ r} |λ_p - θ_ℓ|`. -/
def clusterSep {N r : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s) (θ : Fin r → ℝ) : ℝ :=
  ((Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin r))).inf'
    (by
      have hcard : 1 < (Finset.univ : Finset (Fin sd.s)).card := by simpa using hs
      have he : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; omega)
      exact he.product ⟨⟨0, hr⟩, Finset.mem_univ _⟩)
    (fun q : Fin sd.s × Fin r => |sd.lam q.1 - θ q.2|)

lemma clusterSep_le {N r : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s) (θ : Fin r → ℝ)
    {p : Fin sd.s} (hpi : p ≠ i) (ℓ : Fin r) :
    clusterSep sd hs hr i θ ≤ |sd.lam p - θ ℓ| := by
  unfold clusterSep
  exact Finset.inf'_le (f := fun q : Fin sd.s × Fin r => |sd.lam q.1 - θ q.2|) (b := (p, ℓ))
    (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩, Finset.mem_univ ℓ⟩)

/-- Helper: Pythagorean decomposition of `(1 - E_i^{(0)}) ψ` and `(1 - E_i^{(0)}) (A₀ - μ I) ψ`. -/
lemma core_complement_shift_ge {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (i : Fin sd.s) (μ γ : ℝ) (hγ_nn : 0 ≤ γ)
    (hγ : ∀ p : Fin sd.s, p ≠ i → γ ≤ |sd.lam p - μ|) (ψ : SheetSpace N) :
    γ * ‖(1 - sheetMap (sd.proj i)) ψ‖ ≤
      ‖(1 - sheetMap (sd.proj i)) ((sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ ∧
    ‖(1 - sheetMap (sd.proj i)) ((sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ ≤
      ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ := by
  have hE_sum := sd.coreProj_sum
  have hE_idem : ∀ p : Fin sd.s, (sheetMap (sd.proj p)).comp (sheetMap (sd.proj p)) = sheetMap (sd.proj p) :=
    fun p => sd.coreProj_idem p
  have hE_orth : ∀ p q : Fin sd.s, p ≠ q → (sheetMap (sd.proj p)).comp (sheetMap (sd.proj q)) = 0 :=
    fun p q hpq => sd.coreProj_orth hpq
  have hE_sa : ∀ p : Fin sd.s, ∀ x y, ⟪sheetMap (sd.proj p) x, y⟫_ℝ = ⟪x, sheetMap (sd.proj p) y⟫_ℝ :=
    fun p => sheetMap_selfAdj (sd.hproj_symm p)
  -- Express `(1 - E_i)` as `∑_{p ≠ i} E_p`
  have hcomp_eq : (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap (sd.proj i) =
      ∑ p ∈ Finset.univ.erase i, sheetMap (sd.proj p) := by
    have h1 := hE_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    rw [← h1]; abel
  -- Projection norm bound: `‖(1 - E_i) z‖ ≤ ‖z‖`
  have hproj_le : ∀ z : SheetSpace N, ‖(1 - sheetMap (sd.proj i)) z‖ ≤ ‖z‖ := by
    intro z
    have hpyth : ‖z‖ ^ 2 = ‖sheetMap (sd.proj i) z‖ ^ 2 + ‖(1 - sheetMap (sd.proj i)) z‖ ^ 2 := by
      have hsplit : z = sheetMap (sd.proj i) z + (1 - sheetMap (sd.proj i)) z := by
        change z = sheetMap (sd.proj i) z + (z - sheetMap (sd.proj i) z); abel
      have horth : ⟪sheetMap (sd.proj i) z, (1 - sheetMap (sd.proj i)) z⟫_ℝ = 0 := by
        change ⟪sheetMap (sd.proj i) z, z - sheetMap (sd.proj i) z⟫_ℝ = 0
        rw [inner_sub_right]
        have heq : ⟪sheetMap (sd.proj i) z, sheetMap (sd.proj i) z⟫_ℝ = ⟪sheetMap (sd.proj i) z, z⟫_ℝ := by
          rw [← hE_sa i, ← ContinuousLinearMap.comp_apply, hE_idem i]
        rw [heq, sub_self]
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    have hsq : ‖(1 - sheetMap (sd.proj i)) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg ‖sheetMap (sd.proj i) z‖]
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  -- Express `(1 - E_i) (A_0 - μ I) ψ` via `∑_{p ≠ i} (λ_p - μ) E_p ψ`
  have hnorm_comp : ‖(1 - sheetMap (sd.proj i)) ψ‖ ^ 2 =
      ∑ p ∈ Finset.univ.erase i, ‖sheetMap (sd.proj p) ψ‖ ^ 2 := by
    have htot := (sheetMap_spectral_decomp sd ψ).1
    have hpyth : ‖ψ‖ ^ 2 = ‖sheetMap (sd.proj i) ψ‖ ^ 2 + ‖(1 - sheetMap (sd.proj i)) ψ‖ ^ 2 := by
      have hsplit : ψ = sheetMap (sd.proj i) ψ + (1 - sheetMap (sd.proj i)) ψ := by
        change ψ = sheetMap (sd.proj i) ψ + (ψ - sheetMap (sd.proj i) ψ); abel
      have horth : ⟪sheetMap (sd.proj i) ψ, (1 - sheetMap (sd.proj i)) ψ⟫_ℝ = 0 := by
        change ⟪sheetMap (sd.proj i) ψ, ψ - sheetMap (sd.proj i) ψ⟫_ℝ = 0
        rw [inner_sub_right]
        have heq : ⟪sheetMap (sd.proj i) ψ, sheetMap (sd.proj i) ψ⟫_ℝ = ⟪sheetMap (sd.proj i) ψ, ψ⟫_ℝ := by
          rw [← hE_sa i, ← ContinuousLinearMap.comp_apply, hE_idem i]
        rw [heq, sub_self]
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
    linarith
  have hcomm : (1 - sheetMap (sd.proj i)) ((sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ) =
      (sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - sheetMap (sd.proj i)) ψ) := by
    have hA_comm : (sheetMap A).comp (sheetMap (sd.proj i)) = (sheetMap (sd.proj i)).comp (sheetMap A) := by
      rw [sheetMap_comp, sheetMap_comp]
      congr 1
      conv_lhs => arg 1; rw [sd.hA_eq]
      conv_rhs => arg 2; rw [sd.hA_eq]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      by_cases hpi : p = i
      · subst hpi; rfl
      · rw [sd.hproj_orth p i hpi, sd.hproj_orth i p (Ne.symm hpi)]
    change (sheetMap A ψ - μ • ψ) - sheetMap (sd.proj i) (sheetMap A ψ - μ • ψ) =
      sheetMap A (ψ - sheetMap (sd.proj i) ψ) - μ • (ψ - sheetMap (sd.proj i) ψ)
    rw [map_sub, map_smul, map_sub, smul_sub]
    have h := congrArg (fun f => f ψ) hA_comm
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h]; abel
  have hshift_comp : ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - sheetMap (sd.proj i)) ψ)‖ ^ 2 =
      ∑ p ∈ Finset.univ.erase i, (sd.lam p - μ) ^ 2 * ‖sheetMap (sd.proj p) ψ‖ ^ 2 := by
    rw [(sheetMap_spectral_decomp sd ((1 - sheetMap (sd.proj i)) ψ)).2.2 μ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi0 : sheetMap (sd.proj i) ((1 - sheetMap (sd.proj i)) ψ) = 0 := by
      change sheetMap (sd.proj i) (ψ - sheetMap (sd.proj i) ψ) = 0
      rw [map_sub, ← ContinuousLinearMap.comp_apply, hE_idem i, sub_self]
    rw [hi0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
    have hp_eq : sheetMap (sd.proj p) ((1 - sheetMap (sd.proj i)) ψ) = sheetMap (sd.proj p) ψ := by
      change sheetMap (sd.proj p) (ψ - sheetMap (sd.proj i) ψ) = sheetMap (sd.proj p) ψ
      rw [map_sub, ← ContinuousLinearMap.comp_apply, hE_orth p i hpi, zero_apply, sub_zero]
    rw [hp_eq]
  refine ⟨?_, hproj_le _⟩
  rw [hcomm]
  have hsq : (γ * ‖(1 - sheetMap (sd.proj i)) ψ‖) ^ 2 ≤
      ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - sheetMap (sd.proj i)) ψ)‖ ^ 2 := by
    rw [mul_pow, hnorm_comp, Finset.mul_sum, hshift_comp]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
    have h1 : γ ^ 2 ≤ (sd.lam p - μ) ^ 2 := by
      rw [← sq_abs (sd.lam p - μ)]
      exact pow_le_pow_left₀ hγ_nn (hγ p hpi) 2
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Physical `ℝ^N` counterpart of `core_complement_shift_ge` for the second branch of eq. (5.5). -/
lemma phys_complement_shift_ge {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (i : Fin sd.s) (μ γ : ℝ) (hγ_nn : 0 ≤ γ)
    (hγ : ∀ p : Fin sd.s, p ≠ i → γ ≤ |sd.lam p - μ|) (x : EuclideanSpace ℝ (Fin N)) :
    γ * ‖matCLM (1 - sd.proj i) x‖ ≤ ‖matCLM (1 - sd.proj i) (matCLM (A - μ • 1) x)‖ ∧
    ‖matCLM (1 - sd.proj i) (matCLM (A - μ • 1) x)‖ ≤ ‖matCLM (A - μ • 1) x‖ := by
  -- Embed `x` into sheet 0 of `SheetSpace N` via `sheetEmbed 1 N` and apply `core_complement_shift_ge`!
  set e0 : EuclideanSpace ℝ (Fin 1 × Fin N) := WithLp.toLp 2 (fun p : Fin 1 × Fin N => x.ofLp p.2)
  set ψ : SheetSpace N := sheetEmbed 1 N e0
  have he_map : ∀ M : Matrix (Fin N) (Fin N) ℝ,
      sheetMap M ψ = sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => (M *ᵥ x.ofLp) p.2)) := fun M => by
    refine lp.ext (funext fun b => ?_)
    simp only [sheetMap_apply, ψ, sheetEmbed_apply]
    split_ifs with hb
    · ext j; simp [matCLM_apply, e0]
    · simp
  have he_norm : ∀ y : EuclideanSpace ℝ (Fin N),
      ‖sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => y.ofLp p.2))‖ = ‖y‖ := fun y => by
    rw [sheetEmbed_norm]
    have hsq : ‖(WithLp.toLp 2 (fun p : Fin 1 × Fin N => y.ofLp p.2) : EuclideanSpace ℝ (Fin 1 × Fin N))‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq,
        Fintype.sum_prod_type]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1 : (1 - sheetMap (sd.proj i)) ψ =
      sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => ((1 - sd.proj i) *ᵥ x.ofLp) p.2)) := by
    rw [← sheetMap_one, ← sheetMap_sub, he_map]
  have h2 : (sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ =
      sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => ((A - μ • 1) *ᵥ x.ofLp) p.2)) := by
    rw [← sheetMap_one, ← sheetMap_smul, ← sheetMap_sub, he_map]
  have h3 : (1 - sheetMap (sd.proj i)) ((sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ) =
      sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N =>
        (((1 - sd.proj i) * (A - μ • 1)) *ᵥ x.ofLp) p.2)) := by
    rw [← sheetMap_one, ← sheetMap_smul, ← sheetMap_sub, ← sheetMap_sub,
      ← ContinuousLinearMap.comp_apply, sheetMap_comp, he_map]
  have hcore := core_complement_shift_ge sd i μ γ hγ_nn hγ ψ
  rw [h3, h1, h2] at hcore
  have hn1 : ‖sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => ((1 - sd.proj i) *ᵥ x.ofLp) p.2))‖ =
      ‖matCLM (1 - sd.proj i) x‖ := he_norm (matCLM (1 - sd.proj i) x)
  have hn2 : ‖sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N => ((A - μ • 1) *ᵥ x.ofLp) p.2))‖ =
      ‖matCLM (A - μ • 1) x‖ := he_norm (matCLM (A - μ • 1) x)
  have hn3 : ‖sheetEmbed 1 N (WithLp.toLp 2 (fun p : Fin 1 × Fin N =>
        (((1 - sd.proj i) * (A - μ • 1)) *ᵥ x.ofLp) p.2))‖ =
      ‖matCLM (1 - sd.proj i) (matCLM (A - μ • 1) x)‖ := by
    rw [← ContinuousLinearMap.comp_apply, matCLM_comp]
    exact he_norm (matCLM ((1 - sd.proj i) * (A - μ • 1)) x)
  rwa [hn1, hn2, hn3] at hcore

end SpectralGapHelpers

section ClusterLifting

/-- Helper: general lifted cluster algebraic identities for both scalar §5.1 and variable-block §6.
Given a `LiftedRealization` `R` and a cluster recurrence
`T_under * (prefixIncl hMj * Y_C) = prefixIncl (hMj.trans hM) * (Y_C * diag θ) + ι_next * Z_C`:
1. `Ψ_C` is an isometry (`Ψ_C* Ψ_C = 1`),
2. `Φ_next` is an isometry orthogonal to `Ψ_C` (`Φ_next* Φ_next = 1`, `Ψ_C* Φ_next = 0`),
3. `R.op ∘ Ψ_C = Ψ_C ∘ diag(θ) + Φ_next ∘ Z_C`,
4. `R.D ∘ Ψ_C = matCLM X_C`,
5. `A X_C - X_C diag(θ) = F_j Y_C + Q_next Z_C`. -/
lemma cluster_lifting_identities {N M_j M_k M r p_next : ℕ}
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {Z_C : Matrix (Fin p_next) (Fin r) ℝ}
    (hcluster_rec : T_under * (prefixIncl hMj * Y_C) =
      prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) + ι_next * Z_C) :
    let Φ_j := R.Φ_plus.comp (matCLM (prefixIncl (hMj.trans hM)))
    let Φ_next := R.Φ_plus.comp (matCLM ι_next)
    let Ψ_C := Φ_j.comp (matCLM Y_C)
    let Q_j := Q * prefixIncl (hMj.trans hM)
    let Q_next := Q * ι_next
    let X_C := Q_j * Y_C
    let F_j := (A * (Q * prefixIncl hM) - Q * T_under) * prefixIncl hMj
    Ψ_C.adjoint.comp Ψ_C = 1 ∧
    Φ_next.adjoint.comp Φ_next = 1 ∧
    Ψ_C.adjoint.comp Φ_next = 0 ∧
    R.op.comp Ψ_C = Ψ_C.comp (matCLM (Matrix.diagonal θ)) + Φ_next.comp (matCLM Z_C) ∧
    R.D.comp Ψ_C = matCLM X_C ∧
    A * X_C - X_C * Matrix.diagonal θ = F_j * Y_C + Q_next * Z_C := by
  intro Φ_j Φ_next Ψ_C Q_j Q_next X_C F_j
  have hprefix_comp : prefixIncl hM * prefixIncl hMj = prefixIncl (hMj.trans hM) := by
    ext i j
    simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hMj⟩]
    · simp
    · intro l _ hl; have : l.1 ≠ j.1 := fun h => hl (Fin.ext h); simp [this]
    · simp
  have hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1 := by
    dsimp only [Ψ_C, Φ_j]
    rw [ContinuousLinearMap.comp_assoc, matCLM_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc R.Φ_plus.adjoint,
      R.hΦ_iso, clm_one_comp, matCLM_adjoint, matCLM_comp, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (prefixIncl (hMj.trans hM))ᵀ,
      prefixIncl_transpose_mul, Matrix.one_mul, hYC, matCLM_one]
  have hΦn_iso : Φ_next.adjoint.comp Φ_next = 1 := by
    dsimp only [Φ_next]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc R.Φ_plus.adjoint, R.hΦ_iso, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hι_iso, matCLM_one]
  have hΨ_orth : Ψ_C.adjoint.comp Φ_next = 0 := by
    dsimp only [Ψ_C, Φ_j, Φ_next]
    rw [ContinuousLinearMap.comp_assoc, matCLM_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc R.Φ_plus.adjoint,
      R.hΦ_iso, clm_one_comp, matCLM_adjoint, matCLM_comp, Matrix.transpose_mul,
      Matrix.mul_assoc, hι_orth, Matrix.mul_zero, matCLM_zero]
  have hrec : R.op.comp Ψ_C = Ψ_C.comp (matCLM (Matrix.diagonal θ)) + Φ_next.comp (matCLM Z_C) := by
    have hΨ_via_k : Ψ_C = R.Φ_k.comp (matCLM (prefixIncl hMj * Y_C)) := by
      dsimp only [Ψ_C, Φ_j, LiftedRealization.Φ_k]
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, matCLM_comp, matCLM_comp,
        ← Matrix.mul_assoc, hprefix_comp]
    conv_lhs => rw [hΨ_via_k]
    rw [← ContinuousLinearMap.comp_assoc]
    have hrec_eq : R.op.comp R.Φ_k = R.Φ_plus.comp (matCLM T_under) := R.hrec
    rw [hrec_eq, ContinuousLinearMap.comp_assoc,
      matCLM_comp, hcluster_rec, matCLM_add, ContinuousLinearMap.comp_add,
      ← matCLM_comp, ← matCLM_comp, ← matCLM_comp]
    dsimp only [Ψ_C, Φ_j, Φ_next]
    simp only [ContinuousLinearMap.comp_assoc]
  have hDX : R.D.comp Ψ_C = matCLM X_C := by
    dsimp only [Ψ_C, Φ_j, X_C, Q_j]
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, R.hD_recov,
      matCLM_comp, matCLM_comp]
  have hphys : A * X_C - X_C * Matrix.diagonal θ = F_j * Y_C + Q_next * Z_C := by
    dsimp only [X_C, Q_j, Q_next, F_j]
    calc A * (Q * prefixIncl (hMj.trans hM) * Y_C) - Q * prefixIncl (hMj.trans hM) * Y_C * Matrix.diagonal θ
        = A * (Q * (prefixIncl hM * prefixIncl hMj) * Y_C) -
            Q * (prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ)) := by
          rw [hprefix_comp]; simp only [Matrix.mul_assoc]
      _ = A * (Q * prefixIncl hM) * prefixIncl hMj * Y_C -
            Q * (T_under * (prefixIncl hMj * Y_C) - ι_next * Z_C) := by
          have hsub : prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) =
              T_under * (prefixIncl hMj * Y_C) - ι_next * Z_C := by
            rw [hcluster_rec]; abel
          rw [hsub]; simp only [Matrix.mul_assoc]
      _ = (A * (Q * prefixIncl hM) - Q * T_under) * prefixIncl hMj * Y_C + Q * ι_next * Z_C := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  exact ⟨hΨ_iso, hΦn_iso, hΨ_orth, hrec, hDX, hphys⟩

/-- **Lemma 5.1 (`lem:lifted-trapping`, eqs. (5.1)–(5.3)) & Theorem 6.1(iii) transfer**:
1. (eq. (5.1)): For every `ℓ : Fin r`, `specDist sd (θ ℓ) ≤ α + ‖col_ℓ(Z_C)‖₂`, and under
   `StrictMono sd.lam`, `lamMin sd - α ≤ θ ℓ ≤ lamMax sd + α`.
2. (eq. (5.2)): For `s ≥ 2`, `r > 0`, and any `i : Fin sd.s`,
   `‖(1 - E_i^{(0)}) Ψ_C‖_2 ≤ η_C := (√(δ_C² + ‖Z_C‖_2²) + α) / g_i`.
3. (eq. (5.3)): Whenever `γ_i(C) > 0`,
   `ε_C := opFrobNorm ((1 - E_i^{(0)}) Ψ_C) ≤ η_{C,F} := (frobNorm Z_C + √r α) / γ_i(C)`. -/
theorem lemma_lifted_trapping {N M_j M_k M r p_next : ℕ}
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {Z_C : Matrix (Fin p_next) (Fin r) ℝ}
    (hcluster_rec : T_under * (prefixIncl hMj * Y_C) =
      prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) + ι_next * Z_C) :
    let Ψ_C := (R.Φ_plus.comp (matCLM (prefixIncl (hMj.trans hM)))).comp (matCLM Y_C)
    (∀ ℓ : Fin r,
      let ζ_ℓ := ‖matCLM Z_C (stdBasisVec ℓ)‖
      specDist sd (θ ℓ) ≤ α + ζ_ℓ ∧
      lamMin sd - α ≤ θ ℓ ∧ θ ℓ ≤ lamMax sd + α) ∧
    (∀ (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s),
      let η_C := (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / eigGap sd hs i
      ‖(1 - sheetMap (sd.proj i)).comp Ψ_C‖ ≤ η_C ∧
      (0 < clusterSep sd hs hr i θ →
        opFrobNorm ((1 - sheetMap (sd.proj i)).comp Ψ_C) ≤
          (frobNorm Z_C + Real.sqrt r * α) / clusterSep sd hs hr i θ)) := by
  intro Ψ_C
  obtain ⟨hΨ_iso, hΦn_iso, hΨ_orth, hrec, _, _⟩ :=
    cluster_lifting_identities R hYC θ hι_iso hι_orth hcluster_rec
  set Φ_next := R.Φ_plus.comp (matCLM ι_next)
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΦn_norm : ∀ y : EuclideanSpace ℝ (Fin p_next), ‖Φ_next y‖ = ‖y‖ := fun y => by
    have hsq : ‖Φ_next y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΦn_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have horth_inner : ∀ (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin p_next)),
      ⟪Ψ_C x, Φ_next y⟫_ℝ = 0 := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_orth,
      zero_apply, inner_zero_right]
  -- Helper: `(R.op - θ ℓ • 1) (Ψ_C e_ℓ) = Φ_next (matCLM Z_C e_ℓ)`
  have hcol_res : ∀ ℓ : Fin r,
      (R.op - θ ℓ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C (stdBasisVec ℓ)) =
        Φ_next (matCLM Z_C (stdBasisVec ℓ)) := fun ℓ => by
    have h : R.op (Ψ_C (stdBasisVec ℓ)) =
        Ψ_C (matCLM (Matrix.diagonal θ) (stdBasisVec ℓ)) + Φ_next (matCLM Z_C (stdBasisVec ℓ)) := by
      have h0 := congrArg (fun f => f (stdBasisVec ℓ)) hrec
      simpa only [Ψ_C, ContinuousLinearMap.comp_apply, add_apply] using h0
    have hdiag : matCLM (Matrix.diagonal θ) (stdBasisVec ℓ) = θ ℓ • stdBasisVec ℓ := by
      ext j
      simp only [matCLM_apply, stdBasisVec, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with hj
      · subst hj; ring
      · ring
    change R.op (Ψ_C (stdBasisVec ℓ)) - θ ℓ • Ψ_C (stdBasisVec ℓ) = _
    rw [h, hdiag, map_smul]; abel
  -- Part 1: scalar Ritz localization & Rayleigh enclosure (eq. (5.1))
  have hpart1 : ∀ ℓ : Fin r,
      specDist sd (θ ℓ) ≤ α + ‖matCLM Z_C (stdBasisVec ℓ)‖ ∧
      lamMin sd - α ≤ θ ℓ ∧ θ ℓ ≤ lamMax sd + α := by
    intro ℓ
    set ψ_ℓ := Ψ_C (stdBasisVec ℓ)
    have hψ1 : ‖ψ_ℓ‖ = 1 := by rw [hΨ_norm, stdBasisVec_norm]
    have hdist : specDist sd (θ ℓ) ≤ α + ‖matCLM Z_C (stdBasisVec ℓ)‖ := by
      have hlb := op_sub_smul_norm_ge R (θ ℓ) ψ_ℓ
      rw [hψ1, mul_one, hcol_res ℓ, hΦn_norm] at hlb
      linarith
    have hray_eq : ⟪ψ_ℓ, R.op ψ_ℓ⟫_ℝ = θ ℓ := by
      have h1 : R.op ψ_ℓ = θ ℓ • ψ_ℓ + Φ_next (matCLM Z_C (stdBasisVec ℓ)) := by
        have h := hcol_res ℓ
        change R.op ψ_ℓ - θ ℓ • ψ_ℓ = Φ_next (matCLM Z_C (stdBasisVec ℓ)) at h
        rw [← h]; abel
      rw [h1, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hψ1, one_pow,
        mul_one, horth_inner, add_zero]
    have hray := op_rayleigh_bounds hsorted R ψ_ℓ
    simp only [hψ1, one_pow, mul_one, hray_eq] at hray
    exact ⟨hdist, hray.1, hray.2⟩
  refine ⟨hpart1, fun hs hr i => ?_⟩
  set g_i := eigGap sd hs i
  have hg_pos : 0 < g_i := eigGap_pos sd hs i
  -- Part 2: spectral norm trapping (eq. (5.2))
  have hspec : ‖(1 - sheetMap (sd.proj i)).comp Ψ_C‖ ≤
      (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / g_i := by
    set δ_C := clusterSpread hr θ (sd.lam i)
    set num := Real.sqrt (δ_C ^ 2 + ‖Z_C‖ ^ 2) + α
    have hnum_nn : 0 ≤ num := add_nonneg (Real.sqrt_nonneg _) R.hα
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hnum_nn hg_pos.le) fun w => ?_
    have hcore := core_complement_shift_ge sd i (sd.lam i) g_i hg_pos.le
      (fun p hp => eigGap_le sd hs i p hp) (Ψ_C w)
    -- Express `(A_0 - λ_i I) (Ψ_C w) = Ψ_C ((diag θ - λ_i I) w) + Φ_next (Z_C w) - α B (Ψ_C w)`
    have hA0_eq : (sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C w) =
        (Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)) -
          (α • R.B) (Ψ_C w) := by
      have hrec_w := congrArg (fun f => f w) hrec
      simp only [ContinuousLinearMap.comp_apply, add_apply] at hrec_w
      have hsub : Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) =
          Ψ_C (matCLM (Matrix.diagonal θ) w) - sd.lam i • Ψ_C w := by
        rw [matCLM_sub, matCLM_smul, matCLM_one, sub_apply, smul_apply, one_apply_eq_self,
          map_sub, map_smul]
      rw [hsub]
      change sheetMap A (Ψ_C w) - sd.lam i • Ψ_C w =
        (Ψ_C (matCLM (Matrix.diagonal θ) w) - sd.lam i • Ψ_C w + Φ_next (matCLM Z_C w)) -
          α • R.B (Ψ_C w)
      have hro : sheetMap A (Ψ_C w) + α • R.B (Ψ_C w) =
          Ψ_C (matCLM (Matrix.diagonal θ) w) + Φ_next (matCLM Z_C w) := hrec_w
      have hro2 : sheetMap A (Ψ_C w) =
          Ψ_C (matCLM (Matrix.diagonal θ) w) + Φ_next (matCLM Z_C w) - α • R.B (Ψ_C w) := by
        rw [← hro]; abel
      rw [hro2]; abel
    have hfirst_sq : ‖Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)‖ ^ 2 ≤
        (δ_C ^ 2 + ‖Z_C‖ ^ 2) * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, horth_inner, mul_zero, add_zero, hΨ_norm, hΦn_norm]
      have hdiag_le : ‖matCLM (Matrix.diagonal θ - sd.lam i • 1) w‖ ^ 2 ≤ δ_C ^ 2 * ‖w‖ ^ 2 := by
        rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq,
          dotProduct_self_eq_sum_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hcomp : ((Matrix.diagonal θ - sd.lam i • 1) *ᵥ w.ofLp) ℓ = (θ ℓ - sd.lam i) * w.ofLp ℓ := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          simp [Matrix.mulVec_diagonal, sub_mul]
        rw [hcomp, mul_pow]
        have hle : (θ ℓ - sd.lam i) ^ 2 ≤ δ_C ^ 2 := by
          rw [← sq_abs (θ ℓ - sd.lam i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_clusterSpread hr θ (sd.lam i) ℓ) 2
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hZ_le : ‖matCLM Z_C w‖ ^ 2 ≤ ‖Z_C‖ ^ 2 * ‖w‖ ^ 2 := by
        have h := (matCLM Z_C).le_opNorm w
        rw [matCLM_norm] at h
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        simpa [mul_pow] using h2
      linarith
    have hfirst : ‖Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)‖ ≤
        Real.sqrt (δ_C ^ 2 + ‖Z_C‖ ^ 2) * ‖w‖ := by
      have hsq : ‖Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)‖ ^ 2 ≤
          (Real.sqrt (δ_C ^ 2 + ‖Z_C‖ ^ 2) * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hfirst_sq
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))
    have hB_le : ‖(α • R.B) (Ψ_C w)‖ ≤ α * ‖w‖ := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
      have h1 : ‖R.B (Ψ_C w)‖ ≤ ‖w‖ := by
        calc ‖R.B (Ψ_C w)‖ ≤ ‖R.B‖ * ‖Ψ_C w‖ := R.B.le_opNorm _
          _ = ‖R.B‖ * ‖w‖ := by rw [hΨ_norm]
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right R.hB_norm (norm_nonneg w)
          _ = ‖w‖ := one_mul _
      exact mul_le_mul_of_nonneg_left h1 R.hα
    have hA0_le : ‖(sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C w)‖ ≤
        num * ‖w‖ := by
      rw [hA0_eq]
      calc ‖(Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)) -
              (α • R.B) (Ψ_C w)‖
          ≤ ‖Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w)‖ +
              ‖(α • R.B) (Ψ_C w)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (δ_C ^ 2 + ‖Z_C‖ ^ 2) * ‖w‖ + α * ‖w‖ := add_le_add hfirst hB_le
        _ = num * ‖w‖ := by dsimp only [num]; ring
    have htot : g_i * ‖((1 - sheetMap (sd.proj i)).comp Ψ_C) w‖ ≤ num * ‖w‖ :=
      (hcore.1.trans hcore.2).trans hA0_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]
    linarith
  -- Part 3: Frobenius norm trapping (eq. (5.3))
  refine ⟨hspec, fun hγ_pos => ?_⟩
  set γ_i := clusterSep sd hs hr i θ
  have hcol_le : ∀ ℓ : Fin r,
      γ_i * ‖(1 - sheetMap (sd.proj i)) (Ψ_C (stdBasisVec ℓ))‖ ≤
        ‖matCLM Z_C (stdBasisVec ℓ)‖ + α := by
    intro ℓ
    have hcore := core_complement_shift_ge sd i (θ ℓ) γ_i hγ_pos.le
      (fun p hp => clusterSep_le sd hs hr i θ hp ℓ) (Ψ_C (stdBasisVec ℓ))
    have hsplit : (sheetMap A - θ ℓ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C (stdBasisVec ℓ)) =
        Φ_next (matCLM Z_C (stdBasisVec ℓ)) - (α • R.B) (Ψ_C (stdBasisVec ℓ)) := by
      have h := hcol_res ℓ
      change (sheetMap A (Ψ_C (stdBasisVec ℓ)) + α • R.B (Ψ_C (stdBasisVec ℓ))) -
          θ ℓ • Ψ_C (stdBasisVec ℓ) = Φ_next (matCLM Z_C (stdBasisVec ℓ)) at h
      change sheetMap A (Ψ_C (stdBasisVec ℓ)) - θ ℓ • Ψ_C (stdBasisVec ℓ) =
          Φ_next (matCLM Z_C (stdBasisVec ℓ)) - α • R.B (Ψ_C (stdBasisVec ℓ))
      rw [← h]; abel
    have hB_le : ‖(α • R.B) (Ψ_C (stdBasisVec ℓ))‖ ≤ α := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
      have h1 : ‖R.B (Ψ_C (stdBasisVec ℓ))‖ ≤ 1 := by
        calc ‖R.B (Ψ_C (stdBasisVec ℓ))‖ ≤ ‖R.B‖ * ‖Ψ_C (stdBasisVec ℓ)‖ := R.B.le_opNorm _
          _ = ‖R.B‖ := by rw [hΨ_norm, stdBasisVec_norm, mul_one]
          _ ≤ 1 := R.hB_norm
      nlinarith [R.hα]
    have hbound : ‖(sheetMap A - θ ℓ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C (stdBasisVec ℓ))‖ ≤
        ‖matCLM Z_C (stdBasisVec ℓ)‖ + α := by
      rw [hsplit]
      calc ‖Φ_next (matCLM Z_C (stdBasisVec ℓ)) - (α • R.B) (Ψ_C (stdBasisVec ℓ))‖
          ≤ ‖Φ_next (matCLM Z_C (stdBasisVec ℓ))‖ + ‖(α • R.B) (Ψ_C (stdBasisVec ℓ))‖ := norm_sub_le _ _
        _ ≤ ‖matCLM Z_C (stdBasisVec ℓ)‖ + α := by rw [hΦn_norm]; exact add_le_add le_rfl hB_le
    exact (hcore.1.trans hcore.2).trans hbound
  have hF_mul : γ_i * opFrobNorm ((1 - sheetMap (sd.proj i)).comp Ψ_C) ≤
      frobNorm Z_C + Real.sqrt r * α := by
    have h1 : γ_i * opFrobNorm ((1 - sheetMap (sd.proj i)).comp Ψ_C) =
        Real.sqrt (∑ ℓ : Fin r, (γ_i * ‖(1 - sheetMap (sd.proj i)) (Ψ_C (stdBasisVec ℓ))‖) ^ 2) := by
      unfold opFrobNorm opFrobNormSq
      conv_lhs => rw [← Real.sqrt_sq hγ_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun ℓ _ => by rw [mul_pow]; rfl
    have h2 : ∑ ℓ : Fin r, (γ_i * ‖(1 - sheetMap (sd.proj i)) (Ψ_C (stdBasisVec ℓ))‖) ^ 2 ≤
        ∑ ℓ : Fin r, (‖matCLM Z_C (stdBasisVec ℓ)‖ + α) ^ 2 :=
      Finset.sum_le_sum fun ℓ _ => pow_le_pow_left₀ (mul_nonneg hγ_pos.le (norm_nonneg _)) (hcol_le ℓ) 2
    have h3 := sqrt_sum_add_sq_le (fun ℓ : Fin r => ‖matCLM Z_C (stdBasisVec ℓ)‖) (fun _ => α)
      (fun _ => norm_nonneg _) (fun _ => R.hα)
    have hZ_eq : Real.sqrt (∑ ℓ : Fin r, ‖matCLM Z_C (stdBasisVec ℓ)‖ ^ 2) = frobNorm Z_C := by
      rw [← opFrobNorm_matCLM]; rfl
    have hα_eq : Real.sqrt (∑ _ℓ : Fin r, α ^ 2) = Real.sqrt r * α := by
      simp [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq R.hα]
    rw [hZ_eq, hα_eq] at h3
    rw [h1]
    exact (Real.sqrt_le_sqrt h2).trans h3
  exact (le_div_iff₀ hγ_pos).mpr (by linarith)

/-- **Lemma 5.1 (`lem:lifted-trapping`, prefix-decomposition derivation)**:
Derives the cluster recurrence `hcluster_rec` directly from any rectangular prefix decomposition
`T_under * prefixIncl hMj = prefixIncl (hMj.trans hM) * T_j + ι_next * B_j_ext` and Ritz
eigenpairs `T_j * Y_C = Y_C * diag θ` (`Y_Cᵀ Y_C = I`), then yields all three bounds of
`lemma_lifted_trapping` with `Z_C = B_j_ext * Y_C`. -/
theorem lemma_lifted_trapping_of_prefix {N M_j M_k M r p_next : ℕ}
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {T_j : Matrix (Fin M_j) (Fin M_j) ℝ}
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {B_j_ext : Matrix (Fin p_next) (Fin M_j) ℝ}
    (hT_prefix : T_under * prefixIncl hMj =
      prefixIncl (hMj.trans hM) * T_j + ι_next * B_j_ext)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    (hTYC : T_j * Y_C = Y_C * Matrix.diagonal θ) :
    let Ψ_C := (R.Φ_plus.comp (matCLM (prefixIncl (hMj.trans hM)))).comp (matCLM Y_C)
    let Z_C := B_j_ext * Y_C
    (∀ ℓ : Fin r,
      let ζ_ℓ := ‖matCLM Z_C (stdBasisVec ℓ)‖
      specDist sd (θ ℓ) ≤ α + ζ_ℓ ∧
      lamMin sd - α ≤ θ ℓ ∧ θ ℓ ≤ lamMax sd + α) ∧
    (∀ (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s),
      let η_C := (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / eigGap sd hs i
      ‖(1 - sheetMap (sd.proj i)).comp Ψ_C‖ ≤ η_C ∧
      (0 < clusterSep sd hs hr i θ →
        opFrobNorm ((1 - sheetMap (sd.proj i)).comp Ψ_C) ≤
          (frobNorm Z_C + Real.sqrt r * α) / clusterSep sd hs hr i θ)) := by
  have hcluster_rec : T_under * (prefixIncl hMj * Y_C) =
      prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) + ι_next * (B_j_ext * Y_C) := by
    rw [← Matrix.mul_assoc, hT_prefix, Matrix.add_mul, Matrix.mul_assoc, hTYC, Matrix.mul_assoc]
  exact lemma_lifted_trapping hsorted R hYC θ hι_iso hι_orth hcluster_rec

/-- **Lemma 5.1 (`lem:lifted-trapping`, concrete scalar Lanczos tridiagonal specialization)**:
For any concrete scalar Lanczos tridiagonal `T_under = tridiagUnder α_diag β_sub` (`(k + 1) × k`),
any prefix step `1 ≤ j ≤ k`, and any orthonormal Ritz eigenvector block `Y_C` of the leading
`j × j` principal tridiagonal `T_j` (`T_j * Y_C = Y_C * diag θ`), this theorem derives the prefix
decomposition and orthogonality identities directly and establishes eqs. (5.1)–(5.3) with the
explicit bottom-entry residual row `ζ_ℓ = |β_j (e_jᵀ y_ℓ)|`. -/
theorem lemma_lifted_trapping_of_tridiag {N j k r : ℕ}
    (hj : 0 < j) (hjk : j ≤ k)
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    (α_diag β_sub : Fin k → ℝ)
    {Q : Matrix (Fin N) (Fin (k + 1)) ℝ} {α : ℝ}
    (R : LiftedRealization (Nat.le_succ k) sd (tridiagUnder α_diag β_sub) Q α)
    {Y_C : Matrix (Fin j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    (hTYC : tridiagMat (fun t : Fin j => α_diag ⟨t.1, lt_of_lt_of_le t.2 hjk⟩)
        (fun t : Fin j => β_sub ⟨t.1, lt_of_lt_of_le t.2 hjk⟩) * Y_C =
      Y_C * Matrix.diagonal θ) :
    let Ψ_C := (R.Φ_plus.comp (matCLM (prefixIncl (hjk.trans (Nat.le_succ k))))).comp (matCLM Y_C)
    let Z_C : Matrix (Fin 1) (Fin r) ℝ :=
      Matrix.of fun _ ℓ => β_sub ⟨j - 1, by omega⟩ * Y_C ⟨j - 1, by omega⟩ ℓ
    (∀ ℓ : Fin r,
      let ζ_ℓ := |β_sub ⟨j - 1, by omega⟩ * Y_C ⟨j - 1, by omega⟩ ℓ|
      specDist sd (θ ℓ) ≤ α + ζ_ℓ ∧
      lamMin sd - α ≤ θ ℓ ∧ θ ℓ ≤ lamMax sd + α) ∧
    (∀ (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s),
      let η_C := (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / eigGap sd hs i
      ‖(1 - sheetMap (sd.proj i)).comp Ψ_C‖ ≤ η_C ∧
      (0 < clusterSep sd hs hr i θ →
        opFrobNorm ((1 - sheetMap (sd.proj i)).comp Ψ_C) ≤
          (frobNorm Z_C + Real.sqrt r * α) / clusterSep sd hs hr i θ)) := by
  intro Ψ_C Z_C
  set T_j : Matrix (Fin j) (Fin j) ℝ :=
    tridiagMat (fun t : Fin j => α_diag ⟨t.1, lt_of_lt_of_le t.2 hjk⟩)
      (fun t : Fin j => β_sub ⟨t.1, lt_of_lt_of_le t.2 hjk⟩)
  set ι_next : Matrix (Fin (k + 1)) (Fin 1) ℝ :=
    Matrix.of fun a _ => if a.1 = j then 1 else 0
  set B_j_ext : Matrix (Fin 1) (Fin j) ℝ :=
    Matrix.of fun _ c => if c.1 + 1 = j then β_sub ⟨j - 1, by omega⟩ else 0
  have hι_iso : ι_nextᵀ * ι_next = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ι_next, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte]
    rw [Finset.sum_eq_single ⟨j, by omega⟩]
    · simp
    · intro l _ hl
      have hne : l.1 ≠ j := fun h => hl (Fin.ext h)
      simp [hne]
    · simp
  have hι_orth : (prefixIncl (hjk.trans (Nat.le_succ k)))ᵀ * ι_next = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, ι_next, Matrix.of_apply,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.1 = j
    · have hne : l.1 ≠ a.1 := by omega
      simp [hne]
    · simp [hl]
  have hT_prefix : tridiagUnder α_diag β_sub * prefixIncl hjk =
      prefixIncl (hjk.trans (Nat.le_succ k)) * T_j + ι_next * B_j_ext := by
    ext a c
    simp only [Matrix.add_apply, Matrix.mul_apply, prefixIncl, ι_next, B_j_ext, Matrix.of_apply]
    have hL : ∑ l : Fin k, tridiagUnder α_diag β_sub a l * (if l.1 = c.1 then (1 : ℝ) else 0) =
        tridiagUnder α_diag β_sub a ⟨c.1, lt_of_lt_of_le c.2 hjk⟩ := by
      rw [Finset.sum_eq_single ⟨c.1, lt_of_lt_of_le c.2 hjk⟩]
      · simp
      · intro l _ hl
        have hne : l.1 ≠ c.1 := fun h => hl (Fin.ext h)
        simp [hne]
      · simp
    rw [hL]
    have hR2 : ∑ _x : Fin 1, (if a.1 = j then (1 : ℝ) else 0) *
        (if c.1 + 1 = j then β_sub ⟨j - 1, by omega⟩ else 0) =
        (if a.1 = j then (1 : ℝ) else 0) * (if c.1 + 1 = j then β_sub ⟨j - 1, by omega⟩ else 0) := by
      simp
    rw [hR2]
    by_cases ha : a.1 < j
    · have hR1 : ∑ t : Fin j, (if a.1 = t.1 then (1 : ℝ) else 0) * T_j t c =
          T_j ⟨a.1, ha⟩ c := by
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · simp
        · intro t _ ht
          have hne : a.1 ≠ t.1 := fun h => ht (Fin.ext h.symm)
          simp [hne]
        · simp
      have hne_j : a.1 ≠ j := by omega
      rw [hR1]
      simp only [hne_j, ↓reduceIte, zero_mul, add_zero, tridiagUnder, T_j, tridiagMat, Matrix.of_apply]
    · have hR1 : ∑ t : Fin j, (if a.1 = t.1 then (1 : ℝ) else 0) * T_j t c = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : a.1 ≠ t.1 := by omega
        simp [hne]
      rw [hR1, zero_add]
      by_cases haj : a.1 = j
      · simp only [haj, ↓reduceIte, one_mul, tridiagUnder, Matrix.of_apply]
        have h1 : j ≠ c.1 := by omega
        have h3 : ¬ (j + 1 = c.1) := by omega
        simp only [h1, ↓reduceIte]
        by_cases hc : c.1 + 1 = j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc.symm), ite_eq_left_of_eq_true _ _ (eq_true hc)]
          congr 1; exact Fin.ext (show c.1 = j - 1 by omega)
        · have h2 : j ≠ c.1 + 1 := by omega
          simp only [h2, h3, hc, ↓reduceDIte, ↓reduceIte]
      · simp only [haj, ↓reduceIte, zero_mul, tridiagUnder, Matrix.of_apply]
        have h1 : a.1 ≠ c.1 := by omega
        have h2 : a.1 ≠ c.1 + 1 := by omega
        have h3 : ¬ (a.1 + 1 = c.1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hZ_eq : B_j_ext * Y_C = Z_C := by
    ext a ℓ
    simp only [Matrix.mul_apply, B_j_ext, Z_C, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · have hjm : j - 1 + 1 = j := by omega
      simp [hjm]
    · intro c _ hc
      have hne : c.1 + 1 ≠ j := fun h => hc (Fin.ext (show c.1 = j - 1 by omega))
      simp [hne]
    · simp
  have hζ_norm : ∀ ℓ : Fin r,
      ‖matCLM Z_C (stdBasisVec ℓ)‖ = |β_sub ⟨j - 1, by omega⟩ * Y_C ⟨j - 1, by omega⟩ ℓ| := by
    intro ℓ
    have hsq : ‖matCLM Z_C (stdBasisVec ℓ)‖ ^ 2 =
        |β_sub ⟨j - 1, by omega⟩ * Y_C ⟨j - 1, by omega⟩ ℓ| ^ 2 := by
      rw [sq_abs, norm_sq_eq_dotProduct]
      simp [matCLM_apply, stdBasisVec, Z_C, dotProduct, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have h := lemma_lifted_trapping_of_prefix hsorted R hι_iso hι_orth hT_prefix hYC θ hTYC
  rw [hZ_eq] at h
  refine ⟨fun ℓ => ?_, h.2⟩
  simpa only [hζ_norm ℓ] using h.1 ℓ

/-- **Theorem 5.2 (`thm:rank-collapse`, eqs. (5.4)–(5.5)) & Theorem 6.1(iii) transfer**:
Simultaneous cluster rank-`m_i` collapse:
1. Exact orthogonal splitting `X_C = X_core + ΔX_C` (`X_coreᵀ * ΔX_C = 0`),
2. `matCLM ΔX_C = R.D ∘ (1 - E_i^{(0)}) ∘ Ψ_C`,
3. `rank(X_core) ≤ m_i := finrank (ran Π_i)`,
4. `‖ΔX_C‖_2 ≤ ‖R.D‖ * η_C`,
5. Whenever `γ_i(C) > 0` and `Q_nextᵀ Q_next = 1`:
   `frobNorm ΔX_C ≤ min (‖R.D‖ * η_{C,F}) ((frobNorm (F_j * Y_C) + frobNorm Z_C) / γ_i(C))` (eq. (5.5)),
6. Whenever `m_i < r`: `singVal X_C ⟨m_i, _⟩ ≤ ‖ΔX_C‖ ≤ ‖R.D‖ * η_C`. -/
theorem theorem_rank_collapse {N M_j M_k M r p_next : ℕ}
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {Z_C : Matrix (Fin p_next) (Fin r) ℝ}
    (hcluster_rec : T_under * (prefixIncl hMj * Y_C) =
      prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) + ι_next * Z_C) :
    let Ψ_C := (R.Φ_plus.comp (matCLM (prefixIncl (hMj.trans hM)))).comp (matCLM Y_C)
    let X_C := (Q * prefixIncl (hMj.trans hM)) * Y_C
    let X_core := sd.proj i * X_C
    let ΔX_C := (1 - sd.proj i) * X_C
    let F_j := (A * (Q * prefixIncl hM) - Q * T_under) * prefixIncl hMj
    let m_i := Module.finrank ℝ (LinearMap.range (matCLM (sd.proj i)).toLinearMap)
    let η_C := (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / eigGap sd hs i
    X_C = X_core + ΔX_C ∧
    X_coreᵀ * ΔX_C = 0 ∧
    matCLM ΔX_C = R.D.comp ((1 - sheetMap (sd.proj i)).comp Ψ_C) ∧
    Module.finrank ℝ (LinearMap.range (matCLM X_core).toLinearMap) ≤ m_i ∧
    ‖ΔX_C‖ ≤ ‖R.D‖ * η_C ∧
    (0 < clusterSep sd hs hr i θ →
      let η_CF := (frobNorm Z_C + Real.sqrt r * α) / clusterSep sd hs hr i θ
      frobNorm ΔX_C ≤ ‖R.D‖ * η_CF ∧
      ((Q * ι_next)ᵀ * (Q * ι_next) = 1 →
        frobNorm ΔX_C ≤ min (‖R.D‖ * η_CF)
          ((frobNorm (F_j * Y_C) + frobNorm Z_C) / clusterSep sd hs hr i θ))) ∧
    (∀ hmi : m_i < r, singVal X_C ⟨m_i, by simpa using hmi⟩ ≤ ‖ΔX_C‖) := by
  intro Ψ_C X_C X_core ΔX_C F_j m_i η_C
  obtain ⟨_, _, _, _, hDX, hphys⟩ :=
    cluster_lifting_identities R hYC θ hι_iso hι_orth hcluster_rec
  obtain ⟨_, htrap⟩ := lemma_lifted_trapping hsorted R hYC θ hι_iso hι_orth hcluster_rec
  obtain ⟨hη_spec, hη_F⟩ := htrap hs hr i
  have hsplit : X_C = X_core + ΔX_C := by
    dsimp only [X_core, ΔX_C]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have horth : X_coreᵀ * ΔX_C = 0 := by
    dsimp only [X_core, ΔX_C]
    have hsym : (sd.proj i)ᵀ = sd.proj i := sd.hproj_symm i
    rw [Matrix.transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (sd.proj i),
      Matrix.mul_sub, Matrix.mul_one, sd.hproj_idem i, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have hΔX_clm : matCLM ΔX_C = R.D.comp ((1 - sheetMap (sd.proj i)).comp Ψ_C) := by
    have halign_sub : R.D.comp (1 - sheetMap (sd.proj i)) = (matCLM (1 - sd.proj i)).comp R.D := by
      rw [ContinuousLinearMap.comp_sub, clm_comp_one, R.hD_align i, matCLM_sub, matCLM_one,
        ContinuousLinearMap.sub_comp, clm_one_comp]
    dsimp only [ΔX_C]
    rw [← ContinuousLinearMap.comp_assoc, halign_sub, ContinuousLinearMap.comp_assoc, hDX, matCLM_comp]
  have hrank : Module.finrank ℝ (LinearMap.range (matCLM X_core).toLinearMap) ≤ m_i := by
    have hle : LinearMap.range (matCLM X_core).toLinearMap ≤
        LinearMap.range (matCLM (sd.proj i)).toLinearMap := by
      intro y hy
      rcases hy with ⟨x, rfl⟩
      exact ⟨matCLM X_C x, by
        change matCLM (sd.proj i) (matCLM X_C x) = matCLM (sd.proj i * X_C) x
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp]⟩
    exact Submodule.finrank_mono hle
  have hΔX_spec : ‖ΔX_C‖ ≤ ‖R.D‖ * η_C := by
    rw [← matCLM_norm ΔX_C, hΔX_clm]
    calc ‖R.D.comp ((1 - sheetMap (sd.proj i)).comp Ψ_C)‖
        ≤ ‖R.D‖ * ‖(1 - sheetMap (sd.proj i)).comp Ψ_C‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R.D‖ * η_C := mul_le_mul_of_nonneg_left hη_spec (norm_nonneg R.D)
  refine ⟨hsplit, horth, hΔX_clm, hrank, hΔX_spec, fun hγ_pos => ?_, fun hmi => ?_⟩
  · -- Frobenius bounds (eq. (5.5))
    intro η_CF
    have hF1 : frobNorm ΔX_C ≤ ‖R.D‖ * η_CF := by
      rw [← opFrobNorm_matCLM ΔX_C, hΔX_clm]
      exact (opFrobNorm_comp_le R.D _).trans
        (mul_le_mul_of_nonneg_left (hη_F hγ_pos) (norm_nonneg R.D))
    refine ⟨hF1, fun hQn_iso => le_min hF1 ?_⟩
    set γ_i := clusterSep sd hs hr i θ
    have hcol_le : ∀ ℓ : Fin r,
        γ_i * ‖matCLM ΔX_C (stdBasisVec ℓ)‖ ≤
          ‖matCLM (F_j * Y_C) (stdBasisVec ℓ)‖ + ‖matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ)‖ := by
      intro ℓ
      have hphys_g := phys_complement_shift_ge sd i (θ ℓ) γ_i hγ_pos.le
        (fun p hp => clusterSep_le sd hs hr i θ hp ℓ) (matCLM X_C (stdBasisVec ℓ))
      have hcol_eq : matCLM (A - θ ℓ • 1) (matCLM X_C (stdBasisVec ℓ)) =
          matCLM (F_j * Y_C) (stdBasisVec ℓ) + matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ) := by
        have hcol_mat : ((A - θ ℓ • 1) * X_C) *ᵥ (stdBasisVec ℓ).ofLp =
            (A * X_C - X_C * Matrix.diagonal θ) *ᵥ (stdBasisVec ℓ).ofLp := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.sub_mulVec,
            Matrix.smul_mulVec]
          congr 1
          rw [← Matrix.mulVec_mulVec (stdBasisVec ℓ).ofLp X_C (Matrix.diagonal θ)]
          have hd : Matrix.diagonal θ *ᵥ (stdBasisVec ℓ).ofLp = θ ℓ • (stdBasisVec ℓ).ofLp := by
            ext j; simp only [stdBasisVec, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply]
            split_ifs with hj
            · subst hj; ring
            · ring
          rw [hd, Matrix.mulVec_smul]
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp, ← add_apply, ← matCLM_add]
        ext j
        simp only [matCLM_apply, WithLp.ofLp_toLp]
        rw [hcol_mat, hphys]
      have hΔ_col : matCLM (1 - sd.proj i) (matCLM X_C (stdBasisVec ℓ)) = matCLM ΔX_C (stdBasisVec ℓ) := by
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp]
      rw [hΔ_col, hcol_eq] at hphys_g
      exact (hphys_g.1.trans hphys_g.2).trans (norm_add_le _ _)
    have hF_mul : γ_i * frobNorm ΔX_C ≤ frobNorm (F_j * Y_C) + frobNorm Z_C := by
      have h1 : γ_i * frobNorm ΔX_C =
          Real.sqrt (∑ ℓ : Fin r, (γ_i * ‖matCLM ΔX_C (stdBasisVec ℓ)‖) ^ 2) := by
        rw [← opFrobNorm_matCLM ΔX_C]; unfold opFrobNorm opFrobNormSq
        conv_lhs => rw [← Real.sqrt_sq hγ_pos.le]
        rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun ℓ _ => by rw [mul_pow]
      have h2 : ∑ ℓ : Fin r, (γ_i * ‖matCLM ΔX_C (stdBasisVec ℓ)‖) ^ 2 ≤
          ∑ ℓ : Fin r, (‖matCLM (F_j * Y_C) (stdBasisVec ℓ)‖ +
            ‖matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ)‖) ^ 2 :=
        Finset.sum_le_sum fun ℓ _ => pow_le_pow_left₀ (mul_nonneg hγ_pos.le (norm_nonneg _)) (hcol_le ℓ) 2
      have h3 := sqrt_sum_add_sq_le
        (fun ℓ : Fin r => ‖matCLM (F_j * Y_C) (stdBasisVec ℓ)‖)
        (fun ℓ : Fin r => ‖matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ)‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hFY : Real.sqrt (∑ ℓ : Fin r, ‖matCLM (F_j * Y_C) (stdBasisVec ℓ)‖ ^ 2) = frobNorm (F_j * Y_C) := by
        rw [← opFrobNorm_matCLM]; rfl
      have hQZ : Real.sqrt (∑ ℓ : Fin r, ‖matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ)‖ ^ 2) = frobNorm Z_C := by
        have : Real.sqrt (∑ ℓ : Fin r, ‖matCLM (Q * ι_next * Z_C) (stdBasisVec ℓ)‖ ^ 2) =
            frobNorm ((Q * ι_next) * Z_C) := by rw [← opFrobNorm_matCLM]; rfl
        rw [this, frobNorm_mul_isometry_left hQn_iso]
      rw [hFY, hQZ] at h3
      rw [h1]
      exact (Real.sqrt_le_sqrt h2).trans h3
    exact (le_div_iff₀ hγ_pos).mpr (by linarith)
  · -- Rank collapse `σ_{m_i+1}(X_C) ≤ ‖ΔX_C‖` (0-indexed `⟨m_i, _⟩`)
    rw [hsplit]
    exact singVal_le_l2_opNorm_of_rank_le (by simpa using hmi) hrank

/-- **Theorem 5.3 (`thm:bright-dark`) & Theorem 6.1(iii) transfer**:
Lifted bright/dark subspace decomposition `L_C = ran Ψ_C`, `L_dark = ker(Π_i D|_{L_C})`,
`L_bright = L_C ∩ L_darkᗮ`:
1. `finrank L_C = r`, `finrank L_bright + finrank L_dark = r`,
2. `finrank L_bright ≤ m_i` and `r - m_i ≤ finrank L_dark`,
3. Every unit dark state `ψ ∈ L_dark` obeys:
   - `‖(R.op - λ_i I) ψ‖ ≤ √(δ_C² + ‖Z_C‖²)`,
   - `‖(1 - E_i^{(0)}) ψ‖ ≤ η_C`,
   - `‖R.D ψ‖ ≤ ‖R.D‖ * η_C`. -/
theorem theorem_bright_dark {N M_j M_k M r p_next : ℕ}
    {hMj : M_j ≤ M_k} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    (hs : 1 < sd.s) (hr : 0 < r) (i : Fin sd.s)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Y_C : Matrix (Fin M_j) (Fin r) ℝ} (hYC : Y_Cᵀ * Y_C = 1)
    (θ : Fin r → ℝ)
    {ι_next : Matrix (Fin M) (Fin p_next) ℝ}
    (hι_iso : ι_nextᵀ * ι_next = 1)
    (hι_orth : (prefixIncl (hMj.trans hM))ᵀ * ι_next = 0)
    {Z_C : Matrix (Fin p_next) (Fin r) ℝ}
    (hcluster_rec : T_under * (prefixIncl hMj * Y_C) =
      prefixIncl (hMj.trans hM) * (Y_C * Matrix.diagonal θ) + ι_next * Z_C) :
    let Ψ_C := (R.Φ_plus.comp (matCLM (prefixIncl (hMj.trans hM)))).comp (matCLM Y_C)
    let L_C : Submodule ℝ (SheetSpace N) := LinearMap.range Ψ_C.toLinearMap
    let L_dark : Submodule ℝ (SheetSpace N) :=
      L_C ⊓ LinearMap.ker ((matCLM (sd.proj i)).comp R.D).toLinearMap
    let L_bright : Submodule ℝ (SheetSpace N) := L_C ⊓ L_darkᗮ
    let m_i := Module.finrank ℝ (LinearMap.range (matCLM (sd.proj i)).toLinearMap)
    let η_C := (Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) + α) / eigGap sd hs i
    Module.finrank ℝ L_C = r ∧
    Module.finrank ℝ L_bright + Module.finrank ℝ L_dark = r ∧
    Module.finrank ℝ L_bright ≤ m_i ∧
    r - m_i ≤ Module.finrank ℝ L_dark ∧
    (∀ ψ : SheetSpace N, ψ ∈ L_dark → ‖ψ‖ = 1 →
      ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ≤
        Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) ∧
      ‖(1 - sheetMap (sd.proj i)) ψ‖ ≤ η_C ∧
      ‖R.D ψ‖ ≤ ‖R.D‖ * η_C) := by
  intro Ψ_C L_C L_dark L_bright m_i η_C
  obtain ⟨hΨ_iso, hΦn_iso, hΨ_orth, hrec, hDX, _⟩ :=
    cluster_lifting_identities R hYC θ hι_iso hι_orth hcluster_rec
  obtain ⟨_, htrap⟩ := lemma_lifted_trapping hsorted R hYC θ hι_iso hι_orth hcluster_rec
  obtain ⟨hη_spec, _⟩ := htrap hs hr i
  set Φ_next := R.Φ_plus.comp (matCLM ι_next)
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΨ_inner : ∀ x y : EuclideanSpace ℝ (Fin r), ⟪Ψ_C x, Ψ_C y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
      one_apply_eq_self]
  have hΨ_inj : Function.Injective Ψ_C.toLinearMap := fun x y hxy => by
    have h0 : ‖Ψ_C (x - y)‖ = 0 := by rw [map_sub, show Ψ_C x = Ψ_C y from hxy, sub_self, norm_zero]
    rw [hΨ_norm] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hΦn_norm : ∀ y : EuclideanSpace ℝ (Fin p_next), ‖Φ_next y‖ = ‖y‖ := fun y => by
    have hsq : ‖Φ_next y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΦn_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have horth_inner : ∀ (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin p_next)),
      ⟪Ψ_C x, Φ_next y⟫_ℝ = 0 := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_orth,
      zero_apply, inner_zero_right]
  -- Pull back `L_dark` and `L_bright` to `EuclideanSpace ℝ (Fin r)` via the isometry `Ψ_C`
  set X_core : Matrix (Fin N) (Fin r) ℝ := sd.proj i * ((Q * prefixIncl (hMj.trans hM)) * Y_C)
  set K_w : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.ker (matCLM X_core).toLinearMap
  have hL_C_dim : Module.finrank ℝ L_C = r := by
    have := LinearMap.finrank_range_of_inj hΨ_inj
    simpa [L_C, finrank_euclideanSpace] using this
  have hL_dark_eq : L_dark = K_w.map Ψ_C.toLinearMap := by
    ext ψ
    simp only [L_dark, L_C, K_w, Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker,
      Submodule.mem_map, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨⟨w, rfl⟩, h0⟩
      refine ⟨w, ?_, rfl⟩
      have heq : ((matCLM (sd.proj i)).comp R.D) (Ψ_C w) = matCLM X_core w := by
        rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc, hDX, matCLM_comp]
      rwa [heq] at h0
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, ?_⟩
      have heq : ((matCLM (sd.proj i)).comp R.D) (Ψ_C w) = matCLM X_core w := by
        rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc, hDX, matCLM_comp]
      rw [heq]; exact hw
  have hL_bright_eq : L_bright = K_wᗮ.map Ψ_C.toLinearMap := by
    ext ψ
    simp only [L_bright, L_C, Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨⟨w, rfl⟩, horth⟩
      refine ⟨w, ?_, rfl⟩
      intro u hu
      have hu' : Ψ_C u ∈ L_dark := by rw [hL_dark_eq]; exact ⟨u, hu, rfl⟩
      have h0 : ⟪Ψ_C u, Ψ_C w⟫_ℝ = 0 := horth (Ψ_C u) hu'
      rwa [hΨ_inner] at h0
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, ?_⟩
      intro v hv
      rw [hL_dark_eq] at hv
      rcases hv with ⟨u, hu, rfl⟩
      change ⟪Ψ_C u, Ψ_C w⟫_ℝ = 0
      rw [hΨ_inner]
      exact hw u hu
  have hdark_dim' : Module.finrank ℝ L_dark = Module.finrank ℝ K_w := by
    rw [hL_dark_eq]
    exact (Submodule.equivMapOfInjective Ψ_C.toLinearMap hΨ_inj K_w).finrank_eq.symm
  have hbright_dim' : Module.finrank ℝ L_bright = Module.finrank ℝ K_wᗮ := by
    rw [hL_bright_eq]
    exact (Submodule.equivMapOfInjective Ψ_C.toLinearMap hΨ_inj K_wᗮ).finrank_eq.symm
  have hsum_K : Module.finrank ℝ K_w + Module.finrank ℝ K_wᗮ = r := by
    have := Submodule.finrank_add_finrank_orthogonal K_w
    simpa [finrank_euclideanSpace] using this
  have hrn : Module.finrank ℝ (LinearMap.range (matCLM X_core).toLinearMap) +
      Module.finrank ℝ K_w = r := by
    have := LinearMap.finrank_range_add_finrank_ker (matCLM X_core).toLinearMap
    simpa [K_w, finrank_euclideanSpace] using this
  have hrank_le : Module.finrank ℝ (LinearMap.range (matCLM X_core).toLinearMap) ≤ m_i := by
    have hle : LinearMap.range (matCLM X_core).toLinearMap ≤
        LinearMap.range (matCLM (sd.proj i)).toLinearMap := by
      intro y hy
      rcases hy with ⟨x, rfl⟩
      exact ⟨matCLM ((Q * prefixIncl (hMj.trans hM)) * Y_C) x, by
        change matCLM (sd.proj i) _ = matCLM (sd.proj i * _) x
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp]⟩
    exact Submodule.finrank_mono hle
  have hbright_le : Module.finrank ℝ L_bright ≤ m_i := by omega
  have hdark_ge : r - m_i ≤ Module.finrank ℝ L_dark := by omega
  refine ⟨hL_C_dim, by omega, hbright_le, hdark_ge, fun ψ hψ_dark hψ1 => ?_⟩
  rcases hψ_dark.1 with ⟨w, rfl⟩
  have hw1 : ‖w‖ = 1 := by simpa [hΨ_norm] using hψ1
  have hPD : matCLM (sd.proj i) (R.D (Ψ_C w)) = 0 := hψ_dark.2
  -- 1. Residual bound `‖(R.op - λ_i I) (Ψ_C w)‖ ≤ √(δ_C² + ‖Z_C‖²)`
  have hres_le : ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C w)‖ ≤
      Real.sqrt (clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2) := by
    have heq : (R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C w) =
        Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) + Φ_next (matCLM Z_C w) := by
      have hrec_w : R.op (Ψ_C w) =
          Ψ_C (matCLM (Matrix.diagonal θ) w) + Φ_next (matCLM Z_C w) := by
        have h0 := congrArg (fun f => f w) hrec
        simpa only [Ψ_C, ContinuousLinearMap.comp_apply, add_apply] using h0
      have hsub : Ψ_C (matCLM (Matrix.diagonal θ - sd.lam i • 1) w) =
          Ψ_C (matCLM (Matrix.diagonal θ) w) - sd.lam i • Ψ_C w := by
        rw [matCLM_sub, matCLM_smul, matCLM_one, sub_apply, smul_apply, one_apply_eq_self,
          map_sub, map_smul]
      rw [hsub]
      change R.op (Ψ_C w) - sd.lam i • Ψ_C w = _
      rw [hrec_w]; abel
    have hsq : ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (Ψ_C w)‖ ^ 2 ≤
        clusterSpread hr θ (sd.lam i) ^ 2 + ‖Z_C‖ ^ 2 := by
      rw [heq, norm_add_sq_real, horth_inner, mul_zero, add_zero, hΨ_norm, hΦn_norm]
      have hdiag_le : ‖matCLM (Matrix.diagonal θ - sd.lam i • 1) w‖ ^ 2 ≤
          clusterSpread hr θ (sd.lam i) ^ 2 := by
        have h1 : ‖matCLM (Matrix.diagonal θ - sd.lam i • 1) w‖ ^ 2 ≤
            clusterSpread hr θ (sd.lam i) ^ 2 * ‖w‖ ^ 2 := by
          rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq,
            dotProduct_self_eq_sum_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hcomp : ((Matrix.diagonal θ - sd.lam i • 1) *ᵥ w.ofLp) ℓ =
              (θ ℓ - sd.lam i) * w.ofLp ℓ := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            simp [Matrix.mulVec_diagonal, sub_mul]
          rw [hcomp, mul_pow]
          have hle : (θ ℓ - sd.lam i) ^ 2 ≤ clusterSpread hr θ (sd.lam i) ^ 2 := by
            rw [← sq_abs (θ ℓ - sd.lam i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_clusterSpread hr θ (sd.lam i) ℓ) 2
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        simpa [hw1] using h1
      have hZ_le : ‖matCLM Z_C w‖ ^ 2 ≤ ‖Z_C‖ ^ 2 := by
        have h := (matCLM Z_C).le_opNorm w
        rw [matCLM_norm, hw1, mul_one] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  -- 2. Core trapping `‖(1 - E_i) (Ψ_C w)‖ ≤ η_C`
  have htrap_w : ‖(1 - sheetMap (sd.proj i)) (Ψ_C w)‖ ≤ η_C := by
    have h := ((1 - sheetMap (sd.proj i)).comp Ψ_C).le_opNorm w
    rw [hw1, mul_one] at h
    exact h.trans hη_spec
  -- 3. Physical annihilation `‖R.D (Ψ_C w)‖ ≤ ‖R.D‖ * η_C`
  have hD_eq : R.D (Ψ_C w) = R.D ((1 - sheetMap (sd.proj i)) (Ψ_C w)) := by
    have halign := congrArg (fun f => f (Ψ_C w)) (R.hD_align i)
    simp only [ContinuousLinearMap.comp_apply] at halign
    change R.D (Ψ_C w) = R.D (Ψ_C w - sheetMap (sd.proj i) (Ψ_C w))
    rw [map_sub, halign, hPD, sub_zero]
  have hD_le : ‖R.D (Ψ_C w)‖ ≤ ‖R.D‖ * η_C := by
    rw [hD_eq]
    exact (R.D.le_opNorm _).trans (mul_le_mul_of_nonneg_left htrap_w (norm_nonneg R.D))
  exact ⟨hres_le, htrap_w, hD_le⟩

theorem corollary_svd_extract_general {N r m_i : ℕ}
    {P_i : Matrix (Fin N) (Fin N) ℝ} (hP_idem : P_i * P_i = P_i)
    (X_C : Matrix (Fin N) (Fin r) ℝ) :
    let ΔX_C := (1 - P_i) * X_C
    (∀ (W : Matrix (Fin r) (Fin m_i) ℝ) (U : Matrix (Fin N) (Fin m_i) ℝ)
       (σ : Fin m_i → ℝ) (σ_min : ℝ),
       Wᵀ * W = 1 →
       0 < σ_min →
       (∀ p : Fin m_i, σ_min ≤ σ p) →
       X_C * W = U * Matrix.diagonal σ →
       ‖(1 - P_i) * U‖ ≤ ‖ΔX_C‖ / σ_min) ∧
    (∀ (hmi_pos : 0 < m_i) (hmi_le : m_i ≤ r),
       let σ_min := singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩
       0 < σ_min →
       ∃ (U : Matrix (Fin N) (Fin m_i) ℝ) (W : Matrix (Fin r) (Fin m_i) ℝ),
         Uᵀ * U = 1 ∧ Wᵀ * W = 1 ∧
         X_C * W = U * Matrix.diagonal (fun p : Fin m_i => singVal X_C ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩) ∧
         ‖(1 - P_i) * U‖ ≤ ‖ΔX_C‖ / σ_min) := by
  intro ΔX_C
  have _ := hP_idem
  have hpart1 : ∀ (W : Matrix (Fin r) (Fin m_i) ℝ) (U : Matrix (Fin N) (Fin m_i) ℝ)
      (σ : Fin m_i → ℝ) (σ_min : ℝ),
      Wᵀ * W = 1 → 0 < σ_min → (∀ p : Fin m_i, σ_min ≤ σ p) →
      X_C * W = U * Matrix.diagonal σ →
      ‖(1 - P_i) * U‖ ≤ ‖ΔX_C‖ / σ_min := by
    intro W U σ σ_min hW hσ_pos hσ_ge hSVD
    set Dinv : Matrix (Fin m_i) (Fin m_i) ℝ := Matrix.diagonal (fun p => (σ p)⁻¹)
    have hU_eq : U = X_C * W * Dinv := by
      have hDD : Matrix.diagonal σ * Dinv = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext p q
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hpq
        · exact mul_inv_cancel₀ (lt_of_lt_of_le hσ_pos (hσ_ge p)).ne'
        · rfl
      rw [hSVD, Matrix.mul_assoc, hDD, Matrix.mul_one]
    have hcomp : (1 - P_i) * U = ΔX_C * (W * Dinv) := by
      rw [hU_eq]; dsimp only [ΔX_C]; simp only [Matrix.mul_assoc]
    have hW_norm : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_isometry hW
    have hD_norm : ‖Dinv‖ ≤ σ_min⁻¹ := by
      rw [l2_opNorm_le_iff_dotProduct (inv_nonneg.mpr hσ_pos.le)]
      intro x
      rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Matrix.mulVec_diagonal, mul_pow]
      have hle : (σ p)⁻¹ ^ 2 ≤ σ_min⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hσ_pos (hσ_ge p)).le)
          (inv_anti₀ hσ_pos (hσ_ge p)) 2
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    rw [hcomp, div_eq_mul_inv]
    calc ‖ΔX_C * (W * Dinv)‖
        ≤ ‖ΔX_C‖ * ‖W * Dinv‖ := l2_opNorm_mul_le _ _
      _ ≤ ‖ΔX_C‖ * (‖W‖ * ‖Dinv‖) := mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖ΔX_C‖ * (1 * σ_min⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hW_norm hD_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = ‖ΔX_C‖ * σ_min⁻¹ := by rw [one_mul]
  refine ⟨hpart1, ?_⟩
  intro hmi_pos hmi_le σ_min hσ_pos
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X_C
  set b := eigBasis₀ hPSD.1
  set σ : Fin m_i → ℝ := fun p => singVal X_C ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩
  have hσ_ge : ∀ p : Fin m_i, σ_min ≤ σ p := fun p =>
    singVal_antitone X_C (show (⟨p.1, _⟩ : Fin (Fintype.card (Fin r))) ≤ ⟨m_i - 1, _⟩ by
      change p.1 ≤ m_i - 1; omega)
  set W : Matrix (Fin r) (Fin m_i) ℝ :=
    Matrix.of fun j p => (b ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩).ofLp j
  set U : Matrix (Fin N) (Fin m_i) ℝ := X_C * W * Matrix.diagonal (fun p => (σ p)⁻¹)
  have hW_iso : Wᵀ * W = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ x : Fin r, (b ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩).ofLp x *
        (b ⟨q.1, by simpa using lt_of_lt_of_le q.2 hmi_le⟩).ofLp x) =
        ⟪b ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩,
         b ⟨q.1, by simpa using lt_of_lt_of_le q.2 hmi_le⟩⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
    · have hne : (⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩ : Fin (Fintype.card (Fin r))) ≠
          ⟨q.1, by simpa using lt_of_lt_of_le q.2 hmi_le⟩ := fun h => hpq (Fin.ext (Fin.mk.inj h))
      simp [hpq, b.orthonormal.2 hne]
  have hXTX_W : (X_Cᵀ * X_C) * W = W * Matrix.diagonal (fun p => (σ p) ^ 2) := by
    ext j p
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, W, Matrix.of_apply]
    have heig := mulVec_eigBasis₀ hPSD.1 ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩
    have hXTX : X_Cᴴ * X_C = X_Cᵀ * X_C := by rw [conjTranspose_eq_transpose_real]
    have heig' : (X_Cᵀ * X_C) *ᵥ (b ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩).ofLp =
        (σ p ^ 2) • (b ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩).ofLp := by
      rw [← hXTX, singVal_sq X_C ⟨p.1, by simpa using lt_of_lt_of_le p.2 hmi_le⟩]
      exact heig
    have hj := congrFun heig' j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    change ∑ k : Fin r, (X_Cᵀ * X_C) j k * (b ⟨p.1, _⟩).ofLp k =
      (b ⟨p.1, _⟩).ofLp j * σ p ^ 2
    rw [hj, mul_comm]
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Matrix.diagonal (fun p => (σ p)⁻¹) * (Wᵀ * X_Cᵀ) * (X_C * W * Matrix.diagonal (fun p => (σ p)⁻¹))
        = Matrix.diagonal (fun p => (σ p)⁻¹) * (Wᵀ * ((X_Cᵀ * X_C) * W)) *
            Matrix.diagonal (fun p => (σ p)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => (σ p)⁻¹) * (Wᵀ * W * Matrix.diagonal (fun p => (σ p) ^ 2)) *
            Matrix.diagonal (fun p => (σ p)⁻¹) := by rw [hXTX_W]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => (σ p)⁻¹) * Matrix.diagonal (fun p => (σ p) ^ 2) *
            Matrix.diagonal (fun p => (σ p)⁻¹) := by rw [hW_iso, Matrix.one_mul]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext p q; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hpq
            · have hp0 : σ p ≠ 0 := (lt_of_lt_of_le hσ_pos (hσ_ge p)).ne'
              field_simp [hp0]
            · rfl
  have hSVD : X_C * W = U * Matrix.diagonal σ := by
    dsimp only [U]
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun p => (σ p)⁻¹ * σ p) = 1 := by
      ext p q; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hpq
      · exact inv_mul_cancel₀ (lt_of_lt_of_le hσ_pos (hσ_ge p)).ne'
      · rfl
    rw [h1, Matrix.mul_one]
  exact ⟨U, W, hU_iso, hW_iso, hSVD, hpart1 W U σ σ_min hW_iso hσ_pos hσ_ge hSVD⟩

/-- **Corollary 5.4 (`cor:svd-extract`) — simple eigenvalue (`m_i = 1`, `Π_i = v_i v_iᵀ`)**:
With `c_C := X_Cᵀ *ᵥ v_i` and `ΔX_C := (1 - v_i v_iᵀ) * X_C`:
1. `X_C = v_i c_Cᵀ + ΔX_C` and `X_Cᵀ X_C = c_C c_Cᵀ + ΔX_Cᵀ ΔX_C`,
2. `‖c_C‖² ≤ σ_1(X_C)² ≤ ‖c_C‖² + ‖ΔX_C‖²` (hence `‖c_C‖ ≤ σ_1(X_C) ≤ ‖c_C‖ + ‖ΔX_C‖`),
3. Whenever `c_C ≠ 0`, `ψ_bright := Ψ_C (‖c_C‖⁻¹ • c_C)` is a unit vector spanning `L_bright`
   and every column `x_ℓ` satisfies `x_ℓ = (‖c_C‖ * ⟪Ψ_C e_ℓ, ψ_bright⟫) • v_i + Δx_ℓ`,
4. Every leading left singular vector `u_1` (`X_C *ᵥ w_1 = σ_1(X_C) • u_1`, `‖w_1‖ = 1`) satisfies
   `‖(1 - v_i v_iᵀ) *ᵥ u_1‖ ≤ ‖ΔX_C‖ / σ_1(X_C) ≤ ‖ΔX_C‖ / ‖c_C‖`. -/
theorem corollary_svd_extract_simple {N r : ℕ} (hr : 0 < r)
    {v_i : Fin N → ℝ} (hv_unit : v_i ⬝ᵥ v_i = 1)
    (X_C : Matrix (Fin N) (Fin r) ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ_C : EuclideanSpace ℝ (Fin r) →L[ℝ] H) (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec v_i v_i
    let c_C : Fin r → ℝ := X_Cᵀ *ᵥ v_i
    let ΔX_C : Matrix (Fin N) (Fin r) ℝ := (1 - P_i) * X_C
    let σ₁ : ℝ := singVal X_C ⟨0, by simpa using hr⟩
    X_C = Matrix.vecMulVec v_i c_C + ΔX_C ∧
    X_Cᵀ * X_C = Matrix.vecMulVec c_C c_C + ΔX_Cᵀ * ΔX_C ∧
    c_C ⬝ᵥ c_C ≤ σ₁ ^ 2 ∧
    σ₁ ^ 2 ≤ c_C ⬝ᵥ c_C + ‖ΔX_C‖ ^ 2 ∧
    ‖WithLp.toLp 2 c_C‖ ≤ σ₁ ∧
    σ₁ ≤ ‖WithLp.toLp 2 c_C‖ + ‖ΔX_C‖ ∧
    (0 < ‖WithLp.toLp 2 c_C‖ →
      let ψ_bright : H := Ψ_C (‖WithLp.toLp 2 c_C‖⁻¹ • WithLp.toLp 2 c_C)
      ‖ψ_bright‖ = 1 ∧
      (∀ ℓ : Fin r,
        (fun a => X_C a ℓ) =
          (‖WithLp.toLp 2 c_C‖ * ⟪Ψ_C (stdBasisVec ℓ), ψ_bright⟫_ℝ) • v_i +
            (fun a => ΔX_C a ℓ)) ∧
      (∀ (w₁ : EuclideanSpace ℝ (Fin r)) (u₁ : EuclideanSpace ℝ (Fin N)),
        ‖w₁‖ = 1 →
        matCLM X_C w₁ = σ₁ • u₁ →
        ‖matCLM (1 - P_i) u₁‖ ≤ ‖ΔX_C‖ / σ₁ ∧
        ‖ΔX_C‖ / σ₁ ≤ ‖ΔX_C‖ / ‖WithLp.toLp 2 c_C‖)) := by
  intro P_i c_C ΔX_C σ₁
  have hP_sym : P_iᵀ = P_i := by
    ext a b; simp [P_i, Matrix.vecMulVec_apply, mul_comm]
  have hP_idem : P_i * P_i = P_i := by
    ext a b
    simp only [Matrix.mul_apply, P_i, Matrix.vecMulVec_apply]
    calc ∑ k : Fin N, (v_i a * v_i k) * (v_i k * v_i b)
        = v_i a * (∑ k : Fin N, v_i k * v_i k) * v_i b := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = v_i a * 1 * v_i b := by rw [← dotProduct, hv_unit]
      _ = v_i a * v_i b := by ring
  have hPX : P_i * X_C = Matrix.vecMulVec v_i c_C := by
    ext a ℓ
    simp only [Matrix.mul_apply, P_i, c_C, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hX_split : X_C = Matrix.vecMulVec v_i c_C + ΔX_C := by
    dsimp only [ΔX_C]; rw [Matrix.sub_mul, Matrix.one_mul, hPX]; abel
  have hrank1_T : (Matrix.vecMulVec v_i c_C)ᵀ * Matrix.vecMulVec v_i c_C = Matrix.vecMulVec c_C c_C := by
    ext j ℓ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin N, (v_i k * c_C j) * (v_i k * c_C ℓ)
        = (∑ k : Fin N, v_i k * v_i k) * (c_C j * c_C ℓ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 * (c_C j * c_C ℓ) := by rw [← dotProduct, hv_unit]
      _ = c_C j * c_C ℓ := one_mul _
  have horth_c : (Matrix.vecMulVec v_i c_C)ᵀ * ΔX_C = 0 := by
    rw [← hPX]; dsimp only [ΔX_C]
    rw [Matrix.transpose_mul, hP_sym, Matrix.mul_assoc, ← Matrix.mul_assoc P_i,
      Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have horth_c' : ΔX_Cᵀ * Matrix.vecMulVec v_i c_C = 0 := by
    have := congrArg Matrix.transpose horth_c
    simpa [Matrix.transpose_mul] using this
  have hgram : X_Cᵀ * X_C = Matrix.vecMulVec c_C c_C + ΔX_Cᵀ * ΔX_C := by
    conv_lhs => rw [hX_split]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hrank1_T, horth_c, horth_c', add_zero, zero_add]
  have hσ₁_eq : σ₁ = ‖X_C‖ := singVal_zero_eq_l2_opNorm (by simpa using hr) X_C
  have hc_norm_sq : ‖WithLp.toLp 2 c_C‖ ^ 2 = c_C ⬝ᵥ c_C := norm_toLp_sq c_C
  have hcc_le : c_C ⬝ᵥ c_C ≤ σ₁ ^ 2 := by
    rw [hσ₁_eq]
    by_cases hc0 : c_C ⬝ᵥ c_C = 0
    · rw [hc0]; exact sq_nonneg _
    · have hc_pos : 0 < c_C ⬝ᵥ c_C := lt_of_le_of_ne (dotProduct_self_nonneg c_C) (Ne.symm hc0)
      have hquad : c_C ⬝ᵥ ((X_Cᵀ * X_C) *ᵥ c_C) =
          (c_C ⬝ᵥ c_C) ^ 2 + (ΔX_C *ᵥ c_C) ⬝ᵥ (ΔX_C *ᵥ c_C) := by
        rw [hgram, Matrix.add_mulVec, dotProduct_add, ← dotProduct_mulVec_self ΔX_C c_C]
        congr 1
        have h1 : Matrix.vecMulVec c_C c_C *ᵥ c_C = (c_C ⬝ᵥ c_C) • c_C := by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, dotProduct_smul, smul_eq_mul, sq]
      have hle := (l2_opNorm_le_iff_dotProduct (norm_nonneg X_C)).mp le_rfl c_C
      rw [dotProduct_mulVec_self X_C c_C] at hle
      have h2 : (c_C ⬝ᵥ c_C) ^ 2 ≤ ‖X_C‖ ^ 2 * (c_C ⬝ᵥ c_C) := by
        nlinarith [dotProduct_self_nonneg (ΔX_C *ᵥ c_C)]
      nlinarith
  have hσ_ub_sq : σ₁ ^ 2 ≤ c_C ⬝ᵥ c_C + ‖ΔX_C‖ ^ 2 := by
    rw [hσ₁_eq]
    have hle : ‖X_C‖ ≤ Real.sqrt (c_C ⬝ᵥ c_C + ‖ΔX_C‖ ^ 2) := by
      rw [l2_opNorm_le_iff_dotProduct (Real.sqrt_nonneg _),
        Real.sq_sqrt (add_nonneg (dotProduct_self_nonneg c_C) (sq_nonneg _))]
      intro w
      rw [dotProduct_mulVec_self, hgram, Matrix.add_mulVec, dotProduct_add, ← dotProduct_mulVec_self]
      have h1 : w ⬝ᵥ (Matrix.vecMulVec c_C c_C *ᵥ w) = (c_C ⬝ᵥ w) ^ 2 := by
        have hmw : Matrix.vecMulVec c_C c_C *ᵥ w = (c_C ⬝ᵥ w) • c_C := by
          ext j; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmw, dotProduct_smul, smul_eq_mul, dotProduct_comm w c_C, sq]
      have hcs : (c_C ⬝ᵥ w) ^ 2 ≤ (c_C ⬝ᵥ c_C) * (w ⬝ᵥ w) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c_C w
      have hΔ := (l2_opNorm_le_iff_dotProduct (norm_nonneg ΔX_C)).mp le_rfl w
      rw [h1]; nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg X_C) hle 2
    rwa [Real.sq_sqrt (add_nonneg (dotProduct_self_nonneg c_C) (sq_nonneg _))] at hsq
  have hc_le_σ : ‖WithLp.toLp 2 c_C‖ ≤ σ₁ := by
    refine le_of_sq_le_sq ?_ (singVal_nonneg X_C _)
    rw [hc_norm_sq]; exact hcc_le
  have hσ_le_add : σ₁ ≤ ‖WithLp.toLp 2 c_C‖ + ‖ΔX_C‖ := by
    have hsq : σ₁ ^ 2 ≤ (‖WithLp.toLp 2 c_C‖ + ‖ΔX_C‖) ^ 2 := by
      have : (‖WithLp.toLp 2 c_C‖ + ‖ΔX_C‖) ^ 2 =
          c_C ⬝ᵥ c_C + 2 * ‖WithLp.toLp 2 c_C‖ * ‖ΔX_C‖ + ‖ΔX_C‖ ^ 2 := by
        rw [add_sq, hc_norm_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 c_C), norm_nonneg ΔX_C]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨hX_split, hgram, hcc_le, hσ_ub_sq, hc_le_σ, hσ_le_add, fun hc_pos => ?_⟩
  intro ψ_bright
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΨ_inner : ∀ x y : EuclideanSpace ℝ (Fin r), ⟪Ψ_C x, Ψ_C y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
      one_apply_eq_self]
  have hψb1 : ‖ψ_bright‖ = 1 := by
    dsimp only [ψ_bright]
    rw [hΨ_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      inv_mul_cancel₀ hc_pos.ne']
  have hcol_decomp : ∀ ℓ : Fin r,
      (fun a => X_C a ℓ) =
        (‖WithLp.toLp 2 c_C‖ * ⟪Ψ_C (stdBasisVec ℓ), ψ_bright⟫_ℝ) • v_i + (fun a => ΔX_C a ℓ) := by
    intro ℓ
    have hcoeff : ‖WithLp.toLp 2 c_C‖ * ⟪Ψ_C (stdBasisVec ℓ), ψ_bright⟫_ℝ = c_C ℓ := by
      dsimp only [ψ_bright]
      rw [hΨ_inner, inner_smul_right]
      have hin : ⟪stdBasisVec ℓ, WithLp.toLp 2 c_C⟫_ℝ = c_C ℓ := by
        simp only [stdBasisVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        rw [Finset.sum_eq_single ℓ]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      rw [hin]; field_simp [hc_pos.ne']
    rw [hcoeff]
    ext a
    have h := congrFun (congrFun hX_split a) ℓ
    simpa [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using h
  refine ⟨hψb1, hcol_decomp, fun w₁ u₁ hw1 hXu => ?_⟩
  have hσ_pos : 0 < σ₁ := lt_of_lt_of_le hc_pos hc_le_σ
  have h1 : ‖matCLM (1 - P_i) u₁‖ ≤ ‖ΔX_C‖ / σ₁ := by
    have hscale : σ₁ • matCLM (1 - P_i) u₁ = matCLM ΔX_C w₁ := by
      rw [← map_smul, ← hXu, ← ContinuousLinearMap.comp_apply, matCLM_comp]
    have hnorm : σ₁ * ‖matCLM (1 - P_i) u₁‖ = ‖matCLM ΔX_C w₁‖ := by
      rw [← abs_of_pos hσ_pos, ← Real.norm_eq_abs, ← norm_smul, hscale]
    have hle : ‖matCLM ΔX_C w₁‖ ≤ ‖ΔX_C‖ := by
      have := (matCLM ΔX_C).le_opNorm w₁
      rwa [matCLM_norm, hw1, mul_one] at this
    exact (le_div_iff₀ hσ_pos).mpr (by linarith)
  have h2 : ‖ΔX_C‖ / σ₁ ≤ ‖ΔX_C‖ / ‖WithLp.toLp 2 c_C‖ :=
    div_le_div_of_nonneg_left (norm_nonneg ΔX_C) hc_pos hc_le_σ
  exact ⟨h1, h2⟩

/-- **Remark 5.5 (`rem:ghost-birth`)**:
Degenerate perturbation core-alignment bound: for any bounded operator `E_i_A : H₀ →L H₀`
with `‖E_i_A‖ ≤ 1` (e.g., the spectral projection of `R.op` onto `[λ_i - α, λ_i + α]`)
satisfying `∀ ψ, ‖(R.op - λ_i I) (E_i_A ψ)‖ ≤ α * ‖E_i_A ψ‖`, whenever `s ≥ 2` (`hs : 1 < sd.s`):
1. `∀ ψ, ‖(A₀ - λ_i I) (E_i_A ψ)‖ ≤ 2 α ‖E_i_A ψ‖`,
2. `‖(1 - E_i^{(0)}) ∘ E_i_A‖ ≤ 2 α / g_i`,
3. `‖(1 - Π_i) ∘ D ∘ E_i_A‖ ≤ 2 α ‖D‖ / g_i`.

*(Note: the concrete separated-band spectral projection `E_i(R.op)` on `SheetSpace N` under
`0 < α < g_i / 2`, the contraction bound `‖H_i‖ ≤ 1`, and the exact projected Taylor expansion
`E_i(R.op) p(R.op) φ` are now formally proved in `BackwardError.BandProjector` via
`band_projector_of_isolated_band`, `projected_taylor_identity`, and
`theorem_remark_ghost_birth_complete`.)* -/
theorem remark_ghost_birth {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hs : 1 < sd.s) (i : Fin sd.s)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    (E_i_A : SheetSpace N →L[ℝ] SheetSpace N) (hE_norm : ‖E_i_A‖ ≤ 1)
    (hE_band : ∀ ψ : SheetSpace N,
      ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i_A ψ)‖ ≤ α * ‖E_i_A ψ‖) :
    (∀ ψ : SheetSpace N,
      ‖(sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i_A ψ)‖ ≤
        2 * α * ‖E_i_A ψ‖) ∧
    ‖(1 - sheetMap (sd.proj i)).comp E_i_A‖ ≤ 2 * α / eigGap sd hs i ∧
    ‖(matCLM ((1 : Matrix (Fin N) (Fin N) ℝ) - sd.proj i)).comp (R.D.comp E_i_A)‖ ≤
      2 * α * ‖R.D‖ / eigGap sd hs i := by
  set g_i := eigGap sd hs i
  have hg_pos : 0 < g_i := eigGap_pos sd hs i
  have h1 : ∀ ψ : SheetSpace N,
      ‖(sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i_A ψ)‖ ≤
        2 * α * ‖E_i_A ψ‖ := by
    intro ψ
    have hsplit : (sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i_A ψ) =
        (R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i_A ψ) -
          (α • R.B) (E_i_A ψ) := by
      change sheetMap A (E_i_A ψ) - sd.lam i • E_i_A ψ =
        (sheetMap A (E_i_A ψ) + α • R.B (E_i_A ψ) - sd.lam i • E_i_A ψ) - α • R.B (E_i_A ψ)
      abel
    have hB : ‖(α • R.B) (E_i_A ψ)‖ ≤ α * ‖E_i_A ψ‖ := by
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
      have h := R.B.le_opNorm (E_i_A ψ)
      exact mul_le_mul_of_nonneg_left (h.trans (by nlinarith [R.hB_norm, norm_nonneg (E_i_A ψ)])) R.hα
    rw [hsplit]
    calc ‖(R.op - sd.lam i • 1) (E_i_A ψ) - (α • R.B) (E_i_A ψ)‖
        ≤ ‖(R.op - sd.lam i • 1) (E_i_A ψ)‖ + ‖(α • R.B) (E_i_A ψ)‖ := norm_sub_le _ _
      _ ≤ α * ‖E_i_A ψ‖ + α * ‖E_i_A ψ‖ := add_le_add (hE_band ψ) hB
      _ = 2 * α * ‖E_i_A ψ‖ := by ring
  have h2 : ‖(1 - sheetMap (sd.proj i)).comp E_i_A‖ ≤ 2 * α / g_i := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by linarith [R.hα]) hg_pos.le) fun ψ => ?_
    have hcore := core_complement_shift_ge sd i (sd.lam i) g_i hg_pos.le
      (fun p hp => eigGap_le sd hs i p hp) (E_i_A ψ)
    have hEψ : ‖E_i_A ψ‖ ≤ ‖ψ‖ := by
      calc ‖E_i_A ψ‖ ≤ ‖E_i_A‖ * ‖ψ‖ := E_i_A.le_opNorm ψ
        _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right hE_norm (norm_nonneg ψ)
        _ = ‖ψ‖ := one_mul _
    have htot : g_i * ‖((1 - sheetMap (sd.proj i)).comp E_i_A) ψ‖ ≤ 2 * α * ‖ψ‖ := by
      calc g_i * ‖(1 - sheetMap (sd.proj i)) (E_i_A ψ)‖
          ≤ ‖(sheetMap A - sd.lam i • 1) (E_i_A ψ)‖ := hcore.1.trans hcore.2
        _ ≤ 2 * α * ‖E_i_A ψ‖ := h1 ψ
        _ ≤ 2 * α * ‖ψ‖ := mul_le_mul_of_nonneg_left hEψ (by linarith [R.hα])
    rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]
    linarith
  have h3 : ‖(matCLM ((1 : Matrix (Fin N) (Fin N) ℝ) - sd.proj i)).comp (R.D.comp E_i_A)‖ ≤
      2 * α * ‖R.D‖ / g_i := by
    have halign_sub : (matCLM ((1 : Matrix (Fin N) (Fin N) ℝ) - sd.proj i)).comp R.D =
        R.D.comp (1 - sheetMap (sd.proj i)) := by
      rw [ContinuousLinearMap.comp_sub, clm_comp_one, R.hD_align i, matCLM_sub, matCLM_one,
        ContinuousLinearMap.sub_comp, clm_one_comp]
    rw [← ContinuousLinearMap.comp_assoc, halign_sub, ContinuousLinearMap.comp_assoc]
    calc ‖R.D.comp ((1 - sheetMap (sd.proj i)).comp E_i_A)‖
        ≤ ‖R.D‖ * ‖(1 - sheetMap (sd.proj i)).comp E_i_A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R.D‖ * (2 * α / g_i) := mul_le_mul_of_nonneg_left h2 (norm_nonneg R.D)
      _ = 2 * α * ‖R.D‖ / g_i := by ring
  exact ⟨h1, h2, h3⟩

end ClusterLifting

end

end BackwardError
