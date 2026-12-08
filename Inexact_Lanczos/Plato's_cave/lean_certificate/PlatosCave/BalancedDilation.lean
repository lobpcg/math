module

public import PlatosCave.DavisCompletion
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# BalancedDilation

Formalization of Theorem 4.1 (`thm:balanced`: balanced controlled-leakage dilation
`B_b = B ⊕ (A - H)` with exact compression `J_bᵀ B_b J_b = A`, recovery `D_b U_b = Q`,
intertwining bounds, incoming leakage eq. (4.3), and both outgoing band-leakage bounds
eq. (4.4)), Remark 4.2 (`rem:balanced-oblique`: idempotent oblique projection `P̃_b`),
and the Unequal balancing weights construction (`B_t, J_t, U_t, D_t`) from
*Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PlatosCave

section SpectralProjectionHelpers

/-- Spectral projection of a real symmetric matrix `M` onto a subset `S ⊆ ℝ`,
defined via its orthogonal eigenbasis. -/
noncomputable def spectralProj {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] : Matrix n n ℝ :=
  hM.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : n => if p (hM.eigenvalues i) then (1 : ℝ) else 0) *
    (hM.eigenvectorUnitary.1)ᵀ

private lemma spec_U_left {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary.1)ᵀ * hM.eigenvectorUnitary.1 = 1 := by
  have h := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma spec_U_right {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.eigenvectorUnitary.1 * (hM.eigenvectorUnitary.1)ᵀ = 1 := by
  have h := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma spec_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.1 * Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary.1)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_real] at h
  simpa [Function.comp_def] using h

lemma spectralProj_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (spectralProj hM p)ᵀ = spectralProj hM p := by
  simp [spectralProj, Matrix.transpose_mul, Matrix.mul_assoc]

lemma spectralProj_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    spectralProj hM p * spectralProj hM p = spectralProj hM p := by
  set U := hM.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := spec_U_left hM
  dsimp only [spectralProj]
  calc (U * Matrix.diagonal (fun i => if p (hM.eigenvalues i) then (1 : ℝ) else 0) * Uᵀ) *
        (U * Matrix.diagonal (fun i => if p (hM.eigenvalues i) then (1 : ℝ) else 0) * Uᵀ)
      = U * (Matrix.diagonal (fun i => if p (hM.eigenvalues i) then (1 : ℝ) else 0) *
          Matrix.diagonal (fun i => if p (hM.eigenvalues i) then (1 : ℝ) else 0)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ U, hUL, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i => if p (hM.eigenvalues i) then (1 : ℝ) else 0) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; ext i; split_ifs <;> ring

lemma one_sub_spectralProj_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    1 - spectralProj hM p = spectralProj hM (fun t => ¬ p t) := by
  set U := hM.eigenvectorUnitary.1
  have hUR : U * Uᵀ = 1 := spec_U_right hM
  have h1 : (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ : n => (1 : ℝ)) * Uᵀ := by
    have hd : Matrix.diagonal (fun _ : n => (1 : ℝ)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hd, Matrix.mul_one, hUR]
  dsimp only [spectralProj]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Spectral-calculus resolvent bound: if every eigenvalue of `M` satisfying `p` is at
distance at least `d > 0` from `μ`, then
`d² * ‖spectralProj hM p *ᵥ x‖² ≤ ‖(M - μ I) *ᵥ x‖²`. -/
lemma spectralProj_resolvent_bound {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p]
    {μ d : ℝ} (hd : 0 ≤ d)
    (hsep : ∀ i : n, p (hM.eigenvalues i) → d ≤ |hM.eigenvalues i - μ|)
    (x : n → ℝ) :
    d ^ 2 * ((spectralProj hM p *ᵥ x) ⬝ᵥ (spectralProj hM p *ᵥ x)) ≤
      (((M - μ • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ ((M - μ • (1 : Matrix n n ℝ)) *ᵥ x)) := by
  set U := hM.eigenvectorUnitary.1
  have hUL : Uᵀ * U = 1 := spec_U_left hM
  have hUR : U * Uᵀ = 1 := spec_U_right hM
  set c : n → ℝ := Uᵀ *ᵥ x
  have hPx : (spectralProj hM p *ᵥ x) ⬝ᵥ (spectralProj hM p *ᵥ x) =
      ∑ i : n, (if p (hM.eigenvalues i) then (1 : ℝ) else 0) ^ 2 * (c i) ^ 2 := by
    have hv : spectralProj hM p *ᵥ x =
        U *ᵥ (fun i => (if p (hM.eigenvalues i) then (1 : ℝ) else 0) * c i) := by
      rw [spectralProj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext i; simp [Matrix.mulVec_diagonal, c, U]
    rw [hv, isometry_dotProduct hUL, dotProduct_self_eq_sum_sq]
    congr 1; ext i; ring
  have hMx : ((M - μ • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ ((M - μ • (1 : Matrix n n ℝ)) *ᵥ x) =
      ∑ i : n, (hM.eigenvalues i - μ) ^ 2 * (c i) ^ 2 := by
    have hv : (M - μ • (1 : Matrix n n ℝ)) *ᵥ x = U *ᵥ (fun i => (hM.eigenvalues i - μ) * c i) := by
      have h1 : U *ᵥ c = x := by rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
      have hMvec : M *ᵥ x = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c) := by
        conv_lhs => rw [spec_decomp hM]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc (M - μ • (1 : Matrix n n ℝ)) *ᵥ x = M *ᵥ x - μ • x := by
              simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
        _ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c) - μ • (U *ᵥ c) := by rw [hMvec, h1]
        _ = U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ c - μ • c) := by
              rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = U *ᵥ (fun i => (hM.eigenvalues i - μ) * c i) := by
              congr 1; ext i; simp [Matrix.mulVec_diagonal, sub_mul]
    rw [hv, isometry_dotProduct hUL, dotProduct_self_eq_sum_sq]
    congr 1; ext i; ring
  rw [hPx, hMx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p (hM.eigenvalues i)
  · simp only [hi, ↓reduceIte, one_pow, one_mul]
    have hsq : d ^ 2 ≤ (hM.eigenvalues i - μ) ^ 2 := by
      rw [← sq_abs (hM.eigenvalues i - μ)]
      exact pow_le_pow_left₀ hd (hsep i hi) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · simp only [hi, ↓reduceIte, zero_pow two_ne_zero, zero_mul, mul_zero]
    positivity

/-- Spectral projection onto a band `[λ - δ, λ + δ]` of a perturbed symmetric matrix `B = A₀ + Δ`
has eigenvalue count at most the multiplicity of `λ` in `A₀`, provided `2 δ < g_i`. -/
lemma band_eigenvalue_count_le {n : Type*} [Fintype n] [DecidableEq n]
    {A0 B : Matrix n n ℝ} (hA0 : A0.IsHermitian) (hB : B.IsHermitian)
    {lam_i δ gi : ℝ} (hδ : ‖B - A0‖ ≤ δ) (hgap : 2 * δ < gi)
    (hsepA0 : ∀ j : n, hA0.eigenvalues j ≠ lam_i → gi ≤ |hA0.eigenvalues j - lam_i|) :
    (Finset.univ.filter fun r : n => |hB.eigenvalues r - lam_i| ≤ δ).card ≤
      (Finset.univ.filter fun j : n => hA0.eigenvalues j = lam_i).card := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set SB : Finset n := Finset.univ.filter fun r : n => |hB.eigenvalues r - lam_i| ≤ δ
  set SA_eq : Finset n := Finset.univ.filter fun j : n => hA0.eigenvalues j = lam_i
  set SA_ne : Finset n := Finset.univ.filter fun j : n => hA0.eigenvalues j ≠ lam_i
  have hcard_split : SA_eq.card + SA_ne.card = Fintype.card n := by
    have hdisj_s : Disjoint SA_eq SA_ne := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : SA_eq ∪ SA_ne = Finset.univ := by
      ext j; simp only [SA_eq, SA_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj_s, hunion, Finset.card_univ]
  set UB := hB.eigenvectorUnitary.1
  set UA := hA0.eigenvectorUnitary.1
  have hUB_L : UBᵀ * UB = 1 := spec_U_left hB
  have hUB_R : UB * UBᵀ = 1 := spec_U_right hB
  have hUA_L : UAᵀ * UA = 1 := spec_U_left hA0
  have hUA_R : UA * UAᵀ = 1 := spec_U_right hA0
  -- Define subspaces W = {x | ∀ r ∉ SB, (UBᵀ *ᵥ x) r = 0} and V = {x | ∀ j ∈ SA_eq, (UAᵀ *ᵥ x) j = 0}
  let W : Submodule ℝ (n → ℝ) :=
    { carrier := {x | ∀ r : n, r ∉ SB → (UBᵀ *ᵥ x) r = 0}
      zero_mem' := by intro r _; simp
      add_mem' := by intro x y hx hy r hr; simp [Matrix.mulVec_add, hx r hr, hy r hr]
      smul_mem' := by intro c x hx r hr; simp [Matrix.mulVec_smul, hx r hr] }
  let V : Submodule ℝ (n → ℝ) :=
    { carrier := {x | ∀ j : n, j ∈ SA_eq → (UAᵀ *ᵥ x) j = 0}
      zero_mem' := by intro j _; simp
      add_mem' := by intro x y hx hy j hj; simp [Matrix.mulVec_add, hx j hj, hy j hj]
      smul_mem' := by intro c x hx j hj; simp [Matrix.mulVec_smul, hx j hj] }
  -- W ∩ V = ⊥ by the triangle inequality against `2δ < g_i`
  have hdisj : W ⊓ V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxV⟩
    by_contra hx_nz
    have hxx_pos : 0 < x ⬝ᵥ x := by
      have hnn : 0 ≤ x ⬝ᵥ x := by
        rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn (fun h0 => hx_nz ?_)
      ext i
      rw [dotProduct_self_eq_sum_sq] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h0.symm i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    -- On W: ‖(B - lam_i I) x‖² ≤ δ² ‖x‖²
    have hBx_le : (((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ
        ((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)) ≤ δ ^ 2 * (x ⬝ᵥ x) := by
      set c := UBᵀ *ᵥ x
      have hc_sum : ∑ r : n, (c r) ^ 2 = x ⬝ᵥ x := by
        rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUB_R)]
      have hvec : (B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x =
          UB *ᵥ (fun r => (hB.eigenvalues r - lam_i) * c r) := by
        have h1 : UB *ᵥ c = x := by rw [Matrix.mulVec_mulVec, hUB_R, Matrix.one_mulVec]
        have hBv : B *ᵥ x = UB *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ c) := by
          conv_lhs => rw [spec_decomp hB]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        calc (B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x = B *ᵥ x - lam_i • x := by
                simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
          _ = UB *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ c) - lam_i • (UB *ᵥ c) := by rw [hBv, h1]
          _ = UB *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ c - lam_i • c) := by
                rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
          _ = UB *ᵥ (fun r => (hB.eigenvalues r - lam_i) * c r) := by
                congr 1; ext r; simp [Matrix.mulVec_diagonal, sub_mul]
      rw [hvec, isometry_dotProduct hUB_L, dotProduct_self_eq_sum_sq, ← hc_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r ∈ SB
      · have hle : |hB.eigenvalues r - lam_i| ≤ δ := (Finset.mem_filter.mp hr).2
        have hsq : (hB.eigenvalues r - lam_i) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        calc ((hB.eigenvalues r - lam_i) * c r) ^ 2 = (hB.eigenvalues r - lam_i) ^ 2 * (c r) ^ 2 := by ring
          _ ≤ δ ^ 2 * (c r) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · have hcr : c r = 0 := hxW r hr
        simp [hcr]
    -- On V: gi² ‖x‖² ≤ ‖(A0 - lam_i I) x‖²
    have hAx_ge : gi ^ 2 * (x ⬝ᵥ x) ≤ (((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x) ⬝ᵥ
        ((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)) := by
      set c := UAᵀ *ᵥ x
      have hc_sum : ∑ j : n, (c j) ^ 2 = x ⬝ᵥ x := by
        rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUA_R)]
      have hvec : (A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x =
          UA *ᵥ (fun j => (hA0.eigenvalues j - lam_i) * c j) := by
        have h1 : UA *ᵥ c = x := by rw [Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
        have hAv : A0 *ᵥ x = UA *ᵥ (Matrix.diagonal hA0.eigenvalues *ᵥ c) := by
          conv_lhs => rw [spec_decomp hA0]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        calc (A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x = A0 *ᵥ x - lam_i • x := by
                simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
          _ = UA *ᵥ (Matrix.diagonal hA0.eigenvalues *ᵥ c) - lam_i • (UA *ᵥ c) := by rw [hAv, h1]
          _ = UA *ᵥ (Matrix.diagonal hA0.eigenvalues *ᵥ c - lam_i • c) := by
                rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
          _ = UA *ᵥ (fun j => (hA0.eigenvalues j - lam_i) * c j) := by
                congr 1; ext j; simp [Matrix.mulVec_diagonal, sub_mul]
      rw [hvec, isometry_dotProduct hUA_L, ← hc_sum, dotProduct_self_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : hA0.eigenvalues j = lam_i
      · have hcj : c j = 0 := hxV j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        simp [hcj]
      · have hge : gi ≤ |hA0.eigenvalues j - lam_i| := hsepA0 j hj
        have hsq : gi ^ 2 ≤ (hA0.eigenvalues j - lam_i) ^ 2 := by
          rw [← sq_abs (hA0.eigenvalues j - lam_i)]; exact pow_le_pow_left₀ (by linarith) hge 2
        calc gi ^ 2 * (c j) ^ 2 ≤ (hA0.eigenvalues j - lam_i) ^ 2 * (c j) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = ((hA0.eigenvalues j - lam_i) * c j) ^ 2 := by ring
    -- Triangle inequality: ‖(A0 - lam_i I) x‖ ≤ ‖(B - lam_i I) x‖ + ‖(B - A0) x‖ ≤ 2δ ‖x‖
    have hdiff : (A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x =
        (B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x - (B - A0) *ᵥ x := by
      ext r; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hDx_le : ((B - A0) *ᵥ x) ⬝ᵥ ((B - A0) *ᵥ x) ≤ δ ^ 2 * (x ⬝ᵥ x) :=
      (l2_opNorm_le_iff_dotProduct hδ0).mp hδ x
    have htri : ‖WithLp.toLp 2 ((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ ≤
        ‖WithLp.toLp 2 ((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ +
        ‖WithLp.toLp 2 ((B - A0) *ᵥ x)‖ := by
      have hsub : WithLp.toLp 2 ((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x) =
          WithLp.toLp 2 ((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x) -
          WithLp.toLp 2 ((B - A0) *ᵥ x) := by
        ext r; exact congrFun hdiff r
      rw [hsub]
      exact norm_sub_le _ _
    have hnormA : gi * ‖WithLp.toLp 2 x‖ ≤
        ‖WithLp.toLp 2 ((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ := by
      have hsq : (gi * ‖WithLp.toLp 2 x‖) ^ 2 ≤
          ‖WithLp.toLp 2 ((A0 - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ ^ 2 := by
        rw [mul_pow, norm_toLp_sq, norm_toLp_sq]; exact hAx_ge
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hnormB : ‖WithLp.toLp 2 ((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ ≤ δ * ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖WithLp.toLp 2 ((B - lam_i • (1 : Matrix n n ℝ)) *ᵥ x)‖ ^ 2 ≤
          (δ * ‖WithLp.toLp 2 x‖) ^ 2 := by
        rw [mul_pow, norm_toLp_sq, norm_toLp_sq]; exact hBx_le
      exact le_of_sq_le_sq hsq (mul_nonneg hδ0 (norm_nonneg _))
    have hnormD : ‖WithLp.toLp 2 ((B - A0) *ᵥ x)‖ ≤ δ * ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖WithLp.toLp 2 ((B - A0) *ᵥ x)‖ ^ 2 ≤ (δ * ‖WithLp.toLp 2 x‖) ^ 2 := by
        rw [mul_pow, norm_toLp_sq, norm_toLp_sq]; exact hDx_le
      exact le_of_sq_le_sq hsq (mul_nonneg hδ0 (norm_nonneg _))
    have hxnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := by
      have hsq : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := by rwa [norm_toLp_sq]
      exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
    nlinarith
  -- Compute finrank W = SB.card and finrank V = SA_ne.card via explicit linear equivalences
  have hfinW : Module.finrank ℝ W = SB.card := by
    let eW : (SB → ℝ) ≃ₗ[ℝ] W :=
      { toFun := fun f =>
          ⟨UB *ᵥ (fun r => if h : r ∈ SB then f ⟨r, h⟩ else 0), by
            intro r hr
            rw [Matrix.mulVec_mulVec, hUB_L, Matrix.one_mulVec]
            simp [hr]⟩
        invFun := fun x r => (UBᵀ *ᵥ x.1) r.1
        left_inv := fun f => by
          ext ⟨r, hr⟩
          simp [Matrix.mulVec_mulVec, hUB_L, hr]
        right_inv := fun x => by
          apply Subtype.ext
          have hvec : (fun r => if h : r ∈ SB then (UBᵀ *ᵥ x.1) r else 0) = UBᵀ *ᵥ x.1 := by
            ext r; by_cases hr : r ∈ SB
            · simp [hr]
            · simp [hr, x.2 r hr]
          dsimp only
          rw [hvec, Matrix.mulVec_mulVec, hUB_R, Matrix.one_mulVec]
        map_add' := fun f g => by
          apply Subtype.ext
          dsimp only [Submodule.coe_add]
          rw [← Matrix.mulVec_add]
          congr 1; ext r; by_cases hr : r ∈ SB <;> simp [hr]
        map_smul' := fun c f => by
          apply Subtype.ext
          dsimp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
          rw [← Matrix.mulVec_smul]
          congr 1; ext r; by_cases hr : r ∈ SB <;> simp [hr] }
    rw [← LinearEquiv.finrank_eq eW, Module.finrank_pi, Fintype.card_coe]
  have hfinV : Module.finrank ℝ V = SA_ne.card := by
    let eV : (SA_ne → ℝ) ≃ₗ[ℝ] V :=
      { toFun := fun f =>
          ⟨UA *ᵥ (fun j => if h : j ∈ SA_ne then f ⟨j, h⟩ else 0), by
            intro j hj
            rw [Matrix.mulVec_mulVec, hUA_L, Matrix.one_mulVec]
            have hnot : j ∉ SA_ne := by
              simp only [SA_eq, SA_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact not_not.mpr hj
            simp [hnot]⟩
        invFun := fun x j => (UAᵀ *ᵥ x.1) j.1
        left_inv := fun f => by
          ext ⟨j, hj⟩
          simp [Matrix.mulVec_mulVec, hUA_L, hj]
        right_inv := fun x => by
          apply Subtype.ext
          have hvec : (fun j => if h : j ∈ SA_ne then (UAᵀ *ᵥ x.1) j else 0) = UAᵀ *ᵥ x.1 := by
            ext j; by_cases hj : j ∈ SA_ne
            · simp [hj]
            · have hjeq : j ∈ SA_eq := by
                simp only [SA_eq, SA_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact not_not.mp hj
              simp [hj, x.2 j hjeq]
          dsimp only
          rw [hvec, Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
        map_add' := fun f g => by
          apply Subtype.ext
          dsimp only [Submodule.coe_add]
          rw [← Matrix.mulVec_add]
          congr 1; ext j; by_cases hj : j ∈ SA_ne <;> simp [hj]
        map_smul' := fun c f => by
          apply Subtype.ext
          dsimp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
          rw [← Matrix.mulVec_smul]
          congr 1; ext j; by_cases hj : j ∈ SA_ne <;> simp [hj] }
    rw [← LinearEquiv.finrank_eq eV, Module.finrank_pi, Fintype.card_coe]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
  rw [hdisj, finrank_bot, add_zero, hfinW, hfinV] at hsum
  have hle : Module.finrank ℝ ↥(W ⊔ V) ≤ Fintype.card n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ V)
  omega

end SpectralProjectionHelpers

section BalancedDilation

/-- Block-diagonal balanced operator `B_b = B ⊕ (A - H)` on `(Fin m × Fin N) ⊕ Fin N` (eq. (4.1)). -/
def balancedOp {m N : ℕ} (B : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (A H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix ((Fin m × Fin N) ⊕ Fin N) ((Fin m × Fin N) ⊕ Fin N) ℝ :=
  Matrix.fromBlocks B 0 0 (A - H)

/-- Balanced core operator `A_{0,b} = (I_m ⊗ A) ⊕ A`. -/
def balancedCoreOp (m : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix ((Fin m × Fin N) ⊕ Fin N) ((Fin m × Fin N) ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (coreLift m A) 0 0 A

/-- Balanced isometric embedding `J_b = (1/√2) col(J, I_N)` (eq. (4.1)). -/
noncomputable def balancedIsometry (m N : ℕ) :
    Matrix ((Fin m × Fin N) ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun s j =>
    Sum.elim (fun bi => (Real.sqrt 2)⁻¹ * diagIsometry m N bi j)
             (fun r => (Real.sqrt 2)⁻¹ * (1 : Matrix (Fin N) (Fin N) ℝ) r j) s

/-- Balanced lifted Krylov basis `U_b = col(U_+, 0)` (eq. (4.1)). -/
def balancedBasis {m N k : ℕ} (U_plus : Matrix (Fin m × Fin N) (Fin k) ℝ) :
    Matrix ((Fin m × Fin N) ⊕ Fin N) (Fin k) ℝ :=
  Matrix.of fun s j => Sum.elim (fun bi => U_plus bi j) (fun _ => 0) s

/-- Balanced observation map `D_b = √(2m) J_bᵀ` (eq. (4.1)). -/
noncomputable def balancedObs (m N : ℕ) :
    Matrix (Fin N) ((Fin m × Fin N) ⊕ Fin N) ℝ :=
  Real.sqrt (2 * (m : ℝ)) • (balancedIsometry m N)ᵀ

lemma fromBlocks_diag_isHermitian {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix α α ℝ} {Y : Matrix β β ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (Matrix.fromBlocks X 0 0 Y).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.fromBlocks_transpose]
  have hXt : Xᵀ = X := by simpa [conjTranspose_eq_transpose_real] using hX.eq
  have hYt : Yᵀ = Y := by simpa [conjTranspose_eq_transpose_real] using hY.eq
  simp [hXt, hYt]

lemma fromBlocks_diag_l2_opNorm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {X : Matrix α α ℝ} {Y : Matrix β β ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) :
    ‖Matrix.fromBlocks X 0 0 Y‖ ≤ c := by
  rw [l2_opNorm_le_iff_dotProduct hc]
  intro z
  set x : α → ℝ := fun a => z (Sum.inl a)
  set y : β → ℝ := fun b => z (Sum.inr b)
  have hmul : Matrix.fromBlocks X 0 0 Y *ᵥ z = Sum.elim (X *ᵥ x) (Y *ᵥ y) := by
    ext s
    cases s with
    | inl a =>
      simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, x]
    | inr b =>
      simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, y]
  have hsplit : ∀ f : α → ℝ, ∀ g : β → ℝ,
      Sum.elim f g ⬝ᵥ Sum.elim f g = f ⬝ᵥ f + g ⬝ᵥ g := fun f g => by
    simp [dotProduct, Fintype.sum_sum_type]
  have hz_eq : z = Sum.elim x y := by ext s; cases s <;> rfl
  rw [hmul, hsplit, hz_eq, hsplit]
  have hx := (l2_opNorm_le_iff_dotProduct hc).mp hX x
  have hy := (l2_opNorm_le_iff_dotProduct hc).mp hY y
  linarith

lemma balancedIsometry_isometry {m N : ℕ} (hm : 0 < m) :
    (balancedIsometry m N)ᵀ * balancedIsometry m N = 1 := by
  have hJ := diagIsometry_isometry (m := m) (N := N) hm
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hL : ∑ bi : Fin m × Fin N,
      (balancedIsometry m N)ᵀ i (Sum.inl bi) * balancedIsometry m N (Sum.inl bi) j =
      ((Real.sqrt 2)⁻¹) ^ 2 * ((diagIsometry m N)ᵀ * diagIsometry m N) i j := by
    simp only [balancedIsometry, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bi _ => ?_
    ring
  have hR : ∑ r : Fin N,
      (balancedIsometry m N)ᵀ i (Sum.inr r) * balancedIsometry m N (Sum.inr r) j =
      ((Real.sqrt 2)⁻¹) ^ 2 * ((1 : Matrix (Fin N) (Fin N) ℝ) i j) := by
    simp only [balancedIsometry, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, mul_one]; ring
    · intro r _ hri
      have : r ≠ i := hri
      simp [Matrix.one_apply, this]
    · simp
  rw [hL, hR, hJ, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

lemma balancedObs_l2_opNorm {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ‖balancedObs m N‖ = Real.sqrt (2 * (m : ℝ)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [balancedObs, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    l2_opNorm_transpose, l2_opNorm_eq_one_of_isometry (balancedIsometry_isometry hm), mul_one]

lemma balancedBasis_isometry {m N k : ℕ} {U_plus : Matrix (Fin m × Fin N) (Fin k) ℝ}
    (hU : U_plusᵀ * U_plus = 1) :
    (balancedBasis U_plus)ᵀ * balancedBasis U_plus = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hL : ∑ bi : Fin m × Fin N,
      (balancedBasis U_plus)ᵀ i (Sum.inl bi) * balancedBasis U_plus (Sum.inl bi) j =
      (U_plusᵀ * U_plus) i j := by
    simp [balancedBasis, Matrix.mul_apply]
  have hR : ∑ r : Fin N,
      (balancedBasis U_plus)ᵀ i (Sum.inr r) * balancedBasis U_plus (Sum.inr r) j = 0 := by
    simp [balancedBasis]
  rw [hL, hR, add_zero, hU]

/-- **Theorem 4.1 (Part 1: Exact algebraic, Lanczos, compression, recovery, and intertwining
identities of the balanced dilation)** (eqs. (4.1)–(4.2)). -/
theorem balanced_dilation_core {m N k : ℕ} (hm : 0 < m) (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {δ : ℝ} (hδ : ‖Δ‖ ≤ δ)
    {U_plus : Matrix (Fin m × Fin N) (Fin m) ℝ} (hU : U_plusᵀ * U_plus = 1)
    {Q : Matrix (Fin N) (Fin m) ℝ} (hRec : blockSumMap m N * U_plus = Q)
    {T_under : Matrix (Fin m) (Fin k) ℝ}
    {J_pref : Matrix (Fin m) (Fin k) ℝ}
    (hLanc : (coreLift m A + Δ) * (U_plus * J_pref) = U_plus * T_under) :
    let B := coreLift m A + Δ
    let J := diagIsometry m N
    let H := Jᵀ * Δ * J
    let B_b := balancedOp B A H
    let J_b := balancedIsometry m N
    let U_b := balancedBasis U_plus
    let D_b := balancedObs m N
    let κ_b := Real.sqrt (2 * (m : ℝ))
    B_b.IsHermitian ∧
    J_bᵀ * J_b = 1 ∧
    U_bᵀ * U_b = 1 ∧
    ‖D_b‖ = κ_b ∧
    B_b * (U_b * J_pref) = U_b * T_under ∧
    J_bᵀ * B_b * J_b = A ∧
    D_b * U_b = Q ∧
    ‖B_b * J_b - J_b * A‖ ≤ δ ∧
    ‖A * D_b - D_b * B_b‖ ≤ κ_b * δ ∧
    ‖B_b - balancedCoreOp m A‖ ≤ δ := by
  intro B J H B_b J_b U_b D_b κ_b
  have hδ0 : 0 ≤ δ := (norm_nonneg Δ).trans hδ
  have hB_herm : B.IsHermitian := (coreLift_isHermitian hA).add hΔ
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    have hΔt : Δᵀ = Δ := by simpa [conjTranspose_eq_transpose_real] using hΔ.eq
    simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hΔt]
  have hBb_herm : B_b.IsHermitian := fromBlocks_diag_isHermitian hB_herm (hA.sub hH_herm)
  have hH_norm : ‖H‖ ≤ δ := by
    have hJ1 : ‖J‖ ≤ 1 := l2_opNorm_le_one_of_isometry (diagIsometry_isometry hm)
    have hJt1 : ‖Jᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hJ1
    calc ‖Jᵀ * Δ * J‖ ≤ ‖Jᵀ * Δ‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Jᵀ‖ * ‖Δ‖) * ‖J‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * δ) * 1 := mul_le_mul (mul_le_mul hJt1 hδ (norm_nonneg _) zero_le_one) hJ1
          (norm_nonneg _) (by positivity)
      _ = δ := by ring
  have hΔb_eq : B_b - balancedCoreOp m A = Matrix.fromBlocks Δ 0 0 (-H) := by
    ext s t
    cases s <;> cases t <;> simp [B_b, balancedOp, balancedCoreOp, B]
  have hΔb_norm : ‖B_b - balancedCoreOp m A‖ ≤ δ := by
    rw [hΔb_eq]
    refine fromBlocks_diag_l2_opNorm_le hδ0 hδ ?_
    rwa [norm_neg]
  have hCoreInter : balancedCoreOp m A * J_b = J_b * A := by
    have hCA := coreLift_intertwines_diagIsometry (m := m) A
    ext s j
    cases s with
    | inl bi =>
      have hL : (balancedCoreOp m A * J_b) (Sum.inl bi) j =
          (Real.sqrt 2)⁻¹ * (coreLift m A * J) bi j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [balancedCoreOp, J_b, balancedIsometry, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.of_apply, Sum.elim_inl]
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hR : (J_b * A) (Sum.inl bi) j = (Real.sqrt 2)⁻¹ * (J * A) bi j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [J_b, balancedIsometry, J]; ring
      rw [hL, hR, hCA]
    | inr r =>
      have hL : (balancedCoreOp m A * J_b) (Sum.inr r) j = (Real.sqrt 2)⁻¹ * A r j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [balancedCoreOp, J_b, balancedIsometry, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
          Matrix.of_apply, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro s _ hsj; simp [hsj]
        · simp
      have hR : (J_b * A) (Sum.inr r) j = (Real.sqrt 2)⁻¹ * A r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [J_b, balancedIsometry]
        · intro s _ hsr
          have : r ≠ s := hsr.symm
          simp [J_b, balancedIsometry, this]
        · simp
      rw [hL, hR]
  have hInterJ : ‖B_b * J_b - J_b * A‖ ≤ δ := by
    have hfac : B_b * J_b - J_b * A = (B_b - balancedCoreOp m A) * J_b := by
      rw [Matrix.sub_mul, hCoreInter]
    rw [hfac]
    calc ‖(B_b - balancedCoreOp m A) * J_b‖
        ≤ ‖B_b - balancedCoreOp m A‖ * ‖J_b‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ δ * 1 := mul_le_mul hΔb_norm
            (l2_opNorm_le_one_of_isometry (balancedIsometry_isometry hm)) (norm_nonneg _) hδ0
      _ = δ := mul_one δ
  have hInterD : ‖A * D_b - D_b * B_b‖ ≤ κ_b * δ := by
    have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_real] using hA.eq
    have hBbt : B_bᵀ = B_b := by simpa [conjTranspose_eq_transpose_real] using hBb_herm.eq
    have htr : (A * D_b - D_b * B_b)ᵀ = -(κ_b • (B_b * J_b - J_b * A)) := by
      dsimp only [D_b, balancedObs]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_smul, Matrix.transpose_transpose, hAt, hBbt,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← smul_neg, neg_sub]
    rw [← l2_opNorm_transpose, htr, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hInterJ (Real.sqrt_nonneg _)
  have hCompress : J_bᵀ * B_b * J_b = A := by
    have hJAJ : Jᵀ * coreLift m A * J = A := by
      rw [Matrix.mul_assoc, coreLift_intertwines_diagIsometry, ← Matrix.mul_assoc,
        diagIsometry_isometry hm, Matrix.one_mul]
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ bi : Fin m × Fin N,
        J_bᵀ i (Sum.inl bi) * (B_b * J_b) (Sum.inl bi) j =
        (1 / 2 : ℝ) * (Jᵀ * B * J) i j := by
      have hBJ : ∀ bi, (B_b * J_b) (Sum.inl bi) j = (Real.sqrt 2)⁻¹ * (B * J) bi j := fun bi => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [B_b, balancedOp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, J_b, balancedIsometry,
          Matrix.of_apply, Sum.elim_inl]
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hBJ]
      simp only [J_b, balancedIsometry, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl]
      have h2 : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = (1 / 2 : ℝ) := by
        rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bi _ => ?_
      have : (Real.sqrt 2)⁻¹ * J bi i * ((Real.sqrt 2)⁻¹ * (B * J) bi j) =
          ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (Jᵀ i bi * (B * J) bi j) := by
        simp only [Matrix.transpose_apply]; ring
      rw [this, h2]
    have hR : ∑ r : Fin N,
        J_bᵀ i (Sum.inr r) * (B_b * J_b) (Sum.inr r) j =
        (1 / 2 : ℝ) * (A - H) i j := by
      have hBJ : ∀ r, (B_b * J_b) (Sum.inr r) j = (Real.sqrt 2)⁻¹ * (A - H) r j := fun r => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [B_b, balancedOp, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, J_b, balancedIsometry,
          Matrix.of_apply, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro s _ hsj; simp [hsj]
        · simp
      simp_rw [hBJ]
      rw [Finset.sum_eq_single i]
      · simp only [J_b, balancedIsometry, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
          Matrix.one_apply_eq, mul_one]
        have h2 : ((Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹) = (1 / 2 : ℝ) := by
          rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; ring
        calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (A - H) i j)
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (A - H) i j := by ring
          _ = (1 / 2 : ℝ) * (A - H) i j := by rw [h2]
      · intro r _ hri
        simp [J_b, balancedIsometry, Matrix.one_apply, hri]
      · simp
    rw [hL, hR]
    have hJBJ : Jᵀ * B * J = A + H := by
      dsimp only [B, H]
      rw [Matrix.mul_add, Matrix.add_mul, hJAJ]
    rw [hJBJ, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hRecovery : D_b * U_b = Q := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsqrt_prod : Real.sqrt (2 * (m : ℝ)) * (Real.sqrt 2)⁻¹ = Real.sqrt m := by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, mul_comm (Real.sqrt m), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hR : ∑ r : Fin N, D_b i (Sum.inr r) * U_b (Sum.inr r) j = 0 := by
      simp [U_b, balancedBasis]
    rw [hR, add_zero]
    have hL : ∑ bi : Fin m × Fin N, D_b i (Sum.inl bi) * U_b (Sum.inl bi) j =
        (blockSumMap m N * U_plus) i j := by
      rw [blockSumMap_eq_sqrt_mul_diagIsometry hm, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bi _ => ?_
      simp only [D_b, balancedObs, balancedIsometry, U_b, balancedBasis, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, smul_eq_mul]
      calc Real.sqrt (2 * (m : ℝ)) * ((Real.sqrt 2)⁻¹ * J bi i) * U_plus bi j
          = (Real.sqrt (2 * (m : ℝ)) * (Real.sqrt 2)⁻¹) * (J bi i * U_plus bi j) := by ring
        _ = Real.sqrt m * (J bi i * U_plus bi j) := by rw [hsqrt_prod]
    rw [hL, hRec]
  have hLanc_b : B_b * (U_b * J_pref) = U_b * T_under := by
    ext s j
    cases s with
    | inl bi =>
      have hUJ : ∀ x, (U_b * J_pref) (Sum.inl x) j = (U_plus * J_pref) x j := fun x => by
        simp [U_b, balancedBasis, Matrix.mul_apply]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [B_b, balancedOp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hUJ]
      have hLHS : ∑ x : Fin m × Fin N, B bi x * (U_plus * J_pref) x j =
          (B * (U_plus * J_pref)) bi j := rfl
      rw [hLHS, hLanc]
      simp [U_b, balancedBasis, Matrix.mul_apply]
    | inr r =>
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [B_b, balancedOp, U_b, balancedBasis, Matrix.mul_apply]
  exact ⟨hBb_herm, balancedIsometry_isometry hm, balancedBasis_isometry hU,
    balancedObs_l2_opNorm hm hN, hLanc_b, hCompress, hRecovery, hInterJ, hInterD, hΔb_norm⟩

/-- Every eigenvalue of `balancedCoreOp m A = (I_m ⊗ A) ⊕ A` is an eigenvalue of `A`, and the
multiplicity of `λ_i` (when `A` has simple eigenvalues) is `m + 1`. -/
lemma balancedCoreOp_eigenvalue_mem {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (r : (Fin m × Fin N) ⊕ Fin N) :
    ∃ j : Fin N,
      (fromBlocks_diag_isHermitian (coreLift_isHermitian (m := m) hA) hA).eigenvalues r =
        hA.eigenvalues j := by
  set hA0b := fromBlocks_diag_isHermitian (coreLift_isHermitian (m := m) hA) hA
  set μ := hA0b.eigenvalues r
  obtain ⟨U0, hU0_left, _, hA0b_eq⟩ := real_symm_spectral_decomp hA0b
  set v : (Fin m × Fin N) ⊕ Fin N → ℝ := U0 *ᵥ Pi.single r 1
  have hv_norm : v ⬝ᵥ v = 1 := by
    rw [isometry_dotProduct hU0_left]; simp [dotProduct, Pi.single_apply]
  have hv_eig : balancedCoreOp m A *ᵥ v = μ • v := real_symm_eigenvector_mulVec hU0_left hA0b_eq r
  have hex_slice : ∃ w : Fin N → ℝ, w ⬝ᵥ w ≠ 0 ∧ A *ᵥ w = μ • w := by
    by_cases hbot : (fun s : Fin N => v (Sum.inr s)) ⬝ᵥ (fun s : Fin N => v (Sum.inr s)) ≠ 0
    · refine ⟨fun s => v (Sum.inr s), hbot, ?_⟩
      ext s
      have hrow := congrFun hv_eig (Sum.inr s)
      simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hrow ⊢
      exact hrow
    · push Not at hbot
      have hex_b : ∃ b : Fin m,
          (fun s : Fin N => v (Sum.inl (b, s))) ⬝ᵥ (fun s : Fin N => v (Sum.inl (b, s))) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : v ⬝ᵥ v = 0 := by
          rw [dotProduct_self_eq_sum_sq, Fintype.sum_sum_type, Fintype.sum_prod_type]
          have h1 : ∑ b : Fin m, ∑ s : Fin N, (v (Sum.inl (b, s))) ^ 2 = 0 :=
            Finset.sum_eq_zero fun b _ => by simpa [dotProduct_self_eq_sum_sq] using hall b
          have h2 : ∑ s : Fin N, (v (Sum.inr s)) ^ 2 = 0 := by
            simpa [dotProduct_self_eq_sum_sq] using hbot
          linarith
        linarith
      obtain ⟨b, hb⟩ := hex_b
      refine ⟨fun s => v (Sum.inl (b, s)), hb, ?_⟩
      ext s
      have hrow := congrFun hv_eig (Sum.inl (b, s))
      simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hrow ⊢
      rw [Fintype.sum_prod_type] at hrow
      have hsum : ∑ b' : Fin m, ∑ t : Fin N, coreLift m A (b, s) (b', t) * v (Sum.inl (b', t)) =
          ∑ t : Fin N, A s t * v (Sum.inl (b, t)) := by
        rw [Finset.sum_eq_single b]
        · simp [coreLift]
        · intro b' _ hb'
          have : b ≠ b' := hb'.symm
          simp [coreLift, this]
        · simp
      rw [hsum] at hrow
      exact hrow
  obtain ⟨w, hw_nz, hAw⟩ := hex_slice
  obtain ⟨U_A, hUA_left, hUA_right, hA_eq⟩ := real_symm_spectral_decomp hA
  set c : Fin N → ℝ := U_Aᵀ *ᵥ w
  have hc_nz : c ⬝ᵥ c ≠ 0 := by rwa [isometry_dotProduct (by simpa using hUA_right)]
  have hex_j : ∃ j : Fin N, c j ≠ 0 := by
    by_contra hall; push Not at hall; apply hc_nz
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

/-- Multiplicity of a simple eigenvalue `λ_i` in `balancedCoreOp m A = (I_m ⊗ A) ⊕ A` is `m + 1`. -/
lemma balancedCoreOp_eigenvalue_card {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin N) (hsimple : ∀ j : Fin N, j ≠ i → hA.eigenvalues j ≠ hA.eigenvalues i) :
    (Finset.univ.filter fun r : (Fin m × Fin N) ⊕ Fin N =>
      (fromBlocks_diag_isHermitian (coreLift_isHermitian (m := m) hA) hA).eigenvalues r =
        hA.eigenvalues i).card = m + 1 := by
  set hA0b := fromBlocks_diag_isHermitian (coreLift_isHermitian (m := m) hA) hA
  set lam_i := hA.eigenvalues i
  set U0 := hA0b.eigenvectorUnitary.1
  have hU0_L : U0ᵀ * U0 = 1 := spec_U_left hA0b
  have hU0_R : U0 * U0ᵀ = 1 := spec_U_right hA0b
  set S : Finset ((Fin m × Fin N) ⊕ Fin N) :=
    Finset.univ.filter fun r => hA0b.eigenvalues r = lam_i
  -- Both `ker(A_{0,b} - lam_i I)` and `span {U0 e_r : r ∈ S}` equal the eigenspace.
  let E : Submodule ℝ ((Fin m × Fin N) ⊕ Fin N → ℝ) :=
    { carrier := {x | balancedCoreOp m A *ᵥ x = lam_i • x}
      zero_mem' := by simp
      add_mem' := fun {a b} hx hy => by
        change balancedCoreOp m A *ᵥ (a + b) = lam_i • (a + b)
        change balancedCoreOp m A *ᵥ a = lam_i • a at hx
        change balancedCoreOp m A *ᵥ b = lam_i • b at hy
        rw [Matrix.mulVec_add, hx, hy, smul_add]
      smul_mem' := fun c {a} hx => by
        change balancedCoreOp m A *ᵥ (c • a) = lam_i • (c • a)
        change balancedCoreOp m A *ᵥ a = lam_i • a at hx
        rw [Matrix.mulVec_smul, hx, smul_comm] }
  have hfin1 : Module.finrank ℝ E = S.card := by
    let e1 : (S → ℝ) ≃ₗ[ℝ] E :=
      { toFun := fun f =>
          ⟨U0 *ᵥ (fun r => if h : r ∈ S then f ⟨r, h⟩ else 0), by
            change Matrix.fromBlocks (coreLift m A) 0 0 A *ᵥ _ = lam_i • _
            conv_lhs => rw [spec_decomp hA0b]
            have hU0_L' : (hA0b.eigenvectorUnitary.1)ᵀ * hA0b.eigenvectorUnitary.1 = 1 := hU0_L
            dsimp only [U0]
            rw [← Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec (M := (hA0b.eigenvectorUnitary.1)ᵀ) (N := hA0b.eigenvectorUnitary.1),
              hU0_L', Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
            congr 1; ext r
            simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
            by_cases hr : r ∈ S
            · have hμ : hA0b.eigenvalues r = lam_i := (Finset.mem_filter.mp hr).2
              simp [hr, hμ]
            · simp [hr]⟩
        invFun := fun x r => (U0ᵀ *ᵥ x.1) r.1
        left_inv := fun f => by ext ⟨r, hr⟩; simp [Matrix.mulVec_mulVec, hU0_L, hr]
        right_inv := fun x => by
          apply Subtype.ext
          have hvec : (fun r => if h : r ∈ S then (U0ᵀ *ᵥ x.1) r else 0) = U0ᵀ *ᵥ x.1 := by
            ext r; by_cases hr : r ∈ S
            · simp [hr]
            · simp only [hr, ↓reduceDIte]
              have hne : hA0b.eigenvalues r ≠ lam_i := by
                simpa [S] using hr
              have hdiag : Matrix.diagonal hA0b.eigenvalues *ᵥ (U0ᵀ *ᵥ x.1) = lam_i • (U0ᵀ *ᵥ x.1) := by
                have h1 : U0ᵀ *ᵥ (Matrix.fromBlocks (coreLift m A) 0 0 A *ᵥ x.1) =
                    Matrix.diagonal hA0b.eigenvalues *ᵥ (U0ᵀ *ᵥ x.1) := by
                  conv_lhs => rw [spec_decomp hA0b]
                  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc U0ᵀ (U0 * Matrix.diagonal hA0b.eigenvalues) U0ᵀ,
                    ← Matrix.mul_assoc U0ᵀ U0, hU0_L, Matrix.one_mul, ← Matrix.mulVec_mulVec]
                have hx2 : Matrix.fromBlocks (coreLift m A) 0 0 A *ᵥ x.1 = lam_i • x.1 := x.2
                rw [← h1, hx2, Matrix.mulVec_smul]
              have hr_eq := congrFun hdiag r
              simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hr_eq
              have hdiff : (hA0b.eigenvalues r - lam_i) * (U0ᵀ *ᵥ x.1) r = 0 := by linarith
              exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne) |>.symm
          dsimp only
          rw [hvec, Matrix.mulVec_mulVec, hU0_R, Matrix.one_mulVec]
        map_add' := fun f g => by
          apply Subtype.ext; dsimp only [Submodule.coe_add]
          rw [← Matrix.mulVec_add]; congr 1; ext r; by_cases hr : r ∈ S <;> simp [hr]
        map_smul' := fun c f => by
          apply Subtype.ext; dsimp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
          rw [← Matrix.mulVec_smul]; congr 1; ext r; by_cases hr : r ∈ S <;> simp [hr] }
    rw [← LinearEquiv.finrank_eq e1, Module.finrank_pi, Fintype.card_coe]
  -- Also `E ≃ₗ (Fin m ⊕ Unit → ℝ)` using the single eigenvector `vi = U_A e_i` on each copy!
  obtain ⟨UA, hUA_L, hUA_R, hA_eq⟩ := real_symm_spectral_decomp hA
  set vi : Fin N → ℝ := UA *ᵥ Pi.single i 1
  have hvi_eig : A *ᵥ vi = lam_i • vi := real_symm_eigenvector_mulVec hUA_L hA_eq i
  have hvi_norm : vi ⬝ᵥ vi = 1 := by
    rw [isometry_dotProduct hUA_L]; simp [dotProduct, Pi.single_apply]
  have hA_ker_1d : ∀ w : Fin N → ℝ, A *ᵥ w = lam_i • w → w = (vi ⬝ᵥ w) • vi := by
    intro w hw
    set c := UAᵀ *ᵥ w
    have hci : c i = vi ⬝ᵥ w := by
      calc c i = Pi.single i (1 : ℝ) ⬝ᵥ c := by simp [dotProduct, Pi.single_apply]
        _ = (UA *ᵥ Pi.single i 1) ⬝ᵥ w := by rw [mulVec_dotProduct_transpose]
    have hzero : ∀ j : Fin N, j ≠ i → c j = 0 := by
      intro j hj
      have hdiag : Matrix.diagonal hA.eigenvalues *ᵥ c = lam_i • c := by
        have h1 : UAᵀ *ᵥ (A *ᵥ w) = Matrix.diagonal hA.eigenvalues *ᵥ c := by
          conv_lhs => rw [hA_eq]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc UAᵀ (UA * Matrix.diagonal hA.eigenvalues) UAᵀ,
            ← Matrix.mul_assoc UAᵀ UA, hUA_L, Matrix.one_mul, ← Matrix.mulVec_mulVec]
        rw [← h1, hw, Matrix.mulVec_smul]
      have hjeq := congrFun hdiag j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hjeq
      have hdiff : (hA.eigenvalues j - lam_i) * c j = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hsimple j hj))
    have hc_eq : c = (vi ⬝ᵥ w) • Pi.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hci]
      · simp [hzero j hj, hj]
    calc w = UA *ᵥ c := by rw [Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
      _ = UA *ᵥ ((vi ⬝ᵥ w) • Pi.single i 1) := by rw [hc_eq]
      _ = (vi ⬝ᵥ w) • vi := by rw [Matrix.mulVec_smul]
  have hfin2 : Module.finrank ℝ E = m + 1 := by
    let e2 : (Fin m ⊕ Unit → ℝ) ≃ₗ[ℝ] E :=
      { toFun := fun f =>
          ⟨fun s => Sum.elim (fun bi => f (Sum.inl bi.1) * vi bi.2)
                             (fun r => f (Sum.inr ()) * vi r) s, by
            change balancedCoreOp m A *ᵥ _ = lam_i • _
            ext s
            cases s with
            | inl bi =>
              simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, Pi.smul_apply,
                smul_eq_mul]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single bi.1]
              · have hrow := congrFun hvi_eig bi.2
                simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
                have hfac : ∑ r : Fin N, coreLift m A bi (bi.1, r) * (f (Sum.inl bi.1) * vi r) =
                    f (Sum.inl bi.1) * ∑ r : Fin N, A bi.2 r * vi r := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by simp [coreLift]; ring
                rw [hfac, hrow]; ring
              · intro b' _ hb'
                have : bi.1 ≠ b' := hb'.symm
                simp [coreLift, this]
              · simp
            | inr r =>
              simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
                Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, Pi.smul_apply,
                smul_eq_mul]
              have hrow := congrFun hvi_eig r
              simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
              have hfac : ∑ t : Fin N, A r t * (f (Sum.inr ()) * vi t) =
                  f (Sum.inr ()) * ∑ t : Fin N, A r t * vi t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
              rw [hfac, hrow]; ring⟩
        invFun := fun x u =>
          Sum.elim (fun b => vi ⬝ᵥ (fun r => x.1 (Sum.inl (b, r))))
                   (fun _ => vi ⬝ᵥ (fun r => x.1 (Sum.inr r))) u
        left_inv := fun f => by
          ext u; cases u with
          | inl b =>
            simp only [Sum.elim_inl]
            have h1 : (fun r => f (Sum.inl b) * vi r) = f (Sum.inl b) • vi := rfl
            rw [h1, dotProduct_smul, smul_eq_mul, hvi_norm, mul_one]
          | inr u =>
            cases u
            simp only [Sum.elim_inr]
            have h1 : (fun r => f (Sum.inr ()) * vi r) = f (Sum.inr ()) • vi := rfl
            rw [h1, dotProduct_smul, smul_eq_mul, hvi_norm, mul_one]
        right_inv := fun x => by
          apply Subtype.ext
          ext s; cases s with
          | inl bi =>
            have hAb : A *ᵥ (fun r => x.1 (Sum.inl (bi.1, r))) =
                lam_i • (fun r => x.1 (Sum.inl (bi.1, r))) := by
              ext r
              have hrow := congrFun x.2 (Sum.inl (bi.1, r))
              simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hrow ⊢
              rw [Fintype.sum_prod_type, Finset.sum_eq_single bi.1] at hrow
              · simpa [coreLift] using hrow
              · intro b' _ hb'; have : bi.1 ≠ b' := hb'.symm; simp [coreLift, this]
              · simp
            have hw := congrFun (hA_ker_1d _ hAb) bi.2
            simpa [Sum.elim_inl] using hw.symm
          | inr r =>
            have hAb : A *ᵥ (fun t => x.1 (Sum.inr t)) = lam_i • (fun t => x.1 (Sum.inr t)) := by
              ext t
              have hrow := congrFun x.2 (Sum.inr t)
              simp only [Matrix.mulVec, dotProduct, balancedCoreOp, Fintype.sum_sum_type,
                Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
                zero_mul, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hrow ⊢
              exact hrow
            have hw := congrFun (hA_ker_1d _ hAb) r
            simpa [Sum.elim_inr] using hw.symm
        map_add' := fun f g => by
          apply Subtype.ext; ext s; cases s <;> simp [add_mul]
        map_smul' := fun c f => by
          apply Subtype.ext; ext s; cases s <;> simp [mul_assoc] }
    rw [← LinearEquiv.finrank_eq e2, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit]
  omega

/-- **Theorem 4.1 (Part 2: Spectral enclosure, incoming leakage eq. (4.3), and both outgoing
band-leakage bounds eq. (4.4))** for the balanced dilation `B_b`. -/
theorem balanced_dilation_leakage {m N : ℕ} (hm : 0 < m)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {δ : ℝ} (hδ : ‖Δ‖ ≤ δ)
    (i : Fin N) {gi : ℝ} (hgap : 2 * δ < gi)
    (hsep : ∀ j : Fin N, j ≠ i → gi ≤ |hA.eigenvalues j - hA.eigenvalues i|) :
    let B := coreLift m A + Δ
    let J := diagIsometry m N
    let H := Jᵀ * Δ * J
    let B_b := balancedOp B A H
    let J_b := balancedIsometry m N
    let D_b := balancedObs m N
    let κ_b := Real.sqrt (2 * (m : ℝ))
    let hBb : B_b.IsHermitian := fromBlocks_diag_isHermitian ((coreLift_isHermitian hA).add hΔ)
      (hA.sub (by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
        have hΔt : Δᵀ = Δ := by simpa [conjTranspose_eq_transpose_real] using hΔ.eq
        simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hΔt]))
    let lam_i := hA.eigenvalues i
    let vi : Fin N → ℝ := hA.eigenvectorUnitary.1 *ᵥ Pi.single i 1
    let Pi_i : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec vi vi
    let Eib := spectralProj hBb (fun t => |t - lam_i| ≤ δ)
    -- (1) Spectral enclosure `spec(B_b) ⊆ Λ_δ`
    (∀ r, ∃ j : Fin N, |hBb.eigenvalues r - hA.eigenvalues j| ≤ δ) ∧
    -- (2) Incoming embedding leakage `‖(I - E_i^b) J_b v_i‖ ≤ δ / (g_i - δ)` (eq. (4.3))
    ‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ ≤ δ / (gi - δ) ∧
    -- (3) Incoming observed leakage `‖v_iᵀ D_b (I - E_i^b)‖ ≤ κ_b δ / (g_i - δ)` (eq. (4.3))
    (∀ z, |vi ⬝ᵥ (D_b *ᵥ ((1 - Eib) *ᵥ z))| ≤ (κ_b * δ / (gi - δ)) * ‖WithLp.toLp 2 z‖) ∧
    -- (4) Outgoing band leakage, sum-of-squares bound (eq. (4.4))
    ‖(1 - Pi_i) * J_bᵀ * Eib‖ ≤
      Real.sqrt (∑ j ∈ Finset.univ.erase i, δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2) ∧
    -- (5) Outgoing band leakage, rank/Frobenius bound `√min(N-1, m+1) δ / (g_i - δ)` (eq. (4.4))
    ‖(1 - Pi_i) * J_bᵀ * Eib‖ ≤ Real.sqrt ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ / (gi - δ) := by
  intro B J H B_b J_b D_b κ_b hBb lam_i vi Pi_i Eib
  have hδ0 : 0 ≤ δ := (norm_nonneg Δ).trans hδ
  have hgi_sub_pos : 0 < gi - δ := by linarith
  have hH_norm : ‖H‖ ≤ δ := by
    have hJ1 : ‖J‖ ≤ 1 := l2_opNorm_le_one_of_isometry (diagIsometry_isometry hm)
    have hJt1 : ‖Jᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hJ1
    calc ‖Jᵀ * Δ * J‖ ≤ ‖Jᵀ * Δ‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Jᵀ‖ * ‖Δ‖) * ‖J‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * δ) * 1 := mul_le_mul (mul_le_mul hJt1 hδ (norm_nonneg _) zero_le_one) hJ1
          (norm_nonneg _) (by positivity)
      _ = δ := by ring
  set hA0b := fromBlocks_diag_isHermitian (coreLift_isHermitian (m := m) hA) hA
  have hΔb_norm : ‖B_b - balancedCoreOp m A‖ ≤ δ := by
    have hΔb_eq : B_b - balancedCoreOp m A = Matrix.fromBlocks Δ 0 0 (-H) := by
      ext s t; cases s <;> cases t <;> simp [B_b, balancedOp, balancedCoreOp, B]
    rw [hΔb_eq]
    exact fromBlocks_diag_l2_opNorm_le hδ0 hδ (by rwa [norm_neg])
  -- Core intertwining `B_b J_b - J_b A = (B_b - A_{0,b}) J_b`, norm ≤ δ
  have hCoreInter : balancedCoreOp m A * J_b = J_b * A := by
    have hCA := coreLift_intertwines_diagIsometry (m := m) A
    ext s j
    cases s with
    | inl bi =>
      have hL : (balancedCoreOp m A * J_b) (Sum.inl bi) j =
          (Real.sqrt 2)⁻¹ * (coreLift m A * J) bi j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [balancedCoreOp, J_b, balancedIsometry, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.of_apply, Sum.elim_inl]
        rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have hR : (J_b * A) (Sum.inl bi) j = (Real.sqrt 2)⁻¹ * (J * A) bi j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [J_b, balancedIsometry, J]; ring
      rw [hL, hR, hCA]
    | inr r =>
      have hL : (balancedCoreOp m A * J_b) (Sum.inr r) j = (Real.sqrt 2)⁻¹ * A r j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [balancedCoreOp, J_b, balancedIsometry, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
          Matrix.of_apply, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro s _ hsj; simp [hsj]
        · simp
      have hR : (J_b * A) (Sum.inr r) j = (Real.sqrt 2)⁻¹ * A r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [J_b, balancedIsometry]
        · intro s _ hsr; have : r ≠ s := hsr.symm; simp [J_b, balancedIsometry, this]
        · simp
      rw [hL, hR]
  have hInterJ : ‖B_b * J_b - J_b * A‖ ≤ δ := by
    have hfac : B_b * J_b - J_b * A = (B_b - balancedCoreOp m A) * J_b := by
      rw [Matrix.sub_mul, hCoreInter]
    rw [hfac]
    calc ‖(B_b - balancedCoreOp m A) * J_b‖
        ≤ ‖B_b - balancedCoreOp m A‖ * ‖J_b‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ δ * 1 := mul_le_mul hΔb_norm
            (l2_opNorm_le_one_of_isometry (balancedIsometry_isometry hm)) (norm_nonneg _) hδ0
      _ = δ := mul_one δ
  -- (1) Weyl spectral enclosure `spec(B_b) ⊆ Λ_δ`
  have hEncl : ∀ r, ∃ j : Fin N, |hBb.eigenvalues r - hA.eigenvalues j| ≤ δ := by
    intro r
    obtain ⟨l, hl⟩ := weyl_eigenvalue_enclosure hA0b hBb hΔb_norm r
    obtain ⟨j, hj⟩ := balancedCoreOp_eigenvalue_mem hA l
    exact ⟨j, by rwa [← hj]⟩
  -- Helper: eigenvector `v_j` of `A`
  set UA := hA.eigenvectorUnitary.1
  have hUA_L : UAᵀ * UA = 1 := spec_U_left hA
  have hUA_R : UA * UAᵀ = 1 := spec_U_right hA
  have hA_eq : A = UA * Matrix.diagonal hA.eigenvalues * UAᵀ := spec_decomp hA
  let vj : Fin N → (Fin N → ℝ) := fun j => UA *ᵥ Pi.single j 1
  have hvj_eig : ∀ j, A *ᵥ vj j = hA.eigenvalues j • vj j :=
    fun j => real_symm_eigenvector_mulVec hUA_L hA_eq j
  have hvj_norm : ∀ j, vj j ⬝ᵥ vj j = 1 := fun j => by
    rw [isometry_dotProduct hUA_L]; simp [dotProduct, Pi.single_apply]
  have hvj_res : ∀ j, (((B_b - hA.eigenvalues j • (1 : Matrix _ _ ℝ)) *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ
      ((B_b - hA.eigenvalues j • (1 : Matrix _ _ ℝ)) *ᵥ (J_b *ᵥ vj j))) ≤ δ ^ 2 := by
    intro j
    have heq : (B_b - hA.eigenvalues j • (1 : Matrix _ _ ℝ)) *ᵥ (J_b *ᵥ vj j) =
        (B_b * J_b - J_b * A) *ᵥ vj j := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_smul, ← hvj_eig j, Matrix.mulVec_mulVec (M := B_b) (N := J_b),
        Matrix.mulVec_mulVec (M := J_b) (N := A)]
    rw [heq]
    have h1 := (l2_opNorm_le_iff_dotProduct hδ0).mp hInterJ (vj j)
    rwa [hvj_norm j, mul_one] at h1
  -- (2) Incoming embedding leakage `‖(1 - Eib) J_b v_i‖ ≤ δ / (g_i - δ)`
  have hInc_sq : (((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ (((1 - Eib) * J_b) *ᵥ vi) ≤
      (δ / (gi - δ)) ^ 2 := by
    rw [one_sub_spectralProj_eq, ← Matrix.mulVec_mulVec]
    have hsep_out : ∀ r, ¬ (|hBb.eigenvalues r - lam_i| ≤ δ) → gi - δ ≤ |hBb.eigenvalues r - lam_i| := by
      intro r hr
      obtain ⟨j, hj⟩ := hEncl r
      by_cases hji : j = i
      · subst hji; exact absurd hj hr
      · have hdist := hsep j hji
        have htri : |hA.eigenvalues j - lam_i| ≤ |hA.eigenvalues j - hBb.eigenvalues r| +
            |hBb.eigenvalues r - lam_i| := by
          have : hA.eigenvalues j - lam_i = (hA.eigenvalues j - hBb.eigenvalues r) +
              (hBb.eigenvalues r - lam_i) := by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_sub_comm (hA.eigenvalues j) (hBb.eigenvalues r)] at htri
        linarith
    have hres := spectralProj_resolvent_bound hBb (fun t => ¬ (|t - lam_i| ≤ δ))
      hgi_sub_pos.le hsep_out (J_b *ᵥ vi)
    have hvi_r : (((B_b - lam_i • (1 : Matrix _ _ ℝ)) *ᵥ (J_b *ᵥ vi)) ⬝ᵥ
        ((B_b - lam_i • (1 : Matrix _ _ ℝ)) *ᵥ (J_b *ᵥ vi))) ≤ δ ^ 2 := hvj_res i
    have hle : (gi - δ) ^ 2 *
        ((spectralProj hBb (fun t => ¬|t - lam_i| ≤ δ) *ᵥ (J_b *ᵥ vi)) ⬝ᵥ
         (spectralProj hBb (fun t => ¬|t - lam_i| ≤ δ) *ᵥ (J_b *ᵥ vi))) ≤ δ ^ 2 :=
      hres.trans hvi_r
    rw [div_pow, le_div_iff₀ (pow_pos hgi_sub_pos 2), mul_comm]
    exact hle
  have hInc_emb : ‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ ≤ δ / (gi - δ) := by
    have hsq : ‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ ^ 2 ≤ (δ / (gi - δ)) ^ 2 := by
      rw [norm_toLp_sq]; exact hInc_sq
    exact le_of_sq_le_sq hsq (div_nonneg hδ0 hgi_sub_pos.le)
  -- (3) Incoming observed leakage
  have hInc_obs : ∀ z, |vi ⬝ᵥ (D_b *ᵥ ((1 - Eib) *ᵥ z))| ≤
      (κ_b * δ / (gi - δ)) * ‖WithLp.toLp 2 z‖ := by
    intro z
    have h1Et : (1 - Eib)ᵀ = 1 - Eib := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, spectralProj_transpose]
    have hinner : vi ⬝ᵥ (D_b *ᵥ ((1 - Eib) *ᵥ z)) =
        κ_b * ((((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ z) := by
      dsimp only [D_b, balancedObs]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      calc vi ⬝ᵥ (J_bᵀ *ᵥ ((1 - Eib) *ᵥ z))
          = (J_b *ᵥ vi) ⬝ᵥ ((1 - Eib) *ᵥ z) := by
              rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose]
        _ = ((1 - Eib) *ᵥ (J_b *ᵥ vi)) ⬝ᵥ z := by
              rw [dotProduct_mulVec_transpose, h1Et]
        _ = (((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ z := by rw [Matrix.mulVec_mulVec]
    rw [hinner, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcs : |(((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ z| ≤
        ‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ * ‖WithLp.toLp 2 z‖ := by
      have hsq : |(((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ z| ^ 2 ≤
          (‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ * ‖WithLp.toLp 2 z‖) ^ 2 := by
        rw [sq_abs, mul_pow, norm_toLp_sq, norm_toLp_sq]
        simpa [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (((1 - Eib) * J_b) *ᵥ vi) z
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc κ_b * |(((1 - Eib) * J_b) *ᵥ vi) ⬝ᵥ z|
        ≤ κ_b * (‖WithLp.toLp 2 (((1 - Eib) * J_b) *ᵥ vi)‖ * ‖WithLp.toLp 2 z‖) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ ≤ κ_b * ((δ / (gi - δ)) * ‖WithLp.toLp 2 z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hInc_emb (norm_nonneg _)) (Real.sqrt_nonneg _)
      _ = (κ_b * δ / (gi - δ)) * ‖WithLp.toLp 2 z‖ := by ring
  -- Helper identity: `(1 - Pi_i) *ᵥ y = ∑ j ≠ i, (vj j ⬝ᵥ y) • vj j`, so
  -- `‖(1 - Pi_i) *ᵥ y‖² = ∑ j ∈ univ.erase i, (vj j ⬝ᵥ y)²`.
  have hProj_orth : ∀ y : Fin N → ℝ,
      ((1 - Pi_i) *ᵥ y) ⬝ᵥ ((1 - Pi_i) *ᵥ y) = ∑ j ∈ Finset.univ.erase i, (vj j ⬝ᵥ y) ^ 2 := by
    intro y
    set c : Fin N → ℝ := UAᵀ *ᵥ y
    have hcj : ∀ j, c j = vj j ⬝ᵥ y := fun j => by
      calc c j = Pi.single j (1 : ℝ) ⬝ᵥ c := by simp [dotProduct, Pi.single_apply]
        _ = (UA *ᵥ Pi.single j 1) ⬝ᵥ y := by rw [mulVec_dotProduct_transpose]
    have hPi_y : Pi_i *ᵥ y = (c i) • vi := by
      ext r
      simp only [Pi_i, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [hcj i]
      simp only [vj, vi, UA, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hvec : (1 - Pi_i) *ᵥ y = UA *ᵥ (fun j => if j = i then 0 else c j) := by
      have hy : y = UA *ᵥ c := by rw [Matrix.mulVec_mulVec, hUA_R, Matrix.one_mulVec]
      calc (1 - Pi_i) *ᵥ y = y - Pi_i *ᵥ y := by simp [Matrix.sub_mulVec]
        _ = UA *ᵥ c - (c i) • (UA *ᵥ Pi.single i 1) := by rw [hPi_y, hy]
        _ = UA *ᵥ (c - (c i) • Pi.single i 1) := by rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        _ = UA *ᵥ (fun j => if j = i then 0 else c j) := by
              congr 1; ext j; by_cases hj : j = i <;> simp [hj]
    rw [hvec, isometry_dotProduct hUA_L, dotProduct_self_eq_sum_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji, hcj j]
  -- (4) Outgoing band leakage, sum-of-squares bound (eq. (4.4))
  have hOut_sos : ‖(1 - Pi_i) * J_bᵀ * Eib‖ ≤
      Real.sqrt (∑ j ∈ Finset.univ.erase i, δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2) := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [l2_opNorm_le_iff_dotProduct (Real.sqrt_nonneg _), Real.sq_sqrt hsum_nn]
    intro z
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hProj_orth]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z)) ^ 2 ≤
          (δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2) * (z ⬝ᵥ z) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsep_j : 0 < |hA.eigenvalues j - lam_i| - δ := by linarith [hsep j hji]
      have hEj_sq : (Eib *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ (Eib *ᵥ (J_b *ᵥ vj j)) ≤
          δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2 := by
        have hsep_band : ∀ r, |hBb.eigenvalues r - lam_i| ≤ δ →
            |hA.eigenvalues j - lam_i| - δ ≤ |hBb.eigenvalues r - hA.eigenvalues j| := by
          intro r hr
          have htri : |hA.eigenvalues j - lam_i| ≤ |hA.eigenvalues j - hBb.eigenvalues r| +
              |hBb.eigenvalues r - lam_i| := by
            have : hA.eigenvalues j - lam_i = (hA.eigenvalues j - hBb.eigenvalues r) +
                (hBb.eigenvalues r - lam_i) := by ring
            rw [this]; exact abs_add_le _ _
          rw [abs_sub_comm (hA.eigenvalues j) (hBb.eigenvalues r)] at htri
          linarith
        have hres := spectralProj_resolvent_bound hBb (fun t => |t - lam_i| ≤ δ)
          hsep_j.le hsep_band (J_b *ᵥ vj j)
        have hle := hres.trans (hvj_res j)
        rw [le_div_iff₀ (pow_pos hsep_j 2), mul_comm]
        exact hle
      have hdot_eq : vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z) = (Eib *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ z := by
        rw [← Matrix.mulVec_mulVec]
        calc vj j ⬝ᵥ (J_bᵀ *ᵥ (Eib *ᵥ z))
            = (J_b *ᵥ vj j) ⬝ᵥ (Eib *ᵥ z) := by
                rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose]
          _ = (Eib *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ z := by
                rw [dotProduct_mulVec_transpose, spectralProj_transpose]
      rw [hdot_eq]
      have hcs : ((Eib *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ z) ^ 2 ≤
          ((Eib *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ (Eib *ᵥ (J_b *ᵥ vj j))) * (z ⬝ᵥ z) := by
        simpa [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Eib *ᵥ (J_b *ᵥ vj j)) z
      have hzz_nn : 0 ≤ z ⬝ᵥ z := by
        rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right hEj_sq hzz_nn)
    calc ∑ j ∈ Finset.univ.erase i, (vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z)) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase i,
            (δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2) * (z ⬝ᵥ z) :=
            Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.univ.erase i, δ ^ 2 / (|hA.eigenvalues j - lam_i| - δ) ^ 2) * (z ⬝ᵥ z) := by
            rw [Finset.sum_mul]
  -- (5) Outgoing band leakage, rank/Frobenius bound `√min(N-1, m+1) δ / (g_i - δ)` (eq. (4.4))
  have hOut_rank : ‖(1 - Pi_i) * J_bᵀ * Eib‖ ≤
      Real.sqrt ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ / (gi - δ) := by
    have hconst_nn : 0 ≤ Real.sqrt ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ / (gi - δ) := by positivity
    rw [l2_opNorm_le_iff_dotProduct hconst_nn]
    intro z
    set SB : Finset ((Fin m × Fin N) ⊕ Fin N) :=
      Finset.univ.filter fun r => |hBb.eigenvalues r - lam_i| ≤ δ
    set UB := hBb.eigenvectorUnitary.1
    have hUB_L : UBᵀ * UB = 1 := spec_U_left hBb
    have hUB_R : UB * UBᵀ = 1 := spec_U_right hBb
    have hBb_eq : B_b = UB * Matrix.diagonal hBb.eigenvalues * UBᵀ := spec_decomp hBb
    let ψ : ((Fin m × Fin N) ⊕ Fin N) → (((Fin m × Fin N) ⊕ Fin N) → ℝ) :=
      fun r => UB *ᵥ Pi.single r 1
    have hψ_eig : ∀ r, B_b *ᵥ ψ r = hBb.eigenvalues r • ψ r :=
      fun r => real_symm_eigenvector_mulVec hUB_L hBb_eq r
    -- Expand `Eib *ᵥ z = ∑ r ∈ SB, c_r • ψ r` where `c = UBᵀ *ᵥ z`, `∑ r ∈ SB, c_r² ≤ z ⬝ᵥ z`.
    set cz := UBᵀ *ᵥ z
    have hcz_sum : ∑ r ∈ SB, (cz r) ^ 2 ≤ z ⬝ᵥ z := by
      have htot : ∑ r, (cz r) ^ 2 = z ⬝ᵥ z := by
        rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUB_R)]
      rw [← htot]
      exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg (cz r)
    have hdot_expand : ∀ j, vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z) =
        ∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) * cz r := by
      intro j
      have hEibz : Eib *ᵥ z = UB *ᵥ (fun r => if r ∈ SB then cz r else 0) := by
        dsimp only [Eib, spectralProj]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        congr 1; ext r; by_cases hr : |hBb.eigenvalues r - lam_i| ≤ δ
        · have hrS : r ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
          simp [Matrix.mulVec_diagonal, hr, hrS, cz, UB]
        · have hrS : r ∉ SB := by simpa [SB] using hr
          simp [Matrix.mulVec_diagonal, hr, hrS]
      have h1 : vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z) = (J_b *ᵥ vj j) ⬝ᵥ (Eib *ᵥ z) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
      have h2 : (J_b *ᵥ vj j) ⬝ᵥ (UB *ᵥ (fun r => if r ∈ SB then cz r else 0)) =
          (UBᵀ *ᵥ (J_b *ᵥ vj j)) ⬝ᵥ (fun r => if r ∈ SB then cz r else 0) := by
        rw [dotProduct_mulVec_transpose]
      have h3 : ∀ r, (UBᵀ *ᵥ (J_b *ᵥ vj j)) r = ψ r ⬝ᵥ (J_b *ᵥ vj j) := fun r => by
        calc (UBᵀ *ᵥ (J_b *ᵥ vj j)) r
            = Pi.single r (1 : ℝ) ⬝ᵥ (UBᵀ *ᵥ (J_b *ᵥ vj j)) := by simp [dotProduct, Pi.single_apply]
          _ = ψ r ⬝ᵥ (J_b *ᵥ vj j) := by rw [mulVec_dotProduct_transpose]
      rw [h1, hEibz, h2, dotProduct]
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun r _ => by rw [h3 r]
    -- Apply Cauchy–Schwarz over `r ∈ SB` for each `j ∈ univ.erase i`:
    have hFrob_le : ∑ j ∈ Finset.univ.erase i, (vj j ⬝ᵥ ((J_bᵀ * Eib) *ᵥ z)) ^ 2 ≤
        (∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2) * (z ⬝ᵥ z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hdot_expand j]
      have hcs : (∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) * cz r) ^ 2 ≤
          (∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2) * (∑ r ∈ SB, (cz r) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq SB (fun r => ψ r ⬝ᵥ (J_b *ᵥ vj j)) cz
      exact hcs.trans (mul_le_mul_of_nonneg_left hcz_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    -- Relate `(ψ r ⬝ᵥ J_b vj)` to `ψ r ⬝ᵥ (B_b J_b - J_b A) vj`
    set M := B_b * J_b - J_b * A
    have hcomm_entry : ∀ r ∈ SB, ∀ j ∈ Finset.univ.erase i,
        (gi - δ) ^ 2 * (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2 ≤ (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 := by
      intro r hr j hj
      have hr_le : |hBb.eigenvalues r - lam_i| ≤ δ := (Finset.mem_filter.mp hr).2
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsep_rj : gi - δ ≤ |hBb.eigenvalues r - hA.eigenvalues j| := by
        have htri : |hA.eigenvalues j - lam_i| ≤ |hA.eigenvalues j - hBb.eigenvalues r| +
            |hBb.eigenvalues r - lam_i| := by
          have : hA.eigenvalues j - lam_i = (hA.eigenvalues j - hBb.eigenvalues r) +
              (hBb.eigenvalues r - lam_i) := by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_sub_comm (hA.eigenvalues j) (hBb.eigenvalues r)] at htri
        linarith [hsep j hji]
      have hid : ψ r ⬝ᵥ (M *ᵥ vj j) =
          (hBb.eigenvalues r - hA.eigenvalues j) * (ψ r ⬝ᵥ (J_b *ᵥ vj j)) := by
        have hBbt : B_bᵀ = B_b := by simpa [conjTranspose_eq_transpose_real] using hBb.eq
        have h1 : ψ r ⬝ᵥ ((B_b * J_b) *ᵥ vj j) = hBb.eigenvalues r * (ψ r ⬝ᵥ (J_b *ᵥ vj j)) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, hBbt, hψ_eig r,
            smul_dotProduct, smul_eq_mul]
        have h2 : ψ r ⬝ᵥ ((J_b * A) *ᵥ vj j) = hA.eigenvalues j * (ψ r ⬝ᵥ (J_b *ᵥ vj j)) := by
          rw [← Matrix.mulVec_mulVec, hvj_eig j, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        rw [show M *ᵥ vj j = (B_b * J_b) *ᵥ vj j - (J_b * A) *ᵥ vj j from Matrix.sub_mulVec _ _ _,
          dotProduct_sub, h1, h2]
        ring
      rw [hid, mul_pow]
      have hsq : (gi - δ) ^ 2 ≤ (hBb.eigenvalues r - hA.eigenvalues j) ^ 2 := by
        rw [← sq_abs (hBb.eigenvalues r - hA.eigenvalues j)]
        exact pow_le_pow_left₀ hgi_sub_pos.le hsep_rj 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    -- Bound double sum by BOTH `(N - 1) * δ²` and `SB.card * δ²` (with `SB.card ≤ m + 1`)
    have hDouble_le_N : ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤
        ((N - 1 : ℕ) : ℝ) * δ ^ 2 := by
      have hrow : ∀ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤ δ ^ 2 := by
        intro j _
        have hBessel : ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤ (M *ᵥ vj j) ⬝ᵥ (M *ᵥ vj j) := by
          have htot : ∑ r, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 = (M *ᵥ vj j) ⬝ᵥ (M *ᵥ vj j) := by
            have hcoord : ∀ r, ψ r ⬝ᵥ (M *ᵥ vj j) = (UBᵀ *ᵥ (M *ᵥ vj j)) r := fun r => by
              calc ψ r ⬝ᵥ (M *ᵥ vj j)
                  = Pi.single r (1 : ℝ) ⬝ᵥ (UBᵀ *ᵥ (M *ᵥ vj j)) := by
                      rw [mulVec_dotProduct_transpose]
                _ = (UBᵀ *ᵥ (M *ᵥ vj j)) r := by simp [dotProduct, Pi.single_apply]
            simp_rw [hcoord]
            rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUB_R)]
          rw [← htot]
          exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _
        have hM := (l2_opNorm_le_iff_dotProduct hδ0).mp hInterJ (vj j)
        rw [hvj_norm j, mul_one] at hM
        exact hBessel.trans hM
      calc ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2
          ≤ ∑ _j ∈ Finset.univ.erase i, δ ^ 2 := Finset.sum_le_sum hrow
        _ = ((Finset.univ.erase i).card : ℝ) * δ ^ 2 := by simp
        _ = ((N - 1 : ℕ) : ℝ) * δ ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hSB_card : SB.card ≤ m + 1 := by
      have hsimple : ∀ j : Fin N, j ≠ i → hA.eigenvalues j ≠ lam_i := fun j hj heq => by
        have := hsep j hj; rw [heq, sub_self, abs_zero] at this; linarith
      have hsepA0 : ∀ l, hA0b.eigenvalues l ≠ lam_i → gi ≤ |hA0b.eigenvalues l - lam_i| := by
        intro l hl
        obtain ⟨j, hj⟩ := balancedCoreOp_eigenvalue_mem hA l
        have hji : j ≠ i := fun h => by subst h; exact hl hj
        rw [hj]; exact hsep j hji
      have hcnt := band_eigenvalue_count_le hA0b hBb hΔb_norm hgap hsepA0
      rwa [balancedCoreOp_eigenvalue_card hA i hsimple] at hcnt
    have hDouble_le_m : ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * δ ^ 2 := by
      rw [Finset.sum_comm]
      have hcol : ∀ r ∈ SB, ∑ j ∈ Finset.univ.erase i, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤ δ ^ 2 := by
        intro r _
        have hcoord : ∀ j, ψ r ⬝ᵥ (M *ᵥ vj j) = (UAᵀ *ᵥ (Mᵀ *ᵥ ψ r)) j := fun j => by
          rw [dotProduct_mulVec_transpose, dotProduct_comm]
          calc vj j ⬝ᵥ (Mᵀ *ᵥ ψ r)
              = Pi.single j (1 : ℝ) ⬝ᵥ (UAᵀ *ᵥ (Mᵀ *ᵥ ψ r)) := by
                  rw [mulVec_dotProduct_transpose]
            _ = (UAᵀ *ᵥ (Mᵀ *ᵥ ψ r)) j := by simp [dotProduct, Pi.single_apply]
        have hBessel : ∑ j ∈ Finset.univ.erase i, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤
            (Mᵀ *ᵥ ψ r) ⬝ᵥ (Mᵀ *ᵥ ψ r) := by
          have htot : ∑ j, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 = (Mᵀ *ᵥ ψ r) ⬝ᵥ (Mᵀ *ᵥ ψ r) := by
            simp_rw [hcoord]
            rw [← dotProduct_self_eq_sum_sq, isometry_dotProduct (by simpa using hUA_R)]
          rw [← htot]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun j _ _ => sq_nonneg _
        have hψ_norm : ψ r ⬝ᵥ ψ r = 1 := by
          rw [isometry_dotProduct hUB_L]; simp [dotProduct, Pi.single_apply]
        have hMt : ‖Mᵀ‖ ≤ δ := by rwa [l2_opNorm_transpose]
        have hM := (l2_opNorm_le_iff_dotProduct hδ0).mp hMt (ψ r)
        rw [hψ_norm, mul_one] at hM
        exact hBessel.trans hM
      calc ∑ r ∈ SB, ∑ j ∈ Finset.univ.erase i, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2
          ≤ ∑ _r ∈ SB, δ ^ 2 := Finset.sum_le_sum hcol
        _ = (SB.card : ℝ) * δ ^ 2 := by simp
        _ ≤ ((m + 1 : ℕ) : ℝ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hSB_card) (sq_nonneg δ)
    have hDouble_min : ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 ≤
        ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ ^ 2 := by
      rcases le_total (N - 1) (m + 1) with hle | hle
      · rwa [Nat.min_eq_left hle]
      · rwa [Nat.min_eq_right hle]
    have hFrob_bound : ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2 ≤
        (Real.sqrt ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ / (gi - δ)) ^ 2 := by
      have hmul : (gi - δ) ^ 2 *
          (∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2) ≤
          ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ ^ 2 := by
        calc (gi - δ) ^ 2 * (∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2)
            = ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB,
                (gi - δ) ^ 2 * (ψ r ⬝ᵥ (J_b *ᵥ vj j)) ^ 2 := by
                simp_rw [Finset.mul_sum]
          _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ r ∈ SB, (ψ r ⬝ᵥ (M *ᵥ vj j)) ^ 2 :=
                Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun r hr =>
                  hcomm_entry r hr j hj
          _ ≤ ((min (N - 1) (m + 1) : ℕ) : ℝ) * δ ^ 2 := hDouble_min
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), le_div_iff₀ (pow_pos hgi_sub_pos 2),
        mul_comm]
      exact hmul
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hProj_orth]
    have hzz_nn : 0 ≤ z ⬝ᵥ z := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hFrob_le.trans (mul_le_mul_of_nonneg_right hFrob_bound hzz_nn)
  exact ⟨hEncl, hInc_emb, hInc_obs, hOut_sos, hOut_rank⟩

end BalancedDilation

section ObliqueAndWeighted

/-- **Remark 4.2 (`rem:balanced-oblique`)**:
Adjoining a copy `B̃_b = B_b ⊕ A` on `((Fin m × Fin N) ⊕ Fin N) ⊕ Fin N` yields an
idempotent oblique projection `P̃_b = L_b * D̃_b` with `‖P̃_b‖ = κ_b`, `D̃_b * L_b = 1`,
`L_bᵀ * B̃_b * L_b = A`, and `D̃_b * B̃_b * L_b = A`. -/
theorem balanced_oblique_extension {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {B_b : Matrix α α ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    {J_b : Matrix α (Fin N) ℝ} (hJb : J_bᵀ * J_b = 1) (hComp : J_bᵀ * B_b * J_b = A)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    let B_tilde : Matrix (α ⊕ Fin N) (α ⊕ Fin N) ℝ := Matrix.fromBlocks B_b 0 0 A
    let J_tilde : Matrix (α ⊕ Fin N) (Fin N) ℝ :=
      Matrix.of fun s j => Sum.elim (fun a => J_b a j) (fun _ => 0) s
    let W_b : Matrix (α ⊕ Fin N) (Fin N) ℝ :=
      Matrix.of fun s j => Sum.elim (fun _ => 0) (fun r => (1 : Matrix (Fin N) (Fin N) ℝ) r j) s
    let c_b := κ⁻¹
    let L_b := c_b • J_tilde + Real.sqrt (1 - c_b ^ 2) • W_b
    let D_tilde := κ • J_tildeᵀ
    let P_tilde := L_b * D_tilde
    L_bᵀ * L_b = 1 ∧
    D_tilde * L_b = 1 ∧
    P_tilde * P_tilde = P_tilde ∧
    ‖P_tilde‖ = κ ∧
    L_bᵀ * B_tilde * L_b = A ∧
    D_tilde * B_tilde * L_b = A := by
  intro B_tilde J_tilde W_b c_b L_b D_tilde P_tilde
  have hκ_pos : 0 < κ := by linarith
  have hc_sq_le : c_b ^ 2 ≤ 1 := by
    dsimp only [c_b]
    rw [inv_pow]
    have : (1 : ℝ) ≤ κ ^ 2 := by nlinarith
    exact inv_le_one_of_one_le₀ this
  have h1c_nn : 0 ≤ 1 - c_b ^ 2 := sub_nonneg.mpr hc_sq_le
  have hJtJ : J_tildeᵀ * J_tilde = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hR : ∑ r : Fin N, J_tildeᵀ i (Sum.inr r) * J_tilde (Sum.inr r) j = 0 := by
      simp [J_tilde]
    rw [hR, add_zero]
    simpa [J_tilde, Matrix.mul_apply] using congrFun (congrFun hJb i) j
  have hWtW : W_bᵀ * W_b = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ a : α, W_bᵀ i (Sum.inl a) * W_b (Sum.inl a) j = 0 := by simp [W_b]
    rw [hL, zero_add]
    simp only [W_b, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro r _ hri; simp [Matrix.one_apply, hri]
    · simp
  have hJtW : J_tildeᵀ * W_b = 0 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [J_tilde, W_b]
  have hWtJ : W_bᵀ * J_tilde = 0 := by
    have := congrArg Matrix.transpose hJtW; simpa [Matrix.transpose_mul] using this
  have hLb_iso : L_bᵀ * L_b = 1 := by
    dsimp only [L_b]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJtJ, hWtW, hJtW, hWtJ,
      smul_zero, add_zero, zero_add]
    rw [← add_smul, ← sq, Real.mul_self_sqrt h1c_nn, add_sub_cancel, one_smul]
  have hDL : D_tilde * L_b = 1 := by
    dsimp only [D_tilde, L_b]
    rw [Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      hJtJ, hJtW, smul_zero, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hκ_pos.ne', one_smul]
  have hP_idem : P_tilde * P_tilde = P_tilde := by
    dsimp only [P_tilde]
    calc L_b * D_tilde * (L_b * D_tilde) = L_b * (D_tilde * L_b) * D_tilde := by
            simp only [Matrix.mul_assoc]
      _ = L_b * D_tilde := by rw [hDL, Matrix.mul_one]
  have hP_norm : ‖P_tilde‖ = κ := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    dsimp only [P_tilde, D_tilde]
    rw [l2_opNorm_isometry_mul hLb_iso, norm_smul, Real.norm_of_nonneg hκ_pos.le,
      l2_opNorm_transpose, l2_opNorm_eq_one_of_isometry hJtJ, mul_one]
  have hJBJ : J_tildeᵀ * B_tilde * J_tilde = A := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hR : ∑ r : Fin N, J_tildeᵀ i (Sum.inr r) * (B_tilde * J_tilde) (Sum.inr r) j = 0 := by
      simp [J_tilde]
    rw [hR, add_zero]
    have hBJ : ∀ a, (B_tilde * J_tilde) (Sum.inl a) j = (B_b * J_b) a j := fun a => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [B_tilde, J_tilde, Matrix.mul_apply]
    simp_rw [hBJ]
    have hLHS : ∑ a : α, J_tildeᵀ i (Sum.inl a) * (B_b * J_b) a j = (J_bᵀ * B_b * J_b) i j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [J_tilde]
    rw [hLHS, hComp]
  have hWBW : W_bᵀ * B_tilde * W_b = A := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ a : α, W_bᵀ i (Sum.inl a) * (B_tilde * W_b) (Sum.inl a) j = 0 := by simp [W_b]
    rw [hL, zero_add]
    have hBW : ∀ r, (B_tilde * W_b) (Sum.inr r) j = A r j := fun r => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [B_tilde, W_b, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr]
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · simp
    simp_rw [hBW]
    rw [Finset.sum_eq_single i]
    · simp [W_b]
    · intro r _ hri; simp [W_b, Matrix.one_apply, hri]
    · simp
  have hJBW : J_tildeᵀ * B_tilde * W_b = 0 := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hR : ∑ r : Fin N, J_tildeᵀ i (Sum.inr r) * (B_tilde * W_b) (Sum.inr r) j = 0 := by
      simp [J_tilde]
    have hBW0 : ∀ a, (B_tilde * W_b) (Sum.inl a) j = 0 := fun a => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [B_tilde, W_b]
    rw [hR, add_zero]
    exact Finset.sum_eq_zero fun a _ => by rw [hBW0 a, mul_zero]
  have hWBJ : W_bᵀ * B_tilde * J_tilde = 0 := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ a : α, W_bᵀ i (Sum.inl a) * (B_tilde * J_tilde) (Sum.inl a) j = 0 := by
      simp [W_b]
    have hBJ0 : ∀ r, (B_tilde * J_tilde) (Sum.inr r) j = 0 := fun r => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [B_tilde, J_tilde]
    rw [hL, zero_add]
    exact Finset.sum_eq_zero fun r _ => by rw [hBJ0 r, mul_zero]
  have hLBL : L_bᵀ * B_tilde * L_b = A := by
    dsimp only [L_b]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJBJ, hWBW, hJBW, hWBJ,
      smul_zero, add_zero, zero_add]
    rw [← add_smul, ← sq, Real.mul_self_sqrt h1c_nn, add_sub_cancel, one_smul]
  have hDBL : D_tilde * B_tilde * L_b = A := by
    dsimp only [D_tilde, L_b]
    rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hJBJ, hJBW, smul_zero, smul_zero, add_zero,
      smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul]
  exact ⟨hLb_iso, hDL, hP_idem, hP_norm, hLBL, hDBL⟩

/-- **Unequal balancing weights** (§4):
for `0 < hbar ≤ δ` with `‖H‖ ≤ hbar` and `t = δ / (δ + hbar)`, the weighted dilation
`B_t = B ⊕ (A - (t / (1 - t)) H)` with `J_t = col(√t J, √(1-t) I_N)` and `D_t = √(m/t) J_tᵀ`
satisfies exact compression `J_tᵀ B_t J_t = A`, recovery `D_t U_t = Q`, `‖B_t - A_{0,b}‖ ≤ δ`,
and `‖D_t‖ = √(m (1 + hbar / δ)) ≤ √(2m)`. -/
theorem weighted_balanced_dilation {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {Δ : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ.IsHermitian)
    {δ hbar : ℝ} (hδ : ‖Δ‖ ≤ δ) (hhbar_pos : 0 < hbar) (hhbar_le : hbar ≤ δ)
    (hH_le : ‖(diagIsometry m N)ᵀ * Δ * diagIsometry m N‖ ≤ hbar)
    {U_plus : Matrix (Fin m × Fin N) (Fin m) ℝ}
    {Q : Matrix (Fin N) (Fin m) ℝ} (hRec : blockSumMap m N * U_plus = Q) :
    let t := δ / (δ + hbar)
    let J := diagIsometry m N
    let H := Jᵀ * Δ * J
    let B_t := balancedOp (coreLift m A + Δ) A ((t / (1 - t)) • H)
    let J_t : Matrix ((Fin m × Fin N) ⊕ Fin N) (Fin N) ℝ :=
      Matrix.of fun s j =>
        Sum.elim (fun bi => Real.sqrt t * J bi j)
                 (fun r => Real.sqrt (1 - t) * (1 : Matrix (Fin N) (Fin N) ℝ) r j) s
    let U_t := balancedBasis U_plus
    let D_t := Real.sqrt ((m : ℝ) / t) • J_tᵀ
    0 < t ∧ t < 1 ∧
    B_t.IsHermitian ∧
    J_tᵀ * J_t = 1 ∧
    J_tᵀ * B_t * J_t = A ∧
    D_t * U_t = Q ∧
    ‖B_t - balancedCoreOp m A‖ ≤ δ ∧
    ‖D_t‖ = Real.sqrt ((m : ℝ) * (1 + hbar / δ)) ∧
    ‖D_t‖ ≤ Real.sqrt (2 * (m : ℝ)) := by
  intro t J H B_t J_t U_t D_t
  have hδ_pos : 0 < δ := hhbar_pos.trans_le hhbar_le
  have hden_pos : 0 < δ + hbar := by linarith
  have ht_pos : 0 < t := div_pos hδ_pos hden_pos
  have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have h1mt : 1 - t = hbar / (δ + hbar) := by
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have hratio : t / (1 - t) = δ / hbar := by
    rw [h1mt]; dsimp only [t]; field_simp [hden_pos.ne', hhbar_pos.ne']
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
    have hΔt : Δᵀ = Δ := by simpa [conjTranspose_eq_transpose_real] using hΔ.eq
    simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hΔt]
  have hBt_herm : B_t.IsHermitian :=
    fromBlocks_diag_isHermitian ((coreLift_isHermitian hA).add hΔ)
      (hA.sub (by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_smul]
        have hHt : Hᵀ = H := by simpa [conjTranspose_eq_transpose_real] using hH_herm.eq
        rw [hHt]))
  have hJt_iso : J_tᵀ * J_t = 1 := by
    have hJ := diagIsometry_isometry (m := m) (N := N) hm
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ bi : Fin m × Fin N,
        J_tᵀ i (Sum.inl bi) * J_t (Sum.inl bi) j = t * (Jᵀ * J) i j := by
      simp only [J_t, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bi _ => ?_
      have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      calc Real.sqrt t * J bi i * (Real.sqrt t * J bi j)
          = (Real.sqrt t * Real.sqrt t) * (J bi i * J bi j) := by ring
        _ = t * (J bi i * J bi j) := by rw [hs]
    have hR : ∑ r : Fin N, J_tᵀ i (Sum.inr r) * J_t (Sum.inr r) j =
        (1 - t) * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      simp only [J_t, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr]
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.one_apply_eq, mul_one]
        have hs : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
          Real.mul_self_sqrt (by linarith)
        calc Real.sqrt (1 - t) * (Real.sqrt (1 - t) * (1 : Matrix (Fin N) (Fin N) ℝ) i j)
            = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by ring
          _ = (1 - t) * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by rw [hs]
      · intro r _ hri; simp [Matrix.one_apply, hri]
      · simp
    rw [hL, hR, hJ]; ring
  have hCompress : J_tᵀ * B_t * J_t = A := by
    have hJAJ : Jᵀ * coreLift m A * J = A := by
      rw [Matrix.mul_assoc, coreLift_intertwines_diagIsometry, ← Matrix.mul_assoc,
        diagIsometry_isometry hm, Matrix.one_mul]
    have hJBJ : Jᵀ * (coreLift m A + Δ) * J = A + H := by
      rw [Matrix.mul_add, Matrix.add_mul, hJAJ]
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : ∑ bi : Fin m × Fin N,
        J_tᵀ i (Sum.inl bi) * (B_t * J_t) (Sum.inl bi) j = t * (A + H) i j := by
      have hBJ : ∀ bi, (B_t * J_t) (Sum.inl bi) j =
          Real.sqrt t * ((coreLift m A + Δ) * J) bi j := fun bi => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [B_t, balancedOp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, J_t, Matrix.of_apply,
          Sum.elim_inl]
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hBJ]
      rw [← hJBJ, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bi _ => ?_
      have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      simp only [J_t, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl]
      calc Real.sqrt t * J bi i * (Real.sqrt t * ((coreLift m A + Δ) * J) bi j)
          = (Real.sqrt t * Real.sqrt t) * (J bi i * ((coreLift m A + Δ) * J) bi j) := by ring
        _ = t * (J bi i * ((coreLift m A + Δ) * J) bi j) := by rw [hs]
    have hR : ∑ r : Fin N, J_tᵀ i (Sum.inr r) * (B_t * J_t) (Sum.inr r) j =
        (1 - t) * (A - (t / (1 - t)) • H) i j := by
      have hBJ : ∀ r, (B_t * J_t) (Sum.inr r) j =
          Real.sqrt (1 - t) * (A - (t / (1 - t)) • H) r j := fun r => by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [B_t, balancedOp, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, J_t, Matrix.of_apply,
          Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro s _ hsj; simp [hsj]
        · simp
      simp_rw [hBJ]
      rw [Finset.sum_eq_single i]
      · simp only [J_t, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
          Matrix.one_apply_eq, mul_one]
        have hs : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
          Real.mul_self_sqrt (by linarith)
        calc Real.sqrt (1 - t) * (Real.sqrt (1 - t) * (A - (t / (1 - t)) • H) i j)
            = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) * (A - (t / (1 - t)) • H) i j := by ring
          _ = (1 - t) * (A - (t / (1 - t)) • H) i j := by rw [hs]
      · intro r _ hri; simp [J_t, Matrix.one_apply, hri]
      · simp
    rw [hL, hR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1mt_ne : 1 - t ≠ 0 := by linarith
    field_simp [h1mt_ne]
    ring
  have hRecovery : D_t * U_t = Q := by
    have hsqrt_prod : Real.sqrt ((m : ℝ) / t) * Real.sqrt t = Real.sqrt m := by
      rw [Real.sqrt_div (Nat.cast_nonneg m), div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht_pos).ne']
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hR : ∑ r : Fin N, D_t i (Sum.inr r) * U_t (Sum.inr r) j = 0 := by
      simp [U_t, balancedBasis]
    rw [hR, add_zero]
    have hL : ∑ bi : Fin m × Fin N, D_t i (Sum.inl bi) * U_t (Sum.inl bi) j =
        (blockSumMap m N * U_plus) i j := by
      rw [blockSumMap_eq_sqrt_mul_diagIsometry hm, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bi _ => ?_
      simp only [D_t, J_t, U_t, balancedBasis, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Sum.elim_inl, smul_eq_mul]
      calc Real.sqrt ((m : ℝ) / t) * (Real.sqrt t * J bi i) * U_plus bi j
          = (Real.sqrt ((m : ℝ) / t) * Real.sqrt t) * (J bi i * U_plus bi j) := by ring
        _ = Real.sqrt m * (J bi i * U_plus bi j) := by rw [hsqrt_prod]
    rw [hL, hRec]
  have hPert : ‖B_t - balancedCoreOp m A‖ ≤ δ := by
    have heq : B_t - balancedCoreOp m A = Matrix.fromBlocks Δ 0 0 (-((t / (1 - t)) • H)) := by
      ext s u; cases s <;> cases u <;> simp [B_t, balancedOp, balancedCoreOp]
    rw [heq]
    refine fromBlocks_diag_l2_opNorm_le hδ_pos.le hδ ?_
    rw [norm_neg, hratio, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hhbar_pos.le)]
    calc (δ / hbar) * ‖H‖ ≤ (δ / hbar) * hbar :=
          mul_le_mul_of_nonneg_left hH_le (div_nonneg hδ_pos.le hhbar_pos.le)
      _ = δ := div_mul_cancel₀ δ hhbar_pos.ne'
  have hDt_norm : ‖D_t‖ = Real.sqrt ((m : ℝ) * (1 + hbar / δ)) := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), l2_opNorm_transpose,
      l2_opNorm_eq_one_of_isometry hJt_iso, mul_one]
    congr 1
    dsimp only [t]
    field_simp [hδ_pos.ne', hden_pos.ne']
  have hDt_le : ‖D_t‖ ≤ Real.sqrt (2 * (m : ℝ)) := by
    rw [hDt_norm]
    refine Real.sqrt_le_sqrt ?_
    have hrat : hbar / δ ≤ 1 := (div_le_one hδ_pos).mpr hhbar_le
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  exact ⟨ht_pos, ht_lt1, hBt_herm, hJt_iso, hCompress, hRecovery, hPert, hDt_norm, hDt_le⟩

end ObliqueAndWeighted

end PlatosCave
