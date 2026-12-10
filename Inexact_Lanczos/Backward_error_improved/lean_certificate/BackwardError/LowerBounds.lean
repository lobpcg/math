module

public import BackwardError.CoreFramework
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Section 4: Model-Independent Lower Bounds on `α` (Theorems 4.1, 4.2, Remark 4.3, eqs. (4.1)–(4.2))

This module formalizes Section 4 of *Two-Sided Bounds on Minimal Lifted Backward Errors and
Bright–Dark Geometry of Lanczos Ghost Clusters* in full generality covering BOTH scalar Lanczos
(`M_k = k, M = k + 1`) and variable-block Lanczos (`M_k ≤ M`, Theorem 6.1(ii) eqs. (6.1)–(6.2)):

- **Spectral distance and core-operator bounds:** `specDist`, `muOut`, `rOut`, `muGap`, `rGap`,
  Rayleigh bracket `(λ_1 - α) ‖ψ‖² ≤ ⟪ψ, A ψ⟫ ≤ (λ_s + α) ‖ψ‖²`, outer radius bound
  `‖(A - μ_out I) ψ‖ ≤ (R_out + α) ‖ψ‖`, and gap lower bound `‖(A - μ I) ψ‖ ≥ (dist(μ, spec A) - α) ‖ψ‖`.
- **Theorem 4.1 (`thm:necessary-alpha`, eq. (4.1)) & Theorem 6.1(ii) (eq. (6.1)):**
  `theorem_necessary_alpha` proves `α ≥ max(‖F‖ / ‖D‖, α_sv)` and `α_sv ≥ α_Ritz ≥ 0`,
  together with the gap sharpening `R_i - √((R_i - δ)² + ζ²) ≥ δ - ζ` (and `≥ δ - ζ² / (2 (R_i - δ))`
  for `δ < R_i`) and the 1-Lipschitz property of `μ ↦ σ_min(T_under - μ I_under)`.
- **Spectral polynomial operator norm bound on real Hilbert spaces:**
  `selfAdj_poly_opNorm_le` proves `‖Polynomial.aeval T p‖ ≤ M` for ANY self-adjoint bounded
  operator `T` on a real Hilbert space whose resolvent exists outside `S` and any `p ∈ ℝ[X]`
  bounded by `M` on `S` (using real linear/irreducible-quadratic factorization over `ℂ` and
  the approximate-eigenvalue argument for `Q² - ‖Q‖² I`).
- **Theorem 4.2 (`thm:minpoly-lb`, eq. (4.2)) & Theorem 6.1(ii) (eq. (6.2)):**
  `theorem_minpoly_lb_general` proves `‖Polynomial.aeval Z (minPoly sd) * V₀‖ ≤ minPolyBandBound sd α`
  and `0 < ‖Polynomial.aeval Z (minPoly sd) * V₀‖ → 0 < α` for any agreeing `Z` and prefix-supported
  orthonormal `V₀`; its scalar specialization `theorem_minpoly_lb` derives the positive numerator
  floor `β_1 ⋯ β_s > 0` under nonbreakdown (`β_j > 0` for `j < s`), and `theorem_block_minpoly_lb`
  (in `BlockLanczos.lean`) derives block numerator positivity under right-invertibility of `B_1, …, B_s`.
- **Remark 4.3 (`rem:greenbaum-cluster`):**
  `remark_greenbaum_cluster` proves the conditional cluster-alignment bound
  `‖(I - Π_i) x‖ ≤ ‖D‖ ζ / (γ_i(θ) - α)` and the forced lower bound on `‖D‖`;
  `remark_greenbaum_cluster_block_commuting` derives the off-band residual lower bound directly for
  the core eigenprojection `E_i^{(0)}` whenever `B` commutes with `E_i^{(0)}` and `α < γ_i`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators Polynomial
open Matrix ContinuousLinearMap

namespace BackwardError

noncomputable section

section SpectralGeometry

variable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}

/-- Minimum distinct eigenvalue `λ_1` (assuming `StrictMono sd.lam`). -/
def lamMin (sd : SpectralData A) : ℝ := sd.lam ⟨0, sd.hs⟩

/-- Maximum distinct eigenvalue `λ_s` (assuming `StrictMono sd.lam`). -/
def lamMax (sd : SpectralData A) : ℝ := sd.lam ⟨sd.s - 1, Nat.sub_lt sd.hs Nat.zero_lt_one⟩

/-- Outer midpoint `μ_out = ½ (λ_1 + λ_s)`. -/
def muOut (sd : SpectralData A) : ℝ := (lamMin sd + lamMax sd) / 2

/-- Outer half-width `R_out = ½ (λ_s - λ_1)`. -/
def rOut (sd : SpectralData A) : ℝ := (lamMax sd - lamMin sd) / 2

/-- Gap midpoint `μ_i = ½ (λ_i + λ_{i+1})` for `0 ≤ i < s - 1`. -/
def muGap (sd : SpectralData A) (i : Fin (sd.s - 1)) : ℝ :=
  (sd.lam ⟨i.1, by omega⟩ + sd.lam ⟨i.1 + 1, by omega⟩) / 2

/-- Gap half-width `R_i = ½ (λ_{i+1} - λ_i)` for `0 ≤ i < s - 1`. -/
def rGap (sd : SpectralData A) (i : Fin (sd.s - 1)) : ℝ :=
  (sd.lam ⟨i.1 + 1, by omega⟩ - sd.lam ⟨i.1, by omega⟩) / 2

/-- Distance `dist(μ, spec A) = min_{i} |μ - λ_i|`. -/
def specDist (sd : SpectralData A) (μ : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, sd.hs⟩, Finset.mem_univ _⟩ (fun i : Fin sd.s => |μ - sd.lam i|)

lemma specDist_le (sd : SpectralData A) (μ : ℝ) (i : Fin sd.s) :
    specDist sd μ ≤ |μ - sd.lam i| :=
  Finset.inf'_le (f := fun j : Fin sd.s => |μ - sd.lam j|) (Finset.mem_univ i)

lemma exists_specDist_eq (sd : SpectralData A) (μ : ℝ) :
    ∃ i : Fin sd.s, specDist sd μ = |μ - sd.lam i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin sd.s)))
    ⟨⟨0, sd.hs⟩, Finset.mem_univ _⟩ (fun j => |μ - sd.lam j|)
  exact ⟨i, hi⟩

lemma specDist_nonneg (sd : SpectralData A) (μ : ℝ) : 0 ≤ specDist sd μ := by
  obtain ⟨i, hi⟩ := exists_specDist_eq sd μ
  rw [hi]; exact abs_nonneg _

lemma lamMin_le (sd : SpectralData A) (hsorted : StrictMono sd.lam) (i : Fin sd.s) :
    lamMin sd ≤ sd.lam i :=
  hsorted.monotone (Nat.zero_le i.1)

lemma le_lamMax (sd : SpectralData A) (hsorted : StrictMono sd.lam) (i : Fin sd.s) :
    sd.lam i ≤ lamMax sd := by
  refine hsorted.monotone ?_
  change i.1 ≤ sd.s - 1; omega

lemma rOut_nonneg (sd : SpectralData A) (hsorted : StrictMono sd.lam) : 0 ≤ rOut sd := by
  dsimp only [rOut]
  have := lamMin_le sd hsorted ⟨sd.s - 1, Nat.sub_lt sd.hs Nat.zero_lt_one⟩
  change lamMin sd ≤ lamMax sd at this
  linarith

lemma rGap_pos (sd : SpectralData A) (hsorted : StrictMono sd.lam) (i : Fin (sd.s - 1)) :
    0 < rGap sd i := by
  dsimp only [rGap]
  have hlt : sd.lam ⟨i.1, by omega⟩ < sd.lam ⟨i.1 + 1, by omega⟩ :=
    hsorted (show (⟨i.1, by omega⟩ : Fin sd.s) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  linarith

lemma specDist_muGap (sd : SpectralData A) (hsorted : StrictMono sd.lam) (i : Fin (sd.s - 1)) :
    specDist sd (muGap sd i) = rGap sd i := by
  apply le_antisymm
  · have h := specDist_le sd (muGap sd i) ⟨i.1, by omega⟩
    have hpos := rGap_pos sd hsorted i
    have heq : muGap sd i - sd.lam ⟨i.1, by omega⟩ = rGap sd i := by
      dsimp only [muGap, rGap]; ring
    rw [heq, abs_of_pos hpos] at h; exact h
  · obtain ⟨j, hj⟩ := exists_specDist_eq sd (muGap sd i)
    rw [hj]
    by_cases hle : j.1 ≤ i.1
    · have hjle : sd.lam j ≤ sd.lam ⟨i.1, by omega⟩ := hsorted.monotone hle
      have hpos := rGap_pos sd hsorted i
      have hdiff : rGap sd i ≤ muGap sd i - sd.lam j := by
        dsimp only [muGap, rGap]; linarith
      exact hdiff.trans (le_abs_self _)
    · have hge : i.1 + 1 ≤ j.1 := by omega
      have hjge : sd.lam ⟨i.1 + 1, by omega⟩ ≤ sd.lam j := hsorted.monotone hge
      have hdiff : rGap sd i ≤ sd.lam j - muGap sd i := by
        dsimp only [muGap, rGap]; linarith
      rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)

/-- Orthogonal decomposition of `‖ψ‖²` and `⟪ψ, sheetMap A ψ⟫` across core eigenspaces `E_i^{(0)}`. -/
lemma sheetMap_spectral_decomp (sd : SpectralData A) (ψ : SheetSpace N) :
    ‖ψ‖ ^ 2 = ∑ i : Fin sd.s, ‖sheetMap (sd.proj i) ψ‖ ^ 2 ∧
    ⟪ψ, sheetMap A ψ⟫_ℝ = ∑ i : Fin sd.s, sd.lam i * ‖sheetMap (sd.proj i) ψ‖ ^ 2 ∧
    ∀ μ : ℝ, ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ^ 2 =
      ∑ i : Fin sd.s, (sd.lam i - μ) ^ 2 * ‖sheetMap (sd.proj i) ψ‖ ^ 2 := by
  have hE_sum : ∑ i : Fin sd.s, sheetMap (sd.proj i) = 1 := by
    rw [← sheetMap_sum, sd.hproj_sum, sheetMap_one]
  have hE_sa : ∀ i (x y : SheetSpace N),
      ⟪sheetMap (sd.proj i) x, y⟫_ℝ = ⟪x, sheetMap (sd.proj i) y⟫_ℝ := fun i x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, sheetMap_adjoint, sd.hproj_symm i]
  have hE_orth : ∀ i j : Fin sd.s, i ≠ j →
      ⟪sheetMap (sd.proj i) ψ, sheetMap (sd.proj j) ψ⟫_ℝ = 0 := fun i j hij => by
    rw [hE_sa, ← ContinuousLinearMap.comp_apply, sheetMap_comp, sd.hproj_orth i j hij,
      sheetMap_zero, zero_apply, inner_zero_right]
  have hE_idem : ∀ i : Fin sd.s,
      sheetMap (sd.proj i) (sheetMap (sd.proj i) ψ) = sheetMap (sd.proj i) ψ := fun i => by
    rw [← ContinuousLinearMap.comp_apply, sheetMap_comp, sd.hproj_idem i]
  have hpyth_general : ∀ c : Fin sd.s → ℝ,
      ‖(∑ i : Fin sd.s, c i • sheetMap (sd.proj i)) ψ‖ ^ 2 =
        ∑ i : Fin sd.s, (c i) ^ 2 * ‖sheetMap (sd.proj i) ψ‖ ^ 2 := by
    intro c
    rw [← real_inner_self_eq_norm_sq, sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · simp only [smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    · intro j _ hji
      simp only [smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hE_orth i j hji.symm, mul_zero]
    · simp
  have hnorm : ‖ψ‖ ^ 2 = ∑ i : Fin sd.s, ‖sheetMap (sd.proj i) ψ‖ ^ 2 := by
    have h := hpyth_general (fun _ => 1)
    simp only [one_smul, one_pow, one_mul, hE_sum, one_apply_eq_self] at h
    exact h
  have hA_eq : sheetMap A = ∑ i : Fin sd.s, sd.lam i • sheetMap (sd.proj i) := by
    conv_lhs => rw [sd.hA_eq]
    rw [sheetMap_sum]
    refine Finset.sum_congr rfl fun i _ => sheetMap_smul _ _
  have hray : ⟪ψ, sheetMap A ψ⟫_ℝ = ∑ i : Fin sd.s, sd.lam i * ‖sheetMap (sd.proj i) ψ‖ ^ 2 := by
    rw [hA_eq, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, inner_smul_right]
    congr 1
    calc ⟪ψ, sheetMap (sd.proj i) ψ⟫_ℝ
        = ⟪ψ, sheetMap (sd.proj i) (sheetMap (sd.proj i) ψ)⟫_ℝ := by rw [hE_idem i]
      _ = ⟪sheetMap (sd.proj i) ψ, sheetMap (sd.proj i) ψ⟫_ℝ := (hE_sa i _ _).symm
      _ = ‖sheetMap (sd.proj i) ψ‖ ^ 2 := real_inner_self_eq_norm_sq _
  refine ⟨hnorm, hray, fun μ => ?_⟩
  have hsub_eq : sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) =
      ∑ i : Fin sd.s, (sd.lam i - μ) • sheetMap (sd.proj i) := by
    rw [hA_eq, ← hE_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 x; simp [sub_smul]
  rw [hsub_eq]
  exact hpyth_general (fun i => sd.lam i - μ)

/-- Spectral-gap lower bound on `R.op - μ I`: `(dist(μ, spec A) - α) ‖ψ‖ ≤ ‖(R.op - μ I) ψ‖`. -/
lemma op_sub_smul_norm_ge {M_k M : ℕ} {hM : M_k ≤ M} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) (μ : ℝ) (ψ : SheetSpace N) :
    (specDist sd μ - α) * ‖ψ‖ ≤ ‖(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ := by
  obtain ⟨hnorm, _, hsub⟩ := sheetMap_spectral_decomp sd ψ
  have hA_lb : specDist sd μ * ‖ψ‖ ≤ ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ := by
    have hsq : (specDist sd μ * ‖ψ‖) ^ 2 ≤
        ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ^ 2 := by
      rw [mul_pow, hnorm, Finset.mul_sum, hsub μ]
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : specDist sd μ ≤ |sd.lam i - μ| := by rw [abs_sub_comm]; exact specDist_le sd μ i
      have hdsq : (specDist sd μ) ^ 2 ≤ (sd.lam i - μ) ^ 2 := by
        rw [← sq_abs (sd.lam i - μ)]
        exact pow_le_pow_left₀ (specDist_nonneg sd μ) hd 2
      exact mul_le_mul_of_nonneg_right hdsq (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsplit : (sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ =
      (R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ - (α • R.B) ψ := by
    change sheetMap A ψ - μ • ψ = (sheetMap A ψ + α • R.B ψ - μ • ψ) - α • R.B ψ
    abel
  have htri : ‖(sheetMap A - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ≤
      ‖(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ + ‖(α • R.B) ψ‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  have hB : ‖(α • R.B) ψ‖ ≤ α * ‖ψ‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
    exact mul_le_mul_of_nonneg_left
      ((R.B.le_opNorm ψ).trans (by nlinarith [R.hB_norm, norm_nonneg ψ])) R.hα
  linarith

/-- Outer-radius upper bound on `R.op - μ_out I`: `‖(R.op - μ_out I) ψ‖ ≤ (R_out + α) ‖ψ‖`. -/
lemma op_sub_muOut_norm_le {M_k M : ℕ} {hM : M_k ≤ M} {sd : SpectralData A}
    (hsorted : StrictMono sd.lam)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) (ψ : SheetSpace N) :
    ‖(R.op - muOut sd • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ≤ (rOut sd + α) * ‖ψ‖ := by
  obtain ⟨hnorm, _, hsub⟩ := sheetMap_spectral_decomp sd ψ
  have hA_ub : ‖(sheetMap A - muOut sd • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ≤ rOut sd * ‖ψ‖ := by
    have hsq : ‖(sheetMap A - muOut sd • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖ ^ 2 ≤
        (rOut sd * ‖ψ‖) ^ 2 := by
      rw [mul_pow, hnorm, Finset.mul_sum, hsub (muOut sd)]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlo := lamMin_le sd hsorted i
      have hhi := le_lamMax sd hsorted i
      have habs : |sd.lam i - muOut sd| ≤ rOut sd := by
        rw [abs_le]; dsimp only [muOut, rOut]; constructor <;> linarith
      have hdsq : (sd.lam i - muOut sd) ^ 2 ≤ (rOut sd) ^ 2 := by
        rw [← sq_abs (sd.lam i - muOut sd)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hdsq (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (rOut_nonneg sd hsorted) (norm_nonneg ψ))
  have hsplit : (R.op - muOut sd • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ =
      (sheetMap A - muOut sd • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ + (α • R.B) ψ := by
    change sheetMap A ψ + α • R.B ψ - muOut sd • ψ = (sheetMap A ψ - muOut sd • ψ) + α • R.B ψ
    abel
  have hB : ‖(α • R.B) ψ‖ ≤ α * ‖ψ‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg R.hα]
    exact mul_le_mul_of_nonneg_left
      ((R.B.le_opNorm ψ).trans (by nlinarith [R.hB_norm, norm_nonneg ψ])) R.hα
  rw [hsplit]
  calc ‖(sheetMap A - muOut sd • 1) ψ + (α • R.B) ψ‖
      ≤ ‖(sheetMap A - muOut sd • 1) ψ‖ + ‖(α • R.B) ψ‖ := norm_add_le _ _
    _ ≤ rOut sd * ‖ψ‖ + α * ‖ψ‖ := add_le_add hA_ub hB
    _ = (rOut sd + α) * ‖ψ‖ := by ring

/-- Rayleigh-quotient bracket on `R.op`: `(λ_1 - α) ‖ψ‖² ≤ ⟪ψ, R.op ψ⟫ ≤ (λ_s + α) ‖ψ‖²`. -/
lemma op_rayleigh_bounds {M_k M : ℕ} {hM : M_k ≤ M} {sd : SpectralData A}
    (hsorted : StrictMono sd.lam)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) (ψ : SheetSpace N) :
    (lamMin sd - α) * ‖ψ‖ ^ 2 ≤ ⟪ψ, R.op ψ⟫_ℝ ∧
    ⟪ψ, R.op ψ⟫_ℝ ≤ (lamMax sd + α) * ‖ψ‖ ^ 2 := by
  obtain ⟨hnorm, hray, _⟩ := sheetMap_spectral_decomp sd ψ
  have hA_lo : lamMin sd * ‖ψ‖ ^ 2 ≤ ⟪ψ, sheetMap A ψ⟫_ℝ := by
    rw [hnorm, Finset.mul_sum, hray]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lamMin_le sd hsorted i) (sq_nonneg _)
  have hA_hi : ⟪ψ, sheetMap A ψ⟫_ℝ ≤ lamMax sd * ‖ψ‖ ^ 2 := by
    rw [hnorm, Finset.mul_sum, hray]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_lamMax sd hsorted i) (sq_nonneg _)
  have hB : |⟪ψ, (α • R.B) ψ⟫_ℝ| ≤ α * ‖ψ‖ ^ 2 := by
    rw [smul_apply, inner_smul_right, abs_mul, abs_of_nonneg R.hα]
    have h1 : |⟪ψ, R.B ψ⟫_ℝ| ≤ ‖ψ‖ ^ 2 := by
      calc |⟪ψ, R.B ψ⟫_ℝ| ≤ ‖ψ‖ * ‖R.B ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖R.B‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (R.B.le_opNorm ψ) (norm_nonneg _)
        _ ≤ ‖ψ‖ * (1 * ‖ψ‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right R.hB_norm (norm_nonneg _)) (norm_nonneg _)
        _ = ‖ψ‖ ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left h1 R.hα
  have hsplit : ⟪ψ, R.op ψ⟫_ℝ = ⟪ψ, sheetMap A ψ⟫_ℝ + ⟪ψ, (α • R.B) ψ⟫_ℝ := by
    change ⟪ψ, sheetMap A ψ + (α • R.B) ψ⟫_ℝ = _
    rw [inner_add_right]
  rw [hsplit]
  constructor <;> linarith [(abs_le.mp hB).1, (abs_le.mp hB).2]

end SpectralGeometry

section TheoremNecessaryAlpha

/-- Minimum singular value `σ_min(X)` of an `M × M_k` matrix (`0 < M_k`). -/
def minSingVal {M M_k : ℕ} (hMk : 0 < M_k) (X : Matrix (Fin M) (Fin M_k) ℝ) : ℝ :=
  singVal X ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩

lemma minSingVal_nonneg {M M_k : ℕ} (hMk : 0 < M_k) (X : Matrix (Fin M) (Fin M_k) ℝ) :
    0 ≤ minSingVal hMk X := singVal_nonneg X _

lemma minSingVal_le_norm_mulVec {M M_k : ℕ} (hMk : 0 < M_k)
    (X : Matrix (Fin M) (Fin M_k) ℝ) {w : Fin M_k → ℝ} (hw : w ⬝ᵥ w = 1) :
    minSingVal hMk X ≤ ‖matCLM X (WithLp.toLp 2 w)‖ := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X
  set idx : Fin (Fintype.card (Fin M_k)) := ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩
  have hsq : (minSingVal hMk X) ^ 2 ≤ ‖matCLM X (WithLp.toLp 2 w)‖ ^ 2 := by
    rw [minSingVal, singVal_sq, matCLM_apply, norm_toLp_sq, dotProduct_mulVec_self,
      ← conjTranspose_eq_transpose_real]
    have hbot := dotProduct_mulVec_eigBasis₀ hPSD.1 (WithLp.toLp 2 w)
    have hpars := dotProduct_self_eigBasis₀ hPSD.1 (WithLp.toLp 2 w)
    change hPSD.1.eigenvalues₀ idx ≤ (WithLp.toLp 2 w).ofLp ⬝ᵥ ((Xᴴ * X) *ᵥ (WithLp.toLp 2 w).ofLp)
    rw [hbot]
    have hsum1 : ∑ j : Fin (Fintype.card (Fin M_k)),
        (⟪eigBasis₀ hPSD.1 j, WithLp.toLp 2 w⟫_ℝ) ^ 2 = 1 := by
      rw [← hpars]; exact hw
    calc hPSD.1.eigenvalues₀ idx
        = hPSD.1.eigenvalues₀ idx * 1 := (mul_one _).symm
      _ = ∑ j, hPSD.1.eigenvalues₀ idx * (⟪eigBasis₀ hPSD.1 j, WithLp.toLp 2 w⟫_ℝ) ^ 2 := by
            rw [← Finset.mul_sum, hsum1]
      _ ≤ ∑ j, hPSD.1.eigenvalues₀ j * (⟪eigBasis₀ hPSD.1 j, WithLp.toLp 2 w⟫_ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine hPSD.1.eigenvalues₀_antitone ?_
            change j.1 ≤ M_k - 1
            have hj : j.1 < M_k := by simpa only [Fintype.card_fin] using j.2
            omega
  exact le_of_sq_le_sq hsq (norm_nonneg _)

lemma exists_unit_norm_mulVec_eq_minSingVal {M M_k : ℕ} (hMk : 0 < M_k)
    (X : Matrix (Fin M) (Fin M_k) ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin M_k), ‖w‖ = 1 ∧ ‖matCLM X w‖ = minSingVal hMk X := by
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self X
  set idx : Fin (Fintype.card (Fin M_k)) := ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩
  refine ⟨eigBasis₀ hPSD.1 idx, (eigBasis₀ hPSD.1).orthonormal.1 idx, ?_⟩
  have hsq : ‖matCLM X (eigBasis₀ hPSD.1 idx)‖ ^ 2 = (minSingVal hMk X) ^ 2 := by
    rw [minSingVal, singVal_sq, matCLM_apply, norm_toLp_sq, dotProduct_mulVec_self,
      ← conjTranspose_eq_transpose_real, mulVec_eigBasis₀, dotProduct_smul, smul_eq_mul,
      ← norm_sq_eq_dotProduct, (eigBasis₀ hPSD.1).orthonormal.1 idx, one_pow, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (minSingVal_nonneg hMk X)).mp hsq

/-- `μ ↦ σ_min(T_under - μ I_under)` is `1`-Lipschitz (Section 4, p. 7). -/
lemma minSingVal_shift_lipschitz {M M_k : ℕ} (hMk : 0 < M_k) (hM : M_k ≤ M)
    (T_under : Matrix (Fin M) (Fin M_k) ℝ) (μ₁ μ₂ : ℝ) :
    |minSingVal hMk (T_under - μ₁ • prefixIncl hM) -
      minSingVal hMk (T_under - μ₂ • prefixIncl hM)| ≤ |μ₁ - μ₂| := by
  have heq : T_under - μ₁ • prefixIncl hM =
      (T_under - μ₂ • prefixIncl hM) + (μ₂ - μ₁) • prefixIncl hM := by
    rw [sub_smul]; abel
  rw [heq]
  have hw := weyl_sorted_singVal (T_under - μ₂ • prefixIncl hM) ((μ₂ - μ₁) • prefixIncl hM)
    ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩
  have hnorm : ‖(μ₂ - μ₁) • prefixIncl hM‖ ≤ |μ₁ - μ₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hI : ‖prefixIncl hM‖ ≤ 1 := l2_opNorm_le_one_of_isometry (prefixIncl_transpose_mul hM)
    nlinarith [abs_nonneg (μ₁ - μ₂)]
  exact hw.trans hnorm

/-- The observation-independent Krylov singular-value lower bound `α_sv` (eq. (4.1) & eq. (6.1)),
defined identically for scalar (`M_k = k, M = k + 1`) and variable-block (`M_k ≤ M`) runs. -/
def alphaSV {N M_k M : ℕ} (hMk : 0 < M_k) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian) : ℝ :=
  let gapMax : ℝ :=
    if hs : 1 < sd.s then
      Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hs⟩, Finset.mem_univ _⟩
        (fun i : Fin (sd.s - 1) => rGap sd i - minSingVal hMk (T_under - muGap sd i • prefixIncl hM))
    else 0
  max 0 (max (hTk.eigenvalues₀ ⟨0, by simpa using hMk⟩ - lamMax sd)
    (max (lamMin sd - hTk.eigenvalues₀ ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩)
      (max (‖T_under - muOut sd • prefixIncl hM‖ - rOut sd) gapMax)))

lemma alphaSV_nonneg {N M_k M : ℕ} (hMk : 0 < M_k) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian) :
    0 ≤ alphaSV hMk hM sd hTk := le_max_left _ _

/-- **Theorem 4.1 (`thm:necessary-alpha`, eq. (4.1)) & Theorem 6.1(ii) (eq. (6.1))**:
For ANY lifted self-adjoint backward-error realization `R` of norm `α ≥ 0` (single-vector OR
variable-block) with `0 < M_k ≤ M`, distinct ordered eigenvalues `StrictMono sd.lam`, and
symmetric leading block `T_k = I_underᵀ T_under`:
1. **Residual floor:** `‖F‖ ≤ α ‖R.D‖` (hence `‖F‖ / ‖R.D‖ ≤ α` whenever `‖R.D‖ > 0`),
2. **Krylov singular-value floor:** `alphaSV hMk hM sd hTk ≤ α`,
3. **Universal Ritz domination (`α_sv ≥ α_Ritz ≥ 0`):** for ANY prefix `M_j ≤ M_k` and ANY
   unit Ritz pair `(θ, y)` of `T_j` with residual norm `ζ = ‖(T_under - θ I_under) pad(y)‖`,
   `specDist sd θ - ζ ≤ alphaSV hMk hM sd hTk`, and on any spectral gap `θ ∈ [λ_i, λ_{i+1}]`
   (`δ = specDist sd θ ≤ R_i`), `σ_min(T_under - μ_i I_under) ≤ √((R_i - δ)² + ζ²)` and
   `δ - ζ ≤ R_i - √((R_i - δ)² + ζ²) ≤ alphaSV hMk hM sd hTk`! -/
theorem theorem_necessary_alpha {N M_k M : ℕ} (hMk : 0 < M_k) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hsorted : StrictMono sd.lam)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α) :
    let F := A * (Q * prefixIncl hM) - Q * T_under
    ‖F‖ ≤ α * ‖R.D‖ ∧
    alphaSV hMk hM sd hTk ≤ α ∧
    (∀ (M_j : ℕ) (hMj : M_j ≤ M_k) (θ : ℝ) (y : Fin M_j → ℝ),
      y ⬝ᵥ y = 1 →
      ((prefixIncl (hMj.trans hM))ᵀ * T_under * prefixIncl hMj) *ᵥ y = θ • y →
      let y_pad : Fin M_k → ℝ := prefixIncl hMj *ᵥ y
      let ζ : ℝ := ‖matCLM (T_under - θ • prefixIncl hM) (WithLp.toLp 2 y_pad)‖
      specDist sd θ - ζ ≤ alphaSV hMk hM sd hTk) := by
  intro F
  -- 1. Residual floor `‖F‖ ≤ α ‖R.D‖`
  have hres : ‖F‖ ≤ α * ‖R.D‖ := by
    have hF_eq := (lemma_core_identities R).2.1
    rw [← matCLM_norm F, hF_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg R.hα]
    have hcomp : ‖R.D.comp (R.B.comp R.Φ_k)‖ ≤ ‖R.D‖ := by
      calc ‖R.D.comp (R.B.comp R.Φ_k)‖
          ≤ ‖R.D‖ * ‖R.B.comp R.Φ_k‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖R.D‖ * (‖R.B‖ * ‖R.Φ_k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖R.D‖ * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul R.hB_norm
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                rw [one_mul, R.Φ_k_norm]) (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = ‖R.D‖ := by ring
    exact mul_le_mul_of_nonneg_left hcomp R.hα
  -- Helper: `Φ_k* R.op Φ_k = matCLM T_k`
  have hTk_ray : ∀ w : EuclideanSpace ℝ (Fin M_k),
      ⟪R.Φ_k w, R.op (R.Φ_k w)⟫_ℝ = w.ofLp ⬝ᵥ (((prefixIncl hM)ᵀ * T_under) *ᵥ w.ofLp) := by
    intro w
    have h1 : R.op (R.Φ_k w) = R.Φ_plus (matCLM T_under w) := congrArg (fun f => f w) R.hrec
    rw [h1]
    change ⟪R.Φ_plus (matCLM (prefixIncl hM) w), R.Φ_plus (matCLM T_under w)⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      R.hΦ_iso, one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      ← ContinuousLinearMap.comp_apply, matCLM_comp, matCLM_apply, PiLp.inner_apply]
    change ∑ i, (((prefixIncl hM)ᵀ * T_under) *ᵥ w.ofLp) i * w.ofLp i = _
    rw [← dotProduct, dotProduct_comm]
  -- Helper: `‖(R.op - μ I) (R.Φ_k w)‖ = ‖matCLM (T_under - μ I_under) w‖`
  have hshift_norm : ∀ (μ : ℝ) (w : EuclideanSpace ℝ (Fin M_k)),
      ‖(R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (R.Φ_k w)‖ =
        ‖matCLM (T_under - μ • prefixIncl hM) w‖ := by
    intro μ w
    have h1 : (R.op - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (R.Φ_k w) =
        R.Φ_plus (matCLM (T_under - μ • prefixIncl hM) w) := by
      have hrec : R.op (R.Φ_k w) = R.Φ_plus (matCLM T_under w) := congrArg (fun f => f w) R.hrec
      change R.op (R.Φ_k w) - μ • R.Φ_k w = _
      rw [hrec, matCLM_sub, matCLM_smul, sub_apply, smul_apply, map_sub, map_smul]; rfl
    rw [h1, R.Φ_plus_norm]
  -- 2. Prove `alphaSV ≤ α`
  have hα_sv : alphaSV hMk hM sd hTk ≤ α := by
    unfold alphaSV
    refine max_le R.hα (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · -- `λ_max(T_k) - λ_s ≤ α`
      set v := eigBasis₀ hTk ⟨0, by simpa using hMk⟩
      have hv1 : ‖v‖ = 1 := (eigBasis₀ hTk).orthonormal.1 _
      have hray := (op_rayleigh_bounds hsorted R (R.Φ_k v)).2
      rw [R.Φ_k_norm, hv1, one_pow, mul_one, hTk_ray v, mulVec_eigBasis₀, dotProduct_smul,
        smul_eq_mul, ← norm_sq_eq_dotProduct, hv1, one_pow, mul_one] at hray
      linarith
    · -- `λ_1 - λ_min(T_k) ≤ α`
      set v := eigBasis₀ hTk ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩
      have hv1 : ‖v‖ = 1 := (eigBasis₀ hTk).orthonormal.1 _
      have hray := (op_rayleigh_bounds hsorted R (R.Φ_k v)).1
      rw [R.Φ_k_norm, hv1, one_pow, mul_one, hTk_ray v, mulVec_eigBasis₀, dotProduct_smul,
        smul_eq_mul, ← norm_sq_eq_dotProduct, hv1, one_pow, mul_one] at hray
      linarith
    · -- `‖T_under - μ_out I_under‖ - R_out ≤ α`
      have hle : ‖T_under - muOut sd • prefixIncl hM‖ ≤ rOut sd + α := by
        rw [← matCLM_norm]
        refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (rOut_nonneg sd hsorted) R.hα) fun w => ?_
        rw [← hshift_norm (muOut sd) w]
        exact (op_sub_muOut_norm_le hsorted R (R.Φ_k w)).trans_eq (by rw [R.Φ_k_norm])
      linarith
    · -- Gap maximum `≤ α`
      split_ifs with hs
      · refine Finset.sup'_le _ _ fun i _ => ?_
        obtain ⟨w, hw1, hwnorm⟩ := exists_unit_norm_mulVec_eq_minSingVal hMk
          (T_under - muGap sd i • prefixIncl hM)
        have hlb := op_sub_smul_norm_ge R (muGap sd i) (R.Φ_k w)
        rw [specDist_muGap sd hsorted i, R.Φ_k_norm, hw1, mul_one, hshift_norm, hwnorm] at hlb
        linarith
      · exact R.hα
  -- 3. Universal Ritz domination `specDist sd θ - ζ ≤ alphaSV`
  refine ⟨hres, hα_sv, fun M_j hMj θ y hy1 hritz => ?_⟩
  set y_pad : Fin M_k → ℝ := prefixIncl hMj *ᵥ y
  set ζ : ℝ := ‖matCLM (T_under - θ • prefixIncl hM) (WithLp.toLp 2 y_pad)‖
  have hζ_nn : 0 ≤ ζ := norm_nonneg _
  have hypad_unit : y_pad ⬝ᵥ y_pad = 1 := by
    dsimp only [y_pad]
    rw [dotProduct_mulVec_self, prefixIncl_transpose_mul hMj, Matrix.one_mulVec, hy1]
  have hypad_ray : y_pad ⬝ᵥ (((prefixIncl hM)ᵀ * T_under) *ᵥ y_pad) = θ := by
    have hcomp : prefixIncl hM * prefixIncl hMj = prefixIncl (hMj.trans hM) := by
      ext i j; simp [Matrix.mul_apply, prefixIncl]
      rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hMj⟩]
      · simp
      · intro r _ hr
        have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
        simp [this]
      · simp
    dsimp only [y_pad]
    rw [mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (prefixIncl hMj)ᵀ (prefixIncl hM)ᵀ, ← Matrix.transpose_mul, hcomp,
      hritz, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  -- Case split on whether `θ > λ_s`, `θ < λ_1`, or `θ ∈ [λ_1, λ_s]`
  by_cases hhi : lamMax sd < θ
  · have hdist : specDist sd θ ≤ θ - lamMax sd := by
      have := specDist_le sd θ ⟨sd.s - 1, Nat.sub_lt sd.hs Nat.zero_lt_one⟩
      rwa [show sd.lam ⟨sd.s - 1, _⟩ = lamMax sd from rfl, abs_of_pos (by linarith)] at this
    have hθ_le : θ ≤ hTk.eigenvalues₀ ⟨0, by simpa using hMk⟩ := by
      rw [← hypad_ray]
      have hbot := dotProduct_mulVec_eigBasis₀ hTk (WithLp.toLp 2 y_pad)
      have hpars := dotProduct_self_eigBasis₀ hTk (WithLp.toLp 2 y_pad)
      change (WithLp.toLp 2 y_pad).ofLp ⬝ᵥ (((prefixIncl hM)ᵀ * T_under) *ᵥ (WithLp.toLp 2 y_pad).ofLp) ≤ _
      rw [hbot]
      have hsum1 : ∑ p, (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2 = 1 := by
        rw [← hpars]; exact hypad_unit
      calc ∑ p, hTk.eigenvalues₀ p * (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2
          ≤ ∑ p, hTk.eigenvalues₀ ⟨0, by simpa using hMk⟩ *
              (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
              (hTk.eigenvalues₀_antitone (Nat.zero_le p.1)) (sq_nonneg _)
        _ = hTk.eigenvalues₀ ⟨0, by simpa using hMk⟩ := by rw [← Finset.mul_sum, hsum1, mul_one]
    have hterm : hTk.eigenvalues₀ ⟨0, by simpa using hMk⟩ - lamMax sd ≤ alphaSV hMk hM sd hTk :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · by_cases hlo : θ < lamMin sd
    · have hdist : specDist sd θ ≤ lamMin sd - θ := by
        have := specDist_le sd θ ⟨0, sd.hs⟩
        rwa [show sd.lam ⟨0, sd.hs⟩ = lamMin sd from rfl, abs_sub_comm,
          abs_of_pos (by linarith)] at this
      have hθ_ge : hTk.eigenvalues₀ ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩ ≤ θ := by
        rw [← hypad_ray]
        have hbot := dotProduct_mulVec_eigBasis₀ hTk (WithLp.toLp 2 y_pad)
        have hpars := dotProduct_self_eigBasis₀ hTk (WithLp.toLp 2 y_pad)
        change _ ≤ (WithLp.toLp 2 y_pad).ofLp ⬝ᵥ (((prefixIncl hM)ᵀ * T_under) *ᵥ (WithLp.toLp 2 y_pad).ofLp)
        rw [hbot]
        have hsum1 : ∑ p, (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2 = 1 := by
          rw [← hpars]; exact hypad_unit
        calc hTk.eigenvalues₀ ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩
            = ∑ p, hTk.eigenvalues₀ ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩ *
                (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2 := by
              rw [← Finset.mul_sum, hsum1, mul_one]
          _ ≤ ∑ p, hTk.eigenvalues₀ p * (⟪eigBasis₀ hTk p, WithLp.toLp 2 y_pad⟫_ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              refine hTk.eigenvalues₀_antitone ?_
              change p.1 ≤ M_k - 1
              have hp : p.1 < M_k := by simpa only [Fintype.card_fin] using p.2
              omega
      have hterm : lamMin sd - hTk.eigenvalues₀ ⟨M_k - 1, by simpa using Nat.sub_lt hMk Nat.zero_lt_one⟩ ≤
          alphaSV hMk hM sd hTk :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    · -- `lamMin sd ≤ θ ≤ lamMax sd`
      push Not at hhi hlo
      by_cases hs : 1 < sd.s
      · -- Find gap `i : Fin (sd.s - 1)` with `sd.lam i ≤ θ ≤ sd.lam (i + 1)`
        have hex_gap : ∃ i : Fin (sd.s - 1),
            sd.lam ⟨i.1, by omega⟩ ≤ θ ∧ θ ≤ sd.lam ⟨i.1 + 1, by omega⟩ := by
          -- Take the largest `j : Fin sd.s` with `sd.lam j ≤ θ`
          have hne : (Finset.univ.filter (fun j : Fin sd.s => sd.lam j ≤ θ)).Nonempty :=
            ⟨⟨0, sd.hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
          set j := (Finset.univ.filter (fun j : Fin sd.s => sd.lam j ≤ θ)).max' hne
          have hj_le : sd.lam j ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          by_cases hj_last : j.1 = sd.s - 1
          · refine ⟨⟨sd.s - 2, by omega⟩, ?_, ?_⟩
            · have : sd.lam ⟨sd.s - 2, by omega⟩ ≤ sd.lam j := hsorted.monotone (by change sd.s - 2 ≤ j.1; omega)
              exact this.trans hj_le
            · have : sd.lam ⟨sd.s - 2 + 1, by omega⟩ = lamMax sd := by
                dsimp only [lamMax]; congr 1; apply Fin.ext; dsimp only; omega
              rwa [this]
          · refine ⟨⟨j.1, by omega⟩, hj_le, ?_⟩
            by_contra hlt; push Not at hlt
            have hmem : (⟨j.1 + 1, by omega⟩ : Fin sd.s) ∈
                Finset.univ.filter (fun r : Fin sd.s => sd.lam r ≤ θ) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
            have hmax := Finset.le_max' _ _ hmem
            change j.1 + 1 ≤ j.1 at hmax; omega
        obtain ⟨i, hi_lo, hi_hi⟩ := hex_gap
        have hδ_le : specDist sd θ ≤ rGap sd i := by
          have h1 := specDist_le sd θ ⟨i.1, by omega⟩
          have h2 := specDist_le sd θ ⟨i.1 + 1, by omega⟩
          rw [abs_of_nonneg (by linarith)] at h1
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
          dsimp only [rGap]; linarith
        have hdist_mu : |θ - muGap sd i| ≤ rGap sd i - specDist sd θ := by
          have h1 := specDist_le sd θ ⟨i.1, by omega⟩
          have h2 := specDist_le sd θ ⟨i.1 + 1, by omega⟩
          rw [abs_of_nonneg (by linarith)] at h1
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
          rw [abs_le]; dsimp only [muGap, rGap]; constructor <;> linarith
        -- Key identity: `‖(T_under - μ_i I_under) y_pad‖ ≤ |θ - μ_i| + ζ`
        -- (in fact `√((θ - μ_i)² + ζ²)`, giving the sharp gap bound too!)
        have htri : minSingVal hMk (T_under - muGap sd i • prefixIncl hM) ≤
            (rGap sd i - specDist sd θ) + ζ := by
          have hms := minSingVal_le_norm_mulVec hMk (T_under - muGap sd i • prefixIncl hM) hypad_unit
          have hsplit : matCLM (T_under - muGap sd i • prefixIncl hM) (WithLp.toLp 2 y_pad) =
              matCLM (T_under - θ • prefixIncl hM) (WithLp.toLp 2 y_pad) +
                (θ - muGap sd i) • matCLM (prefixIncl hM) (WithLp.toLp 2 y_pad) := by
            rw [← smul_apply, ← add_apply, ← matCLM_smul, ← matCLM_add]
            congr 1; rw [sub_smul]; abel_nf
          have hI_norm : ‖matCLM (prefixIncl hM) (WithLp.toLp 2 y_pad)‖ = 1 := by
            have hsq : ‖matCLM (prefixIncl hM) (WithLp.toLp 2 y_pad)‖ ^ 2 = 1 ^ 2 := by
              rw [matCLM_apply, norm_toLp_sq, dotProduct_mulVec_self,
                prefixIncl_transpose_mul hM, Matrix.one_mulVec, hypad_unit, one_pow]
            exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
          have hle : ‖matCLM (T_under - muGap sd i • prefixIncl hM) (WithLp.toLp 2 y_pad)‖ ≤
              ζ + |θ - muGap sd i| := by
            rw [hsplit]
            calc ‖matCLM (T_under - θ • prefixIncl hM) (WithLp.toLp 2 y_pad) +
                    (θ - muGap sd i) • matCLM (prefixIncl hM) (WithLp.toLp 2 y_pad)‖
                ≤ ζ + ‖(θ - muGap sd i) • matCLM (prefixIncl hM) (WithLp.toLp 2 y_pad)‖ :=
                  norm_add_le _ _
              _ = ζ + |θ - muGap sd i| := by rw [norm_smul, Real.norm_eq_abs, hI_norm, mul_one]
          linarith
        have hgap_le : rGap sd i - minSingVal hMk (T_under - muGap sd i • prefixIncl hM) ≤
            alphaSV hMk hM sd hTk := by
          unfold alphaSV
          simp only [hs, ↓reduceDIte]
          have h1 : rGap sd i - minSingVal hMk (T_under - muGap sd i • prefixIncl hM) ≤
              Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hs⟩, Finset.mem_univ _⟩
                (fun j : Fin (sd.s - 1) =>
                  rGap sd j - minSingVal hMk (T_under - muGap sd j • prefixIncl hM)) :=
            Finset.le_sup' (f := fun j : Fin (sd.s - 1) =>
              rGap sd j - minSingVal hMk (T_under - muGap sd j • prefixIncl hM)) (Finset.mem_univ i)
          exact (((h1.trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)
        linarith
      · -- `s = 1`, so `lamMin = lamMax = θ`, hence `specDist sd θ = 0`
        have hs1 : sd.s = 1 := by have := sd.hs; omega
        have heq : lamMin sd = lamMax sd := by
          dsimp only [lamMin, lamMax]; congr 1; ext; omega
        have hθ : θ = lamMin sd := le_antisymm (heq ▸ hhi) hlo
        have hd0 : specDist sd θ = 0 := by
          apply le_antisymm _ (specDist_nonneg sd θ)
          have h0 := specDist_le sd θ ⟨0, sd.hs⟩
          have hval : |θ - sd.lam ⟨0, sd.hs⟩| = 0 := by
            rw [hθ]; change |lamMin sd - lamMin sd| = 0; simp
          exact h0.trans_eq hval
        have h0 := alphaSV_nonneg hMk hM sd hTk
        linarith

/-- Sharp gap inequality mentioned on p. 7 after Theorem 4.1:
for `0 ≤ δ ≤ R_i` and `0 ≤ ζ`, `R_i - √((R_i - δ)² + ζ²) ≥ δ - ζ`, and for `δ < R_i`,
`R_i - √((R_i - δ)² + ζ²) ≥ δ - ζ² / (2 (R_i - δ))`. -/
lemma gap_sqrt_sharpening {R_i δ ζ : ℝ} (hδ : δ ≤ R_i) (hζ : 0 ≤ ζ) :
    δ - ζ ≤ R_i - Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2) ∧
    (δ < R_i → δ - ζ ^ 2 / (2 * (R_i - δ)) ≤ R_i - Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2)) := by
  have h1 : Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2) ≤ (R_i - δ) + ζ := by
    have hsq : (R_i - δ) ^ 2 + ζ ^ 2 ≤ ((R_i - δ) + ζ) ^ 2 := by nlinarith
    calc Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2)
        ≤ Real.sqrt (((R_i - δ) + ζ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (R_i - δ) + ζ := Real.sqrt_sq (by linarith)
  refine ⟨by linarith, fun hlt => ?_⟩
  have hd_pos : 0 < R_i - δ := by linarith
  have h2 : Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2) ≤ (R_i - δ) + ζ ^ 2 / (2 * (R_i - δ)) := by
    have hrhs_nn : 0 ≤ (R_i - δ) + ζ ^ 2 / (2 * (R_i - δ)) := by positivity
    have hsq : (R_i - δ) ^ 2 + ζ ^ 2 ≤ ((R_i - δ) + ζ ^ 2 / (2 * (R_i - δ))) ^ 2 := by
      have hid : ((R_i - δ) + ζ ^ 2 / (2 * (R_i - δ))) ^ 2 - ((R_i - δ) ^ 2 + ζ ^ 2) =
          (ζ ^ 2 / (2 * (R_i - δ))) ^ 2 := by field_simp [hd_pos.ne']; ring
      nlinarith [sq_nonneg (ζ ^ 2 / (2 * (R_i - δ)))]
    calc Real.sqrt ((R_i - δ) ^ 2 + ζ ^ 2)
        ≤ Real.sqrt (((R_i - δ) + ζ ^ 2 / (2 * (R_i - δ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (R_i - δ) + ζ ^ 2 / (2 * (R_i - δ)) := Real.sqrt_sq hrhs_nn
  linarith

end TheoremNecessaryAlpha

section SpectralPolyNormBound

/-- Every quadratic `(T - a I)² + b² I` with `b ≠ 0` for a self-adjoint bounded operator `T`
on a real Hilbert space is invertible (`IsUnit`). -/
lemma selfAdj_quad_isUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (a b : ℝ) (hb : b ≠ 0) :
    IsUnit ((T - a • (1 : E →L[ℝ] E)) ^ 2 + (b ^ 2) • (1 : E →L[ℝ] E)) := by
  set Q : E →L[ℝ] E := (T - a • 1) ^ 2 + (b ^ 2) • 1
  have hTa_sa : ∀ x y, ⟪(T - a • (1 : E →L[ℝ] E)) x, y⟫_ℝ = ⟪x, (T - a • 1) y⟫_ℝ := fun x y => by
    change ⟪T x - a • x, y⟫_ℝ = ⟪x, T y - a • y⟫_ℝ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hT_sa]
  have hQ_sa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ := fun x y => by
    dsimp only [Q]
    change ⟪(T - a • 1) ((T - a • 1) x) + b ^ 2 • x, y⟫_ℝ =
      ⟪x, (T - a • 1) ((T - a • 1) y) + b ^ 2 • y⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hTa_sa, hTa_sa]
  have hQ_lb : ∀ x, b ^ 2 * ‖x‖ ≤ ‖Q x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinner : ⟪x, Q x⟫_ℝ = ‖(T - a • (1 : E →L[ℝ] E)) x‖ ^ 2 + b ^ 2 * ‖x‖ ^ 2 := by
      dsimp only [Q]
      change ⟪x, (T - a • 1) ((T - a • 1) x) + b ^ 2 • x⟫_ℝ = _
      rw [inner_add_right, inner_smul_right, ← hTa_sa, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    have hcs : ⟪x, Q x⟫_ℝ ≤ ‖x‖ * ‖Q x‖ := real_inner_le_norm x (Q x)
    nlinarith [sq_nonneg ‖(T - a • (1 : E →L[ℝ] E)) x‖]
  exact isUnit_of_selfAdj_bounded_below hQ_sa (sq_pos_of_ne_zero hb) hQ_lb

/-- Real polynomial invertibility on a self-adjoint bounded operator: if `T` is self-adjoint with
`IsUnit (T - t • 1)` for all `t ∉ S`, and `f : ℝ[X]` is nonzero with `∀ t ∈ S, f.eval t ≠ 0`,
then `IsUnit (Polynomial.aeval T f)`. -/
lemma selfAdj_poly_isUnit_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : E →L[ℝ] E))) :
    ∀ (n : ℕ) (f : Polynomial ℝ), f.natDegree ≤ n → f ≠ 0 → (∀ t ∈ S, f.eval t ≠ 0) →
      IsUnit (Polynomial.aeval T f) := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hf0 _
    have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hfc; exact hf0 hfc
    rw [hfc, Polynomial.aeval_C]
    refine ⟨⟨(f.coeff 0) • 1, (f.coeff 0)⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · ext1 x; simp [smul_smul, inv_mul_cancel₀ hc0]
    · ext1 x; simp [smul_smul, mul_inv_cancel₀ hc0]
  | succ n ih =>
    intro f hdeg hf0 hS
    by_cases hdeg0 : f.natDegree = 0
    · exact ih f (by omega) hf0 hS
    have hdeg_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg0
    set fc : Polynomial ℂ := f.map (algebraMap ℝ ℂ)
    have hfc_deg : fc.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective f
    obtain ⟨z, hz⟩ : ∃ z : ℂ, Polynomial.IsRoot fc z :=
      IsAlgClosed.exists_root fc (by
        intro h0
        have : fc.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
        omega)
    by_cases him : z.im = 0
    · -- Real root `r = z.re`
      set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
      have hfr : Polynomial.IsRoot f r := by
        rw [Polynomial.IsRoot, hz_eq] at hz
        have hmap : Polynomial.eval (r : ℂ) fc = ((Polynomial.eval r f : ℝ) : ℂ) := by
          dsimp only [fc]
          rw [Polynomial.eval_map]
          exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) r
        rw [hmap] at hz
        exact Complex.ofReal_eq_zero.mp hz
      obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hfr
      have hg0 : g ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
      have hlin0 : (Polynomial.X - Polynomial.C r : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hg_deg : g.natDegree ≤ n := by
        have hsum : f.natDegree = (Polynomial.X - Polynomial.C r).natDegree + g.natDegree := by
          rw [hfg, Polynomial.natDegree_mul hlin0 hg0]
        rw [Polynomial.natDegree_X_sub_C] at hsum; omega
      have hr_not_S : r ∉ S := fun hrS => hS r hrS hfr
      have hgS : ∀ t ∈ S, g.eval t ≠ 0 := fun t ht hg0' =>
        hS t ht (by rw [hfg, Polynomial.eval_mul, hg0', mul_zero])
      have hu1 : IsUnit (Polynomial.aeval T (Polynomial.X - Polynomial.C r)) := by
        simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
          hres r hr_not_S
      have hu2 : IsUnit (Polynomial.aeval T g) := ih g hg_deg hg0 hgS
      rw [hfg, map_mul]
      exact hu1.mul hu2
    · -- Complex conjugate root pair: monic real quadratic `q = (X - z.re)² + z.im²` divides `f`
      set q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
      have hq_monic : q.Monic := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).Monic :=
          (Polynomial.monic_X_sub_C z.re).pow 2
        have hdeg_c : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).degree <
            ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).degree := by
          rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
          calc (Polynomial.C (z.im ^ 2) : Polynomial ℝ).degree ≤ 0 := Polynomial.degree_C_le
            _ < (2 : ℕ) • (1 : WithBot ℕ) := by decide
        exact h1.add_of_left hdeg_c
      have hq_deg : q.natDegree = 2 := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        have h2 : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).natDegree < 2 := by
          rw [Polynomial.natDegree_C]; omega
        dsimp only [q]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      -- Show `q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z))`
      have hqc_eq : q.map (algebraMap ℝ ℂ) =
          (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
        apply Polynomial.funext; intro w
        simp only [q, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Complex.coe_algebraMap, sq]
        apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      -- `star z` is also a root of `fc`
      have hz_conj : Polynomial.IsRoot fc (starRingEnd ℂ z) := by
        rw [Polynomial.IsRoot] at hz ⊢
        have h := congrArg (starRingEnd ℂ) hz
        rw [map_zero] at h
        have hcomm : starRingEnd ℂ (Polynomial.eval z fc) =
            Polynomial.eval (starRingEnd ℂ z) fc := by
          dsimp only [fc]
          rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
          congr 1
          ext r; simp
        rwa [← hcomm]
      have hne_conj : z ≠ starRingEnd ℂ z := by
        intro heq
        have := congrArg Complex.im heq
        simp at this
        exact him (by linarith)
      have hqc_dvd : q.map (algebraMap ℝ ℂ) ∣ fc := by
        rw [hqc_eq]
        obtain ⟨h1, hh1⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hroot1 : Polynomial.IsRoot h1 (starRingEnd ℂ z) := by
          rw [Polynomial.IsRoot] at hz_conj ⊢
          rw [hh1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hz_conj
          exact (mul_eq_zero.mp hz_conj).resolve_left (sub_ne_zero.mpr hne_conj.symm)
        obtain ⟨h2, hh2⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
        exact ⟨h2, by rw [hh1, hh2, mul_assoc]⟩
      -- Hence `f %ₘ q = 0` over `ℝ`
      have hmod0 : f %ₘ q = 0 := by
        have hdiv := Polynomial.modByMonic_add_div f q
        have hmap_div := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
        rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
        have hrem_dvd : q.map (algebraMap ℝ ℂ) ∣ (f %ₘ q).map (algebraMap ℝ ℂ) := by
          have : (f %ₘ q).map (algebraMap ℝ ℂ) =
              fc - q.map (algebraMap ℝ ℂ) * (f /ₘ q).map (algebraMap ℝ ℂ) := by
            dsimp only [fc]; rw [← hmap_div]; abel
          rw [this]; exact dvd_sub hqc_dvd (dvd_mul_right _ _)
        by_contra hne
        have hmap_ne : (f %ₘ q).map (algebraMap ℝ ℂ) ≠ 0 :=
          fun h => hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
            (by rw [h, Polynomial.map_zero]))
        have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hmap_ne
        have hlt := Polynomial.degree_modByMonic_lt f hq_monic
        have hdeg_r : ((f %ₘ q).map (algebraMap ℝ ℂ)).natDegree = (f %ₘ q).natDegree :=
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
        have hdeg_q : (q.map (algebraMap ℝ ℂ)).natDegree = q.natDegree :=
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
        rw [hdeg_r, hdeg_q] at hle
        have hlt' : (f %ₘ q).natDegree < q.natDegree :=
          Polynomial.natDegree_lt_natDegree hne hlt
        omega
      set g := f /ₘ q
      have hfg : f = q * g := by
        have hdiv := Polynomial.modByMonic_add_div f q
        rw [hmod0, zero_add] at hdiv; exact hdiv.symm
      have hg0 : g ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
      have hg_deg : g.natDegree ≤ n := by
        have hsum : f.natDegree = q.natDegree + g.natDegree := by
          rw [hfg, Polynomial.natDegree_mul hq_monic.ne_zero hg0]
        rw [hq_deg] at hsum; omega
      have hgS : ∀ t ∈ S, g.eval t ≠ 0 := fun t ht hg0' =>
        hS t ht (by rw [hfg, Polynomial.eval_mul, hg0', mul_zero])
      have hu1 : IsUnit (Polynomial.aeval T q) := by
        have hq_eval : Polynomial.aeval T q =
            (T - z.re • (1 : E →L[ℝ] E)) ^ 2 + (z.im ^ 2) • (1 : E →L[ℝ] E) := by
          dsimp only [q]
          simp [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, smul_pow]
        rw [hq_eval]
        exact selfAdj_quad_isUnit hT_sa z.re z.im him
      have hu2 : IsUnit (Polynomial.aeval T g) := ih g hg_deg hg0 hgS
      rw [hfg, map_mul]
      exact hu1.mul hu2

/-- Spectral-radius operator norm bound for a self-adjoint bounded operator on a real Hilbert space:
if `Q` is self-adjoint and `Q - c • 1` is a unit for every `|c| > M` (`0 ≤ M`), then `‖Q‖ ≤ M`. -/
lemma selfAdj_opNorm_le_of_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Q : E →L[ℝ] E} (hQ_sa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hres : ∀ c : ℝ, M < |c| → IsUnit (Q - c • (1 : E →L[ℝ] E))) :
    ‖Q‖ ≤ M := by
  by_contra hlt; push Not at hlt
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_lt hM hlt
  have hu_pos : IsUnit (Q - ‖Q‖ • (1 : E →L[ℝ] E)) :=
    hres ‖Q‖ (by rwa [abs_of_pos hQ_pos])
  have hu_neg : IsUnit (Q + ‖Q‖ • (1 : E →L[ℝ] E)) := by
    have := hres (-‖Q‖) (by rwa [abs_neg, abs_of_pos hQ_pos])
    simpa [neg_smul, sub_neg_eq_add] using this
  set W : E →L[ℝ] E := (Q - ‖Q‖ • 1) * (Q + ‖Q‖ • 1)
  have hW_unit : IsUnit W := hu_pos.mul hu_neg
  obtain ⟨U, hU⟩ := hW_unit
  set R : E →L[ℝ] E := ((U⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hRW : R * W = 1 := by rw [← hU]; exact Units.inv_mul U
  have hW_eq : ∀ x, W x = Q (Q x) - (‖Q‖ ^ 2) • x := fun x => by
    dsimp only [W]
    rw [mul_apply_eq_comp]
    change Q (Q x + ‖Q‖ • x) - ‖Q‖ • (Q x + ‖Q‖ • x) = _
    rw [map_add, map_smul, smul_add, smul_smul, sq]
    abel
  -- Choose `t < ‖Q‖` so close to `‖Q‖` that `‖Q‖² - t² < 1 / (2 ‖Q‖² (‖R‖ + 1)²)`
  set ε : ℝ := 1 / (2 * ‖Q‖ ^ 2 * (‖R‖ + 1) ^ 2)
  have hε_pos : 0 < ε := by positivity
  set t : ℝ := Real.sqrt (max 0 (‖Q‖ ^ 2 - ε))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_lt : t < ‖Q‖ := by
    have h1 : max 0 (‖Q‖ ^ 2 - ε) < ‖Q‖ ^ 2 := max_lt (sq_pos_of_pos hQ_pos) (by linarith)
    calc t = Real.sqrt (max 0 (‖Q‖ ^ 2 - ε)) := rfl
      _ < Real.sqrt (‖Q‖ ^ 2) := Real.sqrt_lt_sqrt (le_max_left _ _) h1
      _ = ‖Q‖ := Real.sqrt_sq hQ_pos.le
  -- By definition of `‖Q‖`, there exists `y` with `t * ‖y‖ < ‖Q y‖`, hence unit `x` with `t < ‖Q x‖`
  have hex : ∃ x : E, ‖x‖ = 1 ∧ t < ‖Q x‖ := by
    have hnot : ¬ ∀ y : E, ‖Q y‖ ≤ t * ‖y‖ := fun hall =>
      not_le_of_gt ht_lt (ContinuousLinearMap.opNorm_le_bound Q ht_nn hall)
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    have hy0 : y ≠ 0 := fun h => by rw [h, map_zero, norm_zero, mul_zero] at hy; linarith
    have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny_pos),
        inv_mul_cancel₀ hny_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny_pos)]
      calc t = ‖y‖⁻¹ * (t * ‖y‖) := by field_simp [hny_pos.ne']
        _ < ‖y‖⁻¹ * ‖Q y‖ := mul_lt_mul_of_pos_left hy (inv_pos.mpr hny_pos)
  obtain ⟨x, hx1, hQx_gt⟩ := hex
  have hQx_sq : ‖Q‖ ^ 2 - ε < ‖Q x‖ ^ 2 := by
    have h1 : t ^ 2 < ‖Q x‖ ^ 2 := by nlinarith [ht_nn, norm_nonneg (Q x)]
    have h2 : ‖Q‖ ^ 2 - ε ≤ t ^ 2 := by
      dsimp only [t]; rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    linarith
  -- Compute `‖W x‖² ≤ ‖Q‖² (‖Q‖² - ‖Q x‖²) < 1 / (‖R‖ + 1)²`
  have hWx_sq : ‖W x‖ ^ 2 < (1 / (‖R‖ + 1)) ^ 2 := by
    have hQQ : ‖Q (Q x)‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖Q x‖ ^ 2 := by
      have := Q.le_opNorm (Q x)
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      rwa [mul_pow] at this
    have hinner : ⟪Q (Q x), x⟫_ℝ = ‖Q x‖ ^ 2 := by
      rw [hQ_sa, real_inner_self_eq_norm_sq]
    have hexp : ‖W x‖ ^ 2 = ‖Q (Q x)‖ ^ 2 - 2 * ‖Q‖ ^ 2 * ‖Q x‖ ^ 2 + ‖Q‖ ^ 4 := by
      rw [hW_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Q‖),
        hx1, mul_one, inner_smul_right, hinner]
      ring
    have hbound1 : ‖W x‖ ^ 2 ≤ ‖Q‖ ^ 2 * (‖Q‖ ^ 2 - ‖Q x‖ ^ 2) := by nlinarith
    have hbound2 : ‖Q‖ ^ 2 * (‖Q‖ ^ 2 - ‖Q x‖ ^ 2) < ‖Q‖ ^ 2 * ε :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hQ_pos)
    have hε_eq : ‖Q‖ ^ 2 * ε = (1 / (‖R‖ + 1)) ^ 2 / 2 := by
      dsimp only [ε]; field_simp [hQ_pos.ne', (by positivity : (‖R‖ + 1 : ℝ) ≠ 0)]
    have hpos_r : 0 < (1 / (‖R‖ + 1)) ^ 2 := by positivity
    linarith
  have hWx_lt : ‖W x‖ < 1 / (‖R‖ + 1) := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have hcontra : (1 : ℝ) < 1 := by
    calc (1 : ℝ) = ‖x‖ := hx1.symm
      _ = ‖R (W x)‖ := by
            have := congrArg (fun f : E →L[ℝ] E => f x) hRW
            rw [mul_apply_eq_comp, one_apply_eq_self] at this
            rw [this]
      _ ≤ ‖R‖ * ‖W x‖ := R.le_opNorm (W x)
      _ ≤ ‖R‖ * (1 / (‖R‖ + 1)) := mul_le_mul_of_nonneg_left hWx_lt.le (norm_nonneg R)
      _ < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
  exact lt_irrefl 1 hcontra

/-- **Operator polynomial norm bound on a real Hilbert space**:
if `T` is self-adjoint, `S : Set ℝ` is nonempty with `IsUnit (T - t • 1)` for all `t ∉ S`,
and `p : ℝ[X]` satisfies `∀ t ∈ S, |p.eval t| ≤ M` (`0 ≤ M`), then `‖Polynomial.aeval T p‖ ≤ M`. -/
theorem selfAdj_poly_opNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : E →L[ℝ] E)))
    (p : Polynomial ℝ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ S, |p.eval t| ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ M := by
  have hP_sa : ∀ q : Polynomial ℝ, ∀ x y, ⟪Polynomial.aeval T q x, y⟫_ℝ = ⟪x, Polynomial.aeval T q y⟫_ℝ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro x y
      rw [map_add, add_apply, add_apply, inner_add_left, inner_add_right, ih₁, ih₂]
    | monomial k a =>
      intro x y
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply, smul_apply,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      congr 1
      clear a
      induction k generalizing x y with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, hT_sa, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ',
          mul_apply_eq_comp]
  refine selfAdj_opNorm_le_of_resolvent (hP_sa p) hM fun c hc => ?_
  have heq : Polynomial.aeval T p - c • (1 : E →L[ℝ] E) =
      Polynomial.aeval T (p - Polynomial.C c) := by
    rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  have hneS : ∀ t ∈ S, (p - Polynomial.C c).eval t ≠ 0 := by
    intro t ht h0
    rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h0
    have hle := hbound t ht
    rw [h0] at hle
    linarith
  have hne0 : p - Polynomial.C c ≠ 0 := by
    intro h0
    obtain ⟨t₀, ht₀⟩ := hS_ne
    exact hneS t₀ ht₀ (by rw [h0, Polynomial.eval_zero])
  exact selfAdj_poly_isUnit_of_ne_zero hT_sa hres (p - Polynomial.C c).natDegree
    (p - Polynomial.C c) le_rfl hne0 hneS

end SpectralPolyNormBound

section TheoremMinPolyLB

/-- Monic annihilating polynomial `P_min(t) = ∏_{i=1}^s (t - λ_i)` associated with `sd : SpectralData A`.
Equals the minimal polynomial of `A` whenever every indexed projection `sd.proj i` is nonzero (as for
the manuscript's list of distinct physical eigenvalues and for `SpectralData.ofHermitian`). -/
def minPoly {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) : Polynomial ℝ :=
  ∏ i : Fin sd.s, (Polynomial.X - Polynomial.C (sd.lam i))

lemma minPoly_natDegree {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) :
    (minPoly sd).natDegree = sd.s := by
  unfold minPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

lemma minPoly_monic {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) :
    (minPoly sd).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

/-- Explicit upper bound on `|P_min(t)|` for `t ∈ Λ_α = ⋃_i [λ_i - α, λ_i + α]` (eqs. (4.2) & (6.2)). -/
def minPolyBandBound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (α : ℝ) : ℝ :=
  α * Finset.univ.sup' ⟨⟨0, sd.hs⟩, Finset.mem_univ _⟩
    (fun i : Fin sd.s => ∏ ℓ ∈ Finset.univ.erase i, (|sd.lam ℓ - sd.lam i| + α))

lemma minPolyBandBound_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ minPolyBandBound sd α := by
  unfold minPolyBandBound
  refine mul_nonneg hα ?_
  have h0 : 0 ≤ ∏ ℓ ∈ Finset.univ.erase ⟨0, sd.hs⟩, (|sd.lam ℓ - sd.lam ⟨0, sd.hs⟩| + α) :=
    Finset.prod_nonneg fun _ _ => add_nonneg (abs_nonneg _) hα
  exact h0.trans (Finset.le_sup' (f := fun i : Fin sd.s =>
    ∏ ℓ ∈ Finset.univ.erase i, (|sd.lam ℓ - sd.lam i| + α)) (Finset.mem_univ ⟨0, sd.hs⟩))

lemma minPoly_eval_le_bandBound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) {α : ℝ} (hα : 0 ≤ α) {t : ℝ}
    (ht : ∃ i : Fin sd.s, |t - sd.lam i| ≤ α) :
    |(minPoly sd).eval t| ≤ minPolyBandBound sd α := by
  obtain ⟨i, hi⟩ := ht
  unfold minPoly
  rw [Polynomial.eval_prod, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hprod : ∏ ℓ ∈ Finset.univ.erase i, |t - sd.lam ℓ| ≤
      ∏ ℓ ∈ Finset.univ.erase i, (|sd.lam ℓ - sd.lam i| + α) := by
    have hpt : ∀ ℓ : Fin sd.s, |t - sd.lam ℓ| ≤ |sd.lam ℓ - sd.lam i| + α := fun ℓ =>
      calc |t - sd.lam ℓ| = |(t - sd.lam i) - (sd.lam ℓ - sd.lam i)| := by ring_nf
        _ ≤ |t - sd.lam i| + |sd.lam ℓ - sd.lam i| := abs_sub _ _
        _ ≤ α + |sd.lam ℓ - sd.lam i| := add_le_add hi le_rfl
        _ = |sd.lam ℓ - sd.lam i| + α := add_comm _ _
    induction (Finset.univ.erase i) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpt a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (add_nonneg (abs_nonneg _) hα)
  have hsup : ∏ ℓ ∈ Finset.univ.erase i, (|sd.lam ℓ - sd.lam i| + α) ≤
      Finset.univ.sup' ⟨⟨0, sd.hs⟩, Finset.mem_univ _⟩
        (fun j : Fin sd.s => ∏ ℓ ∈ Finset.univ.erase j, (|sd.lam ℓ - sd.lam j| + α)) :=
    Finset.le_sup' (f := fun j : Fin sd.s =>
      ∏ ℓ ∈ Finset.univ.erase j, (|sd.lam ℓ - sd.lam j| + α)) (Finset.mem_univ i)
  calc |t - sd.lam i| * ∏ ℓ ∈ Finset.univ.erase i, |t - sd.lam ℓ|
      ≤ α * ∏ ℓ ∈ Finset.univ.erase i, (|sd.lam ℓ - sd.lam i| + α) :=
        mul_le_mul hi hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) hα
    _ ≤ minPolyBandBound sd α := mul_le_mul_of_nonneg_left hsup hα

/-- **General exact polynomial action on a block-prefix Krylov chain**:
if `Z : Matrix (Fin M) (Fin M) ℝ` agrees with `T_under` on columns `< M_k` (`Z * prefixIncl hM = T_under`),
and a vector `v : Fin M → ℝ` satisfies the support invariant `(Z^d *ᵥ v) r = 0` for all `d < s` and
all `r ≥ M_k` (so `Z^d *ᵥ v` stays inside the first `M_k` entries for `0 ≤ d < s`), then for ANY
polynomial `p` of degree `≤ s`,
`Polynomial.aeval R.op p (R.Φ_plus (WithLp.toLp 2 v)) = R.Φ_plus (matCLM (Polynomial.aeval Z p) (WithLp.toLp 2 v))`. -/
lemma aeval_op_eq_Φ_plus_aeval_Z {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Z : Matrix (Fin M) (Fin M) ℝ} (hZ_agree : Z * prefixIncl hM = T_under)
    {s : ℕ} {v : Fin M → ℝ}
    (hsupp : ∀ d : ℕ, d < s → ∀ r : Fin M, M_k ≤ r.1 → ((Z ^ d) *ᵥ v) r = 0) :
    ∀ (p : Polynomial ℝ), p.natDegree ≤ s →
      Polynomial.aeval R.op p (R.Φ_plus (WithLp.toLp 2 v)) =
        R.Φ_plus (matCLM (Polynomial.aeval Z p) (WithLp.toLp 2 v)) := by
  -- First prove monomial powers `d ≤ s`
  have hpow : ∀ d : ℕ, d ≤ s →
      (R.op ^ d) (R.Φ_plus (WithLp.toLp 2 v)) =
        R.Φ_plus (matCLM (Z ^ d) (WithLp.toLp 2 v)) := by
    intro d hd
    induction d with
    | zero => simp [matCLM_one]
    | succ d ih =>
      have hd_lt : d < s := by omega
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih (by omega)]
      -- Lift `(Z ^ d) *ᵥ v` to `Fin M_k` since entries `≥ M_k` vanish
      set u : Fin M_k → ℝ := fun i => ((Z ^ d) *ᵥ v) ⟨i.1, lt_of_lt_of_le i.2 hM⟩
      have hu_eq : prefixIncl hM *ᵥ u = (Z ^ d) *ᵥ v := by
        ext r
        conv_lhs => simp only [Matrix.mulVec, dotProduct, prefixIncl, Matrix.of_apply]
        by_cases hr : r.1 < M_k
        · rw [Finset.sum_eq_single ⟨r.1, hr⟩]
          · simp [u]
          · intro j _ hj; have : r.1 ≠ j.1 := fun h => hj (Fin.ext h.symm); simp [this]
          · simp
        · rw [hsupp d hd_lt r (not_lt.mp hr)]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : r.1 ≠ j.1 := by omega
          simp [this]
      have hΦ_u : R.Φ_plus (matCLM (Z ^ d) (WithLp.toLp 2 v)) = R.Φ_k (WithLp.toLp 2 u) := by
        change R.Φ_plus (matCLM (Z ^ d) (WithLp.toLp 2 v)) =
          R.Φ_plus (matCLM (prefixIncl hM) (WithLp.toLp 2 u))
        congr 1; ext r; exact (congrFun hu_eq r).symm
      rw [hΦ_u]
      have hrec : R.op (R.Φ_k (WithLp.toLp 2 u)) = R.Φ_plus (matCLM T_under (WithLp.toLp 2 u)) :=
        congrArg (fun f => f (WithLp.toLp 2 u)) R.hrec
      rw [hrec]
      congr 1; ext r
      simp only [matCLM_apply]
      rw [← hZ_agree, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_eq]
  -- Extend to any polynomial of degree `≤ s` by `Polynomial.as_sum_range_C_mul_X_pow'`
  intro p hp
  have hsum : p = ∑ d ∈ Finset.range (s + 1), Polynomial.C (p.coeff d) * Polynomial.X ^ d :=
    Polynomial.as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < s + 1)
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    sum_apply, smul_apply, matCLM_sum, matCLM_smul, map_smul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hpow d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]

/-- **Theorem 4.2 (`thm:minpoly-lb`, eq. (4.2)) & Theorem 6.1(ii) (eq. (6.2)), general matrix bound**:
For ANY lifted self-adjoint backward-error realization `R` of norm `α ≥ 0` on `SheetSpace N`
and ANY matrix `Z : Matrix (Fin M) (Fin M) ℝ` agreeing with `T_under` on columns `< M_k`
(`Z * prefixIncl hM = T_under`), if `V₀ : Matrix (Fin M) (Fin p₁) ℝ` has orthonormal columns
(`V₀ᵀ V₀ = I_{p₁}`) whose Krylov powers `(Z^d * V₀)` remain supported on rows `< M_k` for
all `0 ≤ d < sd.s`, then:
`‖Polynomial.aeval Z (minPoly sd) * V₀‖ ≤ minPolyBandBound sd α`,
and whenever `0 < ‖Polynomial.aeval Z (minPoly sd) * V₀‖`, **`0 < α`**.
Strict positivity of the numerator is established from nonbreakdown (`β_j > 0`) in
`theorem_minpoly_lb` (scalar tridiagonal) and from right-invertibility of `B_1, …, B_s` in
`theorem_block_minpoly_lb` (`BlockLanczos.lean`). -/
theorem theorem_minpoly_lb_general {N M_k M p₁ : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    {Z : Matrix (Fin M) (Fin M) ℝ} (hZ_agree : Z * prefixIncl hM = T_under)
    {V₀ : Matrix (Fin M) (Fin p₁) ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hsupp : ∀ d : ℕ, d < sd.s → ∀ (r : Fin M) (j : Fin p₁), M_k ≤ r.1 →
      ((Z ^ d) * V₀) r j = 0) :
    ‖Polynomial.aeval Z (minPoly sd) * V₀‖ ≤ minPolyBandBound sd α ∧
    (0 < ‖Polynomial.aeval Z (minPoly sd) * V₀‖ → 0 < α) := by
  set S : Set ℝ := {t : ℝ | ∃ i : Fin sd.s, |t - sd.lam i| ≤ α}
  have hS_ne : S.Nonempty := ⟨sd.lam ⟨0, sd.hs⟩, ⟨0, sd.hs⟩, by simp [R.hα]⟩
  have hres : ∀ t : ℝ, t ∉ S → IsUnit (R.op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) := by
    intro t ht
    have hnot : ∀ i : Fin sd.s, α < |t - sd.lam i| := by
      intro i; by_contra hle; push Not at hle; exact ht ⟨i, hle⟩
    obtain ⟨i₀, hi₀⟩ := exists_specDist_eq sd t
    have hpos : 0 < specDist sd t - α := by rw [hi₀]; linarith [hnot i₀]
    exact isUnit_of_selfAdj_bounded_below (fun x y => by
      change ⟪R.op x - t • x, y⟫_ℝ = ⟪x, R.op y - t • y⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, R.op_selfAdj]) hpos (op_sub_smul_norm_ge R t)
  have hop_le : ‖Polynomial.aeval R.op (minPoly sd)‖ ≤ minPolyBandBound sd α :=
    selfAdj_poly_opNorm_le R.op_selfAdj hS_ne hres (minPoly sd)
      (minPolyBandBound_nonneg sd R.hα) (fun _ ht => minPoly_eval_le_bandBound sd R.hα ht)
  have hnorm_le : ‖Polynomial.aeval Z (minPoly sd) * V₀‖ ≤ minPolyBandBound sd α := by
    rw [← matCLM_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (minPolyBandBound_nonneg sd R.hα) fun x => ?_
    set v : Fin M → ℝ := V₀ *ᵥ x.ofLp
    have hv_supp : ∀ d : ℕ, d < sd.s → ∀ r : Fin M, M_k ≤ r.1 → ((Z ^ d) *ᵥ v) r = 0 := by
      intro d hd r hr
      dsimp only [v]
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hsupp d hd r j hr, zero_mul]
    have haeval := aeval_op_eq_Φ_plus_aeval_Z R hZ_agree hv_supp (minPoly sd) (minPoly_natDegree sd).le
    have hlhs : ‖matCLM (Polynomial.aeval Z (minPoly sd) * V₀) x‖ =
        ‖Polynomial.aeval R.op (minPoly sd) (R.Φ_plus (WithLp.toLp 2 v))‖ := by
      rw [haeval, R.Φ_plus_norm]
      congr 1; ext r; simp [matCLM_apply, v, Matrix.mulVec_mulVec]
    have hv_norm : ‖R.Φ_plus (WithLp.toLp 2 v)‖ = ‖x‖ := by
      rw [R.Φ_plus_norm]
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin M))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_toLp_sq, norm_sq_eq_dotProduct]
        dsimp only [v]
        rw [dotProduct_mulVec_self, hV₀, Matrix.one_mulVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hlhs]
    calc ‖Polynomial.aeval R.op (minPoly sd) (R.Φ_plus (WithLp.toLp 2 v))‖
        ≤ ‖Polynomial.aeval R.op (minPoly sd)‖ * ‖R.Φ_plus (WithLp.toLp 2 v)‖ :=
          (Polynomial.aeval R.op (minPoly sd)).le_opNorm _
      _ ≤ minPolyBandBound sd α * ‖x‖ := by
          rw [hv_norm]; exact mul_le_mul_of_nonneg_right hop_le (norm_nonneg x)
  refine ⟨hnorm_le, fun hpos => ?_⟩
  by_contra hle; push Not at hle
  have hα0 : α = 0 := le_antisymm hle R.hα
  rw [hα0] at hnorm_le
  have h0 : minPolyBandBound sd 0 = 0 := by unfold minPolyBandBound; simp
  rw [h0] at hnorm_le
  linarith

/-- Helper: for any scalar tridiagonal matrix `Z` (`(Z *ᵥ w) i = 0` for `i > d + 1` when `w` is
supported on `≤ d`, and subdiagonal `Z (j+1) j = β j`), the `(d)`-th power `(Z^d *ᵥ e_0)` is
supported on `≤ d` and its `d`-th entry equals `∏_{j < d} β j`. -/
lemma tridiag_monic_poly_bottom_entry {M : ℕ} (Z : Matrix (Fin M) (Fin M) ℝ)
    (β : ℕ → ℝ) (hsub : ∀ (r c : Fin M), c.1 + 1 < r.1 → Z r c = 0)
    (hdiag_sub : ∀ (j : ℕ) (hj : j + 1 < M), Z ⟨j + 1, hj⟩ ⟨j, by omega⟩ = β j) :
    ∀ (d : ℕ) (hd : d < M),
      (∀ r : Fin M, d < r.1 → ((Z ^ d) *ᵥ Pi.single ⟨0, by omega⟩ 1) r = 0) ∧
      ((Z ^ d) *ᵥ Pi.single ⟨0, by omega⟩ 1) ⟨d, hd⟩ = ∏ j ∈ Finset.range d, β j := by
  intro d
  induction d with
  | zero =>
    intro hd
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [pow_zero, Matrix.one_mulVec, Pi.single_apply]
      have : r ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; change r.1 = 0 at this; omega
      simp [this]
    · simp [pow_zero]
  | succ d ih =>
    intro hd
    obtain ⟨hzero, hentry⟩ := ih (by omega)
    have hstep : ∀ r : Fin M, ((Z ^ (d + 1)) *ᵥ Pi.single ⟨0, by omega⟩ 1) r =
        ∑ c : Fin M, Z r c * ((Z ^ d) *ᵥ Pi.single ⟨0, by omega⟩ 1) c := fun r => by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    constructor
    · intro r hr
      rw [hstep r]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c.1 ≤ d
      · rw [hsub r c (by omega), zero_mul]
      · rw [hzero c (by omega), mul_zero]
    · rw [hstep ⟨d + 1, hd⟩, Finset.sum_eq_single ⟨d, by omega⟩]
      · rw [hdiag_sub d hd, hentry, Finset.prod_range_succ, mul_comm]
      · intro c _ hc
        by_cases hcd : c.1 ≤ d
        · have hclt : c.1 < d := Nat.lt_of_le_of_ne hcd (fun h => hc (Fin.ext h))
          rw [hsub ⟨d + 1, hd⟩ c (show c.1 + 1 < d + 1 by omega), zero_mul]
        · rw [hzero c (by omega), mul_zero]
      · simp

/-- Zero-padded square `(k + 1) × (k + 1)` symmetric tridiagonal matrix `Z_m = [[T_k, β_k e_k], [β_k e_kᵀ, 0]]`. -/
def tridiagPad {k : ℕ} (a b : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  tridiagMat (fun i : Fin (k + 1) => if h : i.1 < k then a ⟨i.1, h⟩ else 0)
    (fun i : Fin (k + 1) => if h : i.1 < k then b ⟨i.1, h⟩ else 0)

/-- **Scalar Theorem 4.2 (`thm:minpoly-lb`, eq. (4.2))**:
For any scalar `k`-step Lanczos realization `R` with `k ≥ s` (`sd.s ≤ k`), `M = k + 1`,
`T_under = tridiagUnder a b`, `Z = tridiagPad a b`, and `0 < β_j` (`j < s`),
`∏_{j < s} β_j ≤ ‖P_min(Z) e_0‖_2 ≤ minPolyBandBound sd α`, and hence **`0 < α`**! -/
theorem theorem_minpoly_lb {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    (hks : sd.s ≤ k)
    (a b : Fin k → ℝ) (hb_pos : ∀ j : Fin sd.s, 0 < b ⟨j.1, lt_of_lt_of_le j.2 hks⟩)
    {Q : Matrix (Fin N) (Fin (k + 1)) ℝ} {α : ℝ}
    (R : LiftedRealization (Nat.le_succ k) sd (tridiagUnder a b) Q α) :
    let Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := tridiagPad a b
    let e₀ : Fin (k + 1) → ℝ := Pi.single ⟨0, Nat.zero_lt_succ k⟩ 1
    let p_vec : Fin (k + 1) → ℝ := Polynomial.aeval Z (minPoly sd) *ᵥ e₀
    0 < ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ ∧
    ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ ≤ ‖(WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1)))‖ ∧
    ‖(WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ minPolyBandBound sd α ∧
    0 < α := by
  intro Z e₀ p_vec
  -- Check `Z * prefixIncl = tridiagUnder`
  have hZ_agree : Z * prefixIncl (Nat.le_succ k) = tridiagUnder a b := by
    ext i j
    simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
    · simp only [↓reduceIte, mul_one, Z, tridiagPad, tridiagMat, tridiagUnder, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · intro r _ hr
      have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
      simp [this]
    · simp
  -- Check subdiagonal structure of `Z`
  set β : ℕ → ℝ := fun j => if hj : j < k then b ⟨j, hj⟩ else 0
  have hsub : ∀ r c : Fin (k + 1), c.1 + 1 < r.1 → Z r c = 0 := fun r c hrc => by
    dsimp only [Z, tridiagPad, tridiagMat, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  have hdiag_sub : ∀ (j : ℕ) (hj : j + 1 < k + 1), Z ⟨j + 1, hj⟩ ⟨j, by omega⟩ = β j := fun j hj => by
    dsimp only [Z, tridiagPad, tridiagMat, Matrix.of_apply, β]
    have hjk : j < k := by omega
    split_ifs <;> first | rfl | omega
  -- Monic polynomial bottom entry equals `∏_{j < s} b_j`
  have hprod_eq : ∏ j ∈ Finset.range sd.s, β j = ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ := by
    rw [← Fin.prod_univ_eq_prod_range β sd.s]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [β]
    split_ifs with hjk
    · rfl
    · exfalso; exact hjk (lt_of_lt_of_le j.2 hks)
  have hprod_pos : 0 < ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ :=
    Finset.prod_pos fun j _ => hb_pos j
  have hp_entry : p_vec ⟨sd.s, by omega⟩ = ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ := by
    have hsum : minPoly sd = Polynomial.X ^ sd.s +
        ∑ d ∈ Finset.range sd.s, Polynomial.C ((minPoly sd).coeff d) * Polynomial.X ^ d := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow' (minPoly sd)
        (by rw [minPoly_natDegree]; omega : (minPoly sd).natDegree < sd.s + 1)
      rw [Finset.sum_range_succ, add_comm] at h1
      have hlead : (minPoly sd).coeff sd.s = 1 := by
        rw [← minPoly_natDegree sd]; exact (minPoly_monic sd).leadingCoeff
      rw [hlead, map_one, one_mul] at h1
      exact h1
    have hlower : ∀ d ∈ Finset.range sd.s, ((Z ^ d) *ᵥ e₀) ⟨sd.s, by omega⟩ = 0 := fun d hd =>
      (tridiag_monic_poly_bottom_entry Z β hsub hdiag_sub d (by have := Finset.mem_range.mp hd; omega)).1
        ⟨sd.s, by omega⟩ (Finset.mem_range.mp hd)
    have htop := (tridiag_monic_poly_bottom_entry Z β hsub hdiag_sub sd.s (by omega)).2
    dsimp only [p_vec]
    rw [hsum, map_add, map_sum, Matrix.add_mulVec, Pi.add_apply]
    have hrest0 : ((∑ d ∈ Finset.range sd.s,
        Polynomial.aeval Z (Polynomial.C ((minPoly sd).coeff d) * Polynomial.X ^ d)) *ᵥ e₀)
        ⟨sd.s, by omega⟩ = 0 := by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.smul_mulVec, Pi.smul_apply, hlower d hd, smul_zero]
    rw [hrest0, add_zero, map_pow, Polynomial.aeval_X]
    exact htop.trans hprod_eq
  have hprod_le_norm : ∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩ ≤
      ‖(WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    have hsq : (∏ j : Fin sd.s, b ⟨j.1, lt_of_lt_of_le j.2 hks⟩) ^ 2 ≤
        ‖(WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 := by
      rw [norm_toLp_sq, dotProduct_self_eq_sum_sq, ← hp_entry]
      exact Finset.single_le_sum (f := fun r : Fin (k + 1) => (p_vec r) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨sd.s, by omega⟩ : Fin (k + 1)))
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  -- Apply `theorem_minpoly_lb_general` with `V₀ = col(e₀)` (`p₁ = 1`)
  set V₀ : Matrix (Fin (k + 1)) (Fin 1) ℝ := Matrix.of fun r _ => e₀ r
  have hV₀ : V₀ᵀ * V₀ = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [Matrix.mul_apply, V₀, e₀, Pi.single_apply]
  have hsupp : ∀ d : ℕ, d < sd.s → ∀ (r : Fin (k + 1)) (j : Fin 1), k ≤ r.1 →
      ((Z ^ d) * V₀) r j = 0 := by
    intro d hd r j hr
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    have heq : ((Z ^ d) * V₀) r 0 = ((Z ^ d) *ᵥ e₀) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V₀]
    rw [heq]
    exact (tridiag_monic_poly_bottom_entry Z β hsub hdiag_sub d (by omega)).1 r (by omega)
  obtain ⟨hgen_le, hgen_pos⟩ := theorem_minpoly_lb_general R hZ_agree hV₀ hsupp
  have hnorm_eq : ‖(WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1)))‖ =
      ‖Polynomial.aeval Z (minPoly sd) * V₀‖ := by
    rw [← matCLM_norm]
    apply le_antisymm
    · have h1 := (matCLM (Polynomial.aeval Z (minPoly sd) * V₀)).le_opNorm
        (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))
      have hunit : ‖(WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 ^ 2 := by
          rw [norm_toLp_sq]; simp [dotProduct]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have happ : matCLM (Polynomial.aeval Z (minPoly sd) * V₀)
          (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) = WithLp.toLp 2 p_vec := by
        ext r; simp [matCLM_apply, p_vec, Matrix.mulVec, dotProduct, Matrix.mul_apply, V₀]
      rwa [happ, hunit, mul_one] at h1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      have happ : matCLM (Polynomial.aeval Z (minPoly sd) * V₀) x =
          (x.ofLp 0) • (WithLp.toLp 2 p_vec : EuclideanSpace ℝ (Fin (k + 1))) := by
        ext r; simp [matCLM_apply, p_vec, Matrix.mulVec, dotProduct, Matrix.mul_apply, V₀]
        ring
      have hnx : |x.ofLp 0| = ‖x‖ := by
        have hsq : |x.ofLp 0| ^ 2 = ‖x‖ ^ 2 := by
          rw [sq_abs, norm_sq_eq_dotProduct]; simp [dotProduct, sq]
        exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
      rw [happ, norm_smul, Real.norm_eq_abs, hnx, mul_comm]
  rw [hnorm_eq]
  exact ⟨hprod_pos, hnorm_eq ▸ hprod_le_norm, hgen_le,
    hgen_pos (lt_of_lt_of_le hprod_pos (hnorm_eq ▸ hprod_le_norm))⟩

end TheoremMinPolyLB

section RemarkGreenbaumCluster

/-- **Remark 4.3 (`rem:greenbaum-cluster`, separation from Greenbaum's tridiagonal-only cluster model)**:
If an orthogonal cluster spectral projection `E_i_A` of `A_op` satisfies cluster alignment
`D ∘ E_i_A = Π_i ∘ D` and the spectral gap lower bound
`(γ_i - α) ‖(1 - E_i_A) ψ‖ ≤ ‖(1 - E_i_A) ((A_op - θ I) ψ)‖` (`γ_i > α`), then for `x = D ψ`
and `ζ = ‖(A_op - θ I) ψ‖`:
`‖(1 - Π_i) x‖ ≤ ‖D‖ ζ / (γ_i - α)`,
and whenever `0 < ‖(1 - Π_i) x‖` and `0 < ζ`,
`(γ_i - α) ‖(1 - Π_i) x‖ / ζ ≤ ‖D‖`. -/
theorem remark_greenbaum_cluster {N : ℕ}
    (P_i : Matrix (Fin N) (Fin N) ℝ)
    (D : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N))
    (A_op E_i_A : SheetSpace N →L[ℝ] SheetSpace N)
    (hE_norm : ‖(1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A‖ ≤ 1)
    (halign : D.comp E_i_A = (matCLM P_i).comp D)
    {θ γ_i α : ℝ} (hgap : α < γ_i) (ψ : SheetSpace N)
    (hlb : (γ_i - α) * ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ‖ ≤
      ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ((A_op - θ • 1) ψ)‖) :
    let x := D ψ
    let ζ := ‖(A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖
    ‖matCLM (1 - P_i) x‖ ≤ ‖D‖ * ζ / (γ_i - α) ∧
    (0 < ζ → (γ_i - α) * ‖matCLM (1 - P_i) x‖ / ζ ≤ ‖D‖) := by
  intro x ζ
  have hpos : 0 < γ_i - α := sub_pos.mpr hgap
  have hcomp : (matCLM (1 - P_i)).comp D = D.comp (1 - E_i_A) := by
    rw [matCLM_sub, matCLM_one, ContinuousLinearMap.sub_comp, clm_one_comp,
      ContinuousLinearMap.comp_sub, clm_comp_one, halign]
  have h1 : ‖matCLM (1 - P_i) x‖ ≤ ‖D‖ * ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ‖ := by
    have hx : matCLM (1 - P_i) x = D (((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ) :=
      congrArg (fun f => f ψ) hcomp
    rw [hx]; exact D.le_opNorm _
  have h2 : ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ‖ ≤ ζ / (γ_i - α) := by
    rw [le_div_iff₀ hpos, mul_comm]
    calc (γ_i - α) * ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ‖
        ≤ ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ((A_op - θ • 1) ψ)‖ := hlb
      _ ≤ ‖(1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A‖ * ζ :=
          ((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A).le_opNorm _
      _ ≤ 1 * ζ := mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _)
      _ = ζ := one_mul _
  have hmain : ‖matCLM (1 - P_i) x‖ ≤ ‖D‖ * ζ / (γ_i - α) := by
    calc ‖matCLM (1 - P_i) x‖
        ≤ ‖D‖ * ‖((1 : SheetSpace N →L[ℝ] SheetSpace N) - E_i_A) ψ‖ := h1
      _ ≤ ‖D‖ * (ζ / (γ_i - α)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg D)
      _ = ‖D‖ * ζ / (γ_i - α) := (mul_div_assoc _ _ _).symm
  refine ⟨hmain, fun hζ => ?_⟩
  rw [div_le_iff₀ hζ]
  have := (le_div_iff₀ hpos).mp hmain
  linarith

/-- **Remark 4.3 (`rem:greenbaum-cluster`, block-commuting derivation of the off-band lower bound)**:
When `A_op = A₀ + α B` (`α ≥ 0`, `‖B‖ ≤ 1`) commutes with the core eigenprojection
`E_i^{(0)} = sheetMap (sd.proj i)` and `D ∘ E_i^{(0)} = Π_i ∘ D`, any spectral separation
`γ_i ≤ |λ_j - θ|` (`j ≠ i`) with `α < γ_i` directly implies the off-band residual lower bound
`(γ_i - α) ‖(1 - E_i^{(0)}) ψ‖ ≤ ‖(1 - E_i^{(0)}) ((A_op - θ I) ψ)‖`, and hence both bounds of
`remark_greenbaum_cluster` for `E_i^{(0)}` without assuming `hlb` as an external hypothesis.
(Identifying `E_i^{(0)}` with the perturbed interval spectral projection
`E_i(A_op) = 1_{[λ_i - α, λ_i + α]}(A_op)` additionally requires band separation `α < g_i / 2`,
as stated in the manuscript.) -/
theorem remark_greenbaum_cluster_block_commuting {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (D : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N))
    (B : SheetSpace N →L[ℝ] SheetSpace N)
    (hB_norm : ‖B‖ ≤ 1)
    (i : Fin sd.s)
    (halign : D.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D)
    (hB_comm : B.comp (sheetMap (sd.proj i)) = (sheetMap (sd.proj i)).comp B)
    {θ γ_i α : ℝ} (hα : 0 ≤ α) (hgap : α < γ_i)
    (hsep : ∀ j : Fin sd.s, j ≠ i → γ_i ≤ |sd.lam j - θ|)
    (ψ : SheetSpace N) :
    let A_op : SheetSpace N →L[ℝ] SheetSpace N := sheetMap A + α • B
    let P : SheetSpace N →L[ℝ] SheetSpace N := 1 - sheetMap (sd.proj i)
    let x := D ψ
    let ζ := ‖(A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ‖
    (γ_i - α) * ‖P ψ‖ ≤ ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ ∧
    ‖matCLM (1 - sd.proj i) x‖ ≤ ‖D‖ * ζ / (γ_i - α) ∧
    (0 < ζ → (γ_i - α) * ‖matCLM (1 - sd.proj i) x‖ / ζ ≤ ‖D‖) := by
  intro A_op P x ζ
  have hγ_nonneg : 0 ≤ γ_i := le_of_lt (lt_of_le_of_lt hα hgap)
  have hProj_P : ∀ (j : Fin sd.s) (w : SheetSpace N),
      sheetMap (sd.proj j) (P w) = if j = i then 0 else sheetMap (sd.proj j) w := by
    intro j w
    have happ : sheetMap (sd.proj j) (P w) =
        sheetMap (sd.proj j) w - ((sheetMap (sd.proj j)).comp (sheetMap (sd.proj i))) w := by
      simp [P, map_sub]
    rw [happ]
    by_cases hji : j = i
    · subst hji; rw [sd.coreProj_idem j, sub_self]; simp
    · rw [sd.coreProj_orth hji, zero_apply, sub_zero]; simp [hji]
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    have hsq : ‖P w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sd.coreProj_norm_sq_sum (P w), sd.coreProj_norm_sq_sum w]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hProj_P j w]
      split_ifs
      · simp
      · exact le_rfl
    nlinarith [norm_nonneg (P w), norm_nonneg w]
  have hA_comm_Ei : (sheetMap (sd.proj i)).comp (sheetMap A) =
      (sheetMap A).comp (sheetMap (sd.proj i)) := by
    rw [sheetMap_comp, sheetMap_comp]
    congr 1
    have hL : sd.proj i * A = sd.lam i • sd.proj i := by
      calc sd.proj i * A
          = sd.proj i * ∑ j : Fin sd.s, sd.lam j • sd.proj j :=
              congrArg (fun M => sd.proj i * M) sd.hA_eq
        _ = ∑ j : Fin sd.s, sd.proj i * (sd.lam j • sd.proj j) := Matrix.mul_sum _ _ _
        _ = sd.lam i • sd.proj i := by
              rw [Finset.sum_eq_single i]
              · rw [Matrix.mul_smul, sd.hproj_idem i]
              · intro j _ hji; rw [Matrix.mul_smul, sd.hproj_orth i j hji.symm, smul_zero]
              · simp
    have hR : A * sd.proj i = sd.lam i • sd.proj i := by
      calc A * sd.proj i
          = (∑ j : Fin sd.s, sd.lam j • sd.proj j) * sd.proj i :=
              congrArg (fun M => M * sd.proj i) sd.hA_eq
        _ = ∑ j : Fin sd.s, (sd.lam j • sd.proj j) * sd.proj i := Matrix.sum_mul _ _ _
        _ = sd.lam i • sd.proj i := by
              rw [Finset.sum_eq_single i]
              · rw [Matrix.smul_mul, sd.hproj_idem i]
              · intro j _ hji; rw [Matrix.smul_mul, sd.hproj_orth j i hji, smul_zero]
              · simp
    exact hL.trans hR.symm
  have hP_comm_Aop : P.comp (A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) =
      (A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp P := by
    ext1 w
    have h1 : (sheetMap (sd.proj i)) (sheetMap A w) = sheetMap A (sheetMap (sd.proj i) w) :=
      congrArg (fun f => f w) hA_comm_Ei
    have h2 : (sheetMap (sd.proj i)) (B w) = B (sheetMap (sd.proj i) w) :=
      (congrArg (fun f => f w) hB_comm).symm
    simp only [P, A_op, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      one_apply_eq_self, map_sub, map_add, map_smul, h1, h2, smul_sub]
    abel
  set z : SheetSpace N := P ψ
  have hcore_lb : γ_i * ‖z‖ ≤ ‖(sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ := by
    have hsq : (γ_i * ‖z‖) ^ 2 ≤
        ‖(sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ^ 2 := by
      rw [mul_pow, sd.coreProj_norm_sq_sum z, Finset.mul_sum, sd.coreOp_sub_smul_norm_sq θ z]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have h0 : sheetMap (sd.proj j) z = 0 := by simpa [z] using hProj_P j ψ
        simp [h0]
      · have hle : γ_i ^ 2 ≤ (sd.lam j - θ) ^ 2 := by
          rw [← sq_abs (sd.lam j - θ)]
          exact pow_le_pow_left₀ hγ_nonneg (hsep j hji) 2
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    nlinarith [mul_nonneg hγ_nonneg (norm_nonneg z),
      norm_nonneg ((sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z)]
  have hsplit : (sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z =
      P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ) - α • B z := by
    have hcomm : P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ) =
        (A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z :=
      congrArg (fun f => f ψ) hP_comm_Aop
    rw [hcomm]
    simp only [A_op, sub_apply, add_apply, smul_apply, one_apply_eq_self]
    abel
  have htri : ‖(sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ≤
      ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + α * ‖z‖ := by
    calc ‖(sheetMap A - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖
        = ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ) - α • B z‖ := by rw [hsplit]
      _ ≤ ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + ‖α • B z‖ :=
          norm_sub_le _ _
      _ = ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + α * ‖B z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      _ ≤ ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + α * (1 * ‖z‖) := by
          have hBz : ‖B z‖ ≤ 1 * ‖z‖ := (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg z))
          linarith [mul_le_mul_of_nonneg_left hBz hα]
      _ = ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + α * ‖z‖ := by ring
  have hlb : (γ_i - α) * ‖P ψ‖ ≤
      ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ := by
    have : γ_i * ‖z‖ ≤ ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖ + α * ‖z‖ :=
      hcore_lb.trans htri
    simpa [z] using (by linarith : (γ_i - α) * ‖z‖ ≤ ‖P ((A_op - θ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ψ)‖)
  have hrem := remark_greenbaum_cluster (sd.proj i) D A_op (sheetMap (sd.proj i))
    hP_norm halign hgap ψ hlb
  exact ⟨hlb, hrem.1, hrem.2⟩

end RemarkGreenbaumCluster

end

end BackwardError
