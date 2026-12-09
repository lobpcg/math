module

public import BackwardError.MinimalLift

/-!
# Corollary 3.3: Exact-`α_opt` and Strict-`α` Continuous-Spectrum Tail Realizations

This module formalizes Corollary 3.3 (`cor:cont-spec`, eq. (3.3), Appendix A pp. 19–20) of
*Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost
Clusters* on the genuine infinite-dimensional Hilbert space `SheetSpace N = ℓ²(ℕ) ⊗ ℝ^N`:

- Uncoupled reducing tail shift `S_tail`, symmetric cosine operator `T_tail = ½(S_tail + S_tail*)`
  (`‖T_tail‖ ≤ 1`), and **Corollary 3.3(i)** (`corollary_cont_spec_uncoupled`), establishing
  admissibility, `‖B_cont‖ = 1`, `spec(A_cont) ⊆ Λ_{α_opt}`, and finite-dimensional Krylov
  invariance of `φ_1`.
- **Corollary 3.3(ii) Necessity** (`corollary_cont_spec_necessity`): every self-adjoint
  `Δ` on `SheetSpace N` satisfying `Δ Φ_k = -col(E, 0)` and `‖Δ‖ ≤ α_opt` obeys the exact
  Schur-complement pinch `±(Z - N_0 G N_0ᵀ) ⪯ α_opt (I - N_0 N_0ᵀ)` on `H_k^⊥`, hence agrees
  with `Δ_opt` on the saturation subspace `S_sat = H_k ⊕ ker(Ω_0)`; consequently `K_0 ⊆ S_sat`
  forces `(A_0 + Δ)^ℓ φ_1 = B_opt^ℓ φ_1 ∈ K_0` for all `ℓ ≥ 0`.
- **Corollary 3.3(ii) Sufficiency** (`corollary_cont_spec_coupled` & `coupled_resolvent_identity`):
  when `K_0 ⊈ S_sat`, rank-2 coupling `ω (h_coup χ* + χ h_coup*)` with `χ = Ω_0 P_{H_rem} v_d ≠ 0`
  yields an admissible realization of exact norm `α_opt` (`‖B_coup‖ = 1`) for both sub-critical
  tail width `α_tail < α_opt` and full width `α_tail = α_opt` (under finite endpoint inverse
  moments), together with the exact Schur-complement / Sherman–Morrison resolvent formula and
  the transformed Stieltjes AC density positivity identity.
- **Strict-`α > α_opt` Restoration** (`corollary_cont_spec_strict_alpha`): for any `α > α_opt`,
  `N_αᵀ N_α ⪯ (α_opt² / α²) I` yields `c_α = 1 - α_opt² / α² > 0` and restores admissible
  coupling for any unit vector `χ_fin ∈ H_rem` (including `φ_m` in the scalar case and any
  unit `φ_end ∈ ran(Φ_{opt,[m]})` in the variable-block case).

*(Record note — see `BackwardError.lean`, "Remaining Formalization Gaps in Lean (Not Paper Errors)":
linking arbitrary prescribed tail probability measures `{μ_i}` to a concrete `L²(Λ_tail, w(t) dt)`
Jacobi realization with `C_eff = ∑ ξ_i² C_{μ_i}`, complexifying the upper-half-plane resolvent of
`A_coup`, proving Weyl's essential-spectrum invariance `σ_ess(A_coup) = ⋃ (λ_i + α_tail supp μ_i)`
for coupled finite-rank perturbations, establishing a.e. non-tangential Stieltjes boundary limits
for the same-operator Borel spectral measure of `φ_1`, and deducing `φ_1 ∉ H_pp(A_coup)` and
exact scalar/block Lanczos nontermination remain for future Mathlib/Lean spectral-measure work.)*
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal
open Matrix ContinuousLinearMap

namespace BackwardError

noncomputable section

section TailOperators

/-- Helper: value of the tail projection `P_tail` zeroing out sheets `b < m`. -/
def tailProjVal (m N : ℕ) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => if b < m then 0 else z b,
    sheet_memℓp_of_bound (C := 1) _ z fun b => by
      rw [one_mul]; split_ifs <;> simp⟩

/-- Orthogonal projection onto the infinite tail `H_tail = ℓ²({m, m+1, …}) ⊗ ℝ^N`. -/
def tailProj (m N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := tailProjVal m N
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change (if b < m then 0 else (x + y) b) =
          (if b < m then 0 else x b) + (if b < m then 0 else y b)
        rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change (if b < m then 0 else (c • x) b) = c • (if b < m then 0 else x b)
        rw [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp }
    1
    (fun z => by
      rw [one_mul]
      have hsq : ‖tailProjVal m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun b => ?_)
          (sheet_summable_norm_sq _) (sheet_summable_norm_sq z)
        change ‖(if b < m then 0 else z b)‖ ^ 2 ≤ ‖z b‖ ^ 2
        split_ifs <;> simp
      exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z))

lemma tailProj_apply (m N : ℕ) (z : SheetSpace N) (b : ℕ) :
    tailProj m N z b = if b < m then 0 else z b := rfl

lemma tailProj_selfAdj (m N : ℕ) (x y : SheetSpace N) :
    ⟪tailProj m N x, y⟫_ℝ = ⟪x, tailProj m N y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun b => ?_
  rw [tailProj_apply, tailProj_apply]
  split_ifs <;> simp

lemma tailProj_comp_sheetEmbed (m N : ℕ) :
    (tailProj m N).comp (sheetEmbed m N) = 0 := by
  ext1 x
  refine lp.ext (funext fun b => ?_)
  change tailProj m N (sheetEmbed m N x) b = 0
  rw [tailProj_apply, sheetEmbed_apply]
  split_ifs <;> rfl

lemma sheetEmbed_adjoint_comp_tailProj (m N : ℕ) :
    (sheetEmbed m N).adjoint.comp (tailProj m N) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (tailProj_comp_sheetEmbed m N)
  rw [ContinuousLinearMap.adjoint_comp, map_zero] at h
  have hta : (tailProj m N).adjoint = tailProj m N := by
    ext1 x; refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, tailProj_selfAdj]
  rwa [hta] at h

lemma sheetEmbed_proj_add_tailProj (m N : ℕ) :
    (sheetEmbed m N).comp (sheetEmbed m N).adjoint + tailProj m N = 1 := by
  ext1 z
  refine lp.ext (funext fun b => ?_)
  change (sheetEmbed m N ((sheetEmbed m N).adjoint z)) b + (tailProj m N z) b = z b
  rw [sheetEmbed_apply, tailProj_apply]
  split_ifs with h
  · rw [add_zero]
    ext i
    have hinner : ⟪(sheetEmbed m N).adjoint z,
        WithLp.toLp 2 (Pi.single ((⟨b, h⟩ : Fin m), i) (1 : ℝ))⟫_ℝ =
        ⟪z, sheetEmbed m N (WithLp.toLp 2 (Pi.single ((⟨b, h⟩ : Fin m), i) (1 : ℝ)))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have hL : ⟪(sheetEmbed m N).adjoint z,
        WithLp.toLp 2 (Pi.single ((⟨b, h⟩ : Fin m), i) (1 : ℝ))⟫_ℝ =
        ((sheetEmbed m N).adjoint z).ofLp ((⟨b, h⟩ : Fin m), i) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single ((⟨b, h⟩ : Fin m), i)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    have hR : ⟪z, sheetEmbed m N (WithLp.toLp 2 (Pi.single ((⟨b, h⟩ : Fin m), i) (1 : ℝ)))⟫_ℝ =
        (z b).ofLp i := by
      rw [lp.inner_eq_tsum, tsum_eq_single b]
      · rw [sheetEmbed_apply]
        split_ifs
        · rw [PiLp.inner_apply, Finset.sum_eq_single i]
          · simp
          · intro r _ hr; simp [hr]
          · simp
      · intro b' hb'
        rw [sheetEmbed_apply]
        split_ifs with hb'm
        · rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : ((⟨b', hb'm⟩ : Fin m), r) ≠ ((⟨b, h⟩ : Fin m), i) := by
            intro heq; exact hb' (congrArg (fun p : Fin m × Fin N => (p.1 : ℕ)) heq)
          simp [hne]
        · simp
    rw [← hL, hinner, hR]
  · rw [zero_add]

lemma tailProj_norm_le_one (m N : ℕ) : ‖tailProj m N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  have hsq : ‖tailProj m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun b => ?_)
      (sheet_summable_norm_sq _) (sheet_summable_norm_sq z)
    rw [tailProj_apply]; split_ifs <;> simp
  exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z)

lemma tailProj_comp_tailProj (m N : ℕ) :
    (tailProj m N).comp (tailProj m N) = tailProj m N := by
  ext1 z
  refine lp.ext (funext fun b => ?_)
  change tailProj m N (tailProj m N z) b = tailProj m N z b
  rw [tailProj_apply, tailProj_apply]
  split_ifs <;> rfl

/-- Helper: unilateral tail shift `(S_tail z) b = if b < m then 0 else z (b + 1)`. -/
def tailShiftVal (m N : ℕ) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => if b < m then 0 else z (b + 1), by
    change Memℓp (fun b => if b < m then 0 else z (b + 1)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hshift : Summable (fun b : ℕ => ‖z (b + 1)‖ ^ 2) :=
      (summable_nat_add_iff 1).mpr (sheet_summable_norm_sq z)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) hshift
    split_ifs <;> simp⟩

/-- Unilateral tail shift `S_tail ⊗ I_N` on `SheetSpace N`. -/
def tailShift (m N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := tailShiftVal m N
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change (if b < m then 0 else (x + y) (b + 1)) =
          (if b < m then 0 else x (b + 1)) + (if b < m then 0 else y (b + 1))
        rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change (if b < m then 0 else (c • x) (b + 1)) = c • (if b < m then 0 else x (b + 1))
        rw [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp }
    1
    (fun z => by
      rw [one_mul]
      have hsq : ‖tailShiftVal m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
        have h1 : ∑' b : ℕ, ‖tailShiftVal m N z b‖ ^ 2 ≤ ∑' b : ℕ, ‖z (b + 1)‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun b => ?_)
            (sheet_summable_norm_sq _) ((summable_nat_add_iff 1).mpr (sheet_summable_norm_sq z))
          change ‖(if b < m then 0 else z (b + 1))‖ ^ 2 ≤ ‖z (b + 1)‖ ^ 2
          split_ifs <;> simp
        have h2 : ∑' b : ℕ, ‖z (b + 1)‖ ^ 2 ≤ ∑' b : ℕ, ‖z b‖ ^ 2 := by
          rw [Summable.tsum_eq_zero_add (sheet_summable_norm_sq z)]
          linarith [sq_nonneg ‖z 0‖]
        exact h1.trans h2
      exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z))

/-- Helper: adjoint unilateral tail shift `(S_tail* z) b = if b ≤ m then 0 else z (b - 1)`. -/
def tailShiftAdjVal (m N : ℕ) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => if b ≤ m then 0 else z (b - 1), by
    change Memℓp (fun b => if b ≤ m then 0 else z (b - 1)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (sheet_summable_norm_sq z)
    simp only [Nat.add_sub_cancel]
    split_ifs <;> simp⟩

/-- Adjoint unilateral tail shift `S_tail* ⊗ I_N` on `SheetSpace N`. -/
def tailShiftAdj (m N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := tailShiftAdjVal m N
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change (if b ≤ m then 0 else (x + y) (b - 1)) =
          (if b ≤ m then 0 else x (b - 1)) + (if b ≤ m then 0 else y (b - 1))
        rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        refine lp.ext (funext fun b => ?_)
        change (if b ≤ m then 0 else (c • x) (b - 1)) = c • (if b ≤ m then 0 else x (b - 1))
        rw [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp }
    1
    (fun z => by
      rw [one_mul]
      have hsq : ‖tailShiftAdjVal m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
        have hs := sheet_summable_norm_sq (tailShiftAdjVal m N z)
        rw [Summable.tsum_eq_zero_add hs]
        have h0 : ‖tailShiftAdjVal m N z 0‖ ^ 2 = 0 := by
          change ‖if 0 ≤ m then (0 : EuclideanSpace ℝ (Fin N)) else z (0 - 1)‖ ^ 2 = 0
          simp
        rw [h0, zero_add]
        refine Summable.tsum_le_tsum (fun b => ?_)
          ((summable_nat_add_iff 1).mpr hs) (sheet_summable_norm_sq z)
        change ‖if b + 1 ≤ m then (0 : EuclideanSpace ℝ (Fin N)) else z b‖ ^ 2 ≤ ‖z b‖ ^ 2
        split_ifs <;> simp
      exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z))

lemma tailShift_apply (m N : ℕ) (z : SheetSpace N) (b : ℕ) :
    tailShift m N z b = if b < m then 0 else z (b + 1) := rfl

lemma tailShiftAdj_apply (m N : ℕ) (z : SheetSpace N) (b : ℕ) :
    tailShiftAdj m N z b = if b ≤ m then 0 else z (b - 1) := rfl

lemma tailShift_inner_eq_tailShiftAdj (m N : ℕ) (x y : SheetSpace N) :
    ⟪tailShift m N x, y⟫_ℝ = ⟪x, tailShiftAdj m N y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsR : Summable (fun b : ℕ => ⟪x b, tailShiftAdj m N y b⟫_ℝ) :=
    lp.summable_inner (𝕜 := ℝ) x (tailShiftAdj m N y)
  rw [Summable.tsum_eq_zero_add hsR]
  have h0 : ⟪x 0, tailShiftAdj m N y 0⟫_ℝ = 0 := by
    rw [tailShiftAdj_apply]; simp
  rw [h0, zero_add]
  refine tsum_congr fun b => ?_
  rw [tailShift_apply, tailShiftAdj_apply]
  have hiff : b + 1 ≤ m ↔ b < m := Nat.succ_le_iff
  simp only [hiff, Nat.add_sub_cancel]
  split_ifs <;> simp

/-- Symmetric tail cosine operator `T_tail ⊗ I_N = ½ (S_tail + S_tail*) ⊗ I_N` (Cor. 3.3(i)). -/
def tailCosine (m N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  (2⁻¹ : ℝ) • (tailShift m N + tailShiftAdj m N)

lemma tailCosine_selfAdj (m N : ℕ) (x y : SheetSpace N) :
    ⟪tailCosine m N x, y⟫_ℝ = ⟪x, tailCosine m N y⟫_ℝ := by
  have hsym : ⟪tailShiftAdj m N x, y⟫_ℝ = ⟪x, tailShift m N y⟫_ℝ := by
    rw [real_inner_comm, ← tailShift_inner_eq_tailShiftAdj, real_inner_comm]
  dsimp only [tailCosine]
  change ⟪(2⁻¹ : ℝ) • (tailShift m N x + tailShiftAdj m N x), y⟫_ℝ =
    ⟪x, (2⁻¹ : ℝ) • (tailShift m N y + tailShiftAdj m N y)⟫_ℝ
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_add_right,
    tailShift_inner_eq_tailShiftAdj, hsym, add_comm]

lemma tailCosine_norm_le_one (m N : ℕ) : ‖tailCosine m N‖ ≤ 1 := by
  have h1 : ‖tailShift m N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    have hsq : ‖tailShift m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
      have h1' : ∑' b : ℕ, ‖tailShift m N z b‖ ^ 2 ≤ ∑' b : ℕ, ‖z (b + 1)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun b => ?_)
          (sheet_summable_norm_sq _) ((summable_nat_add_iff 1).mpr (sheet_summable_norm_sq z))
        rw [tailShift_apply]; split_ifs <;> simp
      have h2' : ∑' b : ℕ, ‖z (b + 1)‖ ^ 2 ≤ ∑' b : ℕ, ‖z b‖ ^ 2 := by
        rw [Summable.tsum_eq_zero_add (sheet_summable_norm_sq z)]
        linarith [sq_nonneg ‖z 0‖]
      exact h1'.trans h2'
    exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z)
  have h2 : ‖tailShiftAdj m N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    have hsq : ‖tailShiftAdj m N z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
      have hs := sheet_summable_norm_sq (tailShiftAdj m N z)
      rw [Summable.tsum_eq_zero_add hs]
      have h0 : ‖tailShiftAdj m N z 0‖ ^ 2 = 0 := by rw [tailShiftAdj_apply]; simp
      rw [h0, zero_add]
      refine Summable.tsum_le_tsum (fun b => ?_)
        ((summable_nat_add_iff 1).mpr hs) (sheet_summable_norm_sq z)
      rw [tailShiftAdj_apply]; simp only [Nat.add_sub_cancel]; split_ifs <;> simp
    exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg z)
  dsimp only [tailCosine]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  calc (2⁻¹ : ℝ) * ‖tailShift m N + tailShiftAdj m N‖
      ≤ 2⁻¹ * (‖tailShift m N‖ + ‖tailShiftAdj m N‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2⁻¹ * (1 + 1) := by linarith
    _ = 1 := by norm_num

lemma tailCosine_comp_sheetEmbed (m N : ℕ) :
    (tailCosine m N).comp (sheetEmbed m N) = 0 := by
  ext1 x
  refine lp.ext (funext fun b => ?_)
  change (2⁻¹ : ℝ) • ((tailShift m N (sheetEmbed m N x)) b +
    (tailShiftAdj m N (sheetEmbed m N x)) b) = 0
  rw [tailShift_apply, tailShiftAdj_apply]
  have h1 : (if b < m then (0 : EuclideanSpace ℝ (Fin N)) else (sheetEmbed m N x) (b + 1)) = 0 := by
    split_ifs with h
    · rfl
    · rw [sheetEmbed_apply]; simp [show ¬ (b + 1 < m) by omega]
  have h2 : (if b ≤ m then (0 : EuclideanSpace ℝ (Fin N)) else (sheetEmbed m N x) (b - 1)) = 0 := by
    split_ifs with h
    · rfl
    · rw [sheetEmbed_apply]; simp [show ¬ (b - 1 < m) by omega]
  rw [h1, h2, add_zero, smul_zero]

lemma sheetEmbed_adjoint_comp_tailCosine (m N : ℕ) :
    (sheetEmbed m N).adjoint.comp (tailCosine m N) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (tailCosine_comp_sheetEmbed m N)
  rw [ContinuousLinearMap.adjoint_comp, map_zero] at h
  have hta : (tailCosine m N).adjoint = tailCosine m N := by
    ext1 x; refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, tailCosine_selfAdj]
  rwa [hta] at h

/-- Helper: norm of an orthogonal direct sum `T_fin ⊕ T_tail` is bounded by `max ‖T_fin‖ ‖T_tail‖`. -/
lemma directSum_opNorm_le (m : ℕ) {N : ℕ} (T_fin T_tail : SheetSpace N →L[ℝ] SheetSpace N)
    {C : ℝ} (hC : 0 ≤ C)
    (hfin_supp : (tailProj m N).comp T_fin = 0)
    (hfin_dom : T_fin.comp (tailProj m N) = 0)
    (htail_supp : (sheetEmbed m N).adjoint.comp T_tail = 0)
    (htail_dom : T_tail.comp (sheetEmbed m N) = 0)
    (hfin_norm : ‖T_fin‖ ≤ C) (htail_norm : ‖T_tail‖ ≤ C) :
    ‖T_fin + T_tail‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  set z_fin := (sheetEmbed m N) ((sheetEmbed m N).adjoint z)
  set z_tail := tailProj m N z
  have hz_split : z_fin + z_tail = z := by
    have h := congrArg (fun f => f z) (sheetEmbed_proj_add_tailProj m N)
    simpa [z_fin, z_tail] using h
  have hT_apply : (T_fin + T_tail) z = T_fin z_fin + T_tail z_tail := by
    have h1 : T_fin z = T_fin z_fin := by
      conv_lhs => rw [← hz_split]
      rw [map_add]
      have hz0 : T_fin z_tail = 0 := by
        have h := congrArg (fun f => f z) hfin_dom; simpa [z_tail] using h
      rw [hz0, add_zero]
    have h2 : T_tail z = T_tail z_tail := by
      conv_lhs => rw [← hz_split]
      rw [map_add]
      have hz0 : T_tail z_fin = 0 := by
        have h := congrArg (fun f => f ((sheetEmbed m N).adjoint z)) htail_dom
        simpa [z_fin] using h
      rw [hz0, zero_add]
    change T_fin z + T_tail z = _
    rw [h1, h2]
  have horth_out : ⟪T_fin z_fin, T_tail z_tail⟫_ℝ = 0 := by
    have h1 : T_fin z_fin = (sheetEmbed m N) ((sheetEmbed m N).adjoint (T_fin z_fin)) := by
      have h := congrArg (fun f => f (T_fin z_fin)) (sheetEmbed_proj_add_tailProj m N)
      have htp : tailProj m N (T_fin z_fin) = 0 := by
        have ht := congrArg (fun f => f z_fin) hfin_supp; simpa using ht
      rw [add_apply, ContinuousLinearMap.comp_apply, htp, add_zero, one_apply_eq_self] at h
      exact h.symm
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right]
    have h0 : (sheetEmbed m N).adjoint (T_tail z_tail) = 0 := by
      have ht := congrArg (fun f => f z_tail) htail_supp; simpa using ht
    rw [h0, inner_zero_right]
  have horth_in : ⟪z_fin, z_tail⟫_ℝ = 0 := by
    dsimp only [z_fin, z_tail]
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have h0 : (sheetEmbed m N).adjoint (tailProj m N z) = 0 := by
      have ht := congrArg (fun f => f z) (sheetEmbed_adjoint_comp_tailProj m N); simpa using ht
    rw [h0, inner_zero_right]
  have hsq : ‖(T_fin + T_tail) z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [hT_apply, norm_add_sq_real, horth_out, mul_zero, add_zero]
    have hzsq : ‖z‖ ^ 2 = ‖z_fin‖ ^ 2 + ‖z_tail‖ ^ 2 := by
      conv_lhs => rw [← hz_split]
      rw [norm_add_sq_real, horth_in, mul_zero, add_zero]
    have h1 : ‖T_fin z_fin‖ ≤ C * ‖z_fin‖ :=
      (T_fin.le_opNorm z_fin).trans (mul_le_mul_of_nonneg_right hfin_norm (norm_nonneg _))
    have h2 : ‖T_tail z_tail‖ ≤ C * ‖z_tail‖ :=
      (T_tail.le_opNorm z_tail).trans (mul_le_mul_of_nonneg_right htail_norm (norm_nonneg _))
    have h1s : ‖T_fin z_fin‖ ^ 2 ≤ C ^ 2 * ‖z_fin‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2; linarith [mul_pow C ‖z_fin‖ 2]
    have h2s : ‖T_tail z_tail‖ ^ 2 ≤ C ^ 2 * ‖z_tail‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2; linarith [mul_pow C ‖z_tail‖ 2]
    rw [mul_pow, hzsq]; linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg z))

end TailOperators

section CorollaryContSpecPart1

/-- **Corollary 3.3(i) (`cor:cont-spec`, uncoupled continuous-spectrum tail)**:
Retaining `(U_+, U, E, Δ_opt, Φ_opt, D_opt, α_opt)` from Theorem 3.1 with `α_opt = ‖E‖ > 0`,
adding the uncoupled tail cosine perturbation `α_opt • (T_tail ⊗ I_N)` on unused sheets `b ≥ m`
yields an admissible realization `(B_cont, Φ_opt, D_opt)` with `‖B_cont‖ = 1`,
`spec(A_cont) ⊆ Λ_{α_opt}`, and exact finite-dimensional Krylov invariance
`A_cont^ℓ (sheetEmbed m N v) = sheetEmbed m N (B_opt^ℓ v)` for every `ℓ ≥ 0` and `v ∈ H_fin`. -/
theorem corollary_cont_spec_uncoupled {m N M_k M : ℕ} (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (hα_pos : 0 < ‖coreMatrix m A * (stackedLift m Q R * prefixIncl hM) -
      stackedLift m Q R * T_under‖) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_opt := davisDelta U E hG ‖E‖
    let B_opt_mat := coreMatrix m A + Δ_opt
    let α_opt := ‖E‖
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let B_cont : SheetSpace N →L[ℝ] SheetSpace N :=
      α_opt⁻¹ • sheetPadOp Δ_opt + tailCosine m N
    ∃ (real : LiftedRealization hM sd T_under Q α_opt),
      real.B = B_cont ∧ real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      ‖B_cont‖ = 1 ∧
      (∀ μ ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α_opt) ∧
      (∀ (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin m × Fin N)),
        (real.op ^ ℓ) (sheetEmbed m N v) = sheetEmbed m N ((matCLM B_opt_mat ^ ℓ) v)) := by
  intro U_plus U E hU_plus hG Δ_opt B_opt_mat α_opt Φ_opt J_opt D_opt B_cont
  obtain ⟨real0, hB0, hΦ0, hD0, hαB0, _, _, _, _, _⟩ :=
    theorem_minimal_Q hm hN hM sd hTk hGram hR
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, _, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  have hΔ_norm : ‖Δ_opt‖ = α_opt := (davisDelta_optimal hU_iso hG).2
  have hfin_norm : ‖α_opt⁻¹ • sheetPadOp Δ_opt‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), sheetPadOp_norm, hΔ_norm,
      inv_mul_cancel₀ hα_pos.ne']
  have hB_sa : ∀ x y : SheetSpace N, ⟪B_cont x, y⟫_ℝ = ⟪x, B_cont y⟫_ℝ := by
    intro x y
    dsimp only [B_cont]
    change ⟪α_opt⁻¹ • sheetPadOp Δ_opt x + tailCosine m N x, y⟫_ℝ =
      ⟪x, α_opt⁻¹ • sheetPadOp Δ_opt y + tailCosine m N y⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, sheetPadOp_selfAdj hΔ_herm, tailCosine_selfAdj]
  have hB_norm_le : ‖B_cont‖ ≤ 1 := by
    refine directSum_opNorm_le m (α_opt⁻¹ • sheetPadOp Δ_opt) (tailCosine m N) zero_le_one ?_ ?_ ?_ ?_
      hfin_norm.le (tailCosine_norm_le_one m N)
    · rw [ContinuousLinearMap.comp_smul, sheetPadOp,
        ← ContinuousLinearMap.comp_assoc (tailProj m N), tailProj_comp_sheetEmbed,
        ContinuousLinearMap.zero_comp]
      ext1 z; simp
    · rw [ContinuousLinearMap.smul_comp, sheetPadOp, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc, sheetEmbed_adjoint_comp_tailProj,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
      ext1 z; simp
    · exact sheetEmbed_adjoint_comp_tailCosine m N
    · exact tailCosine_comp_sheetEmbed m N
  have hB_norm_ge : 1 ≤ ‖B_cont‖ := by
    have hcomp : B_cont.comp (sheetEmbed m N) = (α_opt⁻¹ • sheetPadOp Δ_opt).comp (sheetEmbed m N) := by
      dsimp only [B_cont]
      rw [ContinuousLinearMap.add_comp, tailCosine_comp_sheetEmbed, add_zero]
    have hfin_ge : 1 ≤ ‖(α_opt⁻¹ • sheetPadOp Δ_opt).comp (sheetEmbed m N)‖ := by
      rw [ContinuousLinearMap.smul_comp, sheetPadOp_comp_sheetEmbed, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
      have hsn : ‖(sheetEmbed m N).comp (matCLM Δ_opt)‖ = α_opt := by
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ hα_pos.le fun x => ?_
          rw [ContinuousLinearMap.comp_apply, sheetEmbed_norm, ← hΔ_norm, ← matCLM_norm Δ_opt]
          exact (matCLM Δ_opt).le_opNorm x
        · rw [← hΔ_norm, ← matCLM_norm Δ_opt]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
          have h := ((sheetEmbed m N).comp (matCLM Δ_opt)).le_opNorm x
          simpa [ContinuousLinearMap.comp_apply, sheetEmbed_norm] using h
      rw [hsn, inv_mul_cancel₀ hα_pos.ne']
    have hle : ‖B_cont.comp (sheetEmbed m N)‖ ≤ ‖B_cont‖ := by
      calc ‖B_cont.comp (sheetEmbed m N)‖
          ≤ ‖B_cont‖ * ‖sheetEmbed m N‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖B_cont‖ * 1 := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
              rw [one_mul, sheetEmbed_norm]) (norm_nonneg _)
        _ = ‖B_cont‖ := mul_one _
    rw [hcomp] at hle
    exact hfin_ge.trans hle
  have hB_norm : ‖B_cont‖ = 1 := le_antisymm hB_norm_le hB_norm_ge
  have hrec : (sheetMap A + α_opt • B_cont).comp (Φ_opt.comp (matCLM (prefixIncl hM))) =
      Φ_opt.comp (matCLM T_under) := by
    have hB0_eq : α_opt • B_cont = α_opt • real0.B + α_opt • tailCosine m N := by
      rw [hB0, hαB0]
      dsimp only [B_cont]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
    rw [hB0_eq, ← add_assoc, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.smul_comp]
    have htail0 : (tailCosine m N).comp (Φ_opt.comp (matCLM (prefixIncl hM))) = 0 := by
      dsimp only [Φ_opt]
      rw [← ContinuousLinearMap.comp_assoc (tailCosine m N),
        ← ContinuousLinearMap.comp_assoc (tailCosine m N), tailCosine_comp_sheetEmbed,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
    have h0 : α_opt • (0 : EuclideanSpace ℝ (Fin M_k) →L[ℝ] SheetSpace N) = 0 := by ext1 x; simp
    rw [htail0, h0, add_zero, show Φ_opt = real0.Φ_plus from hΦ0.symm]
    exact real0.hrec
  have hΦ_iso : Φ_opt.adjoint.comp Φ_opt = 1 := by
    rw [show Φ_opt = real0.Φ_plus from hΦ0.symm]; exact real0.hΦ_iso
  have hD_recov : D_opt.comp Φ_opt = matCLM Q := by
    rw [show D_opt = real0.D from hD0.symm, show Φ_opt = real0.Φ_plus from hΦ0.symm]
    exact real0.hD_recov
  have hD_align : ∀ i : Fin sd.s, D_opt.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D_opt := by
    intro i; rw [show D_opt = real0.D from hD0.symm]; exact real0.hD_align i
  let real : LiftedRealization hM sd T_under Q α_opt :=
    ⟨hα_pos.le, B_cont, hB_sa, hB_norm_le, Φ_opt, hΦ_iso, hrec, D_opt, hD_recov, hD_align⟩
  have hspec := (lemma_core_identities real).2.2.2.2
  have hinv_step : ∀ v : EuclideanSpace ℝ (Fin m × Fin N),
      real.op (sheetEmbed m N v) = sheetEmbed m N (matCLM B_opt_mat v) := by
    intro v
    have h1 : real.op.comp (sheetEmbed m N) = (sheetEmbed m N).comp (matCLM B_opt_mat) := by
      change (sheetMap A + α_opt • B_cont).comp (sheetEmbed m N) = _
      dsimp only [B_cont, B_opt_mat]
      have h0 : α_opt • (0 : EuclideanSpace ℝ (Fin m × Fin N) →L[ℝ] SheetSpace N) = 0 := by ext1 x; simp
      rw [smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.smul_comp, tailCosine_comp_sheetEmbed, h0, add_zero,
        sheetMap_comp_sheetEmbed, sheetPadOp_comp_sheetEmbed,
        ← ContinuousLinearMap.comp_add, ← matCLM_add]
    exact congrArg (fun f => f v) h1
  have hinv : ∀ (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin m × Fin N)),
      (real.op ^ ℓ) (sheetEmbed m N v) = sheetEmbed m N ((matCLM B_opt_mat ^ ℓ) v) := by
    intro ℓ
    induction ℓ with
    | zero => intro v; simp
    | succ ℓ ih =>
      intro v
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hinv_step]
  exact ⟨real, rfl, rfl, rfl, hB_norm, hspec, hinv⟩

end CorollaryContSpecPart1

section CorollaryContSpecNecessity

/-- If a bounded self-adjoint operator `P` on a real Hilbert space is positive semidefinite
(`∀ x, 0 ≤ ⟪x, P x⟫`), then `⟪v, P v⟫ = 0` implies `P v = 0`. -/
lemma selfAdj_psd_ker_of_quad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E →L[ℝ] E} (hP_sa : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP_psd : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ) {v : E} (hv : ⟪v, P v⟫_ℝ = 0) :
    P v = 0 := by
  by_contra hne
  have hpos : 0 < ‖P v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  set w := P v
  set c := ⟪w, P w⟫_ℝ
  have hc : 0 ≤ c := hP_psd w
  set t : ℝ := -(‖w‖ ^ 2) / (c + 1)
  have hquad := hP_psd (v + t • w)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hv, zero_add] at hquad
  have hcross : ⟪v, P w⟫_ℝ = ⟪w, P v⟫_ℝ := by
    rw [← hP_sa v w, real_inner_comm]
  have hww : ⟪w, P v⟫_ℝ = ‖w‖ ^ 2 := by
    dsimp only [w]; exact real_inner_self_eq_norm_sq (P v)
  rw [hcross, hww] at hquad
  have hc1 : 0 < c + 1 := by linarith
  have hval : t * ‖w‖ ^ 2 + t * ‖w‖ ^ 2 + t * (t * c) =
      -(‖w‖ ^ 4 * (c + 2)) / (c + 1) ^ 2 := by
    dsimp only [t]; field_simp [hc1.ne']; ring
  have hneg : -(‖w‖ ^ 4 * (c + 2)) / (c + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have : 0 < ‖w‖ ^ 4 := by nlinarith
      nlinarith
    · positivity
  linarith

/-- Explicit spectral pseudoinverse `(d I + σ G)†` on `supp(M_d)` in the eigenbasis of `G`. -/
def davisShiftPinv {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (d σ : ℝ) : Matrix k k ℝ :=
  hG.eigenvectorUnitary.1 *
    Matrix.diagonal (fun i : k =>
      if 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 then (d + σ * hG.eigenvalues i)⁻¹ else 0) *
    (hG.eigenvectorUnitary.1)ᵀ

private lemma unitary_left_ct {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    (hG.eigenvectorUnitary.1)ᵀ * hG.eigenvectorUnitary.1 = 1 := by
  have h := Unitary.star_mul_self_of_mem hG.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma unitary_right_ct {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    hG.eigenvectorUnitary.1 * (hG.eigenvectorUnitary.1)ᵀ = 1 := by
  have h := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h

private lemma spectral_eq_ct {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) :
    G = hG.eigenvectorUnitary.1 * Matrix.diagonal hG.eigenvalues * (hG.eigenvectorUnitary.1)ᵀ := by
  have h := hG.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_real] at h
  simpa [Function.comp_def] using h

private lemma conj_diag_mul_ct {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) (f g : k → ℝ) :
    (hG.eigenvectorUnitary.1 * Matrix.diagonal f * (hG.eigenvectorUnitary.1)ᵀ) *
      (hG.eigenvectorUnitary.1 * Matrix.diagonal g * (hG.eigenvectorUnitary.1)ᵀ) =
    hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i => f i * g i) * (hG.eigenvectorUnitary.1)ᵀ := by
  set U := hG.eigenvectorUnitary.1
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
      = U * Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᵀ := by
          rw [unitary_left_ct hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f i * g i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma davisShiftPinv_identities {k : Type*} [Fintype k] [DecidableEq k]
    {G : Matrix k k ℝ} (hG : G.IsHermitian) {d σ : ℝ} (hd : 0 < d) (hσ : σ ^ 2 = 1) :
    (d • (1 : Matrix k k ℝ) + σ • G) * davisShiftPinv hG d σ * davisM hG d = davisM hG d ∧
    davisM hG d * davisShiftPinv hG d σ * davisM hG d =
      davisSupportProj hG d * (d • (1 : Matrix k k ℝ) - σ • G) := by
  have h1_diag : d • (1 : Matrix k k ℝ) + σ • G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => d + σ * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    have h1 : d • (1 : Matrix k k ℝ) =
        hG.eigenvectorUnitary.1 * Matrix.diagonal (fun _ => d) * (hG.eigenvectorUnitary.1)ᵀ := by
      have : Matrix.diagonal (fun _ : k => d) = d • (1 : Matrix k k ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_right_ct hG]
    have h2 : σ • G =
        hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i => σ * hG.eigenvalues i) *
          (hG.eigenvectorUnitary.1)ᵀ := by
      conv_lhs => rw [spectral_eq_ct hG]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp [Matrix.diagonal_apply]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  have h2_diag : d • (1 : Matrix k k ℝ) - σ • G =
      hG.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => d - σ * hG.eigenvalues i) *
        (hG.eigenvectorUnitary.1)ᵀ := by
    have h1 : d • (1 : Matrix k k ℝ) =
        hG.eigenvectorUnitary.1 * Matrix.diagonal (fun _ => d) * (hG.eigenvectorUnitary.1)ᵀ := by
      have : Matrix.diagonal (fun _ : k => d) = d • (1 : Matrix k k ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_right_ct hG]
    have h2 : σ • G =
        hG.eigenvectorUnitary.1 * Matrix.diagonal (fun i => σ * hG.eigenvalues i) *
          (hG.eigenvectorUnitary.1)ᵀ := by
      conv_lhs => rw [spectral_eq_ct hG]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp [Matrix.diagonal_apply]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  have hne : ∀ i, 0 < d ^ 2 - (hG.eigenvalues i) ^ 2 → d + σ * hG.eigenvalues i ≠ 0 := by
    intro i hi h0
    have hsq : (σ * hG.eigenvalues i) ^ 2 = (hG.eigenvalues i) ^ 2 := by
      rw [mul_pow, hσ, one_mul]
    nlinarith [hd]
  constructor
  · rw [h1_diag, davisShiftPinv, davisM, conj_diag_mul_ct, conj_diag_mul_ct]
    congr 3; ext i
    by_cases hi : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
    · simp only [hi, ↓reduceIte]
      rw [mul_inv_cancel₀ (hne i hi), one_mul]
    · simp only [hi, ↓reduceIte, mul_zero, zero_mul]
      exact (Real.sqrt_eq_zero_of_nonpos (not_lt.mp hi)).symm
  · rw [davisM, davisShiftPinv, davisSupportProj, h2_diag,
      conj_diag_mul_ct, conj_diag_mul_ct, conj_diag_mul_ct]
    congr 3; ext i
    by_cases hi : 0 < d ^ 2 - (hG.eigenvalues i) ^ 2
    · simp only [hi, ↓reduceIte, one_mul]
      have hfactor : (d + σ * hG.eigenvalues i) * (d - σ * hG.eigenvalues i) =
          d ^ 2 - (hG.eigenvalues i) ^ 2 := by
        have hsq : (σ * hG.eigenvalues i) ^ 2 = (hG.eigenvalues i) ^ 2 := by
          rw [mul_pow, hσ, one_mul]
        nlinarith
      have hsr := Real.mul_self_sqrt hi.le
      have hne' := hne i hi
      calc Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) * (d + σ * hG.eigenvalues i)⁻¹ *
              Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)
          = (Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2) *
              Real.sqrt (d ^ 2 - (hG.eigenvalues i) ^ 2)) * (d + σ * hG.eigenvalues i)⁻¹ := by ring
        _ = ((d + σ * hG.eigenvalues i) * (d - σ * hG.eigenvalues i)) *
              (d + σ * hG.eigenvalues i)⁻¹ := by rw [hsr, ← hfactor]
        _ = d - σ * hG.eigenvalues i := by field_simp [hne']
    · simp [hi]

/-- Step 1 of Corollary 3.3(ii) necessity: the Schur-complement pinch on `H_k^⊥`. -/
lemma necessity_schur_pinch {m N M_k : ℕ}
    {U E : Matrix (Fin m × Fin N) (Fin M_k) ℝ}
    (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) (hα_pos : 0 < ‖E‖)
    {Δ : SheetSpace N →L[ℝ] SheetSpace N}
    (hΔ_sa : ∀ x y, ⟪Δ x, y⟫_ℝ = ⟪x, Δ y⟫_ℝ)
    (hΔ_norm : ‖Δ‖ ≤ ‖E‖)
    (hΔ_interp : Δ.comp ((sheetEmbed m N).comp (matCLM U)) = -((sheetEmbed m N).comp (matCLM E))) :
    let α := ‖E‖
    let G := Uᵀ * E
    let N_0 := davisN U E hG α
    let Φ_k := (sheetEmbed m N).comp (matCLM U)
    ∀ z : SheetSpace N, Φ_k.adjoint z = 0 →
      |⟪z, (Δ - sheetPadOp (N_0 * G * N_0ᵀ)) z⟫_ℝ| ≤
        α * (‖z‖ ^ 2 - ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint z)‖ ^ 2) := by
  intro α G N_0 Φ_k
  obtain ⟨hNM, _, _⟩ := davisN_properties hU hG le_rfl
  have hMt : (davisM hG α)ᵀ = davisM hG α := davisM_transpose hG α
  have hP_N0 : N_0 * davisSupportProj hG α = N_0 := by
    dsimp only [N_0, davisN]
    rw [Matrix.mul_assoc]
    have : davisMPinv hG α * davisSupportProj hG α = davisMPinv hG α := by
      rw [davisMPinv, davisSupportProj, conj_diag_mul_ct]
      congr 3; ext i; split_ifs <;> simp
    rw [this]
  have hEperp_t : (E - U * G)ᵀ = davisM hG α * N_0ᵀ := by
    rw [← hNM, Matrix.transpose_mul, hMt]
  have hpinch_signed : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ z : SheetSpace N, Φ_k.adjoint z = 0 →
      σ * ⟪z, (Δ - sheetPadOp (N_0 * G * N_0ᵀ)) z⟫_ℝ ≤
        α * (‖z‖ ^ 2 - ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint z)‖ ^ 2) := by
    intro σ hσ z hz_perp
    set z_fin : EuclideanSpace ℝ (Fin m × Fin N) := (sheetEmbed m N).adjoint z
    have hUz : Uᵀ *ᵥ z_fin.ofLp = 0 := by
      have h1 : (matCLM Uᵀ) z_fin = 0 := by
        have h := hz_perp
        dsimp only [Φ_k] at h
        rw [ContinuousLinearMap.adjoint_comp, matCLM_adjoint, ContinuousLinearMap.comp_apply] at h
        exact h
      exact congrArg WithLp.ofLp h1
    set w : Fin M_k → ℝ := N_0ᵀ *ᵥ z_fin.ofLp
    set S_σ := davisShiftPinv hG α σ
    set M_0 := davisM hG α
    set x_vec : Fin M_k → ℝ := (-σ) • ((S_σ * M_0) *ᵥ w)
    set x : EuclideanSpace ℝ (Fin M_k) := WithLp.toLp 2 x_vec
    obtain ⟨hS1, hS2⟩ := davisShiftPinv_identities hG hα_pos hσ
    have hσ_abs : |σ| = 1 := by
      have : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp this
    have hpsd : 0 ≤ ⟪Φ_k x + z, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • Δ) (Φ_k x + z)⟫_ℝ := by
      set v := Φ_k x + z
      change 0 ≤ ⟪v, α • v - σ • Δ v⟫_ℝ
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : |σ * ⟪v, Δ v⟫_ℝ| ≤ α * ‖v‖ ^ 2 := by
        rw [abs_mul, hσ_abs, one_mul]
        calc |⟪v, Δ v⟫_ℝ| ≤ ‖v‖ * ‖Δ v‖ := abs_real_inner_le_norm v (Δ v)
          _ ≤ ‖v‖ * (‖Δ‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Δ.le_opNorm v) (norm_nonneg _)
          _ ≤ ‖v‖ * (α * ‖v‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg _)) (norm_nonneg _)
          _ = α * ‖v‖ ^ 2 := by ring
      linarith [(abs_le.mp hcs).2]
    have hΦx_norm : ⟪Φ_k x, Φ_k x⟫_ℝ = x_vec ⬝ᵥ x_vec := by
      dsimp only [Φ_k]
      rw [ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq, sheetEmbed_norm,
        ← real_inner_self_eq_norm_sq, matCLM_apply, real_inner_self_eq_norm_sq,
        norm_sq_eq_dotProduct, dotProduct_mulVec_self, hU, Matrix.one_mulVec]
    have hΦx_z : ⟪Φ_k x, z⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hz_perp, inner_zero_right]
    have hΔΦx : Δ (Φ_k x) = -(sheetEmbed m N (matCLM E x)) := by
      have h := congrArg (fun f => f x) hΔ_interp
      dsimp only [Φ_k]
      simpa only [ContinuousLinearMap.comp_apply, neg_apply] using h
    have hΦx_ΔΦx : ⟪Φ_k x, Δ (Φ_k x)⟫_ℝ = -(x_vec ⬝ᵥ (G *ᵥ x_vec)) := by
      rw [hΔΦx, inner_neg_right]
      dsimp only [Φ_k]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, sheetEmbed_isometry, one_apply_eq_self,
        matCLM_apply, matCLM_apply, PiLp.inner_apply]
      congr 1
      change ∑ i, (E *ᵥ x_vec) i * (U *ᵥ x_vec) i = x_vec ⬝ᵥ (G *ᵥ x_vec)
      rw [← dotProduct, dotProduct_comm, mulVec_dotProduct_transpose, Matrix.mulVec_mulVec]
    have hz_ΔΦx : ⟪z, Δ (Φ_k x)⟫_ℝ = -(w ⬝ᵥ (M_0 *ᵥ x_vec)) := by
      rw [hΔΦx, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left]
      change -(⟪z_fin, matCLM E x⟫_ℝ) = _
      rw [matCLM_apply, PiLp.inner_apply]
      congr 1
      change ∑ i, (E *ᵥ x_vec) i * z_fin.ofLp i = w ⬝ᵥ (M_0 *ᵥ x_vec)
      have hE_split : Eᵀ *ᵥ z_fin.ofLp = M_0 *ᵥ w := by
        have hE : E = U * G + (E - U * G) := by abel
        calc Eᵀ *ᵥ z_fin.ofLp
            = (U * G + (E - U * G))ᵀ *ᵥ z_fin.ofLp := by conv_lhs => rw [hE]
          _ = Gᵀ *ᵥ (Uᵀ *ᵥ z_fin.ofLp) + (E - U * G)ᵀ *ᵥ z_fin.ofLp := by
                rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.transpose_mul,
                  Matrix.mulVec_mulVec]
          _ = M_0 *ᵥ w := by rw [hUz, Matrix.mulVec_zero, zero_add, hEperp_t, Matrix.mulVec_mulVec]
      rw [← dotProduct, mulVec_dotProduct_transpose, hE_split, dotProduct_comm,
        mulVec_dotProduct_transpose, hMt]
    have hΦx_Δz : ⟪Φ_k x, Δ z⟫_ℝ = -(w ⬝ᵥ (M_0 *ᵥ x_vec)) := by
      rw [← hΔ_sa, real_inner_comm, hz_ΔΦx]
    have hterm1 : α * (x_vec ⬝ᵥ x_vec) + σ * (x_vec ⬝ᵥ (G *ᵥ x_vec)) =
        (-σ) * (x_vec ⬝ᵥ (M_0 *ᵥ w)) := by
      have hL : ∀ v : Fin M_k → ℝ, α * (v ⬝ᵥ v) + σ * (v ⬝ᵥ (G *ᵥ v)) =
          v ⬝ᵥ ((α • (1 : Matrix (Fin M_k) (Fin M_k) ℝ) + σ • G) *ᵥ v) := fun v => by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [hL x_vec]
      have hAx : (α • (1 : Matrix (Fin M_k) (Fin M_k) ℝ) + σ • G) *ᵥ x_vec =
          (-σ) • (M_0 *ᵥ w) := by
        dsimp only [x_vec]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS1]
      rw [hAx, dotProduct_smul, smul_eq_mul]
    have hterm2 : x_vec ⬝ᵥ (M_0 *ᵥ w) = (-σ) * (w ⬝ᵥ ((α • 1 - σ • G) *ᵥ w)) := by
      have hcomm : w ⬝ᵥ (M_0 *ᵥ x_vec) = x_vec ⬝ᵥ (M_0 *ᵥ w) := by
        rw [dotProduct_comm, mulVec_dotProduct_transpose, hMt]
      rw [← hcomm]
      have hMx : M_0 *ᵥ x_vec = (-σ) • ((davisSupportProj hG α * (α • 1 - σ • G)) *ᵥ w) := by
        dsimp only [x_vec]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS2]
      have hPw : (davisSupportProj hG α)ᵀ *ᵥ w = w := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hP_N0]
      rw [hMx, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        dotProduct_comm w _, mulVec_dotProduct_transpose, hPw, dotProduct_comm]
    have hexpand : ⟪Φ_k x + z, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • Δ) (Φ_k x + z)⟫_ℝ =
        α * ‖z‖ ^ 2 - σ * ⟪z, Δ z⟫_ℝ - (w ⬝ᵥ ((α • 1 - σ • G) *ᵥ w)) := by
      change ⟪Φ_k x + z, α • (Φ_k x + z) - σ • Δ (Φ_k x + z)⟫_ℝ = _
      have hz_Φx : ⟪z, Φ_k x⟫_ℝ = 0 := by rw [real_inner_comm, hΦx_z]
      rw [map_add, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_add_left, inner_add_right, inner_add_right,
        inner_add_left, inner_add_right, inner_add_right,
        hΦx_norm, hΦx_z, hz_Φx,
        real_inner_self_eq_norm_sq, hΦx_ΔΦx, hΦx_Δz, hz_ΔΦx]
      have hcomm : w ⬝ᵥ (M_0 *ᵥ x_vec) = x_vec ⬝ᵥ (M_0 *ᵥ w) := by
        rw [dotProduct_comm, mulVec_dotProduct_transpose, hMt]
      rw [hcomm]
      have hsimp : α * (x_vec ⬝ᵥ x_vec) + σ * (x_vec ⬝ᵥ (G *ᵥ x_vec)) +
          2 * σ * (x_vec ⬝ᵥ (M_0 *ᵥ w)) = -(w ⬝ᵥ ((α • 1 - σ • G) *ᵥ w)) := by
        rw [hterm1, hterm2]
        linear_combination -(w ⬝ᵥ ((α • 1 - σ • G) *ᵥ w)) * hσ
      linarith
    have hw_quad : w ⬝ᵥ ((α • 1 - σ • G) *ᵥ w) =
        α * ‖matCLM N_0ᵀ z_fin‖ ^ 2 - σ * ⟪z, sheetPadOp (N_0 * G * N_0ᵀ) z⟫_ℝ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : w ⬝ᵥ w = ‖matCLM N_0ᵀ z_fin‖ ^ 2 := by
        rw [matCLM_apply, norm_sq_eq_dotProduct]
      have h2 : w ⬝ᵥ (G *ᵥ w) = ⟪z, sheetPadOp (N_0 * G * N_0ᵀ) z⟫_ℝ := by
        rw [sheetPadOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left]
        change w ⬝ᵥ (G *ᵥ w) = ⟪z_fin, matCLM (N_0 * G * N_0ᵀ) z_fin⟫_ℝ
        rw [matCLM_apply, PiLp.inner_apply]
        change w ⬝ᵥ (G *ᵥ w) = ∑ i, ((N_0 * G * N_0ᵀ) *ᵥ z_fin.ofLp) i * z_fin.ofLp i
        rw [← dotProduct]
        conv_rhs =>
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            mulVec_dotProduct_transpose, dotProduct_comm]
      rw [h1, h2]
    have hsub_inner : ⟪z, (Δ - sheetPadOp (N_0 * G * N_0ᵀ)) z⟫_ℝ =
        ⟪z, Δ z⟫_ℝ - ⟪z, sheetPadOp (N_0 * G * N_0ᵀ) z⟫_ℝ := by
      change ⟪z, Δ z - sheetPadOp (N_0 * G * N_0ᵀ) z⟫_ℝ = _
      rw [inner_sub_right]
    rw [hsub_inner]
    linarith [hpsd, hexpand, hw_quad]
  intro z hz
  rw [abs_le]
  have hp := hpinch_signed 1 (by norm_num) z hz
  have hm := hpinch_signed (-1) (by norm_num) z hz
  constructor <;> linarith

/-- Helper for `necessity_agree_on_Ssat`: on `v_perp ∈ H_k^⊥` where `D_diff z = 0`, `Δ z = sheetPadOp Δ_opt z`. -/
private lemma necessity_agree_on_perp_sat {m N M_k : ℕ}
    {U E : Matrix (Fin m × Fin N) (Fin M_k) ℝ} (hG : (Uᵀ * E).IsHermitian)
    {Δ : SheetSpace N →L[ℝ] SheetSpace N}
    (hΔ_sa : ∀ x y : SheetSpace N, ⟪Δ x, y⟫_ℝ = ⟪x, Δ y⟫_ℝ)
    (v_perp : EuclideanSpace ℝ (Fin m × Fin N)) :
    let α := ‖E‖
    let G := Uᵀ * E
    let N_0 := davisN U E hG α
    let Δ_opt := davisDelta U E hG α
    let Φ_k : EuclideanSpace ℝ (Fin M_k) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U)
    let P_perp : SheetSpace N →L[ℝ] SheetSpace N := 1 - Φ_k.comp Φ_k.adjoint
    let z := sheetEmbed m N v_perp
    Δ.comp Φ_k = -((sheetEmbed m N).comp (matCLM E)) →
    Uᵀ *ᵥ v_perp.ofLp = 0 →
    N_0ᵀ * U = 0 →
    P_perp (Δ z - sheetPadOp (N_0 * G * N_0ᵀ) z) = 0 →
    Δ z = sheetPadOp Δ_opt z := by
  intro α G N_0 Δ_opt Φ_k P_perp z hΔ_interp hUv_perp hNtU hDz_eq0
  have hΔ_opt_z : sheetPadOp Δ_opt z =
      sheetPadOp (-(U * (E - U * G)ᵀ) + N_0 * G * N_0ᵀ) z := by
    have h1 : sheetPadOp Δ_opt z = sheetEmbed m N (matCLM Δ_opt v_perp) := by
      have := congrArg (fun f => f v_perp) (sheetPadOp_comp_sheetEmbed Δ_opt)
      simpa [z] using this
    have h2 : sheetPadOp (-(U * (E - U * G)ᵀ) + N_0 * G * N_0ᵀ) z =
        sheetEmbed m N (matCLM (-(U * (E - U * G)ᵀ) + N_0 * G * N_0ᵀ) v_perp) := by
      have := congrArg (fun f => f v_perp)
        (sheetPadOp_comp_sheetEmbed (-(U * (E - U * G)ᵀ) + N_0 * G * N_0ᵀ))
      simpa [z] using this
    rw [h1, h2]; congr 1
    have hU0 : (U * (Uᵀ * E) * Uᵀ) *ᵥ v_perp.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hUv_perp, Matrix.mulVec_zero]
    have hE0 : ((E - U * (Uᵀ * E)) * Uᵀ) *ᵥ v_perp.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hUv_perp, Matrix.mulVec_zero]
    have hvec : Δ_opt *ᵥ v_perp.ofLp = (-(U * (E - U * G)ᵀ) + N_0 * G * N_0ᵀ) *ᵥ v_perp.ofLp := by
      dsimp only [Δ_opt, davisDelta]
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
        hU0, hE0, neg_zero, sub_zero, zero_sub, Matrix.add_mulVec, Matrix.neg_mulVec]
    ext i; exact congrFun hvec i
  have hproj_k : Φ_k (Φ_k.adjoint (Δ z)) = sheetPadOp (-(U * (E - U * G)ᵀ)) z := by
    have hval : Φ_k.adjoint (Δ z) = -(matCLM Eᵀ v_perp) := by
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, hΔ_sa]
      have hΔy : Δ (Φ_k y) = -(sheetEmbed m N (matCLM E y)) := by
        have := congrArg (fun f => f y) hΔ_interp
        simpa using this
      rw [hΔy, inner_neg_right, inner_neg_left]
      congr 1
      dsimp only [z]
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply (sheetEmbed m N).adjoint, sheetEmbed_isometry,
        one_apply_eq_self, ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hrhs := congrArg (fun f => f v_perp) (sheetPadOp_comp_sheetEmbed (-(U * (E - U * G)ᵀ)))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hrhs
    rw [hval, map_neg, hrhs]
    change -(sheetEmbed m N (matCLM U (matCLM Eᵀ v_perp))) = _
    rw [← map_neg (sheetEmbed m N)]
    congr 1
    have hvec : -(U *ᵥ (Eᵀ *ᵥ v_perp.ofLp)) = (-(U * (E - U * G)ᵀ)) *ᵥ v_perp.ofLp := by
      rw [Matrix.neg_mulVec]; congr 1
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec v_perp.ofLp U Eᵀ, ← Matrix.mul_assoc U Gᵀ Uᵀ,
        ← Matrix.mulVec_mulVec v_perp.ofLp (U * Gᵀ) Uᵀ,
        hUv_perp, Matrix.mulVec_zero, sub_zero]
    ext i; exact congrFun hvec i
  have hproj_perp : P_perp (Δ z) = sheetPadOp (N_0 * G * N_0ᵀ) z := by
    have h1 := hDz_eq0
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    have h0 : Φ_k.adjoint (sheetPadOp (N_0 * G * N_0ᵀ) z) = 0 := by
      refine ext_inner_right ℝ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      have hsz := congrArg (fun f => f v_perp) (sheetPadOp_comp_sheetEmbed (N_0 * G * N_0ᵀ))
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hsz
      rw [hsz]
      change ⟪sheetEmbed m N (matCLM (N_0 * G * N_0ᵀ) v_perp), sheetEmbed m N (matCLM U y)⟫_ℝ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.comp_apply (sheetEmbed m N).adjoint, sheetEmbed_isometry,
        one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
        ← ContinuousLinearMap.comp_apply, matCLM_comp]
      have hzero : (N_0 * G * N_0ᵀ)ᵀ * U = 0 := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, Matrix.mul_assoc, hNtU, Matrix.mul_zero, Matrix.mul_zero]
      rw [hzero, matCLM_zero, zero_apply, inner_zero_right]
    change sheetPadOp (N_0 * G * N_0ᵀ) z - Φ_k (Φ_k.adjoint (sheetPadOp (N_0 * G * N_0ᵀ) z)) = _
    rw [h0, map_zero, sub_zero]
  have hrecomb : Δ z = Φ_k (Φ_k.adjoint (Δ z)) + P_perp (Δ z) := by
    change Δ z = Φ_k (Φ_k.adjoint (Δ z)) + (Δ z - Φ_k (Φ_k.adjoint (Δ z)))
    abel
  rw [hrecomb, hproj_k, hproj_perp, hΔ_opt_z]
  simp only [sheetPadOp_apply, matCLM_add, add_apply, map_add]

/-- Step 2 of Corollary 3.3(ii) necessity: agreement `Δ|_{S_sat} = Δ_opt|_{S_sat}`. -/
lemma necessity_agree_on_Ssat {m N M_k : ℕ}
    {U E : Matrix (Fin m × Fin N) (Fin M_k) ℝ}
    (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) (hα_pos : 0 < ‖E‖)
    {Δ : SheetSpace N →L[ℝ] SheetSpace N}
    (hΔ_sa : ∀ x y, ⟪Δ x, y⟫_ℝ = ⟪x, Δ y⟫_ℝ)
    (hΔ_norm : ‖Δ‖ ≤ ‖E‖)
    (hΔ_interp : Δ.comp ((sheetEmbed m N).comp (matCLM U)) = -((sheetEmbed m N).comp (matCLM E))) :
    let α := ‖E‖
    let N_0 := davisN U E hG α
    let Ω_sat : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ := 1 - U * Uᵀ - N_0 * N_0ᵀ
    let Δ_opt := davisDelta U E hG α
    ∀ v : EuclideanSpace ℝ (Fin m × Fin N), Ω_sat *ᵥ v.ofLp = 0 →
      Δ (sheetEmbed m N v) = sheetPadOp Δ_opt (sheetEmbed m N v) := by
  intro α N_0 Ω_sat Δ_opt v hv_sat
  set G := Uᵀ * E
  set Φ_k := (sheetEmbed m N).comp (matCLM U)
  have hpinch := necessity_schur_pinch hU hG hα_pos hΔ_sa hΔ_norm hΔ_interp
  obtain ⟨_, hUN, _⟩ := davisN_properties hU hG le_rfl
  have hGt : Gᵀ = G := by rw [← conjTranspose_eq_transpose_real]; exact hG.eq
  have hNtU : N_0ᵀ * U = 0 := by
    have h := congrArg Matrix.transpose hUN
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  set u : EuclideanSpace ℝ (Fin M_k) := matCLM Uᵀ v
  set v_perp : EuclideanSpace ℝ (Fin m × Fin N) := v - matCLM U u
  have hv_split : v = matCLM U u + v_perp := by simp [v_perp]
  have hUv_perp : Uᵀ *ᵥ v_perp.ofLp = 0 := by
    have h : v_perp.ofLp = v.ofLp - (U * Uᵀ) *ᵥ v.ofLp := by
      dsimp only [v_perp, u]; simp [matCLM_apply, Matrix.mulVec_mulVec]
    rw [h, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hN0_v_perp : (1 - N_0 * N_0ᵀ) *ᵥ v_perp.ofLp = 0 := by
    have h1 : (U * Uᵀ) *ᵥ v_perp.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hUv_perp, Matrix.mulVec_zero]
    have h2 : Ω_sat *ᵥ (U *ᵥ u.ofLp) = 0 := by
      have hmat : Ω_sat * U = 0 := by
        dsimp only [Ω_sat]
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ U, hU,
          Matrix.mul_one, sub_self, zero_sub, Matrix.mul_assoc N_0 N_0ᵀ U, hNtU,
          Matrix.mul_zero, neg_zero]
      rw [Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec]
    have h3 : Ω_sat *ᵥ v_perp.ofLp = 0 := by
      have hv' : v_perp.ofLp = v.ofLp - U *ᵥ u.ofLp := by
        dsimp only [v_perp]; simp [matCLM_apply]
      rw [hv', Matrix.mulVec_sub, hv_sat, h2, sub_self]
    have h4 : Ω_sat *ᵥ v_perp.ofLp = (1 - N_0 * N_0ᵀ) *ᵥ v_perp.ofLp := by
      dsimp only [Ω_sat]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, h1, sub_zero, Matrix.sub_mulVec]
    rwa [← h4]
  have hpart1 : Δ (sheetEmbed m N (matCLM U u)) =
      sheetPadOp Δ_opt (sheetEmbed m N (matCLM U u)) := by
    have h1 : Δ (sheetEmbed m N (matCLM U u)) = -(sheetEmbed m N (matCLM E u)) := by
      have h := congrArg (fun f => f u) hΔ_interp
      dsimp only [Φ_k] at h
      simpa only [ContinuousLinearMap.comp_apply, neg_apply] using h
    have hΔ_interp_opt := (davisDelta_properties hU hG le_rfl).2.1
    have h2 : sheetPadOp Δ_opt (sheetEmbed m N (matCLM U u)) =
        -(sheetEmbed m N (matCLM E u)) := by
      have hc := congrArg (fun f => f (matCLM U u)) (sheetPadOp_comp_sheetEmbed Δ_opt)
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, ← ContinuousLinearMap.comp_apply (matCLM Δ_opt), matCLM_comp, hΔ_interp_opt,
        ← map_neg (sheetEmbed m N)]
      congr 1; ext i; simp [matCLM_apply, Matrix.neg_mulVec]
    rw [h1, h2]
  set z := sheetEmbed m N v_perp
  have hz_perp : Φ_k.adjoint z = 0 := by
    dsimp only [Φ_k, z]
    rw [ContinuousLinearMap.adjoint_comp, matCLM_adjoint, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply (sheetEmbed m N).adjoint, sheetEmbed_isometry,
      one_apply_eq_self]
    ext i; exact congrFun hUv_perp i
  set P_perp : SheetSpace N →L[ℝ] SheetSpace N := 1 - Φ_k.comp Φ_k.adjoint
  have hP_sa : ∀ x y, ⟪P_perp x, y⟫_ℝ = ⟪x, P_perp y⟫_ℝ := by
    intro x y
    change ⟪x - Φ_k (Φ_k.adjoint x), y⟫_ℝ = ⟪x, y - Φ_k (Φ_k.adjoint y)⟫_ℝ
    rw [inner_sub_left, inner_sub_right]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right Φ_k, ← ContinuousLinearMap.adjoint_inner_left Φ_k]
  have hΦk_iso : Φ_k.adjoint.comp Φ_k = 1 := by
    dsimp only [Φ_k]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry,
      clm_one_comp, matCLM_adjoint, matCLM_comp, hU, matCLM_one]
  have hP_perp_orth : ∀ x, Φ_k.adjoint (P_perp x) = 0 := by
    intro x
    change Φ_k.adjoint (x - Φ_k (Φ_k.adjoint x)) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply Φ_k.adjoint Φ_k, hΦk_iso,
      one_apply_eq_self, sub_self]
  have hP_perp_z : P_perp z = z := by
    change z - Φ_k (Φ_k.adjoint z) = z
    rw [hz_perp, map_zero, sub_zero]
  set Q_sat : SheetSpace N →L[ℝ] SheetSpace N := α • (P_perp - sheetPadOp (N_0 * N_0ᵀ))
  set D_diff : SheetSpace N →L[ℝ] SheetSpace N :=
    P_perp.comp ((Δ - sheetPadOp (N_0 * G * N_0ᵀ)).comp P_perp)
  have hQ_sa : ∀ x y, ⟪Q_sat x, y⟫_ℝ = ⟪x, Q_sat y⟫_ℝ := by
    intro x y
    change ⟪α • (P_perp x - sheetPadOp (N_0 * N_0ᵀ) x), y⟫_ℝ =
      ⟪x, α • (P_perp y - sheetPadOp (N_0 * N_0ᵀ) y)⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left, inner_sub_right,
      hP_sa, sheetPadOp_selfAdj (by
        rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_mul,
          Matrix.transpose_transpose])]
  have hD_sa : ∀ x y, ⟪D_diff x, y⟫_ℝ = ⟪x, D_diff y⟫_ℝ := by
    intro x y
    have hNGN_h : (N_0 * G * N_0ᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hGt]
      simp only [Matrix.mul_assoc]
    dsimp only [D_diff]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hP_sa]
    change ⟪Δ (P_perp x) - sheetPadOp (N_0 * G * N_0ᵀ) (P_perp x), P_perp y⟫_ℝ =
      ⟪x, P_perp (Δ (P_perp y) - sheetPadOp (N_0 * G * N_0ᵀ) (P_perp y))⟫_ℝ
    rw [inner_sub_left, hΔ_sa, sheetPadOp_selfAdj hNGN_h, ← inner_sub_right, ← hP_sa]
  have hQ_quad : ∀ x, ⟪x, Q_sat x⟫_ℝ =
      α * (‖P_perp x‖ ^ 2 - ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint (P_perp x))‖ ^ 2) := by
    intro x
    change ⟪x, α • (P_perp x - sheetPadOp (N_0 * N_0ᵀ) x)⟫_ℝ = _
    rw [inner_smul_right, inner_sub_right]
    congr 1
    have h1 : ⟪x, P_perp x⟫_ℝ = ‖P_perp x‖ ^ 2 := by
      have h2 : P_perp (P_perp x) = P_perp x := by
        change P_perp x - Φ_k (Φ_k.adjoint (P_perp x)) = P_perp x
        rw [hP_perp_orth, map_zero, sub_zero]
      conv_lhs => rw [← h2]
      rw [← hP_sa, real_inner_self_eq_norm_sq]
    have h2 : ⟪x, sheetPadOp (N_0 * N_0ᵀ) x⟫_ℝ =
        ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint (P_perp x))‖ ^ 2 := by
      have hN_Φ : (matCLM N_0ᵀ).comp ((sheetEmbed m N).adjoint.comp Φ_k) = 0 := by
        dsimp only [Φ_k]
        rw [← ContinuousLinearMap.comp_assoc (sheetEmbed m N).adjoint, sheetEmbed_isometry,
          clm_one_comp, matCLM_comp, hNtU, matCLM_zero]
      have hNx : matCLM N_0ᵀ ((sheetEmbed m N).adjoint (P_perp x)) =
          matCLM N_0ᵀ ((sheetEmbed m N).adjoint x) := by
        change matCLM N_0ᵀ ((sheetEmbed m N).adjoint (x - Φ_k (Φ_k.adjoint x))) = _
        rw [map_sub, map_sub]
        have h0 : matCLM N_0ᵀ ((sheetEmbed m N).adjoint (Φ_k (Φ_k.adjoint x))) = 0 := by
          have := congrArg (fun f => f (Φ_k.adjoint x)) hN_Φ
          simpa using this
        rw [h0, sub_zero]
      rw [hNx, sheetPadOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, ← matCLM_comp,
        ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [h1, h2]
  have hD_quad : ∀ x, ⟪x, D_diff x⟫_ℝ =
      ⟪P_perp x, (Δ - sheetPadOp (N_0 * G * N_0ᵀ)) (P_perp x)⟫_ℝ := by
    intro x
    dsimp only [D_diff]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hP_sa]
  have hQz_zero : ⟪z, Q_sat z⟫_ℝ = 0 := by
    rw [hQ_quad, hP_perp_z]
    have hz_norm : ‖z‖ ^ 2 = v_perp.ofLp ⬝ᵥ v_perp.ofLp := by
      dsimp only [z]; rw [sheetEmbed_norm, norm_sq_eq_dotProduct]
    have hNz_norm : ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint z)‖ ^ 2 =
        v_perp.ofLp ⬝ᵥ v_perp.ofLp := by
      have hadj : (sheetEmbed m N).adjoint z = v_perp := by
        dsimp only [z]
        have := congrArg (fun f => f v_perp) (sheetEmbed_isometry m N)
        simpa using this
      rw [hadj, matCLM_apply, norm_sq_eq_dotProduct, dotProduct_mulVec_self,
        Matrix.transpose_transpose]
      have hEq : (N_0 * N_0ᵀ) *ᵥ v_perp.ofLp = v_perp.ofLp := by
        have := hN0_v_perp
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
        exact (sub_eq_zero.mp this).symm
      rw [hEq]
    rw [hz_norm, hNz_norm, sub_self, mul_zero]
  have hDz_zero : ⟪z, D_diff z⟫_ℝ = 0 := by
    rw [hD_quad, hP_perp_z]
    have hle := hpinch z hz_perp
    have hrhs : α * (‖z‖ ^ 2 - ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint z)‖ ^ 2) = 0 := by
      rw [← hP_perp_z, ← hQ_quad, hQz_zero]
    rw [hrhs] at hle
    exact abs_nonpos_iff.mp hle
  have hker_sub : (Q_sat - D_diff) z = 0 := by
    refine selfAdj_psd_ker_of_quad_zero (fun x y => ?_) (fun x => ?_) ?_
    · change ⟪Q_sat x - D_diff x, y⟫_ℝ = ⟪x, Q_sat y - D_diff y⟫_ℝ
      rw [inner_sub_left, inner_sub_right, hQ_sa, hD_sa]
    · change 0 ≤ ⟪x, Q_sat x - D_diff x⟫_ℝ
      rw [inner_sub_right, hQ_quad, hD_quad]
      linarith [(abs_le.mp (hpinch (P_perp x) (hP_perp_orth x))).2]
    · change ⟪z, Q_sat z - D_diff z⟫_ℝ = 0
      rw [inner_sub_right, hQz_zero, hDz_zero, sub_self]
  have hker_add : (Q_sat + D_diff) z = 0 := by
    refine selfAdj_psd_ker_of_quad_zero (fun x y => ?_) (fun x => ?_) ?_
    · change ⟪Q_sat x + D_diff x, y⟫_ℝ = ⟪x, Q_sat y + D_diff y⟫_ℝ
      rw [inner_add_left, inner_add_right, hQ_sa, hD_sa]
    · change 0 ≤ ⟪x, Q_sat x + D_diff x⟫_ℝ
      rw [inner_add_right, hQ_quad, hD_quad]
      linarith [(abs_le.mp (hpinch (P_perp x) (hP_perp_orth x))).1]
    · change ⟪z, Q_sat z + D_diff z⟫_ℝ = 0
      rw [inner_add_right, hQz_zero, hDz_zero, add_zero]
  have hDz_eq0 : D_diff z = 0 := by
    have h1 : Q_sat z - D_diff z = 0 := hker_sub
    have h2 : Q_sat z + D_diff z = 0 := hker_add
    have h3 : (2 : ℝ) • D_diff z = 0 := by
      calc (2 : ℝ) • D_diff z = (Q_sat z + D_diff z) - (Q_sat z - D_diff z) := by module
        _ = 0 := by rw [h1, h2, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hpart2 : Δ z = sheetPadOp Δ_opt z := by
    refine necessity_agree_on_perp_sat hG hΔ_sa v_perp hΔ_interp hUv_perp hNtU ?_
    have := hDz_eq0
    dsimp only [D_diff] at this
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP_perp_z] at this
    exact this
  conv_lhs => rw [hv_split, map_add, map_add]
  conv_rhs => rw [hv_split, map_add, map_add]
  rw [hpart1, hpart2]

/-- **Corollary 3.3(ii) Necessity (`cor:cont-spec`, Appendix A pp. 19–20)**:
Let `Δ : SheetSpace N →L[ℝ] SheetSpace N` be ANY self-adjoint bounded operator satisfying
`Δ ∘ Φ_k = -(sheetEmbed m N ∘ matCLM E)` and `‖Δ‖ ≤ α_opt` (`α_opt = ‖E‖ > 0`). Then:
1. On `H_k^⊥`, `Δ` obeys the exact Schur-complement pinch
   `|⟪z, (Δ - sheetPadOp (N_0 G N_0ᵀ)) z⟫| ≤ α_opt (‖z‖² - ‖N_0ᵀ (sheetEmbed* z)‖²)`.
2. On the saturation subspace `S_sat = {v ∈ H_fin | (I - U Uᵀ - N_0 N_0ᵀ) v = 0}`,
   `Δ (sheetEmbed m N v) = sheetPadOp Δ_opt (sheetEmbed m N v)`.
3. Consequently, if the Krylov orbit `K_0 = span{B_opt^ℓ v₀ : ℓ ≥ 0}` lies inside `S_sat`,
   then `(A_0 + Δ)^ℓ (sheetEmbed m N v₀) = sheetEmbed m N (B_opt^ℓ v₀)` for every `ℓ ≥ 0`,
   so `sheetEmbed m N v₀` remains trapped inside the finite-dimensional `(A_0 + Δ)`-invariant
   subspace `sheetEmbed '' K_0`. -/
theorem corollary_cont_spec_necessity {m N M_k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {U E : Matrix (Fin m × Fin N) (Fin M_k) ℝ}
    (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian) (hα_pos : 0 < ‖E‖)
    {Δ : SheetSpace N →L[ℝ] SheetSpace N}
    (hΔ_sa : ∀ x y, ⟪Δ x, y⟫_ℝ = ⟪x, Δ y⟫_ℝ)
    (hΔ_norm : ‖Δ‖ ≤ ‖E‖)
    (hΔ_interp : Δ.comp ((sheetEmbed m N).comp (matCLM U)) = -((sheetEmbed m N).comp (matCLM E))) :
    let α := ‖E‖
    let G := Uᵀ * E
    let N_0 := davisN U E hG α
    let Ω_sat : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ := 1 - U * Uᵀ - N_0 * N_0ᵀ
    let Δ_opt := davisDelta U E hG α
    let B_opt := coreMatrix m A + Δ_opt
    let Φ_k := (sheetEmbed m N).comp (matCLM U)
    (∀ z : SheetSpace N, Φ_k.adjoint z = 0 →
      |⟪z, (Δ - sheetPadOp (N_0 * G * N_0ᵀ)) z⟫_ℝ| ≤
        α * (‖z‖ ^ 2 - ‖matCLM N_0ᵀ ((sheetEmbed m N).adjoint z)‖ ^ 2)) ∧
    (∀ v : EuclideanSpace ℝ (Fin m × Fin N), Ω_sat *ᵥ v.ofLp = 0 →
      Δ (sheetEmbed m N v) = sheetPadOp Δ_opt (sheetEmbed m N v)) ∧
    (∀ v₀ : Fin m × Fin N → ℝ, (∀ ℓ : ℕ, Ω_sat *ᵥ ((B_opt ^ ℓ) *ᵥ v₀) = 0) →
      ∀ ℓ : ℕ, ((sheetMap A + Δ) ^ ℓ) (sheetEmbed m N (WithLp.toLp 2 v₀)) =
        sheetEmbed m N (WithLp.toLp 2 ((B_opt ^ ℓ) *ᵥ v₀))) := by
  intro α G N_0 Ω_sat Δ_opt B_opt Φ_k
  have hpinch := necessity_schur_pinch hU hG hα_pos hΔ_sa hΔ_norm hΔ_interp
  have hagree := necessity_agree_on_Ssat hU hG hα_pos hΔ_sa hΔ_norm hΔ_interp
  refine ⟨hpinch, hagree, fun v₀ hK ℓ => ?_⟩
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, add_apply]
    have hA_step : sheetMap A (sheetEmbed m N (WithLp.toLp 2 ((B_opt ^ ℓ) *ᵥ v₀))) =
        sheetEmbed m N (WithLp.toLp 2 (coreMatrix m A *ᵥ ((B_opt ^ ℓ) *ᵥ v₀))) := by
      have := congrArg (fun f => f (WithLp.toLp 2 ((B_opt ^ ℓ) *ᵥ v₀)))
        (sheetMap_comp_sheetEmbed m A)
      simpa [ContinuousLinearMap.comp_apply, matCLM_apply] using this
    have hΔ_step : Δ (sheetEmbed m N (WithLp.toLp 2 ((B_opt ^ ℓ) *ᵥ v₀))) =
        sheetEmbed m N (WithLp.toLp 2 (Δ_opt *ᵥ ((B_opt ^ ℓ) *ᵥ v₀))) := by
      rw [hagree _ (hK ℓ)]
      have := congrArg (fun f => f (WithLp.toLp 2 ((B_opt ^ ℓ) *ᵥ v₀)))
        (sheetPadOp_comp_sheetEmbed Δ_opt)
      simpa [ContinuousLinearMap.comp_apply, matCLM_apply] using this
    rw [hA_step, hΔ_step, ← map_add (sheetEmbed m N)]
    congr 1; ext i
    change (coreMatrix m A *ᵥ ((B_opt ^ ℓ) *ᵥ v₀)) i + (Δ_opt *ᵥ ((B_opt ^ ℓ) *ᵥ v₀)) i =
      (((coreMatrix m A + Δ_opt) * B_opt ^ ℓ) *ᵥ v₀) i
    rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl

end CorollaryContSpecNecessity

section CorollaryContSpecSufficiency

/-- Rank-one bounded operator `x ↦ ⟪v, x⟫ • u` on a real Hilbert space. -/
def rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.smulRight (innerSL ℝ v) u

lemma rankOne_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u v x : E) : rankOne u v x = ⟪v, x⟫_ℝ • u := rfl

lemma rankOne_symm_selfAdj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u v x y : E) :
    ⟪(rankOne u v + rankOne v u) x, y⟫_ℝ = ⟪x, (rankOne u v + rankOne v u) y⟫_ℝ := by
  change ⟪⟪v, x⟫_ℝ • u + ⟪u, x⟫_ℝ • v, y⟫_ℝ = ⟪x, ⟪v, y⟫_ℝ • u + ⟪u, y⟫_ℝ • v⟫_ℝ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm x u, real_inner_comm x v, real_inner_comm v x, real_inner_comm u x]
  ring

/-- Helper: self-adjoint bounded operator `T` with `|⟪z, T z⟫| ≤ C ‖z‖²` satisfies `‖T‖ ≤ C`. -/
lemma selfAdj_opNorm_le_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ z, |⟪z, T z⟫_ℝ| ≤ C * ‖z‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hC (norm_nonneg x)
  have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, mul_zero]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set t : ℝ := Real.sqrt (‖T x‖ / ‖x‖)
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos hxpos)
  have ht2 : t ^ 2 = ‖T x‖ / ‖x‖ := Real.sq_sqrt (div_nonneg hpos.le hxpos.le)
  set y : E := t⁻¹ • T x
  set u : E := t • x
  have hpol : 4 * ⟪u, T y⟫_ℝ = ⟪u + y, T (u + y)⟫_ℝ - ⟪u - y, T (u - y)⟫_ℝ := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, ← hT_sa u y, real_inner_comm (T u) y]
    ring
  have h1 := (abs_le.mp (hquad (u + y))).2
  have h2 := (abs_le.mp (hquad (u - y))).1
  have hpar : ‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hbound : 4 * ⟪u, T y⟫_ℝ ≤ 2 * C * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith
  have hLHS : ⟪u, T y⟫_ℝ = ‖T x‖ ^ 2 := by
    dsimp only [u, y]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul, ← hT_sa, real_inner_self_eq_norm_sq]
  have hu2 : ‖u‖ ^ 2 = ‖T x‖ * ‖x‖ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, mul_pow, ht2]
    field_simp [hxpos.ne']
  have hy2 : ‖y‖ ^ 2 = ‖T x‖ * ‖x‖ := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), mul_pow, inv_pow, ht2]
    field_simp [hpos.ne', hxpos.ne']
  rw [hLHS, hu2, hy2] at hbound
  nlinarith [hpos]

/-- Abstract quadratic norm bound for rank-2 coupled perturbations `Δ_coup = Δ_fin ⊕ J_tail + ω (h χ* + χ h*)`:
if `Δ_fin` has slack `(χ_fin ⬝ᵥ x)² ≤ c_1 * (α (x ⬝ᵥ x) - σ (x ⬝ᵥ Δ_fin x))` on `H_fin` and
`J_tail` satisfies either sub-critical width (`‖J_tail‖ ≤ α_tail < α`, `‖h‖ = 1`, `ω² c_1 ≤ α - α_tail`)
or full-width inverse-moment control (`⟪h, z_2⟫² ≤ c_2 * ⟪z_2, (α I - σ J_tail) z_2⟫`, `ω² c_1 c_2 ≤ 1`),
then `‖Δ_coup‖ ≤ α`. -/
lemma coupled_delta_opNorm_le {m N : ℕ}
    {Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ_herm : Δ_fin.IsHermitian)
    {α c₁ ω : ℝ} (hα_pos : 0 < α) (hc₁_nn : 0 ≤ c₁)
    (χ_fin : Fin m × Fin N → ℝ)
    (hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ x : Fin m × Fin N → ℝ,
      0 ≤ α * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_fin *ᵥ x)) ∧
      (χ_fin ⬝ᵥ x) ^ 2 ≤ c₁ * (α * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_fin *ᵥ x))))
    (J_tail : SheetSpace N →L[ℝ] SheetSpace N)
    (hJ_sa : ∀ x y, ⟪J_tail x, y⟫_ℝ = ⟪x, J_tail y⟫_ℝ)
    (hJ_dom : J_tail.comp (sheetEmbed m N) = 0)
    (hJ_ran : (sheetEmbed m N).adjoint.comp J_tail = 0)
    (h_coup : SheetSpace N) (hh_tail : (sheetEmbed m N).adjoint h_coup = 0)
    (hω_bound :
      (∃ α_tail : ℝ, ‖J_tail‖ ≤ α_tail ∧ α_tail < α ∧ ‖h_coup‖ = 1 ∧
        ω ^ 2 * c₁ ≤ α - α_tail) ∨
      (∃ c₂ : ℝ, 0 < c₂ ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ c₂ *
            ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * c₁ * c₂ ≤ 1)) :
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let Δ_coup : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetPadOp Δ_fin + J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)
    (∀ x y, ⟪Δ_coup x, y⟫_ℝ = ⟪x, Δ_coup y⟫_ℝ) ∧ ‖Δ_coup‖ ≤ α := by
  intro χ Δ_coup
  have hΔ_coup_sa : ∀ x y, ⟪Δ_coup x, y⟫_ℝ = ⟪x, Δ_coup y⟫_ℝ := by
    intro x y
    dsimp only [Δ_coup]
    change ⟪sheetPadOp Δ_fin x + J_tail x + ω • (rankOne h_coup χ + rankOne χ h_coup) x, y⟫_ℝ =
      ⟪x, sheetPadOp Δ_fin y + J_tail y + ω • (rankOne h_coup χ + rankOne χ h_coup) y⟫_ℝ
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      sheetPadOp_selfAdj hΔ_herm, hJ_sa, rankOne_symm_selfAdj]
  refine ⟨hΔ_coup_sa, selfAdj_opNorm_le_of_quad hΔ_coup_sa hα_pos.le fun z => ?_⟩
  rw [abs_le]
  suffices h : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ α * ‖z‖ ^ 2 - σ * ⟪z, Δ_coup z⟫_ℝ by
    have hp := h 1 (by norm_num)
    have hm := h (-1) (by norm_num)
    constructor <;> linarith
  intro σ hσ
  set z_fin := (sheetEmbed m N).adjoint z
  set z_1 := sheetEmbed m N z_fin
  set z_2 := tailProj m N z
  have hz_split : z_1 + z_2 = z := by
    have := congrArg (fun f => f z) (sheetEmbed_proj_add_tailProj m N)
    simpa [z_1, z_2, z_fin] using this
  have hz_2_adj : (sheetEmbed m N).adjoint z_2 = 0 := by
    have := congrArg (fun f => f z) (sheetEmbed_adjoint_comp_tailProj m N)
    simpa [z_2] using this
  have horth12 : ⟪z_1, z_2⟫_ℝ = 0 := by
    dsimp only [z_1]; rw [← ContinuousLinearMap.adjoint_inner_right, hz_2_adj, inner_zero_right]
  have hnorm_split : ‖z‖ ^ 2 = ‖z_fin‖ ^ 2 + ‖z_2‖ ^ 2 := by
    conv_lhs => rw [← hz_split]
    rw [norm_add_sq_real, horth12, mul_zero, add_zero]
    dsimp only [z_1]; rw [sheetEmbed_norm]
  have hΔ1 : ⟪z, sheetPadOp Δ_fin z⟫_ℝ = z_fin.ofLp ⬝ᵥ (Δ_fin *ᵥ z_fin.ofLp) := by
    rw [sheetPadOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, matCLM_apply, PiLp.inner_apply]
    change ∑ i, (Δ_fin *ᵥ z_fin.ofLp) i * z_fin.ofLp i = _
    rw [← dotProduct, dotProduct_comm]
  have hJ2 : ⟪z, J_tail z⟫_ℝ = ⟪z_2, J_tail z_2⟫_ℝ := by
    have hJz : J_tail z = J_tail z_2 := by
      conv_lhs => rw [← hz_split]
      rw [map_add]
      have h0 : J_tail z_1 = 0 := by
        have := congrArg (fun f => f z_fin) hJ_dom; simpa [z_1] using this
      rw [h0, zero_add]
    rw [hJz]
    conv_lhs => rw [← hz_split]
    rw [inner_add_left]
    have h0 : ⟪z_1, J_tail z_2⟫_ℝ = 0 := by
      dsimp only [z_1]; rw [← ContinuousLinearMap.adjoint_inner_right]
      have := congrArg (fun f => f z_2) hJ_ran
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at this
      rw [this, inner_zero_right]
    rw [h0, zero_add]
  have hχz : ⟪χ, z⟫_ℝ = χ_fin ⬝ᵥ z_fin.ofLp := by
    dsimp only [χ]
    rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    change ∑ i, z_fin.ofLp i * χ_fin i = _
    rw [← dotProduct, dotProduct_comm]
  have hhz : ⟪h_coup, z⟫_ℝ = ⟪h_coup, z_2⟫_ℝ := by
    conv_lhs => rw [← hz_split]
    rw [inner_add_right]
    have h0 : ⟪h_coup, z_1⟫_ℝ = 0 := by
      dsimp only [z_1]; rw [← ContinuousLinearMap.adjoint_inner_left, hh_tail, inner_zero_left]
    rw [h0, zero_add]
  have hrk : ⟪z, (rankOne h_coup χ + rankOne χ h_coup) z⟫_ℝ =
      2 * (χ_fin ⬝ᵥ z_fin.ofLp) * ⟪h_coup, z_2⟫_ℝ := by
    change ⟪z, ⟪χ, z⟫_ℝ • h_coup + ⟪h_coup, z⟫_ℝ • χ⟫_ℝ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm h_coup z, real_inner_comm χ z]
    rw [hχz, hhz]; ring
  set q1 := α * (z_fin.ofLp ⬝ᵥ z_fin.ofLp) - σ * (z_fin.ofLp ⬝ᵥ (Δ_fin *ᵥ z_fin.ofLp))
  set q2 := α * ‖z_2‖ ^ 2 - σ * ⟪z_2, J_tail z_2⟫_ℝ
  obtain ⟨hq1_nn, hcs1⟩ := hslack σ hσ z_fin.ofLp
  set cross := σ * ω * (χ_fin ⬝ᵥ z_fin.ofLp) * ⟪h_coup, z_2⟫_ℝ
  have hquad_split : α * ‖z‖ ^ 2 - σ * ⟪z, Δ_coup z⟫_ℝ = q1 + q2 - 2 * cross := by
    dsimp only [Δ_coup, q1, q2, cross]
    change α * ‖z‖ ^ 2 - σ * ⟪z, sheetPadOp Δ_fin z + J_tail z +
      ω • (rankOne h_coup χ + rankOne χ h_coup) z⟫_ℝ = _
    rw [inner_add_right, inner_add_right, inner_smul_right, hΔ1, hJ2, hrk, hnorm_split,
      norm_sq_eq_dotProduct]
    ring
  rw [hquad_split]
  have hcross_sq : cross ^ 2 = ω ^ 2 * (χ_fin ⬝ᵥ z_fin.ofLp) ^ 2 * ⟪h_coup, z_2⟫_ℝ ^ 2 := by
    dsimp only [cross]
    linear_combination (ω ^ 2 * (χ_fin ⬝ᵥ z_fin.ofLp) ^ 2 * ⟪h_coup, z_2⟫_ℝ ^ 2) * hσ
  have hamgm_of_prod : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → c ^ 2 ≤ a * b → 2 * c ≤ a + b := by
    intro a b c ha hb hle
    have hsq' : c ^ 2 ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have := le_of_sq_le_sq hsq' (by linarith)
    linarith
  rcases hω_bound with ⟨α_tail, hJ_le, hαt_lt, hh1, hω_le⟩ | ⟨c₂, hc₂_pos, hC_mom, hω_le⟩
  · have hσ_abs : |σ| = 1 := by
      have : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp this
    have hq2_lb : (α - α_tail) * ‖z_2‖ ^ 2 ≤ q2 := by
      have hcs : |σ * ⟪z_2, J_tail z_2⟫_ℝ| ≤ α_tail * ‖z_2‖ ^ 2 := by
        rw [abs_mul, hσ_abs, one_mul]
        calc |⟪z_2, J_tail z_2⟫_ℝ| ≤ ‖z_2‖ * ‖J_tail z_2‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z_2‖ * (‖J_tail‖ * ‖z_2‖) :=
              mul_le_mul_of_nonneg_left (J_tail.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖z_2‖ * (α_tail * ‖z_2‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hJ_le (norm_nonneg _)) (norm_nonneg _)
          _ = α_tail * ‖z_2‖ ^ 2 := by ring
      dsimp only [q2]; linarith [(abs_le.mp hcs).2]
    have hcs2 : ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ ‖z_2‖ ^ 2 := by
      have h := abs_real_inner_le_norm h_coup z_2
      rw [hh1, one_mul] at h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at this
    have hq2_nn : 0 ≤ q2 := le_trans (mul_nonneg (by linarith) (sq_nonneg _)) hq2_lb
    have hprod : cross ^ 2 ≤ q1 * q2 := by
      rw [hcross_sq]
      calc ω ^ 2 * (χ_fin ⬝ᵥ z_fin.ofLp) ^ 2 * ⟪h_coup, z_2⟫_ℝ ^ 2
          ≤ (ω ^ 2 * (c₁ * q1)) * ‖z_2‖ ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs1 (sq_nonneg _)) hcs2
              (sq_nonneg _) (mul_nonneg (sq_nonneg ω) (mul_nonneg hc₁_nn hq1_nn))
        _ = q1 * ((ω ^ 2 * c₁) * ‖z_2‖ ^ 2) := by ring
        _ ≤ q1 * ((α - α_tail) * ‖z_2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω_le (sq_nonneg _)) hq1_nn
        _ ≤ q1 * q2 := mul_le_mul_of_nonneg_left hq2_lb hq1_nn
    linarith [hamgm_of_prod hq1_nn hq2_nn hprod]
  · have hq2_eq : ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ = q2 := by
      change ⟪z_2, α • z_2 - σ • J_tail z_2⟫_ℝ = _
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmom := hC_mom σ hσ z_2 hz_2_adj
    rw [hq2_eq] at hmom
    have hq2_nn : 0 ≤ q2 :=
      nonneg_of_mul_nonneg_right ((sq_nonneg ⟪h_coup, z_2⟫_ℝ).trans hmom) hc₂_pos
    have hprod : cross ^ 2 ≤ q1 * q2 := by
      rw [hcross_sq]
      calc ω ^ 2 * (χ_fin ⬝ᵥ z_fin.ofLp) ^ 2 * ⟪h_coup, z_2⟫_ℝ ^ 2
          ≤ (ω ^ 2 * (c₁ * q1)) * (c₂ * q2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs1 (sq_nonneg _)) hmom
              (sq_nonneg _) (mul_nonneg (sq_nonneg ω) (mul_nonneg hc₁_nn hq1_nn))
        _ = (ω ^ 2 * c₁ * c₂) * (q1 * q2) := by ring
        _ ≤ 1 * (q1 * q2) := mul_le_mul_of_nonneg_right hω_le (mul_nonneg hq1_nn hq2_nn)
        _ = q1 * q2 := one_mul _
    linarith [hamgm_of_prod hq1_nn hq2_nn hprod]

/-- Helper: `Ω_0 = I - U Uᵀ - N_0 N_0ᵀ` is symmetric PSD and satisfies
`(χ_fin ⬝ᵥ x)² ≤ ν_d * (x ⬝ᵥ (Ω_0 *ᵥ x))` for `χ_fin = Ω_0 *ᵥ v_d` when `ν_d = v_d ⬝ᵥ χ_fin > 0`. -/
lemma davis_omega_cauchy_schwarz {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {d : ℝ} (hd : ‖E‖ ≤ d) (v_d : n → ℝ)
    (hν_pos : 0 < v_d ⬝ᵥ ((1 - U * Uᵀ - davisN U E hG d * (davisN U E hG d)ᵀ) *ᵥ v_d)) :
    let N_d := davisN U E hG d
    let Ω_d := (1 : Matrix n n ℝ) - U * Uᵀ - N_d * N_dᵀ
    let χ_fin := Ω_d *ᵥ v_d
    Uᵀ *ᵥ χ_fin = 0 ∧
    (∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Ω_d *ᵥ x)) ∧
    (∀ x : n → ℝ, (χ_fin ⬝ᵥ x) ^ 2 ≤ (v_d ⬝ᵥ χ_fin) * (x ⬝ᵥ (Ω_d *ᵥ x))) := by
  intro N_d Ω_d χ_fin
  obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU hG hd
  have hNtU : N_dᵀ * U = 0 := by
    have h := congrArg Matrix.transpose hUN
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  have hΩ_t : Ω_dᵀ = Ω_d := by
    dsimp only [Ω_d]
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hUχ : Uᵀ *ᵥ χ_fin = 0 := by
    dsimp only [χ_fin, Ω_d]
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul, sub_self, zero_sub,
      ← Matrix.mul_assoc Uᵀ N_d N_dᵀ, hUN, Matrix.zero_mul, neg_zero, Matrix.zero_mulVec]
  have hΩ_psd : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Ω_d *ᵥ x) := by
    intro x
    set u := Uᵀ *ᵥ x
    set x_perp := x - U *ᵥ u
    have hUxp : Uᵀ *ᵥ x_perp = 0 := by
      dsimp only [x_perp, u]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
    have hpyth : x ⬝ᵥ x = u ⬝ᵥ u + x_perp ⬝ᵥ x_perp := by
      have hx : x = U *ᵥ u + x_perp := by simp [x_perp]
      have horth : (U *ᵥ u) ⬝ᵥ x_perp = 0 := by
        rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
      have hUu : (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = u ⬝ᵥ u := by
        rw [dotProduct_mulVec_self, hU, Matrix.one_mulVec]
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
        dotProduct_comm x_perp _, horth, add_zero, zero_add]
    have hNx : N_dᵀ *ᵥ x = N_dᵀ *ᵥ x_perp := by
      have hx : x = U *ᵥ u + x_perp := by simp [x_perp]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
    have hNle : (N_dᵀ *ᵥ x_perp) ⬝ᵥ (N_dᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
      have hNt : ‖N_dᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
      simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
    have hquad : x ⬝ᵥ (Ω_d *ᵥ x) = x ⬝ᵥ x - u ⬝ᵥ u - (N_dᵀ *ᵥ x) ⬝ᵥ (N_dᵀ *ᵥ x) := by
      dsimp only [Ω_d]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = u ⬝ᵥ u := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : x ⬝ᵥ ((N_d * N_dᵀ) *ᵥ x) = (N_dᵀ *ᵥ x) ⬝ᵥ (N_dᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hpyth, hNx]; linarith
  refine ⟨hUχ, hΩ_psd, fun x => ?_⟩
  set a := v_d ⬝ᵥ χ_fin
  set b := χ_fin ⬝ᵥ x
  set c := x ⬝ᵥ (Ω_d *ᵥ x)
  have hq : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have h := hΩ_psd (t • v_d + x)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    have hsym : x ⬝ᵥ (Ω_d *ᵥ v_d) = v_d ⬝ᵥ (Ω_d *ᵥ x) := by
      rw [dotProduct_comm, mulVec_dotProduct_transpose, hΩ_t]
    have ha_eq : a = v_d ⬝ᵥ (Ω_d *ᵥ v_d) := rfl
    have hb_eq : b = x ⬝ᵥ (Ω_d *ᵥ v_d) := by rw [dotProduct_comm]
    rw [← ha_eq, ← hsym, ← hb_eq] at h
    have hsq : a * t ^ 2 = t * (t * a) := by ring
    linarith
  have h0 := hq (-b / a)
  have ha_pos : 0 < a := hν_pos
  have hid : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
    field_simp [ha_pos.ne']; ring
  rw [hid] at h0
  have := (div_nonneg_iff.mp h0).resolve_right (by intro ⟨_, h⟩; linarith)
  linarith

/-- Helper: strict-`α > ‖E‖` contraction bound `‖davisN U E hG α‖ ≤ ‖E‖ / α` and slack
`Ω_α ⪰ (1 - ‖E‖² / α²) (I - U Uᵀ)`. -/
lemma davisN_strict_alpha_bound {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {U E : Matrix n k ℝ} (hU : Uᵀ * U = 1) (hG : (Uᵀ * E).IsHermitian)
    {α : ℝ} (hα_gt : ‖E‖ < α) :
    let N_α := davisN U E hG α
    let c_α := 1 - ‖E‖ ^ 2 / α ^ 2
    ‖N_α‖ ≤ ‖E‖ / α ∧
    0 < c_α ∧
    ∀ x : n → ℝ,
      c_α * ((x - U *ᵥ (Uᵀ *ᵥ x)) ⬝ᵥ (x - U *ᵥ (Uᵀ *ᵥ x))) ≤
        x ⬝ᵥ ((1 - U * Uᵀ - N_α * N_αᵀ) *ᵥ x) := by
  intro N_α c_α
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg E) hα_gt
  set α_opt := ‖E‖
  set G := Uᵀ * E
  obtain ⟨_, hUN, _⟩ := davisN_properties hU hG hα_gt.le
  have hGnorm : ‖G‖ ≤ α_opt := by
    calc ‖G‖ ≤ ‖Uᵀ‖ * ‖E‖ := Matrix.l2_opNorm_mul Uᵀ E
      _ ≤ 1 * α_opt := mul_le_mul (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_isometry hU)
          le_rfl (norm_nonneg E) zero_le_one
      _ = α_opt := one_mul _
  have hN_ratio : ‖N_α‖ ≤ α_opt / α := by
    rw [l2_opNorm_le_iff_dotProduct (div_nonneg (norm_nonneg E) hα_pos.le)]
    intro y
    have hdom := (davis_perp_le_M hU hG (le_rfl : ‖E‖ ≤ α_opt)).2.2
    set w := davisMPinv hG α *ᵥ y
    have h1 : (N_α *ᵥ y) ⬝ᵥ (N_α *ᵥ y) ≤ (davisM hG α_opt *ᵥ w) ⬝ᵥ (davisM hG α_opt *ᵥ w) := by
      dsimp only [N_α, davisN]
      rw [← Matrix.mulVec_mulVec]
      exact hdom w
    set V := hG.eigenvectorUnitary.1
    set z := Vᵀ *ᵥ y
    have h2 : (davisM hG α_opt *ᵥ w) ⬝ᵥ (davisM hG α_opt *ᵥ w) =
        ∑ i, ((α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2)) * (z i) ^ 2 := by
      have hprod : davisMPinv hG α * (davisM hG α_opt * davisM hG α_opt) * davisMPinv hG α =
          V * Matrix.diagonal (fun i =>
            (α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2)) * Vᵀ := by
        rw [davisM, davisMPinv, conj_diag_mul_ct, conj_diag_mul_ct, conj_diag_mul_ct]
        congr 3; ext i
        have hev : (hG.eigenvalues i) ^ 2 ≤ α_opt ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_eigenvalue_le_l2_opNorm hG i).trans hGnorm) 2
        have hpos_i : 0 < α ^ 2 - (hG.eigenvalues i) ^ 2 := by nlinarith [hα_gt, norm_nonneg E]
        simp only [hpos_i, ↓reduceIte]
        have hsr1 := Real.mul_self_sqrt (sub_nonneg.mpr hev)
        have hsr2 := Real.mul_self_sqrt hpos_i.le
        have hsr2_ne : Real.sqrt (α ^ 2 - (hG.eigenvalues i) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_i).ne'
        field_simp [hsr2_ne]
        nlinarith [hsr1, hsr2]
      calc (davisM hG α_opt *ᵥ w) ⬝ᵥ (davisM hG α_opt *ᵥ w)
          = w ⬝ᵥ ((davisM hG α_opt * davisM hG α_opt) *ᵥ w) := by
              rw [dotProduct_mulVec_self, davisM_transpose]
        _ = y ⬝ᵥ ((davisMPinv hG α * (davisM hG α_opt * davisM hG α_opt) * davisMPinv hG α) *ᵥ y) := by
              dsimp only [w]
              rw [mulVec_dotProduct_transpose, davisMPinv_transpose, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = z ⬝ᵥ (Matrix.diagonal (fun i =>
              (α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2)) *ᵥ z) := by
              rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                dotProduct_comm y _, mulVec_dotProduct_transpose, dotProduct_comm]
        _ = ∑ i, ((α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2)) * (z i) ^ 2 := by
              simp [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    have h3 : ∑ i, ((α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2)) * (z i) ^ 2 ≤
        (α_opt / α) ^ 2 * (z ⬝ᵥ z) := by
      rw [dotProduct_self_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hev : (hG.eigenvalues i) ^ 2 ≤ α_opt ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_eigenvalue_le_l2_opNorm hG i).trans hGnorm) 2
      have hpos_i : 0 < α ^ 2 - (hG.eigenvalues i) ^ 2 := by nlinarith [hα_gt, norm_nonneg E]
      have hfrac : (α_opt ^ 2 - (hG.eigenvalues i) ^ 2) / (α ^ 2 - (hG.eigenvalues i) ^ 2) ≤
          (α_opt / α) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hpos_i (sq_pos_of_pos hα_pos)]
        have hlt_sq : α_opt ^ 2 < α ^ 2 := by nlinarith [hα_gt, norm_nonneg E]
        nlinarith [sq_nonneg (hG.eigenvalues i)]
      exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
    have hz_eq : z ⬝ᵥ z = y ⬝ᵥ y := by
      dsimp only [z]; rw [dotProduct_mulVec_self, Matrix.transpose_transpose,
        unitary_right_ct hG, Matrix.one_mulVec]
    rw [hz_eq] at h3
    exact h1.trans (h2.trans_le h3)
  have hc_pos : 0 < c_α := by
    dsimp only [c_α]
    have : α_opt ^ 2 / α ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hα_pos)).mpr (by nlinarith [hα_gt, norm_nonneg E])
    linarith
  refine ⟨hN_ratio, hc_pos, fun x => ?_⟩
  set u := Uᵀ *ᵥ x
  set x_perp := x - U *ᵥ u
  have hUxp : Uᵀ *ᵥ x_perp = 0 := by
    dsimp only [x_perp, u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
  have hpyth : x ⬝ᵥ x = u ⬝ᵥ u + x_perp ⬝ᵥ x_perp := by
    have hx : x = U *ᵥ u + x_perp := by simp [x_perp]
    have horth : (U *ᵥ u) ⬝ᵥ x_perp = 0 := by
      rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
    have hUu : (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = u ⬝ᵥ u := by
      rw [dotProduct_mulVec_self, hU, Matrix.one_mulVec]
    conv_lhs => rw [hx]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
      dotProduct_comm x_perp _, horth, add_zero, zero_add]
  have hNx : N_αᵀ *ᵥ x = N_αᵀ *ᵥ x_perp := by
    have hx : x = U *ᵥ u + x_perp := by simp [x_perp]
    have hNtU : N_αᵀ * U = 0 := by
      have h := congrArg Matrix.transpose hUN
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
  have hNle : (N_αᵀ *ᵥ x_perp) ⬝ᵥ (N_αᵀ *ᵥ x_perp) ≤ (α_opt / α) ^ 2 * (x_perp ⬝ᵥ x_perp) := by
    have hNt : ‖N_αᵀ‖ ≤ α_opt / α := by rwa [l2_opNorm_transpose]
    exact (l2_opNorm_le_iff_dotProduct (div_nonneg (norm_nonneg E) hα_pos.le)).mp hNt x_perp
  have hquad : x ⬝ᵥ ((1 - U * Uᵀ - N_α * N_αᵀ) *ᵥ x) =
      x ⬝ᵥ x - u ⬝ᵥ u - (N_αᵀ *ᵥ x) ⬝ᵥ (N_αᵀ *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
    have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = u ⬝ᵥ u := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
    have h2 : x ⬝ᵥ ((N_α * N_αᵀ) *ᵥ x) = (N_αᵀ *ᵥ x) ⬝ᵥ (N_αᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
    rw [h1, h2]
  rw [hquad, hpyth, hNx]
  dsimp only [c_α]
  rw [div_pow] at hNle
  nlinarith

/-- **Corollary 3.3(ii) Sufficiency (`cor:cont-spec`, eq. (3.3), exact norm `α_opt`)**:
Under the setting of Theorem 3.1 with `U = U_+ I_under`, `E = A₀ U - U_+ T_under`, `α_opt = ‖E‖ > 0`,
and `K_0 ⊈ S_sat`, suppose `v_d` obeys `ν_d := v_d ⬝ᵥ (Ω_0 v_d) > 0` where
`Ω_0 = I - U Uᵀ - N_0 N_0ᵀ` and `χ_fin := Ω_0 v_d`.
Given ANY self-adjoint tail operator `J_tail` supported on `H_tail` and coupling vector
`h_coup ∈ H_tail`:
- **(Sub-critical width)** `‖J_tail‖ ≤ α_tail < α_opt`, `‖h_coup‖ = 1`, and
  `ω² ν_d ≤ α_opt (α_opt - α_tail)`, OR
- **(Full width with finite endpoint inverse moment)**
  `∀ σ ∈ {±1}, ∀ z_2 ∈ H_tail, ⟪h_coup, z_2⟫² ≤ (C_eff / α_opt) ⟪z_2, (α_opt I - σ J_tail) z_2⟫`
  (`C_eff > 0`) and `ω² ν_d C_eff ≤ α_opt²`,
then the rank-2 coupled operator
`Δ_coup := sheetPadOp Δ_opt + J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)`
(`χ := sheetEmbed m N (WithLp.toLp 2 χ_fin)`, `B_coup := α_opt⁻¹ • Δ_coup`)
produces an admissible `LiftedRealization` of **exact norm `α_opt`** (`‖B_coup‖ = 1`) with
`spec(A_coup) ⊆ Λ_{α_opt}`. -/
theorem corollary_cont_spec_coupled {m N M_k M : ℕ} (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (v_d : Fin m × Fin N → ℝ)
    (J_tail : SheetSpace N →L[ℝ] SheetSpace N)
    (hJ_sa : ∀ x y, ⟪J_tail x, y⟫_ℝ = ⟪x, J_tail y⟫_ℝ)
    (hJ_dom : J_tail.comp (sheetEmbed m N) = 0)
    (hJ_ran : (sheetEmbed m N).adjoint.comp J_tail = 0)
    (h_coup : SheetSpace N) (hh_tail : (sheetEmbed m N).adjoint h_coup = 0)
    (ω : ℝ) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let N_0 := davisN U E hG α_opt
    let Ω_0 := (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) - U * Uᵀ - N_0 * N_0ᵀ
    let χ_fin : Fin m × Fin N → ℝ := Ω_0 *ᵥ v_d
    let ν_d : ℝ := v_d ⬝ᵥ χ_fin
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let Δ_coup : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetPadOp Δ_opt + J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)
    let B_coup : SheetSpace N →L[ℝ] SheetSpace N := α_opt⁻¹ • Δ_coup
    0 < α_opt → 0 < ν_d →
    ((∃ α_tail : ℝ, ‖J_tail‖ ≤ α_tail ∧ α_tail < α_opt ∧ ‖h_coup‖ = 1 ∧
        ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail)) ∨
      (∃ C_eff : ℝ, 0 < C_eff ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ (C_eff / α_opt) *
            ⟪z_2, (α_opt • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * ν_d * C_eff ≤ α_opt ^ 2)) →
    ∃ (real : LiftedRealization hM sd T_under Q α_opt),
      real.B = B_coup ∧ real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      ‖B_coup‖ = 1 ∧
      (∀ μ ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α_opt) := by
  intro U_plus U E hU_plus hG α_opt Δ_opt N_0 Ω_0 χ_fin ν_d χ Φ_opt J_opt D_opt Δ_coup B_coup
    hα_pos hν_pos hω_bound
  obtain ⟨real0, hB0, hΦ0, hD0, hαB0, _, _, _, _, hmin0⟩ :=
    theorem_minimal_Q hm hN hM sd hTk hGram hR
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, _, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  obtain ⟨hUχ, hΩ_psd, hχ_cs⟩ := davis_omega_cauchy_schwarz hU_iso hG le_rfl v_d hν_pos
  have hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ x : Fin m × Fin N → ℝ,
      0 ≤ α_opt * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_opt *ᵥ x)) ∧
      (χ_fin ⬝ᵥ x) ^ 2 ≤ (ν_d / α_opt) * (α_opt * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_opt *ᵥ x))) := by
    intro σ hσ x
    have hds := davis_slack_quad hU_iso hG (le_rfl : ‖E‖ ≤ α_opt) hσ x
    conv_rhs at hds =>
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hnn : 0 ≤ α_opt * (x ⬝ᵥ (Ω_0 *ᵥ x)) := mul_nonneg hα_pos.le (hΩ_psd x)
    refine ⟨hnn.trans hds, ?_⟩
    have h1 := hχ_cs x
    have h2 : (ν_d / α_opt) * (α_opt * (x ⬝ᵥ (Ω_0 *ᵥ x))) = ν_d * (x ⬝ᵥ (Ω_0 *ᵥ x)) := by
      field_simp [hα_pos.ne']
    rw [← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hds (div_nonneg hν_pos.le hα_pos.le))
  have hω_abs :
      (∃ α_tail : ℝ, ‖J_tail‖ ≤ α_tail ∧ α_tail < α_opt ∧ ‖h_coup‖ = 1 ∧
        ω ^ 2 * (ν_d / α_opt) ≤ α_opt - α_tail) ∨
      (∃ c₂ : ℝ, 0 < c₂ ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ c₂ *
            ⟪z_2, (α_opt • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * (ν_d / α_opt) * c₂ ≤ 1) := by
    rcases hω_bound with ⟨α_tail, h1, h2, h3, h4⟩ | ⟨C_eff, h1, h2, h3⟩
    · left; refine ⟨α_tail, h1, h2, h3, ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hα_pos]; linarith
    · right; refine ⟨C_eff / α_opt, div_pos h1 hα_pos, h2, ?_⟩
      have heq : ω ^ 2 * (ν_d / α_opt) * (C_eff / α_opt) = (ω ^ 2 * ν_d * C_eff) / α_opt ^ 2 := by
        ring
      rw [heq, div_le_one (sq_pos_of_pos hα_pos)]; exact h3
  obtain ⟨hΔ_coup_sa, hΔ_coup_norm_le⟩ :=
    coupled_delta_opNorm_le hΔ_herm hα_pos (div_nonneg hν_pos.le hα_pos.le) χ_fin hslack
      J_tail hJ_sa hJ_dom hJ_ran h_coup hh_tail hω_abs
  have hB_coup_sa : ∀ x y, ⟪B_coup x, y⟫_ℝ = ⟪x, B_coup y⟫_ℝ := by
    intro x y; dsimp only [B_coup]
    change ⟪α_opt⁻¹ • Δ_coup x, y⟫_ℝ = ⟪x, α_opt⁻¹ • Δ_coup y⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hΔ_coup_sa]
  have hB_coup_norm_le : ‖B_coup‖ ≤ 1 := by
    dsimp only [B_coup]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    calc α_opt⁻¹ * ‖Δ_coup‖ ≤ α_opt⁻¹ * α_opt :=
          mul_le_mul_of_nonneg_left hΔ_coup_norm_le (inv_pos.mpr hα_pos).le
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  have hαBc : α_opt • B_coup = Δ_coup := by
    dsimp only [B_coup]; rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  have hrec : (sheetMap A + α_opt • B_coup).comp (Φ_opt.comp (matCLM (prefixIncl hM))) =
      Φ_opt.comp (matCLM T_under) := by
    rw [hαBc]
    have hχ_perp : ∀ x, ⟪χ, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ = 0 := by
      intro x; dsimp only [χ, Φ_opt]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (matCLM U_plus),
        matCLM_comp, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        sheetEmbed_isometry, one_apply_eq_self, matCLM_apply, PiLp.inner_apply]
      change ∑ i, (U *ᵥ x.ofLp) i * χ_fin i = 0
      rw [← dotProduct, mulVec_dotProduct_transpose, hUχ, dotProduct_zero]
    have hh_perp : ∀ x, ⟪h_coup, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ = 0 := by
      intro x; dsimp only [Φ_opt]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        hh_tail, inner_zero_left]
    have hextra : (J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)).comp
        (Φ_opt.comp (matCLM (prefixIncl hM))) = 0 := by
      ext1 x
      change J_tail (Φ_opt (matCLM (prefixIncl hM) x)) +
        ω • (⟪χ, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ • h_coup +
          ⟪h_coup, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ • χ) = 0
      rw [hχ_perp x, hh_perp x, zero_smul, zero_smul, add_zero, smul_zero, add_zero]
      dsimp only [Φ_opt]
      rw [ContinuousLinearMap.comp_apply]
      have := congrArg (fun f => f (matCLM U_plus (matCLM (prefixIncl hM) x))) hJ_dom
      simpa using this
    have hsplit : Δ_coup = α_opt • real0.B + (J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)) := by
      rw [hB0, hαB0]; dsimp only [Δ_coup]; abel
    rw [hsplit, ← add_assoc, ContinuousLinearMap.add_comp, hextra, add_zero,
      show Φ_opt = real0.Φ_plus from hΦ0.symm]
    exact real0.hrec
  have hB_coup_norm_ge : 1 ≤ ‖B_coup‖ := by
    have hΔ_ge : α_opt ≤ ‖Δ_coup‖ := by
      refine hmin0 Δ_coup ?_
      rw [← hαBc]
      change (sheetMap A + α_opt • B_coup).comp (real0.Φ_plus.comp (matCLM (prefixIncl hM))) = _
      rw [show real0.Φ_plus = Φ_opt from hΦ0]; exact hrec
    dsimp only [B_coup]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    calc (1 : ℝ) = α_opt⁻¹ * α_opt := (inv_mul_cancel₀ hα_pos.ne').symm
      _ ≤ α_opt⁻¹ * ‖Δ_coup‖ := mul_le_mul_of_nonneg_left hΔ_ge (inv_pos.mpr hα_pos).le
  have hΦ_iso : Φ_opt.adjoint.comp Φ_opt = 1 := by
    rw [show Φ_opt = real0.Φ_plus from hΦ0.symm]; exact real0.hΦ_iso
  have hD_recov : D_opt.comp Φ_opt = matCLM Q := by
    rw [show D_opt = real0.D from hD0.symm, show Φ_opt = real0.Φ_plus from hΦ0.symm]
    exact real0.hD_recov
  have hD_align : ∀ i : Fin sd.s, D_opt.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D_opt := by
    intro i; rw [show D_opt = real0.D from hD0.symm]; exact real0.hD_align i
  let real : LiftedRealization hM sd T_under Q α_opt :=
    ⟨hα_pos.le, B_coup, hB_coup_sa, hB_coup_norm_le, Φ_opt, hΦ_iso, hrec,
      D_opt, hD_recov, hD_align⟩
  exact ⟨real, rfl, rfl, rfl, le_antisymm hB_coup_norm_le hB_coup_norm_ge,
    (lemma_core_identities real).2.2.2.2⟩

/-- **Schur-complement / Sherman–Morrison rank-2 resolvent identity** (Appendix A, line 515):
For any uncoupled block-diagonal operator `A_unc` on `E` with resolvent `R_unc` (`R_unc (A_unc - z I) = 1`),
`χ ∈ H_fin`, `h ∈ H_tail` obeying `⟪h, R_unc χ⟫ = 0`, `⟪h, R_unc φ_1⟫ = 0`,
and rank-2 coupling `V = ω (rankOne h χ + rankOne χ h)`, if `R_coup` satisfies
`(A_unc + V - z I) R_coup = 1` and `1 - ω² φ_2 M_tail ≠ 0`, then
`⟪φ_1_vec, R_coup φ_1_vec⟫ = ⟪φ_1_vec, R_unc φ_1_vec⟫ + ω² φ_1² M_tail / (1 - ω² φ_2 M_tail)`. -/
theorem coupled_resolvent_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (A_unc R_unc R_coup : E →L[ℝ] E) (z ω : ℝ) (φ_1_vec χ h : E)
    (hR_unc_sa : ∀ x y, ⟪R_unc x, y⟫_ℝ = ⟪x, R_unc y⟫_ℝ)
    (hR_unc : R_unc.comp (A_unc - z • 1) = 1)
    (hR_coup : (A_unc + ω • (rankOne h χ + rankOne χ h) - z • 1).comp R_coup = 1)
    (h_orth1 : ⟪h, R_unc χ⟫_ℝ = 0)
    (h_orth2 : ⟪h, R_unc φ_1_vec⟫_ℝ = 0)
    (hdenom : 1 - ω ^ 2 * ⟪χ, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ ≠ 0) :
    ⟪φ_1_vec, R_coup φ_1_vec⟫_ℝ =
      ⟪φ_1_vec, R_unc φ_1_vec⟫_ℝ +
        (ω ^ 2 * ⟪φ_1_vec, R_unc χ⟫_ℝ ^ 2 * ⟪h, R_unc h⟫_ℝ) /
          (1 - ω ^ 2 * ⟪χ, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ) := by
  set y := R_coup φ_1_vec
  set a := ⟪χ, y⟫_ℝ
  set b := ⟪h, y⟫_ℝ
  have hres_eq : (A_unc - z • 1) y + ω • (a • h + b • χ) = φ_1_vec := by
    have h1 := congrArg (fun f => f φ_1_vec) hR_coup
    have h2 : (A_unc + ω • (rankOne h χ + rankOne χ h) - z • 1) y =
        (A_unc - z • 1) y + ω • (a • h + b • χ) := by
      change (A_unc y + ω • (⟪χ, y⟫_ℝ • h + ⟪h, y⟫_ℝ • χ)) - z • y =
        (A_unc y - z • y) + ω • (a • h + b • χ)
      abel
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1
    rw [← h2]; exact h1
  have hy_eq : y + ω • (a • R_unc h + b • R_unc χ) = R_unc φ_1_vec := by
    have h1 := congrArg R_unc hres_eq
    rw [map_add, map_smul, map_add, map_smul, map_smul,
      ← ContinuousLinearMap.comp_apply R_unc, hR_unc, one_apply_eq_self] at h1
    exact h1
  have h_orth1' : ⟪χ, R_unc h⟫_ℝ = 0 := by
    rw [← hR_unc_sa, real_inner_comm, h_orth1]
  have h_eq_a : a + ω * b * ⟪χ, R_unc χ⟫_ℝ = ⟪χ, R_unc φ_1_vec⟫_ℝ := by
    have h1 := congrArg (fun u => ⟪χ, u⟫_ℝ) hy_eq
    simp only [inner_add_right, inner_smul_right, h_orth1', mul_zero, zero_add] at h1
    linarith
  have h_eq_b : b + ω * a * ⟪h, R_unc h⟫_ℝ = 0 := by
    have h1 := congrArg (fun u => ⟪h, u⟫_ℝ) hy_eq
    simp only [inner_add_right, inner_smul_right, h_orth1, h_orth2, mul_zero, add_zero] at h1
    linarith
  have h_eq_φ : ⟪φ_1_vec, y⟫_ℝ + ω * b * ⟪φ_1_vec, R_unc χ⟫_ℝ = ⟪φ_1_vec, R_unc φ_1_vec⟫_ℝ := by
    have h1 := congrArg (fun u => ⟪φ_1_vec, u⟫_ℝ) hy_eq
    have h_orth2' : ⟪φ_1_vec, R_unc h⟫_ℝ = 0 := by
      rw [← hR_unc_sa, real_inner_comm, h_orth2]
    simp only [inner_add_right, inner_smul_right, h_orth2', mul_zero, zero_add] at h1
    linarith
  have hφ_sym : ⟪χ, R_unc φ_1_vec⟫_ℝ = ⟪φ_1_vec, R_unc χ⟫_ℝ := by
    rw [← hR_unc_sa, real_inner_comm]
  have hb_solve : b * (1 - ω ^ 2 * ⟪χ, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ) =
      -(ω * ⟪φ_1_vec, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ) := by
    linear_combination h_eq_b - ω * ⟪h, R_unc h⟫_ℝ * h_eq_a - ω * ⟪h, R_unc h⟫_ℝ * hφ_sym
  have hb_val : b = -(ω * ⟪φ_1_vec, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ) /
      (1 - ω ^ 2 * ⟪χ, R_unc χ⟫_ℝ * ⟪h, R_unc h⟫_ℝ) := by
    rw [eq_div_iff hdenom]; exact hb_solve
  rw [show ⟪φ_1_vec, R_coup φ_1_vec⟫_ℝ = ⟪φ_1_vec, R_unc φ_1_vec⟫_ℝ - ω * b * ⟪φ_1_vec, R_unc χ⟫_ℝ
    from by linarith [h_eq_φ], hb_val]
  field_simp [hdenom]
  ring

/-- **Transformed Stieltjes AC spectral density positivity formula** (Appendix A, line 519):
For any real `φ_1 ≠ 0`, `ω ≠ 0`, `φ_2`, and complex boundary value `M` with `Im M = π w̃ > 0`,
`Im (ω² φ_1² M / (1 - ω² φ_2 M)) / π = ω² φ_1² w̃ / ((1 - ω² φ_2 Re M)² + (π ω² φ_2 w̃)²) > 0`. -/
theorem stieltjes_ac_density_pos {ω φ₁ φ₂ w_tilde : ℝ} (hω : ω ≠ 0) (hφ₁ : φ₁ ≠ 0)
    (hw : 0 < w_tilde) (M : ℂ) (hIm : M.im = Real.pi * w_tilde) :
    let num : ℂ := ((ω ^ 2 * φ₁ ^ 2 : ℝ) : ℂ) * M
    let den : ℂ := (1 : ℂ) - ((ω ^ 2 * φ₂ : ℝ) : ℂ) * M
    den ≠ 0 ∧
    (num / den).im / Real.pi =
      (ω ^ 2 * φ₁ ^ 2 * w_tilde) /
        ((1 - ω ^ 2 * φ₂ * M.re) ^ 2 + (Real.pi * ω ^ 2 * φ₂ * w_tilde) ^ 2) ∧
    0 < (num / den).im / Real.pi := by
  intro num den
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_re : den.re = 1 - ω ^ 2 * φ₂ * M.re := by
    dsimp only [den]
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hden_im : den.im = -(Real.pi * ω ^ 2 * φ₂ * w_tilde) := by
    dsimp only [den]
    rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hIm]
    ring
  have hden_normSq : Complex.normSq den =
      (1 - ω ^ 2 * φ₂ * M.re) ^ 2 + (Real.pi * ω ^ 2 * φ₂ * w_tilde) ^ 2 := by
    rw [Complex.normSq_apply, hden_re, hden_im]; ring
  have hden_pos : 0 < Complex.normSq den := by
    rw [hden_normSq]
    by_cases hφ₂ : φ₂ = 0
    · simp [hφ₂]
    · have : 0 < (Real.pi * ω ^ 2 * φ₂ * w_tilde) ^ 2 := by
        apply sq_pos_of_ne_zero; positivity
      nlinarith [sq_nonneg (1 - ω ^ 2 * φ₂ * M.re)]
  have hden_ne : den ≠ 0 := Complex.normSq_pos.mp hden_pos
  have him_eq : (num / den).im / Real.pi =
      (ω ^ 2 * φ₁ ^ 2 * w_tilde) /
        ((1 - ω ^ 2 * φ₂ * M.re) ^ 2 + (Real.pi * ω ^ 2 * φ₂ * w_tilde) ^ 2) := by
    rw [Complex.div_im, hden_normSq, hden_re, hden_im]
    have hnum_re : num.re = ω ^ 2 * φ₁ ^ 2 * M.re := by
      dsimp only [num]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hnum_im : num.im = ω ^ 2 * φ₁ ^ 2 * (Real.pi * w_tilde) := by
      dsimp only [num]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hIm]; ring
    rw [hnum_re, hnum_im]
    field_simp [hpi.ne', (hden_normSq ▸ hden_pos).ne']
    ring
  refine ⟨hden_ne, him_eq, ?_⟩
  rw [him_eq]
  apply div_pos
  · have : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have : 0 < φ₁ ^ 2 := sq_pos_of_ne_zero hφ₁
    positivity
  · rwa [← hden_normSq]

/-- **Strict-`α > α_opt` coupling restoration** (Corollary 3.3(ii) end & Theorem 6.1(i)):
For ANY `α > α_opt = ‖E‖`, Davis's completion `Δ_α = davisDelta U E hG α` satisfies
`‖davisN U E hG α‖ ≤ α_opt / α`, hence `Ω_α = I - U Uᵀ - N_α N_αᵀ ⪰ c_α (I - U Uᵀ)` with
`c_α := 1 - α_opt² / α² > 0`. Consequently, ANY unit vector `χ_fin ∈ H_rem` (`Uᵀ χ_fin = 0`,
`‖χ_fin‖ = 1`, e.g., `φ_m` in the scalar case or any unit `φ_end ∈ ran(Φ_{opt,[m]})` in the
variable-block case) gives an admissible coupled realization of norm `≤ α` under either
`ω² ≤ α (α - α_tail) c_α` (`α_tail < α`) or `ω² C_eff ≤ α² c_α` (`α_tail = α`). -/
theorem corollary_cont_spec_strict_alpha {m N M_k M : ℕ} (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (α : ℝ) (χ_fin : Fin m × Fin N → ℝ)
    (J_tail : SheetSpace N →L[ℝ] SheetSpace N)
    (hJ_sa : ∀ x y, ⟪J_tail x, y⟫_ℝ = ⟪x, J_tail y⟫_ℝ)
    (hJ_dom : J_tail.comp (sheetEmbed m N) = 0)
    (hJ_ran : (sheetEmbed m N).adjoint.comp J_tail = 0)
    (h_coup : SheetSpace N) (hh_tail : (sheetEmbed m N).adjoint h_coup = 0)
    (ω : ℝ) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_α := davisDelta U E hG α
    let c_α := 1 - ‖E‖ ^ 2 / α ^ 2
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let Δ_coup : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetPadOp Δ_α + J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)
    let B_coup : SheetSpace N →L[ℝ] SheetSpace N := α⁻¹ • Δ_coup
    ‖E‖ < α → Uᵀ *ᵥ χ_fin = 0 → χ_fin ⬝ᵥ χ_fin = 1 →
    ((∃ α_tail : ℝ, ‖J_tail‖ ≤ α_tail ∧ α_tail < α ∧ ‖h_coup‖ = 1 ∧
        ω ^ 2 ≤ α * (α - α_tail) * c_α) ∨
      (∃ C_eff : ℝ, 0 < C_eff ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ (C_eff / α) *
            ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * C_eff ≤ α ^ 2 * c_α)) →
    ∃ (real : LiftedRealization hM sd T_under Q α),
      real.B = B_coup ∧ real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      ‖davisN U E hG α‖ ≤ ‖E‖ / α ∧
      (∀ μ ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α) := by
  intro U_plus U E hU_plus hG Δ_α c_α χ Φ_opt J_opt D_opt Δ_coup B_coup
    hα_gt hUχ hχ_unit hω_bound
  obtain ⟨real0, _, hΦ0, hD0, _, _, _, _, _, _⟩ :=
    theorem_minimal_Q hm hN hM sd hTk hGram hR
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg E) hα_gt
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, hΔ_interp, _, _⟩ := davisDelta_properties hU_iso hG hα_gt.le
  obtain ⟨hN_ratio, hc_pos, hΩ_ge⟩ := davisN_strict_alpha_bound hU_iso hG hα_gt
  have hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ x : Fin m × Fin N → ℝ,
      0 ≤ α * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_α *ᵥ x)) ∧
      (χ_fin ⬝ᵥ x) ^ 2 ≤ (1 / (α * c_α)) * (α * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_α *ᵥ x))) := by
    intro σ hσ x
    set xp := x - U *ᵥ (Uᵀ *ᵥ x)
    have hxp_nn : 0 ≤ xp ⬝ᵥ xp := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hds := davis_slack_quad hU_iso hG hα_gt.le hσ x
    conv_rhs at hds =>
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hge : α * c_α * (xp ⬝ᵥ xp) ≤ α * (x ⬝ᵥ x) - σ * (x ⬝ᵥ (Δ_α *ᵥ x)) := by
      have h2 := mul_le_mul_of_nonneg_left (hΩ_ge x) hα_pos.le
      linarith
    have hχ_cs : (χ_fin ⬝ᵥ x) ^ 2 ≤ xp ⬝ᵥ xp := by
      have hχ_xp : χ_fin ⬝ᵥ x = χ_fin ⬝ᵥ xp := by
        dsimp only [xp]
        rw [dotProduct_sub]
        have h0 : χ_fin ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = 0 := by
          rw [dotProduct_comm, mulVec_dotProduct_transpose, hUχ, dotProduct_zero]
        rw [h0, sub_zero]
      rw [hχ_xp]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ χ_fin xp
      have hχ1 : ∑ i, χ_fin i ^ 2 = 1 := by rwa [← dotProduct_self_eq_sum_sq]
      rw [hχ1, one_mul] at h1
      simpa [dotProduct, sq] using h1
    have hc_pos' : 0 < c_α := hc_pos
    refine ⟨(mul_nonneg (mul_nonneg hα_pos.le hc_pos'.le) hxp_nn).trans hge, ?_⟩
    have h2 : (1 / (α * c_α)) * (α * c_α * (xp ⬝ᵥ xp)) = xp ⬝ᵥ xp := by
      field_simp [hα_pos.ne', hc_pos'.ne']
    rw [← h2] at hχ_cs
    exact hχ_cs.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  have hω_abs :
      (∃ α_tail : ℝ, ‖J_tail‖ ≤ α_tail ∧ α_tail < α ∧ ‖h_coup‖ = 1 ∧
        ω ^ 2 * (1 / (α * c_α)) ≤ α - α_tail) ∨
      (∃ c₂ : ℝ, 0 < c₂ ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ c₂ *
            ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * (1 / (α * c_α)) * c₂ ≤ 1) := by
    have hc_pos' : 0 < c_α := hc_pos
    have hαc_pos : 0 < α * c_α := mul_pos hα_pos hc_pos'
    rcases hω_bound with ⟨α_tail, h1, h2, h3, h4⟩ | ⟨C_eff, h1, h2, h3⟩
    · left; refine ⟨α_tail, h1, h2, h3, ?_⟩
      rw [mul_one_div, div_le_iff₀ hαc_pos]; linarith
    · right; refine ⟨C_eff / α, div_pos h1 hα_pos, h2, ?_⟩
      have heq : ω ^ 2 * (1 / (α * c_α)) * (C_eff / α) = (ω ^ 2 * C_eff) / (α ^ 2 * c_α) := by
        field_simp [hα_pos.ne', hc_pos'.ne']
      rw [heq, div_le_one (mul_pos (sq_pos_of_pos hα_pos) hc_pos')]; exact h3
  obtain ⟨hΔ_coup_sa, hΔ_coup_norm_le⟩ :=
    coupled_delta_opNorm_le hΔ_herm hα_pos (by positivity) χ_fin hslack
      J_tail hJ_sa hJ_dom hJ_ran h_coup hh_tail hω_abs
  have hB_coup_sa : ∀ x y, ⟪B_coup x, y⟫_ℝ = ⟪x, B_coup y⟫_ℝ := by
    intro x y; dsimp only [B_coup]
    change ⟪α⁻¹ • Δ_coup x, y⟫_ℝ = ⟪x, α⁻¹ • Δ_coup y⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hΔ_coup_sa]
  have hB_coup_norm_le : ‖B_coup‖ ≤ 1 := by
    dsimp only [B_coup]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    calc α⁻¹ * ‖Δ_coup‖ ≤ α⁻¹ * α :=
          mul_le_mul_of_nonneg_left hΔ_coup_norm_le (inv_pos.mpr hα_pos).le
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  have hrec : (sheetMap A + α • B_coup).comp (Φ_opt.comp (matCLM (prefixIncl hM))) =
      Φ_opt.comp (matCLM T_under) := by
    have hαBc : α • B_coup = Δ_coup := by
      dsimp only [B_coup]; rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
    rw [hαBc]
    have hχ_perp : ∀ x, ⟪χ, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ = 0 := by
      intro x; dsimp only [χ, Φ_opt]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (matCLM U_plus),
        matCLM_comp, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        sheetEmbed_isometry, one_apply_eq_self, matCLM_apply, PiLp.inner_apply]
      change ∑ i, (U *ᵥ x.ofLp) i * χ_fin i = 0
      rw [← dotProduct, mulVec_dotProduct_transpose, hUχ, dotProduct_zero]
    have hh_perp : ∀ x, ⟪h_coup, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ = 0 := by
      intro x; dsimp only [Φ_opt]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        hh_tail, inner_zero_left]
    have hextra : (J_tail + ω • (rankOne h_coup χ + rankOne χ h_coup)).comp
        (Φ_opt.comp (matCLM (prefixIncl hM))) = 0 := by
      ext1 x
      change J_tail (Φ_opt (matCLM (prefixIncl hM) x)) +
        ω • (⟪χ, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ • h_coup +
          ⟪h_coup, Φ_opt (matCLM (prefixIncl hM) x)⟫_ℝ • χ) = 0
      rw [hχ_perp x, hh_perp x, zero_smul, zero_smul, add_zero, smul_zero, add_zero]
      dsimp only [Φ_opt]
      rw [ContinuousLinearMap.comp_apply]
      have := congrArg (fun f => f (matCLM U_plus (matCLM (prefixIncl hM) x))) hJ_dom
      simpa using this
    dsimp only [Δ_coup]
    rw [add_assoc (sheetPadOp Δ_α), ← add_assoc, ContinuousLinearMap.add_comp, hextra, add_zero,
      ContinuousLinearMap.add_comp]
    dsimp only [Φ_opt]
    rw [ContinuousLinearMap.comp_assoc (sheetEmbed m N), matCLM_comp,
      ← ContinuousLinearMap.comp_assoc (sheetMap A), sheetMap_comp_sheetEmbed m A,
      ← ContinuousLinearMap.comp_assoc (sheetPadOp Δ_α), sheetPadOp_comp_sheetEmbed Δ_α,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      matCLM_comp, matCLM_comp, ← ContinuousLinearMap.comp_add, ← matCLM_add]
    have hmat : coreMatrix m A * (U_plus * prefixIncl hM) + Δ_α * (U_plus * prefixIncl hM) =
        U_plus * T_under := by
      change coreMatrix m A * U + Δ_α * U = U_plus * T_under
      rw [hΔ_interp]; abel
    rw [hmat, ContinuousLinearMap.comp_assoc, matCLM_comp]
  have hΦ_iso : Φ_opt.adjoint.comp Φ_opt = 1 := by
    rw [show Φ_opt = real0.Φ_plus from hΦ0.symm]; exact real0.hΦ_iso
  have hD_recov : D_opt.comp Φ_opt = matCLM Q := by
    rw [show D_opt = real0.D from hD0.symm, show Φ_opt = real0.Φ_plus from hΦ0.symm]
    exact real0.hD_recov
  have hD_align : ∀ i : Fin sd.s, D_opt.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D_opt := by
    intro i; rw [show D_opt = real0.D from hD0.symm]; exact real0.hD_align i
  let real : LiftedRealization hM sd T_under Q α :=
    ⟨hα_pos.le, B_coup, hB_coup_sa, hB_coup_norm_le, Φ_opt, hΦ_iso, hrec,
      D_opt, hD_recov, hD_align⟩
  exact ⟨real, rfl, rfl, rfl, hN_ratio, (lemma_core_identities real).2.2.2.2⟩

end CorollaryContSpecSufficiency

end

end BackwardError
