module

public import PlatosCave.PlatoCaveCore
public import PlatosCave.ContinuousSmearing
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# MomentDensity

Formalization of **Definition 3.1 (`def:certificate`, finite admissible spectral certificate)** and
**Proposition 3.4 (`prop:moments-known`, smooth positive moment-matching representing density)**
from *Repeated Lanczos eigenvectors as reflections in Plato's cave* (replacing the external
di Dio [2025] density existence assumption with a self-contained Lean 4 proof), together with
end-to-end realizations of:
- **Theorem 5.1 (`platos_cave_from_admissible`)** directly from Definition 3.1 finite admissibility;
- **Proposition A.3 (`continuous_smearing_from_admissible`)** directly from Definition 3.1 finite
  admissibility.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial ContDiff BigOperators
open MeasureTheory

namespace PlatosCave

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_sum_eval {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma poly_sum_natDegree_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_cave {ι : Type*} {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, (∑ i ∈ s, f i t) ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  have hint_sub : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert b t hb iht =>
      intro ht
      have h1 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert hb
      rw [h1]
      exact (ht b (Finset.mem_insert_self b t)).add
        (iht (fun i hi => ht i (Finset.mem_insert_of_mem hi)))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    have hint_s : Integrable (fun t => ∑ i ∈ s, f i t) μ :=
      hint_sub s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

section AdmissibleAndPolys

/-- **Definition 3.1 (`def:certificate`, Admissible spectral certificate)**:
A radius `δ ≥ 0` is admissible for a nonterminated `k`-step Lanczos run with recurrence
coefficients `(α, β)` on symmetric `A ∈ ℝ^{N × N}` if there exist a finite dimension `M`, a real
symmetric matrix `B ∈ ℝ^{M × M}`, and orthonormal vectors `u_0, …, u_k ∈ ℝ^M` such that
`spec(B) ⊆ ⋃_i [λ_i - δ, λ_i + δ]` and `B u_j = ∑ s, T_under s j • u_s` for all `0 ≤ j < k`. -/
structure AdmissibleCertificate {N k : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (α β : Fin k → ℝ) (δ : ℝ) : Type where
  M : ℕ
  B : Matrix (Fin M) (Fin M) ℝ
  hB : B.IsHermitian
  u : Fin (k + 1) → EuclideanSpace ℝ (Fin M)
  hu_orth : Orthonormal ℝ u
  hspec : ∀ m : Fin M, ∃ i : Fin N, |hB.eigenvalues m - hA.eigenvalues i| ≤ δ
  hrec : ∀ j : Fin k, B *ᵥ (u j.castSucc).ofLp =
    ∑ s : Fin (k + 1), tridiagUnder α β s j • (u s).ofLp

/-- Recursive builder for the Lanczos recurrence polynomials `p_0, …, p_k` determined by `(α, β)`. -/
noncomputable def lanczosPolyAux {k : ℕ} (α β : Fin k → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 =>
      if h : 0 < k then
        Polynomial.C (β ⟨0, h⟩)⁻¹ * (Polynomial.X - Polynomial.C (α ⟨0, h⟩))
      else 0
  | n + 2 =>
      if h : n + 1 < k then
        Polynomial.C (β ⟨n + 1, h⟩)⁻¹ *
          ((Polynomial.X - Polynomial.C (α ⟨n + 1, h⟩)) * lanczosPolyAux α β (n + 1) -
            Polynomial.C (β ⟨n, Nat.lt_of_succ_lt h⟩) * lanczosPolyAux α β n)
      else 0

/-- The `k + 1` Lanczos recurrence polynomials `p_0, …, p_k` of `(α, β)`. -/
noncomputable def lanczosPoly {k : ℕ} (α β : Fin k → ℝ) (j : Fin (k + 1)) : ℝ[X] :=
  lanczosPolyAux α β j.1

lemma lanczosPoly_zero {k : ℕ} (α β : Fin k → ℝ) : lanczosPoly α β 0 = 1 := rfl

lemma lanczosPolyAux_degree_and_coeff {k : ℕ} (α : Fin k → ℝ) {β : Fin k → ℝ}
    (hβ : ∀ j, β j ≠ 0) :
    ∀ n : ℕ, n ≤ k →
      (lanczosPolyAux α β n).natDegree ≤ n ∧ (lanczosPolyAux α β n).coeff n ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnk
    match n with
    | 0 =>
      simp [lanczosPolyAux]
    | 1 =>
      have hk : 0 < k := by omega
      simp only [lanczosPolyAux, hk, ↓reduceDIte]
      set b0 := (β ⟨0, hk⟩)⁻¹
      have hb0 : b0 ≠ 0 := inv_ne_zero (hβ ⟨0, hk⟩)
      have hlin : Polynomial.C b0 * (Polynomial.X - Polynomial.C (α ⟨0, hk⟩)) =
          Polynomial.C b0 * Polynomial.X - Polynomial.C (b0 * α ⟨0, hk⟩) := by
        rw [mul_sub, ← Polynomial.C_mul]
      rw [hlin]
      refine ⟨?_, ?_⟩
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (by simp))
          (by rw [Polynomial.natDegree_C]; omega))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, sub_zero]
        exact hb0
    | m + 2 =>
      have hm1k : m + 1 < k := by omega
      have hmk : m < k := by omega
      have ⟨hdeg1, hcoeff1⟩ := ih (m + 1) (by omega) (by omega)
      have ⟨hdeg0, _⟩ := ih m (by omega) (by omega)
      simp only [lanczosPolyAux, hm1k, ↓reduceDIte]
      set bi := (β ⟨m + 1, hm1k⟩)⁻¹
      have hbi : bi ≠ 0 := inv_ne_zero (hβ ⟨m + 1, hm1k⟩)
      set q1 := lanczosPolyAux α β (m + 1)
      set q0 := lanczosPolyAux α β m
      have hdeg_X : (Polynomial.X * q1).natDegree ≤ m + 2 :=
        Polynomial.natDegree_mul_le.trans (by simp; omega)
      have hdeg_a : (Polynomial.C (α ⟨m + 1, hm1k⟩) * q1).natDegree ≤ m + 1 :=
        Polynomial.natDegree_mul_le.trans (by simp; omega)
      have hdeg_b : (Polynomial.C (β ⟨m, hmk⟩) * q0).natDegree ≤ m :=
        Polynomial.natDegree_mul_le.trans (by simp; omega)
      have hrew : (Polynomial.X - Polynomial.C (α ⟨m + 1, hm1k⟩)) * q1 -
            Polynomial.C (β ⟨m, hmk⟩) * q0 =
          Polynomial.X * q1 - Polynomial.C (α ⟨m + 1, hm1k⟩) * q1 -
            Polynomial.C (β ⟨m, hmk⟩) * q0 := by ring
      rw [hrew]
      refine ⟨?_, ?_⟩
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_X (by omega))) (by omega))
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have hq1_zero : q1.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hq0_zero : q0.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq1_zero, hq0_zero, mul_zero, mul_zero, sub_zero, sub_zero]
        exact mul_ne_zero hbi hcoeff1

lemma lanczosPoly_natDegree {k : ℕ} (α : Fin k → ℝ) {β : Fin k → ℝ} (hβ : ∀ j, β j ≠ 0)
    (j : Fin (k + 1)) :
    (lanczosPoly α β j).natDegree = j.1 := by
  have ⟨hle, hne⟩ := lanczosPolyAux_degree_and_coeff α hβ j.1 (Nat.lt_succ_iff.mp j.2)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Every polynomial of degree `≤ k` lies in the span of `lanczosPoly α β 0, …, lanczosPoly α β k`. -/
lemma poly_mem_span_lanczosPoly {k : ℕ} (α : Fin k → ℝ) {β : Fin k → ℝ} (hβ : ∀ j, β j ≠ 0) :
    ∀ (d : ℕ), d ≤ k → ∀ (q : ℝ[X]), q.natDegree ≤ d →
      ∃ a : Fin (k + 1) → ℝ, q = ∑ j : Fin (k + 1), a j • lanczosPoly α β j := by
  intro d
  induction d with
  | zero =>
    intro _ q hq
    refine ⟨fun j => if j = 0 then q.coeff 0 else 0, ?_⟩
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, lanczosPoly_zero, Algebra.smul_def, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
    · intro j _ hj; simp [hj]
    · simp
  | succ d ih =>
    intro hd1 q hq
    set j0 : Fin (k + 1) := ⟨d + 1, by omega⟩
    have hcoeff0 : (lanczosPoly α β j0).coeff (d + 1) ≠ 0 :=
      (lanczosPolyAux_degree_and_coeff α hβ (d + 1) hd1).2
    have hdeg0 : (lanczosPoly α β j0).natDegree ≤ d + 1 :=
      (lanczosPolyAux_degree_and_coeff α hβ (d + 1) hd1).1
    set c0 : ℝ := q.coeff (d + 1) / (lanczosPoly α β j0).coeff (d + 1)
    set r_poly : ℝ[X] := q - c0 • lanczosPoly α β j0
    have hr_deg : r_poly.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        dsimp only [c0]; field_simp [hcoeff0]; ring
      · have hgt : d + 1 < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg0 hgt), mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := ih (by omega) r_poly hr_deg
    refine ⟨fun j => a j + (if j = j0 then c0 else 0), ?_⟩
    have hq_eq : q = r_poly + c0 • lanczosPoly α β j0 := by dsimp only [r_poly]; abel
    rw [hq_eq, ha]
    simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; simp [hj]
    · simp

/-- Three-term recurrence for `lanczosPoly α β`. -/
lemma lanczosPoly_rec {k : ℕ} (α : Fin k → ℝ) {β : Fin k → ℝ} (hβ : ∀ j, β j ≠ 0) (j : Fin k) :
    Polynomial.X * lanczosPoly α β j.castSucc =
      ∑ s : Fin (k + 1), tridiagUnder α β s j • lanczosPoly α β s := by
  have htrid : ∀ s : Fin (k + 1), tridiagUnder α β s j =
      (if s = j.castSucc then α j else 0) +
      (if s = j.succ then β j else 0) +
      (if h : (s : ℕ) + 1 = (j : ℕ) then β ⟨s.1, by omega⟩ else 0) := by
    intro s
    simp only [tridiagUnder, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | ring
  simp_rw [htrid, add_smul, Finset.sum_add_distrib]
  have hS1 : ∑ s : Fin (k + 1), (if s = j.castSucc then α j else 0) • lanczosPoly α β s =
      α j • lanczosPoly α β j.castSucc := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  have hS2 : ∑ s : Fin (k + 1), (if s = j.succ then β j else 0) • lanczosPoly α β s =
      β j • lanczosPoly α β j.succ := by
    rw [Finset.sum_eq_single j.succ]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  rw [hS1, hS2]
  rcases Nat.eq_zero_or_pos j.1 with hj | hj_pos
  · have hS3 : ∑ s : Fin (k + 1), (if h : s.1 + 1 = j.1 then β ⟨s.1, by omega⟩ else 0) •
        lanczosPoly α β s = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have : ¬ (s.1 + 1 = j.1) := by omega
      simp [this]
    rw [hS3, add_zero]
    have hk : 0 < k := by omega
    have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj
    have hp0 : lanczosPoly α β j.castSucc = 1 := by
      simp only [lanczosPoly, Fin.val_castSucc, hj]; rfl
    have hp1 : lanczosPoly α β j.succ =
        Polynomial.C (β ⟨0, hk⟩)⁻¹ * (Polynomial.X - Polynomial.C (α ⟨0, hk⟩)) := by
      simp only [lanczosPoly, Fin.val_succ, hj, lanczosPolyAux, hk, ↓reduceDIte]
    rw [hp0, hp1, hj_eq]
    have hb : β ⟨0, hk⟩ ≠ 0 := hβ ⟨0, hk⟩
    simp only [Polynomial.smul_eq_C_mul]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1, one_mul]
    ring
  · set m := j.1 - 1
    have hj : j.1 = m + 1 := by omega
    have hm_lt : m < k := by omega
    have hm1_lt : m + 1 < k := by omega
    set jm : Fin (k + 1) := ⟨m, by omega⟩
    have hS3 : ∑ s : Fin (k + 1), (if h : s.1 + 1 = j.1 then β ⟨s.1, by omega⟩ else 0) •
        lanczosPoly α β s = β ⟨m, hm_lt⟩ • lanczosPoly α β jm := by
      rw [Finset.sum_eq_single jm]
      · have h1 : jm.1 + 1 = j.1 := by simp [jm, hj]
        simp [h1, jm]
      · intro s _ hs
        have hne : s.1 + 1 ≠ j.1 := by
          intro heq; exact hs (Fin.ext (by simp [jm]; omega))
        simp [hne]
      · simp
    rw [hS3]
    have hj_eq : j = ⟨m + 1, hm1_lt⟩ := Fin.ext hj
    have hp_succ : lanczosPoly α β j.succ =
        Polynomial.C (β ⟨m + 1, hm1_lt⟩)⁻¹ *
          ((Polynomial.X - Polynomial.C (α ⟨m + 1, hm1_lt⟩)) * lanczosPolyAux α β (m + 1) -
            Polynomial.C (β ⟨m, hm_lt⟩) * lanczosPolyAux α β m) := by
      simp only [lanczosPoly, Fin.val_succ, hj, lanczosPolyAux, hm1_lt, ↓reduceDIte]
    have hp_curr : lanczosPoly α β j.castSucc = lanczosPolyAux α β (m + 1) := by
      simp only [lanczosPoly, Fin.val_castSucc, hj]
    have hp_prev : lanczosPoly α β jm = lanczosPolyAux α β m := rfl
    rw [hp_succ, hp_curr, hp_prev, hj_eq]
    have hb : β ⟨m + 1, hm1_lt⟩ ≠ 0 := hβ ⟨m + 1, hm1_lt⟩
    simp only [Polynomial.smul_eq_C_mul]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1, one_mul]
    ring

/-- Evaluation of `lanczosPoly α β j` at `cert.B` applied to `cert.u 0` reproduces `cert.u j`. -/
lemma lanczosPoly_aeval_B {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {hA : A.IsHermitian}
    {α β : Fin k → ℝ} {δ : ℝ} (hβ : ∀ j, β j ≠ 0)
    (cert : AdmissibleCertificate A hA α β δ) :
    ∀ j : Fin (k + 1),
      Polynomial.aeval cert.B (lanczosPoly α β j) *ᵥ (cert.u 0).ofLp = (cert.u j).ofLp := by
  have hC_mulVec : ∀ (c : ℝ) (v : Fin cert.M → ℝ),
      Polynomial.aeval cert.B (Polynomial.C c) *ᵥ v = c • v := fun c v => by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro ⟨j, hj⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 =>
      simp [lanczosPoly, lanczosPolyAux]
    | 1 =>
      have hk : 0 < k := by omega
      have hrec0 := cert.hrec ⟨0, hk⟩
      have hsum0 : ∑ s : Fin (k + 1), tridiagUnder α β s ⟨0, hk⟩ • (cert.u s).ofLp =
          α ⟨0, hk⟩ • (cert.u 0).ofLp + β ⟨0, hk⟩ • (cert.u ⟨1, hj⟩).ofLp := by
        have htrid : ∀ s : Fin (k + 1), tridiagUnder α β s ⟨0, hk⟩ =
            (if s = 0 then α ⟨0, hk⟩ else 0) + (if s = ⟨1, hj⟩ then β ⟨0, hk⟩ else 0) := by
          intro s
          simp only [tridiagUnder, Matrix.of_apply, Fin.ext_iff, Fin.val_zero]
          split_ifs <;> first | contradiction | omega | ring
        simp_rw [htrid, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single 0, Finset.sum_eq_single ⟨1, hj⟩]
        · simp
        · intro s _ hs; simp [hs]
        · simp
        · intro s _ hs; simp [hs]
        · simp
      rw [hsum0] at hrec0
      simp only [lanczosPoly, lanczosPolyAux, hk, ↓reduceDIte]
      rw [map_mul, map_sub, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Polynomial.aeval_X,
        hC_mulVec, hC_mulVec]
      have hcast0 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
      rw [hcast0] at hrec0
      rw [hrec0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hβ ⟨0, hk⟩), one_smul]
    | m + 2 =>
      have hm1k : m + 1 < k := by omega
      have hmk : m < k := by omega
      have ih1 := ih (m + 1) (by omega) (by omega)
      have ih0 := ih m (by omega) (by omega)
      have hrecm := cert.hrec ⟨m + 1, hm1k⟩
      have hsumm : ∑ s : Fin (k + 1), tridiagUnder α β s ⟨m + 1, hm1k⟩ • (cert.u s).ofLp =
          α ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 1, by omega⟩).ofLp +
          β ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 2, hj⟩).ofLp +
          β ⟨m, hmk⟩ • (cert.u ⟨m, by omega⟩).ofLp := by
        have htrid : ∀ s : Fin (k + 1), tridiagUnder α β s ⟨m + 1, hm1k⟩ =
            (if s = ⟨m + 1, by omega⟩ then α ⟨m + 1, hm1k⟩ else 0) +
            (if s = ⟨m + 2, hj⟩ then β ⟨m + 1, hm1k⟩ else 0) +
            (if s = ⟨m, by omega⟩ then β ⟨m, hmk⟩ else 0) := by
          intro s
          simp only [tridiagUnder, Matrix.of_apply, Fin.ext_iff]
          split_ifs <;> try simp only [add_zero, zero_add]
          all_goals first | omega | (congr 1; exact Fin.ext (by omega))
        simp_rw [htrid, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single ⟨m + 1, by omega⟩, Finset.sum_eq_single ⟨m + 2, hj⟩,
          Finset.sum_eq_single ⟨m, by omega⟩]
        · simp
        · intro s _ hs; simp [hs]
        · simp
        · intro s _ hs; simp [hs]
        · simp
        · intro s _ hs; simp [hs]
        · simp
      rw [hsumm] at hrecm
      simp only [lanczosPoly, lanczosPolyAux, hm1k, ↓reduceDIte]
      rw [map_mul, map_sub, map_mul, map_sub, map_mul,
        ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, Polynomial.aeval_X, hC_mulVec, hC_mulVec, hC_mulVec]
      change (β ⟨m + 1, hm1k⟩)⁻¹ •
        ((cert.B *ᵥ (Polynomial.aeval cert.B (lanczosPoly α β ⟨m + 1, by omega⟩) *ᵥ (cert.u 0).ofLp) -
          α ⟨m + 1, hm1k⟩ • (Polynomial.aeval cert.B (lanczosPoly α β ⟨m + 1, by omega⟩) *ᵥ (cert.u 0).ofLp)) -
          β ⟨m, hmk⟩ • (Polynomial.aeval cert.B (lanczosPoly α β ⟨m, by omega⟩) *ᵥ (cert.u 0).ofLp)) = _
      rw [ih1, ih0]
      have hcast : (⟨m + 1, hm1k⟩ : Fin k).castSucc = ⟨m + 1, by omega⟩ := rfl
      rw [hcast] at hrecm
      rw [hrecm]
      have hcancel : (α ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 1, by omega⟩).ofLp +
            β ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 2, hj⟩).ofLp +
            β ⟨m, hmk⟩ • (cert.u ⟨m, by omega⟩).ofLp -
          α ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 1, by omega⟩).ofLp) -
          β ⟨m, hmk⟩ • (cert.u ⟨m, by omega⟩).ofLp =
          β ⟨m + 1, hm1k⟩ • (cert.u ⟨m + 2, hj⟩).ofLp := by abel
      rw [hcancel, smul_smul, inv_mul_cancel₀ (hβ ⟨m + 1, hm1k⟩), one_smul]

/-- Polynomial evaluation on a real symmetric matrix via its spectral decomposition. -/
private lemma aeval_real_symm {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsHermitian)
    (q : ℝ[X]) :
    let UB := hB.eigenvectorUnitary.1
    Polynomial.aeval B q = UB * Matrix.diagonal (fun m => q.eval (hB.eigenvalues m)) * UBᵀ := by
  intro UB
  have hL : UBᵀ * UB = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hR : UB * UBᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  have hB_eq : B = UB * Matrix.diagonal hB.eigenvalues * UBᵀ := by
    have h := hB.spectral_theorem
    have h' : B = (hB.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
        Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
        (star (hB.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)) := by
      simpa [Unitary.conjStarAlgAut_apply] using h
    simpa [UB, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] using h'
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    simp [Matrix.diagonal_apply, Polynomial.eval_add]
    split_ifs <;> ring
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ m : ℕ, B ^ m = UB * Matrix.diagonal (fun i => hB.eigenvalues i ^ m) * UBᵀ := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero]
        have hdiag1 : Matrix.diagonal (fun _ : Fin M => (1 : ℝ)) = 1 := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag1, Matrix.mul_one, hR]
      | succ m ihm =>
        rw [pow_succ, ihm]
        conv_lhs => arg 2; rw [hB_eq]
        calc (UB * Matrix.diagonal (fun i => hB.eigenvalues i ^ m) * UBᵀ) *
              (UB * Matrix.diagonal hB.eigenvalues * UBᵀ)
            = UB * Matrix.diagonal (fun i => hB.eigenvalues i ^ m) * (UBᵀ * UB) *
              Matrix.diagonal hB.eigenvalues * UBᵀ := by simp only [Matrix.mul_assoc]
          _ = UB * (Matrix.diagonal (fun i => hB.eigenvalues i ^ m) *
              Matrix.diagonal hB.eigenvalues) * UBᵀ := by
              rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = UB * Matrix.diagonal (fun i => hB.eigenvalues i ^ (m + 1)) * UBᵀ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [hpow n]
    have hsmul : c • (1 : Matrix (Fin M) (Fin M) ℝ) *
        (UB * Matrix.diagonal (fun i => hB.eigenvalues i ^ n) * UBᵀ) =
        UB * Matrix.diagonal (fun i => c * hB.eigenvalues i ^ n) * UBᵀ := by
      rw [Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp [Matrix.diagonal_apply]
    simpa [Polynomial.eval_monomial] using hsmul

/-- Spectral-measure inner-product formula for polynomials of `cert.B` applied to `cert.u 0`. -/
lemma spectral_measure_inner {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsHermitian)
    (v0 : Fin M → ℝ) (q₁ q₂ : ℝ[X]) :
    let UB := hB.eigenvectorUnitary.1
    let c : Fin M → ℝ := fun m => ((UBᵀ *ᵥ v0) m) ^ 2
    (Polynomial.aeval B q₁ *ᵥ v0) ⬝ᵥ (Polynomial.aeval B q₂ *ᵥ v0) =
      ∑ m : Fin M, c m * q₁.eval (hB.eigenvalues m) * q₂.eval (hB.eigenvalues m) := by
  intro UB c
  have hL : UBᵀ * UB = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
  rw [aeval_real_symm hB q₁, aeval_real_symm hB q₂]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => arg 1; arg 1; rw [← Matrix.vecMul_transpose]
  rw [Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [c]; ring

/-- Discrete spectral weights of an admissible witness have at least `k + 1` distinct support
eigenvalues. -/
lemma admissible_support_card_ge {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {hA : A.IsHermitian}
    {α β : Fin k → ℝ} {δ : ℝ} (hβ : ∀ j, β j ≠ 0)
    (cert : AdmissibleCertificate A hA α β δ) :
    let UB := cert.hB.eigenvectorUnitary.1
    let c : Fin cert.M → ℝ := fun m => ((UBᵀ *ᵥ (cert.u 0).ofLp) m) ^ 2
    let S : Finset ℝ := (Finset.univ.filter fun m : Fin cert.M => 0 < c m).image cert.hB.eigenvalues
    k + 1 ≤ S.card := by
  intro UB c S
  by_contra hlt
  have hle : S.card ≤ k := by omega
  set q : ℝ[X] := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
  have hq_ne : q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => Polynomial.X_sub_C_ne_zero s
  have hq_deg : q.natDegree ≤ k := by
    calc q.natDegree ≤ ∑ s ∈ S, (Polynomial.X - Polynomial.C s).natDegree :=
          Polynomial.natDegree_prod_le S _
      _ = ∑ _s ∈ S, 1 := Finset.sum_congr rfl fun s _ => Polynomial.natDegree_X_sub_C s
      _ = S.card := by simp
      _ ≤ k := hle
  obtain ⟨a, ha⟩ := poly_mem_span_lanczosPoly α hβ k le_rfl q hq_deg
  have ha_ne : ∃ j0 : Fin (k + 1), a j0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq_ne; rw [ha]; simp [hall]
  have hqB_zero : (Polynomial.aeval cert.B q *ᵥ (cert.u 0).ofLp) ⬝ᵥ
      (Polynomial.aeval cert.B q *ᵥ (cert.u 0).ofLp) = 0 := by
    rw [spectral_measure_inner cert.hB]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hcm : 0 < c m
    · have hmem : cert.hB.eigenvalues m ∈ S :=
        Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hcm⟩, rfl⟩
      have hq0 : q.eval (cert.hB.eigenvalues m) = 0 := by
        dsimp only [q]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hq0, mul_zero]
    · have hc0 : c m = 0 := le_antisymm (not_lt.mp hcm) (sq_nonneg _)
      change c m * q.eval (cert.hB.eigenvalues m) * q.eval (cert.hB.eigenvalues m) = 0
      rw [hc0, zero_mul, zero_mul]
  have hqB_vec : Polynomial.aeval cert.B q *ᵥ (cert.u 0).ofLp =
      ∑ j : Fin (k + 1), a j • (cert.u j).ofLp := by
    rw [ha, map_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Matrix.smul_mulVec, lanczosPoly_aeval_B hβ cert j]
  have hqB_pos : 0 < (Polynomial.aeval cert.B q *ᵥ (cert.u 0).ofLp) ⬝ᵥ
      (Polynomial.aeval cert.B q *ᵥ (cert.u 0).ofLp) := by
    rw [hqB_vec]
    have horth : ∀ j l : Fin (k + 1), (cert.u j).ofLp ⬝ᵥ (cert.u l).ofLp = if j = l then 1 else 0 := by
      intro j l
      have h := orthonormal_iff_ite.mp cert.hu_orth j l
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
    have hnorm : (∑ j : Fin (k + 1), a j • (cert.u j).ofLp) ⬝ᵥ
        (∑ l : Fin (k + 1), a l • (cert.u l).ofLp) = ∑ j : Fin (k + 1), a j ^ 2 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single j]
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, horth j j]
        simp [sq]
      · intro l _ hlj
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, horth j l]
        simp [hlj.symm]
      · simp
    rw [hnorm]
    obtain ⟨j0, hj0⟩ := ha_ne
    exact Finset.sum_pos' (fun j _ => sq_nonneg (a j)) ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
  linarith

end AdmissibleAndPolys

section NonnegPolynomialCriterion

/-- An interior root of a nonzero polynomial that is nonnegative on an open neighborhood has even
multiplicity. -/
lemma even_rootMultiplicity_of_nonneg_on_Ioo {q : ℝ[X]} (hq : q ≠ 0) {a ε : ℝ} (hε : 0 < ε)
    (hnonneg : ∀ t ∈ Set.Ioo (a - ε) (a + ε), 0 ≤ q.eval t) :
    Even (q.rootMultiplicity a) := by
  by_contra hnot
  have hodd : Odd (q.rootMultiplicity a) := Nat.not_even_iff_odd.mp hnot
  obtain ⟨r, hq_eq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq a
  have hra : r.eval a ≠ 0 := fun h0 => hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hcont : Continuous r.eval := r.continuous
  have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) |r.eval a| (abs_pos.mpr hra)
  obtain ⟨η, hη_pos, hη⟩ := hnhds
  set s := min (ε / 2) (η / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_ε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_lt_η : s < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsame_sign : ∀ t : ℝ, |t - a| < η → (0 < r.eval a → 0 < r.eval t) ∧ (r.eval a < 0 → r.eval t < 0) := by
    intro t ht
    have hdist : |r.eval t - r.eval a| < |r.eval a| := by
      simpa [Real.dist_eq] using hη (by simpa [Real.dist_eq] using ht)
    constructor
    · intro hpos
      rw [abs_of_pos hpos] at hdist
      linarith [(abs_lt.mp hdist).1]
    · intro hneg
      rw [abs_of_neg hneg] at hdist
      linarith [(abs_lt.mp hdist).2]
  have hp_eval : ∀ t : ℝ, q.eval t = (t - a) ^ q.rootMultiplicity a * r.eval t := fun t => by
    conv_lhs => rw [hq_eq]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have ht1_mem : a + s ∈ Set.Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  have ht2_mem : a - s ∈ Set.Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  have ht1_η : |(a + s) - a| < η := by simpa [abs_of_pos hs_pos] using hs_lt_η
  have ht2_η : |(a - s) - a| < η := by simpa [abs_neg, abs_of_pos hs_pos] using hs_lt_η
  have h1 := hnonneg (a + s) ht1_mem
  have h2 := hnonneg (a - s) ht2_mem
  rw [hp_eval, show (a + s) - a = s by ring] at h1
  rw [hp_eval, show (a - s) - a = -s by ring, hodd.neg_pow] at h2
  have hs_pow_pos : 0 < s ^ q.rootMultiplicity a := pow_pos hs_pos _
  rcases lt_or_gt_of_ne hra with hneg | hpos
  · have hr1 : r.eval (a + s) < 0 := (hsame_sign (a + s) ht1_η).2 hneg
    have : s ^ q.rootMultiplicity a * r.eval (a + s) < 0 := mul_neg_of_pos_of_neg hs_pow_pos hr1
    linarith
  · have hr2 : 0 < r.eval (a - s) := (hsame_sign (a - s) ht2_η).1 hpos
    have : -(s ^ q.rootMultiplicity a) * r.eval (a - s) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs_pow_pos) hr2
    linarith

/-- Any nonzero polynomial of degree `≤ 2k` that is nonnegative on `Λ = caveSet lam r` has
strictly positive integral against the discrete spectral measure of an admissible witness with
`δ < r`. -/
lemma discrete_moment_pos_of_nonneg {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {hA : A.IsHermitian}
    {α β : Fin k → ℝ} {δ r : ℝ} (hβ : ∀ j, β j ≠ 0) (hδr : δ < r)
    (cert : AdmissibleCertificate A hA α β δ)
    {q : ℝ[X]} (hq_ne : q ≠ 0) (hq_deg : q.natDegree ≤ 2 * k)
    (hq_nn : ∀ t ∈ caveSet hA.eigenvalues r, 0 ≤ q.eval t) :
    let UB := cert.hB.eigenvectorUnitary.1
    let c : Fin cert.M → ℝ := fun m => ((UBᵀ *ᵥ (cert.u 0).ofLp) m) ^ 2
    0 < ∑ m : Fin cert.M, c m * q.eval (cert.hB.eigenvalues m) := by
  intro UB c
  set μ := cert.hB.eigenvalues
  set S : Finset ℝ := (Finset.univ.filter fun m : Fin cert.M => 0 < c m).image μ
  have hS_card : k + 1 ≤ S.card := admissible_support_card_ge hβ cert
  have hμ_mem : ∀ m : Fin cert.M, μ m ∈ caveSet hA.eigenvalues r := fun m => by
    obtain ⟨i, hi⟩ := cert.hspec m
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have h1 := abs_le.mp hi
    exact ⟨by linarith, by linarith⟩
  have hterm_nn : ∀ m : Fin cert.M, 0 ≤ c m * q.eval (μ m) := fun m =>
    mul_nonneg (sq_nonneg _) (hq_nn (μ m) (hμ_mem m))
  have hsum_nn : 0 ≤ ∑ m : Fin cert.M, c m * q.eval (μ m) :=
    Finset.sum_nonneg fun m _ => hterm_nn m
  by_contra hle
  have hsum_zero : ∑ m : Fin cert.M, c m * q.eval (μ m) = 0 := le_antisymm (not_lt.mp hle) hsum_nn
  have hterm_zero : ∀ m : Fin cert.M, c m * q.eval (μ m) = 0 := fun m =>
    (Finset.sum_eq_zero_iff_of_nonneg fun m' _ => hterm_nn m').mp hsum_zero m (Finset.mem_univ m)
  have hmult_ge2 : ∀ s ∈ S, 2 ≤ q.rootMultiplicity s := by
    intro s hs
    obtain ⟨m, hm_filt, rfl⟩ := Finset.mem_image.mp hs
    have hcm : 0 < c m := (Finset.mem_filter.mp hm_filt).2
    have hq0 : q.eval (μ m) = 0 := (mul_eq_zero.mp (hterm_zero m)).resolve_left hcm.ne'
    have hge1 : 1 ≤ q.rootMultiplicity (μ m) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := (Polynomial.rootMultiplicity_pos hq_ne).mpr (Polynomial.IsRoot.def.mpr hq0)
        omega)
    obtain ⟨i, hi⟩ := cert.hspec m
    have hIoo_sub : Set.Ioo (μ m - (r - δ)) (μ m + (r - δ)) ⊆ caveSet hA.eigenvalues r := by
      intro t ht
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have h1 := abs_le.mp hi
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heven : Even (q.rootMultiplicity (μ m)) :=
      even_rootMultiplicity_of_nonneg_on_Ioo hq_ne (sub_pos.mpr hδr) fun t ht =>
        hq_nn t (hIoo_sub ht)
    obtain ⟨t, ht⟩ := heven
    omega
  have hsum_mult : 2 * S.card ≤ ∑ s ∈ S, q.rootMultiplicity s := by
    calc 2 * S.card = ∑ _s ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ s ∈ S, q.rootMultiplicity s := Finset.sum_le_sum hmult_ge2
  have hroots_le : ∑ s ∈ S, q.rootMultiplicity s ≤ q.roots.card := by
    have hcount : ∀ s ∈ S, q.rootMultiplicity s = q.roots.count s := fun s _ =>
      (Polynomial.count_roots q).symm
    rw [Finset.sum_congr rfl hcount]
    have hle1 : ∑ s ∈ S, q.roots.count s ≤ ∑ s ∈ S ∪ q.roots.toFinset, q.roots.count s :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    have hle2 : ∑ s ∈ S ∪ q.roots.toFinset, q.roots.count s =
        ∑ s ∈ q.roots.toFinset, q.roots.count s := by
      refine (Finset.sum_subset Finset.subset_union_right ?_).symm
      intro s _ hs
      exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hs)
    have hcard : ∑ s ∈ q.roots.toFinset, q.roots.count s = q.roots.card :=
      Multiset.toFinset_sum_count_eq q.roots
    omega
  have hdeg_ge := hroots_le.trans (Polynomial.card_roots' q)
  omega

end NonnegPolynomialCriterion

section SmoothMomentCone

/-- Truncated moment vector `(∫_Λ t^l f(t) dt)_{l = 0}^{2k}` on `Λ = caveSet lam r`. -/
noncomputable def smoothMomentVec {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    Fin (2 * k + 1) → ℝ :=
  fun l => ∫ t in caveSet lam r, t ^ (l : ℕ) * f t

/-- The convex cone of truncated moments `(0 ≤ l ≤ 2k)` generated by nonnegative `C^∞` densities
on `Λ = caveSet lam r`. -/
def smoothMomentCone {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ) : Set (Fin (2 * k + 1) → ℝ) :=
  {v | ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ t, 0 ≤ f t) ∧ smoothMomentVec lam r k f = v}

lemma isCompact_caveSet {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) : IsCompact (caveSet lam r) :=
  isCompact_iUnion fun _ => isCompact_Icc

private lemma integrableOn_pow_mul_cont {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (l : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun t : ℝ => t ^ l * f t) (caveSet lam r) volume :=
  ((continuous_pow l).mul hf).continuousOn.integrableOn_compact (isCompact_caveSet lam r)

lemma smoothMomentCone_zero {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ) :
    (0 : Fin (2 * k + 1) → ℝ) ∈ smoothMomentCone lam r k :=
  ⟨fun _ => 0, contDiff_const, fun _ => le_rfl, by ext l; simp [smoothMomentVec]⟩

lemma smoothMomentCone_add {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ)
    {v₁ v₂ : Fin (2 * k + 1) → ℝ}
    (hv₁ : v₁ ∈ smoothMomentCone lam r k) (hv₂ : v₂ ∈ smoothMomentCone lam r k) :
    v₁ + v₂ ∈ smoothMomentCone lam r k := by
  obtain ⟨f₁, hf₁, hnn₁, rfl⟩ := hv₁
  obtain ⟨f₂, hf₂, hnn₂, rfl⟩ := hv₂
  refine ⟨fun t => f₁ t + f₂ t, hf₁.add hf₂, fun t => add_nonneg (hnn₁ t) (hnn₂ t), ?_⟩
  ext l
  simp only [smoothMomentVec, Pi.add_apply, mul_add]
  exact integral_add (integrableOn_pow_mul_cont lam r l hf₁.continuous)
    (integrableOn_pow_mul_cont lam r l hf₂.continuous)

lemma smoothMomentCone_smul {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a) {v : Fin (2 * k + 1) → ℝ} (hv : v ∈ smoothMomentCone lam r k) :
    a • v ∈ smoothMomentCone lam r k := by
  obtain ⟨f, hf, hnn, rfl⟩ := hv
  refine ⟨fun t => a * f t, contDiff_const.mul hf, fun t => mul_nonneg ha (hnn t), ?_⟩
  ext l
  simp only [smoothMomentVec, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext t; ring

lemma smoothMomentCone_convex {N : ℕ} (lam : Fin N → ℝ) (r : ℝ) (k : ℕ) :
    Convex ℝ (smoothMomentCone lam r k) := by
  intro x hx y hy a b ha hb _
  exact smoothMomentCone_add lam r k
    (smoothMomentCone_smul lam r k ha hx) (smoothMomentCone_smul lam r k hb hy)

/-- Polynomial associated to a linear functional `L : (Fin (2k + 1) → ℝ) →L[ℝ] ℝ`. -/
noncomputable def dualPoly {k : ℕ} (L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ) : ℝ[X] :=
  ∑ l : Fin (2 * k + 1), Polynomial.C (L (Pi.single l 1)) * Polynomial.X ^ (l : ℕ)

lemma dualPoly_natDegree_le {k : ℕ} (L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ) :
    (dualPoly L).natDegree ≤ 2 * k :=
  poly_sum_natDegree_le Finset.univ _ (2 * k) fun l _ =>
    Polynomial.natDegree_mul_le.trans (by simp; omega)

lemma dualPoly_ne_zero {k : ℕ} {L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) :
    dualPoly L ≠ 0 := by
  intro h0
  apply hL
  ext v
  have hv : v = ∑ l : Fin (2 * k + 1), v l • Pi.single l (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  change ∑ l : Fin (2 * k + 1), L (v l • Pi.single l 1) = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  have hcoeff : (dualPoly L).coeff l.1 = L (Pi.single l 1) := by
    dsimp only [dualPoly]
    rw [poly_sum_coeff, Finset.sum_eq_single l]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjl
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : l.1 ≠ j.1 := fun h => hjl (Fin.ext h.symm)
      simp [hne]
    · simp
  have hzero : L (Pi.single l 1) = 0 := by rw [← hcoeff, h0, Polynomial.coeff_zero]
  rw [hzero, mul_zero]

lemma dualPoly_eval_integral {N k : ℕ} (lam : Fin N → ℝ) (r : ℝ)
    (L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    L (smoothMomentVec lam r k f) = ∫ t in caveSet lam r, (dualPoly L).eval t * f t := by
  set v := smoothMomentVec lam r k f
  have hv : v = ∑ l : Fin (2 * k + 1), v l • Pi.single l (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc L v = ∑ l : Fin (2 * k + 1), L (Pi.single l 1) * v l := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = ∑ l : Fin (2 * k + 1), ∫ t in caveSet lam r, L (Pi.single l 1) * (t ^ (l : ℕ) * f t) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [v, smoothMomentVec]
        rw [integral_const_mul]
    _ = ∫ t in caveSet lam r, ∑ l : Fin (2 * k + 1), L (Pi.single l 1) * (t ^ (l : ℕ) * f t) := by
        symm
        exact integral_finset_sum_cave Finset.univ
          (fun l t => L (Pi.single l 1) * (t ^ (l : ℕ) * f t))
          (fun l _ => (integrableOn_pow_mul_cont lam r l hf).const_mul _)
    _ = ∫ t in caveSet lam r, (dualPoly L).eval t * f t := by
        congr 1; funext t
        dsimp only [dualPoly]
        rw [poly_sum_eval, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, mul_assoc]

/-- If `L ≥ 0` on the smooth nonnegative moment cone on `Λ = caveSet lam r`, then `dualPoly L ≥ 0`
everywhere on `Λ` (proved using a single localized smooth bump `ContDiffBump`). -/
lemma dualPoly_nonneg_of_cone_nonneg {N k : ℕ} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ}
    (hL : ∀ v ∈ smoothMomentCone lam r k, 0 ≤ L v) :
    ∀ t ∈ caveSet lam r, 0 ≤ (dualPoly L).eval t := by
  intro t0 ht0
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht0
  set q := dualPoly L
  have hcont : Continuous q.eval := q.continuous
  have hnhds := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t0)) (-(q.eval t0) / 2) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  set ρ := min (δ / 4) (r / 4)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_le_δ : ρ ≤ δ / 4 := min_le_left _ _
  have hρ_le_r : ρ ≤ r / 4 := min_le_right _ _
  set c : ℝ := if t0 ≤ lam i then t0 + ρ else t0 - ρ
  have hc_sub : Set.Icc (c - ρ) (c + ρ) ⊆ caveSet lam r := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_cases hle : t0 ≤ lam i
    · simp only [c, hle, ↓reduceIte] at ht
      exact ⟨by linarith [hi.1, ht.1], by linarith [hle, ht.2, hρ_le_r]⟩
    · simp only [c, hle, ↓reduceIte] at ht
      exact ⟨by linarith [hle, ht.1, hρ_le_r], by linarith [hi.2, ht.2]⟩
  have hq_neg_on : ∀ t ∈ Set.Icc (c - ρ) (c + ρ), q.eval t ≤ q.eval t0 / 2 := by
    intro t ht
    have hdist : dist t t0 < δ := by
      rw [Real.dist_eq]
      by_cases hle : t0 ≤ lam i
      · simp only [c, hle, ↓reduceIte] at ht
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hρ_le_δ, hδ_pos]
      · simp only [c, hle, ↓reduceIte] at ht
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hρ_le_δ, hδ_pos]
    have hval := hδ hdist
    rw [Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).2]
  let b : ContDiffBump c := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hb_mem : smoothMomentVec lam r k b ∈ smoothMomentCone lam r k :=
    ⟨b, b.contDiff (n := (⊤ : ℕ∞)), fun t => b.nonneg, rfl⟩
  have hL_nn : 0 ≤ ∫ t in caveSet lam r, q.eval t * b t := by
    rw [← dualPoly_eval_integral lam r L (b.contDiff (n := (⊤ : ℕ∞))).continuous]
    exact hL _ hb_mem
  have hprod_le_zero : ∀ t, q.eval t * b t ≤ 0 := by
    intro t
    by_cases ht : t ∈ Set.Icc (c - ρ) (c + ρ)
    · exact mul_nonpos_of_nonpos_of_nonneg ((hq_neg_on t ht).trans (by linarith)) b.nonneg
    · have hdist : b.rOut ≤ dist t c := by
        change ρ ≤ |t - c|
        by_contra hlt'
        push Not at hlt'
        exact ht ⟨by linarith [(abs_lt.mp hlt').1], by linarith [(abs_lt.mp hlt').2]⟩
      rw [b.zero_of_le_dist hdist, mul_zero]
  have hinner_sub : Set.Icc (c - ρ / 2) (c + ρ / 2) ⊆ caveSet lam r :=
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hc_sub
  have hint_full : IntegrableOn (fun t => q.eval t * b t) (caveSet lam r) volume :=
    (hcont.mul (b.contDiff (n := (⊤ : ℕ∞))).continuous).continuousOn.integrableOn_compact
      (isCompact_caveSet lam r)
  have hint_inner : IntegrableOn (fun t => q.eval t * b t) (Set.Icc (c - ρ / 2) (c + ρ / 2)) volume :=
    hint_full.mono_set hinner_sub
  have hstep1 : ∫ t in caveSet lam r, q.eval t * b t ≤
      ∫ t in Set.Icc (c - ρ / 2) (c + ρ / 2), q.eval t * b t := by
    have hneg_le : ∫ t in Set.Icc (c - ρ / 2) (c + ρ / 2), -(q.eval t * b t) ≤
        ∫ t in caveSet lam r, -(q.eval t * b t) :=
      setIntegral_mono_set hint_full.neg
        (Filter.Eventually.of_forall fun t => neg_nonneg.mpr (hprod_le_zero t))
        (Filter.Eventually.of_forall hinner_sub)
    rw [integral_neg, integral_neg] at hneg_le
    linarith
  have hstep2 : ∫ t in Set.Icc (c - ρ / 2) (c + ρ / 2), q.eval t * b t ≤
      ∫ _t in Set.Icc (c - ρ / 2) (c + ρ / 2), (q.eval t0 / 2) := by
    refine setIntegral_mono_on hint_inner (integrableOn_const (by simp)) measurableSet_Icc ?_
    intro t ht
    have hball : t ∈ Metric.closedBall c b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |t - c| ≤ ρ / 2
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [b.one_of_mem_closedBall hball, mul_one]
    exact hq_neg_on t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hconst_int : ∫ _t in Set.Icc (c - ρ / 2) (c + ρ / 2), (q.eval t0 / 2) =
      (q.eval t0 / 2) * ρ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have hneg : (q.eval t0 / 2) * ρ < 0 := mul_neg_of_neg_of_pos (by linarith) hρ_pos
  linarith

/-- General finite-dimensional convex-cone interior criterion: if `K ⊆ (Fin n → ℝ)` is a convex
cone and every nonzero continuous linear functional `L ≥ 0` on `K` satisfies `0 < L μ`, then
`μ ∈ interior K`. -/
private lemma cone_mem_interior_of_pos_on_dual {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK0 : 0 ∈ K)
    (hK_add : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ K → a • x ∈ K)
    {μ : Fin n → ℝ}
    (hdual : ∀ L : (Fin n → ℝ) →L[ℝ] ℝ, L ≠ 0 → (∀ x ∈ K, 0 ≤ L x) → 0 < L μ) :
    μ ∈ interior K := by
  have hK_conv : Convex ℝ K := fun _ hx _ hy _ _ ha hb _ =>
    hK_add (hK_smul ha hx) (hK_smul hb hy)
  have hK_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℝ)) (c : ι → ℝ),
      (∀ i ∈ s, f i ∈ K) → (∀ i ∈ s, 0 ≤ c i) → (∑ i ∈ s, c i • f i) ∈ K := by
    intro ι s f c hf hc
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hK0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hK_add (hK_smul (hc a (Finset.mem_insert_self a s)) (hf a (Finset.mem_insert_self a s)))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hc i (Finset.mem_insert_of_mem hi)))
  -- Step 1: `Submodule.span ℝ K = ⊤`
  have hspan_top : Submodule.span ℝ K = ⊤ := by
    by_contra hne
    have hex : ∃ x0 : Fin n → ℝ, x0 ∉ Submodule.span ℝ K := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x0, hx0⟩ := hex
    obtain ⟨L, u, hLx0, hLu⟩ := geometric_hahn_banach_point_closed
      (Submodule.convex (Submodule.span ℝ K))
      (Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ K)) hx0
    have hL_zero_on : ∀ y ∈ Submodule.span ℝ K, L y = 0 := by
      intro y hy
      by_contra hLy
      have hmem : ((u - 1) / L y) • y ∈ Submodule.span ℝ K := Submodule.smul_mem _ _ hy
      have h1 := hLu _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hLy] at h1
      linarith
    have hL_ne : L ≠ 0 := by
      intro h0
      have h0u := hLu 0 (Submodule.zero_mem _)
      rw [h0] at h0u hLx0
      change 0 < u at hLx0; change u < 0 at h0u
      linarith
    have hpos1 : 0 < L μ := hdual L hL_ne fun x hx =>
      le_of_eq (hL_zero_on x (Submodule.subset_span hx)).symm
    have hpos2 : 0 < (-L) μ := hdual (-L) (neg_ne_zero.mpr hL_ne) fun x hx => by
      change 0 ≤ -(L x); rw [hL_zero_on x (Submodule.subset_span hx)]; norm_num
    change 0 < -(L μ) at hpos2
    linarith
  -- Step 2: `(interior K).Nonempty` via an open positive orthant spanned by a basis `s ⊆ K`
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℝ K
  rw [hspan_top] at hs_span
  have hs_range : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ Submodule.span ℝ (Set.range (Subtype.val : s → Fin n → ℝ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hs_span.symm
  let b : Module.Basis s ℝ (Fin n → ℝ) := Module.Basis.mk hs_lin hs_range
  have : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  let e : (Fin n → ℝ) →L[ℝ] (s → ℝ) := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  set U : Set (Fin n → ℝ) := {x | ∀ i : s, 0 < e x i}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : s, (fun x => e x i) ⁻¹' Set.Ioi 0 := by
      ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage ((continuous_apply i).comp e.continuous)
  have hU_sub : U ⊆ K := by
    intro x hx
    have hrep : ∑ i : s, (b.equivFun x i) • b i = x := b.sum_equivFun x
    rw [← hrep]
    refine hK_sum (ι := s) Finset.univ (fun i : s => b i) (fun i : s => b.equivFun x i) ?_ ?_
    · intro i _
      have hb_eq : b i = i.1 := by simp [b]
      rw [hb_eq]; exact hs_sub i.2
    · intro i _
      exact (hx i).le
  set y0 : Fin n → ℝ := ∑ i : s, b i
  have hy0_U : y0 ∈ U := by
    intro j
    change 0 < b.equivFun (∑ i : s, b i) j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  have hy0_int : y0 ∈ interior K := mem_interior.mpr ⟨U, hU_sub, hU_open, hy0_U⟩
  -- Step 3: Separate `μ` from `interior K` if `μ ∉ interior K`
  by_contra hμ
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hμ
  set L' : (Fin n → ℝ) →L[ℝ] ℝ := -L
  have hL'_strict : ∀ y ∈ interior K, L' μ < L' y := fun y hy => by
    change -(L μ) < -(L y); linarith [hL y hy]
  have hL'_ne : L' ≠ 0 := by
    intro h0
    have h1 := hL'_strict y0 hy0_int
    rw [h0] at h1
    change (0 : ℝ) < 0 at h1
    linarith
  have hL'_le_K : ∀ x ∈ K, L' μ ≤ L' x := by
    intro x hx
    by_contra hgt
    push Not at hgt
    set gap := L' μ - L' x
    have hgap : 0 < gap := sub_pos.mpr hgt
    set M := |L' y0 - L' x| + 1
    have hM : 0 < M := by positivity
    set t := min (1 : ℝ) (gap / (2 * M))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_gap : t ≤ gap / (2 * M) := min_le_right _ _
    have hmem : x + t • (y0 - x) ∈ interior K :=
      hK_conv.add_smul_sub_mem_interior hx hy0_int ⟨ht_pos, ht_le1⟩
    have hlt := hL'_strict _ hmem
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hlt
    have hprod : t * (L' y0 - L' x) ≤ t * M := by
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      exact (le_abs_self _).trans (by linarith)
    have hprod2 : t * M ≤ gap / 2 := by
      calc t * M ≤ (gap / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le_gap hM.le
        _ = gap / 2 := by field_simp [hM.ne']
    linarith
  have hL'_μ_le0 : L' μ ≤ 0 := by
    have := hL'_le_K 0 hK0
    rwa [map_zero] at this
  have hL'_nn : ∀ x ∈ K, 0 ≤ L' x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    set s_pos := (|L' μ| + 1) / (-L' x)
    have hs_pos : 0 < s_pos := div_pos (by positivity) (neg_pos.mpr hneg)
    have h1 := hL'_le_K (s_pos • x) (hK_smul hs_pos.le hx)
    rw [map_smul, smul_eq_mul] at h1
    have hval : s_pos * L' x = -(|L' μ| + 1) := by
      dsimp only [s_pos]; field_simp [hneg.ne]
    rw [hval] at h1
    linarith [neg_abs_le (L' μ)]
  have hpos := hdual L' hL'_ne hL'_nn
  linarith

end SmoothMomentCone

section Proposition34AndEndToEnd

/-- **Proposition 3.4 (`prop:moments-known`, Smooth positive moment-matching representing density)**:
Given a symmetric matrix `A ∈ ℝ^{N × N}` (`N > 0`), positive recurrence off-diagonals `β_j > 0`,
an admissible finite spectral certificate `cert` at radius `δ ≥ 0` (Definition 3.1), and any
strictly larger band radius `r > δ`, there exists a bounded `C^∞` probability density `w : ℝ → ℝ`
bounded below by a strictly positive constant `w_min > 0` on `Λ = ⋃_i [λ_i - r, λ_i + r]` that:
- matches all moments `0 ≤ l ≤ 2k` of the discrete spectral measure of `(cert.B, cert.u 0)`,
- satisfies `∫_Λ w(t) dt = 1`, and
- makes the recurrence polynomials `p = lanczosPoly α β` orthonormal in `L²(Λ, w(t) dt)` with
  exact recurrence `X p_j = ∑ s, T_under s j • p_s`. -/
theorem prop_moments_known {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {α β : Fin k → ℝ} (hβ : ∀ j, 0 < β j)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r)
    (cert : AdmissibleCertificate A hA α β δ) :
    let lam := hA.eigenvalues
    let UB := cert.hB.eigenvectorUnitary.1
    let c : Fin cert.M → ℝ := fun m => ((UBᵀ *ᵥ (cert.u 0).ofLp) m) ^ 2
    let p := lanczosPoly α β
    ∃ (w : ℝ → ℝ) (w_min w_max : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) w ∧
      0 < w_min ∧
      (∀ t ∈ caveSet lam r, w_min ≤ w t) ∧
      (∀ t ∈ caveSet lam r, w t ≤ w_max) ∧
      (∫ t in caveSet lam r, w t = 1) ∧
      (∀ l : Fin (2 * k + 1),
        ∫ t in caveSet lam r, t ^ (l : ℕ) * w t = ∑ m : Fin cert.M, c m * cert.hB.eigenvalues m ^ (l : ℕ)) ∧
      p 0 = 1 ∧
      (∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s) ∧
      (∀ j l : Fin (k + 1),
        ∫ t in caveSet lam r, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0) := by
  intro lam UB c p
  have hr : 0 < r := lt_of_le_of_lt hδ hδr
  have hβ_ne : ∀ j, β j ≠ 0 := fun j => (hβ j).ne'
  set μ_vec : Fin (2 * k + 1) → ℝ := fun l => ∑ m : Fin cert.M, c m * cert.hB.eigenvalues m ^ (l : ℕ)
  -- Step 1: `μ_vec ∈ interior (smoothMomentCone lam r k)`
  have hμ_int : μ_vec ∈ interior (smoothMomentCone lam r k) := by
    refine cone_mem_interior_of_pos_on_dual
      (smoothMomentCone_zero lam r k)
      (fun hx hy => smoothMomentCone_add lam r k hx hy)
      (fun ha hx => smoothMomentCone_smul lam r k ha hx) ?_
    intro L hL_ne hL_cone
    have hq_ne : dualPoly L ≠ 0 := dualPoly_ne_zero hL_ne
    have hq_deg : (dualPoly L).natDegree ≤ 2 * k := dualPoly_natDegree_le L
    have hq_nn : ∀ t ∈ caveSet lam r, 0 ≤ (dualPoly L).eval t :=
      dualPoly_nonneg_of_cone_nonneg hr hL_cone
    have hpos := discrete_moment_pos_of_nonneg hβ_ne hδr cert hq_ne hq_deg hq_nn
    have hL_eq : L μ_vec = ∑ m : Fin cert.M, c m * (dualPoly L).eval (cert.hB.eigenvalues m) := by
      have hμ_exp : μ_vec = ∑ l : Fin (2 * k + 1), μ_vec l • Pi.single l (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc L μ_vec = ∑ l : Fin (2 * k + 1), L (Pi.single l 1) * μ_vec l := by
            conv_lhs => rw [hμ_exp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, smul_eq_mul, mul_comm]
        _ = ∑ l : Fin (2 * k + 1), ∑ m : Fin cert.M,
              c m * (L (Pi.single l 1) * cert.hB.eigenvalues m ^ (l : ℕ)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [μ_vec]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin cert.M, ∑ l : Fin (2 * k + 1),
              c m * (L (Pi.single l 1) * cert.hB.eigenvalues m ^ (l : ℕ)) := Finset.sum_comm
        _ = ∑ m : Fin cert.M, c m * (dualPoly L).eval (cert.hB.eigenvalues m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            dsimp only [dualPoly]
            rw [poly_sum_eval]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    rw [hL_eq]; exact hpos
  -- Step 2: Subtract a small multiple `w_min > 0` of the constant-1 moment vector and add it back
  set u_vec := smoothMomentVec lam r k (fun _ => 1)
  have hcont_sub : Continuous (fun ε : ℝ => μ_vec - ε • u_vec) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hnhds : (fun ε : ℝ => μ_vec - ε • u_vec) ⁻¹' interior (smoothMomentCone lam r k) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont_sub).mem_nhds (by simpa using hμ_int)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  set w_min : ℝ := η / 2
  have hw_min_pos : 0 < w_min := by positivity
  have hrem_mem : μ_vec - w_min • u_vec ∈ smoothMomentCone lam r k := by
    have hball : w_min ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw_min_pos]
      dsimp only [w_min]; linarith
    exact interior_subset (hη_ball hball)
  obtain ⟨g, hg_smooth, hg_nn, hg_mom⟩ := hrem_mem
  set w : ℝ → ℝ := fun t => g t + w_min
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w := hg_smooth.add contDiff_const
  have hw_lo : ∀ t ∈ caveSet lam r, w_min ≤ w t := fun t _ => by
    dsimp only [w]; linarith [hg_nn t]
  have hne_cave : (caveSet lam r).Nonempty := ⟨lam ⟨0, hN⟩, Set.mem_iUnion.mpr ⟨⟨0, hN⟩, by linarith, by linarith⟩⟩
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_caveSet lam r).exists_isMaxOn hne_cave hw_smooth.continuous.continuousOn
  set w_max := w t_max
  have hw_hi : ∀ t ∈ caveSet lam r, w t ≤ w_max := fun t ht => ht_max ht
  have hmom_eq : ∀ l : Fin (2 * k + 1),
      ∫ t in caveSet lam r, t ^ (l : ℕ) * w t = μ_vec l := by
    intro l
    have hadd : ∫ t in caveSet lam r, t ^ (l : ℕ) * (g t + w_min) =
        (∫ t in caveSet lam r, t ^ (l : ℕ) * g t) +
        w_min * (∫ t in caveSet lam r, t ^ (l : ℕ) * (1 : ℝ)) := by
      simp_rw [mul_add]
      rw [integral_add (integrableOn_pow_mul_cont lam r l hg_smooth.continuous)
        (integrableOn_pow_mul_cont lam r l continuous_const)]
      congr 1
      rw [← integral_const_mul]
      congr 1; funext t; ring
    have hgl : ∫ t in caveSet lam r, t ^ (l : ℕ) * g t = μ_vec l - w_min * u_vec l := by
      simpa [smoothMomentVec] using congrFun hg_mom l
    dsimp only [w]
    rw [hadd, hgl]
    dsimp only [u_vec, smoothMomentVec]
    ring
  have hw_prob : ∫ t in caveSet lam r, w t = 1 := by
    have h0 := hmom_eq ⟨0, by omega⟩
    simp only [pow_zero, one_mul] at h0
    have hsum1 : μ_vec ⟨0, by omega⟩ = 1 := by
      dsimp only [μ_vec, c]
      simp only [pow_zero, mul_one]
      have hR : UB * UBᵀ = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp cert.hB.eigenvectorUnitary.2
        rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
      have hdot : (UBᵀ *ᵥ (cert.u 0).ofLp) ⬝ᵥ (UBᵀ *ᵥ (cert.u 0).ofLp) =
          (cert.u 0).ofLp ⬝ᵥ (cert.u 0).ofLp := by
        have hLT : UBᵀᵀ * UBᵀ = 1 := by rwa [Matrix.transpose_transpose]
        exact isometry_dotProduct hLT (cert.u 0).ofLp
      have hu0 : (cert.u 0).ofLp ⬝ᵥ (cert.u 0).ofLp = 1 := by
        have hnorm := cert.hu_orth.1 0
        have hsq : ‖cert.u 0‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rwa [norm_toLp_sq] at hsq
      calc ∑ m : Fin cert.M, ((UBᵀ *ᵥ (cert.u 0).ofLp) m) ^ 2
          = (UBᵀ *ᵥ (cert.u 0).ofLp) ⬝ᵥ (UBᵀ *ᵥ (cert.u 0).ofLp) := by
              simp only [dotProduct, sq]
        _ = 1 := hdot.trans hu0
    exact h0.trans hsum1
  have hpoly_int : ∀ q : ℝ[X], q.natDegree ≤ 2 * k →
      ∫ t in caveSet lam r, q.eval t * w t = ∑ m : Fin cert.M, c m * q.eval (cert.hB.eigenvalues m) := by
    intro q hq
    have hq_exp : q = ∑ l : Fin (2 * k + 1), Polynomial.C (q.coeff l.1) * Polynomial.X ^ (l : ℕ) := by
      ext d
      rw [poly_sum_coeff]
      by_cases hd : d < 2 * k + 1
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro l _ hl
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne : d ≠ l.1 := fun h => hl (Fin.ext h.symm)
          simp [hne]
        · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : d ≠ l.1 := by omega
        simp [hne]
    conv_lhs => rw [hq_exp]
    have h1 : (fun t => (∑ l : Fin (2 * k + 1), Polynomial.C (q.coeff l.1) * Polynomial.X ^ (l : ℕ)).eval t * w t) =
        fun t => ∑ l : Fin (2 * k + 1), q.coeff l.1 * (t ^ (l : ℕ) * w t) := by
      funext t
      rw [poly_sum_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, mul_assoc]
    rw [h1, integral_finset_sum_cave (Finset.univ : Finset (Fin (2 * k + 1)))
      (fun l t => q.coeff l.1 * (t ^ (l : ℕ) * w t))
      (fun l _ => (integrableOn_pow_mul_cont lam r (l : ℕ) hw_smooth.continuous).const_mul _)]
    calc ∑ l : Fin (2 * k + 1), ∫ t in caveSet lam r, q.coeff l.1 * (t ^ (l : ℕ) * w t)
        = ∑ l : Fin (2 * k + 1), q.coeff l.1 * μ_vec l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [integral_const_mul, hmom_eq l]
      _ = ∑ m : Fin cert.M, c m * (∑ l : Fin (2 * k + 1), q.coeff l.1 * cert.hB.eigenvalues m ^ (l : ℕ)) := by
            simp_rw [μ_vec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ m : Fin cert.M, c m * q.eval (cert.hB.eigenvalues m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            congr 1
            conv_rhs => rw [hq_exp, poly_sum_eval]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  have horth_w : ∀ j l : Fin (k + 1),
      ∫ t in caveSet lam r, (p j).eval t * (p l).eval t * w t = if j = l then 1 else 0 := by
    intro j l
    have hdeg : (p j * p l).natDegree ≤ 2 * k := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hj := lanczosPoly_natDegree α hβ_ne j
      have hl := lanczosPoly_natDegree α hβ_ne l
      dsimp only [p]; omega
    have hmatch := hpoly_int (p j * p l) hdeg
    simp_rw [Polynomial.eval_mul] at hmatch
    rw [hmatch]
    have hspec_eq : ∑ m : Fin cert.M, c m * ((p j).eval (cert.hB.eigenvalues m) * (p l).eval (cert.hB.eigenvalues m)) =
        (Polynomial.aeval cert.B (p j) *ᵥ (cert.u 0).ofLp) ⬝ᵥ
          (Polynomial.aeval cert.B (p l) *ᵥ (cert.u 0).ofLp) := by
      rw [spectral_measure_inner cert.hB]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hspec_eq, lanczosPoly_aeval_B hβ_ne cert j, lanczosPoly_aeval_B hβ_ne cert l]
    have h := orthonormal_iff_ite.mp cert.hu_orth j l
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  exact ⟨w, w_min, w_max, hw_smooth, hw_min_pos, hw_lo, hw_hi, hw_prob, hmom_eq,
    lanczosPoly_zero α β, lanczosPoly_rec α hβ_ne, horth_w⟩

/-- **Theorem 5.1 (`thm:plato`, Plato's Cave Theorem directly from Definition 3.1 finite
admissibility)**:
Without taking any external representing density `w` or recurrence polynomials `p` as hypotheses,
every finite admissible `k`-step Lanczos run (`AdmissibleCertificate A hA α β δ` with `0 ≤ δ < r`,
`2r < g`, and `β_j > 0`) is realized on the **fixed** scalar multiplicity-one multiplication
operator `(A_* f)(t) = t f(t)` on `L²(Λ, dt)` with all 12 observation, compression, and
zero-leakage band-intertwining identities of Theorem 5.1. -/
theorem platos_cave_from_admissible {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {α β : Fin k → ℝ} (hβ : ∀ j, 0 < β j)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r)
    (hdisj : ∀ i j : Fin N, i ≠ j → 2 * r < |hA.eigenvalues i - hA.eigenvalues j|)
    (cert : AdmissibleCertificate A hA α β δ)
    (V : Matrix (Fin N) (Fin (k + 1)) ℝ) :
    let hr : 0 < r := lt_of_le_of_lt hδ hδr
    let lam := hA.eigenvalues
    let A_star := caveOp lam hr
    let E := fun i : Fin N => bandProj lam hr i
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let projA : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      fun i => matCLM (Matrix.vecMulVec (v i).ofLp (v i).ofLp)
    let p := lanczosPoly α β
    ‖A_star‖ = ‖A‖ + r ∧
    ∃ (c : ℝ) (b : CaveSpace lam r) (φ : Fin (k + 1) → CaveSpace lam r)
      (J L : EuclideanSpace ℝ (Fin N) →L[ℝ] CaveSpace lam r),
      (0 < c ∧ c ≤ (Real.sqrt 5)⁻¹) ∧
      let D : CaveSpace lam r →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
      let P : CaveSpace lam r →L[ℝ] CaveSpace lam r := L.comp D
      ‖b‖ = 1 ∧ φ 0 = b ∧ Orthonormal ℝ φ ∧
      (∀ j : Fin (k + 1), φ j = Polynomial.aeval A_star (p j) b) ∧
      (∀ j : Fin k, A_star (φ j.castSucc) = ∑ s : Fin (k + 1), tridiagUnder α β s j • φ s) ∧
      J.adjoint.comp J = 1 ∧ L.adjoint.comp L = 1 ∧
      D.comp L = 1 ∧ P.comp P = P ∧ ‖D‖ = c⁻¹ ∧ ‖P‖ = c⁻¹ ∧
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
  intro hr lam A_star E UA v projA p
  obtain ⟨w, w_min, w_max, hw_smooth, hw_min_pos, hw_lo, hw_hi, _, _, hp0, hrec, horth_w⟩ :=
    prop_moments_known hN hA hβ hδ hδr cert
  have hw_meas : AEStronglyMeasurable w (caveMeasure lam r) :=
    hw_smooth.continuous.aestronglyMeasurable
  obtain ⟨hnorm, _, hc_bnd, b, φ, J, L, hrest⟩ :=
    platos_cave_theorem hN hA hr hdisj (V := V) hw_min_pos hw_meas hw_lo hw_hi hp0 hrec horth_w
  exact ⟨hnorm, _, b, φ, J, L, hc_bnd, hrest⟩

/-- **Proposition A.3 (`prop:continuous-balanced`, Continuous smearing completion directly from
Definition 3.1 finite admissibility)**:
Without taking any external representing density `w` or polynomials `p` as hypotheses, every
finite admissible `k`-step Lanczos run at radius `δ ≥ 0` with `η > 0` and `r = δ + η` admits
a purely absolutely continuous realization on `H_ac` satisfying all compressions, exact
observations, strict intertwining `< η`, and gap-dependent incoming leakage `< η / (g_i - r)`. -/
theorem continuous_smearing_from_admissible {N k : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {α_rec β_rec : Fin k → ℝ} (hβ : ∀ j, 0 < β_rec j)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (cert : AdmissibleCertificate A hA α_rec β_rec δ)
    (V : Matrix (Fin N) (Fin (k + 1)) ℝ) :
    let r := δ + η
    let a := ‖A‖
    let M_V := max 1 ‖V‖
    let α := η / (2 * (2 * a + r + η))
    let κ_ac := M_V / α
    let lam := hA.eigenvalues
    let UA : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let p := lanczosPoly α_rec β_rec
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
  intro r a M_V α κ_ac lam UA v p
  have hδr : δ < r := by dsimp only [r]; linarith
  have hη_le_r : η ≤ r := by dsimp only [r]; linarith
  obtain ⟨w, w_min, w_max, hw_smooth, hw_min_pos, hw_lo, hw_hi, _, _, hp0, hrec, horth_w⟩ :=
    prop_moments_known hN hA hβ hδ hδr cert
  have hw_meas : AEStronglyMeasurable w (caveMeasure lam r) :=
    hw_smooth.continuous.aestronglyMeasurable
  exact continuous_smearing_completion hN hA hη hη_le_r (V := V)
    hw_min_pos hw_meas hw_lo hw_hi hp0 hrec horth_w

end Proposition34AndEndToEnd

end PlatosCave
