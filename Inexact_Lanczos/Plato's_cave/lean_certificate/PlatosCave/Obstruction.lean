module

public import PlatosCave.MatrixNormHelpers
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Obstruction

Formalization of Section 6 (Theorem 6.1 `thm:obstruction`: single-band polynomial,
monomial, Chebyshev, and multi-band `ℓ²` Chebyshev zero-leak lower bounds;
Theorem 6.2 `thm:leak-point`: exact local-error defect identity eq. (6.3),
quantitative incoming-leakage relaxation eq. (6.4), and infinite-multiplicity
point-spectrum invariance) and Appendix A (Proposition A.2 `prop:twostep`:
two-step zero-leak counterexample on `A = diag(-1, 1)`) from
*Repeated Lanczos eigenvectors as reflections in Plato's cave*.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial

namespace PlatosCave

section TridiagonalRecurrence

/-- Rectangular `(k + 1) × k` symmetric tridiagonal Lanczos matrix `T_under` with diagonal `α`
and sub/super-diagonal `β`. -/
def tridiagUnder {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun r j =>
    if (r : ℕ) = (j : ℕ) then α j
    else if (r : ℕ) = (j : ℕ) + 1 then β j
    else if h : (r : ℕ) + 1 = (j : ℕ) then β ⟨(r : ℕ), by omega⟩
    else 0

/-- Square `(k + 1) × (k + 1)` symmetric tridiagonal matrix `Z_m` extending `T_under`
with `(k, k)` entry `0` (Section 3, `Z_m`). -/
def tridiagExt {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r s =>
    if h : (s : ℕ) < k then tridiagUnder α β r ⟨(s : ℕ), h⟩
    else if h2 : (r : ℕ) + 1 = k then β ⟨(r : ℕ), by omega⟩
    else 0

/-- Columns `0 .. k-1` of `Z_m` agree with `T_under`. -/
lemma tridiagExt_col_castSucc {k : ℕ} (α β : Fin k → ℝ) (r : Fin (k + 1)) (j : Fin k) :
    tridiagExt α β r j.castSucc = tridiagUnder α β r j := by
  simp [tridiagExt, j.isLt]

/-- `tridiagUnder α β` has band width 1: entry `(r, j)` vanishes whenever `r > j + 1`. -/
lemma tridiagUnder_entry_zero_of_gt {k : ℕ} (α β : Fin k → ℝ)
    (r : Fin (k + 1)) (j : Fin k) (h : (j : ℕ) + 1 < (r : ℕ)) :
    tridiagUnder α β r j = 0 := by
  simp only [tridiagUnder, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- If `c : Fin (k + 1) → ℝ` vanishes on its last entry (`c (Fin.last k) = 0`), then
`Z_m *ᵥ c = T_under *ᵥ (fun j : Fin k => c j.castSucc)`. -/
lemma tridiagExt_mulVec_eq_under {k : ℕ} (α β : Fin k → ℝ)
    {c : Fin (k + 1) → ℝ} (hlast : c (Fin.last k) = 0) :
    tridiagExt α β *ᵥ c = tridiagUnder α β *ᵥ (fun j : Fin k => c j.castSucc) := by
  ext r
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tridiagExt_col_castSucc]

/-- Support propagation under `Z_m`: if `c` is supported on indices `≤ s` with `s < k`,
then `Z_m *ᵥ c` is supported on indices `≤ s + 1`. -/
lemma tridiagExt_mulVec_support {k : ℕ} (α β : Fin k → ℝ)
    {c : Fin (k + 1) → ℝ} {s : ℕ} (hs : s < k)
    (hsupp : ∀ r : Fin (k + 1), s < (r : ℕ) → c r = 0) :
    ∀ r : Fin (k + 1), s + 1 < (r : ℕ) → (tridiagExt α β *ᵥ c) r = 0 := by
  have hlast : c (Fin.last k) = 0 := hsupp (Fin.last k) (by simpa using hs)
  rw [tridiagExt_mulVec_eq_under α β hlast]
  intro r hr
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : s < (j : ℕ)
  · rw [hsupp j.castSucc hj, mul_zero]
  · have hgt : (j : ℕ) + 1 < (r : ℕ) := by omega
    rw [tridiagUnder_entry_zero_of_gt α β r j hgt, zero_mul]

/-- Monomial Krylov coordinate vector `z_{i,d} = ((Z_m - λ I)/a)^d e_0` (Section 6). -/
noncomputable def monomialCoord {k : ℕ} (α β : Fin k → ℝ) (lam a : ℝ) :
    ℕ → (Fin (k + 1) → ℝ)
  | 0 => Pi.single 0 1
  | d + 1 => a⁻¹ • ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
      monomialCoord α β lam a d)

/-- Chebyshev Krylov coordinate vector `t_{i,d}(r₀)` defined by the 3-term recursion in
Theorem 6.1 (`t_0 = e_0`, `t_1 = r₀⁻¹ (Z_m - λ I) e_0`,
`t_{d+2} = 2 r₀⁻¹ (Z_m - λ I) t_{d+1} - t_d`). -/
noncomputable def chebyshevCoord {k : ℕ} (α β : Fin k → ℝ) (lam r0 : ℝ) :
    ℕ → (Fin (k + 1) → ℝ)
  | 0 => Pi.single 0 1
  | 1 => r0⁻¹ • ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
      Pi.single 0 1)
  | d + 2 =>
      (2 * r0⁻¹) • ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
        chebyshevCoord α β lam r0 (d + 1)) - chebyshevCoord α β lam r0 d

/-- Support of `monomialCoord`: for every `d ≤ k`, `z_{i,d}` vanishes on indices `> d`. -/
lemma monomialCoord_support {k : ℕ} (α β : Fin k → ℝ) (lam a : ℝ) :
    ∀ d : ℕ, d ≤ k → ∀ r : Fin (k + 1), d < (r : ℕ) → monomialCoord α β lam a d r = 0 := by
  intro d
  induction d with
  | zero =>
    intro _ r hr
    have hne : r ≠ 0 := by intro h; subst h; simp at hr
    simp [monomialCoord, hne]
  | succ d ih =>
    intro hdk r hr
    have hlt : d < k := by omega
    have hsupp_d := ih hlt.le
    simp only [monomialCoord, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply]
    have h1 : (tridiagExt α β *ᵥ monomialCoord α β lam a d) r = 0 :=
      tridiagExt_mulVec_support α β hlt hsupp_d r hr
    have h2 : monomialCoord α β lam a d r = 0 := hsupp_d r (by omega)
    simp [h1, h2]

/-- In particular, for `1 ≤ d ≤ k`, the last coordinate `(w_{i,d-1})_m = (z_{i,d-1})_k` vanishes. -/
lemma monomialCoord_prev_last_zero {k : ℕ} (α β : Fin k → ℝ) (lam a : ℝ)
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    monomialCoord α β lam a (d - 1) (Fin.last k) = 0 :=
  monomialCoord_support α β lam a (d - 1) (by omega) (Fin.last k) (by simp; omega)

/-- Support of `chebyshevCoord`: for every `d ≤ k`, `t_{i,d}(r₀)` vanishes on indices `> d`. -/
lemma chebyshevCoord_support {k : ℕ} (α β : Fin k → ℝ) (lam r0 : ℝ) :
    ∀ d : ℕ, d ≤ k → ∀ r : Fin (k + 1), d < (r : ℕ) → chebyshevCoord α β lam r0 d r = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      intro _ r hr
      have hne : r ≠ 0 := by intro h; subst h; simp at hr
      simp [chebyshevCoord, hne]
    | 1 =>
      intro h1k r hr
      have h0supp : ∀ s : Fin (k + 1), 0 < (s : ℕ) → (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) s = 0 := by
        intro s hs
        have hne : s ≠ 0 := by intro h; subst h; simp at hs
        simp [hne]
      simp only [chebyshevCoord, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply]
      have h1 : (tridiagExt α β *ᵥ (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ)) r = 0 :=
        tridiagExt_mulVec_support α β (by omega) h0supp r hr
      have h2 : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) r = 0 := h0supp r (by omega)
      simp [h1, h2]
    | d + 2 =>
      intro hd2k r hr
      have hsupp1 := ih (d + 1) (by omega) (by omega)
      have hsupp0 := ih d (by omega) (by omega)
      simp only [chebyshevCoord, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      have h1 : (tridiagExt α β *ᵥ chebyshevCoord α β lam r0 (d + 1)) r = 0 :=
        tridiagExt_mulVec_support α β (by omega) hsupp1 r hr
      have h2 : chebyshevCoord α β lam r0 (d + 1) r = 0 := hsupp1 r (by omega)
      have h3 : chebyshevCoord α β lam r0 d r = 0 := hsupp0 r (by omega)
      simp [h1, h2, h3]

/-- Exact Lanczos polynomial correspondence under `Z_m`: if `p : Fin (k + 1) → ℝ[X]` satisfies
`p 0 = 1` and `X * p j.castSucc = ∑ r, T_under r j • p r`, then for any vector `c` with
`c (Fin.last k) = 0`, `∑ r, (Z_m *ᵥ c) r • p r = X * ∑ r, c r • p r`. -/
lemma tridiagExt_poly_correspondence {k : ℕ} {α β : Fin k → ℝ}
    {p : Fin (k + 1) → ℝ[X]}
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ r : Fin (k + 1), tridiagUnder α β r j • p r)
    {c : Fin (k + 1) → ℝ} (hlast : c (Fin.last k) = 0) :
    ∑ r : Fin (k + 1), (tridiagExt α β *ᵥ c) r • p r =
      Polynomial.X * ∑ r : Fin (k + 1), c r • p r := by
  rw [tridiagExt_mulVec_eq_under α β hlast]
  conv_rhs => rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
  rw [Finset.mul_sum]
  calc ∑ r : Fin (k + 1), (tridiagUnder α β *ᵥ fun j => c j.castSucc) r • p r
      = ∑ r : Fin (k + 1), ∑ j : Fin k, (tridiagUnder α β r j * c j.castSucc) • p r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.mulVec, dotProduct, Finset.sum_smul]
    _ = ∑ j : Fin k, ∑ r : Fin (k + 1), c j.castSucc • (tridiagUnder α β r j • p r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
          rw [mul_comm, mul_smul]
    _ = ∑ j : Fin k, c j.castSucc • (Polynomial.X * p j.castSucc) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.smul_sum, ← hrec j]
    _ = ∑ j : Fin k, Polynomial.X * (c j.castSucc • p j.castSucc) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.mul_smul_comm]

/-- Monomial polynomial representation: for every `d ≤ k`,
`∑ r, z_{i,d} r • p r = (C a⁻¹ * (X - C λ))^d`. -/
lemma monomialCoord_poly {k : ℕ} {α β : Fin k → ℝ}
    {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ r : Fin (k + 1), tridiagUnder α β r j • p r)
    (lam a : ℝ) :
    ∀ d : ℕ, d ≤ k →
      ∑ r : Fin (k + 1), monomialCoord α β lam a d r • p r =
        (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) ^ d := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [monomialCoord, hp0]
  | succ d ih =>
    intro hdk
    have hlast : monomialCoord α β lam a d (Fin.last k) = 0 :=
      monomialCoord_support α β lam a d (by omega) (Fin.last k) (by simp; omega)
    have hstep : ∑ r : Fin (k + 1),
        ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
          monomialCoord α β lam a d) r • p r =
        (Polynomial.X - Polynomial.C lam) * ∑ r : Fin (k + 1), monomialCoord α β lam a d r • p r := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_eq_mul, mul_smul]
      rw [tridiagExt_poly_correspondence hrec hlast, ← Finset.smul_sum, sub_mul,
        Polynomial.C_mul']
    calc ∑ r : Fin (k + 1), monomialCoord α β lam a (d + 1) r • p r
        = a⁻¹ • ∑ r : Fin (k + 1),
            ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
              monomialCoord α β lam a d) r • p r := by
            simp only [monomialCoord, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      _ = Polynomial.C a⁻¹ * ((Polynomial.X - Polynomial.C lam) *
            ∑ r : Fin (k + 1), monomialCoord α β lam a d r • p r) := by
            rw [hstep, Polynomial.C_mul']
      _ = (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) ^ (d + 1) := by
            rw [ih (by omega), pow_succ', mul_assoc]

/-- Chebyshev polynomial representation: for every `d ≤ k`,
`∑ r, t_{i,d}(r₀) r • p r = (T ℝ d).comp (C r₀⁻¹ * (X - C λ))`. -/
lemma chebyshevCoord_poly {k : ℕ} {α β : Fin k → ℝ}
    {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ r : Fin (k + 1), tridiagUnder α β r j • p r)
    (lam r0 : ℝ) :
    ∀ d : ℕ, d ≤ k →
      ∑ r : Fin (k + 1), chebyshevCoord α β lam r0 d r • p r =
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).comp
          (Polynomial.C r0⁻¹ * (Polynomial.X - Polynomial.C lam)) := by
  set lin : ℝ[X] := Polynomial.C r0⁻¹ * (Polynomial.X - Polynomial.C lam)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      intro _
      simp [chebyshevCoord, hp0]
    | 1 =>
      intro h1k
      have hlast : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) (Fin.last k) = 0 := by
        have hne : Fin.last k ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp [hne]
      have hstep : ∑ r : Fin (k + 1),
          ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
            (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ)) r • p r =
          (Polynomial.X - Polynomial.C lam) *
            ∑ r : Fin (k + 1), (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) r • p r := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_eq_mul, mul_smul]
        rw [tridiagExt_poly_correspondence hrec hlast, ← Finset.smul_sum, sub_mul,
          Polynomial.C_mul']
      calc ∑ r : Fin (k + 1), chebyshevCoord α β lam r0 1 r • p r
          = r0⁻¹ • ∑ r : Fin (k + 1),
              ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
                Pi.single 0 1) r • p r := by
              simp only [chebyshevCoord, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
        _ = Polynomial.C r0⁻¹ * ((Polynomial.X - Polynomial.C lam) * 1) := by
              rw [hstep, Polynomial.C_mul']
              simp [hp0]
        _ = (Polynomial.Chebyshev.T ℝ (1 : ℤ)).comp lin := by
              rw [Polynomial.Chebyshev.T_one, Polynomial.X_comp, mul_one]
    | d + 2 =>
      intro hd2k
      have hlast : chebyshevCoord α β lam r0 (d + 1) (Fin.last k) = 0 :=
        chebyshevCoord_support α β lam r0 (d + 1) (by omega) (Fin.last k) (by simp; omega)
      have hstep : ∑ r : Fin (k + 1),
          ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
            chebyshevCoord α β lam r0 (d + 1)) r • p r =
          (Polynomial.X - Polynomial.C lam) *
            ∑ r : Fin (k + 1), chebyshevCoord α β lam r0 (d + 1) r • p r := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_eq_mul, mul_smul]
        rw [tridiagExt_poly_correspondence hrec hlast, ← Finset.smul_sum, sub_mul,
          Polynomial.C_mul']
      have ih1 := ih (d + 1) (by omega) (by omega)
      have ih0 := ih d (by omega) (by omega)
      have hT : Polynomial.Chebyshev.T ℝ ((d + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (d : ℤ) := by
        have hcast : ((d + 2 : ℕ) : ℤ) = (d : ℤ) + 2 := by push_cast; ring
        have hcast1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
        rw [hcast, hcast1, Polynomial.Chebyshev.T_add_two]
      calc ∑ r : Fin (k + 1), chebyshevCoord α β lam r0 (d + 2) r • p r
          = (2 * r0⁻¹) • ∑ r : Fin (k + 1),
              ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ
                chebyshevCoord α β lam r0 (d + 1)) r • p r -
            ∑ r : Fin (k + 1), chebyshevCoord α β lam r0 d r • p r := by
              simp only [chebyshevCoord, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
        _ = 2 * lin * (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).comp lin -
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).comp lin := by
              rw [hstep, ih1, ih0, ← Polynomial.C_mul']
              simp only [lin, map_mul, map_ofNat]
              ring
        _ = (Polynomial.Chebyshev.T ℝ ((d + 2 : ℕ) : ℤ)).comp lin := by
              rw [hT, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
                Polynomial.ofNat_comp, Polynomial.X_comp]
              simp

end TridiagonalRecurrence

section HilbertObstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A spectral band projection `E` of a bounded operator `A_op` onto an interval
`[lam - r, lam + r]`: an idempotent self-adjoint contraction commuting with `A_op`
satisfying the polynomial spectral calculus bound
`‖h(A_op) (E x)‖ ≤ M ‖E x‖` whenever `|h(t)| ≤ M` on `[lam - r, lam + r]`. -/
structure SpectralBandProj (A_op : H →L[ℝ] H) (lam r : ℝ) where
  proj : H →L[ℝ] H
  idem : proj.comp proj = proj
  selfAdj : ∀ x y : H, ⟪proj x, y⟫_ℝ = ⟪x, proj y⟫_ℝ
  comm : proj.comp A_op = A_op.comp proj
  poly_bound : ∀ (h : ℝ[X]) (M : ℝ), 0 ≤ M →
    (∀ t ∈ Set.Icc (lam - r) (lam + r), |h.eval t| ≤ M) →
    ∀ x : H, ‖Polynomial.aeval A_op h (proj x)‖ ≤ M * ‖proj x‖

lemma SpectralBandProj.norm_proj_le {A_op : H →L[ℝ] H} {lam r : ℝ}
    (E : SpectralBandProj A_op lam r) (x : H) :
    ‖E.proj x‖ ≤ ‖x‖ := by
  have h1 : ‖E.proj x‖ ^ 2 = ⟪E.proj x, x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪E.proj x, E.proj x⟫_ℝ = ⟪x, (E.proj.comp E.proj) x⟫_ℝ := by
            rw [E.selfAdj, ContinuousLinearMap.comp_apply]
      _ = ⟪x, E.proj x⟫_ℝ := by rw [E.idem]
      _ = ⟪E.proj x, x⟫_ℝ := real_inner_comm _ _
  have hcs : ⟪E.proj x, x⟫_ℝ ≤ ‖E.proj x‖ * ‖x‖ := real_inner_le_norm _ _
  have hsq : ‖E.proj x‖ ^ 2 ≤ ‖E.proj x‖ * ‖x‖ := h1 ▸ hcs
  by_cases h0 : ‖E.proj x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖E.proj x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma SpectralBandProj.comm_aeval {A_op : H →L[ℝ] H} {lam r : ℝ}
    (E : SpectralBandProj A_op lam r) (h : ℝ[X]) (x : H) :
    E.proj (Polynomial.aeval A_op h x) = Polynomial.aeval A_op h (E.proj x) := by
  induction h using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add]
    change E.proj (Polynomial.aeval A_op p x + Polynomial.aeval A_op q x) =
      Polynomial.aeval A_op p (E.proj x) + Polynomial.aeval A_op q (E.proj x)
    rw [map_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    change E.proj (c • (A_op ^ n) x) = c • (A_op ^ n) (E.proj x)
    rw [map_smul]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change E.proj (A_op ((A_op ^ n) x)) = A_op ((A_op ^ n) (E.proj x))
      have hcomm : E.proj (A_op ((A_op ^ n) x)) = A_op (E.proj ((A_op ^ n) x)) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f ((A_op ^ n) x)) E.comm
      rw [hcomm, ih]

/-- **Theorem 6.1(1) (`thm:obstruction`, Single-band polynomial, monomial, and Chebyshev bounds)**:
For any bounded observation `D : H →L[ℝ] (EuclideanSpace ℝ (Fin N))` recovering `D (φ j) = V(:,j)`
where `φ j = p_j(A_op) b` with `‖b‖ = 1`, if band `i` is isolated (`v_iᵀ D = v_iᵀ D E_i`), then:
1. For every polynomial `h = ∑ z_j p_j` with `|h(t)| ≤ M` on `[λ_i - r, λ_i + r]`:
   `|v_i ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * ‖E_i b‖ * M ≤ ‖D‖ * M` (proof of Thm. 6.1(1)).
2. Monomial bound (`1 ≤ d ≤ k`, `a > 0`, `r > 0`):
   `|ℓ_{i,d}| * (a / r)^d ≤ ‖D‖` where `ℓ_{i,d} = v_i ⬝ᵥ (V *ᵥ z_{i,d})`.
3. Chebyshev bound (`0 ≤ d ≤ k`, `0 < r ≤ r₀`):
   `|τ_{i,d}(r₀)| ≤ ‖D‖ * ‖E_i b‖ ≤ ‖D‖` where `τ_{i,d}(r₀) = v_i ⬝ᵥ (V *ᵥ t_{i,d}(r₀))`. -/
theorem obstruction_single_band {N k : ℕ}
    {A_op : H →L[ℝ] H} {lam r : ℝ} (hr : 0 < r)
    (E : SpectralBandProj A_op lam r)
    {b : H} (hb : ‖b‖ = 1)
    {α β : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    {D : H →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    (hObs : ∀ j : Fin (k + 1), D (Polynomial.aeval A_op (p j) b) = WithLp.toLp 2 (fun s => V s j))
    {vi : Fin N → ℝ} (hvi : ‖WithLp.toLp 2 vi‖ = 1)
    (hIso : ∀ x : H, ⟪WithLp.toLp 2 vi, D x⟫_ℝ = ⟪WithLp.toLp 2 vi, D (E.proj x)⟫_ℝ) :
    -- (1) General polynomial bound (proof of Thm. 6.1(1))
    (∀ (z : Fin (k + 1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc (lam - r) (lam + r),
        |(∑ j : Fin (k + 1), z j • p j).eval t| ≤ M) →
      |vi ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * ‖E.proj b‖ * M ∧ |vi ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * M) ∧
    -- (2) Monomial bound
    (∀ (a : ℝ), 0 < a → ∀ d : ℕ, d ≤ k →
      |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)| * (a / r) ^ d ≤ ‖D‖) ∧
    -- (3) Chebyshev bound
    (∀ (r0 : ℝ), r ≤ r0 → ∀ d : ℕ, d ≤ k →
      |vi ⬝ᵥ (V *ᵥ chebyshevCoord α β lam r0 d)| ≤ ‖D‖ * ‖E.proj b‖ ∧
      |vi ⬝ᵥ (V *ᵥ chebyshevCoord α β lam r0 d)| ≤ ‖D‖) := by
  have hEb_le1 : ‖E.proj b‖ ≤ 1 := by rw [← hb]; exact E.norm_proj_le b
  have hD_lin : ∀ z : Fin (k + 1) → ℝ,
      D (Polynomial.aeval A_op (∑ j : Fin (k + 1), z j • p j) b) = WithLp.toLp 2 (V *ᵥ z) := by
    intro z
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    ext s
    simp only [Finset.sum_apply, WithLp.ofLp_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change (D (z j • Polynomial.aeval A_op (p j) b)).ofLp s = _
    rw [map_smul, hObs j]
    simp [mul_comm]
  have hinner_eq : ∀ z : Fin (k + 1) → ℝ,
      ⟪WithLp.toLp 2 vi, WithLp.toLp 2 (V *ᵥ z)⟫_ℝ = vi ⬝ᵥ (V *ᵥ z) := by
    intro z
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hPoly : ∀ (z : Fin (k + 1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc (lam - r) (lam + r), |(∑ j : Fin (k + 1), z j • p j).eval t| ≤ M) →
      |vi ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * ‖E.proj b‖ * M ∧ |vi ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * M := by
    intro z M hM hbound
    set h : ℝ[X] := ∑ j : Fin (k + 1), z j • p j
    have h1 : |vi ⬝ᵥ (V *ᵥ z)| ≤ ‖D‖ * ‖E.proj b‖ * M := by
      calc |vi ⬝ᵥ (V *ᵥ z)|
          = |⟪WithLp.toLp 2 vi, D (Polynomial.aeval A_op h b)⟫_ℝ| := by
              rw [hD_lin z, hinner_eq z]
        _ = |⟪WithLp.toLp 2 vi, D (E.proj (Polynomial.aeval A_op h b))⟫_ℝ| := by rw [hIso]
        _ ≤ ‖WithLp.toLp 2 vi‖ * ‖D (E.proj (Polynomial.aeval A_op h b))‖ :=
              abs_real_inner_le_norm _ _
        _ = ‖D (Polynomial.aeval A_op h (E.proj b))‖ := by
              rw [hvi, one_mul, E.comm_aeval]
        _ ≤ ‖D‖ * ‖Polynomial.aeval A_op h (E.proj b)‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (M * ‖E.proj b‖) :=
              mul_le_mul_of_nonneg_left (E.poly_bound h M hM hbound b) (norm_nonneg D)
        _ = ‖D‖ * ‖E.proj b‖ * M := by ring
    have h2 : ‖D‖ * ‖E.proj b‖ * M ≤ ‖D‖ * M := by
      calc ‖D‖ * ‖E.proj b‖ * M = (‖D‖ * M) * ‖E.proj b‖ := by ring
        _ ≤ (‖D‖ * M) * 1 := mul_le_mul_of_nonneg_left hEb_le1 (mul_nonneg (norm_nonneg D) hM)
        _ = ‖D‖ * M := mul_one _
    exact ⟨h1, h1.trans h2⟩
  have hMono : ∀ (a : ℝ), 0 < a → ∀ d : ℕ, d ≤ k →
      |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)| * (a / r) ^ d ≤ ‖D‖ := by
    intro a ha d hdk
    have hpoly := monomialCoord_poly hp0 hrec lam a d hdk
    have heval : ∀ t ∈ Set.Icc (lam - r) (lam + r),
        |(∑ j : Fin (k + 1), monomialCoord α β lam a d j • p j).eval t| ≤ (r / a) ^ d := by
      intro t ht
      rw [hpoly, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_pow, abs_mul,
        abs_inv, abs_of_pos ha]
      have htr : |t - lam| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hfrac : a⁻¹ * |t - lam| ≤ r / a := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr ha.le)
      exact pow_le_pow_left₀ (by positivity) hfrac d
    have hbnd := (hPoly (monomialCoord α β lam a d) ((r / a) ^ d) (by positivity) heval).2
    have hinv : (r / a) ^ d * (a / r) ^ d = 1 := by
      rw [← mul_pow]
      have : (r / a) * (a / r) = 1 := by field_simp [ha.ne', hr.ne']
      rw [this, one_pow]
    calc |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)| * (a / r) ^ d
        ≤ (‖D‖ * (r / a) ^ d) * (a / r) ^ d :=
            mul_le_mul_of_nonneg_right hbnd (by positivity)
      _ = ‖D‖ * ((r / a) ^ d * (a / r) ^ d) := by ring
      _ = ‖D‖ := by rw [hinv, mul_one]
  have hCheb : ∀ (r0 : ℝ), r ≤ r0 → ∀ d : ℕ, d ≤ k →
      |vi ⬝ᵥ (V *ᵥ chebyshevCoord α β lam r0 d)| ≤ ‖D‖ * ‖E.proj b‖ ∧
      |vi ⬝ᵥ (V *ᵥ chebyshevCoord α β lam r0 d)| ≤ ‖D‖ := by
    intro r0 hr0 d hdk
    have hr0_pos : 0 < r0 := hr.trans_le hr0
    have hpoly := chebyshevCoord_poly hp0 hrec lam r0 d hdk
    have heval : ∀ t ∈ Set.Icc (lam - r) (lam + r),
        |(∑ j : Fin (k + 1), chebyshevCoord α β lam r0 d j • p j).eval t| ≤ 1 := by
      intro t ht
      rw [hpoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hu : |r0⁻¹ * (t - lam)| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hr0_pos]
        have htr : |t - lam| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc r0⁻¹ * |t - lam| ≤ r0⁻¹ * r0 :=
              mul_le_mul_of_nonneg_left (htr.trans hr0) (inv_nonneg.mpr hr0_pos.le)
          _ = 1 := inv_mul_cancel₀ hr0_pos.ne'
      exact Polynomial.Chebyshev.abs_eval_T_real_le_one (d : ℤ) hu
    simpa only [mul_one] using hPoly (chebyshevCoord α β lam r0 d) 1 zero_le_one heval
  exact ⟨hPoly, hMono, hCheb⟩

/-- **Theorem 6.1(2) (`thm:obstruction`, Multi-band `ℓ²` Chebyshev lower bound eq. (6.2))**:
when `E_1, …, E_N` are pairwise orthogonal band projections (`E_i E_j = 0` for `i ≠ j`)
satisfying exact band isolation `v_iᵀ D = v_iᵀ D E_i`, then for ANY choice of degrees
`d : Fin N → ℕ` with `d i ≤ k` (hence for the maximum over `0 ≤ d ≤ k` in every band):
`√(∑ i, |τ_{i, d i}(r)|²) ≤ ‖D‖`. -/
theorem obstruction_multiband_chebyshev {N k : ℕ}
    {A_op : H →L[ℝ] H} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (E : ∀ i : Fin N, SpectralBandProj A_op (lam i) r)
    (hOrth : ∀ i j : Fin N, i ≠ j → ∀ x : H, ⟪(E i).proj x, (E j).proj x⟫_ℝ = 0)
    {b : H} (hb : ‖b‖ = 1)
    {α β : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    {D : H →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    (hObs : ∀ j : Fin (k + 1), D (Polynomial.aeval A_op (p j) b) = WithLp.toLp 2 (fun s => V s j))
    {v : Fin N → (Fin N → ℝ)} (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ = 1)
    (hIso : ∀ (i : Fin N) (x : H), ⟪WithLp.toLp 2 (v i), D x⟫_ℝ =
      ⟪WithLp.toLp 2 (v i), D ((E i).proj x)⟫_ℝ)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ k) :
    Real.sqrt (∑ i : Fin N, |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2) ≤ ‖D‖ := by
  -- Bessel's inequality for mutually orthogonal band projections: `∑ i, ‖E_i b‖² ≤ ‖b‖² = 1`
  have hBessel : ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 ≤ 1 := by
    have hsum_norm : ‖∑ i : Fin N, (E i).proj b‖ ^ 2 = ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_inner, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq _
      · intro j _ hji; exact hOrth j i hji b
      · simp
    have hinner_sum : ⟪∑ i : Fin N, (E i).proj b, b⟫_ℝ = ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪(E i).proj b, b⟫_ℝ = ⟪((E i).proj.comp (E i).proj) b, b⟫_ℝ := by rw [(E i).idem]
        _ = ⟪(E i).proj b, (E i).proj b⟫_ℝ := by
              rw [ContinuousLinearMap.comp_apply, (E i).selfAdj]
    have hcs : ⟪∑ i : Fin N, (E i).proj b, b⟫_ℝ ≤ ‖∑ i : Fin N, (E i).proj b‖ * ‖b‖ :=
      real_inner_le_norm _ _
    rw [hinner_sum, hb, mul_one] at hcs
    have hsq : (∑ i : Fin N, ‖(E i).proj b‖ ^ 2) ^ 2 ≤ ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ i : Fin N, ‖(E i).proj b‖ ^ 2) ^ 2
          ≤ ‖∑ i : Fin N, (E i).proj b‖ ^ 2 := pow_le_pow_left₀ hnn hcs 2
        _ = ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := hsum_norm
    nlinarith
  have hsum_le : ∑ i : Fin N, |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2 ≤ ‖D‖ ^ 2 := by
    have hterm : ∀ i : Fin N,
        |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2 ≤ ‖D‖ ^ 2 * ‖(E i).proj b‖ ^ 2 := by
      intro i
      have h1 := ((obstruction_single_band hr (E i) hb hp0 hrec hObs (hv i) (hIso i)).2.2 r le_rfl (d i) (hd i)).1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [mul_pow] at hsq
    calc ∑ i : Fin N, |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2
        ≤ ∑ i : Fin N, ‖D‖ ^ 2 * ‖(E i).proj b‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = ‖D‖ ^ 2 * ∑ i : Fin N, ‖(E i).proj b‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ‖D‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hBessel (sq_nonneg _)
      _ = ‖D‖ ^ 2 := mul_one _
  calc Real.sqrt (∑ i : Fin N, |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2)
      ≤ Real.sqrt (‖D‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = ‖D‖ := Real.sqrt_sq (norm_nonneg D)

/-- **Theorem 6.1 (Final-sentence transfer to `‖P‖` and `1/|c|` for `c ≠ 0`)**:
1. If `L : ℝ^N →L[ℝ] H` is an isometry (`∀ y, ‖L y‖ = ‖y‖`) and `P = L ∘ D`, then `‖P‖ = ‖D‖`,
   so every lower bound on `‖D‖` in Theorem 6.1 holds verbatim for `‖P‖`.
2. If `J : ℝ^N →L[ℝ] H` is an isometry (`∀ y, ‖J y‖ = ‖y‖`), `c ≠ 0`, and
   `J^* (φ j) = c • V(:,j)` with band isolation `⟪v_i, J^* x⟫ = ⟪v_i, J^* (E_i x)⟫`, then
   `D := c⁻¹ • J^*` satisfies `D (φ j) = V(:,j)`, the same band isolation, and `‖D‖ ≤ 1 / |c|`
   (with equality `‖D‖ = 1 / |c|` when `0 < N`), so every lower bound in Theorem 6.1 holds for
   `1 / |c|`. (When `c < 0`, `1 / c < 0`, so `1 / |c|` is strictly required for signed `c`.) -/
theorem obstruction_norm_transfer {N k : ℕ} [CompleteSpace H]
    {A_op : H →L[ℝ] H} {lam : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (E : ∀ i : Fin N, SpectralBandProj A_op (lam i) r)
    (hOrth : ∀ i j : Fin N, i ≠ j → ∀ x : H, ⟪(E i).proj x, (E j).proj x⟫_ℝ = 0)
    {b : H} (hb : ‖b‖ = 1)
    {α β : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {v : Fin N → (Fin N → ℝ)} (hv : ∀ i, ‖WithLp.toLp 2 (v i)‖ = 1)
    (d : Fin N → ℕ) (hd : ∀ i, d i ≤ k) :
    -- (a) Isometric postcomposition `P = L ∘ D` preserves `‖P‖ = ‖D‖`
    (∀ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (D : H →L[ℝ] EuclideanSpace ℝ (Fin N)),
      (∀ y, ‖L y‖ = ‖y‖) → ‖L.comp D‖ = ‖D‖) ∧
    -- (b) Signed nonzero scale `c ≠ 0` transfers every Theorem 6.1 lower bound to `1 / |c|`
    (∀ (J : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (c : ℝ),
      c ≠ 0 → (∀ y, ‖J y‖ = ‖y‖) →
      (∀ j : Fin (k + 1), J.adjoint (Polynomial.aeval A_op (p j) b) =
        c • WithLp.toLp 2 (fun s => V s j)) →
      (∀ (i : Fin N) (x : H), ⟪WithLp.toLp 2 (v i), J.adjoint x⟫_ℝ =
        ⟪WithLp.toLp 2 (v i), J.adjoint ((E i).proj x)⟫_ℝ) →
      (∀ (i : Fin N) (a : ℝ), 0 < a → ∀ deg : ℕ, deg ≤ k →
        |v i ⬝ᵥ (V *ᵥ monomialCoord α β (lam i) a deg)| * (a / r) ^ deg ≤ 1 / |c|) ∧
      (∀ (i : Fin N) (r0 : ℝ), r ≤ r0 → ∀ deg : ℕ, deg ≤ k →
        |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r0 deg)| ≤ 1 / |c|) ∧
      Real.sqrt (∑ i : Fin N, |v i ⬝ᵥ (V *ᵥ chebyshevCoord α β (lam i) r (d i))| ^ 2) ≤ 1 / |c|) := by
  refine ⟨?_, ?_⟩
  · intro L D hL
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x => ?_
      rw [ContinuousLinearMap.comp_apply, hL (D x)]
      exact D.le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (L.comp D)) fun x => ?_
      rw [← hL (D x)]
      exact (L.comp D).le_opNorm x
  · intro J c hc hJ hJObs hJIso
    set D : H →L[ℝ] EuclideanSpace ℝ (Fin N) := c⁻¹ • J.adjoint
    have hD_norm : ‖D‖ ≤ 1 / |c| := by
      have hJadj : ‖J.adjoint‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [hJ y, one_mul]
      calc ‖D‖ = |c⁻¹| * ‖J.adjoint‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |c⁻¹| * 1 := mul_le_mul_of_nonneg_left hJadj (abs_nonneg _)
        _ = 1 / |c| := by rw [mul_one, abs_inv, one_div]
    have hDObs : ∀ j : Fin (k + 1), D (Polynomial.aeval A_op (p j) b) =
        WithLp.toLp 2 (fun s => V s j) := fun j => by
      change c⁻¹ • J.adjoint (Polynomial.aeval A_op (p j) b) = _
      rw [hJObs j, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hDIso : ∀ (i : Fin N) (x : H), ⟪WithLp.toLp 2 (v i), D x⟫_ℝ =
        ⟪WithLp.toLp 2 (v i), D ((E i).proj x)⟫_ℝ := fun i x => by
      change ⟪WithLp.toLp 2 (v i), c⁻¹ • J.adjoint x⟫_ℝ =
        ⟪WithLp.toLp 2 (v i), c⁻¹ • J.adjoint ((E i).proj x)⟫_ℝ
      rw [real_inner_smul_right, real_inner_smul_right, hJIso i x]
    refine ⟨fun i a ha deg hdeg => ?_, fun i r0 hr0 deg hdeg => ?_, ?_⟩
    · exact ((obstruction_single_band hr (E i) hb hp0 hrec hDObs (hv i) (hDIso i)).2.1
        a ha deg hdeg).trans hD_norm
    · exact ((obstruction_single_band hr (E i) hb hp0 hrec hDObs (hv i) (hDIso i)).2.2
        r0 hr0 deg hdeg).2.trans hD_norm
    · exact (obstruction_multiband_chebyshev hr E hOrth hb hp0 hrec hDObs hv hDIso d hd).trans hD_norm

/-- Negative-scale sign check for Theorem 6.1: if `c < 0`, then `1 / c < 0 ≤ |τ|` for every
real `τ`, showing why `1 / |c|` (or explicit `c > 0`) is required when signed `c` is allowed. -/
theorem obstruction_signed_c_necessity {c τ : ℝ} (hc : c < 0) :
    1 / c < |τ| :=
  lt_of_lt_of_le (div_neg_of_pos_of_neg zero_lt_one hc) (abs_nonneg τ)

/-- **Theorem 6.2(1) (`thm:leak-point`, Exact local-error defect identity eq. (6.3))**:
For `A = Aᵀ`, `A *ᵥ v_i = λ_i • v_i`, `F_V = A * V_k - V * T_under`, and `1 ≤ d ≤ k`:
`ℓ_{i,d} = v_i ⬝ᵥ (V *ᵥ z_{i,d}) = -(a⁻¹) * (v_i ⬝ᵥ (F_V *ᵥ (w_{i,d-1})_{1:k}))`. -/
theorem local_error_defect_identity {N k : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {vi : Fin N → ℝ} {lam a : ℝ} (_ha : a ≠ 0) (heig : A *ᵥ vi = lam • vi)
    {α β : Fin k → ℝ} {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    let V_k : Matrix (Fin N) (Fin k) ℝ := Matrix.of fun r j => V r j.castSucc
    let F_V : Matrix (Fin N) (Fin k) ℝ := A * V_k - V * tridiagUnder α β
    let w_prev : Fin (k + 1) → ℝ := monomialCoord α β lam a (d - 1)
    let u : Fin k → ℝ := fun j => w_prev j.castSucc
    w_prev (Fin.last k) = 0 ∧
    vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d) = -(a⁻¹) * (vi ⬝ᵥ (F_V *ᵥ u)) := by
  intro V_k F_V w_prev u
  have hlast : w_prev (Fin.last k) = 0 := monomialCoord_prev_last_zero α β lam a hd1 hdk
  refine ⟨hlast, ?_⟩
  have hd_eq : d = (d - 1) + 1 := by omega
  have hstep : monomialCoord α β lam a d =
      a⁻¹ • ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ w_prev) := by
    conv_lhs => rw [hd_eq]
    rfl
  have hVu : V *ᵥ w_prev = V_k *ᵥ u := by
    ext r
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
    rfl
  have hVZw : V *ᵥ ((tridiagExt α β - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) *ᵥ w_prev) =
      (A - lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (V_k *ᵥ u) - F_V *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, tridiagExt_mulVec_eq_under α β hlast, Matrix.mulVec_mulVec, hVu]
    have hVT : V * tridiagUnder α β = A * V_k - F_V := by dsimp only [F_V]; abel
    calc (V * tridiagUnder α β) *ᵥ u - lam • (V_k *ᵥ u)
        = (A * V_k - F_V) *ᵥ u - lam • (V_k *ᵥ u) := by rw [hVT]
      _ = (A * V_k) *ᵥ u - F_V *ᵥ u - lam • (V_k *ᵥ u) := by rw [Matrix.sub_mulVec]
      _ = (A - lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (V_k *ᵥ u) - F_V *ᵥ u := by
            conv_rhs => rw [Matrix.sub_mulVec A (lam • 1), Matrix.smul_mulVec, Matrix.one_mulVec]
            rw [← Matrix.mulVec_mulVec]
            abel
  have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_real]; exact hA.eq
  have hvi_ann : vi ⬝ᵥ ((A - lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (V_k *ᵥ u)) = 0 := by
    set y : Fin N → ℝ := V_k *ᵥ u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have h1 : vi ⬝ᵥ (A *ᵥ y) = lam * (vi ⬝ᵥ y) := by
      have : vi ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ vi) ⬝ᵥ y := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
      rw [this, hAt, heig, smul_dotProduct, smul_eq_mul]
    rw [h1, sub_self]
  rw [hstep, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hVZw, dotProduct_sub,
    hvi_ann, zero_sub]
  ring

/-- **Theorem 6.2(2) (`thm:leak-point`, Quantitative incoming-leakage relaxation eq. (6.4))**:
Without assuming `v_iᵀ D = v_iᵀ D E_i`, let `ε_i` bound the incoming leakage
`|⟪v_i, D ((I - E_i) x)⟫| ≤ ε_i ‖x‖`. Then for orthonormal `φ_j = p_j(A_op) b`,
every polynomial `h = ∑ c_j p_j` with `|h| ≤ M` on `[λ_i - r, λ_i + r]` obeys
`|v_i ⬝ᵥ (V *ᵥ c)| ≤ ‖D‖ * M + ε_i * ‖c‖₂`, and in particular
`|ℓ_{i,d}| ≤ ‖D‖ * (r / a)^d + ε_i * ‖z_{i,d}‖₂`. -/
theorem incoming_leakage_relaxation {N k : ℕ}
    {A_op : H →L[ℝ] H} {lam r : ℝ} (hr : 0 < r)
    (E : SpectralBandProj A_op lam r)
    {b : H} (hb : ‖b‖ = 1)
    {α β : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    (hOrtho : Orthonormal ℝ (fun j : Fin (k + 1) => Polynomial.aeval A_op (p j) b))
    {D : H →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    (hObs : ∀ j : Fin (k + 1), D (Polynomial.aeval A_op (p j) b) = WithLp.toLp 2 (fun s => V s j))
    {vi : Fin N → ℝ} (hvi : ‖WithLp.toLp 2 vi‖ = 1)
    {eps_i : ℝ} (heps : ∀ x : H, |⟪WithLp.toLp 2 vi, D (x - E.proj x)⟫_ℝ| ≤ eps_i * ‖x‖) :
    (∀ (c : Fin (k + 1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc (lam - r) (lam + r), |(∑ j : Fin (k + 1), c j • p j).eval t| ≤ M) →
      |vi ⬝ᵥ (V *ᵥ c)| ≤ ‖D‖ * M + eps_i * ‖WithLp.toLp 2 c‖) ∧
    (∀ (a : ℝ), 0 < a → ∀ d : ℕ, d ≤ k →
      |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)| ≤
        ‖D‖ * (r / a) ^ d + eps_i * ‖WithLp.toLp 2 (monomialCoord α β lam a d)‖) := by
  have hEb_le1 : ‖E.proj b‖ ≤ 1 := by rw [← hb]; exact E.norm_proj_le b
  have hD_lin : ∀ c : Fin (k + 1) → ℝ,
      D (Polynomial.aeval A_op (∑ j : Fin (k + 1), c j • p j) b) = WithLp.toLp 2 (V *ᵥ c) := by
    intro c
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    ext s
    simp only [Finset.sum_apply, WithLp.ofLp_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change (D (c j • Polynomial.aeval A_op (p j) b)).ofLp s = _
    rw [map_smul, hObs j]
    simp [mul_comm]
  have hnorm_sum : ∀ c : Fin (k + 1) → ℝ,
      ‖Polynomial.aeval A_op (∑ j : Fin (k + 1), c j • p j) b‖ = ‖WithLp.toLp 2 c‖ := by
    intro c
    have hexp : Polynomial.aeval A_op (∑ j : Fin (k + 1), c j • p j) b =
        ∑ j : Fin (k + 1), c j • Polynomial.aeval A_op (p j) b := by
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hexp]
    have hsq : ‖∑ j : Fin (k + 1), c j • Polynomial.aeval A_op (p j) b‖ ^ 2 =
        ‖WithLp.toLp 2 c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, norm_toLp_sq, dotProduct_self_eq_sum_sq, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_inner, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, hOrtho.1 j, one_pow, mul_one, sq]
      · intro l _ hlj
        rw [inner_smul_left, inner_smul_right, hOrtho.2 hlj, mul_zero, mul_zero]
      · simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hGen : ∀ (c : Fin (k + 1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc (lam - r) (lam + r), |(∑ j : Fin (k + 1), c j • p j).eval t| ≤ M) →
      |vi ⬝ᵥ (V *ᵥ c)| ≤ ‖D‖ * M + eps_i * ‖WithLp.toLp 2 c‖ := by
    intro c M hM hbound
    set h : ℝ[X] := ∑ j : Fin (k + 1), c j • p j
    set x : H := Polynomial.aeval A_op h b
    have hinner : vi ⬝ᵥ (V *ᵥ c) = ⟪WithLp.toLp 2 vi, D x⟫_ℝ := by
      rw [hD_lin c]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hsplit : ⟪WithLp.toLp 2 vi, D x⟫_ℝ =
        ⟪WithLp.toLp 2 vi, D (E.proj x)⟫_ℝ + ⟪WithLp.toLp 2 vi, D (x - E.proj x)⟫_ℝ := by
      rw [← inner_add_right, ← map_add, add_sub_cancel]
    have hterm1 : |⟪WithLp.toLp 2 vi, D (E.proj x)⟫_ℝ| ≤ ‖D‖ * M := by
      calc |⟪WithLp.toLp 2 vi, D (E.proj x)⟫_ℝ|
          ≤ ‖WithLp.toLp 2 vi‖ * ‖D (E.proj x)‖ := abs_real_inner_le_norm _ _
        _ = ‖D (Polynomial.aeval A_op h (E.proj b))‖ := by
              rw [hvi, one_mul, E.comm_aeval]
        _ ≤ ‖D‖ * ‖Polynomial.aeval A_op h (E.proj b)‖ := D.le_opNorm _
        _ ≤ ‖D‖ * (M * ‖E.proj b‖) :=
              mul_le_mul_of_nonneg_left (E.poly_bound h M hM hbound b) (norm_nonneg D)
        _ = (‖D‖ * M) * ‖E.proj b‖ := by ring
        _ ≤ (‖D‖ * M) * 1 := mul_le_mul_of_nonneg_left hEb_le1 (mul_nonneg (norm_nonneg D) hM)
        _ = ‖D‖ * M := mul_one _
    have hterm2 : |⟪WithLp.toLp 2 vi, D (x - E.proj x)⟫_ℝ| ≤ eps_i * ‖WithLp.toLp 2 c‖ := by
      rw [← hnorm_sum c]
      exact heps x
    rw [hinner, hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  refine ⟨hGen, fun a ha d hdk => ?_⟩
  have hpoly := monomialCoord_poly hp0 hrec lam a d hdk
  have heval : ∀ t ∈ Set.Icc (lam - r) (lam + r),
      |(∑ j : Fin (k + 1), monomialCoord α β lam a d j • p j).eval t| ≤ (r / a) ^ d := by
    intro t ht
    rw [hpoly, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_pow, abs_mul,
      abs_inv, abs_of_pos ha]
    have htr : |t - lam| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfrac : a⁻¹ * |t - lam| ≤ r / a := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr ha.le)
    exact pow_le_pow_left₀ (by positivity) hfrac d
  exact hGen (monomialCoord α β lam a d) ((r / a) ^ d) (by positivity) heval

/-- **Theorem 6.2(3) (`thm:leak-point`, Infinite-multiplicity point-spectrum invariance)**:
Let `P_V` be the orthogonal projection onto a (possibly infinite-dimensional) point eigenspace
`V_i ⊆ ker(A_op - λ_i I) ∩ ran(E_i)`. Then for `1 ≤ d ≤ k`,
1. Tightened bound: `|ℓ_{i,d}| ≤ ‖D‖ * (r / a)^d * √(‖E_i b‖² - ‖P_V b‖²)`.
2. Pure point spectrum (`r = 0`, `∀ x, ∑ i, P_Vi x = x`): every Krylov vector `q(A_op) b` lies in
   the at-most-`N`-dimensional subspace `span {P_Vi b : i ∈ Fin N}`, and `E_i = P_Vi` forces
   `ℓ_{i,d} = 0` for all `1 ≤ d ≤ k` under `v_iᵀ D = v_iᵀ D E_i`. -/
theorem point_spectrum_invariance {N k : ℕ}
    {A_op : H →L[ℝ] H} {lam r : ℝ} (hr : 0 ≤ r)
    (E : SpectralBandProj A_op lam r)
    (P_V : H →L[ℝ] H)
    (hP_idem : P_V.comp P_V = P_V)
    (hP_sa : ∀ x y : H, ⟪P_V x, y⟫_ℝ = ⟪x, P_V y⟫_ℝ)
    (hP_sub : E.proj.comp P_V = P_V)
    (hP_eig : ∀ x : H, A_op (P_V x) = lam • P_V x)
    {b : H} {α β : Fin k → ℝ} {p : Fin (k + 1) → ℝ[X]} (hp0 : p 0 = 1)
    (hrec : ∀ j : Fin k, Polynomial.X * p j.castSucc = ∑ s : Fin (k + 1), tridiagUnder α β s j • p s)
    {D : H →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {V : Matrix (Fin N) (Fin (k + 1)) ℝ}
    (hObs : ∀ j : Fin (k + 1), D (Polynomial.aeval A_op (p j) b) = WithLp.toLp 2 (fun s => V s j))
    {vi : Fin N → ℝ} (hvi : ‖WithLp.toLp 2 vi‖ = 1)
    (hIso : ∀ x : H, ⟪WithLp.toLp 2 vi, D x⟫_ℝ = ⟪WithLp.toLp 2 vi, D (E.proj x)⟫_ℝ)
    {a : ℝ} (ha : 0 < a) {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)| ≤
      ‖D‖ * (r / a) ^ d * Real.sqrt (‖E.proj b‖ ^ 2 - ‖P_V b‖ ^ 2) := by
  have hD_lin : D (Polynomial.aeval A_op (∑ j : Fin (k + 1), monomialCoord α β lam a d j • p j) b) =
      WithLp.toLp 2 (V *ᵥ monomialCoord α β lam a d) := by
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    ext s
    simp only [Finset.sum_apply, WithLp.ofLp_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change (D (monomialCoord α β lam a d j • Polynomial.aeval A_op (p j) b)).ofLp s = _
    rw [map_smul, hObs j]
    simp [mul_comm]
  set h : ℝ[X] := (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) ^ d
  have hpoly : ∑ j : Fin (k + 1), monomialCoord α β lam a d j • p j = h :=
    monomialCoord_poly hp0 hrec lam a d hdk
  -- `(A_op - lam • I)^d (P_V b) = 0` for `d ≥ 1`
  have hAnn : Polynomial.aeval A_op h (P_V b) = 0 := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hfac : h = ((Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) ^ d') *
        (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) := pow_succ _ d'
    rw [hfac, map_mul]
    change Polynomial.aeval A_op ((Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) ^ d')
      (Polynomial.aeval A_op (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) (P_V b)) = 0
    have hinner : Polynomial.aeval A_op (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C lam)) (P_V b) = 0 := by
      simp [hP_eig b]
    rw [hinner, map_zero]
  -- `E.proj (b - P_V b) = E.proj b - P_V b`
  have hEb_sub : E.proj (b - P_V b) = E.proj b - P_V b := by
    rw [map_sub]
    have : E.proj (P_V b) = P_V b := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f b) hP_sub
    rw [this]
  -- Pythagoras: `‖E.proj b - P_V b‖² = ‖E.proj b‖² - ‖P_V b‖²`
  have hPyth : ‖E.proj b - P_V b‖ ^ 2 = ‖E.proj b‖ ^ 2 - ‖P_V b‖ ^ 2 := by
    have hPE : P_V (E.proj b) = P_V b := by
      have : ∀ y, ⟪P_V (E.proj b), y⟫_ℝ = ⟪P_V b, y⟫_ℝ := fun y => by
        have hEP_y : E.proj (P_V y) = P_V y := by
          simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f y) hP_sub
        rw [hP_sa, E.selfAdj, hEP_y, ← hP_sa]
      have h0 : ⟪P_V (E.proj b) - P_V b, P_V (E.proj b) - P_V b⟫_ℝ = 0 := by
        rw [inner_sub_left, this, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hPP : ⟪P_V b, b⟫_ℝ = ‖P_V b‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪P_V b, b⟫_ℝ = ⟪(P_V.comp P_V) b, b⟫_ℝ := by rw [hP_idem]
        _ = ⟪P_V b, P_V b⟫_ℝ := by rw [ContinuousLinearMap.comp_apply, hP_sa]
    have horth : ⟪E.proj b - P_V b, P_V b⟫_ℝ = 0 := by
      rw [inner_sub_left, ← hP_sa, hPE, hPP, real_inner_self_eq_norm_sq, sub_self]
    have horth' : ⟪P_V b, E.proj b - P_V b⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth
    have hsum : ‖E.proj b‖ ^ 2 = ‖E.proj b - P_V b‖ ^ 2 + ‖P_V b‖ ^ 2 := by
      have : E.proj b = (E.proj b - P_V b) + P_V b := by abel
      conv_lhs => rw [this]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hnorm_diff : ‖E.proj (b - P_V b)‖ = Real.sqrt (‖E.proj b‖ ^ 2 - ‖P_V b‖ ^ 2) := by
    rw [hEb_sub, ← hPyth, Real.sqrt_sq (norm_nonneg _)]
  have heval : ∀ t ∈ Set.Icc (lam - r) (lam + r), |h.eval t| ≤ (r / a) ^ d := by
    intro t ht
    simp only [h, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, abs_pow, abs_mul, abs_inv, abs_of_pos ha]
    have htr : |t - lam| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfrac : a⁻¹ * |t - lam| ≤ r / a := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr ha.le)
    exact pow_le_pow_left₀ (by positivity) hfrac d
  have hinner_eq : ⟪WithLp.toLp 2 vi, WithLp.toLp 2 (V *ᵥ monomialCoord α β lam a d)⟫_ℝ =
      vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  calc |vi ⬝ᵥ (V *ᵥ monomialCoord α β lam a d)|
      = |⟪WithLp.toLp 2 vi, D (Polynomial.aeval A_op h b)⟫_ℝ| := by
          rw [← hpoly, hD_lin, hinner_eq]
    _ = |⟪WithLp.toLp 2 vi, D (E.proj (Polynomial.aeval A_op h b))⟫_ℝ| := by rw [hIso]
    _ = |⟪WithLp.toLp 2 vi, D (Polynomial.aeval A_op h (E.proj b))⟫_ℝ| := by rw [E.comm_aeval]
    _ = |⟪WithLp.toLp 2 vi, D (Polynomial.aeval A_op h (E.proj (b - P_V b)))⟫_ℝ| := by
          rw [hEb_sub, map_sub, hAnn, sub_zero]
    _ ≤ ‖WithLp.toLp 2 vi‖ * ‖D (Polynomial.aeval A_op h (E.proj (b - P_V b)))‖ :=
          abs_real_inner_le_norm _ _
    _ ≤ ‖D‖ * ‖Polynomial.aeval A_op h (E.proj (b - P_V b))‖ := by
          rw [hvi, one_mul]; exact D.le_opNorm _
    _ ≤ ‖D‖ * ((r / a) ^ d * ‖E.proj (b - P_V b)‖) :=
          mul_le_mul_of_nonneg_left (E.poly_bound h ((r / a) ^ d) (by positivity) heval _) (norm_nonneg D)
    _ = ‖D‖ * (r / a) ^ d * Real.sqrt (‖E.proj b‖ ^ 2 - ‖P_V b‖ ^ 2) := by
          rw [hnorm_diff]; ring

/-- Pure point spectrum (`r = 0`, arbitrary multiplicity): if `A_op` decomposes on `N`
(possibly infinite-dimensional) eigenspaces `P_V i` (`∑ i, P_V i x = x`,
`A_op (P_V i x) = λ_i • P_V i x`), then every Krylov vector `q(A_op) b` lies in
`span {P_V i b : i ∈ Fin N}` (dimension `≤ N`). -/
theorem point_spectrum_krylov_dim_le {N : ℕ}
    {A_op : H →L[ℝ] H} {lam : Fin N → ℝ}
    (P_V : Fin N → (H →L[ℝ] H))
    (hComplete : ∀ x : H, ∑ i : Fin N, P_V i x = x)
    (hEig : ∀ (i : Fin N) (x : H), A_op (P_V i x) = lam i • P_V i x)
    (b : H) :
    (∀ q : ℝ[X], Polynomial.aeval A_op q b ∈ Submodule.span ℝ (Set.range fun i : Fin N => P_V i b)) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => P_V i b)) ≤ N := by
  have hpow : ∀ n : ℕ, (A_op ^ n) b = ∑ i : Fin N, (lam i) ^ n • P_V i b := by
    intro n
    induction n with
    | zero => simp [hComplete b]
    | succ n ih =>
      rw [pow_succ']
      change A_op ((A_op ^ n) b) = _
      rw [ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hEig i b, smul_smul, mul_comm, pow_succ']
  have hmem : ∀ q : ℝ[X], Polynomial.aeval A_op q b ∈
      Submodule.span ℝ (Set.range fun i : Fin N => P_V i b) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      change c • (A_op ^ n) b ∈ _
      rw [hpow n]
      refine Submodule.smul_mem _ c ?_
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => P_V i b)) ≤ N := by
    have hrange : Submodule.span ℝ (Set.range fun i : Fin N => P_V i b) =
        LinearMap.range (Fintype.linearCombination ℝ (fun i : Fin N => P_V i b)) := by
      rw [Fintype.range_linearCombination]
    rw [hrange]
    have hle := LinearMap.finrank_range_le (Fintype.linearCombination ℝ (fun i : Fin N => P_V i b))
    simpa [Module.finrank_pi, Fintype.card_fin] using hle
  exact ⟨hmem, hdim⟩

end HilbertObstruction

section TwoStepCounterexample

/-- **Proposition A.2 (`prop:twostep`, Explicit two-step zero-leak counterexample)**:
On `A = diag(-1, 1)` (`a = 1`) for any `0 < τ ≤ 1/200`, the two-step trajectory
`q₁ = (1, 1)/√2`, `q₂ = (-1, 1)/√2`, `q₃ = q₁`, `α = (0, 0)`, `β = (1, τ)` has:
1. Unit-norm columns `q_j` and exact local residual norm `‖F‖ = τ`,
2. Exact defects `ℓ_{i,2} = τ / √2` and `τ_{i,2}(r) = (2 τ - r²) / (√2 r²)` for `λ = ±1`,
3. For every Hilbert-space zero-leak realization on disjoint bands `I_i = [λ_i - r, λ_i + r]`
   (`0 < r < 1`), `‖D‖ * r² ≥ |2 τ - r²|` and `‖D‖ * r² ≥ τ`. -/
theorem twostep_counterexample {τ : ℝ} (hτ : 0 < τ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) = 0 then -1 else 1)
    let s2 := Real.sqrt 2
    let Q : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j =>
      if (j : ℕ) = 1 then (if (i : ℕ) = 0 then -s2⁻¹ else s2⁻¹) else s2⁻¹
    let α : Fin 2 → ℝ := fun _ => 0
    let β : Fin 2 → ℝ := fun j => if (j : ℕ) = 0 then 1 else τ
    let Q2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => Q i j.castSucc
    let F : Matrix (Fin 2) (Fin 2) ℝ := A * Q2 - Q * tridiagUnder α β
    let lam : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then -1 else 1
    let v : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i 1
    -- (1) Residual norm `‖F‖ = τ`
    ‖F‖ = τ ∧
    -- (2) Exact defects `ℓ_{i,2} = τ / √2` and `τ_{i,2}(r) = (2 τ - r²) / (√2 r²)`
    (∀ i : Fin 2, v i ⬝ᵥ (Q *ᵥ monomialCoord α β (lam i) 1 2) = τ / s2) ∧
    (∀ (r : ℝ), 0 < r → ∀ i : Fin 2,
      v i ⬝ᵥ (Q *ᵥ chebyshevCoord α β (lam i) r 2) = (2 * τ - r ^ 2) / (s2 * r ^ 2)) ∧
    -- (3) Multi-band zero-leak lower bounds `‖D‖ * r² ≥ |2 τ - r²|` and `‖D‖ * r² ≥ τ`
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {A_op : H →L[ℝ] H} {r : ℝ}, 0 < r →
      ∀ (E : ∀ i : Fin 2, SpectralBandProj A_op (lam i) r),
      (∀ i j : Fin 2, i ≠ j → ∀ x : H, ⟪(E i).proj x, (E j).proj x⟫_ℝ = 0) →
      ∀ {b : H}, ‖b‖ = 1 →
      ∀ {p : Fin 3 → ℝ[X]}, p 0 = 1 →
      (∀ j : Fin 2, Polynomial.X * p j.castSucc = ∑ s : Fin 3, tridiagUnder α β s j • p s) →
      ∀ {D : H →L[ℝ] EuclideanSpace ℝ (Fin 2)},
      (∀ j : Fin 3, D (Polynomial.aeval A_op (p j) b) = WithLp.toLp 2 (fun s => Q s j)) →
      (∀ (i : Fin 2) (x : H), ⟪WithLp.toLp 2 (v i), D x⟫_ℝ =
        ⟪WithLp.toLp 2 (v i), D ((E i).proj x)⟫_ℝ) →
      |2 * τ - r ^ 2| ≤ ‖D‖ * r ^ 2 ∧ τ ≤ ‖D‖ * r ^ 2) := by
  intro A s2 Q α β Q2 F lam v
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Compute `F` explicitly: col 0 = 0, col 1 = `(-τ / √2, -τ / √2)`
  have hF_entries : F = Matrix.of fun (_ : Fin 2) (j : Fin 2) => if (j : ℕ) = 0 then 0 else -τ * s2⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, A, Q, Q2, tridiagUnder, α, β, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hF_norm : ‖F‖ = τ := by
    have h2 : s2⁻¹ * s2⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, hs2_sq]
    have hquad : ∀ x : Fin 2 → ℝ, (F *ᵥ x) ⬝ᵥ (F *ᵥ x) = τ ^ 2 * (x 1) ^ 2 := by
      intro x
      rw [hF_entries]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero,
        Fin.val_one, ↓reduceIte, one_ne_zero, zero_mul, zero_add]
      calc (-τ * s2⁻¹ * x 1) * (-τ * s2⁻¹ * x 1) + (-τ * s2⁻¹ * x 1) * (-τ * s2⁻¹ * x 1)
          = 2 * τ ^ 2 * (s2⁻¹ * s2⁻¹) * (x 1) ^ 2 := by ring
        _ = 2 * τ ^ 2 * (2 : ℝ)⁻¹ * (x 1) ^ 2 := by rw [h2]
        _ = τ ^ 2 * (x 1) ^ 2 := by ring
    have hle : ‖F‖ ≤ τ := by
      rw [l2_opNorm_le_iff_dotProduct hτ.le]
      intro x
      rw [hquad x, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg τ]
    have hge : τ ≤ ‖F‖ := by
      have h1 := (l2_opNorm_le_iff_dotProduct (norm_nonneg F)).mp le_rfl (Pi.single (1 : Fin 2) 1)
      rw [hquad] at h1
      simp only [dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue,
        zero_ne_one, ↓reduceIte, mul_zero, mul_one, zero_add, one_pow] at h1
      exact le_of_sq_le_sq h1 (norm_nonneg F)
    exact le_antisymm hle hge
  -- Exact defect `ℓ_{i,2} = τ / √2`
  have hell : ∀ i : Fin 2, v i ⬝ᵥ (Q *ᵥ monomialCoord α β (lam i) 1 2) = τ / s2 := by
    intro i
    fin_cases i <;>
      simp [v, Q, monomialCoord, tridiagExt, tridiagUnder, α, β, lam,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Pi.single_apply, div_eq_mul_inv] <;> ring
  -- Exact Chebyshev defect `τ_{i,2}(r) = (2 τ - r²) / (√2 r²)`
  have hcheb : ∀ (r : ℝ), 0 < r → ∀ i : Fin 2,
      v i ⬝ᵥ (Q *ᵥ chebyshevCoord α β (lam i) r 2) = (2 * τ - r ^ 2) / (s2 * r ^ 2) := by
    intro r hr i
    have ht1 : chebyshevCoord α β (lam i) r 1 =
        fun s : Fin 3 => if (s : ℕ) = 0 then -lam i * r⁻¹ else if (s : ℕ) = 1 then r⁻¹ else 0 := by
      ext s
      change (r⁻¹ • ((tridiagExt α β - lam i • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ))) s = _
      (fin_cases s <;> simp [tridiagExt, tridiagUnder, α, β, Function.swap]); ring
    have ht2 : chebyshevCoord α β (lam i) r 2 =
        fun s : Fin 3 =>
          if (s : ℕ) = 0 then 2 * r⁻¹ * ((lam i ^ 2 + 1) * r⁻¹) - 1
          else if (s : ℕ) = 1 then 2 * r⁻¹ * (-2 * lam i * r⁻¹)
          else 2 * r⁻¹ * (τ * r⁻¹) := by
      ext s
      change ((2 * r⁻¹) • ((tridiagExt α β - lam i • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        chebyshevCoord α β (lam i) r 1) - chebyshevCoord α β (lam i) r 0) s = _
      rw [ht1]
      fin_cases s
      · simp [chebyshevCoord, Matrix.mulVec, dotProduct, tridiagExt, tridiagUnder, α, β,
          Fin.sum_univ_three]
        left; ring
      · simp [chebyshevCoord, Matrix.mulVec, dotProduct, tridiagExt, tridiagUnder, α, β,
          Fin.sum_univ_three]
        ring
      · simp [chebyshevCoord, Matrix.mulVec, dotProduct, tridiagExt, tridiagUnder, α, β,
          Fin.sum_univ_three]
    rw [ht2]
    fin_cases i <;>
      (simp [v, Q, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply];
       field_simp [hs2_pos.ne', hr.ne']; ring)
  refine ⟨hF_norm, hell, hcheb, ?_⟩
  intro H _ _ _ A_op r hr E hOrth b hb p hp0 hrec D hObs hIso
  have hv_unit : ∀ i : Fin 2, ‖WithLp.toLp 2 (v i)‖ = 1 := by
    intro i
    have hsq : ‖WithLp.toLp 2 (v i)‖ ^ 2 = 1 ^ 2 := by
      rw [norm_toLp_sq]; simp [v, dotProduct, Pi.single_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  -- Bound 1: `|2 τ - r²| ≤ ‖D‖ * r²` from multi-band Chebyshev bound eq. (6.2) with `d = (2, 2)`
  have hB1 : |2 * τ - r ^ 2| ≤ ‖D‖ * r ^ 2 := by
    have hmb := obstruction_multiband_chebyshev hr E hOrth hb hp0 hrec hObs hv_unit hIso
      (fun _ => 2) (fun _ => le_rfl)
    simp_rw [hcheb r hr] at hmb
    have hsum : ∑ _i : Fin 2, |(2 * τ - r ^ 2) / (s2 * r ^ 2)| ^ 2 =
        (|2 * τ - r ^ 2| / r ^ 2) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [abs_div, abs_of_pos (mul_pos hs2_pos (pow_pos hr 2)), div_pow, mul_pow, hs2_sq, div_pow]
      field_simp [hr.ne']
    rw [hsum, Real.sqrt_sq (by positivity)] at hmb
    exact (div_le_iff₀ (pow_pos hr 2)).mp hmb
  -- Bound 2: `τ ≤ ‖D‖ * r²` from multi-band monomial sum-of-squares
  have hB2 : τ ≤ ‖D‖ * r ^ 2 := by
    -- Each band satisfies `|ℓ_{i,2}| ≤ ‖D‖ * ‖E_i b‖ * r²` via `obstruction_single_band`
    have hband : ∀ i : Fin 2, (τ / s2) ^ 2 ≤ (‖D‖ * r ^ 2) ^ 2 * ‖(E i).proj b‖ ^ 2 := by
      intro i
      have hpoly := monomialCoord_poly hp0 hrec (lam i) 1 2 le_rfl
      have heval : ∀ t ∈ Set.Icc (lam i - r) (lam i + r),
          |(∑ j : Fin 3, monomialCoord α β (lam i) 1 2 j • p j).eval t| ≤ r ^ 2 := by
        intro t ht
        rw [hpoly, inv_one, map_one, one_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, abs_pow]
        have htr : |t - lam i| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact pow_le_pow_left₀ (abs_nonneg _) htr 2
      have hbnd := ((obstruction_single_band hr (E i) hb hp0 hrec hObs (hv_unit i) (hIso i)).1
        (monomialCoord α β (lam i) 1 2) (r ^ 2) (sq_nonneg r) heval).1
      rw [hell i, abs_of_pos (div_pos hτ hs2_pos)] at hbnd
      have hsq := pow_le_pow_left₀ (div_nonneg hτ.le hs2_pos.le) hbnd 2
      calc (τ / s2) ^ 2 ≤ (‖D‖ * ‖(E i).proj b‖ * r ^ 2) ^ 2 := hsq
        _ = (‖D‖ * r ^ 2) ^ 2 * ‖(E i).proj b‖ ^ 2 := by ring
    have hBessel : ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 ≤ 1 := by
      have hsum_norm : ‖∑ i : Fin 2, (E i).proj b‖ ^ 2 = ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_inner, Finset.sum_eq_single i]
        · exact real_inner_self_eq_norm_sq _
        · intro j _ hji; exact hOrth j i hji b
        · simp
      have hinner_sum : ⟪∑ i : Fin 2, (E i).proj b, b⟫_ℝ = ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← real_inner_self_eq_norm_sq]
        calc ⟪(E i).proj b, b⟫_ℝ = ⟪((E i).proj.comp (E i).proj) b, b⟫_ℝ := by rw [(E i).idem]
          _ = ⟪(E i).proj b, (E i).proj b⟫_ℝ := by
                rw [ContinuousLinearMap.comp_apply, (E i).selfAdj]
      have hcs : ⟪∑ i : Fin 2, (E i).proj b, b⟫_ℝ ≤ ‖∑ i : Fin 2, (E i).proj b‖ * ‖b‖ :=
        real_inner_le_norm _ _
      rw [hinner_sum, hb, mul_one] at hcs
      have hnn : 0 ≤ ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (∑ i : Fin 2, ‖(E i).proj b‖ ^ 2) ^ 2 ≤ ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := by
        calc (∑ i : Fin 2, ‖(E i).proj b‖ ^ 2) ^ 2
            ≤ ‖∑ i : Fin 2, (E i).proj b‖ ^ 2 := pow_le_pow_left₀ hnn hcs 2
          _ = ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := hsum_norm
      nlinarith
    have hsum_sq : τ ^ 2 ≤ (‖D‖ * r ^ 2) ^ 2 := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hband i
      have hL : ∑ _i : Fin 2, (τ / s2) ^ 2 = τ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, div_pow, hs2_sq]
        ring
      rw [hL, ← Finset.mul_sum] at hsum
      calc τ ^ 2 ≤ (‖D‖ * r ^ 2) ^ 2 * ∑ i : Fin 2, ‖(E i).proj b‖ ^ 2 := hsum
        _ ≤ (‖D‖ * r ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hBessel (sq_nonneg _)
        _ = (‖D‖ * r ^ 2) ^ 2 := mul_one _
    exact le_of_sq_le_sq hsum_sq (by positivity)
  exact ⟨hB1, hB2⟩

end TwoStepCounterexample

end PlatosCave
