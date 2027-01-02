module

public import MajorizationBounds.AbstractBlockIteration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ChebyshevLanczos

Formalization of Section 4 of:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).

Contents:
- `lemma_4_1_xi_gamma_identity`: eq. (4.3) identity `(1 + ξ_j)/(1 - ξ_j) = 1 + 2 γ_j`
- `lemma_4_1_chebyshev_optimality`: Lemma 4.1 (`lm:scp`), eqs. (4.1)–(4.3) simultaneous
  minimization over degree `k - 1` real polynomials via Mathlib's Chebyshev extremal theorem
- `krylov_contains_poly_eval`: concrete block Krylov subspace `∑_{j < k} range(A^j Y)`
  contains `P(A) Y` for every real polynomial `P` of degree `< k`
- `theorem_4_2_block_lanczos_angles`: Theorem 4.2 (`thm:bl`), eq. (4.4)
- `theorem_4_2_block_lanczos_ritz`: Theorem 4.2 (`thm:bl`), eq. (4.5)
- `theorem_4_2_dominates_li_zhang_angles` & `theorem_4_2_dominates_li_zhang_ritz`:
  dominance of (4.4)–(4.5) over the scalar-factor Li–Zhang bounds (4.6)–(4.7)
- `shift_and_invert_posDef`, `shift_and_invert_eigenpair_equiv`, `shift_and_invert_krylov_pow`:
  Subsection 4.2 shift-and-invert equivalence for `(L, S)` and `A = M^{-1/2} L̃ M^{-1/2}`
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder Polynomial

namespace MajorizationBounds

section ChebyshevHelpers

/-- Explicit nonnegative hyperbolic cosine inverse `arcosh(x) = log(x + √(x² - 1))` for `x ≥ 1`. -/
noncomputable def arcoshReal (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

lemma arcoshReal_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcoshReal x := by
  unfold arcoshReal
  have h1 : 1 ≤ x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  exact Real.log_nonneg h1

lemma arcoshReal_pos {x : ℝ} (hx : 1 < x) : 0 < arcoshReal x := by
  unfold arcoshReal
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  have h1 : 1 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_pos.mpr hsq]
  exact Real.log_pos h1

lemma cosh_arcoshReal {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcoshReal x) = x := by
  unfold arcoshReal
  set s := Real.sqrt (x ^ 2 - 1)
  have hsq : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 < x + s := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hprod : (x + s) * (x - s) = 1 := by nlinarith
  have hinv : (x + s)⁻¹ = x - s := by
    field_simp [hpos.ne']; linarith
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma arcoshReal_strictMonoOn : StrictMonoOn arcoshReal (Set.Ici 1) := by
  intro x hx y hy hxy
  unfold arcoshReal
  have hpos_x : 0 < x + Real.sqrt (x ^ 2 - 1) := by
    have hx1 : 1 ≤ x := hx
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hlt : x + Real.sqrt (x ^ 2 - 1) < y + Real.sqrt (y ^ 2 - 1) := by
    have hsq : x ^ 2 - 1 ≤ y ^ 2 - 1 := by
      have hx1 : 1 ≤ x := hx
      have hy1 : 1 ≤ y := hy
      nlinarith
    linarith [Real.sqrt_le_sqrt hsq]
  exact Real.log_lt_log hpos_x hlt

lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : 1 ≤ Real.exp (a + b) := Real.one_le_exp (by linarith)
  have h3 : Real.exp (-a) - Real.exp (-b) = (Real.exp b - Real.exp a) / Real.exp (a + b) := by
    rw [Real.exp_neg, Real.exp_neg, Real.exp_add]
    field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']
  have h4 : Real.exp (-a) - Real.exp (-b) ≤ Real.exp b - Real.exp a := by
    rw [h3]
    exact div_le_self (sub_nonneg.mpr h1) h2
  linarith

lemma cosh_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h2 : 1 < Real.exp (a + b) := Real.one_lt_exp_iff.mpr (by linarith)
  have h3 : Real.exp (-a) - Real.exp (-b) = (Real.exp b - Real.exp a) / Real.exp (a + b) := by
    rw [Real.exp_neg, Real.exp_neg, Real.exp_add]
    field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']
  have h4 : Real.exp (-a) - Real.exp (-b) < Real.exp b - Real.exp a := by
    rw [h3]
    exact div_lt_self (sub_pos.mpr h1) h2
  linarith

/-- For every `l : ℕ` and `x ∈ [-1, 1]`, `|T_l(x)| ≤ 1`. -/
lemma abs_eval_T_real_le_one (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |(Polynomial.Chebyshev.T ℝ l).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- For every `l : ℕ` and `x ≥ 1`, `1 ≤ T_l(x)`. -/
lemma one_le_eval_T_real (l : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (Polynomial.Chebyshev.T ℝ l).eval x := by
  rw [← cosh_arcoshReal hx, Polynomial.Chebyshev.T_real_cosh, ← Real.cosh_zero]
  simpa using cosh_mono_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg l) (arcoshReal_nonneg hx))

/-- For every `l ≥ 1` and `x > 1`, `1 < T_l(x)`. -/
lemma one_lt_eval_T_real {l : ℕ} (hl : 1 ≤ l) {x : ℝ} (hx : 1 < x) :
    1 < (Polynomial.Chebyshev.T ℝ l).eval x := by
  rw [← cosh_arcoshReal (le_of_lt hx), Polynomial.Chebyshev.T_real_cosh]
  have hpos : 0 < (l : ℝ) * arcoshReal x :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (arcoshReal_pos hx)
  rw [← Real.cosh_zero]
  simpa using cosh_strictMono_nonneg le_rfl hpos

/-- For every `l : ℕ`, `T_l` is monotone nondecreasing on `[1, ∞)`. -/
lemma monotoneOn_eval_T_real (l : ℕ) :
    MonotoneOn (fun x : ℝ => (Polynomial.Chebyshev.T ℝ l).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [← cosh_arcoshReal hx, ← cosh_arcoshReal hy,
    Polynomial.Chebyshev.T_real_cosh, Polynomial.Chebyshev.T_real_cosh]
  have ha : 0 ≤ (l : ℝ) * arcoshReal x :=
    mul_nonneg (Nat.cast_nonneg l) (arcoshReal_nonneg hx)
  have har : arcoshReal x ≤ arcoshReal y := arcoshReal_strictMonoOn.monotoneOn hx hy hxy
  simpa using cosh_mono_nonneg ha (mul_le_mul_of_nonneg_left har (Nat.cast_nonneg l))

/-- For every `l ≥ 1`, `T_l` is strictly increasing on `[1, ∞)`. -/
lemma strictMonoOn_eval_T_real {l : ℕ} (hl : 1 ≤ l) :
    StrictMonoOn (fun x : ℝ => (Polynomial.Chebyshev.T ℝ l).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [← cosh_arcoshReal hx, ← cosh_arcoshReal hy,
    Polynomial.Chebyshev.T_real_cosh, Polynomial.Chebyshev.T_real_cosh]
  have ha : 0 ≤ (l : ℝ) * arcoshReal x :=
    mul_nonneg (Nat.cast_nonneg l) (arcoshReal_nonneg hx)
  have har : arcoshReal x < arcoshReal y := arcoshReal_strictMonoOn hx hy hxy
  simpa using cosh_strictMono_nonneg ha (mul_lt_mul_of_pos_left har (Nat.cast_pos.mpr (by omega)))

end ChebyshevHelpers

section Lemma4_1

/-- Affine map sending `[lamLow, lamCut]` onto `[-1, 1]` (eq. (4.2)). -/
noncomputable def chebAffine (lamLow lamCut α : ℝ) : ℝ :=
  (2 * α - lamCut - lamLow) / (lamCut - lamLow)

/-- Gap ratio `ξ(α) = (α - λ_{p+1}) / (α - λ_n)` (eq. (4.3)). -/
noncomputable def xiGap (lamLow lamCut α : ℝ) : ℝ :=
  (α - lamCut) / (α - lamLow)

/-- Gap ratio `γ(α) = (α - λ_{p+1}) / (λ_{p+1} - λ_n)` (eq. (4.3)). -/
noncomputable def gammaGap (lamLow lamCut α : ℝ) : ℝ :=
  (α - lamCut) / (lamCut - lamLow)

/-- Shifted Chebyshev polynomial `f(α) = T_l((2 α - λ_{p+1} - λ_n)/(λ_{p+1} - λ_n))` as an `ℝ[X]`. -/
noncomputable def shiftedChebPoly (l : ℕ) (lamLow lamCut : ℝ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ l).comp
    (Polynomial.C (2 / (lamCut - lamLow)) * Polynomial.X -
      Polynomial.C ((lamCut + lamLow) / (lamCut - lamLow)))

/-- Optimal Chebyshev convergence factor `σ(l, λ_n, λ_{p+1}, α) = [T_l(1 + 2 γ(α))]⁻¹` (eq. (4.3)). -/
noncomputable def chebSigma (l : ℕ) (lamLow lamCut α : ℝ) : ℝ :=
  ((Polynomial.Chebyshev.T ℝ l).eval (1 + 2 * gammaGap lamLow lamCut α))⁻¹

/-- **Lemma 4.1 (Algebraic Identities, eqs. (4.2)–(4.3))**:
For `lamLow < lamCut < α`:
`chebAffine lamLow lamCut α = 1 + 2 * gammaGap lamLow lamCut α = (1 + xiGap lamLow lamCut α)/(1 - xiGap lamLow lamCut α) > 1`. -/
theorem lemma_4_1_xi_gamma_identity {lamLow lamCut α : ℝ}
    (h1 : lamLow < lamCut) (h2 : lamCut < α) :
    chebAffine lamLow lamCut α = 1 + 2 * gammaGap lamLow lamCut α ∧
    1 + 2 * gammaGap lamLow lamCut α =
      (1 + xiGap lamLow lamCut α) / (1 - xiGap lamLow lamCut α) ∧
    1 < 1 + 2 * gammaGap lamLow lamCut α := by
  have hden1 : lamCut - lamLow ≠ 0 := (sub_pos.mpr h1).ne'
  have hden2 : α - lamLow ≠ 0 := (sub_pos.mpr (lt_trans h1 h2)).ne'
  have h1mxi : 1 - xiGap lamLow lamCut α = (lamCut - lamLow) / (α - lamLow) := by
    unfold xiGap; field_simp; ring
  have h1mxi_ne : 1 - xiGap lamLow lamCut α ≠ 0 := by
    rw [h1mxi]; exact div_ne_zero hden1 hden2
  refine ⟨?_, ?_, ?_⟩
  · unfold chebAffine gammaGap; field_simp; ring
  · rw [h1mxi]; unfold gammaGap xiGap; field_simp; ring
  · have hpos : 0 < gammaGap lamLow lamCut α := div_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
    linarith

lemma shiftedChebPoly_eval (l : ℕ) {lamLow lamCut : ℝ} (h1 : lamLow < lamCut) (α : ℝ) :
    (shiftedChebPoly l lamLow lamCut).eval α =
      (Polynomial.Chebyshev.T ℝ l).eval (chebAffine lamLow lamCut α) := by
  unfold shiftedChebPoly chebAffine
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  have hden : lamCut - lamLow ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp; ring

lemma shiftedChebPoly_degree_le (l : ℕ) (lamLow lamCut : ℝ) :
    (shiftedChebPoly l lamLow lamCut).degree ≤ (l : WithBot ℕ) := by
  unfold shiftedChebPoly
  set lin : ℝ[X] := Polynomial.C (2 / (lamCut - lamLow)) * Polynomial.X -
    Polynomial.C ((lamCut + lamLow) / (lamCut - lamLow))
  have hlin_deg : lin.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hT_deg : (Polynomial.Chebyshev.T ℝ l).natDegree ≤ l := by
    have h := Polynomial.Chebyshev.degree_T ℝ l
    have hnat : (Polynomial.Chebyshev.T ℝ l).natDegree = l := by
      have h1 : ((Polynomial.Chebyshev.T ℝ l).natDegree : WithBot ℕ) = (l : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at h; simp at h)]
        exact h
      exact Nat.cast_injective (WithBot.coe_inj.mp h1)
    omega
  have hcomp_nat : ((Polynomial.Chebyshev.T ℝ l).comp lin).natDegree ≤ l := by
    calc ((Polynomial.Chebyshev.T ℝ l).comp lin).natDegree
        ≤ (Polynomial.Chebyshev.T ℝ l).natDegree * lin.natDegree := Polynomial.natDegree_comp_le
      _ ≤ l * 1 := Nat.mul_le_mul hT_deg hlin_deg
      _ = l := mul_one l
  exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hcomp_nat)

lemma abs_shiftedChebPoly_le_one (l : ℕ) {lamLow lamCut x : ℝ}
    (h1 : lamLow < lamCut) (hx : x ∈ Set.Icc lamLow lamCut) :
    |(shiftedChebPoly l lamLow lamCut).eval x| ≤ 1 := by
  rw [shiftedChebPoly_eval l h1 x]
  refine abs_eval_T_real_le_one l ?_
  have hpos : 0 < lamCut - lamLow := sub_pos.mpr h1
  unfold chebAffine
  constructor
  · rw [le_div_iff₀ hpos]; linarith [hx.1]
  · rw [div_le_iff₀ hpos]; linarith [hx.2]

/-- **Lemma 4.1** (`lm:scp`, eqs. (4.1)–(4.3) of Zhou–Argentati–Knyazev–Neymeyr 2023):
For any degree `l : ℕ`, any real polynomial `P : ℝ[X]` of degree `≤ l`, any `φ > 0` bounding
`|P(x)| ≤ φ` on `[lamLow, lamCut]` (`lamLow < lamCut`), and any `α > lamCut` with `P(α) ≠ 0`,
`chebSigma l lamLow lamCut α ≤ φ / |P.eval α|`.
Equality holds at `P = shiftedChebPoly l lamLow lamCut` with `φ = 1`, where
`chebSigma l lamLow lamCut α = [T_l(1 + 2 γ(α))]⁻¹ = [T_l((1 + ξ(α))/(1 - ξ(α)))]⁻¹`. -/
theorem lemma_4_1_chebyshev_optimality (l : ℕ) {lamLow lamCut α : ℝ}
    (h1 : lamLow < lamCut) (h2 : lamCut < α)
    {P : ℝ[X]} (hPdeg : P.degree ≤ (l : WithBot ℕ))
    {φ : ℝ} (hφ : 0 < φ) (hPbnd : ∀ x ∈ Set.Icc lamLow lamCut, |P.eval x| ≤ φ)
    (hPα : P.eval α ≠ 0) :
    chebSigma l lamLow lamCut α ≤ φ / |P.eval α| := by
  -- Pull back `P / φ` to `[-1, 1]` via `t ↦ ((lamCut - lamLow)/2) * t + (lamCut + lamLow)/2`
  let linInv : ℝ[X] := Polynomial.C ((lamCut - lamLow) / 2) * Polynomial.X +
    Polynomial.C ((lamCut + lamLow) / 2)
  let Q : ℝ[X] := Polynomial.C φ⁻¹ * P.comp linInv
  have hQ_deg_of : ∀ R : ℝ[X], R.degree ≤ (l : WithBot ℕ) → (Polynomial.C φ⁻¹ * R.comp linInv).degree ≤ (l : WithBot ℕ) := by
    intro R hRdeg
    have hlin_deg : linInv.natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hRnat : R.natDegree ≤ l := Polynomial.natDegree_le_of_degree_le hRdeg
    have hcomp_nat : (Polynomial.C φ⁻¹ * R.comp linInv).natDegree ≤ l := by
      calc (Polynomial.C φ⁻¹ * R.comp linInv).natDegree
          ≤ (R.comp linInv).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ R.natDegree * linInv.natDegree := Polynomial.natDegree_comp_le
        _ ≤ l * 1 := Nat.mul_le_mul hRnat hlin_deg
        _ = l := mul_one l
    exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hcomp_nat)
  have hQ_deg : Q.degree ≤ (l : WithBot ℕ) := hQ_deg_of P hPdeg
  have hnegQ_deg : (-Q).degree ≤ (l : WithBot ℕ) := by rw [Polynomial.degree_neg]; exact hQ_deg
  have hlinInv_mem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, linInv.eval t ∈ Set.Icc lamLow lamCut := by
    intro t ht
    simp only [linInv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    constructor <;> nlinarith [ht.1, ht.2]
  have hQ_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 1 := by
    intro t ht
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, abs_mul,
      abs_of_pos (inv_pos.mpr hφ)]
    have hle := hPbnd (linInv.eval t) (hlinInv_mem t ht)
    rw [inv_mul_le_iff₀ hφ, mul_one]
    exact hle
  have hnegQ_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(-Q).eval t| ≤ 1 := by
    intro t ht; rw [Polynomial.eval_neg, abs_neg]; exact hQ_bnd t ht
  set x : ℝ := 1 + 2 * gammaGap lamLow lamCut α
  have ⟨haff, _, hx_gt1⟩ := lemma_4_1_xi_gamma_identity h1 h2
  have hlinInv_x : linInv.eval x = α := by
    have hden : lamCut - lamLow ≠ 0 := (sub_pos.mpr h1).ne'
    simp only [linInv, x, gammaGap, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp; ring
  have h1_ext := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := l) (P := Q) (k := 0) (le_of_lt hx_gt1) hQ_deg hQ_bnd
  have h2_ext := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := l) (P := -Q) (k := 0) (le_of_lt hx_gt1) hnegQ_deg hnegQ_bnd
  simp only [Function.iterate_zero, id_eq, Polynomial.eval_neg] at h1_ext h2_ext
  have habs_Q : |Q.eval x| ≤ (Polynomial.Chebyshev.T ℝ l).eval x := abs_le.mpr ⟨by linarith, h1_ext⟩
  have hQx : |Q.eval x| = φ⁻¹ * |P.eval α| := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hlinInv_x,
      abs_mul, abs_of_pos (inv_pos.mpr hφ)]
  rw [hQx] at habs_Q
  have hTpos : 0 < (Polynomial.Chebyshev.T ℝ l).eval x :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx_gt1))
  have hPpos : 0 < |P.eval α| := abs_pos.mpr hPα
  unfold chebSigma
  rw [inv_eq_one_div, div_le_div_iff₀ hTpos hPpos, one_mul]
  have hmul := mul_le_mul_of_nonneg_left habs_Q (le_of_lt hφ)
  have hsimp : φ * (φ⁻¹ * |P.eval α|) = |P.eval α| := by field_simp [hφ.ne']
  rw [hsimp] at hmul
  linarith

lemma chebSigma_pos (l : ℕ) {lamLow lamCut α : ℝ} (h1 : lamLow < lamCut) (h2 : lamCut < α) :
    0 < chebSigma l lamLow lamCut α := by
  have ⟨_, _, hx_gt1⟩ := lemma_4_1_xi_gamma_identity h1 h2
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx_gt1)))

lemma chebSigma_le_one (l : ℕ) {lamLow lamCut α : ℝ} (h1 : lamLow < lamCut) (h2 : lamCut < α) :
    chebSigma l lamLow lamCut α ≤ 1 := by
  have ⟨_, _, hx_gt1⟩ := lemma_4_1_xi_gamma_identity h1 h2
  exact inv_le_one_of_one_le₀ (one_le_eval_T_real l (le_of_lt hx_gt1))

lemma chebSigma_antitone (l : ℕ) {lamLow lamCut α β : ℝ}
    (h1 : lamLow < lamCut) (h2 : lamCut < α) (hαβ : α ≤ β) :
    chebSigma l lamLow lamCut β ≤ chebSigma l lamLow lamCut α := by
  have h2' : lamCut < β := lt_of_lt_of_le h2 hαβ
  have ⟨_, _, hx1⟩ := lemma_4_1_xi_gamma_identity h1 h2
  have ⟨_, _, hx2⟩ := lemma_4_1_xi_gamma_identity h1 h2'
  have hgle : 1 + 2 * gammaGap lamLow lamCut α ≤ 1 + 2 * gammaGap lamLow lamCut β := by
    have hpos : 0 < lamCut - lamLow := sub_pos.mpr h1
    unfold gammaGap
    have : (α - lamCut) / (lamCut - lamLow) ≤ (β - lamCut) / (lamCut - lamLow) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    linarith
  have hTle := monotoneOn_eval_T_real l (le_of_lt hx1) (le_of_lt hx2) hgle
  have hTpos : 0 < (Polynomial.Chebyshev.T ℝ l).eval (1 + 2 * gammaGap lamLow lamCut α) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx1))
  exact inv_anti₀ hTpos hTle

lemma chebSigma_strictAnti {l : ℕ} (hl : 1 ≤ l) {lamLow lamCut α β : ℝ}
    (h1 : lamLow < lamCut) (h2 : lamCut < α) (hαβ : α < β) :
    chebSigma l lamLow lamCut β < chebSigma l lamLow lamCut α := by
  have h2' : lamCut < β := lt_trans h2 hαβ
  have ⟨_, _, hx1⟩ := lemma_4_1_xi_gamma_identity h1 h2
  have ⟨_, _, hx2⟩ := lemma_4_1_xi_gamma_identity h1 h2'
  have hglt : 1 + 2 * gammaGap lamLow lamCut α < 1 + 2 * gammaGap lamLow lamCut β := by
    have hpos : 0 < lamCut - lamLow := sub_pos.mpr h1
    unfold gammaGap
    have : (α - lamCut) / (lamCut - lamLow) < (β - lamCut) / (lamCut - lamLow) :=
      div_lt_div_of_pos_right (by linarith) hpos
    linarith
  have hTlt := strictMonoOn_eval_T_real hl (le_of_lt hx1) (le_of_lt hx2) hglt
  have hTpos : 0 < (Polynomial.Chebyshev.T ℝ l).eval (1 + 2 * gammaGap lamLow lamCut α) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx1))
  exact inv_strictAnti₀ hTpos hTlt

end Lemma4_1

section BlockKrylovAndTheorem4_2

/-- Block Krylov subspace `𝒦_k(A, Y) = span { A^j *ᵥ (Y col c) | j < k, c : Fin p }` inside `ℂ^n`. -/
def blockKrylovSubspace {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin p) ℂ) (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  ⨆ (j : Fin k), Submodule.span ℂ (Set.range fun c : Fin p =>
    WithLp.toLp 2 ((A ^ j.1 * Y) *ᵥ Pi.single c 1))

/-- Evaluating a real polynomial `P : ℝ[X]` of degree `< k` on `A = Q diag(lamR) Qᴴ` maps
every column of `Y` into `blockKrylovSubspace A Y k`. -/
lemma krylov_contains_poly_eval {n p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQL : Qᴴ * Q = 1) (hQR : Q * Qᴴ = 1)
    (lamR : Fin n → ℝ) (Y : Matrix (Fin n) (Fin p) ℂ) (k : ℕ) (hk : 1 ≤ k)
    (P : ℝ[X]) (hPdeg : P.degree ≤ ((k - 1 : ℕ) : WithBot ℕ)) (c : Fin p) :
    let A := Q * Matrix.diagonal (fun q => (lamR q : ℂ)) * Qᴴ
    let PA := Q * Matrix.diagonal (fun q => Complex.ofReal (P.eval (lamR q))) * Qᴴ
    WithLp.toLp 2 ((PA * Y) *ᵥ Pi.single c 1) ∈ blockKrylovSubspace A Y k := by
  intro A PA
  have hApow : ∀ j : ℕ, A ^ j = Q * Matrix.diagonal (fun q => ((lamR q : ℂ) ^ j)) * Qᴴ := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero]
      rw [Matrix.diagonal_one, Matrix.mul_one, hQR]
    | succ j ih =>
      rw [pow_succ, ih]
      calc Q * Matrix.diagonal (fun q => (lamR q : ℂ) ^ j) * Qᴴ *
            (Q * Matrix.diagonal (fun q => (lamR q : ℂ)) * Qᴴ)
          = Q * (Matrix.diagonal (fun q => (lamR q : ℂ) ^ j) *
              Matrix.diagonal (fun q => (lamR q : ℂ))) * Qᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Qᴴ Q, hQL, Matrix.one_mul]
        _ = Q * Matrix.diagonal (fun q => (lamR q : ℂ) ^ (j + 1)) * Qᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              exact congrArg Matrix.diagonal (funext fun q => (pow_succ _ _).symm)
  have hPnat : P.natDegree < k := by
    have h1 := Polynomial.natDegree_le_of_degree_le hPdeg
    omega
  have hPA_sum : PA = ∑ j : Fin k, (P.coeff j.1 : ℂ) • (A ^ j.1) := by
    have hdiag_sum : Matrix.diagonal (fun q : Fin n => Complex.ofReal (P.eval (lamR q))) =
        ∑ j : Fin k, (P.coeff j.1 : ℂ) • Matrix.diagonal (fun q : Fin n => (lamR q : ℂ) ^ j.1) := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        rw [Polynomial.eval_eq_sum_range' hPnat]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range]
      · simp [Matrix.diagonal_apply_ne _ hab]
    calc PA = Q * (∑ j : Fin k, (P.coeff j.1 : ℂ) • Matrix.diagonal (fun q => (lamR q : ℂ) ^ j.1)) * Qᴴ := by
            rw [← hdiag_sum]
      _ = ∑ j : Fin k, (P.coeff j.1 : ℂ) • (Q * Matrix.diagonal (fun q => (lamR q : ℂ) ^ j.1) * Qᴴ) := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ j : Fin k, (P.coeff j.1 : ℂ) • (A ^ j.1) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hApow j.1]
  have hvec_eq : WithLp.toLp 2 ((PA * Y) *ᵥ Pi.single c 1) =
      ∑ j : Fin k, (P.coeff j.1 : ℂ) • WithLp.toLp 2 ((A ^ j.1 * Y) *ᵥ Pi.single c 1) := by
    ext r
    simp only [hPA_sum, Matrix.sum_mul, Matrix.sum_mulVec, Finset.sum_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_mul, Matrix.smul_mulVec]
  rw [hvec_eq]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem j ?_
  exact Submodule.subset_span ⟨c, rfl⟩

/-- **Theorem 4.2 (Part 1 — Block Lanczos Multi-Angle Majorization, eq. (4.4))**
(`thm:bl` of Zhou–Argentati–Knyazev–Neymeyr 2023):
Given `H : HermitianFilter n p` with `hpnp : p ≤ n - p`, `hlow : H.lamMin < H.lamR ⟨p, H.hpn⟩`
(so the unwanted spectrum interval `[λ_n, λ_{p+1}]` has positive width), `k ≥ 1`, an orthonormal
basis `K ∈ ℂ^{n × m}` (`p ≤ m ≤ n`) of a subspace `𝒦` containing `P(A) Y` for the shifted
Chebyshev polynomial `P = shiftedChebPoly (k - 1) λ_n λ_{p+1}`, and any strictly increasing
`τ : Fin t → Fin p`:
`tanΘ(𝒳_τ, 𝒦) ≺_w [σ_{τ(t-1)}, ..., σ_{τ 0}] · tanΘ(𝒳_τ, 𝒴_τ) ≤ [σ_{τ(t-1)}, ..., σ_{τ 0}] · tanΘ_t(𝒳, 𝒴)`. -/
theorem theorem_4_2_block_lanczos_angles {n p t m : ℕ} (H : HermitianFilter n p)
    (hpnp : p ≤ n - p) (hlow : H.lamMin < H.lamR ⟨p, H.hpn⟩)
    (k : ℕ) (_hk : 1 ≤ k)
    {τ : Fin t → Fin p} (hτ : StrictMono τ)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : H.toNormal.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    {Utau : Matrix (Fin n) (Fin t) ℂ} (hUtau : Utauᴴ * Utau = 1)
    {G1 G1i : Matrix (Fin t) (Fin t) ℂ} (hU1 : Utau = (Y * colSelect τ) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1)
    {K : Matrix (Fin n) (Fin m) ℂ} (hK : Kᴴ * K = 1) (hpm : p ≤ m)
    -- Containment: `shiftedChebPoly (k-1) λ_n λ_{p+1} (A) * Y = K * C`
    {C : Matrix (Fin m) (Fin p) ℂ}
    (hK_contains :
      (H.Q * Matrix.diagonal (fun q =>
        Complex.ofReal ((shiftedChebPoly (k - 1) H.lamMin (H.lamR ⟨p, H.hpn⟩)).eval (H.lamR q))) * H.Qᴴ) * Y =
      K * C) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ.injective
    let σ : Fin p → ℝ := fun j =>
      chebSigma (k - 1) H.lamMin (H.lamR ⟨p, H.hpn⟩) (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩)
    (tanAngles (le_trans htp hpm) K (H.toNormal.Xsub τ) ≺_w
      (fun j : Fin t => σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Utau j)) ∧
    (∀ j : Fin t,
      σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Utau j ≤
      σ (τ (Fin.rev j)) * tanAngles le_rfl H.toNormal.X Yorth ⟨j.1, lt_of_lt_of_le j.2 htp⟩) := by
  intro htp σ
  have htnp : t ≤ n - p := le_trans htp hpnp
  let l : ℕ := k - 1
  set P := shiftedChebPoly l H.lamMin (H.lamR ⟨p, H.hpn⟩)
  -- Build a `NormalFilter` using the shifted Chebyshev polynomial `P` as `f`
  let S : NormalFilter n p := {
    hpn := le_of_lt H.hpn
    Q := H.Q
    hQL := H.hQL
    hQR := H.hQR
    lam := fun q => (H.lamR q : ℂ)
    f := fun z => Complex.ofReal (P.eval z.re)
  }
  have hSX : S.X = H.toNormal.X := rfl
  have hSXsub : S.Xsub τ = H.toNormal.Xsub τ := rfl
  have hSF : S.F = H.Q * Matrix.diagonal (fun q => Complex.ofReal (P.eval (H.lamR q))) * H.Qᴴ := by
    simp [NormalFilter.F, S, Function.comp_def]
  have htarget_gt : ∀ j : Fin p, H.lamR ⟨p, H.hpn⟩ < H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ := by
    intro j
    have hp0 := H.hp0
    have hpn := H.hpn
    have hle : H.lamR ⟨p - 1, by omega⟩ ≤ H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ :=
      H.hlam_anti (show (⟨j.1, lt_trans j.2 H.hpn⟩ : Fin n) ≤ ⟨p - 1, by omega⟩ by
        change j.1 ≤ p - 1; omega)
    linarith [H.hgap]
  have hf_val_target : ∀ j : Fin p, ‖S.fTarget j‖ = (σ j)⁻¹ := by
    intro j
    have hgt := htarget_gt j
    have ⟨haff, _, hx_gt1⟩ := lemma_4_1_xi_gamma_identity hlow hgt
    have hev : P.eval (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩) =
        (Polynomial.Chebyshev.T ℝ l).eval
          (1 + 2 * gammaGap H.lamMin (H.lamR ⟨p, H.hpn⟩) (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩)) := by
      rw [shiftedChebPoly_eval l hlow, haff]
    have hpos : 0 < P.eval (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩) := by
      rw [hev]; exact lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx_gt1))
    simp only [NormalFilter.fTarget, S, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      σ, chebSigma, inv_inv]
    rw [abs_of_pos hpos, hev]
  have hf_nz : ∀ j : Fin p, S.fTarget j ≠ 0 := by
    intro j
    have hpos : 0 < ‖S.fTarget j‖ := by
      rw [hf_val_target j]; exact inv_pos.mpr (chebSigma_pos (k - 1) hlow (htarget_gt j))
    exact norm_pos_iff.mp hpos
  have hf_tail_le1 : ∀ j : Fin (n - p), ‖S.fTail j‖ ≤ 1 := by
    intro j
    have hmem : H.lamR ⟨p + j.1, by omega⟩ ∈ Set.Icc H.lamMin (H.lamR ⟨p, H.hpn⟩) :=
      ⟨H.lamMin_le _, H.hlam_anti (show (⟨p, H.hpn⟩ : Fin n) ≤ ⟨p + j.1, by omega⟩ by
        change p ≤ p + j.1; omega)⟩
    have hle := abs_shiftedChebPoly_le_one (k - 1) hlow hmem
    simpa [NormalFilter.fTail, S, Complex.norm_real, Real.norm_eq_abs] using hle
  -- `S.F * Y` has full column rank `p` so we can orthonormalize it to `V'`, and `V' ⊆ K`!
  obtain ⟨_, hY'tau_pd, hcore⟩ :=
    multi_angle_majorization_pow S hτ.injective htnp hbiorth (fun j => hf_nz (τ j)) 1
  obtain ⟨U'tau, R, Rinv, hU'tau, hRRi, hRiR, hU'eq, _⟩ :=
    exists_orthonormal_basis_of_posDef_gram hY'tau_pd
  obtain ⟨hpos_cos, hmaj_sub⟩ := hcore hUtau hU1 hG1L hG1R hU'tau hU'eq hRRi hRiR
  -- `U'tau = S.F * (Y * colSelect τ) * Rinv = K * (C * colSelect τ * Rinv)`
  have hfacK : U'tau = K * (C * colSelect τ * Rinv) := by
    calc U'tau = S.F * (Y * colSelect τ) * Rinv := hU'eq
      _ = (S.F * Y) * (colSelect τ * Rinv) := by simp [Matrix.mul_assoc]
      _ = (K * C) * (colSelect τ * Rinv) := by rw [hSF, hK_contains]
      _ = K * (C * colSelect τ * Rinv) := by simp [Matrix.mul_assoc]
  have hproj : (K * Kᴴ - U'tau * U'tauᴴ).PosSemidef :=
    proj_sub_posSemidef_of_span_le hU'tau hK hfacK
  have hpos_symm : ∀ j : Fin t, 0 < cosAngles le_rfl U'tau (S.Xsub τ) j := by
    intro j; rw [cosAngles_symm]; exact hpos_cos j
  have hle_K : ∀ j : Fin t,
      tanAngles (le_trans htp hpm) K (S.Xsub τ) j ≤ tanAngles le_rfl (S.Xsub τ) U'tau j := by
    intro j
    calc tanAngles (le_trans htp hpm) K (S.Xsub τ) j
        ≤ tanAngles le_rfl U'tau (S.Xsub τ) j :=
          tanAngles_le_of_proj_le (le_trans htp hpm) hpos_symm hproj j
      _ = tanAngles le_rfl (S.Xsub τ) U'tau j := by rw [tanAngles_symm]
  -- Identify `sortDesc (fun j => ‖S.fTarget (τ j)‖⁻¹) = fun j => σ (τ (Fin.rev j))`
  have hPhi_eq : sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) =
      fun j : Fin t => σ (τ (Fin.rev j)) := by
    have hfun : (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) = (fun j : Fin t => σ (τ (Fin.rev j))) ∘ Fin.revPerm := by
      ext j; simp [hf_val_target]
    have hanti : Antitone (fun j : Fin t => σ (τ (Fin.rev j))) := by
      intro a b hab
      have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
      have hτle : τ (Fin.rev b) ≤ τ (Fin.rev a) := hτ.monotone hrev
      have hlam : H.lamR ⟨(τ (Fin.rev a)).1, lt_trans (τ (Fin.rev a)).2 H.hpn⟩ ≤
          H.lamR ⟨(τ (Fin.rev b)).1, lt_trans (τ (Fin.rev b)).2 H.hpn⟩ :=
        H.hlam_anti hτle
      exact chebSigma_antitone (k - 1) hlow (htarget_gt (τ (Fin.rev a))) hlam
    rw [hfun, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hanti]
  have hPhiHat_le1 : ∀ j : Fin (n - p), sortDesc (fun q : Fin (n - p) => ‖S.fTail q‖) j ≤ 1 := by
    intro j
    rcases sortDesc_mem_range (fun q : Fin (n - p) => ‖S.fTail q‖) j with ⟨q, hq⟩
    rw [hq]; exact hf_tail_le1 q
  have hpart1 : tanAngles (le_trans htp hpm) K (H.toNormal.Xsub τ) ≺_w
      (fun j : Fin t => σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Utau j) := by
    rw [← hSXsub]
    refine weakMajorizes_trans (weakMajorizes_of_le hle_K) ?_
    refine weakMajorizes_trans (by simpa [pow_one] using hmaj_sub) (weakMajorizes_of_le fun j => ?_)
    rw [hPhi_eq]
    have hσ_nn : 0 ≤ σ (τ (Fin.rev j)) := le_of_lt (chebSigma_pos (k - 1) hlow (htarget_gt _))
    have htan_nn : 0 ≤ tanAngles le_rfl (S.Xsub τ) Utau j := tanAngles_nonneg _ _ _ _
    have hhat := hPhiHat_le1 ⟨j.1, lt_of_lt_of_le j.2 htnp⟩
    calc σ (τ (Fin.rev j)) * sortDesc (fun q : Fin (n - p) => ‖S.fTail q‖) ⟨j.1, lt_of_lt_of_le j.2 htnp⟩ *
          tanAngles le_rfl (S.Xsub τ) Utau j
        ≤ σ (τ (Fin.rev j)) * 1 * tanAngles le_rfl (S.Xsub τ) Utau j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhat hσ_nn) htan_nn
      _ = σ (τ (Fin.rev j)) * tanAngles le_rfl (S.Xsub τ) Utau j := by rw [mul_one]
  refine ⟨hpart1, fun j => ?_⟩
  have hsub := tanAngles_sub_le_lead H.toNormal hτ.injective hpnp hbiorth hYorth hY0 hG0L hG0R
    hUtau hU1 hG1L hG1R j
  exact mul_le_mul_of_nonneg_left hsub (le_of_lt (chebSigma_pos (k - 1) hlow (htarget_gt _)))

/-- **Theorem 4.2 (Part 2 — Block Lanczos Ritz-Value Majorization, eq. (4.5))**
(`thm:bl` of Zhou–Argentati–Knyazev–Neymeyr 2023):
With the `p` largest Ritz values `ψ_0 ≥ ... ≥ ψ_{p-1}` of `A` in `𝒦` (orthonormal basis `K ∈ ℂ^{n×m}`),
for any `i ≤ p`:
`[(λ_0 - ψ_0)/(ψ_0 - λ_min), ..., (λ_{i-1} - ψ_{i-1})/(ψ_{i-1} - λ_min)]`
`≺_w [σ_{i-1}², ..., σ_0²] · tan²Θ(𝒳_i, 𝒴_i) ≤ [σ_{i-1}², ..., σ_0²] · tan²Θ_i(𝒳, 𝒴)`. -/
theorem theorem_4_2_block_lanczos_ritz {n p i m : ℕ} (H : HermitianFilter n p)
    (hip : i ≤ p) (hpnp : p ≤ n - p) (hlow : H.lamMin < H.lamR ⟨p, H.hpn⟩)
    (k : ℕ) (_hk : 1 ≤ k)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : H.toNormal.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    {Ui : Matrix (Fin n) (Fin i) ℂ} (hUi : Uiᴴ * Ui = 1)
    {G1 G1i : Matrix (Fin i) (Fin i) ℂ} (hU1 : Ui = (Y * colSelect (Fin.castLE hip)) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1)
    {K : Matrix (Fin n) (Fin m) ℂ} (hK : Kᴴ * K = 1) (hpm : p ≤ m) (_hmn : m ≤ n)
    {C : Matrix (Fin m) (Fin p) ℂ}
    (hK_contains :
      (H.Q * Matrix.diagonal (fun q =>
        Complex.ofReal ((shiftedChebPoly (k - 1) H.lamMin (H.lamR ⟨p, H.hpn⟩)).eval (H.lamR q))) * H.Qᴴ) * Y =
      K * C) :
    let τ : Fin i → Fin p := Fin.castLE hip
    let σ : Fin p → ℝ := fun j =>
      chebSigma (k - 1) H.lamMin (H.lamR ⟨p, H.hpn⟩) (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩)
    (∀ j : Fin i, H.lamMin < H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩) ∧
    ((fun j : Fin i =>
      (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ -
        H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩) /
      (H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ - H.lamMin)) ≺_w
      (fun j : Fin i =>
        (σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Ui j) ^ 2)) ∧
    (∀ j : Fin i,
      (σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Ui j) ^ 2 ≤
      (σ (τ (Fin.rev j)) * tanAngles le_rfl H.toNormal.X Yorth (τ j)) ^ 2) := by
  let τ : Fin i → Fin p := Fin.castLE hip
  have hτ : StrictMono τ := fun _ _ h => h
  have hinp : i ≤ n - p := le_trans hip hpnp
  let l : ℕ := k - 1
  let σ : Fin p → ℝ := fun j =>
    chebSigma l H.lamMin (H.lamR ⟨p, H.hpn⟩) (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩)
  set P := shiftedChebPoly l H.lamMin (H.lamR ⟨p, H.hpn⟩)
  let Hcheb : HermitianFilter n p := {
    hp0 := H.hp0
    hpn := H.hpn
    Q := H.Q
    hQL := H.hQL
    hQR := H.hQR
    lamR := H.lamR
    hlam_anti := H.hlam_anti
    hgap := H.hgap
    f := fun z => Complex.ofReal (P.eval z.re)
  }
  have htarget_gt : ∀ j : Fin p, H.lamR ⟨p, H.hpn⟩ < H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ := by
    intro j
    have hp0 := H.hp0
    have hpn := H.hpn
    have hle : H.lamR ⟨p - 1, by omega⟩ ≤ H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ :=
      H.hlam_anti (show (⟨j.1, lt_trans j.2 H.hpn⟩ : Fin n) ≤ ⟨p - 1, by omega⟩ by
        change j.1 ≤ p - 1; omega)
    linarith [H.hgap]
  have hf_val_target : ∀ j : Fin p, ‖Hcheb.toNormal.fTarget j‖ = (σ j)⁻¹ := by
    intro j
    have hgt := htarget_gt j
    have ⟨haff, _, hx_gt1⟩ := lemma_4_1_xi_gamma_identity hlow hgt
    have hev : P.eval (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩) =
        (Polynomial.Chebyshev.T ℝ l).eval
          (1 + 2 * gammaGap H.lamMin (H.lamR ⟨p, H.hpn⟩) (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩)) := by
      rw [shiftedChebPoly_eval l hlow, haff]
    have hpos : 0 < P.eval (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩) := by
      rw [hev]; exact lt_of_lt_of_le zero_lt_one (one_le_eval_T_real l (le_of_lt hx_gt1))
    simp only [NormalFilter.fTarget, HermitianFilter.toNormal, Hcheb, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, σ, chebSigma, inv_inv]
    rw [abs_of_pos hpos, hev]
  have hf_nz : ∀ j : Fin p, Hcheb.toNormal.fTarget j ≠ 0 := by
    intro j
    have hpos : 0 < ‖Hcheb.toNormal.fTarget j‖ := by
      rw [hf_val_target j]; exact inv_pos.mpr (chebSigma_pos (k - 1) hlow (htarget_gt j))
    exact norm_pos_iff.mp hpos
  have hf_tail_le1 : ∀ j : Fin (n - p), ‖Hcheb.toNormal.fTail j‖ ≤ 1 := by
    intro j
    have hmem : H.lamR ⟨p + j.1, by omega⟩ ∈ Set.Icc H.lamMin (H.lamR ⟨p, H.hpn⟩) :=
      ⟨H.lamMin_le _, H.hlam_anti (show (⟨p, H.hpn⟩ : Fin n) ≤ ⟨p + j.1, by omega⟩ by
        change p ≤ p + j.1; omega)⟩
    have hle := abs_shiftedChebPoly_le_one (k - 1) hlow hmem
    simpa [NormalFilter.fTail, HermitianFilter.toNormal, Hcheb, Complex.norm_real, Real.norm_eq_abs] using hle
  -- Orthonormalize `Y' = P(A) * Y` into `V' ∈ ℂ^{n×p}`; then `V' = K * E_K` with `E_Kᴴ E_K = 1`
  obtain ⟨_, hY'_pd, _⟩ :=
    multi_angle_majorization_pow Hcheb.toNormal (τ := id) Function.injective_id hpnp hbiorth hf_nz 1
  have hcolId : colSelect (id : Fin p → Fin p) = 1 := by
    ext a b; simp [colSelect, Matrix.one_apply]
  rw [hcolId, Matrix.mul_one] at hY'_pd
  obtain ⟨V', R, Rinv, hV', hRRi, hRiR, hV'eq, _⟩ :=
    exists_orthonormal_basis_of_posDef_gram hY'_pd
  have hSF : Hcheb.toNormal.F =
      H.Q * Matrix.diagonal (fun q => Complex.ofReal (P.eval (H.lamR q))) * H.Qᴴ := by
    simp [NormalFilter.F, HermitianFilter.toNormal, Hcheb, Function.comp_def]
  have hV'fac : V' = K * (C * Rinv) := by
    calc V' = (Hcheb.toNormal.F * Y) * Rinv := hV'eq
      _ = (K * C) * Rinv := by rw [hSF, hK_contains]
      _ = K * (C * Rinv) := by simp [Matrix.mul_assoc]
  have hEK : (C * Rinv)ᴴ * (C * Rinv) = 1 := by
    calc (C * Rinv)ᴴ * (C * Rinv) = (C * Rinv)ᴴ * (Kᴴ * K) * (C * Rinv) := by rw [hK, Matrix.mul_one]
      _ = (K * (C * Rinv))ᴴ * (K * (C * Rinv)) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V'ᴴ * V' := by rw [← hV'fac]
      _ = 1 := hV'
  -- Cauchy interlacing: `η'_j = ritzVals V' j ≤ ritzVals K j = ψ_j`
  have hritz_interlace : ∀ j : Fin p, H.ritzVals V' j ≤ H.ritzVals K ⟨j.1, lt_of_lt_of_le j.2 hpm⟩ := by
    intro j
    have hEq : V'ᴴ * H.toNormal.A * V' = (C * Rinv)ᴴ * (Kᴴ * H.toNormal.A * K) * (C * Rinv) := by
      rw [hV'fac]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hci := eigenvalues₀_conjTranspose_mul_le
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian K) hEK hpm j
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian V')
      (isHermitian_conjTranspose_mul_mul (isHermitian_conjTranspose_mul_mul H.A_isHermitian K) (C * Rinv)) hEq)
      (j.cast (Fintype.card_fin p).symm)
    exact hcg.le.trans hci
  -- Apply Theorem 3.8 to `Hcheb`!
  obtain ⟨hη'_gt, hthm38, hsub38⟩ := theorem_3_8_ritz_majorization Hcheb hip hpnp
    hbiorth hYorth hY0 hG0L hG0R hf_nz hUi hU1 hG1L hG1R hV' hV'eq hRRi hRiR
  have hψ_gt : ∀ j : Fin i, H.lamMin < H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ := by
    intro j
    have h1 : H.lamMin < H.ritzVals V' (τ j) := hη'_gt j
    have h2 : H.ritzVals V' (τ j) ≤ H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ :=
      hritz_interlace (τ j)
    linarith
  have hPhi_eq : sortDesc (fun j : Fin i => ‖Hcheb.toNormal.fTarget (τ j)‖⁻¹) =
      fun j : Fin i => σ (τ (Fin.rev j)) := by
    have hfun : (fun j : Fin i => ‖Hcheb.toNormal.fTarget (τ j)‖⁻¹) =
        (fun j : Fin i => σ (τ (Fin.rev j))) ∘ Fin.revPerm := by
      ext j; simp [hf_val_target]
    have hanti : Antitone (fun j : Fin i => σ (τ (Fin.rev j))) := by
      intro a b hab
      have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
      have hτle : τ (Fin.rev b) ≤ τ (Fin.rev a) := hτ.monotone hrev
      have hlam : H.lamR ⟨(τ (Fin.rev a)).1, lt_trans (τ (Fin.rev a)).2 H.hpn⟩ ≤
          H.lamR ⟨(τ (Fin.rev b)).1, lt_trans (τ (Fin.rev b)).2 H.hpn⟩ :=
        H.hlam_anti hτle
      exact chebSigma_antitone (k - 1) hlow (htarget_gt (τ (Fin.rev a))) hlam
    rw [hfun, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hanti]
  have hPhiHat_le1 : ∀ j : Fin (n - p), sortDesc (fun q : Fin (n - p) => ‖Hcheb.toNormal.fTail q‖) j ≤ 1 := by
    intro j
    rcases sortDesc_mem_range (fun q : Fin (n - p) => ‖Hcheb.toNormal.fTail q‖) j with ⟨q, hq⟩
    rw [hq]; exact hf_tail_le1 q
  refine ⟨hψ_gt, ?_, ?_⟩
  · -- Pass from `ψ_j` to `η'_j` on the LHS, and bound `PhiHat ≤ 1` on the RHS
    have hlhs_le : (fun j : Fin i =>
        (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ -
          H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩) /
        (H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ - H.lamMin)) ≺_w
      (fun j : Fin i =>
        (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
        (H.ritzVals V' (τ j) - H.lamMin)) := by
      refine weakMajorizes_of_le fun j => ?_
      have hnum_nn : 0 ≤ H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.lamMin :=
        le_of_lt (sub_pos.mpr (H.lamMin_lt_target (τ j)))
      have hden1 : 0 < H.ritzVals V' (τ j) - H.lamMin := sub_pos.mpr (hη'_gt j)
      have hden2 : 0 < H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ - H.lamMin :=
        sub_pos.mpr (hψ_gt j)
      have hid1 : (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ -
            H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩) /
          (H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ - H.lamMin) =
          (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.lamMin) /
          (H.ritzVals K ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hip) hpm⟩ - H.lamMin) - 1 := by
        field_simp; ring
      have hid2 : (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
          (H.ritzVals V' (τ j) - H.lamMin) =
          (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.lamMin) /
          (H.ritzVals V' (τ j) - H.lamMin) - 1 := by
        field_simp; ring
      rw [hid1, hid2]
      exact sub_le_sub_right
        (div_le_div_of_nonneg_left hnum_nn hden1 (sub_le_sub_right (hritz_interlace (τ j)) _)) 1
    refine weakMajorizes_trans hlhs_le (weakMajorizes_trans hthm38 (weakMajorizes_of_le fun j => ?_))
    rw [hPhi_eq]
    refine pow_le_pow_left₀ ?_ ?_ 2
    · exact mul_nonneg
        (mul_nonneg (le_of_lt (chebSigma_pos (k - 1) hlow (htarget_gt _)))
          (sortDesc_nonneg (fun _ => norm_nonneg _) _))
        (tanAngles_nonneg _ _ _ _)
    · have hσ_nn : 0 ≤ σ (τ (Fin.rev j)) := le_of_lt (chebSigma_pos (k - 1) hlow (htarget_gt _))
      have htan_nn : 0 ≤ tanAngles le_rfl (H.toNormal.Xsub τ) Ui j := tanAngles_nonneg _ _ _ _
      have hhat := hPhiHat_le1 ⟨j.1, lt_of_lt_of_le j.2 hinp⟩
      calc σ (τ (Fin.rev j)) *
            sortDesc (fun q : Fin (n - p) => ‖Hcheb.toNormal.fTail q‖) ⟨j.1, lt_of_lt_of_le j.2 hinp⟩ *
            tanAngles le_rfl (H.toNormal.Xsub τ) Ui j
          ≤ σ (τ (Fin.rev j)) * 1 * tanAngles le_rfl (H.toNormal.Xsub τ) Ui j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhat hσ_nn) htan_nn
        _ = σ (τ (Fin.rev j)) * tanAngles le_rfl (H.toNormal.Xsub τ) Ui j := by rw [mul_one]
  · intro j
    have hsub := tanAngles_sub_le_lead H.toNormal hτ.injective hpnp hbiorth hYorth hY0 hG0L hG0R
      hUi hU1 hG1L hG1R j
    have hσ_nn : 0 ≤ σ (τ (Fin.rev j)) := le_of_lt (chebSigma_pos (k - 1) hlow (htarget_gt _))
    refine pow_le_pow_left₀ (mul_nonneg hσ_nn (tanAngles_nonneg _ _ _ _)) ?_ 2
    exact mul_le_mul_of_nonneg_left hsub hσ_nn

/-- **Dominance of eq. (4.4) over the Li–Zhang scalar-factor bound (4.6)**:
Since `σ_{τ(t-1)}` is the maximum component of `[σ_{τ(t-1)}, ..., σ_{τ 0}]`, every partial sum
of the majorization RHS (4.4) is bounded above by the corresponding scalar-factor sum (4.6). -/
theorem theorem_4_2_dominates_li_zhang_angles {t : ℕ} (ht0 : 0 < t)
    {σ_desc tan_desc : Fin t → ℝ}
    (hσ_anti : Antitone σ_desc) (_hσ_nn : ∀ j, 0 ≤ σ_desc j)
    (htan_nn : ∀ j, 0 ≤ tan_desc j) (l : Fin t) :
    ∑ j ∈ Finset.Iic l, σ_desc j * tan_desc j ≤
      ∑ j ∈ Finset.Iic l, σ_desc ⟨0, ht0⟩ * tan_desc j :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hσ_anti (Nat.zero_le j.1)) (htan_nn j)

/-- **Twofold dominance of eq. (4.5) over the Li–Zhang Ritz bound (4.7)** (Remark after Theorem 4.2):
1. On the LHS, `(λ_j - ψ_j) / (λ_0 - λ_min) ≤ (λ_j - ψ_j) / (ψ_j - λ_min)` whenever
   `λ_min < ψ_j ≤ λ_j ≤ λ_0`.
2. On the RHS, `∑_{j ≤ l} (σ_desc j * tan_j)² ≤ ∑_{j ≤ l} (σ_desc 0 * tan_j)²`. -/
theorem theorem_4_2_dominates_li_zhang_ritz {i : ℕ} (hi0 : 0 < i)
    {lam_0 lam_min : ℝ} {lam ψ σ_desc tan_desc : Fin i → ℝ}
    (hψ_gt : ∀ j, lam_min < ψ j) (hψ_le : ∀ j, ψ j ≤ lam j) (hlam_le : ∀ j, lam j ≤ lam_0)
    (hσ_anti : Antitone σ_desc) (hσ_nn : ∀ j, 0 ≤ σ_desc j)
    (htan_nn : ∀ j, 0 ≤ tan_desc j) :
    (∀ j : Fin i, (lam j - ψ j) / (lam_0 - lam_min) ≤ (lam j - ψ j) / (ψ j - lam_min)) ∧
    (∀ l : Fin i,
      ∑ j ∈ Finset.Iic l, (σ_desc j * tan_desc j) ^ 2 ≤
        ∑ j ∈ Finset.Iic l, (σ_desc ⟨0, hi0⟩ * tan_desc j) ^ 2) := by
  refine ⟨fun j => ?_, fun l => Finset.sum_le_sum fun j _ => ?_⟩
  · have hnum : 0 ≤ lam j - ψ j := sub_nonneg.mpr (hψ_le j)
    have hden1 : 0 < ψ j - lam_min := sub_pos.mpr (hψ_gt j)
    have hden_le : ψ j - lam_min ≤ lam_0 - lam_min := by linarith [hψ_le j, hlam_le j]
    exact div_le_div_of_nonneg_left hnum hden1 hden_le
  · refine pow_le_pow_left₀ (mul_nonneg (hσ_nn j) (htan_nn j)) ?_ 2
    exact mul_le_mul_of_nonneg_right (hσ_anti (Nat.zero_le j.1)) (htan_nn j)

end BlockKrylovAndTheorem4_2

section ShiftAndInvert

/-- **Subsection 4.2 — Positive Definiteness of `M = L_β S⁻¹ L_β`**:
For Hermitian `L, S ∈ ℂ^{n×n}` with `S.PosDef` and invertible `L_β = L - β S`,
`M = L_β S⁻¹ L_β` is Hermitian positive definite. -/
theorem shift_and_invert_posDef {n : ℕ}
    {L S : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (hS : S.PosDef) (β : ℝ)
    (hLβ_inv : IsUnit (L - (β : ℂ) • S).det) :
    let Lβ := L - (β : ℂ) • S
    (Lβ * S⁻¹ * Lβ).PosDef := by
  intro Lβ
  have hLβ_H : Lβ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hL.eq, hS.1.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Lβ]
  -- Show `S⁻¹` is positive definite via `S = R * R` ⇒ `S⁻¹ = Rinvᴴ * 1 * Rinv`
  obtain ⟨R, Rinv, hRH, hRinvH, hRR, hRRi, hRiR⟩ := exists_posDef_sqrt_inv hS
  have hSinv_eq : S⁻¹ = Rinvᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * Rinv := by
    rw [hRinvH.eq, Matrix.mul_one]
    have hprod : S * (Rinv * Rinv) = 1 := by
      rw [← hRR]
      calc (R * R) * (Rinv * Rinv) = R * (R * Rinv) * Rinv := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hRRi, Matrix.mul_one, hRRi]
    calc S⁻¹ = S⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = S⁻¹ * (S * (Rinv * Rinv)) := by rw [hprod]
      _ = (S⁻¹ * S) * (Rinv * Rinv) := by rw [Matrix.mul_assoc]
      _ = Rinv * Rinv := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hS), Matrix.one_mul]
  have hSinv_pd : S⁻¹.PosDef := by
    rw [hSinv_eq]
    exact Matrix.PosDef.one.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det Rinv).mpr (Matrix.isUnit_det_of_left_inverse hRRi)))
  have hEq : Lβ * S⁻¹ * Lβ = Lβᴴ * S⁻¹ * Lβ := by rw [hLβ_H.eq]
  rw [hEq]
  exact hSinv_pd.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Lβ).mpr hLβ_inv))

/-- **Subsection 4.2 — Generalized-to-Standard Shift-and-Invert Eigenpair Equivalence**:
With `L_β = L - β S` invertible, `M = L_β S⁻¹ L_β = Msqrt * Msqrt` (`Msqrt` Hermitian, inverse
`MsqrtInv`), `sgn ∈ {1, -1}` (`sgn ^ 2 = 1`), `Ltilde = sgn • L_β`, and `A = MsqrtInv * Ltilde * MsqrtInv`:
1. `A.IsHermitian`.
2. For any `α : ℝ` with `α ≠ β` and `v : Fin n → ℂ`:
   `L *ᵥ v = (α : ℂ) • (S *ᵥ v) ↔ A *ᵥ (Msqrt *ᵥ v) = ((sgn * (α - β)⁻¹ : ℝ) : ℂ) • (Msqrt *ᵥ v)`. -/
theorem shift_and_invert_eigenpair_equiv {n : ℕ}
    {L S : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (hS : S.PosDef) (β : ℝ)
    (hLβ_inv : IsUnit (L - (β : ℂ) • S).det)
    {Msqrt MsqrtInv : Matrix (Fin n) (Fin n) ℂ}
    (_hMH : Msqrt.IsHermitian) (hMiH : MsqrtInv.IsHermitian)
    (hMM : Msqrt * Msqrt = (L - (β : ℂ) • S) * S⁻¹ * (L - (β : ℂ) • S))
    (hMR : Msqrt * MsqrtInv = 1) (hML : MsqrtInv * Msqrt = 1)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    let Lβ := L - (β : ℂ) • S
    let Ltilde := (sgn : ℂ) • Lβ
    let A := MsqrtInv * Ltilde * MsqrtInv
    A.IsHermitian ∧
    ∀ (α : ℝ), α ≠ β → ∀ (v : Fin n → ℂ),
      L *ᵥ v = (α : ℂ) • (S *ᵥ v) ↔
        A *ᵥ (Msqrt *ᵥ v) = ((sgn * (α - β)⁻¹ : ℝ) : ℂ) • (Msqrt *ᵥ v) := by
  intro Lβ Ltilde A
  have hLβ_H : Lβ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hL.eq, hS.1.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Lβ]
  have hLtilde_H : Ltilde.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hLβ_H.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Ltilde]
  have hA_H : A.IsHermitian := by
    have h1 := isHermitian_conjTranspose_mul_mul hLtilde_H MsqrtInv
    rwa [hMiH.eq] at h1
  refine ⟨hA_H, fun α hαβ v => ?_⟩
  have hSdet : IsUnit S.det := isUnit_det_of_posDef hS
  have hLβ_v : L *ᵥ v = (α : ℂ) • (S *ᵥ v) ↔ Lβ *ᵥ v = ((α - β : ℝ) : ℂ) • (S *ᵥ v) := by
    simp only [Lβ, Matrix.sub_mulVec, Matrix.smul_mulVec, Complex.ofReal_sub, sub_smul]
    constructor <;> intro h
    · rw [h]
    · exact sub_eq_iff_eq_add.mp h |> fun h' => by rw [h']; abel
  have hLtilde_eq : Msqrt *ᵥ (A *ᵥ (Msqrt *ᵥ v)) = Ltilde *ᵥ v := by
    calc Msqrt *ᵥ (A *ᵥ (Msqrt *ᵥ v))
        = (Msqrt * (MsqrtInv * Ltilde * MsqrtInv) * Msqrt) *ᵥ v := by
            simp [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Msqrt * MsqrtInv) * Ltilde * (MsqrtInv * Msqrt)) *ᵥ v := by simp [Matrix.mul_assoc]
      _ = Ltilde *ᵥ v := by rw [hMR, hML, Matrix.one_mul, Matrix.mul_one]
  have hM_eq : Msqrt *ᵥ (Msqrt *ᵥ v) = (Lβ * S⁻¹ * Lβ) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hMM]
  have hαβ_c : ((α - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hαβ)
  have hsgn_c : (sgn : ℂ) ≠ 0 := by
    intro h0; have : sgn = 0 := Complex.ofReal_eq_zero.mp h0; rw [this] at hsgn; norm_num at hsgn
  have hMsqrt_inj : Function.Injective Msqrt.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det Msqrt).mpr (Matrix.isUnit_det_of_left_inverse hML))
  have hLβ_inj : Function.Injective Lβ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Lβ).mpr hLβ_inv)
  have hLβ_Sinv_Lβ : (Lβ * S⁻¹ * Lβ) *ᵥ v = Lβ *ᵥ (S⁻¹ *ᵥ (Lβ *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hLβ_v]
  constructor
  · intro h
    apply hMsqrt_inj
    rw [hLtilde_eq, Matrix.mulVec_smul, hM_eq]
    have hRHS : ((sgn * (α - β)⁻¹ : ℝ) : ℂ) • ((Lβ * S⁻¹ * Lβ) *ᵥ v) = Ltilde *ᵥ v := by
      rw [hLβ_Sinv_Lβ, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul]
      simp only [Ltilde, Matrix.smul_mulVec]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
      field_simp [hne]
    exact hRHS.symm
  · intro h
    have h1 := congrArg Msqrt.mulVec h
    rw [hLtilde_eq, Matrix.mulVec_smul, hM_eq, hLβ_Sinv_Lβ] at h1
    have h2 : Lβ *ᵥ v = (((α - β : ℝ) : ℂ)⁻¹) • (Lβ *ᵥ (S⁻¹ *ᵥ (Lβ *ᵥ v))) := by
      have h1' : (sgn : ℂ) • (Lβ *ᵥ v) =
          (sgn : ℂ) • ((((α - β : ℝ) : ℂ)⁻¹) • (Lβ *ᵥ (S⁻¹ *ᵥ (Lβ *ᵥ v)))) := by
        rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        simpa [Ltilde, Matrix.smul_mulVec] using h1
      exact smul_right_injective _ hsgn_c h1'
    have h3 : Lβ *ᵥ v = Lβ *ᵥ ((((α - β : ℝ) : ℂ)⁻¹) • (S⁻¹ *ᵥ (Lβ *ᵥ v))) := by
      rw [Matrix.mulVec_smul]; exact h2
    have h4 : v = (((α - β : ℝ) : ℂ)⁻¹) • (S⁻¹ *ᵥ (Lβ *ᵥ v)) := hLβ_inj h3
    have h5 := congrArg (fun w => ((α - β : ℝ) : ℂ) • (S *ᵥ w)) h4
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet,
      Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hαβ_c, one_smul] at h5
    exact h5.symm

/-- **Subsection 4.2 — Shift-and-Invert Block Krylov Subspace Transformation**:
`M^{-1/2} A^j = (M⁻¹ L̃)^j M^{-1/2}` for every `j : ℕ`, transforming
`𝒦 = 𝒴 + A 𝒴 + ... + A^{k-1} 𝒴` into `𝒦̂ = 𝒵 + (M⁻¹ L̃) 𝒵 + ... + (M⁻¹ L̃)^{k-1} 𝒵`
with `𝒵 = M^{-1/2} 𝒴`. -/
theorem shift_and_invert_krylov_pow {n : ℕ}
    (Ltilde M Msqrt MsqrtInv : Matrix (Fin n) (Fin n) ℂ)
    (hMM : Msqrt * Msqrt = M) (hMR : Msqrt * MsqrtInv = 1) (_hML : MsqrtInv * Msqrt = 1)
    (hMdet : IsUnit M.det) (j : ℕ) :
    let A := MsqrtInv * Ltilde * MsqrtInv
    MsqrtInv * A ^ j = (M⁻¹ * Ltilde) ^ j * MsqrtInv := by
  intro A
  have hMinv : M⁻¹ = MsqrtInv * MsqrtInv := by
    have hprod : M * (MsqrtInv * MsqrtInv) = 1 := by
      rw [← hMM]
      calc (Msqrt * Msqrt) * (MsqrtInv * MsqrtInv)
          = Msqrt * (Msqrt * MsqrtInv) * MsqrtInv := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hMR, Matrix.mul_one, hMR]
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * (MsqrtInv * MsqrtInv)) := by rw [hprod]
      _ = (M⁻¹ * M) * (MsqrtInv * MsqrtInv) := by rw [Matrix.mul_assoc]
      _ = MsqrtInv * MsqrtInv := by
            rw [Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih]
    calc (M⁻¹ * Ltilde) ^ j * MsqrtInv * A
        = (M⁻¹ * Ltilde) ^ j * ((MsqrtInv * MsqrtInv) * Ltilde) * MsqrtInv := by
            simp [A, Matrix.mul_assoc]
      _ = (M⁻¹ * Ltilde) ^ j * (M⁻¹ * Ltilde) * MsqrtInv := by rw [← hMinv]

end ShiftAndInvert

end MajorizationBounds
