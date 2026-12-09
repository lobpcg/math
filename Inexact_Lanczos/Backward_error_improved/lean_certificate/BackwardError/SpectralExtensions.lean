module

public import BackwardError.ContinuousTail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Spectral Extensions: Core Spectrum, Free-Tail Diagonalization, Legendre Obstruction, and Matrix-Function Split

Formalizes the additional spectral and operator-theoretic claims across Sections 1, 3, and 8:

1. **Core operator spectrum & infinite multiplicity (§1, eq. (1.1), p. 2):**
   - `coreOp_spectrum_eq_physical`: `spectrum ℝ (sheetMap A) = Set.range sd.lam` on `SheetSpace N`.
   - `coreOp_eigenspace_infinite_mult`: Every eigenvalue `λ_i` of `A` admits a countably infinite
     orthonormal family of eigenvectors in `SheetSpace N`, so its eigenspace is not finite-dimensional.
2. **Matrix-function error decomposition (§8 Open Problem 4, p. 18):**
   - `core_func_intertwining` and `matrix_function_error_split`: Exact alignment `D A₀ = A D`
     intertwines every spectral function `f(A₀)` with `f(A)`, splitting
     `f(A) q₁ - Q_k f(T_k) e₁ = D (f(A₀) - f(A)) φ₁ + D (f(A) φ₁ - Φ_k f(T_k) e₁)`.
3. **Free-tail operator `T_tail = ½(S_tail + S_tail^*)` (§3, Cor. 3.3(i)–(ii), pp. 5–6):**
   - `freeTailOp_selfAdj`, `freeTailOp_norm_eq_one`: `‖T_tail‖ = 1` via explicit plateau Rayleigh quotients.
   - `freeTailOp_spectrum_eq_Icc`: `spectrum ℝ freeTailOp = Set.Icc (-1) 1` via sine-wave
     approximate eigenvectors (`w_n(j) = sin((j + 1) θ)`).
   - `freeTailOp_semicircle_moments`: Exact moment match on `e_0` against the semicircle AC measure
     `(2 / π) sin² θ dθ` (`w_sc(t) = (2 / π) √(1 - t²)` on `[-1, 1]`).
   - `freeTailOp_endpoint_inverse_moment`: Exact semicircle endpoint inverse moments `C_μ = 2`
     at both endpoints `σ = ±1`.
   - `uncoupled_freeTail_spectrum_eq_Lambda`: For the Corollary 3.3(i) uncoupled operator
     `A_cont = A₀ + Δ_opt ⊕ (α_opt T_tail ⊗ I_N)`, `spectrum ℝ A_cont = Λ_{α_opt}`.
4. **Uniform Legendre full-width obstruction (Cor. 3.3(ii), p. 5):**
   - `legendre_endpoint_inverse_moment_diverges`: `∫_{-1}^{1-δ} (1/2) (1 - t)⁻¹ dt → ∞` as `δ ↓ 0`.
   - `legendre_full_width_obstruction`: At full width `α_tail = α_opt > 0`, any nonzero coupling
     `ω ≠ 0` to the constant vector on `L²([-1, 1], dt/2)` violates the operator-norm budget `α_opt`
     for every finite head slack `s ≥ 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal
open MeasureTheory

namespace BackwardError

noncomputable section

section CoreSpectrum

/-- Lifting a physical vector `v ∈ ℝ^N` onto a single sheet `b₀ : ℕ` in `SheetSpace N`. -/
private def singleSheetVec {N : ℕ} (b₀ : ℕ) (v : EuclideanSpace ℝ (Fin N)) : SheetSpace N :=
  ⟨fun b => if b = b₀ then v else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := {b₀}) fun b hb => ?_
    have hne : b ≠ b₀ := by simpa using hb
    simp [hne]⟩

private lemma singleSheetVec_apply {N : ℕ} (b₀ : ℕ) (v : EuclideanSpace ℝ (Fin N)) (b : ℕ) :
    singleSheetVec b₀ v b = if b = b₀ then v else 0 := rfl

private lemma singleSheetVec_inner {N : ℕ} (b₁ b₂ : ℕ) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪singleSheetVec b₁ u, singleSheetVec b₂ v⟫_ℝ = if b₁ = b₂ then ⟪u, v⟫_ℝ else 0 := by
  rw [lp.inner_eq_tsum, tsum_eq_single b₁]
  · simp only [singleSheetVec_apply, ↓reduceIte]
    by_cases h : b₁ = b₂
    · simp [h]
    · simp [h]
  · intro b hb; simp [singleSheetVec_apply, hb]

private lemma singleSheetVec_norm {N : ℕ} (b₀ : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖singleSheetVec b₀ v‖ = ‖v‖ := by
  have hsq : ‖singleSheetVec b₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, singleSheetVec_inner]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma sheetMap_singleSheetVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (b₀ : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    sheetMap M (singleSheetVec b₀ v) = singleSheetVec b₀ (matCLM M v) := by
  refine lp.ext (funext fun b => ?_)
  change matCLM M (singleSheetVec b₀ v b) = singleSheetVec b₀ (matCLM M v) b
  simp only [singleSheetVec_apply]
  split_ifs <;> simp

/-- Helper: if a bounded linear operator `T` on a real Hilbert space has an approximate-eigenvector
sequence (`‖w_n‖ > 0` and `‖(T - μ I) w_n‖ / ‖w_n‖ → 0`), or specifically `∀ ε > 0, ∃ w ≠ 0,
‖(T - μ I) w‖ < ε ‖w‖`, then `μ ∈ spectrum ℝ T`. -/
lemma mem_spectrum_of_approx_eig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (μ : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ w : E, w ≠ 0 ∧ ‖(T - μ • (1 : E →L[ℝ] E)) w‖ < ε * ‖w‖) :
    μ ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have hinv_eq : (↑u : E →L[ℝ] E) = μ • (1 : E →L[ℝ] E) - T := by
    simpa [Algebra.algebraMap_eq_smul_one] using hu
  set R : E →L[ℝ] E := ↑(u⁻¹)
  have hR_mul : R.comp (μ • (1 : E →L[ℝ] E) - T) = 1 := by
    rw [← hinv_eq]; exact u.inv_mul
  set ε : ℝ := (‖R‖ + 1)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith [norm_nonneg R])
  obtain ⟨w, hw0, hw_lt⟩ := happrox ε hε_pos
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1 : ‖w‖ = ‖R ((μ • (1 : E →L[ℝ] E) - T) w)‖ := by
    rw [← ContinuousLinearMap.comp_apply, hR_mul, one_apply_eq_self]
  have h2 : ‖(μ • (1 : E →L[ℝ] E) - T) w‖ = ‖(T - μ • (1 : E →L[ℝ] E)) w‖ := by
    rw [show (μ • (1 : E →L[ℝ] E) - T) w = -((T - μ • (1 : E →L[ℝ] E)) w) by
      simp [sub_eq_add_neg], norm_neg]
  have h3 : ‖w‖ ≤ ‖R‖ * ‖(T - μ • (1 : E →L[ℝ] E)) w‖ := by
    rw [h1, ← h2]; exact R.le_opNorm _
  have h4 : ‖R‖ * ‖(T - μ • (1 : E →L[ℝ] E)) w‖ ≤ ‖R‖ * (ε * ‖w‖) :=
    mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg R)
  have h5 : ‖R‖ * ε < 1 := by
    dsimp only [ε]
    rw [mul_inv_lt_iff₀ (by linarith [norm_nonneg R]), one_mul]
    linarith
  have h6 : ‖R‖ * (ε * ‖w‖) < 1 * ‖w‖ := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h5 hw_pos
  linarith

/-- **Section 1, eq. (1.1) (`CoreSpectrum.spectrum_eq_physical`)**:
For any real symmetric matrix `A ∈ ℝ^{N × N}` with `sd : SpectralData A` having nonzero spectral
projections (`∀ i, sd.proj i ≠ 0`), the real spectrum of the repeated-sheet core `A₀ = I_{ℓ²} ⊗ A`
on `SheetSpace N` equals `Set.range sd.lam` identically! -/
theorem coreOp_spectrum_eq_physical {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hproj_ne : ∀ i : Fin sd.s, sd.proj i ≠ 0) :
    spectrum ℝ (sheetMap A) = Set.range sd.lam := by
  ext μ
  constructor
  · -- `μ ∉ Set.range sd.lam → μ ∉ spectrum ℝ (sheetMap A)` via explicit bounded resolvent
    intro hmem
    by_contra hnot
    rw [spectrum.mem_iff] at hmem
    apply hmem
    have hne : ∀ i : Fin sd.s, μ - sd.lam i ≠ 0 := fun i heq =>
      hnot ⟨i, sub_eq_zero.mp heq |>.symm⟩
    set R_mat : Matrix (Fin N) (Fin N) ℝ := ∑ i : Fin sd.s, (μ - sd.lam i)⁻¹ • sd.proj i
    have hsub_mat : μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A =
        ∑ i : Fin sd.s, (μ - sd.lam i) • sd.proj i := by
      have h1 : μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A =
          μ • (∑ i : Fin sd.s, sd.proj i) - ∑ i : Fin sd.s, sd.lam i • sd.proj i :=
        congrArg₂ (· - ·) (congrArg (μ • ·) sd.hproj_sum.symm) sd.hA_eq
      rw [h1, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
    have hleft : (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) * R_mat = 1 := by
      rw [hsub_mat, Matrix.sum_mul]
      calc ∑ i : Fin sd.s, ((μ - sd.lam i) • sd.proj i) * R_mat
          = ∑ i : Fin sd.s, ∑ j : Fin sd.s,
              ((μ - sd.lam i) * (μ - sd.lam j)⁻¹) • (sd.proj i * sd.proj j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [R_mat]
              rw [Matrix.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ∑ i : Fin sd.s, sd.proj i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · rw [mul_inv_cancel₀ (hne i), one_smul, sd.hproj_idem i]
              · intro j _ hji; rw [sd.hproj_orth i j hji.symm, smul_zero]
              · simp
        _ = 1 := sd.hproj_sum
    have hright : R_mat * (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) = 1 := by
      rw [hsub_mat, Matrix.mul_sum]
      calc ∑ j : Fin sd.s, R_mat * ((μ - sd.lam j) • sd.proj j)
          = ∑ j : Fin sd.s, ∑ i : Fin sd.s,
              ((μ - sd.lam i)⁻¹ * (μ - sd.lam j)) • (sd.proj i * sd.proj j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [R_mat]
              rw [Matrix.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ∑ j : Fin sd.s, sd.proj j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single j]
              · rw [inv_mul_cancel₀ (hne j), one_smul, sd.hproj_idem j]
              · intro i _ hij; rw [sd.hproj_orth i j hij, smul_zero]
              · simp
        _ = 1 := sd.hproj_sum
    have hT : Algebra.algebraMap ℝ (SheetSpace N →L[ℝ] SheetSpace N) μ - sheetMap A =
        sheetMap (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) := by
      rw [Algebra.algebraMap_eq_smul_one, sheetMap_sub, sheetMap_smul, sheetMap_one]
    rw [hT]
    exact ⟨⟨sheetMap (μ • 1 - A), sheetMap R_mat,
      by rw [show sheetMap (μ • 1 - A) * sheetMap R_mat = (sheetMap (μ • 1 - A)).comp (sheetMap R_mat) from rfl,
        sheetMap_comp, hleft, sheetMap_one],
      by rw [show sheetMap R_mat * sheetMap (μ • 1 - A) = (sheetMap R_mat).comp (sheetMap (μ • 1 - A)) from rfl,
        sheetMap_comp, hright, sheetMap_one]⟩, rfl⟩
  · -- `μ = sd.lam i → μ ∈ spectrum ℝ (sheetMap A)` via lifting a nonzero physical eigenvector
    rintro ⟨i, rfl⟩
    have hv_ex : ∃ v : EuclideanSpace ℝ (Fin N), v ≠ 0 ∧ matCLM A v = sd.lam i • v := by
      have hne0 : ∃ j : Fin N, ∃ k : Fin N, sd.proj i j k ≠ 0 := by
        by_contra hall; push Not at hall
        apply hproj_ne i; ext j k; exact hall j k
      obtain ⟨j, k, hjk⟩ := hne0
      set v : EuclideanSpace ℝ (Fin N) := matCLM (sd.proj i) (WithLp.toLp 2 (Pi.single k (1 : ℝ)))
      have hv0 : v ≠ 0 := by
        intro h0
        have hcomp : v.ofLp j = 0 := by rw [h0]; rfl
        apply hjk
        simpa [v, matCLM_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hcomp
      have hAv : matCLM A v = sd.lam i • v := by
        dsimp only [v]
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp]
        have hmul : A * sd.proj i = sd.lam i • sd.proj i := by
          rw [congrArg (· * sd.proj i) sd.hA_eq, Matrix.sum_mul, Finset.sum_eq_single i]
          · rw [Matrix.smul_mul, sd.hproj_idem i]
          · intro l _ hli; rw [Matrix.smul_mul, sd.hproj_orth l i hli, smul_zero]
          · simp
        rw [hmul, matCLM_smul, smul_apply]
      exact ⟨v, hv0, hAv⟩
    obtain ⟨v, hv0, hAv⟩ := hv_ex
    refine mem_spectrum_of_approx_eig (sheetMap A) (sd.lam i) fun ε hε => ?_
    refine ⟨singleSheetVec 0 v, ?_, ?_⟩
    · intro h0; apply hv0; have := congrArg (fun z : SheetSpace N => z 0) h0; simpa [singleSheetVec_apply] using this
    · have hzero : (sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (singleSheetVec 0 v) = 0 := by
        rw [sub_apply, smul_apply, one_apply_eq_self, sheetMap_singleSheetVec, hAv]
        refine lp.ext (funext fun b => ?_)
        change singleSheetVec 0 (sd.lam i • v) b - sd.lam i • singleSheetVec 0 v b = 0
        simp only [singleSheetVec_apply]
        split_ifs <;> simp
      rw [hzero, norm_zero]
      exact mul_pos hε (by rw [singleSheetVec_norm]; exact norm_pos_iff.mpr hv0)

/-- **Section 1, eq. (1.1) (`CoreSpectrum.infinite_multiplicity`)**:
Every eigenvalue `λ_i` of `A` (with unit physical eigenvector `v_i`) has **infinite multiplicity** in
`A₀ = sheetMap A` on `SheetSpace N`: there exists a countably infinite orthonormal sequence
`φ : ℕ → SheetSpace N` in `ker(A₀ - λ_i I)`, so `ker(A₀ - λ_i I)` is not finite-dimensional. -/
theorem coreOp_eigenspace_infinite_mult {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} {v : EuclideanSpace ℝ (Fin N)} (hv_norm : ‖v‖ = 1) (hAv : matCLM A v = lam • v) :
    (∃ φ : ℕ → SheetSpace N,
      (∀ a b : ℕ, ⟪φ a, φ b⟫_ℝ = if a = b then 1 else 0) ∧
      (∀ n : ℕ, sheetMap A (φ n) = lam • φ n)) ∧
    ¬ FiniteDimensional ℝ (LinearMap.ker (sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)).toLinearMap) := by
  set φ : ℕ → SheetSpace N := fun n => singleSheetVec n v
  have horth : ∀ a b : ℕ, ⟪φ a, φ b⟫_ℝ = if a = b then 1 else 0 := fun a b => by
    dsimp only [φ]
    rw [singleSheetVec_inner, real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have heig : ∀ n : ℕ, sheetMap A (φ n) = lam • φ n := fun n => by
    dsimp only [φ]
    rw [sheetMap_singleSheetVec, hAv]
    refine lp.ext (funext fun b => ?_)
    change singleSheetVec n (lam • v) b = lam • singleSheetVec n v b
    simp only [singleSheetVec_apply]; split_ifs <;> simp
  refine ⟨⟨φ, horth, heig⟩, ?_⟩
  intro hfd
  set K : Submodule ℝ (SheetSpace N) :=
    LinearMap.ker (sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)).toLinearMap
  have hmem : ∀ n : ℕ, φ n ∈ K := fun n => by
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      smul_apply, one_apply_eq_self, heig n, sub_self]
  set d := Module.finrank ℝ K
  let f : Fin (d + 1) → K := fun i => ⟨φ i.1, hmem i.1⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval : ∑ j : Fin (d + 1), g j • φ j.1 = 0 := by
      have := congrArg Subtype.val hg
      simpa [f] using this
    have h0 : ⟪φ i.1, ∑ j : Fin (d + 1), g j • φ j.1⟫_ℝ = 0 := by rw [hval, inner_zero_right]
    rw [inner_sum] at h0
    have hsingle : ∑ j : Fin (d + 1), ⟪φ i.1, g j • φ j.1⟫_ℝ = g i := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, horth i.1 i.1]; simp
      · intro j _ hji
        rw [inner_smul_right, horth i.1 j.1]
        have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm
        simp [hne]
      · simp
    linarith
  have := hli.fintype_card_le_finrank
  simp [d] at this

end CoreSpectrum

section MatrixFunctionSplit

/-- **Section 8 Open Problem 4 (p. 18)**: Exact core eigenspace alignment `D E_i^{(0)} = Π_i D`
intertwines any spectral function `f(A₀) = ∑_i f(λ_i) E_i^{(0)}` with `f(A) = ∑_i f(λ_i) Π_i`. -/
theorem core_func_intertwining {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (D : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hD_align : ∀ i : Fin sd.s, D.comp (sheetMap (sd.proj i)) = (matCLM (sd.proj i)).comp D)
    (f : ℝ → ℝ) :
    D.comp (∑ i : Fin sd.s, f (sd.lam i) • sheetMap (sd.proj i)) =
      (matCLM (∑ i : Fin sd.s, f (sd.lam i) • sd.proj i)).comp D := by
  rw [clm_comp_sum, matCLM_sum, clm_sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_smul, matCLM_smul, ContinuousLinearMap.smul_comp, hD_align i]

/-- **Section 8 Open Problem 4 (p. 18)**: Exact two-term lifted matrix-function error decomposition
`f(A) q₁ - Q_k f(T_k) e₁ = D (f(A₀) - f(A_op)) φ₁ + D (f(A_op) φ₁ - Φ_k f(T_k) e₁)`. -/
theorem matrix_function_error_split {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A}
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    (f : ℝ → ℝ)
    (f_A_op : SheetSpace N →L[ℝ] SheetSpace N)
    (f_Tk : Matrix (Fin M_k) (Fin M_k) ℝ)
    (v_start : EuclideanSpace ℝ (Fin M_k)) :
    let f_A : Matrix (Fin N) (Fin N) ℝ := ∑ i : Fin sd.s, f (sd.lam i) • sd.proj i
    let f_A0 : SheetSpace N →L[ℝ] SheetSpace N := ∑ i : Fin sd.s, f (sd.lam i) • sheetMap (sd.proj i)
    let Q_k : Matrix (Fin N) (Fin M_k) ℝ := Q * prefixIncl hM
    let φ₁ : SheetSpace N := R.Φ_k v_start
    matCLM f_A (R.D φ₁) - matCLM (Q_k * f_Tk) v_start =
      R.D (f_A0 φ₁ - f_A_op φ₁) + R.D (f_A_op φ₁ - R.Φ_k (matCLM f_Tk v_start)) := by
  intro f_A f_A0 Q_k φ₁
  have hint : matCLM f_A (R.D φ₁) = R.D (f_A0 φ₁) := by
    have h := congrArg (fun T => T φ₁) (core_func_intertwining sd R.D R.hD_align f)
    simpa [f_A, f_A0] using h.symm
  have hQ_recov : matCLM (Q_k * f_Tk) v_start = R.D (R.Φ_k (matCLM f_Tk v_start)) := by
    dsimp only [Q_k, LiftedRealization.Φ_k]
    rw [← matCLM_comp, ← matCLM_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← R.hD_recov]
    rfl
  rw [hint, hQ_recov, map_sub, map_sub]
  abel

end MatrixFunctionSplit

section FreeTailOperator

/-- Scalar Hilbert space `ℓ²(ℕ, ℝ)` for a single Jacobi tail chain. -/
abbrev ScalarSeq := lp (fun _ : ℕ => ℝ) 2

/-- Scalar unilateral left shift `(S x)_n = x_{n+1}` on `ℓ²(ℕ, ℝ)`. -/
def scalarLeftShift : ScalarSeq →L[ℝ] ScalarSeq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), by
        change Memℓp _ 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
        exact (summable_nat_add_iff 1).mpr hx⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖(⟨fun n => x (n + 1), by
          change Memℓp _ 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          exact (summable_nat_add_iff 1).mpr
            ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2)⟩ : ScalarSeq)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h1 : ‖(⟨fun n => x (n + 1), by
            change Memℓp _ 2
            rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
            exact (summable_nat_add_iff 1).mpr
              ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2)⟩ : ScalarSeq)‖ ^ 2 =
            ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (⟨fun n => x (n + 1), by
              change Memℓp _ 2
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
              exact (summable_nat_add_iff 1).mpr
                ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2)⟩ : ScalarSeq)
          simpa using this
        have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
          simpa using this
        have hsum : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
          have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
          simpa using hx
        rw [h1, h2, hsum.tsum_eq_zero_add]
        linarith [sq_nonneg ‖x 0‖]
      exact le_of_sq_le_sq hsq (norm_nonneg x))

/-- Scalar unilateral right shift `(S^* x)_0 = 0`, `(S^* x)_{n+1} = x_n` on `ℓ²(ℕ, ℝ)`. -/
def scalarRightShift : ScalarSeq →L[ℝ] ScalarSeq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => match n with | 0 => 0 | k + 1 => x k, by
        change Memℓp _ 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
        exact (summable_nat_add_iff 1).mp (by simpa using hx)⟩
      map_add' := fun x y => lp.ext (funext fun n => by
        change (match n with | 0 => (0 : ℝ) | k + 1 => (x + y) k) =
          (match n with | 0 => (0 : ℝ) | k + 1 => x k) + (match n with | 0 => (0 : ℝ) | k + 1 => y k)
        cases n <;> simp)
      map_smul' := fun c x => lp.ext (funext fun n => by
        change (match n with | 0 => (0 : ℝ) | k + 1 => (c • x) k) =
          c * (match n with | 0 => (0 : ℝ) | k + 1 => x k)
        cases n <;> simp) }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖(⟨fun n => match n with | 0 => 0 | k + 1 => x k, by
          change Memℓp _ 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
          exact (summable_nat_add_iff 1).mp (by simpa using hx)⟩ : ScalarSeq)‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ‖(⟨fun n => match n with | 0 => 0 | k + 1 => x k, by
            change Memℓp _ 2
            rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
            have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
            exact (summable_nat_add_iff 1).mp (by simpa using hx)⟩ : ScalarSeq)‖ ^ 2 =
            ∑' n : ℕ, ‖(match n with | 0 => (0 : ℝ) | k + 1 => x k)‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (⟨fun n => match n with | 0 => 0 | k + 1 => x k, by
              change Memℓp _ 2
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
              have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
              exact (summable_nat_add_iff 1).mp (by simpa using hx)⟩ : ScalarSeq)
          simpa using this
        have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
          simpa using this
        have hsum : Summable (fun n : ℕ => ‖(match n with | 0 => (0 : ℝ) | k + 1 => x k)‖ ^ 2) := by
          have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
          exact (summable_nat_add_iff 1).mp (by simpa using hx)
        rw [h1, h2, hsum.tsum_eq_zero_add]
        simp
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

/-- Standard basis vector `e_k` in `ScalarSeq = ℓ²(ℕ, ℝ)`. -/
def scalarBasis (k : ℕ) : ScalarSeq :=
  ⟨fun n => if n = k then 1 else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    have hne : n ≠ k := by simpa using hn
    simp [hne]⟩

lemma scalarBasis_apply (k n : ℕ) : scalarBasis k n = if n = k then 1 else 0 := rfl

lemma scalarBasis_inner (j k : ℕ) :
    ⟪scalarBasis j, scalarBasis k⟫_ℝ = if j = k then 1 else 0 := by
  rw [lp.inner_eq_tsum, tsum_eq_single j]
  · simp only [scalarBasis_apply, ↓reduceIte]
    by_cases h : j = k
    · simp [h]
    · simp [h]
  · intro n hn; simp [scalarBasis_apply, hn]

/-- Free-tail Jacobi operator `T_tail = ½ (S + S^*)` on `ℓ²(ℕ, ℝ)` (§3, p. 5). -/
def freeTailOp : ScalarSeq →L[ℝ] ScalarSeq :=
  (1 / 2 : ℝ) • (scalarLeftShift + scalarRightShift)

lemma freeTailOp_apply_zero (x : ScalarSeq) :
    freeTailOp x 0 = (1 / 2 : ℝ) * x 1 := by
  change (1 / 2 : ℝ) * (x 1 + 0) = (1 / 2 : ℝ) * x 1; ring

lemma freeTailOp_apply_succ (x : ScalarSeq) (n : ℕ) :
    freeTailOp x (n + 1) = (1 / 2 : ℝ) * (x (n + 2) + x n) := rfl

lemma scalarLeftShift_inner (x y : ScalarSeq) :
    ⟪scalarLeftShift x, y⟫_ℝ = ⟪x, scalarRightShift y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => ⟪x n, scalarRightShift y n⟫_ℝ) := by
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
    have hy := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (scalarRightShift y).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
    refine Summable.of_norm_bounded (g := fun n => ‖x n‖ ^ 2 + ‖scalarRightShift y n‖ ^ 2)
      (hx.add hy) fun n => ?_
    calc ‖⟪x n, scalarRightShift y n⟫_ℝ‖
        ≤ ‖x n‖ * ‖scalarRightShift y n‖ := norm_inner_le_norm _ _
      _ ≤ ‖x n‖ ^ 2 + ‖scalarRightShift y n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x n‖ - ‖scalarRightShift y n‖)]
  rw [hsum.tsum_eq_zero_add]
  have h0 : ⟪x 0, scalarRightShift y 0⟫_ℝ = 0 := by
    change ⟪x 0, (0 : ℝ)⟫_ℝ = 0; simp
  rw [h0, zero_add]
  rfl

lemma freeTailOp_selfAdj (x y : ScalarSeq) :
    ⟪freeTailOp x, y⟫_ℝ = ⟪x, freeTailOp y⟫_ℝ := by
  have hR : ⟪scalarRightShift x, y⟫_ℝ = ⟪x, scalarLeftShift y⟫_ℝ := by
    rw [real_inner_comm, ← scalarLeftShift_inner, real_inner_comm]
  simp only [freeTailOp, smul_apply, add_apply,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real]
  rw [scalarLeftShift_inner x y, hR]
  ring

lemma freeTailOp_norm_le_one : ‖freeTailOp‖ ≤ 1 := by
  have hL : ‖scalarLeftShift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hR : ‖scalarRightShift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  dsimp only [freeTailOp]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * ‖scalarLeftShift + scalarRightShift‖
      ≤ (1 / 2 : ℝ) * (‖scalarLeftShift‖ + ‖scalarRightShift‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by linarith
    _ = 1 := by norm_num

/-- Helper: finitely supported vector in `ScalarSeq` from a function `f : ℕ → ℝ` supported on `< n`. -/
private def finSeq (n : ℕ) (f : ℕ → ℝ) : ScalarSeq :=
  ⟨fun k => if k < n then f k else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
    have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [hnot]⟩

private lemma finSeq_apply (n : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    finSeq n f k = if k < n then f k else 0 := rfl

private lemma finSeq_norm_sq (n : ℕ) (f : ℕ → ℝ) :
    ‖finSeq n f‖ ^ 2 = ∑ k ∈ Finset.range n, (f k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (finSeq n f)
  have h2 : ‖finSeq n f‖ ^ 2 = ∑' k : ℕ, ‖finSeq n f k‖ ^ 2 := by simpa using h
  rw [h2, tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    simp [finSeq_apply, hlt, sq_abs]
  · intro k hk
    have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [finSeq_apply, hnot]

/-- **Section 3 (p. 5)**: Exact operator norm `‖T_tail‖ = 1` via explicit plateau Rayleigh quotients. -/
theorem freeTailOp_norm_eq_one : ‖freeTailOp‖ = 1 := by
  apply le_antisymm freeTailOp_norm_le_one
  by_contra hlt; push Not at hlt
  have hgap : 0 < 1 - ‖freeTailOp‖ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖freeTailOp‖))
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hn; linarith [div_pos zero_lt_one hgap]
  set u := finSeq n (fun _ => 1)
  have hu_sq : ‖u‖ ^ 2 = (n : ℝ) := by
    rw [finSeq_norm_sq]; simp
  have hinner : ⟪u, freeTailOp u⟫_ℝ = (n : ℝ) - 1 := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range n)]
    · have hterm : ∀ k ∈ Finset.range n,
          ⟪u k, freeTailOp u k⟫_ℝ =
            (if k + 1 < n then (1 / 2 : ℝ) else 0) + (if 0 < k then (1 / 2 : ℝ) else 0) := by
        intro k hk
        have hlt : k < n := Finset.mem_range.mp hk
        rw [show u k = 1 by simp [u, finSeq_apply, hlt], real_inner_eq_re_inner]
        cases k with
        | zero =>
          simp only [Nat.not_lt_zero, ↓reduceIte, add_zero, zero_add]
          rw [freeTailOp_apply_zero]; simp [u, finSeq_apply]
        | succ m =>
          simp only [Nat.zero_lt_succ, ↓reduceIte]
          rw [freeTailOp_apply_succ]
          have hm : m < n := by omega
          simp [u, finSeq_apply, hm]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range n, (if k + 1 < n then (1 / 2 : ℝ) else 0) = ((n : ℝ) - 1) / 2 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_succ]
          have hinit : ∑ k ∈ Finset.range m, (if k + 1 < m + 1 then (1 / 2 : ℝ) else 0) = (m : ℝ) / 2 := by
            have : ∀ k ∈ Finset.range m, (if k + 1 < m + 1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
              intro k hk; have := Finset.mem_range.mp hk; simp [show k + 1 < m + 1 by omega]
            rw [Finset.sum_congr rfl this]; simp [div_eq_mul_inv]
          rw [hinit]; simp
      have hs2 : ∑ k ∈ Finset.range n, (if 0 < k then (1 / 2 : ℝ) else 0) = ((n : ℝ) - 1) / 2 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_succ']
          have hinit : ∑ k ∈ Finset.range m, (if 0 < k + 1 then (1 / 2 : ℝ) else 0) = (m : ℝ) / 2 := by
            simp [div_eq_mul_inv]
          rw [hinit]; simp
      rw [hs1, hs2]; ring
    · intro k hk
      have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
      have h0 : u k = 0 := by simp [u, finSeq_apply, hnot]
      rw [h0, inner_zero_left]
  have hle : ⟪u, freeTailOp u⟫_ℝ ≤ ‖freeTailOp‖ * ‖u‖ ^ 2 := by
    calc ⟪u, freeTailOp u⟫_ℝ ≤ ‖u‖ * ‖freeTailOp u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖freeTailOp‖ * ‖u‖) := mul_le_mul_of_nonneg_left (freeTailOp.le_opNorm u) (norm_nonneg u)
      _ = ‖freeTailOp‖ * ‖u‖ ^ 2 := by ring
  rw [hinner, hu_sq] at hle
  have hgt : 1 < (1 - ‖freeTailOp‖) * (n : ℝ) := (div_lt_iff₀ hgap).mp hn |>.trans_eq (mul_comm _ _)
  linarith

/-- Explicit approximate eigenvector sequence for `freeTailOp` at any `t ∈ [-1, 1]`:
for every `ε > 0`, there exists a nonzero finite-support vector `w` with `‖(T_tail - t I) w‖ < ε ‖w‖`. -/
lemma freeTailOp_approx_eig (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∃ w : ScalarSeq, w ≠ 0 ∧
      ‖(freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ < ε * ‖w‖ := by
  intro ε hε
  by_cases ht1 : t = 1
  · -- At `t = 1`, use constant plateau `w_n = 1_{< n}`: `‖(T - I) w_n‖² = 1/4 + 1/4 + 1/4 = 3/4`!
    subst ht1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
    set m := max n 2
    set w := finSeq m (fun _ => 1)
    have hm2 : 2 ≤ m := le_max_right _ _
    have hm_gt : 1 / ε ^ 2 < (m : ℝ) := lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_left _ _))
    have hw_sq : ‖w‖ ^ 2 = (m : ℝ) := by rw [finSeq_norm_sq]; simp
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); linarith
    have hres_sq : ‖(freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 ≤ 1 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w)
      have h2 : ‖(freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 =
          ∑' k : ℕ, ‖((freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 := by
        simpa using h
      rw [h2, tsum_eq_sum (s := Finset.range (m + 1))]
      · have hval : ∀ k ∈ Finset.range (m + 1),
            ‖((freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 =
              if k = 0 then (1 / 4 : ℝ)
              else if k = m - 1 then (1 / 4 : ℝ)
              else if k = m then (1 / 4 : ℝ)
              else 0 := by
          intro k hk
          have hle_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
          cases k with
          | zero =>
            rw [freeTailOp_apply_zero]
            simp [w, finSeq_apply, show (0 : ℕ) < m by omega, show (1 : ℕ) < m by omega]; norm_num
          | succ j =>
            rw [freeTailOp_apply_succ]
            by_cases hj1 : j + 1 = m - 1
            · simp only [w, finSeq_apply, show j < m by omega, show j + 1 < m by omega,
                show ¬ (j + 2 < m) by omega, ↓reduceIte]
              simp [hj1]; norm_num
            · by_cases hj2 : j + 1 = m
              · simp only [w, finSeq_apply, show j < m by omega, show ¬ (j + 1 < m) by omega,
                  show ¬ (j + 2 < m) by omega, ↓reduceIte]
                simp [hj2]; norm_num
              · have hlt2 : j + 2 < m := by omega
                have hlt1 : j + 1 < m := by omega
                have hlt0 : j < m := by omega
                simp only [w, finSeq_apply, hlt0, hlt1, hlt2, ↓reduceIte]
                simp [hj1, hj2]; norm_num
        rw [Finset.sum_congr rfl hval]
        have hsum_le : ∑ k ∈ Finset.range (m + 1),
            (if k = 0 then (1 / 4 : ℝ) else if k = m - 1 then 1 / 4 else if k = m then 1 / 4 else 0) ≤
            (1 / 4 : ℝ) + 1 / 4 + 1 / 4 := by
          have hpt : ∀ k : ℕ,
              (if k = 0 then (1 / 4 : ℝ) else if k = m - 1 then 1 / 4 else if k = m then 1 / 4 else 0) ≤
              (if k = 0 then (1 / 4 : ℝ) else 0) + (if k = m - 1 then 1 / 4 else 0) +
                (if k = m then 1 / 4 else 0) := fun k => by split_ifs <;> norm_num
          calc ∑ k ∈ Finset.range (m + 1), _
              ≤ ∑ k ∈ Finset.range (m + 1), ((if k = 0 then (1 / 4 : ℝ) else 0) +
                  (if k = m - 1 then 1 / 4 else 0) + (if k = m then 1 / 4 else 0)) :=
                Finset.sum_le_sum fun k _ => hpt k
            _ = (1 / 4 : ℝ) + 1 / 4 + 1 / 4 := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                simp [Finset.mem_range, show 0 < m + 1 by omega, show m - 1 < m + 1 by omega]
        linarith
      · intro k hk
        have hgt : m < k := by
          have : ¬ k < m + 1 := by simpa [Finset.mem_range] using hk
          omega
        simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        cases k with
        | zero => omega
        | succ j =>
          rw [freeTailOp_apply_succ]
          simp [w, finSeq_apply, show ¬ (j < m) by omega, show ¬ (j + 1 < m) by omega,
            show ¬ (j + 2 < m) by omega]
    refine ⟨w, hw0, ?_⟩
    have hsq : ‖(freeTailOp - (1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 < (ε * ‖w‖) ^ 2 := by
      rw [mul_pow, hw_sq]
      have h1 : 1 < ε ^ 2 * (m : ℝ) := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm_gt |>.trans_eq (mul_comm _ _)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hε.le (norm_nonneg w)) hsq
  · by_cases htm1 : t = -1
    · -- At `t = -1`, use alternating plateau `w_n(k) = (-1)^k 1_{< n}`!
      subst htm1
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
      set m := max n 2
      set w := finSeq m (fun k => (-1 : ℝ) ^ k)
      have hm2 : 2 ≤ m := le_max_right _ _
      have hm_gt : 1 / ε ^ 2 < (m : ℝ) := lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_left _ _))
      have hw_sq : ‖w‖ ^ 2 = (m : ℝ) := by
        rw [finSeq_norm_sq]
        have : ∀ k ∈ Finset.range m, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k _ => by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [Finset.sum_congr rfl this]; simp
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq
        have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); linarith
      have hres_sq : ‖(freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 ≤ 1 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w)
        have h2 : ‖(freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 =
            ∑' k : ℕ, ‖((freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 := by
          simpa using h
        rw [h2, tsum_eq_sum (s := Finset.range (m + 1))]
        · have hval : ∀ k ∈ Finset.range (m + 1),
              ‖((freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 ≤
                (if k = 0 then (1 / 4 : ℝ) else 0) + (if k = m - 1 then 1 / 4 else 0) +
                  (if k = m then 1 / 4 else 0) := by
            intro k hk
            have hle_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            change ‖freeTailOp w k - (-1 : ℝ) * w k‖ ^ 2 ≤ _
            have hsq_m1 : ∀ r : ℕ, ((-1 : ℝ) ^ r) ^ 2 = 1 := fun r => by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            cases k with
            | zero =>
              rw [freeTailOp_apply_zero]
              simp only [w, finSeq_apply, show (0 : ℕ) < m by omega, show (1 : ℕ) < m by omega,
                ↓reduceIte, pow_zero, pow_one]
              have hne1 : (0 : ℕ) ≠ m - 1 := by omega
              have hne2 : (0 : ℕ) ≠ m := by omega
              simp [hne1, hne2]; norm_num
            | succ j =>
              rw [freeTailOp_apply_succ]
              by_cases hj1 : j + 1 = m - 1
              · simp only [w, finSeq_apply, show j < m by omega, show j + 1 < m by omega,
                  show ¬ (j + 2 < m) by omega, ↓reduceIte]
                have hcalc : (1 / 2 : ℝ) * (0 + (-1 : ℝ) ^ j) - -1 * (-1 : ℝ) ^ (j + 1) =
                    -(1 / 2 : ℝ) * (-1 : ℝ) ^ j := by rw [pow_succ]; ring
                rw [hcalc, Real.norm_eq_abs, sq_abs, mul_pow, hsq_m1 j]
                simp only [hj1, ↓reduceIte]; split_ifs <;> norm_num
              · by_cases hj2 : j + 1 = m
                · simp only [w, finSeq_apply, show j < m by omega, show ¬ (j + 1 < m) by omega,
                    show ¬ (j + 2 < m) by omega, ↓reduceIte]
                  have hcalc : (1 / 2 : ℝ) * (0 + (-1 : ℝ) ^ j) - -1 * 0 =
                      (1 / 2 : ℝ) * (-1 : ℝ) ^ j := by ring
                  rw [hcalc, Real.norm_eq_abs, sq_abs, mul_pow, hsq_m1 j]
                  simp only [hj2, ↓reduceIte]; split_ifs <;> norm_num
                · have hlt2 : j + 2 < m := by omega
                  have hlt1 : j + 1 < m := by omega
                  have hlt0 : j < m := by omega
                  simp only [w, finSeq_apply, hlt0, hlt1, hlt2, ↓reduceIte]
                  have hcalc : (1 / 2 : ℝ) * ((-1 : ℝ) ^ (j + 2) + (-1 : ℝ) ^ j) -
                      -1 * (-1 : ℝ) ^ (j + 1) = 0 := by rw [pow_succ, pow_succ]; ring
                  rw [hcalc]; split_ifs <;> norm_num
          calc ∑ k ∈ Finset.range (m + 1), _
              ≤ ∑ k ∈ Finset.range (m + 1), ((if k = 0 then (1 / 4 : ℝ) else 0) +
                  (if k = m - 1 then 1 / 4 else 0) + (if k = m then 1 / 4 else 0)) :=
                Finset.sum_le_sum hval
            _ = (1 / 4 : ℝ) + 1 / 4 + 1 / 4 := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                simp [Finset.mem_range, show 0 < m + 1 by omega, show m - 1 < m + 1 by omega]
            _ ≤ 1 := by norm_num
        · intro k hk
          have hgt : m < k := by
            have : ¬ k < m + 1 := by simpa [Finset.mem_range] using hk
            omega
          change ‖freeTailOp w k - (-1 : ℝ) * w k‖ ^ 2 = 0
          cases k with
          | zero => omega
          | succ j =>
            rw [freeTailOp_apply_succ]
            simp [w, finSeq_apply, show ¬ (j < m) by omega, show ¬ (j + 1 < m) by omega,
              show ¬ (j + 2 < m) by omega]
      refine ⟨w, hw0, ?_⟩
      have hsq : ‖(freeTailOp - (-1 : ℝ) • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 < (ε * ‖w‖) ^ 2 := by
        rw [mul_pow, hw_sq]
        have h1 : 1 < ε ^ 2 * (m : ℝ) := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm_gt |>.trans_eq (mul_comm _ _)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hε.le (norm_nonneg w)) hsq
    · -- Interior `t ∈ (-1, 1)`: write `t = cos θ` with `θ = arccos t ∈ (0, π)` and `sin θ > 0`,
      -- use truncated sine wave `w_m(k) = sin((k + 1) θ)` for `k < m`!
      set θ : ℝ := Real.arccos t
      have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
      have hsin_pos : 0 < Real.sin θ := by
        have h1 : 0 < 1 - t ^ 2 := by
          have ht_gt : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm htm1)
          have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
          nlinarith
        rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr h1
      -- Exact algebraic identity: for `a² + b² = 1` and `s² + t² = 1`,
      -- `a² + (a t + b s)² = 1 + t (t (a² - b²) + 2 a b s)` with `(t (a² - b²) + 2 a b s)² ≤ 1`,
      -- giving `1 - |t| ≤ sin²((k + 1) θ) + sin²((k + 2) θ)` for every `k : ℕ`!
      have hpair_lb : ∀ k : ℕ, 1 - |t| ≤
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) ^ 2 + Real.sin (((k + 2 : ℕ) : ℝ) * θ) ^ 2 := by
        intro k
        have hadd : Real.sin (((k + 2 : ℕ) : ℝ) * θ) =
            Real.sin (((k + 1 : ℕ) : ℝ) * θ) * t +
            Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
          have : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
          rw [this, Real.sin_add, hcos]
        rw [hadd]
        set a := Real.sin (((k + 1 : ℕ) : ℝ) * θ)
        set b := Real.cos (((k + 1 : ℕ) : ℝ) * θ)
        set s := Real.sin θ
        have hab : a ^ 2 + b ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        have hst : s ^ 2 + t ^ 2 = 1 := by rw [← hcos]; exact Real.sin_sq_add_cos_sq θ
        have hsum_eq : a ^ 2 + (a * t + b * s) ^ 2 = 1 + t * (t * (a ^ 2 - b ^ 2) + 2 * a * b * s) := by
          linear_combination b ^ 2 * hst + hab
        have hcs : (t * (a ^ 2 - b ^ 2) + 2 * a * b * s) ^ 2 +
            (s * (a ^ 2 - b ^ 2) - 2 * a * b * t) ^ 2 = 1 := by
          have h1 : (t * (a ^ 2 - b ^ 2) + 2 * a * b * s) ^ 2 +
              (s * (a ^ 2 - b ^ 2) - 2 * a * b * t) ^ 2 =
              (s ^ 2 + t ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by ring
          rw [h1, hst, hab]; ring
        have hq_le : |t * (a ^ 2 - b ^ 2) + 2 * a * b * s| ≤ 1 := by
          have hsq : (t * (a ^ 2 - b ^ 2) + 2 * a * b * s) ^ 2 ≤ 1 ^ 2 := by
            linarith [sq_nonneg (s * (a ^ 2 - b ^ 2) - 2 * a * b * t)]
          exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) zero_le_one
        have hprod : -|t| ≤ t * (t * (a ^ 2 - b ^ 2) + 2 * a * b * s) := by
          have h1 : |t * (t * (a ^ 2 - b ^ 2) + 2 * a * b * s)| ≤ |t| := by
            rw [abs_mul]; calc |t| * |t * (a ^ 2 - b ^ 2) + 2 * a * b * s|
                ≤ |t| * 1 := mul_le_mul_of_nonneg_left hq_le (abs_nonneg t)
              _ = |t| := mul_one _
          linarith [(abs_le.mp h1).1]
        linarith
      have hgap : 0 < 1 - |t| := by
        have ht_gt : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm htm1)
        have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
        rw [sub_pos, abs_lt]; exact ⟨ht_gt, ht_lt⟩
      obtain ⟨p0, hp0⟩ := exists_nat_gt (1 / (ε ^ 2 * (1 - |t|)))
      set p := max p0 1
      set m := 2 * p
      have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      have hm2 : 2 ≤ m := by omega
      have hp_gt : 1 / (ε ^ 2 * (1 - |t|)) < (p : ℝ) :=
        lt_of_lt_of_le hp0 (Nat.cast_le.mpr (le_max_left _ _))
      set w := finSeq m (fun k => Real.sin (((k + 1 : ℕ) : ℝ) * θ))
      have hw_lb : (p : ℝ) * (1 - |t|) ≤ ‖w‖ ^ 2 := by
        rw [finSeq_norm_sq]
        have hpair_sum : ∀ q : ℕ, (q : ℝ) * (1 - |t|) ≤
            ∑ k ∈ Finset.range (2 * q), Real.sin (((k + 1 : ℕ) : ℝ) * θ) ^ 2 := by
          intro q; induction q with
          | zero => simp
          | succ q ih =>
            rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ]
            have hp_q := hpair_lb (2 * q)
            push_cast at ih hp_q ⊢
            have h1 : (2 * (q : ℝ) + 1 + 1) = (2 * (q : ℝ) + 2) := by ring
            rw [h1]; linarith
        exact hpair_sum p
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hw_lb
        have : (0 : ℝ) < (p : ℝ) * (1 - |t|) := mul_pos (Nat.cast_pos.mpr hp_pos) hgap
        linarith
      -- Residual `‖(T_tail - t I) w‖² ≤ 1/2`: every interior coordinate vanishes identically!
      have hres_sq : ‖(freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 ≤ 1 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w)
        have h2 : ‖(freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 =
            ∑' k : ℕ, ‖((freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 := by
          simpa using h
        rw [h2, tsum_eq_sum (s := Finset.range (m + 1))]
        · have hval : ∀ k ∈ Finset.range (m + 1),
              ‖((freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) k‖ ^ 2 ≤
                (if k = m - 1 then (1 / 4 : ℝ) else 0) + (if k = m then 1 / 4 else 0) := by
            intro k hk
            have hle_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            change ‖freeTailOp w k - t * w k‖ ^ 2 ≤ _
            have hsin_rec : ∀ r : ℕ,
                (1 / 2 : ℝ) * (Real.sin (((r + 2 : ℕ) : ℝ) * θ) + Real.sin ((r : ℝ) * θ)) =
                t * Real.sin (((r + 1 : ℕ) : ℝ) * θ) := fun r => by
              have h1 : (((r + 2 : ℕ) : ℝ) * θ) = (((r + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
              have h2 : ((r : ℝ) * θ) = (((r + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
              rw [h1, h2, Real.sin_add, Real.sin_sub, hcos]; ring
            cases k with
            | zero =>
              rw [freeTailOp_apply_zero]
              simp only [w, finSeq_apply, show (0 : ℕ) < m by omega, show (1 : ℕ) < m by omega,
                ↓reduceIte]
              have h0 := hsin_rec 0
              simp only [Nat.zero_add, Nat.cast_zero, zero_mul, Real.sin_zero, add_zero] at h0
              have hdiff : (1 / 2 : ℝ) * Real.sin (((1 + 1 : ℕ) : ℝ) * θ) -
                  t * Real.sin (((0 + 1 : ℕ) : ℝ) * θ) = 0 := by linarith
              rw [hdiff, norm_zero, zero_pow two_ne_zero]
              split_ifs <;> norm_num
            | succ j =>
              rw [freeTailOp_apply_succ]
              by_cases hj1 : j + 1 = m - 1
              · simp only [w, finSeq_apply, show j < m by omega, show j + 1 < m by omega,
                  show ¬ (j + 2 < m) by omega, ↓reduceIte]
                have hrec := hsin_rec (j + 1)
                have hdiff : (1 / 2 : ℝ) * (0 + Real.sin (((j + 1 : ℕ) : ℝ) * θ)) -
                    t * Real.sin (((j + 1 + 1 : ℕ) : ℝ) * θ) =
                    -(1 / 2 : ℝ) * Real.sin (((j + 3 : ℕ) : ℝ) * θ) := by
                  have : j + 1 + 2 = j + 3 := by omega
                  rw [this] at hrec; linarith
                rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow]
                have hsle : Real.sin (((j + 3 : ℕ) : ℝ) * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
                simp only [hj1, ↓reduceIte]; split_ifs <;> nlinarith
              · by_cases hj2 : j + 1 = m
                · simp only [w, finSeq_apply, show j < m by omega, show ¬ (j + 1 < m) by omega,
                    show ¬ (j + 2 < m) by omega, ↓reduceIte]
                  have hdiff : (1 / 2 : ℝ) * (0 + Real.sin (((j + 1 : ℕ) : ℝ) * θ)) - t * 0 =
                      (1 / 2 : ℝ) * Real.sin (((j + 1 : ℕ) : ℝ) * θ) := by ring
                  rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow]
                  simp only [hj2, ↓reduceIte]
                  have hsle : Real.sin ((m : ℝ) * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
                  split_ifs <;> nlinarith
                · have hlt2 : j + 2 < m := by omega
                  have hlt1 : j + 1 < m := by omega
                  have hlt0 : j < m := by omega
                  simp only [w, finSeq_apply, hlt0, hlt1, hlt2, ↓reduceIte]
                  have hrec := hsin_rec (j + 1)
                  have hdiff : (1 / 2 : ℝ) * (Real.sin (((j + 2 + 1 : ℕ) : ℝ) * θ) +
                      Real.sin (((j + 1 : ℕ) : ℝ) * θ)) -
                      t * Real.sin (((j + 1 + 1 : ℕ) : ℝ) * θ) = 0 := by
                    have : j + 1 + 2 = j + 2 + 1 := by omega
                    rw [this] at hrec; linarith
                  rw [hdiff, norm_zero, zero_pow two_ne_zero]; simp [hj1, hj2]
          calc ∑ k ∈ Finset.range (m + 1), _
              ≤ ∑ k ∈ Finset.range (m + 1),
                  ((if k = m - 1 then (1 / 4 : ℝ) else 0) + (if k = m then 1 / 4 else 0)) :=
                Finset.sum_le_sum hval
            _ = (1 / 4 : ℝ) + 1 / 4 := by
                rw [Finset.sum_add_distrib]
                simp [Finset.mem_range, show m - 1 < m + 1 by omega]
            _ ≤ 1 := by norm_num
        · intro k hk
          have hgt : m < k := by
            have : ¬ k < m + 1 := by simpa [Finset.mem_range] using hk
            omega
          change ‖freeTailOp w k - t * w k‖ ^ 2 = 0
          cases k with
          | zero => omega
          | succ j =>
            rw [freeTailOp_apply_succ]
            simp [w, finSeq_apply, show ¬ (j < m) by omega, show ¬ (j + 1 < m) by omega,
              show ¬ (j + 2 < m) by omega]
      refine ⟨w, hw0, ?_⟩
      have hsq : ‖(freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w‖ ^ 2 < (ε * ‖w‖) ^ 2 := by
        rw [mul_pow]
        have h1 : 1 < ε ^ 2 * ((p : ℝ) * (1 - |t|)) := by
          have := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hε) hgap)).mp hp_gt
          linarith
        have h2 : ε ^ 2 * ((p : ℝ) * (1 - |t|)) ≤ ε ^ 2 * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw_lb (sq_nonneg ε)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hε.le (norm_nonneg w)) hsq

/-- **Section 3 (p. 5)**: Exact real spectrum `spectrum ℝ freeTailOp = [-1, 1]`. -/
theorem freeTailOp_spectrum_eq_Icc : spectrum ℝ freeTailOp = Set.Icc (-1 : ℝ) 1 := by
  ext t
  constructor
  · intro ht
    by_contra hnot
    have hgt : 1 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
    have hsmall : ‖t⁻¹ • freeTailOp‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖freeTailOp‖ ≤ |t|⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left freeTailOp_norm_le_one (inv_nonneg.mpr (abs_nonneg t))
        _ = |t|⁻¹ := mul_one _
        _ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr hgt
    have hu1 : IsUnit (1 - t⁻¹ • freeTailOp) := (Units.oneSub (t⁻¹ • freeTailOp) hsmall).isUnit
    have hu_t : IsUnit (t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) :=
      ⟨⟨t • 1, t⁻¹ • 1, by ext1 x; simp [smul_smul, inv_mul_cancel₀ ht_ne],
        by ext1 x; simp [smul_smul, mul_inv_cancel₀ ht_ne]⟩, rfl⟩
    have hfac : Algebra.algebraMap ℝ (ScalarSeq →L[ℝ] ScalarSeq) t - freeTailOp =
        (t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) * (1 - t⁻¹ • freeTailOp) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one]
      congr 1; ext1 x; simp [smul_smul, inv_mul_cancel₀ ht_ne]
    rw [spectrum.mem_iff] at ht
    exact ht (hfac ▸ hu_t.mul hu1)
  · intro ht
    exact mem_spectrum_of_approx_eig freeTailOp t (freeTailOp_approx_eig t ht)

/-- Helper: exact trigonometric orthogonality `∫_0^π sin((k + 1) θ) sin θ dθ = if k = 0 then π / 2 else 0`. -/
private lemma integral_sin_mul_sin_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
      if k = 0 then Real.pi / 2 else 0 := by
  have hprod : ∀ θ : ℝ, Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
      (1 / 2 : ℝ) * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := fun θ => by
    have h1 : ((k : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
    have h2 : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hcos_int : ∀ m : ℕ, m ≠ 0 → ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x => (m : ℝ) * x) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 := (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const (m : ℝ)
      simpa [mul_div_cancel_right₀ _ hm_ne] using h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sin_nat_mul_pi]
  have hint_sub : ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k + 2 : ℕ) : ℝ) * θ)) :=
    intervalIntegral.integral_sub
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hint_sub, hcos_int (k + 2) (by omega), sub_zero]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · rw [hcos_int k hk]; simp [hk]

/-- **Section 3 (p. 5)**: Exact Chebyshev-II / semicircle spectral moment representation of
`freeTailOp` on every basis vector `e_k` and every power `n : ℕ`:
`⟪e_k, T_tail^n e_0⟫ = (2 / π) ∫_0^π (cos θ)^n sin((k + 1) θ) sin θ dθ`.
In particular (at `k = 0`), the scalar spectral measure of `e_0` is the semicircle AC measure
`(2 / π) √(1 - t²) dt` on `[-1, 1]`! -/
theorem freeTailOp_semicircle_moments (n k : ℕ) :
    ⟪scalarBasis k, (freeTailOp ^ n) (scalarBasis 0)⟫_ℝ =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ) ^ n * Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul]
    rw [scalarBasis_inner, integral_sin_mul_sin_pi k]
    by_cases hk : k = 0
    · subst hk; simp [Real.pi_ne_zero]
    · simp [hk]
  | succ n ih =>
    have hstep : ⟪scalarBasis k, (freeTailOp ^ (n + 1)) (scalarBasis 0)⟫_ℝ =
        ⟪freeTailOp (scalarBasis k), (freeTailOp ^ n) (scalarBasis 0)⟫_ℝ := by
      rw [pow_succ', mul_apply_eq_comp, freeTailOp_selfAdj]
    rw [hstep]
    have hT_basis : freeTailOp (scalarBasis k) =
        (1 / 2 : ℝ) • scalarBasis (k + 1) +
        (if hk : 0 < k then (1 / 2 : ℝ) • scalarBasis (k - 1) else 0) := by
      refine lp.ext (funext fun j => ?_)
      cases j with
      | zero =>
        rw [freeTailOp_apply_zero]
        change (1 / 2 : ℝ) * scalarBasis k 1 =
          (1 / 2 : ℝ) * scalarBasis (k + 1) 0 +
            (if hk : 0 < k then (1 / 2 : ℝ) • scalarBasis (k - 1) else 0) 0
        by_cases hk : 0 < k
        · simp only [hk, ↓reduceDIte]
          change (1 / 2 : ℝ) * scalarBasis k 1 =
            (1 / 2 : ℝ) * scalarBasis (k + 1) 0 + (1 / 2 : ℝ) * scalarBasis (k - 1) 0
          simp only [scalarBasis_apply, Nat.zero_ne_add_one, ↓reduceIte]
          split_ifs <;> first | omega | ring
        · have hk0 : k = 0 := by omega
          subst hk0; simp [scalarBasis_apply]
      | succ j =>
        rw [freeTailOp_apply_succ]
        change (1 / 2 : ℝ) * (scalarBasis k (j + 2) + scalarBasis k j) =
          (1 / 2 : ℝ) * scalarBasis (k + 1) (j + 1) +
            (if hk : 0 < k then (1 / 2 : ℝ) • scalarBasis (k - 1) else 0) (j + 1)
        by_cases hk : 0 < k
        · simp only [hk, ↓reduceDIte]
          change (1 / 2 : ℝ) * (scalarBasis k (j + 2) + scalarBasis k j) =
            (1 / 2 : ℝ) * scalarBasis (k + 1) (j + 1) + (1 / 2 : ℝ) * scalarBasis (k - 1) (j + 1)
          simp only [scalarBasis_apply]
          split_ifs <;> first | omega | ring
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.not_lt_zero, ↓reduceDIte, lp.coeFn_zero, Pi.zero_apply, add_zero,
            scalarBasis_apply, show j + 2 ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> first | omega | ring
    rw [hT_basis, inner_add_left, inner_smul_left, RCLike.conj_to_real, ih (k + 1)]
    have htrig : ∀ θ : ℝ,
        (Real.cos θ) ^ (n + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
        (1 / 2 : ℝ) * ((Real.cos θ) ^ n * Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ) +
        (1 / 2 : ℝ) * ((Real.cos θ) ^ n * Real.sin ((k : ℝ) * θ) * Real.sin θ) := fun θ => by
      have h1 : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
      have h2 : ((k : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub, pow_succ']; ring
    simp_rw [htrig]
    have hint1 : IntervalIntegrable
        (fun θ => (1 / 2 : ℝ) * ((Real.cos θ) ^ n * Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ))
        volume 0 Real.pi :=
      (continuous_const.mul (((Real.continuous_cos.pow n).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        Real.continuous_sin)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun θ => (1 / 2 : ℝ) * ((Real.cos θ) ^ n * Real.sin ((k : ℝ) * θ) * Real.sin θ))
        volume 0 Real.pi :=
      (continuous_const.mul (((Real.continuous_cos.pow n).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        Real.continuous_sin)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceDIte, inner_smul_left, RCLike.conj_to_real, ih (k - 1)]
      have hkm1 : k - 1 + 1 = k := by omega
      rw [hkm1]; ring
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.not_lt_zero, ↓reduceDIte, inner_zero_left, add_zero, Nat.cast_zero, zero_mul,
        Real.sin_zero, mul_zero, zero_mul, intervalIntegral.integral_zero]
      ring

/-- **Corollary 3.3(ii) (p. 5)**: Exact semicircle endpoint inverse moments `C_μ = 2` at both
endpoints `σ = ±1`:
`(2 / π) ∫_0^π (1 - σ cos θ)⁻¹ sin² θ dθ = 2` (since `(1 - σ cos θ)⁻¹ sin² θ = 1 + σ cos θ`). -/
theorem freeTailOp_endpoint_inverse_moment (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (1 + σ * Real.cos θ) = 2 ∧
    ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (1 - σ * Real.cos θ)⁻¹ * (Real.sin θ) ^ 2 = 1 + σ * Real.cos θ := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => x + σ * Real.sin x) (1 + σ * Real.cos θ) θ := fun θ _ =>
      (hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).const_mul σ)
    have hint : IntervalIntegrable (fun θ => 1 + σ * Real.cos θ) volume 0 Real.pi :=
      (continuous_const.add (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, add_zero, sub_zero]
    field_simp [Real.pi_ne_zero]
  · intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcos_lt : |Real.cos θ| < 1 := by
      have hsq : Real.cos θ ^ 2 < 1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_pos_of_pos hsin_pos]
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa [sq_abs] using hsq)
    have hne : 1 - σ * Real.cos θ ≠ 0 := by
      have h1 : |σ * Real.cos θ| < 1 := by
        rw [abs_mul]; rcases hσ with rfl | rfl <;> simpa using hcos_lt
      linarith [(abs_lt.mp h1).2]
    have hsin_eq : Real.sin θ ^ 2 = (1 - σ * Real.cos θ) * (1 + σ * Real.cos θ) := by
      have := Real.sin_sq_add_cos_sq θ
      linear_combination this + Real.cos θ ^ 2 * hσ2
    rw [hsin_eq, inv_mul_cancel_left₀ hne]

/-- Embedding a scalar tail sequence `w : ScalarSeq` tensored with a physical vector `v ∈ ℝ^N`
onto the unused sheets `b ≥ m` of `SheetSpace N`. -/
private def tailTensorVec (m : ℕ) {N : ℕ} (w : ScalarSeq) (v : EuclideanSpace ℝ (Fin N)) :
    SheetSpace N :=
  ⟨fun b => if b < m then 0 else w (b - m) • v, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hw : Summable (fun k : ℕ => ‖w k‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← summable_nat_add_iff m]
    have heq : (fun k : ℕ => ‖(if k + m < m then (0 : EuclideanSpace ℝ (Fin N))
        else w (k + m - m) • v)‖ ^ 2) = fun k => ‖v‖ ^ 2 * ‖w k‖ ^ 2 := by
      ext k
      have hnot : ¬ k + m < m := by omega
      simp [hnot, norm_smul, mul_pow, mul_comm]
    rw [heq]; exact hw.mul_left (‖v‖ ^ 2)⟩

private lemma tailTensorVec_norm (m : ℕ) {N : ℕ} (w : ScalarSeq) (v : EuclideanSpace ℝ (Fin N)) :
    ‖tailTensorVec m w v‖ = ‖w‖ * ‖v‖ := by
  have hsq : ‖tailTensorVec m w v‖ ^ 2 = (‖w‖ * ‖v‖) ^ 2 := by
    rw [sheet_norm_sq_eq_tsum, mul_pow]
    have hw_sq : ‖w‖ ^ 2 = ∑' k : ℕ, ‖w k‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    have hsum_t : Summable (fun b : ℕ => ‖tailTensorVec m w v b‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (tailTensorVec m w v).2
    rw [← hsum_t.sum_add_tsum_nat_add m]
    have hinit : ∑ b ∈ Finset.range m, ‖tailTensorVec m w v b‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hlt : b < m := Finset.mem_range.mp hb
      change ‖(if b < m then (0 : EuclideanSpace ℝ (Fin N)) else w (b - m) • v)‖ ^ 2 = 0
      simp [hlt]
    rw [hinit, zero_add, hw_sq, ← tsum_mul_right]
    congr 1; ext k
    change ‖(if k + m < m then (0 : EuclideanSpace ℝ (Fin N)) else w (k + m - m) • v)‖ ^ 2 = _
    have hnot : ¬ k + m < m := by omega
    simp [hnot, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma tailCosine_on_tailTensorVec (m : ℕ) {N : ℕ} (w : ScalarSeq)
    (v : EuclideanSpace ℝ (Fin N)) :
    tailCosine m N (tailTensorVec m w v) = tailTensorVec m (freeTailOp w) v := by
  refine lp.ext (funext fun b => ?_)
  change (2⁻¹ : ℝ) • ((tailShift m N (tailTensorVec m w v)) b +
      (tailShiftAdj m N (tailTensorVec m w v)) b) =
    (if b < m then 0 else freeTailOp w (b - m) • v)
  rw [tailShift_apply, tailShiftAdj_apply]
  by_cases h1 : b < m
  · have hle : b ≤ m := h1.le
    simp [h1, hle]
  · by_cases h2 : b = m
    · subst h2
      simp only [lt_self_iff_false, le_refl, ↓reduceIte, add_zero, Nat.sub_self]
      change (2⁻¹ : ℝ) • (if b + 1 < b then 0 else w (b + 1 - b) • v) = freeTailOp w 0 • v
      have hnot : ¬ b + 1 < b := by omega
      simp only [hnot, ↓reduceIte, show b + 1 - b = 1 by omega, freeTailOp_apply_zero,
        smul_smul, one_div]
    · have hgt : m < b := by omega
      have hnotle : ¬ b ≤ m := by omega
      set k := b - m - 1
      have hbm : b - m = k + 1 := by omega
      simp only [h1, hnotle, ↓reduceIte, hbm, freeTailOp_apply_succ]
      change (2⁻¹ : ℝ) • ((if b + 1 < m then 0 else w (b + 1 - m) • v) +
          (if b - 1 < m then 0 else w (b - 1 - m) • v)) = _
      have hnot1 : ¬ b + 1 < m := by omega
      have hnot2 : ¬ b - 1 < m := by omega
      simp only [hnot1, hnot2, ↓reduceIte, show b + 1 - m = k + 2 by omega,
        show b - 1 - m = k by omega]
      rw [← add_smul, smul_smul, one_div]

/-- **Corollary 3.3(i) (p. 5, full spectrum equality)**:
For any finite head perturbation `Δ_opt` supported on sheets `< m` with `‖Δ_opt‖ ≤ α_opt` (`α_opt > 0`),
the exact uncoupled continuous-spectrum operator from `corollary_cont_spec_uncoupled`,
`A_cont = sheetMap A + sheetPadOp Δ_opt + α_opt • tailCosine m N`,
has exact real spectrum `spectrum ℝ A_cont = ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt)`! -/
theorem uncoupled_freeTail_spectrum_eq_Lambda {m N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (hproj_ne : ∀ i : Fin sd.s, sd.proj i ≠ 0)
    (Δ_opt : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    {α_opt : ℝ} (hα_pos : 0 < α_opt) (hΔ_norm : ‖Δ_opt‖ ≤ α_opt) :
    let A_cont : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetMap A + sheetPadOp Δ_opt + α_opt • tailCosine m N
    spectrum ℝ A_cont = ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) := by
  intro A_cont
  have hs_pos : 0 < sd.s := by
    by_contra h0; have hs0 : sd.s = 0 := by omega
    have h1 := congrFun (congrFun sd.hproj_sum ⟨0, hN⟩) ⟨0, hN⟩
    have h2 : (∑ i : Fin sd.s, sd.proj i) ⟨0, hN⟩ ⟨0, hN⟩ = 0 := by
      rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
    rw [h2, Matrix.one_apply_eq] at h1; norm_num at h1
  -- Total perturbation `P := sheetPadOp Δ_opt + α_opt • tailCosine m N` has `‖P‖ ≤ α_opt`
  have hP_norm : ‖sheetPadOp Δ_opt + α_opt • tailCosine m N‖ ≤ α_opt := by
    refine directSum_opNorm_le m (sheetPadOp Δ_opt) (α_opt • tailCosine m N) hα_pos.le ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [sheetPadOp]
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        tailProj_comp_sheetEmbed, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
    · dsimp only [sheetPadOp]
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        sheetEmbed_adjoint_comp_tailProj, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    · rw [ContinuousLinearMap.comp_smul, sheetEmbed_adjoint_comp_tailCosine, smul_zero]
    · ext1 x; simp [ContinuousLinearMap.smul_comp, tailCosine_comp_sheetEmbed]
    · rw [sheetPadOp_norm]; exact hΔ_norm
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      calc α_opt * ‖tailCosine m N‖ ≤ α_opt * 1 := mul_le_mul_of_nonneg_left (tailCosine_norm_le_one m N) hα_pos.le
        _ = α_opt := mul_one _
  ext μ
  constructor
  · -- `μ ∈ spectrum ℝ A_cont → μ ∈ ⋃ i, [λ_i - α_opt, λ_i + α_opt]` via Neumann-series invertibility
    intro hmem
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_Icc, not_exists, not_and_or, not_le] at hnot
    have hgt : ∀ i : Fin sd.s, α_opt < |μ - sd.lam i| := fun i => by
      rcases hnot i with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hne : ∀ i : Fin sd.s, μ - sd.lam i ≠ 0 := fun i heq => by
      have := hgt i; rw [heq, abs_zero] at this; linarith
    set R_mat : Matrix (Fin N) (Fin N) ℝ := ∑ i : Fin sd.s, (μ - sd.lam i)⁻¹ • sd.proj i
    set R0 : SheetSpace N →L[ℝ] SheetSpace N := sheetMap R_mat
    set P : SheetSpace N →L[ℝ] SheetSpace N := sheetPadOp Δ_opt + α_opt • tailCosine m N
    have hsub_mat : μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A =
        ∑ i : Fin sd.s, (μ - sd.lam i) • sd.proj i := by
      have h1 : μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A =
          μ • (∑ i : Fin sd.s, sd.proj i) - ∑ i : Fin sd.s, sd.lam i • sd.proj i :=
        congrArg₂ (· - ·) (congrArg (μ • ·) sd.hproj_sum.symm) sd.hA_eq
      rw [h1, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
    have hR0_inv_l : R0.comp (μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A) = 1 := by
      have hsub : μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A =
          sheetMap (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) := by
        rw [sheetMap_sub, sheetMap_smul, sheetMap_one]
      rw [hsub, sheetMap_comp]
      have hmat : R_mat * (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) = 1 := by
        rw [hsub_mat, Matrix.mul_sum]
        calc ∑ j : Fin sd.s, R_mat * ((μ - sd.lam j) • sd.proj j)
            = ∑ j : Fin sd.s, ∑ i : Fin sd.s,
                ((μ - sd.lam i)⁻¹ * (μ - sd.lam j)) • (sd.proj i * sd.proj j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [R_mat]; rw [Matrix.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = ∑ j : Fin sd.s, sd.proj j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single j]
                · rw [inv_mul_cancel₀ (hne j), one_smul, sd.hproj_idem j]
                · intro i _ hij; rw [sd.hproj_orth i j hij, smul_zero]
                · simp
          _ = 1 := sd.hproj_sum
      rw [hmat, sheetMap_one]
    have hR0_inv_r : (μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A).comp R0 = 1 := by
      have hsub : μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A =
          sheetMap (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) := by
        rw [sheetMap_sub, sheetMap_smul, sheetMap_one]
      rw [hsub, sheetMap_comp]
      have hmat : (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - A) * R_mat = 1 := by
        rw [hsub_mat, Matrix.sum_mul]
        calc ∑ i : Fin sd.s, ((μ - sd.lam i) • sd.proj i) * R_mat
            = ∑ i : Fin sd.s, ∑ j : Fin sd.s,
                ((μ - sd.lam i) * (μ - sd.lam j)⁻¹) • (sd.proj i * sd.proj j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [R_mat]; rw [Matrix.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = ∑ i : Fin sd.s, sd.proj i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · rw [mul_inv_cancel₀ (hne i), one_smul, sd.hproj_idem i]
                · intro j _ hji; rw [sd.hproj_orth i j hji.symm, smul_zero]
                · simp
          _ = 1 := sd.hproj_sum
      rw [hmat, sheetMap_one]
    -- `‖R0‖ < α_opt⁻¹` so `‖R0 * P‖ < 1`, hence `1 - R0 * P` is a unit (`Units.oneSub`)!
    have hR0_lt : ∃ c : ℝ, c < 1 ∧ ‖R0.comp P‖ ≤ c := by
      have hgap_pos : ∃ d : ℝ, α_opt < d ∧ ∀ i : Fin sd.s, d ≤ |μ - sd.lam i| := by
        have hne_s : (Finset.univ : Finset (Fin sd.s)).Nonempty :=
          ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
        set S : Finset ℝ := Finset.univ.image fun i : Fin sd.s => |μ - sd.lam i|
        have hS_ne : S.Nonempty := hne_s.image _
        set d : ℝ := S.min' hS_ne
        obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        refine ⟨d, by dsimp only [d]; rw [← hi0]; exact hgt i0, fun i =>
          Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      obtain ⟨d, hd_gt, hd_le⟩ := hgap_pos
      have hd_pos : 0 < d := hα_pos.trans hd_gt
      have hR0_norm : ‖R0‖ ≤ d⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd_pos.le) fun z => ?_
        have hsq : ‖R0 z‖ ^ 2 ≤ (d⁻¹ * ‖z‖) ^ 2 := by
          have hdecomp : R0 z = ∑ i : Fin sd.s, (μ - sd.lam i)⁻¹ • sheetMap (sd.proj i) z := by
            dsimp only [R0, R_mat]
            rw [sheetMap_sum]; simp [sheetMap_smul]
          have horth : ∀ i j : Fin sd.s, i ≠ j →
              ⟪(μ - sd.lam i)⁻¹ • sheetMap (sd.proj i) z,
                (μ - sd.lam j)⁻¹ • sheetMap (sd.proj j) z⟫_ℝ = 0 := fun i j hij => by
            rw [inner_smul_left, inner_smul_right, sd.coreProj_selfAdj i,
              ← ContinuousLinearMap.comp_apply, sd.coreProj_orth hij]; simp
          have hnorm_sq : ‖R0 z‖ ^ 2 = ∑ i : Fin sd.s, ((μ - sd.lam i)⁻¹) ^ 2 * ‖sheetMap (sd.proj i) z‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, hdecomp, sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum, Finset.sum_eq_single i]
            · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp [sq]; ring
            · intro j _ hji; exact horth i j hji.symm
            · simp
          rw [hnorm_sq, mul_pow, sd.coreProj_norm_sq_sum z, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hinv : |μ - sd.lam i|⁻¹ ≤ d⁻¹ := inv_anti₀ hd_pos (hd_le i)
          have hsq' := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv 2
          simpa [inv_pow, sq_abs] using hsq'
        exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hd_pos.le) (norm_nonneg z))
      refine ⟨d⁻¹ * α_opt, by rw [inv_mul_lt_iff₀ hd_pos, mul_one]; exact hd_gt, ?_⟩
      calc ‖R0.comp P‖ ≤ ‖R0‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ d⁻¹ * α_opt := mul_le_mul hR0_norm hP_norm (norm_nonneg P) (inv_nonneg.mpr hd_pos.le)
    obtain ⟨c, hc_lt, hRP_le⟩ := hR0_lt
    have hRP_lt : ‖R0 * P‖ < 1 := lt_of_le_of_lt hRP_le hc_lt
    have hunit1 : IsUnit (1 - R0 * P) := (Units.oneSub (R0 * P) hRP_lt).isUnit
    have hunit0 : IsUnit (μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A) :=
      ⟨⟨μ • 1 - sheetMap A, R0, hR0_inv_r, hR0_inv_l⟩, rfl⟩
    have hfac : Algebra.algebraMap ℝ (SheetSpace N →L[ℝ] SheetSpace N) μ - A_cont =
        (μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A) * (1 - R0 * P) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_one, ← mul_assoc,
        show (μ • (1 : SheetSpace N →L[ℝ] SheetSpace N) - sheetMap A) * R0 = 1 from hR0_inv_r,
        one_mul]
      dsimp only [A_cont, P]; abel
    rw [spectrum.mem_iff] at hmem
    exact hmem (hfac ▸ hunit0.mul hunit1)
  · -- `μ ∈ [λ_i - α_opt, λ_i + α_opt] → μ ∈ spectrum ℝ A_cont` via `tailTensorVec`
    simp only [Set.mem_iUnion, Set.mem_Icc]
    rintro ⟨i, hlo, hhi⟩
    set t : ℝ := (μ - sd.lam i) / α_opt
    have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hα_pos]; linarith
      · rw [div_le_iff₀ hα_pos]; linarith
    have hμ_eq : μ = sd.lam i + α_opt * t := by dsimp only [t]; field_simp [hα_pos.ne']; ring
    have hv_ex : ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧ matCLM A v = sd.lam i • v := by
      have hne0 : ∃ j : Fin N, ∃ k : Fin N, sd.proj i j k ≠ 0 := by
        by_contra hall; push Not at hall; apply hproj_ne i; ext j k; exact hall j k
      obtain ⟨j, k, hjk⟩ := hne0
      set u := matCLM (sd.proj i) (WithLp.toLp 2 (Pi.single k (1 : ℝ)))
      have hu0 : u ≠ 0 := by
        intro h0; apply hjk
        have hc : u.ofLp j = 0 := by rw [h0]; rfl
        simpa [u, matCLM_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hc
      have hAu : matCLM A u = sd.lam i • u := by
        dsimp only [u]
        rw [← ContinuousLinearMap.comp_apply, matCLM_comp]
        have hm : A * sd.proj i = sd.lam i • sd.proj i := by
          rw [congrArg (· * sd.proj i) sd.hA_eq, Matrix.sum_mul, Finset.sum_eq_single i]
          · rw [Matrix.smul_mul, sd.hproj_idem i]
          · intro l _ hli; rw [Matrix.smul_mul, sd.hproj_orth l i hli, smul_zero]
          · simp
        rw [hm, matCLM_smul, smul_apply]
      refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)], ?_⟩
      rw [map_smul, hAu, smul_comm]
    obtain ⟨v, hv_norm, hAv⟩ := hv_ex
    refine mem_spectrum_of_approx_eig A_cont μ fun ε hε => ?_
    obtain ⟨w, hw0, hw_lt⟩ := freeTailOp_approx_eig t ht (ε / α_opt) (div_pos hε hα_pos)
    set z := tailTensorVec m w v
    have hz_norm : ‖z‖ = ‖w‖ := by rw [tailTensorVec_norm, hv_norm, mul_one]
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm; exact hw0 (norm_eq_zero.mp hz_norm.symm)
    have hΔz : sheetPadOp Δ_opt z = 0 := by
      dsimp only [sheetPadOp]
      have hadj : (sheetEmbed m N).adjoint z = 0 := by
        rw [sheetEmbed_adjoint_apply]
        ext ⟨b, a⟩
        have hz0b : z b.1 = 0 := by
          change (if b.1 < m then 0 else w (b.1 - m) • v) = 0; simp [b.2]
        simp [hz0b]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj, map_zero, map_zero]
    have hA0z : sheetMap A z = sd.lam i • z := by
      refine lp.ext (funext fun b => ?_)
      change matCLM A (if b < m then 0 else w (b - m) • v) =
        sd.lam i • (if b < m then 0 else w (b - m) • v)
      by_cases hb : b < m
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        rw [map_smul, hAv, smul_comm]
    have hres : (A_cont - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z =
        α_opt • tailTensorVec m ((freeTailOp - t • (1 : ScalarSeq →L[ℝ] ScalarSeq)) w) v := by
      have h1 : (A_cont - μ • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z =
          (sd.lam i • z + 0 + α_opt • tailTensorVec m (freeTailOp w) v) - (sd.lam i + α_opt * t) • z := by
        dsimp only [A_cont]
        rw [sub_apply, add_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self,
          hA0z, hΔz, tailCosine_on_tailTensorVec, ← hμ_eq]
      rw [h1]
      refine lp.ext (funext fun b => ?_)
      change (sd.lam i • z b + 0 + α_opt • tailTensorVec m (freeTailOp w) v b) -
          (sd.lam i + α_opt * t) • z b =
        α_opt • (if b < m then 0 else (freeTailOp w (b - m) - t * w (b - m)) • v)
      dsimp only [z, tailTensorVec]
      by_cases hb : b < m
      · simp [hb]
      · simp only [hb, ↓reduceIte, add_zero, sub_smul, add_smul, mul_smul, smul_sub]
        abel
    refine ⟨z, hz0, ?_⟩
    rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, tailTensorVec_norm, hv_norm, mul_one,
      hz_norm]
    have := mul_lt_mul_of_pos_left hw_lt hα_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hα_pos.ne'] at this

end FreeTailOperator

section LegendreObstruction

/-- **Corollary 3.3(ii) (p. 5)**: For the uniform Legendre probability measure `(1/2) dt` on `[-1, 1]`,
the truncated endpoint inverse moment `L(δ) = (1/2) ∫_{-1}^{1-δ} (1 - t)⁻¹ dt = (1/2) log(2 / δ)`
diverges to `+∞` as `δ ↓ 0`. -/
theorem legendre_endpoint_inverse_moment_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..(1 - δ), (1 - t)⁻¹ = (1 / 2 : ℝ) * Real.log (2 / δ) := by
  congr 1
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) (1 - δ),
      HasDerivAt (fun x => -Real.log (1 - x)) (1 - t)⁻¹ t := by
    intro t ht
    have hle : t ≤ 1 - δ := by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.2
    have hpos : 0 < 1 - t := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      have := (Real.hasDerivAt_log hpos.ne').comp t h1
      simpa [Function.comp_def, div_eq_mul_inv] using this
    have h3 : HasDerivAt (fun x : ℝ => -(Real.log (1 - x))) (-(-(1 - t)⁻¹)) t := h2.neg
    simpa only [neg_neg] using h3
  have hint : IntervalIntegrable (fun t => (1 - t)⁻¹) volume (-1 : ℝ) (1 - δ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    exact ((continuous_const.sub continuous_id).continuousAt.inv₀ hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsub1 : (1 : ℝ) - (1 - δ) = δ := by ring
  have hsub2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [hsub1, hsub2, sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div (by norm_num) hδ0.ne']

theorem legendre_endpoint_inverse_moment_diverges (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ M < (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..(1 - δ), (1 - t)⁻¹ := by
  set K : ℝ := max (2 * M + 2) 2
  set δ : ℝ := 2 * Real.exp (-K)
  have hK_ge2 : 2 ≤ K := le_max_right _ _
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    have h1 : (2 : ℝ) < Real.exp K := by
      have := Real.add_one_lt_exp (by linarith : K ≠ 0)
      linarith
    have h2 : 2 * Real.exp (-K) = 2 / Real.exp K := by rw [Real.exp_neg, div_eq_mul_inv]
    rw [h2, div_lt_one (Real.exp_pos K)]; exact h1
  refine ⟨δ, hδ0, hδ1, ?_⟩
  rw [legendre_endpoint_inverse_moment_eq hδ0 (by linarith)]
  have hdiv : 2 / δ = Real.exp K := by
    dsimp only [δ]; rw [Real.exp_neg]; field_simp [(Real.exp_pos K).ne']
  rw [hdiv, Real.log_exp]
  have : 2 * M + 2 ≤ K := le_max_left _ _
  linarith

/-- **Corollary 3.3(ii) (p. 5, Legendre full-width converse obstruction)**:
On the uniform Legendre spectral space `L²([-1, 1], (1/2) dt)` at full width `α_tail = α_opt > 0`,
for ANY nonzero coupling `ω ≠ 0` to the constant vector `1` and ANY finite head slack `s ≥ 0`
(representing `⟨u, (α_opt I - B_head) u⟩` for a head test vector `u` with `⟨χ, u⟩ = 1`),
there exists a bounded truncated test function `f_δ(t) = (1 - t)⁻¹ 1_{[-1, 1 - δ]}(t)` (`0 < δ < 1`)
and real scaling `γ` such that the coupled quadratic form of `α_opt I - B_coup` becomes **strictly
negative**:
`s - 2 ω γ ((1/2) ∫_{-1}^{1-δ} f_δ(t) dt) + α_opt γ² ((1/2) ∫_{-1}^{1-δ} (1 - t) f_δ(t)² dt) < 0`.
Hence `‖B_coup‖ > α_opt`, proving that a uniform Legendre tail strictly requires `α_tail < α_opt`! -/
theorem legendre_full_width_obstruction {α_opt ω s : ℝ} (hα : 0 < α_opt) (hω : ω ≠ 0) :
    ∃ (δ γ : ℝ), 0 < δ ∧ δ < 1 ∧
      s - 2 * ω * γ * ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..(1 - δ), (1 - t)⁻¹) +
        α_opt * γ ^ 2 * ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..(1 - δ), (1 - t) * ((1 - t)⁻¹) ^ 2) < 0 := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  set M : ℝ := (|s| + 1) * α_opt / ω ^ 2
  obtain ⟨δ, hδ0, hδ1, hL_gt⟩ := legendre_endpoint_inverse_moment_diverges M
  refine ⟨δ, ω / α_opt, hδ0, hδ1, ?_⟩
  have heq_int : ∫ t in (-1 : ℝ)..(1 - δ), (1 - t) * ((1 - t)⁻¹) ^ 2 =
      ∫ t in (-1 : ℝ)..(1 - δ), (1 - t)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [heq_int]
  set L : ℝ := (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..(1 - δ), (1 - t)⁻¹
  have hsimp : s - 2 * ω * (ω / α_opt) * L + α_opt * (ω / α_opt) ^ 2 * L =
      s - (ω ^ 2 / α_opt) * L := by
    field_simp [hα.ne']; ring
  rw [hsimp]
  have hprod : |s| + 1 < (ω ^ 2 / α_opt) * L := by
    have h1 := mul_lt_mul_of_pos_left hL_gt (div_pos hω2 hα)
    have h2 : ω ^ 2 / α_opt * M = |s| + 1 := by
      dsimp only [M]; field_simp [hα.ne', hω2.ne']
    linarith
  linarith [le_abs_self s]

end LegendreObstruction

end

end BackwardError

