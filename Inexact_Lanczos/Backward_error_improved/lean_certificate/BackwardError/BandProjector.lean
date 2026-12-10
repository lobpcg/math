module

public import BackwardError.GhostGeometry
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# BandProjector (Remark 5.5 & Remark 4.3: Separated-Band Spectral Projection and Projected Taylor Identity)

Self-contained real-Hilbert-space construction of the isolated-band spectral projection
`E_i(A) = 1_{[λ_i - α, λ_i + α]}(A)` on `SheetSpace N` under band separation `0 < α < g_i / 2`,
using Weierstrass polynomial approximation together with `selfAdj_poly_opNorm_le` (no complexification
or Borel measure machinery required):

1. **Exact polynomial Taylor identity** (`polynomial_taylor_shifted`, `projected_taylor_identity`):
   for any commuting idempotent `E` (`E ∘ E = E`, `E ∘ T = T ∘ E`), `α ≠ 0`, and
   `H_i = α⁻¹ • ((T - λ_i I) ∘ E)`, every real polynomial `p ∈ ℝ[X]` satisfies
   `E (p(T) φ) = ∑_{d = 0}^{deg p} (α^d / d!) p^{(d)}(λ_i) H_i^d (E φ)`.
2. **Concrete isolated-band spectral projection** (`band_projector_of_isolated_band`):
   for any bounded self-adjoint `T` whose real spectrum lies in `S ⊆ [a, b]` with an isolated band
   `S ⊆ [λ - α, λ + α] ∪ {t | α + δ ≤ |t - λ|}` (`α > 0`, `δ > 0`), constructs the unique
   orthogonal projection `E` commuting with `T` such that `‖(T - λ I) ∘ E‖ ≤ α` and
   `(α + δ) ‖(1 - E) ψ‖ ≤ ‖(T - λ I) ((1 - E) ψ)‖`.
3. **Remark 5.5 complete (`theorem_remark_ghost_birth_complete`)**:
   for any `LiftedRealization` `R` with `0 < α < g_i / 2`, constructs `E_i(R.op)` on `SheetSpace N`,
   proves `‖H_i‖ ≤ 1`, establishes all three core-alignment bounds of `remark_ghost_birth` directly
   on `E_i(R.op)`, and proves the exact projected Taylor expansion of `E_i(R.op) p(R.op) φ`.
4. **Remark 4.3 band-projection identification (`remark_greenbaum_cluster_band_identification`)**:
   when `R.B` commutes with `E_i^{(0)} = sheetMap (sd.proj i)` and `0 < α < g_i / 2`, proves
   uniquely that the isolated-band spectral projection equals `E_i^{(0)}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators Polynomial
open ContinuousLinearMap Filter Topology

namespace BackwardError

noncomputable section

section PolynomialTaylor

/-- Exact shifted polynomial Taylor expansion over `ℝ`:
`p = ∑ d ∈ range (p.natDegree + 1), C ((derivative^[d] p).eval λ / d!) * (X - C λ)^d`. -/
theorem polynomial_taylor_shifted (p : Polynomial ℝ) (lam : ℝ) :
    p = ∑ d ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (((Polynomial.derivative^[d] p).eval lam) / (d.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C lam) ^ d := by
  have hsum := (Polynomial.sum_taylor_eq p lam).symm
  rw [Polynomial.sum_def] at hsum
  have hsub : (Polynomial.taylor lam p).support ⊆ Finset.range (p.natDegree + 1) := by
    intro d hd
    have hlt : d ≤ (Polynomial.taylor lam p).natDegree := Polynomial.le_natDegree_of_mem_supp d hd
    rw [Polynomial.natDegree_taylor] at hlt
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlt)
  conv_lhs => rw [hsum]
  refine (Finset.sum_subset hsub ?_).trans (Finset.sum_congr rfl fun d _ => ?_)
  · intro d _ hd
    have h0 : (Polynomial.taylor lam p).coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    simp [h0]
  · congr 1
    rw [Polynomial.taylor_coeff]
    have hfac : (d.factorial : ℝ) * (Polynomial.hasseDeriv d p).eval lam =
        (Polynomial.derivative^[d] p).eval lam := by
      have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) d) p
      have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) h
      simpa [Polynomial.eval_smul, nsmul_eq_mul] using hev
    have hne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [← hfac, mul_div_cancel_left₀ _ hne]

/-- **Remark 5.5 (`rem:ghost-birth`, exact projected polynomial Taylor identity)**:
For any bounded linear operator `T : H →L[ℝ] H`, any idempotent `E : H →L[ℝ] H` (`E ∘ E = E`)
commuting with `T` (`E ∘ T = T ∘ E`), any `lam : ℝ`, and any `α ≠ 0`, setting
`H_op := α⁻¹ • ((T - lam • 1).comp E)` gives for EVERY polynomial `p ∈ ℝ[X]` and every `φ ∈ H`:
`E (p(T) φ) = ∑_{d = 0}^{deg p} (α^d / d!) p^{(d)}(lam) H_op^d (E φ)`. -/
theorem projected_taylor_identity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T E : H →L[ℝ] H) (hE_idem : E.comp E = E) (hET : E.comp T = T.comp E)
    (lam : ℝ) {α : ℝ} (hα : α ≠ 0) (p : Polynomial ℝ) (φ : H) :
    let H_op : H →L[ℝ] H := α⁻¹ • ((T - lam • (1 : H →L[ℝ] H)).comp E)
    E (Polynomial.aeval T p φ) =
      ∑ d ∈ Finset.range (p.natDegree + 1),
        (α ^ d / (d.factorial : ℝ) * (Polynomial.derivative^[d] p).eval lam) •
          ((H_op ^ d) (E φ)) := by
  intro H_op
  set S : H →L[ℝ] H := T - lam • (1 : H →L[ℝ] H)
  have hES : E.comp S = S.comp E := by
    ext1 x
    have h1 := congrArg (fun f => f x) hET
    simp only [ContinuousLinearMap.comp_apply] at h1
    simp only [S, ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, h1]
  have hpow : ∀ d : ℕ, E (((S ^ d) φ)) = α ^ d • ((H_op ^ d) (E φ)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hcomm : E (S ((S ^ d) φ)) = S (E ((S ^ d) φ)) :=
        congrArg (fun f => f ((S ^ d) φ)) hES
      rw [hcomm, ih, map_smul]
      have hE_H : ∀ w : H, E ((H_op ^ d) (E w)) = (H_op ^ d) (E w) := by
        intro w
        cases d with
        | zero =>
          simpa using congrArg (fun f => f w) hE_idem
        | succ d' =>
          rw [pow_succ', mul_apply_eq_comp]
          have hE_Hstep : E.comp H_op = H_op := by
            ext1 z
            dsimp only [H_op]
            change E (α⁻¹ • S (E z)) = α⁻¹ • S (E z)
            have h1 := congrArg (fun f => f (E z)) hES
            have h2 := congrArg (fun f => f z) hE_idem
            simp only [ContinuousLinearMap.comp_apply] at h1 h2
            rw [map_smul, h1, h2]
          exact congrArg (fun f => f ((H_op ^ d') (E w))) hE_Hstep
      have hstep : H_op ((H_op ^ d) (E φ)) = α⁻¹ • S ((H_op ^ d) (E φ)) := by
        dsimp only [H_op]
        change α⁻¹ • S (E ((H_op ^ d) (E φ))) = _
        rw [hE_H φ]
      rw [hstep, smul_smul]
      congr 1
      field_simp [hα]
  conv_lhs => rw [polynomial_taylor_shifted p lam]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_sub,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  change E ((((Polynomial.derivative^[d] p).eval lam / (d.factorial : ℝ)) • (S ^ d) φ)) = _
  rw [map_smul, hpow d, smul_smul]
  congr 1; ring

end PolynomialTaylor

section IsolatedBandProjector

/-- Continuous piecewise-linear cutoff function equal to `1` on `[lam - α, lam + α]` and `0`
for `|t - lam| ≥ α + δ` (`δ > 0`). -/
def bandCutoff (lam α δ t : ℝ) : ℝ :=
  max 0 (min 1 (1 - (|t - lam| - α) / δ))

lemma bandCutoff_continuous (lam α δ : ℝ) : Continuous (bandCutoff lam α δ) := by
  unfold bandCutoff
  fun_prop

lemma bandCutoff_nonneg (lam α δ t : ℝ) : 0 ≤ bandCutoff lam α δ t :=
  le_max_left 0 _

lemma bandCutoff_le_one (lam α δ t : ℝ) : bandCutoff lam α δ t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

lemma bandCutoff_eq_one {lam α δ t : ℝ} (hδ : 0 < δ) (ht : |t - lam| ≤ α) :
    bandCutoff lam α δ t = 1 := by
  unfold bandCutoff
  have h1 : 1 ≤ 1 - (|t - lam| - α) / δ := by
    have : (|t - lam| - α) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma bandCutoff_eq_zero {lam α δ t : ℝ} (hδ : 0 < δ) (ht : α + δ ≤ |t - lam|) :
    bandCutoff lam α δ t = 0 := by
  unfold bandCutoff
  have h1 : 1 - (|t - lam| - α) / δ ≤ 0 := by
    have : 1 ≤ (|t - lam| - α) / δ := (one_le_div hδ).mpr (by linarith)
    linarith
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

/-- Continuous off-band inverse function `r(t) = (1 - bandCutoff lam α δ t) / (t - lam)` for
`|t - lam| > α` and `0` on `[lam - α, lam + α]`. -/
def bandOffInv (lam α δ t : ℝ) : ℝ :=
  if |t - lam| ≤ α then 0 else (1 - bandCutoff lam α δ t) / (t - lam)

lemma bandOffInv_continuous {lam α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Continuous (bandOffInv lam α δ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hlt : |t₀ - lam| < α
  · have hnhd : ∀ᶠ t in 𝓝 t₀, bandOffInv lam α δ t = 0 := by
      have hopen : IsOpen {t : ℝ | |t - lam| < α} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      unfold bandOffInv; simp [ht.le]
    exact (continuousAt_const (y := (0 : ℝ))).congr (hnhd.mono fun t ht => ht.symm)
  · have hgt : 0 < |t₀ - lam| := lt_of_lt_of_le hα (not_lt.mp hlt)
    have hne : t₀ - lam ≠ 0 := abs_pos.mp hgt
    have hnhd : ∀ᶠ t in 𝓝 t₀, bandOffInv lam α δ t = (1 - bandCutoff lam α δ t) / (t - lam) := by
      have hopen : IsOpen {t : ℝ | t - lam ≠ 0} := isOpen_ne.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds hne] with t ht
      unfold bandOffInv
      split_ifs with hle
      · rw [bandCutoff_eq_one hδ hle, sub_self, zero_div]
      · rfl
    have hcont : ContinuousAt (fun t => (1 - bandCutoff lam α δ t) / (t - lam)) t₀ := by
      refine ContinuousAt.div ?_ ?_ hne
      · exact continuousAt_const.sub (bandCutoff_continuous lam α δ).continuousAt
      · exact continuousAt_id.sub continuousAt_const
    exact hcont.congr (hnhd.mono fun t ht => ht.symm)

lemma selfAdj_poly_isSelfAdj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (p : Polynomial ℝ) :
    ∀ x y : H, ⟪Polynomial.aeval T p x, y⟫_ℝ = ⟪x, Polynomial.aeval T p y⟫_ℝ := by
  have hpow : ∀ n : ℕ, ∀ x y : H, ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (T ^ n) y⟫_ℝ := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      calc ⟪(T ^ (n + 1)) x, y⟫_ℝ
          = ⟪T ((T ^ n) x), y⟫_ℝ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪(T ^ n) x, T y⟫_ℝ := hT_sa _ _
        _ = ⟪x, (T ^ n) (T y)⟫_ℝ := ih _ _
        _ = ⟪x, (T ^ (n + 1)) y⟫_ℝ := by rw [← mul_apply_eq_comp, ← pow_succ]
  intro x y
  have hrepr := Polynomial.as_sum_range_C_mul_X_pow p
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sum_apply, smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hpow n]

lemma poly_comm_of_comm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T C : H →L[ℝ] H} (hCT : C.comp T = T.comp C) (p : Polynomial ℝ) :
    C.comp (Polynomial.aeval T p) = (Polynomial.aeval T p).comp C := by
  have hpow : ∀ n : ℕ, C.comp (T ^ n) = (T ^ n).comp C := by
    intro n
    induction n with
    | zero => rw [pow_zero]; ext1 x; rfl
    | succ n ih =>
      ext1 x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have h1 := congrArg (fun f => f ((T ^ n) x)) hCT
      have h2 := congrArg (fun f => f x) ih
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [h1, h2]
  ext1 x
  have hrepr := Polynomial.as_sum_range_C_mul_X_pow p
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    sum_apply, smul_apply, map_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f x) (hpow n)

/-- General real-Hilbert-space functional-calculus limit lemma: for any bounded self-adjoint `T`
with resolvent outside `S ⊆ [a, b]` and any continuous `f : ℝ → ℝ`, there exists a sequence of
polynomials `p_n` converging uniformly to `f` on `[a, b]` and a unique operator limit `F = lim p_n(T)`
satisfying `‖F‖ ≤ M` whenever `∀ t ∈ S, |f t| ≤ M`. -/
lemma exists_real_cfc_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {T : H →L[ℝ] H} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : H →L[ℝ] H)))
    {a b : ℝ} (hS_sub : S ⊆ Set.Icc a b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ (p : ℕ → Polynomial ℝ) (F : H →L[ℝ] H),
      (∀ n : ℕ, ∀ t ∈ Set.Icc a b, |(p n).eval t - f t| < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => Polynomial.aeval T (p n)) atTop (𝓝 F) := by
  have happrox : ∀ n : ℕ, ∃ q : Polynomial ℝ,
      ∀ t ∈ Set.Icc a b, |q.eval t - f t| < 1 / ((n : ℝ) + 1) := fun n =>
    exists_polynomial_near_of_continuousOn a b f hf.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using happrox
  have hcauchy : CauchySeq (fun n => Polynomial.aeval T (p n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hbd : ∀ t ∈ S, |(p m - p n).eval t| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      intro t ht
      have htm := hp m t (hS_sub ht)
      have htn := hp n t (hS_sub ht)
      rw [Polynomial.eval_sub]
      calc |(p m).eval t - (p n).eval t|
          = |((p m).eval t - f t) - ((p n).eval t - f t)| := by ring_nf
        _ ≤ |(p m).eval t - f t| + |(p n).eval t - f t| := abs_sub _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by linarith
    have hnorm := selfAdj_poly_opNorm_le hT_sa hS_ne hres (p m - p n) (by positivity) hbd
    have hm_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hn_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    linarith
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨p, F, hp, hF⟩

/-- **Concrete isolated-band spectral projection on a real Hilbert space**:
Given a bounded self-adjoint operator `T` whose real spectrum lies in `S ⊆ [a, b]` with an isolated
band `S ⊆ [lam - α, lam + α] ∪ {t | α + δ ≤ |t - lam|}` (`α > 0`, `δ > 0`), there exists a **unique**
bounded self-adjoint projection `E : H →L[ℝ] H` commuting with `T` such that:
1. `E` is self-adjoint, idempotent (`E ∘ E = E`), and contractive (`‖E‖ ≤ 1`),
2. `E` commutes with `T` and with every bounded operator commuting with `T`,
3. `‖(T - lam I) ∘ E‖ ≤ α` (hence `∀ ψ, ‖(T - lam I) (E ψ)‖ ≤ α ‖E ψ‖` and `‖α⁻¹ (T - lam I) E‖ ≤ 1`),
4. `(α + δ) ‖(1 - E) ψ‖ ≤ ‖(T - lam I) ((1 - E) ψ)‖` for every `ψ`,
5. Uniqueness: any projection `P` commuting with `T` and satisfying (3)–(4) equals `E`. -/
theorem band_projector_of_isolated_band {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : H →L[ℝ] H)))
    {a b lam α δ : ℝ} (hS_sub : S ⊆ Set.Icc a b) (hα : 0 < α) (hδ : 0 < δ)
    (hisol : ∀ t ∈ S, |t - lam| ≤ α ∨ α + δ ≤ |t - lam|) :
    ∃ E : H →L[ℝ] H,
      (∀ x y, ⟪E x, y⟫_ℝ = ⟪x, E y⟫_ℝ) ∧
      E.comp E = E ∧
      ‖E‖ ≤ 1 ∧
      E.comp T = T.comp E ∧
      (∀ C : H →L[ℝ] H, C.comp T = T.comp C → C.comp E = E.comp C) ∧
      ‖(T - lam • (1 : H →L[ℝ] H)).comp E‖ ≤ α ∧
      (∀ ψ : H, (α + δ) * ‖(1 - E) ψ‖ ≤ ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)‖) ∧
      (∀ P : H →L[ℝ] H, P.comp T = T.comp P →
        (∀ ψ, ‖(T - lam • (1 : H →L[ℝ] H)) (P ψ)‖ ≤ α * ‖P ψ‖) →
        (∀ ψ, (α + δ) * ‖(1 - P) ψ‖ ≤ ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - P) ψ)‖) →
        P = E) := by
  obtain ⟨p, E, hp, hE_lim⟩ :=
    exists_real_cfc_limit hT_sa hS_ne hres hS_sub (bandCutoff lam α δ) (bandCutoff_continuous lam α δ)
  obtain ⟨q, R_off, hq, hR_lim⟩ :=
    exists_real_cfc_limit hT_sa hS_ne hres hS_sub (bandOffInv lam α δ) (bandOffInv_continuous hα hδ)
  have hS_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ S, |t - lam| ≤ M := by
    refine ⟨max |a - lam| |b - lam|, le_trans (abs_nonneg _) (le_max_left _ _), fun t ht => ?_⟩
    have hab := hS_sub ht
    rw [abs_le]
    have h1 : -max |a - lam| |b - lam| ≤ a - lam := by linarith [neg_abs_le (a - lam), le_max_left |a - lam| |b - lam|]
    have h2 : b - lam ≤ max |a - lam| |b - lam| := le_trans (le_abs_self (b - lam)) (le_max_right _ _)
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  obtain ⟨M, hM_nn, hM_bd⟩ := hS_bound
  have hχ_01 : ∀ t ∈ S, bandCutoff lam α δ t = 1 ∨ bandCutoff lam α δ t = 0 := fun t ht => by
    rcases hisol t ht with h1 | h2
    · exact Or.inl (bandCutoff_eq_one hδ h1)
    · exact Or.inr (bandCutoff_eq_zero hδ h2)
  -- 1. Self-adjointness
  have hE_sa : ∀ x y : H, ⟪E x, y⟫_ℝ = ⟪x, E y⟫_ℝ := by
    intro x y
    have hLx : Tendsto (fun n => Polynomial.aeval T (p n) x) atTop (𝓝 (E x)) :=
      ((ContinuousLinearMap.apply ℝ H x).continuous.continuousAt.tendsto).comp hE_lim
    have hRy : Tendsto (fun n => Polynomial.aeval T (p n) y) atTop (𝓝 (E y)) :=
      ((ContinuousLinearMap.apply ℝ H y).continuous.continuousAt.tendsto).comp hE_lim
    have hL : Tendsto (fun n => ⟪Polynomial.aeval T (p n) x, y⟫_ℝ) atTop (𝓝 ⟪E x, y⟫_ℝ) :=
      hLx.inner tendsto_const_nhds
    have hR : Tendsto (fun n => ⟪x, Polynomial.aeval T (p n) y⟫_ℝ) atTop (𝓝 ⟪x, E y⟫_ℝ) :=
      tendsto_const_nhds.inner hRy
    have heq : (fun n => ⟪Polynomial.aeval T (p n) x, y⟫_ℝ) =
        (fun n => ⟪x, Polynomial.aeval T (p n) y⟫_ℝ) :=
      funext fun n => selfAdj_poly_isSelfAdj hT_sa (p n) x y
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  -- 2. Idempotence `E ∘ E = E`
  have hE_idem : E.comp E = E := by
    have hsq_lim : Tendsto (fun n => Polynomial.aeval T (p n * p n - p n)) atTop (𝓝 (E * E - E)) := by
      have h1 : Tendsto (fun n => (Polynomial.aeval T (p n)) * (Polynomial.aeval T (p n)) -
          Polynomial.aeval T (p n)) atTop (𝓝 (E * E - E)) :=
        (hE_lim.mul hE_lim).sub hE_lim
      simpa only [map_sub, map_mul] using h1
    have hzero : Tendsto (fun n => Polynomial.aeval T (p n * p n - p n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) + 1)))
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · refine selfAdj_poly_opNorm_le hT_sa hS_ne hres (p n * p n - p n) (by positivity) fun t ht => ?_
        have hε := hp n t (hS_sub ht)
        have hχ2 : bandCutoff lam α δ t * bandCutoff lam α δ t = bandCutoff lam α δ t := by
          rcases hχ_01 t ht with h | h <;> rw [h] <;> ring
        have hp_le : |(p n).eval t| ≤ 1 + 1 / ((n : ℝ) + 1) := by
          have h1 : |bandCutoff lam α δ t| ≤ 1 := by
            rw [abs_of_nonneg (bandCutoff_nonneg _ _ _ _)]; exact bandCutoff_le_one _ _ _ _
          have h2 : |(p n).eval t| - |bandCutoff lam α δ t| ≤ |(p n).eval t - bandCutoff lam α δ t| :=
            abs_sub_abs_le_abs_sub _ _
          linarith
        rw [Polynomial.eval_sub, Polynomial.eval_mul]
        have hid : (p n).eval t * (p n).eval t - (p n).eval t =
            ((p n).eval t - bandCutoff lam α δ t) * ((p n).eval t + bandCutoff lam α δ t - 1) := by
          linear_combination hχ2
        rw [hid, abs_mul]
        have hfac2 : |(p n).eval t + bandCutoff lam α δ t - 1| ≤ 1 + 1 / ((n : ℝ) + 1) := by
          rcases hχ_01 t ht with h | h
          · rw [h, add_sub_cancel_right]; exact hp_le
          · rw [h, add_zero]
            have h1 : |(p n).eval t| < 1 / ((n : ℝ) + 1) := by simpa [h] using hε
            have h2 := abs_sub ((p n).eval t) (1 : ℝ)
            simp only [abs_one] at h2; linarith
        exact mul_le_mul hε.le hfac2 (abs_nonneg _) (by positivity)
      · have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [add_zero, zero_mul] using hinv.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)
    exact sub_eq_zero.mp (tendsto_nhds_unique hsq_lim hzero)
  -- 3. Contraction `‖E‖ ≤ 1`
  have hE_norm : ‖E‖ ≤ 1 := by
    refine le_of_tendsto_of_tendsto hE_lim.norm
      (show Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun n => ?_)
    refine selfAdj_poly_opNorm_le hT_sa hS_ne hres (p n) (by positivity) fun t ht => ?_
    have hε := hp n t (hS_sub ht)
    have h1 : |bandCutoff lam α δ t| ≤ 1 := by
      rw [abs_of_nonneg (bandCutoff_nonneg _ _ _ _)]; exact bandCutoff_le_one _ _ _ _
    have h2 : |(p n).eval t| - |bandCutoff lam α δ t| ≤ |(p n).eval t - bandCutoff lam α δ t| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  -- 4. Commutation with any `C` commuting with `T` (and in particular `T` itself)
  have hcomm_all : ∀ C : H →L[ℝ] H, C.comp T = T.comp C → C.comp E = E.comp C := by
    intro C hCT
    have hL : Tendsto (fun n => C * Polynomial.aeval T (p n)) atTop (𝓝 (C * E)) :=
      tendsto_const_nhds.mul hE_lim
    have hR : Tendsto (fun n => Polynomial.aeval T (p n) * C) atTop (𝓝 (E * C)) :=
      hE_lim.mul tendsto_const_nhds
    have heq : (fun n => C * Polynomial.aeval T (p n)) = (fun n => Polynomial.aeval T (p n) * C) :=
      funext fun n => poly_comm_of_comm hCT (p n)
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  have hET : E.comp T = T.comp E := (hcomm_all T rfl).symm
  -- 5. Band localization `‖(T - lam I) ∘ E‖ ≤ α`
  have hband_norm : ‖(T - lam • (1 : H →L[ℝ] H)).comp E‖ ≤ α := by
    have hlim : Tendsto (fun n => Polynomial.aeval T ((Polynomial.X - Polynomial.C lam) * p n))
        atTop (𝓝 ((T - lam • (1 : H →L[ℝ] H)) * E)) := by
      have h1 : Tendsto (fun n => (T - lam • (1 : H →L[ℝ] H)) * Polynomial.aeval T (p n))
          atTop (𝓝 ((T - lam • (1 : H →L[ℝ] H)) * E)) := tendsto_const_nhds.mul hE_lim
      simpa only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] using h1
    refine le_of_tendsto_of_tendsto hlim.norm
      (show Tendsto (fun n : ℕ => α + M * (1 / ((n : ℝ) + 1))) atTop (𝓝 α) by
        simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := α)).add
            ((tendsto_const_nhds (x := M)).mul tendsto_one_div_add_atTop_nhds_zero_nat))
      (Eventually.of_forall fun n => ?_)
    refine selfAdj_poly_opNorm_le hT_sa hS_ne hres ((Polynomial.X - Polynomial.C lam) * p n)
      (by positivity) fun t ht => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hε := hp n t (hS_sub ht)
    have hMt := hM_bd t ht
    have hχt : |(t - lam) * bandCutoff lam α δ t| ≤ α := by
      rcases hisol t ht with h1 | h2
      · rw [bandCutoff_eq_one hδ h1, mul_one]; exact h1
      · rw [bandCutoff_eq_zero hδ h2, mul_zero, abs_zero]; exact hα.le
    calc |(t - lam) * (p n).eval t|
        = |(t - lam) * bandCutoff lam α δ t + (t - lam) * ((p n).eval t - bandCutoff lam α δ t)| := by ring_nf
      _ ≤ |(t - lam) * bandCutoff lam α δ t| + |t - lam| * |(p n).eval t - bandCutoff lam α δ t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ α + M * (1 / ((n : ℝ) + 1)) :=
          add_le_add hχt (mul_le_mul hMt hε.le (abs_nonneg _) hM_nn)
  -- 6. Off-band lower bound via `R_off`: `‖R_off‖ ≤ (α + δ)⁻¹` and `R_off ∘ (T - lam I) = 1 - E`
  have hR_norm : ‖R_off‖ ≤ (α + δ)⁻¹ := by
    refine le_of_tendsto_of_tendsto hR_lim.norm
      (show Tendsto (fun n : ℕ => (α + δ)⁻¹ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (α + δ)⁻¹) by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (α + δ)⁻¹)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun n => ?_)
    refine selfAdj_poly_opNorm_le hT_sa hS_ne hres (q n) (by positivity) fun t ht => ?_
    have hε := hq n t (hS_sub ht)
    have hr_le : |bandOffInv lam α δ t| ≤ (α + δ)⁻¹ := by
      rcases hisol t ht with h1 | h2
      · unfold bandOffInv; simp only [h1, ↓reduceIte, abs_zero]; positivity
      · have hnot : ¬ |t - lam| ≤ α := by linarith
        unfold bandOffInv
        simp only [hnot, ↓reduceIte, bandCutoff_eq_zero hδ h2, sub_zero, abs_div, abs_one]
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) h2
    have h2 : |(q n).eval t| - |bandOffInv lam α δ t| ≤ |(q n).eval t - bandOffInv lam α δ t| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  have hR_inv : R_off.comp (T - lam • (1 : H →L[ℝ] H)) = 1 - E := by
    have hlim : Tendsto (fun n => Polynomial.aeval T (q n * (Polynomial.X - Polynomial.C lam) - (1 - p n)))
        atTop (𝓝 (R_off * (T - lam • (1 : H →L[ℝ] H)) - (1 - E))) := by
      have h1 := (hR_lim.mul (tendsto_const_nhds (x := T - lam • (1 : H →L[ℝ] H)))).sub
        ((tendsto_const_nhds (x := (1 : H →L[ℝ] H))).sub hE_lim)
      simpa only [map_sub, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] using h1
    have hzero : Tendsto (fun n => Polynomial.aeval T (q n * (Polynomial.X - Polynomial.C lam) - (1 - p n)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) * M + 1 / ((n : ℝ) + 1))
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · refine selfAdj_poly_opNorm_le hT_sa hS_ne hres
          (q n * (Polynomial.X - Polynomial.C lam) - (1 - p n)) (by positivity) fun t ht => ?_
        have hεp := hp n t (hS_sub ht)
        have hεq := hq n t (hS_sub ht)
        have hMt := hM_bd t ht
        have hid_t : bandOffInv lam α δ t * (t - lam) = 1 - bandCutoff lam α δ t := by
          rcases hisol t ht with h1 | h2
          · unfold bandOffInv; simp [h1, bandCutoff_eq_one hδ h1]
          · have hnot : ¬ |t - lam| ≤ α := by linarith
            have hne : t - lam ≠ 0 := abs_pos.mp (by linarith)
            unfold bandOffInv; simp only [hnot, ↓reduceIte]; exact div_mul_cancel₀ _ hne
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one]
        have hsplit : (q n).eval t * (t - lam) - (1 - (p n).eval t) =
            ((q n).eval t - bandOffInv lam α δ t) * (t - lam) + ((p n).eval t - bandCutoff lam α δ t) := by
          linear_combination hid_t
        rw [hsplit]
        calc |((q n).eval t - bandOffInv lam α δ t) * (t - lam) + ((p n).eval t - bandCutoff lam α δ t)|
            ≤ |((q n).eval t - bandOffInv lam α δ t) * (t - lam)| + |(p n).eval t - bandCutoff lam α δ t| :=
              abs_add_le _ _
          _ = |(q n).eval t - bandOffInv lam α δ t| * |t - lam| + |(p n).eval t - bandCutoff lam α δ t| := by
              rw [abs_mul]
          _ ≤ (1 / ((n : ℝ) + 1)) * M + 1 / ((n : ℝ) + 1) :=
              add_le_add (mul_le_mul hεq.le hMt (abs_nonneg _) (by positivity)) hεp.le
      · have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [zero_mul, add_zero] using (hinv.mul (tendsto_const_nhds (x := M))).add hinv
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  have hoff_lb : ∀ ψ : H, (α + δ) * ‖(1 - E) ψ‖ ≤ ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)‖ := by
    intro ψ
    have h1mE_idem : (1 - E).comp (1 - E) = 1 - E := by
      ext1 x
      have h := congrArg (fun f => f x) hE_idem
      simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub] at h ⊢
      rw [h]; abel
    have hstep : (1 - E) ψ = R_off ((T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)) := by
      have h1 := congrArg (fun f => f ((1 - E) ψ)) hR_inv
      have h2 := congrArg (fun f => f ψ) h1mE_idem
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [h1, h2]
    have hle : ‖(1 - E) ψ‖ ≤ (α + δ)⁻¹ * ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)‖ := by
      calc ‖(1 - E) ψ‖ = ‖R_off ((T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ))‖ := by conv_lhs => rw [hstep]
        _ ≤ ‖R_off‖ * ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)‖ := R_off.le_opNorm _
        _ ≤ (α + δ)⁻¹ * ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) ψ)‖ :=
            mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
    have hpos : 0 < α + δ := by linarith
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  -- 7. Uniqueness of isolated-band projector
  have huniq : ∀ P : H →L[ℝ] H, P.comp T = T.comp P →
      (∀ ψ, ‖(T - lam • (1 : H →L[ℝ] H)) (P ψ)‖ ≤ α * ‖P ψ‖) →
      (∀ ψ, (α + δ) * ‖(1 - P) ψ‖ ≤ ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - P) ψ)‖) →
      P = E := by
    intro P hPT hP_in hP_out
    have hPE : P.comp E = E.comp P := hcomm_all P hPT
    have hE_in : ∀ ψ, ‖(T - lam • (1 : H →L[ℝ] H)) (E ψ)‖ ≤ α * ‖E ψ‖ := fun ψ => by
      have h := congrArg (fun f => f ψ) hE_idem
      simp only [ContinuousLinearMap.comp_apply] at h
      conv_lhs => rw [← h]
      calc ‖((T - lam • (1 : H →L[ℝ] H)).comp E) (E ψ)‖
          ≤ ‖(T - lam • (1 : H →L[ℝ] H)).comp E‖ * ‖E ψ‖ := ((T - lam • 1).comp E).le_opNorm _
        _ ≤ α * ‖E ψ‖ := mul_le_mul_of_nonneg_right hband_norm (norm_nonneg _)
    ext1 ψ
    have h1 : (1 - E) (P ψ) = 0 := by
      have hcomm1 : (1 - E) (P ψ) = P ((1 - E) ψ) := by
        have h := congrArg (fun f => f ψ) hPE
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub] at h ⊢
        rw [h]
      have hlb := hoff_lb (P ψ)
      have hub : ‖(T - lam • (1 : H →L[ℝ] H)) ((1 - E) (P ψ))‖ ≤ α * ‖(1 - E) (P ψ)‖ := by
        rw [hcomm1]; exact hP_in ((1 - E) ψ)
      have h0 : ‖(1 - E) (P ψ)‖ = 0 := by nlinarith [norm_nonneg ((1 - E) (P ψ))]
      exact norm_eq_zero.mp h0
    have h2 : E ((1 - P) ψ) = 0 := by
      have hcomm2 : E ((1 - P) ψ) = (1 - P) (E ψ) := by
        have h := congrArg (fun f => f ψ) hPE
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub] at h ⊢
        rw [h]
      have hlb : (α + δ) * ‖E ((1 - P) ψ)‖ ≤ ‖(T - lam • (1 : H →L[ℝ] H)) (E ((1 - P) ψ))‖ := by
        rw [hcomm2]; exact hP_out (E ψ)
      have hub := hE_in ((1 - P) ψ)
      have h0 : ‖E ((1 - P) ψ)‖ = 0 := by nlinarith [norm_nonneg (E ((1 - P) ψ))]
      exact norm_eq_zero.mp h0
    have heq1 : P ψ = E (P ψ) := by
      have : P ψ - E (P ψ) = 0 := h1
      exact sub_eq_zero.mp this
    have heq2 : E ψ = E (P ψ) := by
      have : E ψ - E (P ψ) = 0 := by simpa [map_sub] using h2
      exact sub_eq_zero.mp this
    exact heq1.trans heq2.symm
  exact ⟨E, hE_sa, hE_idem, hE_norm, hET, hcomm_all, hband_norm, hoff_lb, huniq⟩

/-- **Remark 5.5 (`rem:ghost-birth`, complete concrete separated-band realization)**:
For ANY lifted realization `R : LiftedRealization hM sd T_under Q α` with `s ≥ 2` (`hs : 1 < sd.s`),
eigenvalue index `i : Fin sd.s`, and band separation `0 < α < eigGap sd hs i / 2`, constructs the
unique concrete bounded self-adjoint separated-band spectral projection `E_i : SheetSpace N →L[ℝ] SheetSpace N`
of `R.op` onto `[λ_i - α, λ_i + α]` and proves:
1. `E_i` is the unique self-adjoint orthogonal projection (`E_i ∘ E_i = E_i`, `‖E_i‖ ≤ 1`) commuting
   with `R.op` whose range satisfies `‖(R.op - λ_i I) (E_i ψ)‖ ≤ α ‖E_i ψ‖` and whose orthogonal
   complement satisfies `(g_i - α) ‖(1 - E_i) ψ‖ ≤ ‖(R.op - λ_i I) ((1 - E_i) ψ)‖` (ruling out
   vacuous witnesses such as `E_i = 0`);
2. `H_i := α⁻¹ • ((R.op - λ_i I) ∘ E_i)` satisfies `‖H_i‖ ≤ 1`;
3. All three core-alignment / leakage bounds of Remark 5.5 hold directly for `E_i`:
   - `∀ ψ, ‖(A₀ - λ_i I) (E_i ψ)‖ ≤ 2 α ‖E_i ψ‖`,
   - `‖(1 - E_i^{(0)}) ∘ E_i‖ ≤ 2 α / g_i`,
   - `‖(1 - Π_i) ∘ D ∘ E_i‖ ≤ 2 α ‖D‖ / g_i`;
4. Exact projected polynomial Taylor identity for EVERY `p ∈ ℝ[X]` and `φ ∈ SheetSpace N`:
   `E_i (p(R.op) φ) = ∑_{d = 0}^{deg p} (α^d / d!) p^{(d)}(λ_i) H_i^d (E_i φ)`. -/
theorem theorem_remark_ghost_birth_complete {N M_k M : ℕ} {hM : M_k ≤ M}
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hs : 1 < sd.s) (i : Fin sd.s)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ} {Q : Matrix (Fin N) (Fin M) ℝ} {α : ℝ}
    (R : LiftedRealization hM sd T_under Q α)
    (hα_pos : 0 < α) (hsep : α < eigGap sd hs i / 2) :
    ∃ E_i : SheetSpace N →L[ℝ] SheetSpace N,
      let H_i : SheetSpace N →L[ℝ] SheetSpace N :=
        α⁻¹ • ((R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i)
      (∀ x y, ⟪E_i x, y⟫_ℝ = ⟪x, E_i y⟫_ℝ) ∧
      E_i.comp E_i = E_i ∧
      ‖E_i‖ ≤ 1 ∧
      E_i.comp R.op = R.op.comp E_i ∧
      (∀ ψ : SheetSpace N,
        (eigGap sd hs i - α) * ‖(1 - E_i) ψ‖ ≤
          ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - E_i) ψ)‖) ∧
      (∀ P : SheetSpace N →L[ℝ] SheetSpace N, P.comp R.op = R.op.comp P →
        (∀ ψ : SheetSpace N,
          ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (P ψ)‖ ≤ α * ‖P ψ‖) →
        (∀ ψ : SheetSpace N,
          (eigGap sd hs i - α) * ‖(1 - P) ψ‖ ≤
            ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - P) ψ)‖) →
        P = E_i) ∧
      ‖H_i‖ ≤ 1 ∧
      (∀ ψ : SheetSpace N,
        ‖(sheetMap A - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i ψ)‖ ≤
          2 * α * ‖E_i ψ‖) ∧
      ‖(1 - sheetMap (sd.proj i)).comp E_i‖ ≤ 2 * α / eigGap sd hs i ∧
      ‖(matCLM ((1 : Matrix (Fin N) (Fin N) ℝ) - sd.proj i)).comp (R.D.comp E_i)‖ ≤
        2 * α * ‖R.D‖ / eigGap sd hs i ∧
      (∀ (p : Polynomial ℝ) (φ : SheetSpace N),
        E_i (Polynomial.aeval R.op p φ) =
          ∑ d ∈ Finset.range (p.natDegree + 1),
            (α ^ d / (d.factorial : ℝ) * (Polynomial.derivative^[d] p).eval (sd.lam i)) •
              ((H_i ^ d) (E_i φ))) := by
  set g_i := eigGap sd hs i
  set δ := g_i - 2 * α
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set S : Set ℝ := {t : ℝ | ∃ j : Fin sd.s, |t - sd.lam j| ≤ α}
  have hS_ne : S.Nonempty := ⟨sd.lam i, i, by simp [hα_pos.le]⟩
  have hres : ∀ t : ℝ, t ∉ S → IsUnit (R.op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) := by
    intro t ht
    have hnot : ∀ j : Fin sd.s, α < |t - sd.lam j| := by
      intro j; by_contra hle; exact ht ⟨j, not_lt.mp hle⟩
    obtain ⟨j₀, hj₀⟩ := exists_specDist_eq sd t
    have hdist_gt : α < specDist sd t := by rw [hj₀]; exact hnot j₀
    have hmem : t ∉ spectrum ℝ R.op := fun hmem => by
      obtain ⟨j, hj⟩ := (lemma_core_identities R).2.2.2.2 t hmem
      exact ht ⟨j, hj⟩
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hmem
    have hneg : R.op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N) =
        -(t • (1 : SheetSpace N →L[ℝ] SheetSpace N) - R.op) := by abel
    rw [hneg]
    exact hmem.neg
  set a : ℝ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ sd.lam - α
  set b : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ sd.lam + α
  have hS_sub : S ⊆ Set.Icc a b := by
    intro t ⟨j, hj⟩
    have hj_lo : Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ sd.lam ≤ sd.lam j :=
      Finset.inf'_le sd.lam (Finset.mem_univ j)
    have hj_hi : sd.lam j ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ sd.lam :=
      Finset.le_sup' sd.lam (Finset.mem_univ j)
    have habs := abs_le.mp hj
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hisol : ∀ t ∈ S, |t - sd.lam i| ≤ α ∨ α + δ ≤ |t - sd.lam i| := by
    intro t ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl hj
    · right
      have hgap : g_i ≤ |sd.lam j - sd.lam i| := eigGap_le sd hs i j hji
      have htri : |sd.lam j - sd.lam i| ≤ |t - sd.lam j| + |t - sd.lam i| := by
        calc |sd.lam j - sd.lam i| = |(sd.lam j - t) + (t - sd.lam i)| := by ring_nf
          _ ≤ |sd.lam j - t| + |t - sd.lam i| := abs_add_le _ _
          _ = |t - sd.lam j| + |t - sd.lam i| := by rw [abs_sub_comm]
      dsimp only [δ]; linarith
  obtain ⟨E_i, hE_sa, hE_idem, hE_norm, hET, _, hband_norm, hcomplement, huniq⟩ :=
    band_projector_of_isolated_band R.op_selfAdj hS_ne hres hS_sub hα_pos hδ_pos hisol
  have hwidth : α + δ = eigGap sd hs i - α := by dsimp only [δ, g_i]; ring
  refine ⟨E_i, hE_sa, hE_idem, hE_norm, hET, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Orthogonal complement lower bound `(g_i - α) ‖(1 - E_i) ψ‖ ≤ ‖(R.op - λ_i I) ((1 - E_i) ψ)‖`
    rwa [hwidth] at hcomplement
  · -- Uniqueness of the isolated-band spectral projection `E_i`
    intro P hPT hP_in hP_out
    rw [← hwidth] at hP_out
    exact huniq P hPT hP_in hP_out
  · -- `‖H_i‖ ≤ 1`
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
    calc α⁻¹ * ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i‖
        ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hband_norm (inv_pos.mpr hα_pos).le
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  · have hE_band : ∀ ψ : SheetSpace N,
        ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i ψ)‖ ≤ α * ‖E_i ψ‖ := by
      intro ψ
      have h := congrArg (fun f => f ψ) hE_idem
      simp only [ContinuousLinearMap.comp_apply] at h
      conv_lhs => rw [← h]
      calc ‖((R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i) (E_i ψ)‖
          ≤ ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i‖ * ‖E_i ψ‖ :=
            ((R.op - sd.lam i • 1).comp E_i).le_opNorm _
        _ ≤ α * ‖E_i ψ‖ := mul_le_mul_of_nonneg_right hband_norm (norm_nonneg _)
    exact (remark_ghost_birth hs i R E_i hE_norm hE_band).1
  · have hE_band : ∀ ψ : SheetSpace N,
        ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i ψ)‖ ≤ α * ‖E_i ψ‖ := by
      intro ψ
      have h := congrArg (fun f => f ψ) hE_idem
      simp only [ContinuousLinearMap.comp_apply] at h
      conv_lhs => rw [← h]
      calc ‖((R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i) (E_i ψ)‖
          ≤ ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i‖ * ‖E_i ψ‖ :=
            ((R.op - sd.lam i • 1).comp E_i).le_opNorm _
        _ ≤ α * ‖E_i ψ‖ := mul_le_mul_of_nonneg_right hband_norm (norm_nonneg _)
    exact (remark_ghost_birth hs i R E_i hE_norm hE_band).2.1
  · have hE_band : ∀ ψ : SheetSpace N,
        ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i ψ)‖ ≤ α * ‖E_i ψ‖ := by
      intro ψ
      have h := congrArg (fun f => f ψ) hE_idem
      simp only [ContinuousLinearMap.comp_apply] at h
      conv_lhs => rw [← h]
      calc ‖((R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i) (E_i ψ)‖
          ≤ ‖(R.op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp E_i‖ * ‖E_i ψ‖ :=
            ((R.op - sd.lam i • 1).comp E_i).le_opNorm _
        _ ≤ α * ‖E_i ψ‖ := mul_le_mul_of_nonneg_right hband_norm (norm_nonneg _)
    exact (remark_ghost_birth hs i R E_i hE_norm hE_band).2.2
  · intro p φ
    exact projected_taylor_identity R.op E_i hE_idem hET (sd.lam i) hα_pos.ne' p φ

/-- **Remark 5.5 (`rem:ghost-birth`, zero-radius `α = 0` operator identity)**:
At zero perturbation radius (`R.op = sheetMap A`), the core eigenprojection
`E_i^{(0)} = sheetMap (sd.proj i)` satisfies `E_i^{(0)} ∘ p(A₀) = p(λ_i) • E_i^{(0)}`
for every real polynomial `p ∈ ℝ[X]`. -/
theorem theorem_remark_ghost_birth_zero_radius {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) (i : Fin sd.s) (p : Polynomial ℝ) :
    (sheetMap (sd.proj i)).comp (Polynomial.aeval (sheetMap A) p) =
      p.eval (sd.lam i) • sheetMap (sd.proj i) := by
  classical
  rw [sd.aeval_sheetMap p, clm_comp_sum, Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.comp_smul, sd.coreProj_idem i]
  · intro j _ hji
    rw [ContinuousLinearMap.comp_smul, sd.coreProj_orth hji.symm, smul_zero]
  · simp

/-- **Remark 4.3 (`rem:greenbaum-cluster`, exact band-projection identification under `α < g_i / 2`)**:
When `A_op = A₀ + α B` (`B` self-adjoint, `‖B‖ ≤ 1`, `0 < α < eigGap sd hs i / 2`) commutes with
the core projection `E_i^{(0)} = sheetMap (sd.proj i)`, the unique isolated-band spectral projection
`E_i(A_op)` onto `[λ_i - α, λ_i + α]` equals `E_i^{(0)}` identically. -/
theorem remark_greenbaum_cluster_band_identification {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A) (hs : 1 < sd.s) (i : Fin sd.s)
    (B : SheetSpace N →L[ℝ] SheetSpace N)
    (hB_sa : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (hB_norm : ‖B‖ ≤ 1)
    (hB_comm : B.comp (sheetMap (sd.proj i)) = (sheetMap (sd.proj i)).comp B)
    {α : ℝ} (hα_pos : 0 < α) (hsep : α < eigGap sd hs i / 2) :
    let A_op : SheetSpace N →L[ℝ] SheetSpace N := sheetMap A + α • B
    let E₀ : SheetSpace N →L[ℝ] SheetSpace N := sheetMap (sd.proj i)
    E₀.comp A_op = A_op.comp E₀ ∧
    (∀ ψ, ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E₀ ψ)‖ ≤ α * ‖E₀ ψ‖) ∧
    (∀ ψ, (eigGap sd hs i - α) * ‖(1 - E₀) ψ‖ ≤
      ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - E₀) ψ)‖) ∧
    (∀ E_i : SheetSpace N →L[ℝ] SheetSpace N,
      E_i.comp A_op = A_op.comp E_i →
      (∀ ψ, ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E_i ψ)‖ ≤ α * ‖E_i ψ‖) →
      (∀ ψ, (eigGap sd hs i - α) * ‖(1 - E_i) ψ‖ ≤
        ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - E_i) ψ)‖) →
      E_i = E₀) := by
  intro A_op E₀
  set g_i := eigGap sd hs i
  set δ := g_i - 2 * α
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hA_sa : ∀ x y, ⟪A_op x, y⟫_ℝ = ⟪x, A_op y⟫_ℝ := fun x y => by
    have hA0 : ∀ u v, ⟪sheetMap A u, v⟫_ℝ = ⟪u, sheetMap A v⟫_ℝ :=
      sheetMap_selfAdj sd.isHermitian
    dsimp only [A_op]
    change ⟪sheetMap A x + α • B x, y⟫_ℝ = ⟪x, sheetMap A y + α • B y⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hA0, hB_sa]
  have hA0_comm_E₀ : E₀.comp (sheetMap A) = (sheetMap A).comp E₀ := by
    dsimp only [E₀]
    rw [sheetMap_comp, sheetMap_comp]
    congr 1
    have hL : sd.proj i * A = sd.lam i • sd.proj i := by
      calc sd.proj i * A = sd.proj i * ∑ j : Fin sd.s, sd.lam j • sd.proj j :=
              congrArg (fun M => sd.proj i * M) sd.hA_eq
        _ = ∑ j : Fin sd.s, sd.proj i * (sd.lam j • sd.proj j) := Matrix.mul_sum _ _ _
        _ = sd.lam i • sd.proj i := by
              rw [Finset.sum_eq_single i]
              · rw [Matrix.mul_smul, sd.hproj_idem i]
              · intro j _ hji; rw [Matrix.mul_smul, sd.hproj_orth i j hji.symm, smul_zero]
              · simp
    have hR : A * sd.proj i = sd.lam i • sd.proj i := by
      calc A * sd.proj i = (∑ j : Fin sd.s, sd.lam j • sd.proj j) * sd.proj i :=
              congrArg (fun M => M * sd.proj i) sd.hA_eq
        _ = ∑ j : Fin sd.s, (sd.lam j • sd.proj j) * sd.proj i := Matrix.sum_mul _ _ _
        _ = sd.lam i • sd.proj i := by
              rw [Finset.sum_eq_single i]
              · rw [Matrix.smul_mul, sd.hproj_idem i]
              · intro j _ hji; rw [Matrix.smul_mul, sd.hproj_orth j i hji, smul_zero]
              · simp
    exact hL.trans hR.symm
  have hE₀_comm : E₀.comp A_op = A_op.comp E₀ := by
    ext1 x
    have h1 := congrArg (fun f => f x) hA0_comm_E₀
    have h2 := (congrArg (fun f => f x) hB_comm).symm
    simp only [E₀, ContinuousLinearMap.comp_apply] at h1 h2
    simp only [A_op, E₀, ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul,
      h1, h2]
  have hE₀_in : ∀ ψ, ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E₀ ψ)‖ ≤ α * ‖E₀ ψ‖ := by
    intro ψ
    have hA0_eq : sheetMap A (E₀ ψ) = sd.lam i • E₀ ψ := by
      have hmul : A * sd.proj i = sd.lam i • sd.proj i := by
        calc A * sd.proj i = (∑ j : Fin sd.s, sd.lam j • sd.proj j) * sd.proj i :=
                congrArg (fun M => M * sd.proj i) sd.hA_eq
          _ = ∑ j : Fin sd.s, (sd.lam j • sd.proj j) * sd.proj i := Matrix.sum_mul _ _ _
          _ = sd.lam i • sd.proj i := by
                rw [Finset.sum_eq_single i]
                · rw [Matrix.smul_mul, sd.hproj_idem i]
                · intro j _ hji; rw [Matrix.smul_mul, sd.hproj_orth j i hji, smul_zero]
                · simp
      have hcomp : (sheetMap A).comp E₀ = sd.lam i • E₀ := by
        dsimp only [E₀]; rw [sheetMap_comp, hmul, sheetMap_smul]
      exact congrArg (fun f => f ψ) hcomp
    have hred : (A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (E₀ ψ) = α • B (E₀ ψ) := by
      change sheetMap A (E₀ ψ) + α • B (E₀ ψ) - sd.lam i • E₀ ψ = α • B (E₀ ψ)
      rw [hA0_eq]; abel
    rw [hred, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    exact mul_le_mul_of_nonneg_left
      ((B.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)).trans_eq (one_mul _)))
      hα_pos.le
  have hE₀_out : ∀ ψ, (g_i - α) * ‖(1 - E₀) ψ‖ ≤
      ‖(A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) ((1 - E₀) ψ)‖ := by
    intro ψ
    have hrem := remark_greenbaum_cluster_block_commuting sd (0 : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N))
      B hB_norm i (by simp) hB_comm hα_pos.le (by linarith : α < g_i)
      (fun j hji => eigGap_le sd hs i j hji) ψ
    have hcomm_sub : (1 - E₀).comp (A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)) =
        (A_op - sd.lam i • (1 : SheetSpace N →L[ℝ] SheetSpace N)).comp (1 - E₀) := by
      ext1 w
      have h := congrArg (fun f => f w) hE₀_comm
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self,
        map_sub, map_smul, smul_sub] at h ⊢
      rw [h]; abel
    have heq := congrArg (fun f => f ψ) hcomm_sub
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [← heq]
    exact hrem.1
  refine ⟨hE₀_comm, hE₀_in, hE₀_out, fun E_i hEi_comm hEi_in hEi_out => ?_⟩
  set S : Set ℝ := {t : ℝ | ∃ j : Fin sd.s, |t - sd.lam j| ≤ α}
  have hS_ne : S.Nonempty := ⟨sd.lam i, i, by simp [hα_pos.le]⟩
  have hres : ∀ t : ℝ, t ∉ S → IsUnit (A_op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) := by
    intro t ht
    have hnot : ∀ j : Fin sd.s, α < |t - sd.lam j| := fun j => by
      by_contra hle; exact ht ⟨j, not_lt.mp hle⟩
    obtain ⟨j₀, hj₀⟩ := exists_specDist_eq sd t
    have hc_pos : 0 < specDist sd t - α := by rw [hj₀]; linarith [hnot j₀]
    have hlb : ∀ x : SheetSpace N,
        (specDist sd t - α) * ‖x‖ ≤ ‖(A_op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x‖ := by
      intro x
      have hcore : specDist sd t * ‖x‖ ≤ ‖(sheetMap A - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x‖ := by
        have hsq : (specDist sd t * ‖x‖) ^ 2 ≤
            ‖(sheetMap A - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x‖ ^ 2 := by
          rw [mul_pow, sd.coreProj_norm_sq_sum x, Finset.mul_sum, sd.coreOp_sub_smul_norm_sq t x]
          refine Finset.sum_le_sum fun j _ => ?_
          have hj_ge : specDist sd t ≤ |sd.lam j - t| := by
            rw [abs_sub_comm]; exact specDist_le sd t j
          have hnn : 0 ≤ specDist sd t := by
            rw [hj₀]; exact abs_nonneg _
          have hsq' : specDist sd t ^ 2 ≤ (sd.lam j - t) ^ 2 := by
            rw [← sq_abs (sd.lam j - t)]; exact pow_le_pow_left₀ hnn hj_ge 2
          exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
        nlinarith [mul_nonneg (show 0 ≤ specDist sd t by rw [hj₀]; exact abs_nonneg _) (norm_nonneg x),
          norm_nonneg ((sheetMap A - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x)]
      have hsplit : (sheetMap A - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x =
          (A_op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x - α • B x := by
        change sheetMap A x - t • x = (sheetMap A x + α • B x - t • x) - α • B x; abel
      have hB : ‖α • B x‖ ≤ α * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        exact mul_le_mul_of_nonneg_left
          ((B.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hB_norm (norm_nonneg x)).trans_eq (one_mul _)))
          hα_pos.le
      have htri := norm_sub_le ((A_op - t • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x) (α • B x)
      rw [← hsplit] at htri
      linarith
    exact isUnit_of_selfAdj_bounded_below (T := A_op - t • 1)
      (fun x y => by
        change ⟪A_op x - t • x, y⟫_ℝ = ⟪x, A_op y - t • y⟫_ℝ
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hA_sa])
      hc_pos hlb
  set a : ℝ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ sd.lam - α
  set b : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ sd.lam + α
  have hS_sub : S ⊆ Set.Icc a b := by
    intro t ⟨j, hj⟩
    have hj_lo := Finset.inf'_le sd.lam (Finset.mem_univ j)
    have hj_hi := Finset.le_sup' sd.lam (Finset.mem_univ j)
    have habs := abs_le.mp hj
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hisol : ∀ t ∈ S, |t - sd.lam i| ≤ α ∨ α + δ ≤ |t - sd.lam i| := by
    intro t ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl hj
    · right
      have hgap : g_i ≤ |sd.lam j - sd.lam i| := eigGap_le sd hs i j hji
      have htri : |sd.lam j - sd.lam i| ≤ |t - sd.lam j| + |t - sd.lam i| := by
        calc |sd.lam j - sd.lam i| = |(sd.lam j - t) + (t - sd.lam i)| := by ring_nf
          _ ≤ |sd.lam j - t| + |t - sd.lam i| := abs_add_le _ _
          _ = |t - sd.lam j| + |t - sd.lam i| := by rw [abs_sub_comm]
      dsimp only [δ]; linarith
  obtain ⟨E, _, _, _, _, _, _, _, huniq⟩ :=
    band_projector_of_isolated_band hA_sa hS_ne hres hS_sub hα_pos hδ_pos hisol
  have hαδ : α + δ = g_i - α := by dsimp only [δ]; ring
  rw [hαδ] at huniq
  exact (huniq E_i hEi_comm hEi_in hEi_out).trans (huniq E₀ hE₀_comm hE₀_in hE₀_out).symm

end IsolatedBandProjector

end

end BackwardError
