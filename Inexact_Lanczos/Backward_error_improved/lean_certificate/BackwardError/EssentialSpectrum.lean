module

public import BackwardError.ContinuousTail
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# EssentialSpectrum (Weyl & Fredholm Essential Spectrum and Finite-Rank Invariance)

Self-contained Hilbert-space formalization of the essential spectrum over any `[RCLike 𝕜]`
(simultaneously covering real `SheetSpace N` and complex prescribed-measure channel Hilbert spaces
`ChannelSpace`):

1. **Definitions** (`weylEssSpec`, `fredholmEssSpec`):
   - `lam ∈ weylEssSpec T` iff there exists an orthonormal sequence `u : ℕ → H` with
     `‖(T - (lam : 𝕜) • 1) (u n)‖ → 0` (singular Weyl sequence).
   - `lam ∈ fredholmEssSpec T` iff `T - (lam : 𝕜) • 1` fails to have finite-dimensional kernel
     and closed range.
2. **Spectral inclusion** (`weylEssSpec_subset_spectrum`): every `lam ∈ weylEssSpec T` obeys
   `(lam : 𝕜) ∈ spectrum 𝕜 T`.
3. **Bessel decay and finite-rank stability** (`orthonormal_inner_tendsto_zero`,
   `finiteRank_orthonormal_tendsto_zero`, `weylEssSpec_add_finiteRank`, `weylEssSpec_add_rankTwo`):
   for any finite-rank bounded operator `K` (`Module.Finite 𝕜 (LinearMap.range K.toLinearMap)`),
   `‖K (u n)‖ → 0` on every orthonormal sequence `u`, hence `weylEssSpec (T + K) = weylEssSpec T`.
4. **Weyl–Fredholm equivalence and spectral accumulation points (`weylEssSpec_eq_fredholmEssSpec`,
   `fredholmEssSpec_add_finiteRank`, `weylEssSpec_of_accPt_spectrum`, `accPt_Icc_of_lt`)**: for
   every bounded self-adjoint `T` on a Hilbert space `H`, `weylEssSpec T = fredholmEssSpec T`,
   whence `fredholmEssSpec (T + K) = fredholmEssSpec T` for every self-adjoint finite-rank `K`,
   and every accumulation point of `spectrum ℝ T` belongs to `weylEssSpec T = fredholmEssSpec T`.
5. **Direct-sum calculus** (`weylEssSpec_prodDiagCLM`, `weylEssSpec_prodDiagCLM_finite_left`,
   `weylEssSpec_piDiagCLM`): exact essential spectrum of block-diagonal direct sums on
   `WithLp 2 (H₁ × H₂)` and `PiLp 2 (fun i : Fin s => H i)`, including dropping finite-dimensional
   summands.
6. **Sheet-space specialization** (`sheet_coupled_essSpec_eq`): direct application to the rank-2
   coupling `ω (rankOne h χ + rankOne χ h)` on `SheetSpace N`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap Filter Topology

namespace BackwardError

noncomputable section

section Definitions

/-- Weyl essential spectrum of a bounded operator `T : H →L[𝕜] H`:
real `lam` admitting an orthonormal sequence `u : ℕ → H` with `‖(T - lam I) (u n)‖ → 0`. -/
def weylEssSpec {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : H →L[𝕜] H) : Set ℝ :=
  {lam : ℝ | ∃ u : ℕ → H, Orthonormal 𝕜 u ∧
    Tendsto (fun n => ‖(T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n)‖) atTop (𝓝 0)}

/-- Fredholm essential spectrum of a bounded operator `T : H →L[𝕜] H` (for self-adjoint `T`,
equivalently failure to be Fredholm): real `lam` where `T - lam I` fails to have both
finite-dimensional kernel and closed range. -/
def fredholmEssSpec {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (T : H →L[𝕜] H) : Set ℝ :=
  {lam : ℝ | ¬ (Module.Finite 𝕜 (LinearMap.ker (T - (lam : 𝕜) • (1 : H →L[𝕜] H)).toLinearMap) ∧
    IsClosed (LinearMap.range (T - (lam : 𝕜) • (1 : H →L[𝕜] H)).toLinearMap : Set H))}

/-- Rank-one bounded operator `x ↦ ⟪v, x⟫_𝕜 • u` over any `[RCLike 𝕜]`. -/
def rankOneK {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (u v : H) : H →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟪v, x⟫_𝕜 • u
      map_add' := fun x y => by rw [inner_add_right, add_smul]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, inner_smul_right, smul_smul] }
    (‖v‖ * ‖u‖)
    (fun x => by
      change ‖⟪v, x⟫_𝕜 • u‖ ≤ ‖v‖ * ‖u‖ * ‖x‖
      rw [norm_smul]
      have hcs := norm_inner_le_norm (𝕜 := 𝕜) v x
      calc ‖⟪v, x⟫_𝕜‖ * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hcs (norm_nonneg u)
        _ = ‖v‖ * ‖u‖ * ‖x‖ := by ring)

@[simp]
lemma rankOneK_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (u v x : H) : rankOneK (𝕜 := 𝕜) u v x = ⟪v, x⟫_𝕜 • u := rfl

lemma rankOneK_symm_selfAdj {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (u v : H) (x y : H) :
    ⟪(rankOneK (𝕜 := 𝕜) u v + rankOneK (𝕜 := 𝕜) v u) x, y⟫_𝕜 =
      ⟪x, (rankOneK (𝕜 := 𝕜) u v + rankOneK (𝕜 := 𝕜) v u) y⟫_𝕜 := by
  change ⟪⟪v, x⟫_𝕜 • u + ⟪u, x⟫_𝕜 • v, y⟫_𝕜 = ⟪x, ⟪v, y⟫_𝕜 • u + ⟪u, y⟫_𝕜 • v⟫_𝕜
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

lemma module_finite_range_rankOneK {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (u v : H) :
    Module.Finite 𝕜 (LinearMap.range (rankOneK (𝕜 := 𝕜) u v).toLinearMap) := by
  have hle : LinearMap.range (rankOneK (𝕜 := 𝕜) u v).toLinearMap ≤ Submodule.span 𝕜 ({u} : Set H) := by
    rintro _ ⟨x, rfl⟩
    change ⟪v, x⟫_𝕜 • u ∈ Submodule.span 𝕜 ({u} : Set H)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have hfin : Module.Finite 𝕜 (Submodule.span 𝕜 ({u} : Set H)) :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_singleton u)
  exact Submodule.finiteDimensional_of_le hle

lemma module_finite_range_add {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {K₁ K₂ : H →L[𝕜] H}
    (h₁ : Module.Finite 𝕜 (LinearMap.range K₁.toLinearMap))
    (h₂ : Module.Finite 𝕜 (LinearMap.range K₂.toLinearMap)) :
    Module.Finite 𝕜 (LinearMap.range (K₁ + K₂).toLinearMap) := by
  have hle : LinearMap.range (K₁ + K₂).toLinearMap ≤
      LinearMap.range K₁.toLinearMap ⊔ LinearMap.range K₂.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup : Module.Finite 𝕜 (LinearMap.range K₁.toLinearMap ⊔ LinearMap.range K₂.toLinearMap : Submodule 𝕜 H) :=
    Submodule.finiteDimensional_sup (LinearMap.range K₁.toLinearMap) (LinearMap.range K₂.toLinearMap)
  exact Submodule.finiteDimensional_of_le hle

lemma module_finite_range_smul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (c : 𝕜) {K : H →L[𝕜] H}
    (hK : Module.Finite 𝕜 (LinearMap.range K.toLinearMap)) :
    Module.Finite 𝕜 (LinearMap.range (c • K).toLinearMap) := by
  have hle : LinearMap.range (c • K).toLinearMap ≤ LinearMap.range K.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ c ⟨x, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

lemma module_finite_range_neg {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {K : H →L[𝕜] H}
    (hK : Module.Finite 𝕜 (LinearMap.range K.toLinearMap)) :
    Module.Finite 𝕜 (LinearMap.range (-K).toLinearMap) := by
  have heq : -K = (-1 : 𝕜) • K := by ext1 x; simp
  rw [heq]
  exact module_finite_range_smul (-1 : 𝕜) hK

/-- Every point of the Weyl essential spectrum belongs to the spectrum `spectrum 𝕜 T`. -/
theorem weylEssSpec_subset_spectrum {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) {lam : ℝ} (hlam : lam ∈ weylEssSpec T) :
    (lam : 𝕜) ∈ spectrum 𝕜 T := by
  obtain ⟨u, hu, htend⟩ := hlam
  intro hunit
  change IsUnit (algebraMap 𝕜 (H →L[𝕜] H) (lam : 𝕜) - T) at hunit
  rw [Algebra.algebraMap_eq_smul_one] at hunit
  have hunit' : IsUnit (T - (lam : 𝕜) • (1 : H →L[𝕜] H)) := by
    have hneg : T - (lam : 𝕜) • (1 : H →L[𝕜] H) = -((lam : 𝕜) • (1 : H →L[𝕜] H) - T) := by abel
    rw [hneg]; exact hunit.neg
  obtain ⟨U, hU⟩ := hunit'
  set V : H →L[𝕜] H := ↑U⁻¹
  have hVU : V * (T - (lam : 𝕜) • (1 : H →L[𝕜] H)) = 1 := by
    rw [← hU]; exact Units.inv_mul U
  have hle : ∀ n : ℕ, (1 : ℝ) ≤ ‖V‖ * ‖(T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n)‖ := fun n => by
    have h1 : V ((T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n)) = u n := by
      have := congrArg (fun f : H →L[𝕜] H => f (u n)) hVU
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using this
    calc (1 : ℝ) = ‖u n‖ := (hu.1 n).symm
      _ = ‖V ((T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n))‖ := by rw [h1]
      _ ≤ ‖V‖ * ‖(T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n)‖ := V.le_opNorm _
  have hlim : Tendsto (fun n => ‖V‖ * ‖(T - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖V‖)).mul htend
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
  linarith

end Definitions

section BesselAndFiniteRank

/-- Finite Bessel inequality for an orthonormal sequence `u : ℕ → H`. -/
lemma bessel_finset_sum_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ℕ → H} (hu : Orthonormal 𝕜 u) (v : H) (s : Finset ℕ) :
    ∑ i ∈ s, ‖⟪u i, v⟫_𝕜‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set p : H := ∑ i ∈ s, ⟪u i, v⟫_𝕜 • u i
  set w : H := v - p
  have hp_orth_w : ⟪p, w⟫_𝕜 = 0 := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_left]
    suffices h0 : ⟪u j, w⟫_𝕜 = 0 by rw [h0, mul_zero]
    dsimp only [w, p]
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 j]
      simp
    · intro i _ hij
      rw [inner_smul_right, hu.2 hij.symm, mul_zero]
    · intro hnj; exact absurd hj hnj
  have hp_norm_sq : ‖p‖ ^ 2 = ∑ i ∈ s, ‖⟪u i, v⟫_𝕜‖ ^ 2 := by
    have hre : ‖p‖ ^ 2 = RCLike.re ⟪p, p⟫_𝕜 := (inner_self_eq_norm_sq p).symm
    rw [hre]
    have hinner : ⟪p, p⟫_𝕜 = ∑ i ∈ s, (‖⟪u i, v⟫_𝕜‖ ^ 2 : 𝕜) := by
      dsimp only [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [inner_smul_left, inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 j]
        simp only [one_pow, RCLike.ofReal_one, mul_one]
        rw [mul_comm, RCLike.mul_conj]
      · intro i _ hij
        rw [inner_smul_right, hu.2 hij.symm, mul_zero]
      · intro hnj; exact absurd hj hnj
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖w‖ ^ 2 := by
    have hv : v = p + w := by dsimp only [w]; abel
    conv_lhs => rw [hv]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p w hp_orth_w
  rw [← hp_norm_sq, hpyth]
  linarith [sq_nonneg ‖w‖]

/-- Weak null convergence of every orthonormal sequence: `⟪v, u n⟫_𝕜 → 0`. -/
lemma orthonormal_inner_tendsto_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ℕ → H} (hu : Orthonormal 𝕜 u) (v : H) :
    Tendsto (fun n => ⟪v, u n⟫_𝕜) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ => ‖⟪u n, v⟫_𝕜‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun s => bessel_finset_sum_le hu v s)
  have hsq : Tendsto (fun n : ℕ => ‖⟪u n, v⟫_𝕜‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (‖⟪u n, v⟫_𝕜‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  rw [Real.sqrt_sq (norm_nonneg _), norm_inner_symm]

/-- Any bounded finite-rank operator sends every orthonormal sequence strongly to `0`. -/
lemma finiteRank_orthonormal_tendsto_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {K : H →L[𝕜] H}
    (hK : Module.Finite 𝕜 (LinearMap.range K.toLinearMap))
    {u : ℕ → H} (hu : Orthonormal 𝕜 u) :
    Tendsto (fun n => ‖K (u n)‖) atTop (𝓝 0) := by
  let R : Submodule 𝕜 H := LinearMap.range K.toLinearMap
  have : FiniteDimensional 𝕜 R := hK
  let b := stdOrthonormalBasis 𝕜 R
  have hnorm_sq : ∀ n : ℕ, ‖K (u n)‖ ^ 2 =
      ∑ j : Fin (Module.finrank 𝕜 R), ‖⟪K.adjoint (b j : H), u n⟫_𝕜‖ ^ 2 := by
    intro n
    let yn : R := ⟨K (u n), ⟨u n, rfl⟩⟩
    have h1 : ‖K (u n)‖ = ‖yn‖ := rfl
    have h2 : ‖yn‖ ^ 2 = ∑ j : Fin (Module.finrank 𝕜 R), ‖⟪b j, yn⟫_𝕜‖ ^ 2 := by
      have hrepr := b.repr.norm_map yn
      rw [← hrepr, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [OrthonormalBasis.repr_apply_apply]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : ⟪b j, yn⟫_𝕜 = ⟪(b j : H), K (u n)⟫_𝕜 := rfl
    rw [hsub, ← ContinuousLinearMap.adjoint_inner_left]
  have hsq_tend : Tendsto (fun n : ℕ => ‖K (u n)‖ ^ 2) atTop (𝓝 0) := by
    have hfin_sum : ∀ s : Finset (Fin (Module.finrank 𝕜 R)),
        Tendsto (fun n : ℕ => ∑ j ∈ s, ‖⟪K.adjoint (b j : H), u n⟫_𝕜‖ ^ 2) atTop (𝓝 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_tend : Tendsto (fun n : ℕ => ‖⟪K.adjoint (b a : H), u n⟫_𝕜‖ ^ 2) atTop (𝓝 0) := by
          have h := ((orthonormal_inner_tendsto_zero hu (K.adjoint (b a : H))).norm).pow 2
          simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using h
        have hadd := ha_tend.add ih
        rw [add_zero] at hadd
        exact hadd.congr fun n => (Finset.sum_insert ha).symm
    exact (hfin_sum Finset.univ).congr fun n => (hnorm_sq n).symm
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (‖K (u n)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)

/-- **Weyl invariance under finite-rank perturbations**: for any bounded operator `T` and any
finite-rank bounded operator `K` on a Hilbert space `H`, `weylEssSpec (T + K) = weylEssSpec T`. -/
theorem weylEssSpec_add_finiteRank {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T K : H →L[𝕜] H)
    (hK : Module.Finite 𝕜 (LinearMap.range K.toLinearMap)) :
    weylEssSpec (T + K) = weylEssSpec T := by
  have hsub : ∀ (A B : H →L[𝕜] H), Module.Finite 𝕜 (LinearMap.range B.toLinearMap) →
      weylEssSpec (A + B) ⊆ weylEssSpec A := by
    intro A B hB lam ⟨u, hu, htend⟩
    refine ⟨u, hu, ?_⟩
    have hB0 := finiteRank_orthonormal_tendsto_zero hB hu
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [add_zero] using htend.add hB0)
    have hsplit : (A - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n) =
        ((A + B) - (lam : 𝕜) • (1 : H →L[𝕜] H)) (u n) - B (u n) := by
      change A (u n) - (lam : 𝕜) • u n = (A (u n) + B (u n) - (lam : 𝕜) • u n) - B (u n)
      abel
    rw [hsplit]
    exact norm_sub_le _ _
  refine Set.Subset.antisymm (hsub T K hK) ?_
  have h := hsub (T + K) (-K) (module_finite_range_neg hK)
  simpa only [add_neg_cancel_right] using h

/-- Specialization of `weylEssSpec_add_finiteRank` to symmetric rank-2 coupling
`ω • (rankOneK u v + rankOneK v u)`. -/
theorem weylEssSpec_add_rankTwo {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) (ω : 𝕜) (u v : H) :
    weylEssSpec (T + ω • (rankOneK (𝕜 := 𝕜) u v + rankOneK (𝕜 := 𝕜) v u)) = weylEssSpec T :=
  weylEssSpec_add_finiteRank T _
    (module_finite_range_smul ω
      (module_finite_range_add (module_finite_range_rankOneK u v)
        (module_finite_range_rankOneK v u)))

end BesselAndFiniteRank

section WeylFredholmEquivalence

/-- In a Hilbert space, the sum of a closed subspace `W` and a finite-dimensional subspace `M`
is closed. -/
lemma isClosed_sup_finiteDimensional {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (W M : Submodule 𝕜 H) (hW : IsClosed (W : Set H)) [FiniteDimensional 𝕜 M] :
    IsClosed ((W ⊔ M : Submodule 𝕜 H) : Set H) := by
  have : CompleteSpace W := hW.completeSpace_coe
  let P : H →L[𝕜] H := Wᗮ.starProjection
  let M' : Submodule 𝕜 H := M.map P.toLinearMap
  have : FiniteDimensional 𝕜 M' := Module.Finite.map M P.toLinearMap
  have hM'_closed : IsClosed (M' : Set H) := M'.isClosed_of_finiteDimensional
  have hpre : ((W ⊔ M : Submodule 𝕜 H) : Set H) = P ⁻¹' (M' : Set H) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage]
    constructor
    · intro hx
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨w, hw, m, hm, rfl⟩
      have hPw : P w = 0 := by
        refine Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) ?_
        rw [sub_zero]
        exact W.le_orthogonal_orthogonal hw
      rw [map_add, hPw, zero_add]
      exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, hPm⟩
      have hPm' : P m = P x := hPm
      have hPsub : P (x - m) = 0 := by rw [map_sub, hPm', sub_self]
      have hmem_orth : x - m ∈ Wᗮᗮ := by
        have h := Wᗮ.sub_starProjection_mem_orthogonal (x - m)
        simpa only [P, hPsub, sub_zero] using h
      have hmem_W : x - m ∈ W := by rwa [W.orthogonal_orthogonal] at hmem_orth
      have hx_eq : x = (x - m) + m := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hmem_W hm
  rw [hpre]
  exact hM'_closed.preimage P.continuous

/-- For a bounded operator `S` on a Hilbert space, if `S` is bounded below on `Fᗮ` for some
finite-dimensional subspace `F`, then `range S` is closed. -/
lemma isClosed_range_of_boundedBelow_on_orth {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : H →L[𝕜] H)
    (F : Submodule 𝕜 H) [FiniteDimensional 𝕜 F]
    {c : ℝ} (hc : 0 < c) (hbound : ∀ v ∈ Fᗮ, c * ‖v‖ ≤ ‖S v‖) :
    IsClosed (LinearMap.range S.toLinearMap : Set H) := by
  have : CompleteSpace F := F.isClosed_of_finiteDimensional.completeSpace_coe
  have hW_closed : IsClosed ((Fᗮ.map S.toLinearMap : Submodule 𝕜 H) : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend => ?_
    have hex : ∀ n, ∃ v ∈ Fᗮ, S v = u n := fun n => hu_mem n
    choose v hv_mem hv_eq using hex
    have hu_cau : CauchySeq u := hu_tend.cauchySeq
    have hv_cau : CauchySeq v := by
      rw [Metric.cauchySeq_iff] at hu_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu_cau (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm, ← hv_eq m, ← hv_eq n, ← map_sub] at h1
      have h2 := hbound (v m - v n) (Fᗮ.sub_mem (hv_mem m) (hv_mem n))
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hv_cau
    have hv₀_mem : v₀ ∈ Fᗮ :=
      (Submodule.isClosed_orthogonal F).mem_of_tendsto hv₀ (Eventually.of_forall hv_mem)
    have hSv₀ : Tendsto (fun n => S (v n)) atTop (𝓝 (S v₀)) :=
      (S.continuous.continuousAt.tendsto).comp hv₀
    have heq : (fun n => S (v n)) = u := funext hv_eq
    rw [heq] at hSv₀
    exact ⟨v₀, hv₀_mem, (tendsto_nhds_unique hu_tend hSv₀).symm⟩
  have hM_fin : FiniteDimensional 𝕜 (F.map S.toLinearMap) := Module.Finite.map F S.toLinearMap
  have hrange_eq : LinearMap.range S.toLinearMap =
      Fᗮ.map S.toLinearMap ⊔ F.map S.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : x = (x - F.starProjection x) + F.starProjection x := by abel
      rw [hx, map_add]
      exact Submodule.add_mem_sup
        ⟨x - F.starProjection x, F.sub_starProjection_mem_orthogonal x, rfl⟩
        ⟨F.starProjection x, F.starProjection_apply_mem x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
      · rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  rw [hrange_eq]
  exact isClosed_sup_finiteDimensional (Fᗮ.map S.toLinearMap) (F.map S.toLinearMap) hW_closed

/-- Helper: inductive construction of an orthonormal sequence inside an infinite-dimensional
subspace `K` of a Hilbert space. -/
lemma exists_orthonormal_in_infinite_submodule {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (K : Submodule 𝕜 H) (hinf : ¬ Module.Finite 𝕜 K) :
    ∃ u : ℕ → H, (∀ n, u n ∈ K) ∧ Orthonormal 𝕜 u := by
  have hstep : ∀ (n : ℕ) (f : Fin n → H), (∀ i, f i ∈ K) →
      ∃ w : H, w ∈ K ∧ ‖w‖ = 1 ∧ ∀ i : Fin n, ⟪f i, w⟫_𝕜 = 0 := by
    intro n f hf
    let V : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range f)
    have hV_le : V ≤ K := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)
    have : FiniteDimensional 𝕜 V := Module.Finite.span_of_finite 𝕜 (Set.finite_range f)
    have : CompleteSpace V := V.isClosed_of_finiteDimensional.completeSpace_coe
    have hnot : ¬ K ≤ V := fun hKV => hinf (Submodule.finiteDimensional_of_le hKV)
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨x, hxK, hxV⟩ := hnot
    set z : H := x - V.starProjection x
    have hzK : z ∈ K := K.sub_mem hxK (hV_le (V.starProjection_apply_mem x))
    have hz_ne : z ≠ 0 := by
      intro h0
      have hx_eq : x = V.starProjection x := sub_eq_zero.mp h0
      rw [hx_eq] at hxV
      exact hxV (V.starProjection_apply_mem x)
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    refine ⟨(‖z‖⁻¹ : 𝕜) • z, K.smul_mem _ hzK, ?_, fun i => ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hzn_pos,
        inv_mul_cancel₀ hzn_pos.ne']
    · rw [inner_smul_right]
      have horth := V.sub_starProjection_mem_orthogonal x
      have hfi : f i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      have h0 : ⟪f i, z⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).mp horth (f i) hfi
      rw [h0, mul_zero]
  let build : (n : ℕ) → { p : Fin n → H // (∀ i, p i ∈ K) ∧ Orthonormal 𝕜 p } :=
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
      (fun n prev =>
        let h := hstep n prev.1 prev.2.1
        ⟨Fin.snoc prev.1 (Classical.choose h),
          fun i => Fin.lastCases (by simpa [Fin.snoc_last] using (Classical.choose_spec h).1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.1 j) i,
          ⟨fun i => Fin.lastCases (by simpa [Fin.snoc_last] using (Classical.choose_spec h).2.1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.2.1 j) i,
           fun i j hij => by
            revert hij
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun h' => absurd rfl h') (fun j' _ => ?_) j
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using
                inner_eq_zero_symm.mp ((Classical.choose_spec h).2.2 j')
            · refine Fin.lastCases (fun _ => ?_) (fun j' h' => ?_) j
              · simpa [Fin.snoc_last, Fin.snoc_castSucc] using (Classical.choose_spec h).2.2 i'
              · have hij' : i' ≠ j' := fun heq => h' (congrArg Fin.castSucc heq)
                simpa [Fin.snoc_castSucc] using prev.2.2.2 hij'⟩⟩)
  have hagree : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hlt : i.1 < k := Nat.lt_of_lt_of_le i.2 hmk
      have hsnoc : (build (k + 1)).1 (Fin.castSucc ⟨i.1, hlt⟩) = (build k).1 ⟨i.1, hlt⟩ := by
        dsimp only [build]
        exact Fin.snoc_castSucc (α := fun _ => H) _ _ ⟨i.1, hlt⟩
      exact hsnoc.trans (ih i)
  refine ⟨fun n => (build (n + 1)).1 (Fin.last n), fun n => (build (n + 1)).2.1 (Fin.last n),
    ⟨fun n => (build (n + 1)).2.2.1 (Fin.last n), fun m n hmn => ?_⟩⟩
  dsimp only
  set N := max m n + 1
  have hmN : m + 1 ≤ N := by omega
  have hnN : n + 1 ≤ N := by omega
  have hm_eq : (build (m + 1)).1 (Fin.last m) = (build N).1 ⟨m, by omega⟩ :=
    (hagree (m + 1) N hmN (Fin.last m)).symm
  have hn_eq : (build (n + 1)).1 (Fin.last n) = (build N).1 ⟨n, by omega⟩ :=
    (hagree (n + 1) N hnN (Fin.last n)).symm
  rw [hm_eq, hn_eq]
  exact (build N).2.2.2 (by intro heq; exact hmn (congrArg Fin.val heq))

/-- Helper: inductive construction of an orthonormal Weyl sequence when `range S` is not closed. -/
lemma exists_weyl_seq_of_not_closed_range {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (S : H →L[𝕜] H)
    (hnot : ¬ IsClosed (LinearMap.range S.toLinearMap : Set H)) :
    ∃ u : ℕ → H, Orthonormal 𝕜 u ∧ Tendsto (fun n => ‖S (u n)‖) atTop (𝓝 0) := by
  have hstep : ∀ (n : ℕ) (f : Fin n → H),
      ∃ w : H, ‖w‖ = 1 ∧ ‖S w‖ < 1 / ((n : ℝ) + 1) ∧ ∀ i : Fin n, ⟪f i, w⟫_𝕜 = 0 := by
    intro n f
    let F : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range f)
    have : FiniteDimensional 𝕜 F := Module.Finite.span_of_finite 𝕜 (Set.finite_range f)
    have hex : ∃ v ∈ Fᗮ, ‖S v‖ < (1 / ((n : ℝ) + 1)) * ‖v‖ := by
      by_contra hno
      push Not at hno
      exact hnot (isClosed_range_of_boundedBelow_on_orth S F (by positivity) hno)
    obtain ⟨v, hv_orth, hv_lt⟩ := hex
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, mul_zero] at hv_lt
      exact lt_irrefl 0 hv_lt
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨(‖v‖⁻¹ : 𝕜) • v, ?_, ?_, fun i => ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hvn_pos,
        inv_mul_cancel₀ hvn_pos.ne']
    · rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hvn_pos]
      calc ‖v‖⁻¹ * ‖S v‖ < ‖v‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖v‖) :=
            mul_lt_mul_of_pos_left hv_lt (inv_pos.mpr hvn_pos)
        _ = 1 / ((n : ℝ) + 1) := by field_simp [hvn_pos.ne']
    · rw [inner_smul_right]
      have hfi : f i ∈ F := Submodule.subset_span ⟨i, rfl⟩
      have h0 : ⟪f i, v⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).mp hv_orth (f i) hfi
      rw [h0, mul_zero]
  let build : (n : ℕ) → { p : Fin n → H // Orthonormal 𝕜 p ∧
      ∀ i : Fin n, ‖S (p i)‖ < 1 / ((i.1 : ℝ) + 1) } :=
    Nat.rec
      ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
      (fun n prev =>
        let h := hstep n prev.1
        ⟨Fin.snoc prev.1 (Classical.choose h),
          ⟨fun i => Fin.lastCases (by simpa [Fin.snoc_last] using (Classical.choose_spec h).1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.1.1 j) i,
           fun i j hij => by
            revert hij
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun h' => absurd rfl h') (fun j' _ => ?_) j
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using
                inner_eq_zero_symm.mp ((Classical.choose_spec h).2.2 j')
            · refine Fin.lastCases (fun _ => ?_) (fun j' h' => ?_) j
              · simpa [Fin.snoc_last, Fin.snoc_castSucc] using (Classical.choose_spec h).2.2 i'
              · have hij' : i' ≠ j' := fun heq => h' (congrArg Fin.castSucc heq)
                simpa [Fin.snoc_castSucc] using prev.2.1.2 hij'⟩,
          fun i => Fin.lastCases (by simpa [Fin.snoc_last] using (Classical.choose_spec h).2.1)
            (fun j => by simpa [Fin.snoc_castSucc] using prev.2.2 j) i⟩)
  have hagree : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hlt : i.1 < k := Nat.lt_of_lt_of_le i.2 hmk
      have hsnoc : (build (k + 1)).1 (Fin.castSucc ⟨i.1, hlt⟩) = (build k).1 ⟨i.1, hlt⟩ := by
        dsimp only [build]
        exact Fin.snoc_castSucc (α := fun _ => H) _ _ ⟨i.1, hlt⟩
      exact hsnoc.trans (ih i)
  refine ⟨fun n => (build (n + 1)).1 (Fin.last n),
    ⟨fun n => (build (n + 1)).2.1.1 (Fin.last n), fun m n hmn => ?_⟩, ?_⟩
  · dsimp only
    set N := max m n + 1
    have hm_eq : (build (m + 1)).1 (Fin.last m) = (build N).1 ⟨m, by omega⟩ :=
      (hagree (m + 1) N (by omega) (Fin.last m)).symm
    have hn_eq : (build (n + 1)).1 (Fin.last n) = (build N).1 ⟨n, by omega⟩ :=
      (hagree (n + 1) N (by omega) (Fin.last n)).symm
    rw [hm_eq, hn_eq]
    exact (build N).2.1.2 (by intro heq; exact hmn (congrArg Fin.val heq))
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_lt ((build (n + 1)).2.2 (Fin.last n))

/-- **Weyl–Fredholm equivalence for bounded self-adjoint operators**:
for any bounded self-adjoint `T : H →L[𝕜] H` (`∀ x y, ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜`) on a Hilbert space `H`,
`weylEssSpec T = fredholmEssSpec T`. -/
theorem weylEssSpec_eq_fredholmEssSpec {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H)
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜) :
    weylEssSpec T = fredholmEssSpec T := by
  ext lam
  set S : H →L[𝕜] H := T - (lam : 𝕜) • (1 : H →L[𝕜] H)
  have hS_sa : ∀ x y : H, ⟪S x, y⟫_𝕜 = ⟪x, S y⟫_𝕜 := fun x y => by
    change ⟪T x - (lam : 𝕜) • x, y⟫_𝕜 = ⟪x, T y - (lam : 𝕜) • y⟫_𝕜
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, hT_sa]
  constructor
  · -- Weyl → Fredholm
    rintro ⟨u, hu, htend⟩ ⟨hker_fin, hrange_closed⟩
    let K : Submodule 𝕜 H := LinearMap.ker S.toLinearMap
    let R : Submodule 𝕜 H := LinearMap.range S.toLinearMap
    have : FiniteDimensional 𝕜 K := hker_fin
    have : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
    have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
    have : CompleteSpace R := hrange_closed.completeSpace_coe
    -- Restrict `S` to a continuous linear bijection `Kᗮ ≃L[𝕜] R`
    let S_res : Kᗮ →L[𝕜] R :=
      S.codRestrict R (fun x => ⟨x, rfl⟩) |>.comp Kᗮ.subtypeL
    have hinj : Function.Injective S_res := by
      intro x y hxy
      have h0 : S (x.1 - y.1) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hmemK : x.1 - y.1 ∈ K := h0
      have hmemKperp : x.1 - y.1 ∈ Kᗮ := Kᗮ.sub_mem x.2 y.2
      have hzero : x.1 - y.1 = 0 := by
        have hdisj := K.orthogonal_disjoint
        exact (Submodule.disjoint_def.mp hdisj) (x.1 - y.1) hmemK hmemKperp
      exact Subtype.ext (sub_eq_zero.mp hzero)
    have hsurj : Function.Surjective S_res := by
      rintro ⟨y, x, rfl⟩
      refine ⟨⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩, Subtype.ext ?_⟩
      change S (x - K.starProjection x) = S x
      have hSK : S (K.starProjection x) = 0 := K.starProjection_apply_mem x
      rw [map_sub, hSK, sub_zero]
    let e : Kᗮ ≃L[𝕜] R := ContinuousLinearEquiv.ofBijective S_res
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    set M : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hlb : ∀ v : Kᗮ, ‖(v : H)‖ ≤ M * ‖S (v : H)‖ := fun v => by
      have hinv : e.symm (S_res v) = v := e.symm_apply_apply v
      have h1 : ‖v‖ = ‖e.symm (S_res v)‖ := by rw [hinv]
      have h2 : ‖e.symm (S_res v)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖S_res v‖ :=
        e.symm.toContinuousLinearMap.le_opNorm (S_res v)
      have h3 : ‖e.symm.toContinuousLinearMap‖ * ‖S_res v‖ ≤ M * ‖S_res v‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
      exact (h1.trans_le h2).trans h3
    -- `K.starProjection` has finite-dimensional range, so `‖K.starProjection (u n)‖ → 0`
    have hP_fin : Module.Finite 𝕜 (LinearMap.range K.starProjection.toLinearMap) := by
      have hle : LinearMap.range K.starProjection.toLinearMap ≤ K := by
        rintro _ ⟨x, rfl⟩; exact K.starProjection_apply_mem x
      exact Submodule.finiteDimensional_of_le hle
    have hP_zero : Tendsto (fun n => ‖K.starProjection (u n)‖) atTop (𝓝 0) :=
      finiteRank_orthonormal_tendsto_zero hP_fin hu
    have hperp_le : ∀ n, ‖u n - K.starProjection (u n)‖ ≤ M * ‖S (u n)‖ := fun n => by
      let vn : Kᗮ := ⟨u n - K.starProjection (u n), K.sub_starProjection_mem_orthogonal (u n)⟩
      have hSvn : S (vn : H) = S (u n) := by
        change S (u n - K.starProjection (u n)) = S (u n)
        have h0 : S (K.starProjection (u n)) = 0 := K.starProjection_apply_mem (u n)
        rw [map_sub, h0, sub_zero]
      have h := hlb vn
      rwa [hSvn] at h
    have h1_le : ∀ n, (1 : ℝ) ≤ ‖K.starProjection (u n)‖ + M * ‖S (u n)‖ := fun n => by
      have hsplit : u n = K.starProjection (u n) + (u n - K.starProjection (u n)) := by abel
      calc (1 : ℝ) = ‖u n‖ := (hu.1 n).symm
        _ = ‖K.starProjection (u n) + (u n - K.starProjection (u n))‖ := by rw [← hsplit]
        _ ≤ ‖K.starProjection (u n)‖ + ‖u n - K.starProjection (u n)‖ := norm_add_le _ _
        _ ≤ ‖K.starProjection (u n)‖ + M * ‖S (u n)‖ := add_le_add le_rfl (hperp_le n)
    have hlim : Tendsto (fun n => ‖K.starProjection (u n)‖ + M * ‖S (u n)‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hP_zero.add ((tendsto_const_nhds (x := M)).mul htend)
    have h1le0 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall h1_le)
    linarith
  · -- Fredholm → Weyl
    intro hnot
    by_cases hker : Module.Finite 𝕜 (LinearMap.ker S.toLinearMap)
    · have hrc : ¬ IsClosed (LinearMap.range S.toLinearMap : Set H) := fun hc => hnot ⟨hker, hc⟩
      exact exists_weyl_seq_of_not_closed_range S hrc
    · obtain ⟨u, huK, hu_orth⟩ :=
        exists_orthonormal_in_infinite_submodule (LinearMap.ker S.toLinearMap) hker
      refine ⟨u, hu_orth, ?_⟩
      have hzero : (fun n => ‖S (u n)‖) = fun _ => (0 : ℝ) := funext fun n => by
        have h0 : S (u n) = 0 := huK n
        rw [h0, norm_zero]
      rw [hzero]
      exact tendsto_const_nhds

/-- Fredholm essential spectrum invariance under self-adjoint finite-rank perturbations. -/
theorem fredholmEssSpec_add_finiteRank {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T K : H →L[𝕜] H)
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_𝕜 = ⟪x, T y⟫_𝕜)
    (hK_sa : ∀ x y : H, ⟪K x, y⟫_𝕜 = ⟪x, K y⟫_𝕜)
    (hK : Module.Finite 𝕜 (LinearMap.range K.toLinearMap)) :
    fredholmEssSpec (T + K) = fredholmEssSpec T := by
  have hTK_sa : ∀ x y : H, ⟪(T + K) x, y⟫_𝕜 = ⟪x, (T + K) y⟫_𝕜 := fun x y => by
    change ⟪T x + K x, y⟫_𝕜 = ⟪x, T y + K y⟫_𝕜
    rw [inner_add_left, inner_add_right, hT_sa, hK_sa]
  rw [← weylEssSpec_eq_fredholmEssSpec (T + K) hTK_sa, ← weylEssSpec_eq_fredholmEssSpec T hT_sa]
  exact weylEssSpec_add_finiteRank T K hK

end WeylFredholmEquivalence

section AccumulationPoints

/-- **Spectral accumulation points lie in the essential spectrum**:
for any bounded real self-adjoint operator `T` on a Hilbert space `H`, every accumulation point
`lam` of `spectrum ℝ T` belongs to `weylEssSpec T` (hence also to `fredholmEssSpec T`). -/
theorem weylEssSpec_of_accPt_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {lam : ℝ} (ha : AccPt lam (𝓟 (spectrum ℝ T))) : lam ∈ weylEssSpec T := by
  classical
  rw [weylEssSpec_eq_fredholmEssSpec T hT]
  intro hf
  let S : H →L[ℝ] H := T - lam • (1 : H →L[ℝ] H)
  obtain ⟨hker_fin, hrange_closed⟩ := hf
  let K : Submodule ℝ H := LinearMap.ker S.toLinearMap
  let R : Submodule ℝ H := LinearMap.range S.toLinearMap
  have : FiniteDimensional ℝ K := hker_fin
  have : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
  have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
  have : CompleteSpace R := hrange_closed.completeSpace_coe
  -- Restrict `S` to a continuous linear bijection `Kᗮ ≃L[ℝ] R`
  let S_res : Kᗮ →L[ℝ] R :=
    S.codRestrict R (fun x => ⟨x, rfl⟩) |>.comp Kᗮ.subtypeL
  have hinj : Function.Injective S_res := by
    intro x y hxy
    have h0 : S (x.1 - y.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have hmemK : x.1 - y.1 ∈ K := h0
    have hmemKperp : x.1 - y.1 ∈ Kᗮ := Kᗮ.sub_mem x.2 y.2
    have hzero : x.1 - y.1 = 0 := by
      have hdisj := K.orthogonal_disjoint
      exact (Submodule.disjoint_def.mp hdisj) (x.1 - y.1) hmemK hmemKperp
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective S_res := by
    rintro ⟨y, x, rfl⟩
    refine ⟨⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩, Subtype.ext ?_⟩
    change S (x - K.starProjection x) = S x
    have hSK : S (K.starProjection x) = 0 := K.starProjection_apply_mem x
    rw [map_sub, hSK, sub_zero]
  let e : Kᗮ ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective S_res
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  set M : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hlb : ∀ v : Kᗮ, ‖(v : H)‖ ≤ M * ‖S (v : H)‖ := fun v => by
    have hinv : e.symm (S_res v) = v := e.symm_apply_apply v
    have h1 : ‖v‖ = ‖e.symm (S_res v)‖ := by rw [hinv]
    have h2 : ‖e.symm (S_res v)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖S_res v‖ :=
      e.symm.toContinuousLinearMap.le_opNorm (S_res v)
    have h3 : ‖e.symm.toContinuousLinearMap‖ * ‖S_res v‖ ≤ M * ‖S_res v‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
    exact (h1.trans_le h2).trans h3
  have hSsa (x y : H) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := by
    change ⟪T x - lam • x, y⟫_ℝ = ⟪x, T y - lam • y⟫_ℝ
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hT]
  have hpS (x : H) : K.starProjection (S x) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    exact (Submodule.mem_orthogonal' K (S x)).mpr fun v hv => by
      rw [hSsa, show S v = 0 from hv, inner_zero_right]
  obtain ⟨r, ⟨hrdist, hrspec⟩, hrne⟩ :=
    accPt_iff_nhds.mp ha _ (Metric.ball_mem_nhds lam (show 0 < 1 / (2 * M) by positivity))
  let b : ℝ := r - lam
  have hb : 0 < |b| := abs_pos.mpr (sub_ne_zero.mpr hrne)
  have hd : |b| < 1 / (2 * M) := by simpa [Metric.mem_ball, Real.dist_eq, b] using hrdist
  have hd' : M * |b| < 1 / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp hd
    linarith
  let V : H →L[ℝ] H := T - r • (1 : H →L[ℝ] H)
  have hsplit (x : H) : V x = S x - b • x := by
    change T x - r • x = T x - lam • x - (r - lam) • x
    rw [sub_smul]; abel
  have hVsa (x y : H) : ⟪V x, y⟫_ℝ = ⟪x, V y⟫_ℝ := by
    change ⟪T x - r • x, y⟫_ℝ = ⟪x, T y - r • y⟫_ℝ
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hT]
  have hU : IsUnit V := by
    apply isUnit_of_selfAdj_bounded_below hVsa (c := (1 / 2) / (1 / |b| + M)) (by positivity)
    intro x
    have hpa := K.norm_starProjection_apply_le (V x)
    rw [hsplit, map_sub, hpS, map_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hpa
    rw [← hsplit] at hpa
    have hp : ‖K.starProjection x‖ ≤ ‖V x‖ / |b| := (le_div_iff₀ hb).mpr (by linarith)
    have ho := hlb ⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩
    change ‖x - K.starProjection x‖ ≤ M * ‖S (x - K.starProjection x)‖ at ho
    rw [map_sub, show S (K.starProjection x) = 0 from K.starProjection_apply_mem x, sub_zero] at ho
    have hsx : S x = V x + b • x := by rw [hsplit]; abel
    have hs := norm_add_le (V x) (b • x)
    rw [← hsx, norm_smul, Real.norm_eq_abs] at hs
    have hsum := norm_add_le (x - K.starProjection x) (K.starProjection x)
    rw [sub_add_cancel] at hsum
    have hc : 0 < 1 / |b| + M := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    have hnn := mul_le_mul_of_nonneg_right hd'.le (norm_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hs hM_pos.le
    rw [div_eq_mul_inv] at hp
    simp only [one_div] at *
    nlinarith
  rw [spectrum.mem_iff] at hrspec
  apply hrspec
  simpa [V, Algebra.algebraMap_eq_smul_one] using hU.neg

/-- Every point of a nondegenerate closed real interval `[l, r]` (`l < r`) is an accumulation
point of `[l, r]`. -/
lemma accPt_Icc_of_lt {l r t : ℝ} (hlr : l < r) (ht : t ∈ Set.Icc l r) :
    AccPt t (𝓟 (Set.Icc l r)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  by_cases hr : t < r
  · let d := min (ε / 2) ((r - t) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hdε : d ≤ ε / 2 := min_le_left _ _
    have hdr : d ≤ (r - t) / 2 := min_le_right _ _
    refine ⟨t + d, ⟨hball ?_, ?_⟩, by linarith⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]; linarith
    · constructor <;> linarith [ht.1]
  · let d := min (ε / 2) ((t - l) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith [ht.2])
    have hdε : d ≤ ε / 2 := min_le_left _ _
    have hdl : d ≤ (t - l) / 2 := min_le_right _ _
    refine ⟨t - d, ⟨hball ?_, by constructor <;> linarith [ht.2]⟩, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, show t - d - t = -d by ring, abs_neg, abs_of_pos hd]
    linarith

end AccumulationPoints

section DirectSums

/-- Transfer completeness along a continuous linear equivalence. -/
lemma completeSpace_of_cle {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => e.symm (u n)) :=
    e.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨e x, ?_⟩
  have h := (e.continuous.continuousAt.tendsto).comp hx
  exact h.congr fun n => e.apply_symm_apply (u n)

/-- Block-diagonal operator `T₁ ⊕ T₂` on `WithLp 2 (H₁ × H₂)`. -/
def prodDiagCLM {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap.comp
    ((T₁.prodMap T₂).comp (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).toContinuousLinearMap)

@[simp]
lemma prodDiagCLM_apply {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) (x : WithLp 2 (H₁ × H₂)) :
    WithLp.ofLp (prodDiagCLM T₁ T₂ x) = (T₁ (WithLp.ofLp x).1, T₂ (WithLp.ofLp x).2) := rfl

lemma prodDiagCLM_selfAdj {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (h₁ : ∀ x y, ⟪T₁ x, y⟫_𝕜 = ⟪x, T₁ y⟫_𝕜) (h₂ : ∀ x y, ⟪T₂ x, y⟫_𝕜 = ⟪x, T₂ y⟫_𝕜) :
    ∀ x y : WithLp 2 (H₁ × H₂), ⟪prodDiagCLM T₁ T₂ x, y⟫_𝕜 = ⟪x, prodDiagCLM T₁ T₂ y⟫_𝕜 := by
  intro x y
  simp only [WithLp.prod_inner_apply, prodDiagCLM_apply, h₁, h₂]

lemma fredholmEssSpec_prodDiagCLM {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    fredholmEssSpec (prodDiagCLM T₁ T₂) = fredholmEssSpec T₁ ∪ fredholmEssSpec T₂ := by
  ext lam
  set S₁ : H₁ →L[𝕜] H₁ := T₁ - (lam : 𝕜) • (1 : H₁ →L[𝕜] H₁)
  set S₂ : H₂ →L[𝕜] H₂ := T₂ - (lam : 𝕜) • (1 : H₂ →L[𝕜] H₂)
  set S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
    prodDiagCLM T₁ T₂ - (lam : 𝕜) • (1 : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
  have hS_eq : S = prodDiagCLM S₁ S₂ := by
    ext1 x
    apply WithLp.ofLp_injective 2
    ext
    · simp [S, S₁, prodDiagCLM_apply]
    · simp [S, S₂, prodDiagCLM_apply]
  -- Kernel equivalence `ker S ≃ₗ[𝕜] ker S₁ × ker S₂`
  let eKer : LinearMap.ker S.toLinearMap ≃ₗ[𝕜]
      LinearMap.ker S₁.toLinearMap × LinearMap.ker S₂.toLinearMap :=
    { toFun := fun x =>
        (⟨(WithLp.ofLp x.1).1, by
            have h := congrArg (fun z => (WithLp.ofLp z).1) x.2
            simpa [hS_eq, prodDiagCLM_apply] using h⟩,
         ⟨(WithLp.ofLp x.1).2, by
            have h := congrArg (fun z => (WithLp.ofLp z).2) x.2
            simpa [hS_eq, prodDiagCLM_apply] using h⟩)
      invFun := fun p =>
        ⟨WithLp.toLp 2 (p.1.1, p.2.1), by
          rw [hS_eq]
          apply WithLp.ofLp_injective 2
          ext
          · simp [prodDiagCLM_apply]
          · simp [prodDiagCLM_apply]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_iff : Module.Finite 𝕜 (LinearMap.ker S.toLinearMap) ↔
      Module.Finite 𝕜 (LinearMap.ker S₁.toLinearMap) ∧ Module.Finite 𝕜 (LinearMap.ker S₂.toLinearMap) := by
    constructor
    · intro h
      have hprod : Module.Finite 𝕜 (LinearMap.ker S₁.toLinearMap × LinearMap.ker S₂.toLinearMap) :=
        Module.Finite.equiv eKer
      exact ⟨Module.Finite.of_surjective
               (LinearMap.fst 𝕜 (LinearMap.ker S₁.toLinearMap) (LinearMap.ker S₂.toLinearMap))
               (fun x => ⟨(x, 0), rfl⟩),
             Module.Finite.of_surjective
               (LinearMap.snd 𝕜 (LinearMap.ker S₁.toLinearMap) (LinearMap.ker S₂.toLinearMap))
               (fun y => ⟨(0, y), rfl⟩)⟩
    · rintro ⟨h₁, h₂⟩
      exact Module.Finite.equiv eKer.symm
  -- Range homeomorphism onto `range S₁ ×ˢ range S₂`
  let eProd := (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).toHomeomorph
  have hrange_set : (LinearMap.range S.toLinearMap : Set (WithLp 2 (H₁ × H₂))) =
      eProd ⁻¹' ((LinearMap.range S₁.toLinearMap : Set H₁) ×ˢ (LinearMap.range S₂.toLinearMap : Set H₂)) := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_prod, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, eProd, ContinuousLinearEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨(WithLp.ofLp x).1, by simp [hS_eq, prodDiagCLM_apply]⟩,
             ⟨(WithLp.ofLp x).2, by simp [hS_eq, prodDiagCLM_apply]⟩⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨WithLp.toLp 2 (x₁, x₂), ?_⟩
      rw [hS_eq]
      apply WithLp.ofLp_injective 2
      ext
      · simpa [prodDiagCLM_apply] using hx₁
      · simpa [prodDiagCLM_apply] using hx₂
  have hrange_iff : IsClosed (LinearMap.range S.toLinearMap : Set (WithLp 2 (H₁ × H₂))) ↔
      IsClosed (LinearMap.range S₁.toLinearMap : Set H₁) ∧
      IsClosed (LinearMap.range S₂.toLinearMap : Set H₂) := by
    rw [hrange_set, eProd.isClosed_preimage]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 : (LinearMap.range S₁.toLinearMap : Set H₁) =
            (fun x : H₁ => (x, (0 : H₂))) ⁻¹'
              ((LinearMap.range S₁.toLinearMap : Set H₁) ×ˢ (LinearMap.range S₂.toLinearMap : Set H₂)) := by
          ext x; simp [zero_mem]
        rw [h1]
        exact h.preimage (continuous_id.prodMk continuous_const)
      · have h2 : (LinearMap.range S₂.toLinearMap : Set H₂) =
            (fun y : H₂ => ((0 : H₁), y)) ⁻¹'
              ((LinearMap.range S₁.toLinearMap : Set H₁) ×ˢ (LinearMap.range S₂.toLinearMap : Set H₂)) := by
          ext y; simp [zero_mem]
        rw [h2]
        exact h.preimage (continuous_const.prodMk continuous_id)
    · rintro ⟨h₁, h₂⟩
      exact h₁.prod h₂
  simp only [fredholmEssSpec, Set.mem_ofPred_eq, Set.mem_union]
  change ¬ (Module.Finite 𝕜 (LinearMap.ker S.toLinearMap) ∧
      IsClosed (LinearMap.range S.toLinearMap : Set (WithLp 2 (H₁ × H₂)))) ↔
    ¬ (Module.Finite 𝕜 (LinearMap.ker S₁.toLinearMap) ∧
      IsClosed (LinearMap.range S₁.toLinearMap : Set H₁)) ∨
    ¬ (Module.Finite 𝕜 (LinearMap.ker S₂.toLinearMap) ∧
      IsClosed (LinearMap.range S₂.toLinearMap : Set H₂))
  rw [hker_iff, hrange_iff]
  tauto

/-- Weyl essential spectrum of a self-adjoint block-diagonal sum `T₁ ⊕ T₂` equals the union of
the essential spectra of `T₁` and `T₂`. -/
theorem weylEssSpec_prodDiagCLM {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [CompleteSpace H₂] {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (h₁ : ∀ x y, ⟪T₁ x, y⟫_𝕜 = ⟪x, T₁ y⟫_𝕜) (h₂ : ∀ x y, ⟪T₂ x, y⟫_𝕜 = ⟪x, T₂ y⟫_𝕜) :
    weylEssSpec (prodDiagCLM T₁ T₂) = weylEssSpec T₁ ∪ weylEssSpec T₂ := by
  have : CompleteSpace (WithLp 2 (H₁ × H₂)) :=
    completeSpace_of_cle (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm
  rw [weylEssSpec_eq_fredholmEssSpec (prodDiagCLM T₁ T₂) (prodDiagCLM_selfAdj h₁ h₂),
    weylEssSpec_eq_fredholmEssSpec T₁ h₁, weylEssSpec_eq_fredholmEssSpec T₂ h₂]
  exact fredholmEssSpec_prodDiagCLM T₁ T₂

/-- A finite-dimensional operator has empty Fredholm essential spectrum. -/
lemma fredholmEssSpec_eq_empty_of_finite {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] (T : H →L[𝕜] H) :
    fredholmEssSpec T = ∅ := by
  ext lam
  simp only [fredholmEssSpec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact ⟨inferInstance, (LinearMap.range (T - (lam : 𝕜) • (1 : H →L[𝕜] H)).toLinearMap).isClosed_of_finiteDimensional⟩

/-- Dropping a finite-dimensional direct summand leaves the Weyl essential spectrum unchanged. -/
theorem weylEssSpec_prodDiagCLM_finite_left {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (h₁ : ∀ x y, ⟪T₁ x, y⟫_𝕜 = ⟪x, T₁ y⟫_𝕜) (h₂ : ∀ x y, ⟪T₂ x, y⟫_𝕜 = ⟪x, T₂ y⟫_𝕜) :
    weylEssSpec (prodDiagCLM T₁ T₂) = weylEssSpec T₂ := by
  have : CompleteSpace H₁ := FiniteDimensional.completeSpace 𝕜 H₁
  have h1 : weylEssSpec T₁ = ∅ := by
    rw [weylEssSpec_eq_fredholmEssSpec T₁ h₁]
    exact fredholmEssSpec_eq_empty_of_finite T₁
  rw [weylEssSpec_prodDiagCLM h₁ h₂, h1, Set.empty_union]

/-- Block-diagonal operator `⊕_i T_i` on `PiLp 2 (fun i : Fin s => H i)`. -/
def piDiagCLM {𝕜 : Type*} [RCLike 𝕜] {s : ℕ} {H : Fin s → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (T : ∀ i, H i →L[𝕜] H i) : PiLp 2 H →L[𝕜] PiLp 2 H :=
  (PiLp.continuousLinearEquiv 2 𝕜 H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => (T i).comp (ContinuousLinearMap.proj i)).comp
      (PiLp.continuousLinearEquiv 2 𝕜 H).toContinuousLinearMap)

@[simp]
lemma piDiagCLM_apply {𝕜 : Type*} [RCLike 𝕜] {s : ℕ} {H : Fin s → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (T : ∀ i, H i →L[𝕜] H i) (x : PiLp 2 H) (i : Fin s) :
    piDiagCLM T x i = T i (x i) := rfl

lemma piDiagCLM_selfAdj {𝕜 : Type*} [RCLike 𝕜] {s : ℕ} {H : Fin s → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    {T : ∀ i, H i →L[𝕜] H i} (hT : ∀ i x y, ⟪T i x, y⟫_𝕜 = ⟪x, T i y⟫_𝕜) :
    ∀ x y : PiLp 2 H, ⟪piDiagCLM T x, y⟫_𝕜 = ⟪x, piDiagCLM T y⟫_𝕜 := by
  intro x y
  simp only [PiLp.inner_apply, piDiagCLM_apply]
  refine Finset.sum_congr rfl fun i _ => hT i (x i) (y i)

lemma fredholmEssSpec_piDiagCLM {𝕜 : Type*} [RCLike 𝕜] {s : ℕ} {H : Fin s → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (T : ∀ i, H i →L[𝕜] H i) :
    fredholmEssSpec (piDiagCLM T) = ⋃ i : Fin s, fredholmEssSpec (T i) := by
  ext lam
  set S : ∀ i, H i →L[𝕜] H i := fun i => T i - (lam : 𝕜) • (1 : H i →L[𝕜] H i)
  set Stot : PiLp 2 H →L[𝕜] PiLp 2 H :=
    piDiagCLM T - (lam : 𝕜) • (1 : PiLp 2 H →L[𝕜] PiLp 2 H)
  have hS_eq : Stot = piDiagCLM S := by
    ext x i
    simp [Stot, S, piDiagCLM_apply]
  let eKer : LinearMap.ker Stot.toLinearMap ≃ₗ[𝕜] ∀ i : Fin s, LinearMap.ker (S i).toLinearMap :=
    { toFun := fun x i =>
        ⟨x.1 i, by
          have h := congrArg (fun z : PiLp 2 H => z i) x.2
          simpa [hS_eq, piDiagCLM_apply] using h⟩
      invFun := fun p =>
        ⟨WithLp.toLp 2 (fun i => (p i).1), by
          rw [hS_eq]
          ext i
          simp [piDiagCLM_apply]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_iff : Module.Finite 𝕜 (LinearMap.ker Stot.toLinearMap) ↔
      ∀ i : Fin s, Module.Finite 𝕜 (LinearMap.ker (S i).toLinearMap) := by
    classical
    constructor
    · intro h i
      have hpi : Module.Finite 𝕜 (∀ j : Fin s, LinearMap.ker (S j).toLinearMap) :=
        Module.Finite.equiv eKer
      exact Module.Finite.of_surjective
        (LinearMap.proj (R := 𝕜) (φ := fun j : Fin s => LinearMap.ker (S j).toLinearMap) i)
        (fun y => ⟨Pi.single (M := fun j : Fin s => LinearMap.ker (S j).toLinearMap) i y, by simp⟩)
    · intro hall
      have : ∀ i : Fin s, Module.Finite 𝕜 (LinearMap.ker (S i).toLinearMap) := hall
      exact Module.Finite.equiv eKer.symm
  let ePi := (PiLp.continuousLinearEquiv 2 𝕜 H).toHomeomorph
  have hrange_set : (LinearMap.range Stot.toLinearMap : Set (PiLp 2 H)) =
      ePi ⁻¹' (Set.univ.pi fun i : Fin s => (LinearMap.range (S i).toLinearMap : Set (H i))) := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      LinearMap.mem_range, ContinuousLinearMap.coe_coe, ePi, ContinuousLinearEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨x i, by simp [hS_eq, piDiagCLM_apply]⟩
    · intro hall
      choose x hx using hall
      refine ⟨WithLp.toLp 2 x, ?_⟩
      rw [hS_eq]
      ext i
      simpa [piDiagCLM_apply] using hx i
  have hrange_iff : IsClosed (LinearMap.range Stot.toLinearMap : Set (PiLp 2 H)) ↔
      ∀ i : Fin s, IsClosed (LinearMap.range (S i).toLinearMap : Set (H i)) := by
    rw [hrange_set, ePi.isClosed_preimage]
    constructor
    · intro h i
      classical
      let emb : H i → ∀ j : Fin s, H j := fun v j => if hij : j = i then hij ▸ v else 0
      have hemb_cont : Continuous emb := continuous_pi fun j => by
        by_cases hij : j = i
        · subst hij; simpa [emb] using continuous_id'
        · simpa [emb, hij] using continuous_const
      have hpre : (LinearMap.range (S i).toLinearMap : Set (H i)) =
          emb ⁻¹' (Set.univ.pi fun j : Fin s => (LinearMap.range (S j).toLinearMap : Set (H j))) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hv j
          by_cases hij : j = i
          · subst hij; simpa [emb] using hv
          · simp [emb, hij]
        · intro hall
          have hi := hall i
          simpa [emb] using hi
      rw [hpre]
      exact h.preimage hemb_cont
    · intro hall
      exact isClosed_set_pi fun i _ => hall i
  simp only [fredholmEssSpec, Set.mem_ofPred_eq, Set.mem_iUnion]
  change ¬ (Module.Finite 𝕜 (LinearMap.ker Stot.toLinearMap) ∧
      IsClosed (LinearMap.range Stot.toLinearMap : Set (PiLp 2 H))) ↔
    ∃ i : Fin s, ¬ (Module.Finite 𝕜 (LinearMap.ker (S i).toLinearMap) ∧
      IsClosed (LinearMap.range (S i).toLinearMap : Set (H i)))
  rw [hker_iff, hrange_iff]
  simp only [not_and_or, not_forall, exists_or]

/-- Weyl essential spectrum of a finite self-adjoint direct sum `⊕_i T_i` on `PiLp 2` equals the
union of the component essential spectra `⋃ i, weylEssSpec (T i)`. -/
theorem weylEssSpec_piDiagCLM {𝕜 : Type*} [RCLike 𝕜] {s : ℕ} {H : Fin s → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] {T : ∀ i, H i →L[𝕜] H i}
    (hT : ∀ i x y, ⟪T i x, y⟫_𝕜 = ⟪x, T i y⟫_𝕜) :
    weylEssSpec (piDiagCLM T) = ⋃ i : Fin s, weylEssSpec (T i) := by
  have : CompleteSpace (PiLp 2 H) :=
    completeSpace_of_cle (PiLp.continuousLinearEquiv 2 𝕜 H).symm
  rw [weylEssSpec_eq_fredholmEssSpec (piDiagCLM T) (piDiagCLM_selfAdj hT),
    fredholmEssSpec_piDiagCLM T]
  refine Set.iUnion_congr fun i => (weylEssSpec_eq_fredholmEssSpec (T i) (hT i)).symm

end DirectSums

section SheetSpaceSpecialization

/-- Direct specialization to real `SheetSpace N`: adding the symmetric rank-2 coupling
`ω • (rankOne h χ + rankOne χ h)` preserves both the Weyl and Fredholm essential spectra. -/
theorem sheet_coupled_essSpec_eq {N : ℕ} (A_unc : SheetSpace N →L[ℝ] SheetSpace N)
    (hA_sa : ∀ x y, ⟪A_unc x, y⟫_ℝ = ⟪x, A_unc y⟫_ℝ) (ω : ℝ) (h χ : SheetSpace N) :
    let K : SheetSpace N →L[ℝ] SheetSpace N := ω • (rankOne h χ + rankOne χ h)
    weylEssSpec (A_unc + K) = weylEssSpec A_unc ∧
    fredholmEssSpec (A_unc + K) = fredholmEssSpec A_unc := by
  intro K
  have hK_eq : K = ω • (rankOneK (𝕜 := ℝ) h χ + rankOneK (𝕜 := ℝ) χ h) := by
    ext1 x; rfl
  have hK_fin : Module.Finite ℝ (LinearMap.range K.toLinearMap) := by
    rw [hK_eq]
    exact module_finite_range_smul ω
      (module_finite_range_add (module_finite_range_rankOneK h χ)
        (module_finite_range_rankOneK χ h))
  have hK_sa : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ := fun x y => by
    rw [hK_eq]
    change ⟪ω • (rankOneK (𝕜 := ℝ) h χ + rankOneK (𝕜 := ℝ) χ h) x, y⟫_ℝ =
      ⟪x, ω • (rankOneK (𝕜 := ℝ) h χ + rankOneK (𝕜 := ℝ) χ h) y⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, rankOneK_symm_selfAdj]
  exact ⟨weylEssSpec_add_finiteRank A_unc K hK_fin,
         fredholmEssSpec_add_finiteRank A_unc K hA_sa hK_sa hK_fin⟩

end SheetSpaceSpecialization

end

end BackwardError
