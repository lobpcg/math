module

public import BackwardError.BoundaryDensity
public import BackwardError.SpectralExtensions
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# SheetTransfer (Exact Transfer of Stage-1 & Stage-2 Theorems onto Fixed `SheetSpace N`)

Bridges the unified prescribed-measure complex channel model (`ChannelModel.lean`,
`BoundaryDensity.lean`) directly onto the manuscript's **actual fixed real Hilbert space**
`SheetSpace N = ℓ²(ℕ) ⊗ ℝ^N` and literal `LiftedRealization` (`CoreFramework.lean`) with
arbitrary eigenvalue multiplicities `m_i = rank Π_i ≥ 1`:

1. **Real & Complex Jacobi Representation (`jacobiEquivℝ`, `jacobiOpℝ`, `jacobiEquivℂ`)**:
   For any atom-free probability measure `μ` supported in `[-1, 1]` (`μ (Icc (-1) 1)ᶜ = 0`),
   Gram–Schmidt orthonormalization of the monomials `{t ↦ t^n}` in `Lp ℝ 2 μ` yields a real
   Hilbert basis whose `n = 0` vector is the constant `1`, producing a real unitary equivalence
   `jacobiEquivℝ : lp (fun _ : ℕ => ℝ) 2 ≃ₗᵢ[ℝ] Lp ℝ 2 μ` sending `e_0 ↦ 1` and conjugating a
   bounded self-adjoint real contraction `jacobiOpℝ` (`‖jacobiOpℝ‖ ≤ 1`) to coordinate
   multiplication on `Lp ℝ 2 μ`, together with its complexification `jacobiEquivℂ`.
2. **Canonical Real Prescribed-Measure Tail Operator (`sheetJacobiTail`)**:
   Defines `J_sheet = α_tail • ∑ i, ι_tail (J_{μ_i} ⊗ Π_i) ι_tail*` on `SheetSpace N`,
   proves self-adjointness, norm bound `‖J_sheet‖ ≤ |α_tail|`, head orthogonality, and exact
   real endpoint inverse-moment quadratic inequality for `h_coup = e_m ⊗ (∑ i, ξ_i u_{i,0})`
   with effective constant `C_eff = ∑ i, ξ_i² C_{μ_i}` (handling all `m_i - 1` spectator
   directions by dropping nonnegative quadratic terms).
3. **Complexification & Exact Unitary Equivalence (`sheetChannelEquiv`)**:
   Complexifies `SheetSpace N` to `SheetSpaceℂ N = lp (fun _ : ℕ => ℂ^N) 2` and constructs the
   exact unitary equivalence
   `sheetChannelEquiv : SheetSpaceℂ N ≃ₗᵢ[ℂ] WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀)`
   sending the finite head identically into `ChannelSpace`, `h_coup` into the active channel
   coupling vector (zero in all spectator channels), and conjugating `complexifySheetCLM real.op`
   identically to `prodDiagCLM A_coup spectatorTailOp`.
4. **Headline Fixed-`SheetSpace N` Theorems**:
   - `sheet_prescribed_essSpec_and_full_width_eq`: exact Weyl and Fredholm essential spectra on
     BOTH the real operator `real.op` and its complexification, plus full-width `spectrum ℝ real.op = Λ_α`.
   - `corollary_cont_spec_sheet_prescribed_complete`: literal `real : LiftedRealization hM sd T_under Q α_opt`
     on fixed `SheetSpace N` (`Φ_opt`, `D_opt`, `‖real.B‖ = 1`), exact `σ_ess`, exact Appendix A
     line 519 transformed AC density, positive AC mass, pure-point exclusion, and BOTH complex and
     real Lanczos nontermination.
   - `corollary_cont_spec_sheet_strict_alpha_complete`: strict-`α > α_opt` fixed-`SheetSpace N` theorem.
   - `theorem_block_lift_sheet_prescribed_complete`: variable-block Theorem 6.1(i) fixed-`SheetSpace N` theorem.
5. **Trajectory-Level Paper-Facing Assembly Theorems (`TrajectoryAssemblyTheorems`)**:
   - `mem_purePointSubspace_of_real_head_orbit` and `corollary_cont_spec_uncoupled_mem_purePoint`:
     Corollary 3.3(i) uncoupled membership `toComplexSheet φ_1 ∈ purePointSubspace` alongside
     `spectrum ℝ real.op = weylEssSpec real.op = fredholmEssSpec real.op = Λ_{α_opt}`.
   - `corollary_cont_spec_exact_alpha_iff`: Corollary 3.3(ii) exact fixed-frame minimal-norm equivalence
     (`∃` admissible exact-`α_opt` realization with `φ_1 ∉ H_pp` ↔ `K_0 ⊄ S_sat`).
   - `scalar_prefix_transfer` and `corollary_cont_spec_sheet_scalar_unsat_exact`: unreduced scalar
     Lanczos prefix (`T_under = tridiagUnder a b`, `b_j > 0`) with `‖N_0ᵀ φ_m‖ < 1` forces minimal
     escape at `d = k` and yields the complete fixed-`SheetSpace N` exact-`α_opt` realization.
   - `corollary_cont_spec_sheet_scalar_strict_alpha`: scalar strict-slack specialization (`α > α_opt`)
     with canonical `χ = φ_m`, vanishing moments for `d < k`, `k`-th moment `∏ b_j > 0`, and complete
     fixed-`SheetSpace N` AC density & real/complex nontermination without assuming escape.
   - `terminal_reach_implies_transfer`, `theorem_block_lift_sheet_general_escape`, and
     `theorem_block_lift_sheet_strict_alpha`: Theorem 6.1(i) general exact-`α_opt` block-orbit escape
     (`K_0(B_opt, ran Φ_{opt,[1]}) ⊄ S_sat`) and unconditional strict-slack (`α > α_opt`) variable-block
     continuation on fixed `SheetSpace N`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal ComplexConjugate Polynomial
open MeasureTheory ContinuousLinearMap Filter Topology

namespace BackwardError

noncomputable section

section RealComplexJacobi

/-- Real square-summable sequences `ℓ²(ℕ; ℝ)`. -/
abbrev RealSeq := lp (fun _ : ℕ => ℝ) 2

/-- Complex square-summable sequences `ℓ²(ℕ; ℂ)`. -/
abbrev ComplexSeq := lp (fun _ : ℕ => ℂ) 2

lemma realSeq_norm_sq_eq_tsum (a : RealSeq) : ‖a‖ ^ 2 = ∑' n : ℕ, (a n) ^ 2 := by
  have h : ‖a‖ ^ 2 = ⟪a, a⟫_ℝ := (real_inner_self_eq_norm_sq a).symm
  rw [h, lp.inner_eq_tsum]
  congr 1; funext n
  simp [sq]

lemma realSeq_summable_sq (a : RealSeq) : Summable (fun n : ℕ => (a n) ^ 2) := by
  have h := lp.summable_inner (𝕜 := ℝ) a a
  refine h.congr fun n => ?_
  simp [sq]

lemma complexSeq_norm_sq_eq_tsum (a : ComplexSeq) : ‖a‖ ^ 2 = ∑' n : ℕ, ‖a n‖ ^ 2 := by
  have h : ‖a‖ ^ 2 = (⟪a, a⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [h, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) a a
  have hre : (∑' n : ℕ, ⟪a n, a n⟫_ℂ).re = ∑' n : ℕ, (⟪a n, a n⟫_ℂ).re :=
    Complex.reCLM.map_tsum hs
  rw [hre]
  congr 1; funext n
  rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

lemma complexSeq_summable_norm_sq (a : ComplexSeq) : Summable (fun n : ℕ => ‖a n‖ ^ 2) := by
  have h := (lp.summable_inner (𝕜 := ℂ) a a).norm
  refine h.congr fun n => ?_
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

lemma noAtoms_singleton_zero (μ : Measure ℝ) [NoAtoms μ] (x : ℝ) : μ ({x} : Set ℝ) = 0 := by
  by_contra hne
  exact (NoAtoms.not_isAtom (μ := μ) ({x} : Set ℝ))
    (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hne))

lemma noAtoms_finset_zero (μ : Measure ℝ) [NoAtoms μ] (s : Finset ℝ) : μ (s : Set ℝ) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact measure_union_null (noAtoms_singleton_zero μ a) ih

/-- Pointwise multiplication by an a.e.-bounded real measurable function on `Lp ℝ 2 μ`. -/
lemma mulFunMemLpℝ (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (f : Lp ℝ 2 μ) :
    MemLp (fun t => g t * f t) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C) (hg.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hb] with t ht
  change ‖g t * f t‖ ≤ C * ‖f t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- Bounded multiplication operator `f ↦ g · f` on `Lp ℝ 2 μ`. -/
def mulFunCLMℝ (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulFunMemLpℝ μ g hg C hb f).toLp (fun t => g t * f t)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb (f₁ + f₂)),
          Lp.coeFn_add ((mulFunMemLpℝ μ g hg C hb f₁).toLp _) ((mulFunMemLpℝ μ g hg C hb f₂).toLp _),
          MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb f₁),
          MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb f₂),
          Lp.coeFn_add f₁ f₂] with t h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb (c • f)),
          Lp.coeFn_smul c ((mulFunMemLpℝ μ g hg C hb f).toLp _),
          MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb f),
          Lp.coeFn_smul c f] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    C
    (fun f => by
      change ‖(mulFunMemLpℝ μ g hg C hb f).toLp (fun t => g t * f t)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm ((mulFunMemLpℝ μ g hg C hb f).toLp (fun t => g t * f t)) 2 μ ≤
          ENNReal.ofReal C * eLpNorm f 2 μ := by
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb f))]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.mul (Lp.aestronglyMeasurable f)) ?_ 2
        filter_upwards [hb] with t ht
        change ‖g t * f t‖ ≤ C * ‖f t‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      have hfin : ENNReal.ofReal C * eLpNorm f 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      calc (eLpNorm ((mulFunMemLpℝ μ g hg C hb f).toLp (fun t => g t * f t)) 2 μ).toReal
          ≤ (ENNReal.ofReal C * eLpNorm f 2 μ).toReal := ENNReal.toReal_mono hfin hle
        _ = (ENNReal.ofReal C).toReal * (eLpNorm f 2 μ).toReal := ENNReal.toReal_mul
        _ = C * (eLpNorm f 2 μ).toReal := by rw [ENNReal.toReal_ofReal hC])

lemma mulFunCLMℝ_coeFn (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (f : Lp ℝ 2 μ) :
    ((mulFunCLMℝ μ g hg C hC hb f : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t => g t * f t :=
  MemLp.coeFn_toLp (mulFunMemLpℝ μ g hg C hb f)

lemma mulFunCLMℝ_norm_le (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    ‖mulFunCLMℝ μ g hg C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Real coordinate multiplication `(M_t f)(t) = t · f(t)` on `Lp ℝ 2 μ` for `μ` supported in `[-1, 1]`. -/
def mulCoordCLMℝ (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  mulFunCLMℝ μ (fun t : ℝ => t) continuous_id.aestronglyMeasurable 1 zero_le_one (by
    filter_upwards [ae_iff.mpr hsupp] with t ht
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa using ht
    rw [Real.norm_eq_abs, abs_le]
    exact hmem)

lemma mulCoordCLMℝ_coeFn (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (f : Lp ℝ 2 μ) :
    ((mulCoordCLMℝ μ hsupp f : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t => t * f t :=
  mulFunCLMℝ_coeFn μ _ _ _ _ _ f

lemma mulCoordCLMℝ_norm_le_one (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ‖mulCoordCLMℝ μ hsupp‖ ≤ 1 :=
  mulFunCLMℝ_norm_le μ _ _ 1 zero_le_one _

lemma mulCoordCLMℝ_selfAdj (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (f g : Lp ℝ 2 μ) :
    ⟪mulCoordCLMℝ μ hsupp f, g⟫_ℝ = ⟪f, mulCoordCLMℝ μ hsupp g⟫_ℝ := by
  rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [mulCoordCLMℝ_coeFn μ hsupp f, mulCoordCLMℝ_coeFn μ hsupp g] with t hf hg
  simp only [hf, hg, RCLike.inner_apply, conj_trivial]; ring

/-- Constant function `1` in `Lp ℝ 2 μ` for any finite measure `μ`. -/
def constOneLpℝ (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)

lemma constOneLpℝ_coeFn (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ((constOneLpℝ μ : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ)
    (hs := MeasurableSet.univ) (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ))] with t ht
  change (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)) t = 1
  rw [ht, Set.indicator_univ]

lemma constOneLpℝ_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] : ‖constOneLpℝ μ‖ = 1 := by
  have hsq : ‖constOneLpℝ μ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, constOneLpℝ, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp [Measure.real]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

lemma inner_constOneLpℝ_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪constOneLpℝ μ, f⟫_ℝ = ∫ t, f t ∂μ := by
  rw [constOneLpℝ, L2.inner_indicatorConstLp_one, setIntegral_univ]

lemma mulCoordCLMℝ_quad_eq_integral (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (σ : ℝ) (f : Lp ℝ 2 μ) :
    ⟪f, ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f⟫_ℝ =
      ∫ t : ℝ, (1 - σ * t) * (f t) ^ 2 ∂μ := by
  have h1 : ⟪f, ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f⟫_ℝ =
      ⟪f, f⟫_ℝ - σ * ⟪f, mulCoordCLMℝ μ hsupp f⟫_ℝ := by
    change ⟪f, f - σ • mulCoordCLMℝ μ hsupp f⟫_ℝ = _
    rw [inner_sub_right, inner_smul_right]
  rw [h1, L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ), ← integral_const_mul,
    ← integral_sub (L2.integrable_inner (𝕜 := ℝ) f f)
      ((L2.integrable_inner (𝕜 := ℝ) f (mulCoordCLMℝ μ hsupp f)).const_mul σ)]
  refine integral_congr_ae ?_
  filter_upwards [mulCoordCLMℝ_coeFn μ hsupp f] with t ht
  simp only [ht, RCLike.inner_apply, conj_trivial]; ring

lemma mulCoordCLMℝ_quad_nonneg (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (f : Lp ℝ 2 μ) :
    0 ≤ ⟪f, ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f⟫_ℝ := by
  rw [mulCoordCLMℝ_quad_eq_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.mpr hsupp] with t ht
  have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa using ht
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using this)
  have hst : σ * t ≤ 1 := by
    have h1 : |σ * t| ≤ 1 := by
      rw [abs_mul, hσ_abs, one_mul, abs_le]; exact hmem
    exact (le_abs_self _).trans h1
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Monomial `t ↦ t^n` in `Lp ℝ 2 μ` for a finite measure `μ` supported in `[-1, 1]`. -/
lemma monomMemLpℝ (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (n : ℕ) : MemLp (fun t : ℝ => t ^ n) 2 μ := by
  refine MemLp.of_bound (continuous_pow n).aestronglyMeasurable 1 ?_
  filter_upwards [ae_iff.mpr hsupp] with t ht
  have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa using ht
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg t) (abs_le.mpr hmem)

def monomLpℝ (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (n : ℕ) : Lp ℝ 2 μ :=
  (monomMemLpℝ μ hsupp n).toLp (fun t : ℝ => t ^ n)

lemma monomLpℝ_coeFn (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (n : ℕ) : ((monomLpℝ μ hsupp n : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t : ℝ => t ^ n :=
  MemLp.coeFn_toLp (monomMemLpℝ μ hsupp n)

lemma monomLpℝ_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    monomLpℝ μ hsupp 0 = constOneLpℝ μ := by
  apply Lp.ext
  filter_upwards [monomLpℝ_coeFn μ hsupp 0, constOneLpℝ_coeFn μ] with t h1 h2
  rw [h1, h2, pow_zero]

lemma monomLpℝ_linearIndependent (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    LinearIndependent ℝ (monomLpℝ μ hsupp) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let p : Polynomial ℝ := ∑ k ∈ s, Polynomial.monomial k (g k)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hc : (Polynomial.lcoeff ℝ i) p = 0 := by rw [hp0, map_zero]
    dsimp only [p] at hc
    rw [map_sum] at hc
    have hterm : ∀ k ∈ s, (Polynomial.lcoeff ℝ i) (Polynomial.monomial k (g k)) =
        if k = i then g k else 0 := fun k _ => by
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i g] at hc
    simp only [hi, ↓reduceIte] at hc
    exact hgi hc
  have hae_eval : ∀ (t_fin : Finset ℕ),
      ((∑ k ∈ t_fin, g k • monomLpℝ μ hsupp k : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
        fun t : ℝ => ∑ k ∈ t_fin, g k * t ^ k := by
    intro t_fin
    induction t_fin using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 μ
    | cons a t_fin ha ih =>
      simp only [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (g a • monomLpℝ μ hsupp a) (∑ k ∈ t_fin, g k • monomLpℝ μ hsupp k),
        Lp.coeFn_smul (g a) (monomLpℝ μ hsupp a), monomLpℝ_coeFn μ hsupp a, ih] with t h1 h2 h3 h4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2, h3, h4]
  have hp_ae0 : ∀ᵐ t ∂μ, p.eval t = 0 := by
    have h0 : ((∑ k ∈ s, g k • monomLpℝ μ hsupp k : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun _ => (0 : ℝ) := by
      rw [hsum]; exact Lp.coeFn_zero ℝ 2 μ
    filter_upwards [hae_eval s, h0] with t h1 h2
    have heval : p.eval t = ∑ k ∈ s, g k * t ^ k := by
      change (Polynomial.evalRingHom t) p = _
      dsimp only [p]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]
    rw [heval, ← h1, h2]
  have hroots_null : μ {t : ℝ | p.eval t = 0} = 0 := by
    have hsub : {t : ℝ | p.eval t = 0} ⊆ (p.roots.toFinset : Set ℝ) := fun t ht => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact ht
    exact measure_mono_null hsub (noAtoms_finset_zero μ p.roots.toFinset)
  have huniv_zero : μ Set.univ = 0 := by
    have hcompl : μ {t : ℝ | p.eval t = 0}ᶜ = 0 := ae_iff.mp hp_ae0
    have h1 : μ Set.univ ≤ μ {t : ℝ | p.eval t = 0} + μ {t : ℝ | p.eval t = 0}ᶜ :=
      (measure_mono (by intro t _; exact em _)).trans (measure_union_le _ _)
    rw [hroots_null, hcompl, add_zero] at h1
    exact le_antisymm h1 bot_le
  rw [measure_univ] at huniv_zero
  exact one_ne_zero huniv_zero

/-- Orthonormal polynomial basis `p_n` of `Lp ℝ 2 μ` via Gram–Schmidt on `{t^n}`. -/
def jacobiOrthoPoly (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : ℕ → Lp ℝ 2 μ :=
  InnerProductSpace.gramSchmidtNormed ℝ (monomLpℝ μ hsupp)

lemma jacobiOrthoPoly_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    jacobiOrthoPoly μ hsupp 0 = constOneLpℝ μ := by
  dsimp only [jacobiOrthoPoly, InnerProductSpace.gramSchmidtNormed]
  have hbot : InnerProductSpace.gramSchmidt ℝ (monomLpℝ μ hsupp) 0 = monomLpℝ μ hsupp 0 :=
    InnerProductSpace.gramSchmidt_bot ℝ (monomLpℝ μ hsupp)
  rw [hbot, monomLpℝ_zero]
  simp [constOneLpℝ_norm μ]

lemma jacobiOrthoPoly_orthonormal (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Orthonormal ℝ (jacobiOrthoPoly μ hsupp) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (monomLpℝ_linearIndependent μ hsupp)

lemma jacobiOrthoPoly_orthogonal_eq_bot (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    (Submodule.span ℝ (Set.range (jacobiOrthoPoly μ hsupp)))ᗮ = ⊥ := by
  have hspan : Submodule.span ℝ (Set.range (jacobiOrthoPoly μ hsupp)) =
      Submodule.span ℝ (Set.range (monomLpℝ μ hsupp)) := by
    dsimp only [jacobiOrthoPoly]
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  rw [hspan, Submodule.eq_bot_iff]
  intro f hf
  have horth_bcf : ∀ g : BoundedContinuousFunction ℝ ℝ,
      ⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ = 0 := by
    intro g
    have hlt : ∀ ε : ℝ, 0 < ε → |⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ| ≤ ε * ‖f‖ := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun t => g t)
        g.continuous.continuousOn ε hε
      let pLp : Lp ℝ 2 μ := ∑ k ∈ p.support, p.coeff k • monomLpℝ μ hsupp k
      have hpLp_mem : pLp ∈ Submodule.span ℝ (Set.range (monomLpℝ μ hsupp)) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hpLp_orth : ⟪pLp, f⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf pLp hpLp_mem
      have hpLp_ae : ∀ (s : Finset ℕ),
          ((∑ k ∈ s, p.coeff k • monomLpℝ μ hsupp k : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
            fun t : ℝ => ∑ k ∈ s, p.coeff k * t ^ k := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (p.coeff a • monomLpℝ μ hsupp a)
              (∑ k ∈ s, p.coeff k • monomLpℝ μ hsupp k),
            Lp.coeFn_smul (p.coeff a) (monomLpℝ μ hsupp a), monomLpℝ_coeFn μ hsupp a, ih] with t h1 h2 h3 h4
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          rw [h1, h2, h3, h4]
      have hp_ae : ((pLp : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t => p.eval t := by
        filter_upwards [hpLp_ae p.support] with t ht
        rw [ht]
        conv_rhs => rw [p.as_sum_support]
        change _ = (Polynomial.evalRingHom t) (∑ k ∈ p.support, Polynomial.monomial k (p.coeff k))
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]
      have hdiff_norm : ‖BoundedContinuousFunction.toLp 2 μ ℝ g - pLp‖ ≤ ε := by
        have hsq : ‖BoundedContinuousFunction.toLp 2 μ ℝ g - pLp‖ ^ 2 ≤ ε ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]
          have hint : Integrable (fun t => ⟪(BoundedContinuousFunction.toLp 2 μ ℝ g - pLp) t,
              (BoundedContinuousFunction.toLp 2 μ ℝ g - pLp) t⟫_ℝ) μ :=
            L2.integrable_inner (𝕜 := ℝ) _ _
          have hle : ∫ t, ⟪(BoundedContinuousFunction.toLp 2 μ ℝ g - pLp) t,
              (BoundedContinuousFunction.toLp 2 μ ℝ g - pLp) t⟫_ℝ ∂μ ≤
              ∫ _ : ℝ, ε ^ 2 ∂μ := by
            refine integral_mono_ae hint (integrable_const (ε ^ 2)) ?_
            filter_upwards [ae_iff.mpr hsupp, Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 μ ℝ g) pLp,
              BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g, hp_ae] with t ht hsub hg' hp'
            have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa using ht
            simp only [Pi.sub_apply] at hsub
            rw [hsub, hg', hp', RCLike.inner_apply, conj_trivial, ← sq, ← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (hp t hmem).le 2
          simpa [integral_const, measureReal_def] using hle
        exact le_of_sq_le_sq hsq hε.le
      have hrew : ⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ =
          ⟪BoundedContinuousFunction.toLp 2 μ ℝ g - pLp, f⟫_ℝ := by
        rw [inner_sub_left, hpLp_orth, sub_zero]
      rw [hrew]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg f))
    by_contra hne
    have hpos : 0 < |⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ| := abs_pos.mpr hne
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun hf0 => hne (by rw [hf0, inner_zero_right])
    have hbad := hlt (|⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ| / (2 * ‖f‖)) (by positivity)
    have hsimp : |⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ| / (2 * ‖f‖) * ‖f‖ =
        |⟪BoundedContinuousFunction.toLp 2 μ ℝ g, f⟫_ℝ| / 2 := by
      field_simp [hf_pos.ne']
    linarith
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 μ ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num)
  have hinner0 : ⟪f, f⟫_ℝ = 0 := by
    have hcont : Continuous (fun x : Lp ℝ 2 μ => ⟪x, f⟫_ℝ) := continuous_id.inner continuous_const
    have hzero_on : ∀ g : BoundedContinuousFunction ℝ ℝ,
        (fun x : Lp ℝ 2 μ => ⟪x, f⟫_ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g) = (fun _ => (0 : ℝ)) (BoundedContinuousFunction.toLp 2 μ ℝ g) :=
      horth_bcf
    exact congrFun (hdense.equalizer hcont continuous_const (funext hzero_on)) f
  exact inner_self_eq_zero.mp hinner0

/-- Real Hilbert basis of orthonormal polynomials for `Lp ℝ 2 μ`. -/
def jacobiBasisℝ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (jacobiOrthoPoly_orthonormal μ hsupp)
    (jacobiOrthoPoly_orthogonal_eq_bot μ hsupp)

/-- Real unitary equivalence `Wℝ : ℓ²(ℕ; ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 μ` sending `e_0 ↦ 1`. -/
def jacobiEquivℝ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : RealSeq ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (jacobiBasisℝ μ hsupp).repr.symm

lemma jacobiEquivℝ_single_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    jacobiEquivℝ μ hsupp (lp.single 2 0 (1 : ℝ)) = constOneLpℝ μ := by
  dsimp only [jacobiEquivℝ]
  have h0 : (jacobiBasisℝ μ hsupp).repr (jacobiBasisℝ μ hsupp 0) = lp.single 2 0 (1 : ℝ) :=
    (jacobiBasisℝ μ hsupp).repr_self 0
  rw [← h0, LinearIsometryEquiv.symm_apply_apply]
  dsimp only [jacobiBasisℝ]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact jacobiOrthoPoly_zero μ hsupp

/-- Real self-adjoint Jacobi operator `J_μ = Wℝ⁻¹ M_t Wℝ` on `ℓ²(ℕ; ℝ)` with `‖J_μ‖ ≤ 1`. -/
def jacobiOpℝ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : RealSeq →L[ℝ] RealSeq :=
  (jacobiEquivℝ μ hsupp).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulCoordCLMℝ μ hsupp).comp (jacobiEquivℝ μ hsupp).toContinuousLinearEquiv.toContinuousLinearMap)

lemma jacobiEquivℝ_jacobiOpℝ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (a : RealSeq) :
    jacobiEquivℝ μ hsupp (jacobiOpℝ μ hsupp a) = mulCoordCLMℝ μ hsupp (jacobiEquivℝ μ hsupp a) := by
  dsimp only [jacobiOpℝ]
  change jacobiEquivℝ μ hsupp ((jacobiEquivℝ μ hsupp).symm (mulCoordCLMℝ μ hsupp (jacobiEquivℝ μ hsupp a))) = _
  exact (jacobiEquivℝ μ hsupp).apply_symm_apply _

lemma jacobiOpℝ_norm_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : ‖jacobiOpℝ μ hsupp‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul, ← (jacobiEquivℝ μ hsupp).norm_map (jacobiOpℝ μ hsupp a), jacobiEquivℝ_jacobiOpℝ]
  have h1 := (mulCoordCLMℝ μ hsupp).le_opNorm (jacobiEquivℝ μ hsupp a)
  exact h1.trans ((mul_le_mul_of_nonneg_right (mulCoordCLMℝ_norm_le_one μ hsupp)
    (norm_nonneg _)).trans_eq (by rw [one_mul, LinearIsometryEquiv.norm_map]))

lemma jacobiOpℝ_selfAdj (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (a b : RealSeq) :
    ⟪jacobiOpℝ μ hsupp a, b⟫_ℝ = ⟪a, jacobiOpℝ μ hsupp b⟫_ℝ := by
  rw [← (jacobiEquivℝ μ hsupp).inner_map_map, jacobiEquivℝ_jacobiOpℝ, mulCoordCLMℝ_selfAdj,
    ← jacobiEquivℝ_jacobiOpℝ, (jacobiEquivℝ μ hsupp).inner_map_map]

/-- Real/imaginary coordinate projections on `ComplexSeq`. -/
lemma reSeq_memℓp (a : ComplexSeq) : Memℓp (fun n : ℕ => (a n).re) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (complexSeq_summable_norm_sq a)
  have h1 : |(a n).re| ≤ ‖a n‖ := Complex.abs_re_le_norm (a n)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

def reSeqVal (a : ComplexSeq) : RealSeq := ⟨fun n => (a n).re, reSeq_memℓp a⟩

def reSeq : ComplexSeq →L[ℝ] RealSeq :=
  LinearMap.mkContinuous
    { toFun := reSeqVal
      map_add' := fun a b => lp.ext (funext fun n => by
        change ((a + b) n).re = (a n).re + (b n).re
        rw [lp.coeFn_add, Pi.add_apply, Complex.add_re])
      map_smul' := fun c a => lp.ext (funext fun n => by
        change ((c • a) n).re = c * (a n).re
        rw [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]) }
    1
    (fun a => by
      change ‖reSeqVal a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      have hsq : ‖reSeqVal a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [realSeq_norm_sq_eq_tsum, complexSeq_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n => ?_) (realSeq_summable_sq _) (complexSeq_summable_norm_sq a)
        have h1 : |(a n).re| ≤ ‖a n‖ := Complex.abs_re_le_norm (a n)
        simpa [reSeqVal, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact le_of_sq_le_sq hsq (norm_nonneg a))

lemma imSeq_memℓp (a : ComplexSeq) : Memℓp (fun n : ℕ => (a n).im) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (complexSeq_summable_norm_sq a)
  have h1 : |(a n).im| ≤ ‖a n‖ := Complex.abs_im_le_norm (a n)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

def imSeqVal (a : ComplexSeq) : RealSeq := ⟨fun n => (a n).im, imSeq_memℓp a⟩

def imSeq : ComplexSeq →L[ℝ] RealSeq :=
  LinearMap.mkContinuous
    { toFun := imSeqVal
      map_add' := fun a b => lp.ext (funext fun n => by
        change ((a + b) n).im = (a n).im + (b n).im
        rw [lp.coeFn_add, Pi.add_apply, Complex.add_im])
      map_smul' := fun c a => lp.ext (funext fun n => by
        change ((c • a) n).im = c * (a n).im
        rw [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]) }
    1
    (fun a => by
      change ‖imSeqVal a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      have hsq : ‖imSeqVal a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [realSeq_norm_sq_eq_tsum, complexSeq_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n => ?_) (realSeq_summable_sq _) (complexSeq_summable_norm_sq a)
        have h1 : |(a n).im| ≤ ‖a n‖ := Complex.abs_im_le_norm (a n)
        simpa [imSeqVal, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact le_of_sq_le_sq hsq (norm_nonneg a))

lemma toComplexSeq_memℓp (a : RealSeq) : Memℓp (fun n : ℕ => (a n : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact realSeq_summable_sq a

def toComplexSeqVal (a : RealSeq) : ComplexSeq := ⟨fun n => (a n : ℂ), toComplexSeq_memℓp a⟩

def toComplexSeq : RealSeq →L[ℝ] ComplexSeq :=
  LinearMap.mkContinuous
    { toFun := toComplexSeqVal
      map_add' := fun a b => lp.ext (funext fun n => by
        change (((a + b) n : ℝ) : ℂ) = (a n : ℂ) + (b n : ℂ)
        rw [lp.coeFn_add, Pi.add_apply, Complex.ofReal_add])
      map_smul' := fun c a => lp.ext (funext fun n => by
        change (((c • a) n : ℝ) : ℂ) = (c : ℂ) * (a n : ℂ)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]) }
    1
    (fun a => by
      change ‖toComplexSeqVal a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      have hsq : ‖toComplexSeqVal a‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [complexSeq_norm_sq_eq_tsum, realSeq_norm_sq_eq_tsum]
        congr 1; funext n; simp [toComplexSeqVal, Complex.norm_real]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

@[simp] lemma reSeq_apply (a : ComplexSeq) (n : ℕ) : reSeq a n = (a n).re := rfl
@[simp] lemma imSeq_apply (a : ComplexSeq) (n : ℕ) : imSeq a n = (a n).im := rfl
@[simp] lemma toComplexSeq_apply (a : RealSeq) (n : ℕ) : toComplexSeq a n = (a n : ℂ) := rfl

lemma complexSeq_norm_sq_re_im (a : ComplexSeq) :
    ‖a‖ ^ 2 = ‖reSeq a‖ ^ 2 + ‖imSeq a‖ ^ 2 := by
  rw [complexSeq_norm_sq_eq_tsum, realSeq_norm_sq_eq_tsum, realSeq_norm_sq_eq_tsum,
    ← Summable.tsum_add (realSeq_summable_sq _) (realSeq_summable_sq _)]
  congr 1; funext n
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- Real/imaginary coordinate projections and embedding between `Lp ℝ 2 μ` and `Lp ℂ 2 μ`. -/
lemma toComplexLp_memLp (μ : Measure ℝ) (f : Lp ℝ 2 μ) : MemLp (fun t : ℝ => (f t : ℂ)) 2 μ :=
  (Lp.memLp f).of_le_mul (c := 1)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simp [Complex.norm_real])

def toComplexLp (μ : Measure ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (toComplexLp_memLp μ f).toLp (fun t => (f t : ℂ))
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (toComplexLp_memLp μ (f₁ + f₂)),
          MemLp.coeFn_toLp (toComplexLp_memLp μ f₁),
          MemLp.coeFn_toLp (toComplexLp_memLp μ f₂),
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((toComplexLp_memLp μ f₁).toLp _) ((toComplexLp_memLp μ f₂).toLp _)] with t h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, Complex.ofReal_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (toComplexLp_memLp μ (c • f)),
          MemLp.coeFn_toLp (toComplexLp_memLp μ f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((toComplexLp_memLp μ f).toLp _)] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢
        rw [h1, h4, h2, h3, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul] }
    1
    (fun f => by
      change ‖(toComplexLp_memLp μ f).toLp (fun t => (f t : ℂ))‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have h : eLpNorm ((toComplexLp_memLp μ f).toLp (fun t => (f t : ℂ))) 2 μ ≤ eLpNorm f 2 μ := by
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (toComplexLp_memLp μ f))]
        have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) (g := (f : ℝ → ℝ))
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
          (Eventually.of_forall fun t => by simp [Complex.norm_real]) 2
        simpa using hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h)

lemma toComplexLp_coeFn (μ : Measure ℝ) (f : Lp ℝ 2 μ) :
    ((toComplexLp μ f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun t => (f t : ℂ) :=
  MemLp.coeFn_toLp (toComplexLp_memLp μ f)

/-- Real `Lp ℝ 2 μ` endpoint inverse-moment Cauchy–Schwarz inequality deduced directly from
`mulCoordCLM_endpoint_inverse_moment` via `toComplexLp`. -/
lemma mulCoordCLMℝ_endpoint_inverse_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {σ C_μ : ℝ} (hσ : σ ^ 2 = 1) (hC_nn : 0 ≤ C_μ)
    (hint : Integrable (fun t : ℝ => (1 - σ * t)⁻¹) μ)
    (hmom : ∫ t : ℝ, (1 - σ * t)⁻¹ ∂μ ≤ C_μ)
    (f : Lp ℝ 2 μ) :
    ⟪constOneLpℝ μ, f⟫_ℝ ^ 2 ≤
      C_μ * ⟪f, ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f⟫_ℝ := by
  have h := mulCoordCLM_endpoint_inverse_moment μ hsupp hσ hC_nn hint hmom (toComplexLp μ f)
  have hlhs : ‖⟪constOneLp μ, toComplexLp μ f⟫_ℂ‖ ^ 2 = ⟪constOneLpℝ μ, f⟫_ℝ ^ 2 := by
    have hinner : ⟪constOneLp μ, toComplexLp μ f⟫_ℂ = (⟪constOneLpℝ μ, f⟫_ℝ : ℂ) := by
      rw [inner_constOneLp_eq_integral, inner_constOneLpℝ_eq_integral]
      have hof := Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).integrable one_le_two)
      simp only [Complex.ofRealCLM_apply] at hof
      rw [← hof]
      exact integral_congr_ae (toComplexLp_coeFn μ f)
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : (⟪toComplexLp μ f,
      ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) (toComplexLp μ f)⟫_ℂ).re =
      ⟪f, ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f⟫_ℝ := by
    have hmul : mulCoordCLM μ hsupp (toComplexLp μ f) = toComplexLp μ (mulCoordCLMℝ μ hsupp f) := by
      apply Lp.ext
      filter_upwards [mulCoordCLM_coeFn μ hsupp (toComplexLp μ f), toComplexLp_coeFn μ f,
        toComplexLp_coeFn μ (mulCoordCLMℝ μ hsupp f), mulCoordCLMℝ_coeFn μ hsupp f] with t h1 h2 h3 h4
      rw [h1, h2, h3, h4, Complex.ofReal_mul]
    have hsub : ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) (toComplexLp μ f) =
        toComplexLp μ (((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f) := by
      change toComplexLp μ f - (σ : ℂ) • mulCoordCLM μ hsupp (toComplexLp μ f) =
        toComplexLp μ (f - σ • mulCoordCLMℝ μ hsupp f)
      rw [map_sub, map_smul, hmul, Complex.coe_smul]; rfl
    set g_real := ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - σ • mulCoordCLMℝ μ hsupp) f
    rw [hsub, L2.inner_def (𝕜 := ℂ), L2.inner_def (𝕜 := ℝ)]
    have hcomm := Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) (toComplexLp μ f) (toComplexLp μ g_real))
    change ∫ t, (⟪(toComplexLp μ f) t, (toComplexLp μ g_real) t⟫_ℂ).re ∂μ =
      (∫ t, ⟪(toComplexLp μ f) t, (toComplexLp μ g_real) t⟫_ℂ ∂μ).re at hcomm
    rw [← hcomm]
    refine integral_congr_ae ?_
    filter_upwards [toComplexLp_coeFn μ f, toComplexLp_coeFn μ g_real] with t h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, Complex.mul_re]
  rwa [hlhs, hrhs] at h

lemma reLp_memLp (μ : Measure ℝ) (f : Lp ℂ 2 μ) : MemLp (fun t : ℝ => (f t).re) 2 μ :=
  (Lp.memLp f).of_le_mul (c := 1)
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simpa [one_mul] using Complex.abs_re_le_norm (f t))

def reLp (μ : Measure ℝ) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (reLp_memLp μ f).toLp (fun t => (f t).re)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (reLp_memLp μ (f₁ + f₂)),
          MemLp.coeFn_toLp (reLp_memLp μ f₁),
          MemLp.coeFn_toLp (reLp_memLp μ f₂),
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((reLp_memLp μ f₁).toLp _) ((reLp_memLp μ f₂).toLp _)] with t h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, Complex.add_re]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (reLp_memLp μ (c • f)),
          MemLp.coeFn_toLp (reLp_memLp μ f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((reLp_memLp μ f).toLp _)] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢
        rw [h1, h4, h2, h3, Complex.real_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
    1
    (fun f => by
      change ‖(reLp_memLp μ f).toLp (fun t => (f t).re)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (reLp_memLp μ f))]
      have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1)
        (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun t => by simpa [one_mul] using Complex.abs_re_le_norm (f t)) 2
      simpa using hle)

lemma reLp_coeFn (μ : Measure ℝ) (f : Lp ℂ 2 μ) :
    ((reLp μ f : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t => (f t).re :=
  MemLp.coeFn_toLp (reLp_memLp μ f)

lemma imLp_memLp (μ : Measure ℝ) (f : Lp ℂ 2 μ) : MemLp (fun t : ℝ => (f t).im) 2 μ :=
  (Lp.memLp f).of_le_mul (c := 1)
    (Complex.continuous_im.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simpa [one_mul] using Complex.abs_im_le_norm (f t))

def imLp (μ : Measure ℝ) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (imLp_memLp μ f).toLp (fun t => (f t).im)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (imLp_memLp μ (f₁ + f₂)),
          MemLp.coeFn_toLp (imLp_memLp μ f₁),
          MemLp.coeFn_toLp (imLp_memLp μ f₂),
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((imLp_memLp μ f₁).toLp _) ((imLp_memLp μ f₂).toLp _)] with t h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, Complex.add_im]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (imLp_memLp μ (c • f)),
          MemLp.coeFn_toLp (imLp_memLp μ f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((imLp_memLp μ f).toLp _)] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢
        rw [h1, h4, h2, h3, Complex.real_smul, smul_eq_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] }
    1
    (fun f => by
      change ‖(imLp_memLp μ f).toLp (fun t => (f t).im)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (imLp_memLp μ f))]
      have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1)
        (Complex.continuous_im.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun t => by simpa [one_mul] using Complex.abs_im_le_norm (f t)) 2
      simpa using hle)

lemma imLp_coeFn (μ : Measure ℝ) (f : Lp ℂ 2 μ) :
    ((imLp μ f : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun t => (f t).im :=
  MemLp.coeFn_toLp (imLp_memLp μ f)

lemma norm_sq_toComplexLp_add_I_smul (μ : Measure ℝ) (f g : Lp ℝ 2 μ) :
    ‖toComplexLp μ f + Complex.I • toComplexLp μ g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have h1 : ‖toComplexLp μ f + Complex.I • toComplexLp μ g‖ ^ 2 =
      (⟪toComplexLp μ f + Complex.I • toComplexLp μ g,
        toComplexLp μ f + Complex.I • toComplexLp μ g⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [h1, L2.inner_def (𝕜 := ℂ), ← real_inner_self_eq_norm_sq f, ← real_inner_self_eq_norm_sq g,
    L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ),
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) f f) (L2.integrable_inner (𝕜 := ℝ) g g)]
  set zf := toComplexLp μ f + Complex.I • toComplexLp μ g
  have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) zf zf)
  change ∫ t, (⟪zf t, zf t⟫_ℂ).re ∂μ = (∫ t, ⟪zf t, zf t⟫_ℂ ∂μ).re at hcomm
  rw [← hcomm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (toComplexLp μ f) (Complex.I • toComplexLp μ g),
    Lp.coeFn_smul Complex.I (toComplexLp μ g), toComplexLp_coeFn μ f, toComplexLp_coeFn μ g] with t h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  dsimp only [zf]
  rw [h1, h2, h3, h4, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]

/-- Complexification of a real bounded operator on `RealSeq` to `ComplexSeq`. -/
def complexifySeqCLM (T : RealSeq →L[ℝ] RealSeq) : ComplexSeq →L[ℂ] ComplexSeq :=
  LinearMap.mkContinuous
    { toFun := fun a => toComplexSeq (T (reSeq a)) + Complex.I • toComplexSeq (T (imSeq a))
      map_add' := fun a b => by
        simp only [map_add, smul_add]; abel
      map_smul' := fun c a => by
        have hre : reSeq (c • a) = c.re • reSeq a - c.im • imSeq a := by
          refine lp.ext (funext fun n => ?_)
          simp only [reSeq_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, imSeq_apply]
          exact Complex.mul_re c (a n)
        have him : imSeq (c • a) = c.re • imSeq a + c.im • reSeq a := by
          refine lp.ext (funext fun n => ?_)
          simp only [imSeq_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, reSeq_apply]
          rw [Complex.mul_im]
        rw [hre, him]
        simp only [map_sub, map_add, map_smul, RingHom.id_apply]
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, toComplexSeq_apply, Complex.real_smul, smul_eq_mul]
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          rw [mul_comm Complex.I]; exact (Complex.re_add_im c).symm
        conv_rhs => rw [hc]
        ring_nf; rw [Complex.I_sq]; ring }
    ‖T‖
    (fun a => by
      change ‖toComplexSeq (T (reSeq a)) + Complex.I • toComplexSeq (T (imSeq a))‖ ≤ ‖T‖ * ‖a‖
      have hsq : ‖toComplexSeq (T (reSeq a)) + Complex.I • toComplexSeq (T (imSeq a))‖ ^ 2 ≤
          (‖T‖ * ‖a‖) ^ 2 := by
        have hre : reSeq (toComplexSeq (T (reSeq a)) + Complex.I • toComplexSeq (T (imSeq a))) =
            T (reSeq a) := by
          refine lp.ext (funext fun n => ?_)
          simp [reSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
        have him : imSeq (toComplexSeq (T (reSeq a)) + Complex.I • toComplexSeq (T (imSeq a))) =
            T (imSeq a) := by
          refine lp.ext (funext fun n => ?_)
          simp [imSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
        rw [complexSeq_norm_sq_re_im, hre, him, mul_pow, complexSeq_norm_sq_re_im a, mul_add]
        have h1 : ‖T (reSeq a)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖reSeq a‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (reSeq a)) 2
          rwa [mul_pow] at this
        have h2 : ‖T (imSeq a)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖imSeq a‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (imSeq a)) 2
          rwa [mul_pow] at this
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg T) (norm_nonneg a)))

/-- Complex unitary equivalence `Wℂ : ℓ²(ℕ; ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` complexifying `jacobiEquivℝ`. -/
def jacobiEquivℂ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : ComplexSeq ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun a =>
        toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
          Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))
      invFun := fun f =>
        toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
          Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))
      map_add' := fun a b => by simp only [map_add, smul_add]; abel
      map_smul' := fun c a => by
        have hre : reSeq (c • a) = c.re • reSeq a - c.im • imSeq a := by
          refine lp.ext (funext fun n => ?_)
          simp only [reSeq_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, imSeq_apply]
          exact Complex.mul_re c (a n)
        have him : imSeq (c • a) = c.re • imSeq a + c.im • reSeq a := by
          refine lp.ext (funext fun n => ?_)
          simp only [imSeq_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, reSeq_apply]
          rw [Complex.mul_im]
        rw [hre, him]
        simp only [map_sub, map_add, map_smul, RingHom.id_apply]
        set fR := jacobiEquivℝ μ hsupp (reSeq a)
        set fI := jacobiEquivℝ μ hsupp (imSeq a)
        apply Lp.ext
        have hLHS :=
          ((Lp.coeFn_add (c.re • toComplexLp μ fR - c.im • toComplexLp μ fI)
              (Complex.I • (c.re • toComplexLp μ fI + c.im • toComplexLp μ fR))).and
            (Lp.coeFn_smul Complex.I (c.re • toComplexLp μ fI + c.im • toComplexLp μ fR))).and
          (((Lp.coeFn_sub (c.re • toComplexLp μ fR) (c.im • toComplexLp μ fI)).and
            (Lp.coeFn_add (c.re • toComplexLp μ fI) (c.im • toComplexLp μ fR))).and
          (((Lp.coeFn_smul c.re (toComplexLp μ fR)).and (Lp.coeFn_smul c.im (toComplexLp μ fI))).and
          ((Lp.coeFn_smul c.re (toComplexLp μ fI)).and (Lp.coeFn_smul c.im (toComplexLp μ fR)))))
        have hRHS :=
          ((Lp.coeFn_smul c (toComplexLp μ fR + Complex.I • toComplexLp μ fI)).and
            (Lp.coeFn_add (toComplexLp μ fR) (Complex.I • toComplexLp μ fI))).and
          ((Lp.coeFn_smul Complex.I (toComplexLp μ fI)).and
            ((toComplexLp_coeFn μ fR).and (toComplexLp_coeFn μ fI)))
        filter_upwards [hLHS, hRHS] with t hL hR
        rcases hL with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩
        rcases hR with ⟨⟨h9, h10⟩, ⟨h11, h12, h13⟩⟩
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          rw [mul_comm Complex.I]; exact (Complex.re_add_im c).symm
        conv_rhs => rw [hc]
        ring_nf; rw [Complex.I_sq]; ring
      left_inv := fun a => by
        dsimp only
        have hre : reLp μ (toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
            Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))) =
            jacobiEquivℝ μ hsupp (reSeq a) := by
          apply Lp.ext
          filter_upwards [reLp_coeFn μ _, Lp.coeFn_add (toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)))
              (Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))),
            Lp.coeFn_smul Complex.I (toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))),
            toComplexLp_coeFn μ (jacobiEquivℝ μ hsupp (reSeq a)),
            toComplexLp_coeFn μ (jacobiEquivℝ μ hsupp (imSeq a))] with t h1 h2 h3 h4 h5
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
          rw [h1, h2, h3, h4, h5]; simp
        have him : imLp μ (toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
            Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))) =
            jacobiEquivℝ μ hsupp (imSeq a) := by
          apply Lp.ext
          filter_upwards [imLp_coeFn μ _, Lp.coeFn_add (toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)))
              (Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))),
            Lp.coeFn_smul Complex.I (toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))),
            toComplexLp_coeFn μ (jacobiEquivℝ μ hsupp (reSeq a)),
            toComplexLp_coeFn μ (jacobiEquivℝ μ hsupp (imSeq a))] with t h1 h2 h3 h4 h5
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
          rw [h1, h2, h3, h4, h5]; simp
        rw [hre, him, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
        refine lp.ext (funext fun n => ?_)
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          toComplexSeq_apply, reSeq_apply, imSeq_apply, smul_eq_mul]
        rw [mul_comm Complex.I]; exact Complex.re_add_im (a n)
      right_inv := fun f => by
        dsimp only
        have hre : reSeq (toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
            Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))) =
            (jacobiEquivℝ μ hsupp).symm (reLp μ f) := by
          refine lp.ext (funext fun n => ?_)
          simp [reSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
        have him : imSeq (toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
            Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))) =
            (jacobiEquivℝ μ hsupp).symm (imLp μ f) := by
          refine lp.ext (funext fun n => ?_)
          simp [imSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
        rw [hre, him, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (toComplexLp μ (reLp μ f)) (Complex.I • toComplexLp μ (imLp μ f)),
          Lp.coeFn_smul Complex.I (toComplexLp μ (imLp μ f)),
          toComplexLp_coeFn μ (reLp μ f), toComplexLp_coeFn μ (imLp μ f),
          reLp_coeFn μ f, imLp_coeFn μ f] with t h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
        rw [h1, h2, h3, h4, h5, h6, mul_comm Complex.I, Complex.re_add_im] }
    (fun a => by
      change ‖toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
          Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))‖ ≤ ‖a‖
      have hsq : ‖toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
          Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a))‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [norm_sq_toComplexLp_add_I_smul, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map, ← complexSeq_norm_sq_re_im]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))
    (fun f => by
      change ‖toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
          Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))‖ ≤ ‖f‖
      have hre : reSeq (toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
          Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))) =
          (jacobiEquivℝ μ hsupp).symm (reLp μ f) := by
        refine lp.ext (funext fun n => ?_)
        simp [reSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
      have him : imSeq (toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
          Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))) =
          (jacobiEquivℝ μ hsupp).symm (imLp μ f) := by
        refine lp.ext (funext fun n => ?_)
        simp [imSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
      have hsq : ‖toComplexSeq ((jacobiEquivℝ μ hsupp).symm (reLp μ f)) +
          Complex.I • toComplexSeq ((jacobiEquivℝ μ hsupp).symm (imLp μ f))‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [complexSeq_norm_sq_re_im, hre, him, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map]
        have hf_eq : f = toComplexLp μ (reLp μ f) + Complex.I • toComplexLp μ (imLp μ f) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_add (toComplexLp μ (reLp μ f)) (Complex.I • toComplexLp μ (imLp μ f)),
            Lp.coeFn_smul Complex.I (toComplexLp μ (imLp μ f)),
            toComplexLp_coeFn μ (reLp μ f), toComplexLp_coeFn μ (imLp μ f),
            reLp_coeFn μ f, imLp_coeFn μ f] with t h1 h2 h3 h4 h5 h6
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
          rw [h1, h2, h3, h4, h5, h6, mul_comm Complex.I, Complex.re_add_im]
        conv_rhs => rw [hf_eq]
        rw [norm_sq_toComplexLp_add_I_smul]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

lemma jacobiEquivℂ_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (a : ComplexSeq) :
    jacobiEquivℂ μ hsupp a =
      toComplexLp μ (jacobiEquivℝ μ hsupp (reSeq a)) +
        Complex.I • toComplexLp μ (jacobiEquivℝ μ hsupp (imSeq a)) := rfl

lemma jacobiEquivℂ_single_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    jacobiEquivℂ μ hsupp (lp.single 2 0 (1 : ℂ)) = constOneLp μ := by
  have hre : reSeq (lp.single 2 0 (1 : ℂ)) = lp.single 2 0 (1 : ℝ) := by
    refine lp.ext (funext fun n => ?_)
    rw [reSeq_apply]
    by_cases hn : n = 0
    · subst hn; simp [lp.single_apply]
    · simp [lp.single_apply, hn]
  have him : imSeq (lp.single 2 0 (1 : ℂ)) = 0 := by
    refine lp.ext (funext fun n => ?_)
    rw [imSeq_apply]
    by_cases hn : n = 0
    · subst hn; simp [lp.single_apply]
    · simp [lp.single_apply, hn]
  rw [jacobiEquivℂ_apply, hre, him, map_zero, map_zero, smul_zero, add_zero, jacobiEquivℝ_single_zero]
  apply Lp.ext
  filter_upwards [toComplexLp_coeFn μ (constOneLpℝ μ), constOneLpℝ_coeFn μ,
    constOneLp_coeFn μ] with t h1 h2 h3
  rw [h1, h2, h3, Complex.ofReal_one]

lemma jacobiEquivℂ_intertwine (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (a : ComplexSeq) :
    jacobiEquivℂ μ hsupp (complexifySeqCLM (jacobiOpℝ μ hsupp) a) =
      mulCoordCLM μ hsupp (jacobiEquivℂ μ hsupp a) := by
  have hre : reSeq (complexifySeqCLM (jacobiOpℝ μ hsupp) a) = jacobiOpℝ μ hsupp (reSeq a) := by
    refine lp.ext (funext fun n => ?_)
    simp [complexifySeqCLM, reSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
  have him : imSeq (complexifySeqCLM (jacobiOpℝ μ hsupp) a) = jacobiOpℝ μ hsupp (imSeq a) := by
    refine lp.ext (funext fun n => ?_)
    simp [complexifySeqCLM, imSeq_apply, lp.coeFn_smul, toComplexSeq_apply]
  rw [jacobiEquivℂ_apply, jacobiEquivℂ_apply, hre, him, jacobiEquivℝ_jacobiOpℝ, jacobiEquivℝ_jacobiOpℝ]
  set fR := jacobiEquivℝ μ hsupp (reSeq a)
  set fI := jacobiEquivℝ μ hsupp (imSeq a)
  apply Lp.ext
  have hLHS :=
    ((Lp.coeFn_add (toComplexLp μ (mulCoordCLMℝ μ hsupp fR)) (Complex.I • toComplexLp μ (mulCoordCLMℝ μ hsupp fI))).and
      (Lp.coeFn_smul Complex.I (toComplexLp μ (mulCoordCLMℝ μ hsupp fI)))).and
    (((toComplexLp_coeFn μ (mulCoordCLMℝ μ hsupp fR)).and (toComplexLp_coeFn μ (mulCoordCLMℝ μ hsupp fI))).and
      ((mulCoordCLMℝ_coeFn μ hsupp fR).and (mulCoordCLMℝ_coeFn μ hsupp fI)))
  have hRHS :=
    ((mulCoordCLM_coeFn μ hsupp (toComplexLp μ fR + Complex.I • toComplexLp μ fI)).and
      (Lp.coeFn_add (toComplexLp μ fR) (Complex.I • toComplexLp μ fI))).and
    ((Lp.coeFn_smul Complex.I (toComplexLp μ fI)).and
      ((toComplexLp_coeFn μ fR).and (toComplexLp_coeFn μ fI)))
  filter_upwards [hLHS, hRHS] with t hL hR
  rcases hL with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
  rcases hR with ⟨⟨h7, h8⟩, ⟨h9, h10, h11⟩⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h8 h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  push_cast; ring

end RealComplexJacobi

section SheetJacobiTail

/-- Extract scalar coordinate sequence `b ↦ (z b).ofLp j` in `ℓ²(ℕ; ℝ)`. -/
lemma coordSeq_memℓp {N : ℕ} (z : SheetSpace N) (j : Fin N) :
    Memℓp (fun b : ℕ => (z b).ofLp j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (sheet_summable_norm_sq z)
  rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
  exact Finset.single_le_sum (f := fun k : Fin N => ((z b).ofLp k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

def coordSeq {N : ℕ} (z : SheetSpace N) (j : Fin N) : RealSeq :=
  ⟨fun b => (z b).ofLp j, coordSeq_memℓp z j⟩

@[simp] lemma coordSeq_apply {N : ℕ} (z : SheetSpace N) (j : Fin N) (b : ℕ) :
    coordSeq z j b = (z b).ofLp j := rfl

lemma sheet_norm_sq_eq_sum_coordSeq {N : ℕ} (z : SheetSpace N) :
    ‖z‖ ^ 2 = ∑ j : Fin N, ‖coordSeq z j‖ ^ 2 := by
  rw [sheet_norm_sq_eq_tsum]
  have h1 : ∀ b : ℕ, ‖z b‖ ^ 2 = ∑ j : Fin N, (coordSeq z j b) ^ 2 := fun b => by
    rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]; rfl
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun j _ => realSeq_summable_sq (coordSeq z j))]
  refine Finset.sum_congr rfl fun j _ => (realSeq_norm_sq_eq_tsum (coordSeq z j)).symm

lemma coordSeq_add {N : ℕ} (x y : SheetSpace N) (j : Fin N) :
    coordSeq (x + y) j = coordSeq x j + coordSeq y j :=
  lp.ext (funext fun _ => rfl)

lemma coordSeq_smul {N : ℕ} (c : ℝ) (x : SheetSpace N) (j : Fin N) :
    coordSeq (c • x) j = c • coordSeq x j :=
  lp.ext (funext fun _ => rfl)

/-- Tensor-product operator `J ⊗ I_{ℝ^N}` on `SheetSpace N` acting coordinatewise by `J : RealSeq →L[ℝ] RealSeq`. -/
lemma tensorSeqOp_memℓp {N : ℕ} (J : RealSeq →L[ℝ] RealSeq) (z : SheetSpace N) :
    Memℓp (fun b : ℕ => WithLp.toLp 2 (fun j : Fin N => J (coordSeq z j) b)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have heq : (fun b : ℕ => ‖WithLp.toLp 2 (fun j : Fin N => J (coordSeq z j) b)‖ ^ 2) =
      fun b => ∑ j : Fin N, (J (coordSeq z j) b) ^ 2 := by
    funext b; rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
  rw [heq]
  exact summable_sum fun j _ => realSeq_summable_sq (J (coordSeq z j))

def tensorSeqOpVal {N : ℕ} (J : RealSeq →L[ℝ] RealSeq) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => WithLp.toLp 2 (fun j : Fin N => J (coordSeq z j) b), tensorSeqOp_memℓp J z⟩

def tensorSeqOp {N : ℕ} (J : RealSeq →L[ℝ] RealSeq) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := tensorSeqOpVal J
      map_add' := fun x y => lp.ext (funext fun b => by
        ext j; change J (coordSeq (x + y) j) b = J (coordSeq x j) b + J (coordSeq y j) b
        rw [coordSeq_add, map_add]; rfl)
      map_smul' := fun c x => lp.ext (funext fun b => by
        ext j; change J (coordSeq (c • x) j) b = c * J (coordSeq x j) b
        rw [coordSeq_smul, map_smul]; rfl) }
    ‖J‖
    (fun z => by
      change ‖tensorSeqOpVal J z‖ ≤ ‖J‖ * ‖z‖
      have hsq : ‖tensorSeqOpVal J z‖ ^ 2 ≤ (‖J‖ * ‖z‖) ^ 2 := by
        rw [sheet_norm_sq_eq_sum_coordSeq, mul_pow, sheet_norm_sq_eq_sum_coordSeq z, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hcj : coordSeq (tensorSeqOpVal J z) j = J (coordSeq z j) := lp.ext (funext fun _ => rfl)
        rw [hcj]
        have := pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm (coordSeq z j)) 2
        rwa [mul_pow] at this
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg J) (norm_nonneg z)))

@[simp] lemma tensorSeqOp_apply {N : ℕ} (J : RealSeq →L[ℝ] RealSeq) (z : SheetSpace N)
    (b : ℕ) (j : Fin N) :
    (tensorSeqOp J z b).ofLp j = J (coordSeq z j) b := rfl

lemma tensorSeqOp_norm_le (N : ℕ) (J : RealSeq →L[ℝ] RealSeq) :
    ‖tensorSeqOp (N := N) J‖ ≤ ‖J‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg J) _

lemma tensorSeqOp_selfAdj {N : ℕ} {J : RealSeq →L[ℝ] RealSeq}
    (hJ : ∀ a b, ⟪J a, b⟫_ℝ = ⟪a, J b⟫_ℝ) (x y : SheetSpace N) :
    ⟪tensorSeqOp J x, y⟫_ℝ = ⟪x, tensorSeqOp J y⟫_ℝ := by
  have hts : ∀ u v : SheetSpace N, ⟪u, v⟫_ℝ = ∑ j : Fin N, ⟪coordSeq u j, coordSeq v j⟫_ℝ := by
    intro u v
    rw [lp.inner_eq_tsum]
    have hpt : ∀ b : ℕ, ⟪u b, v b⟫_ℝ = ∑ j : Fin N, ⟪coordSeq u j b, coordSeq v j b⟫_ℝ := fun b => by
      simp [PiLp.inner_apply, RCLike.inner_apply]
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum (fun j _ => lp.summable_inner (𝕜 := ℝ) (coordSeq u j) (coordSeq v j))]
    refine Finset.sum_congr rfl fun j _ => (lp.inner_eq_tsum (coordSeq u j) (coordSeq v j)).symm
  rw [hts, hts]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : coordSeq (tensorSeqOp J x) j = J (coordSeq x j) := lp.ext (funext fun _ => rfl)
  have h2 : coordSeq (tensorSeqOp J y) j = J (coordSeq y j) := lp.ext (funext fun _ => rfl)
  rw [h1, h2, hJ]

lemma tensorSeqOp_comm_sheetMap {N : ℕ} (J : RealSeq →L[ℝ] RealSeq) (M : Matrix (Fin N) (Fin N) ℝ) :
    (tensorSeqOp J).comp (sheetMap M) = (sheetMap M).comp (tensorSeqOp J) := by
  ext z b j
  change J (coordSeq (sheetMap M z) j) b = (M *ᵥ fun k => J (coordSeq z k) b) j
  have hcoord : coordSeq (sheetMap M z) j = ∑ k : Fin N, M j k • coordSeq z k := by
    refine lp.ext (funext fun c => ?_)
    have hsum_lp : ∀ (s : Finset (Fin N)) (f : Fin N → RealSeq),
        (∑ k ∈ s, f k) c = ∑ k ∈ s, f k c := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
    rw [hsum_lp]
    simp [coordSeq_apply, sheetMap_apply, matCLM_apply, Matrix.mulVec, dotProduct]
  rw [hcoord, map_sum]
  have hsum_lp : ∀ (s : Finset (Fin N)) (f : Fin N → RealSeq),
      (∑ k ∈ s, f k) b = ∑ k ∈ s, f k b := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_lp]
  simp [Matrix.mulVec, dotProduct, map_smul]

/-- Vector inner-product sequence `b ↦ ⟪u, z b⟫_ℝ` in `ℓ²(ℕ; ℝ)`. -/
def vecInnerSeq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (z : SheetSpace N) : RealSeq :=
  ∑ j : Fin N, u.ofLp j • coordSeq z j

lemma vecInnerSeq_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (z : SheetSpace N) (b : ℕ) :
    vecInnerSeq u z b = ⟪u, z b⟫_ℝ := by
  dsimp only [vecInnerSeq]
  have hsum_lp : ∀ (s : Finset (Fin N)) (f : Fin N → RealSeq),
      (∑ k ∈ s, f k) b = ∑ k ∈ s, f k b := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_lp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => by simp [RCLike.inner_apply, mul_comm]

lemma vecInnerSeq_tensorSeqOp {N : ℕ} (J : RealSeq →L[ℝ] RealSeq)
    (u : EuclideanSpace ℝ (Fin N)) (z : SheetSpace N) :
    vecInnerSeq u (tensorSeqOp J z) = J (vecInnerSeq u z) := by
  dsimp only [vecInnerSeq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have hcj : coordSeq (tensorSeqOp J z) j = J (coordSeq z j) := lp.ext (funext fun _ => rfl)
  rw [hcj]

/-- Isometric embedding `ι_tail : SheetSpace N →L[ℝ] SheetSpace N` placing sheet `n` at `m + n`. -/
lemma tailEmbed_memℓp (m N : ℕ) (z : SheetSpace N) :
    Memℓp (fun b : ℕ => if b < m then (0 : EuclideanSpace ℝ (Fin N)) else z (b - m)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff m]
  refine (sheet_summable_norm_sq z).congr fun n => ?_
  simp [Nat.not_lt.mpr (Nat.le_add_left m n)]

def tailEmbedVal (m N : ℕ) (z : SheetSpace N) : SheetSpace N :=
  ⟨fun b => if b < m then 0 else z (b - m), tailEmbed_memℓp m N z⟩

def tailEmbed (m N : ℕ) : SheetSpace N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := tailEmbedVal m N
      map_add' := fun x y => lp.ext (funext fun b => by
        change (if b < m then 0 else (x + y) (b - m)) =
          (if b < m then 0 else x (b - m)) + (if b < m then 0 else y (b - m))
        split_ifs <;> simp)
      map_smul' := fun c x => lp.ext (funext fun b => by
        change (if b < m then 0 else (c • x) (b - m)) =
          c • (if b < m then 0 else x (b - m))
        split_ifs <;> simp) }
    1
    (fun z => by
      change ‖tailEmbedVal m N z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      have hsq : ‖tailEmbedVal m N z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum,
          ← (sheet_summable_norm_sq (tailEmbedVal m N z)).sum_add_tsum_nat_add m]
        have h0 : ∑ b ∈ Finset.range m, ‖tailEmbedVal m N z b‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [tailEmbedVal, Finset.mem_range.mp hb]
        rw [h0, zero_add]
        congr 1; funext n
        simp [tailEmbedVal, Nat.not_lt.mpr (Nat.le_add_left m n)]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

@[simp] lemma tailEmbed_apply (m N : ℕ) (z : SheetSpace N) (b : ℕ) :
    tailEmbed m N z b = if b < m then 0 else z (b - m) := rfl

lemma tailEmbed_norm (m N : ℕ) (z : SheetSpace N) : ‖tailEmbed m N z‖ = ‖z‖ := by
  have hsq : ‖tailEmbed m N z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum,
      ← (sheet_summable_norm_sq (tailEmbed m N z)).sum_add_tsum_nat_add m]
    have h0 : ∑ b ∈ Finset.range m, ‖tailEmbed m N z b‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [tailEmbed_apply, Finset.mem_range.mp hb]
    rw [h0, zero_add]
    congr 1; funext n
    simp [tailEmbed_apply, Nat.not_lt.mpr (Nat.le_add_left m n)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma tailShiftFun_memℓp (m N : ℕ) (z : SheetSpace N) :
    Memℓp (fun k : ℕ => z (m + k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h := (summable_nat_add_iff m).mpr (sheet_summable_norm_sq z)
  exact h.congr fun k => by rw [Nat.add_comm]

lemma tailEmbed_adjoint_apply (m N : ℕ) (z : SheetSpace N) (n : ℕ) :
    (tailEmbed m N).adjoint z n = z (m + n) := by
  set w : SheetSpace N := ⟨fun k => z (m + k), tailShiftFun_memℓp m N z⟩
  have hEq : (tailEmbed m N).adjoint z = w := by
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
      ← (lp.summable_inner (𝕜 := ℝ) (tailEmbed m N x) z).sum_add_tsum_nat_add m]
    have h0 : ∑ b ∈ Finset.range m, ⟪tailEmbed m N x b, z b⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [tailEmbed_apply, Finset.mem_range.mp hb]
    rw [h0, zero_add]
    congr 1; funext k
    simp [tailEmbed_apply, w, Nat.add_comm]
  rw [hEq]

lemma tailEmbed_isometry (m N : ℕ) : (tailEmbed m N).adjoint.comp (tailEmbed m N) = 1 := by
  ext1 z; refine lp.ext (funext fun n => ?_)
  rw [ContinuousLinearMap.comp_apply, tailEmbed_adjoint_apply, tailEmbed_apply]
  simp [Nat.not_lt.mpr (Nat.le_add_right m n)]

lemma sheetEmbed_adjoint_comp_tailEmbed (m N : ℕ) :
    (sheetEmbed m N).adjoint.comp (tailEmbed m N) = 0 := by
  ext1 z; ext ⟨b, j⟩
  rw [ContinuousLinearMap.comp_apply, sheetEmbed_adjoint_apply]
  simp [tailEmbed_apply, b.isLt]

lemma tailEmbed_adjoint_comp_sheetEmbed (m N : ℕ) :
    (tailEmbed m N).adjoint.comp (sheetEmbed m N) = 0 := by
  ext1 x; refine lp.ext (funext fun n => ?_)
  rw [ContinuousLinearMap.comp_apply, tailEmbed_adjoint_apply, sheetEmbed_apply]
  simp [Nat.not_lt.mpr (Nat.le_add_right m n)]

lemma tailEmbed_comm_sheetMap (m : ℕ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (tailEmbed m N).comp (sheetMap M) = (sheetMap M).comp (tailEmbed m N) := by
  ext1 z; refine lp.ext (funext fun b => ?_)
  change (if b < m then 0 else matCLM M (z (b - m))) =
    matCLM M (if b < m then 0 else z (b - m))
  split_ifs <;> simp

lemma tailEmbed_adjoint_comm_sheetMap (m : ℕ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (tailEmbed m N).adjoint.comp (sheetMap M) = (sheetMap M).comp (tailEmbed m N).adjoint := by
  ext1 z; refine lp.ext (funext fun n => ?_)
  simp [ContinuousLinearMap.comp_apply, tailEmbed_adjoint_apply, sheetMap_apply]

lemma sheet_eq_tailEmbed_of_head_zero {m N : ℕ} {z : SheetSpace N}
    (hz : (sheetEmbed m N).adjoint z = 0) :
    z = tailEmbed m N ((tailEmbed m N).adjoint z) := by
  refine lp.ext (funext fun b => ?_)
  rw [tailEmbed_apply]
  split_ifs with hbm
  · ext j
    have h0 : ((sheetEmbed m N).adjoint z).ofLp (⟨b, hbm⟩, j) = 0 := by rw [hz]; rfl
    rw [sheetEmbed_adjoint_apply] at h0
    exact h0
  · rw [tailEmbed_adjoint_apply, Nat.add_sub_of_le (Nat.le_of_not_lt hbm)]

/-- **Canonical Real Prescribed-Measure Jacobi Tail Operator on `SheetSpace N`**:
`J_sheet = α_tail • ∑ i, ι_tail (J_{μ_i} ⊗ Π_i) ι_tail*`.
Independent of any coupling direction `u₀`, self-adjoint, supported strictly on sheets `b ≥ m`,
with `‖J_sheet‖ ≤ |α_tail|`. -/
def sheetJacobiTail (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    SheetSpace N →L[ℝ] SheetSpace N :=
  α_tail • ∑ i : Fin sd.s,
    (tailEmbed m N).comp ((tensorSeqOp (jacobiOpℝ (μ i) (hsupp i))).comp
      ((sheetMap (sd.proj i)).comp (tailEmbed m N).adjoint))

lemma sheetJacobiTail_selfAdj (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) (x y : SheetSpace N) :
    ⟪sheetJacobiTail m sd μ hsupp α_tail x, y⟫_ℝ =
      ⟪x, sheetJacobiTail m sd μ hsupp α_tail y⟫_ℝ := by
  dsimp only [sheetJacobiTail]
  simp only [smul_apply, sum_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right (tailEmbed m N),
    tensorSeqOp_selfAdj (jacobiOpℝ_selfAdj (μ i) (hsupp i)),
    sd.coreProj_selfAdj i,
    ← ContinuousLinearMap.comp_apply (sheetMap (sd.proj i)),
    ← tensorSeqOp_comm_sheetMap,
    ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left (tailEmbed m N)]

lemma sheetJacobiTail_comp_sheetEmbed (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    (sheetJacobiTail m sd μ hsupp α_tail).comp (sheetEmbed m N) = 0 := by
  dsimp only [sheetJacobiTail]
  rw [ContinuousLinearMap.smul_comp, clm_sum_comp]
  have h0 : ∑ i : Fin sd.s,
      ((tailEmbed m N).comp ((tensorSeqOp (jacobiOpℝ (μ i) (hsupp i))).comp
        ((sheetMap (sd.proj i)).comp (tailEmbed m N).adjoint))).comp (sheetEmbed m N) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ContinuousLinearMap.comp_assoc, tailEmbed_adjoint_comp_sheetEmbed,
      ContinuousLinearMap.comp_zero]
  ext1 x; simp [h0]

lemma sheetEmbed_adjoint_comp_sheetJacobiTail (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    (sheetEmbed m N).adjoint.comp (sheetJacobiTail m sd μ hsupp α_tail) = 0 := by
  dsimp only [sheetJacobiTail]
  rw [ContinuousLinearMap.comp_smul, clm_comp_sum]
  have h0 : ∑ i : Fin sd.s,
      (sheetEmbed m N).adjoint.comp
        ((tailEmbed m N).comp ((tensorSeqOp (jacobiOpℝ (μ i) (hsupp i))).comp
          ((sheetMap (sd.proj i)).comp (tailEmbed m N).adjoint))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← ContinuousLinearMap.comp_assoc, sheetEmbed_adjoint_comp_tailEmbed,
      ContinuousLinearMap.zero_comp]
  ext1 x; simp [h0]

lemma sheetJacobiTail_norm_le (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {α_tail : ℝ} (hαt : 0 ≤ α_tail) :
    ‖sheetJacobiTail m sd μ hsupp α_tail‖ ≤ α_tail := by
  refine ContinuousLinearMap.opNorm_le_bound _ hαt fun z => ?_
  set w : SheetSpace N := (tailEmbed m N).adjoint z
  set S : SheetSpace N := ∑ i : Fin sd.s,
    tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) (sheetMap (sd.proj i) w)
  have hval : sheetJacobiTail m sd μ hsupp α_tail z = α_tail • tailEmbed m N S := by
    dsimp only [sheetJacobiTail, S, w]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg hαt, tailEmbed_norm]
  refine mul_le_mul_of_nonneg_left ?_ hαt
  have hsq : ‖S‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hS_sq : ‖S‖ ^ 2 = ∑ i : Fin sd.s,
        ‖tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) (sheetMap (sd.proj i) w)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq _
      · intro j _ hji
        have hcomm_i : tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) (sheetMap (sd.proj i) w) =
            sheetMap (sd.proj i) (tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) w) := by
          have := congrArg (fun f => f w) (tensorSeqOp_comm_sheetMap (jacobiOpℝ (μ i) (hsupp i)) (sd.proj i))
          simpa using this
        have hcomm_j : tensorSeqOp (jacobiOpℝ (μ j) (hsupp j)) (sheetMap (sd.proj j) w) =
            sheetMap (sd.proj j) (tensorSeqOp (jacobiOpℝ (μ j) (hsupp j)) w) := by
          have := congrArg (fun f => f w) (tensorSeqOp_comm_sheetMap (jacobiOpℝ (μ j) (hsupp j)) (sd.proj j))
          simpa using this
        rw [hcomm_i, hcomm_j, sd.coreProj_selfAdj i,
          ← ContinuousLinearMap.comp_apply (sheetMap (sd.proj i)) (sheetMap (sd.proj j)),
          sd.coreProj_orth hji.symm, zero_apply, inner_zero_right]
      · simp
    have hle_w : ‖S‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hS_sq, sd.coreProj_norm_sq_sum w]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := (tensorSeqOp (jacobiOpℝ (μ i) (hsupp i))).le_opNorm (sheetMap (sd.proj i) w)
      have h2 := h1.trans ((mul_le_mul_of_nonneg_right
        ((tensorSeqOp_norm_le N _).trans (jacobiOpℝ_norm_le_one (μ i) (hsupp i)))
        (norm_nonneg _)).trans_eq (one_mul _))
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hw_le : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      dsimp only [w]
      rw [sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum z,
        ← (sheet_summable_norm_sq z).sum_add_tsum_nat_add m]
      have hpt : (∑' n : ℕ, ‖(tailEmbed m N).adjoint z n‖ ^ 2) = ∑' n : ℕ, ‖z (n + m)‖ ^ 2 := by
        congr 1; funext n; rw [tailEmbed_adjoint_apply, Nat.add_comm]
      rw [hpt]
      linarith [Finset.sum_nonneg (s := Finset.range m) fun b _ => sq_nonneg ‖z b‖]
    exact hle_w.trans hw_le
  exact le_of_sq_le_sq hsq (norm_nonneg z)

/-- Orthogonal spectator subspace inside eigenspace `ran(Π_i)` perpendicular to the chosen unit
coupling direction `u₀ i`. -/
def specSubspace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (i : Fin sd.s) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.range (matCLM (sd.proj i)).toLinearMap ⊓ (Submodule.span ℝ {u₀ i})ᗮ

/-- Orthonormal basis of the `(m_i - 1)`-dimensional spectator subspace `specSubspace sd u₀ i`. -/
def specBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (i : Fin sd.s) :=
  stdOrthonormalBasis ℝ (specSubspace sd u₀ i)

/-- Index type for all spectator directions across all `s` eigenspaces. -/
abbrev SpecIdx {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) :=
  Σ i : Fin sd.s, Fin (Module.finrank ℝ (specSubspace sd u₀ i))

def specCard {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) : ℕ :=
  Fintype.card (SpecIdx sd u₀)

def specEquiv {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) :
    Fin (specCard sd u₀) ≃ SpecIdx sd u₀ :=
  (Fintype.equivFin (SpecIdx sd u₀)).symm

def specChan {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q : Fin (specCard sd u₀)) : Fin sd.s :=
  (specEquiv sd u₀ q).1

def specVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q : Fin (specCard sd u₀)) :
    EuclideanSpace ℝ (Fin N) :=
  (specBasis sd u₀ (specEquiv sd u₀ q).1 (specEquiv sd u₀ q).2 : EuclideanSpace ℝ (Fin N))

lemma specVec_eq_of_equiv {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) {q : Fin (specCard sd u₀)}
    {i : Fin sd.s} {r : Fin (Module.finrank ℝ (specSubspace sd u₀ i))}
    (hq : specEquiv sd u₀ q = ⟨i, r⟩) :
    specVec sd u₀ q = (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) := by
  unfold specVec
  generalize specEquiv sd u₀ q = p at hq ⊢
  subst hq; rfl

lemma specVec_proj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q : Fin (specCard sd u₀)) :
    matCLM (sd.proj (specChan sd u₀ q)) (specVec sd u₀ q) = specVec sd u₀ q := by
  have hmem : specVec sd u₀ q ∈ LinearMap.range (matCLM (sd.proj (specChan sd u₀ q))).toLinearMap :=
    ((specBasis sd u₀ (specEquiv sd u₀ q).1 (specEquiv sd u₀ q).2).2).1
  rcases hmem with ⟨y, hy⟩
  change matCLM (sd.proj (specChan sd u₀ q)) y = specVec sd u₀ q at hy
  rw [← hy]
  change (matCLM (sd.proj (specChan sd u₀ q))).comp (matCLM (sd.proj (specChan sd u₀ q))) y = _
  rw [matCLM_comp, sd.hproj_idem]

lemma specVec_proj_other {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q : Fin (specCard sd u₀))
    {i : Fin sd.s} (hi : i ≠ specChan sd u₀ q) :
    matCLM (sd.proj i) (specVec sd u₀ q) = 0 := by
  rw [← specVec_proj sd u₀ q, ← ContinuousLinearMap.comp_apply, matCLM_comp,
    sd.hproj_orth i _ hi, matCLM_zero, zero_apply]

lemma inner_u₀_u₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (i j : Fin sd.s) :
    ⟪u₀ i, u₀ j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [hu₀_norm]
  · simp only [hij, ↓reduceIte]
    rw [← hu₀_eig i, ← hu₀_eig j, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      sd.hproj_symm i, ← ContinuousLinearMap.comp_apply, matCLM_comp,
      sd.hproj_orth i j hij, matCLM_zero, zero_apply, inner_zero_right]

lemma inner_u₀_specVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (i : Fin sd.s) (q : Fin (specCard sd u₀)) :
    ⟪u₀ i, specVec sd u₀ q⟫_ℝ = 0 := by
  by_cases hi : i = specChan sd u₀ q
  · subst hi
    have horth := ((specBasis sd u₀ (specEquiv sd u₀ q).1 (specEquiv sd u₀ q).2).2).2
    exact (Submodule.mem_orthogonal _ _).mp horth (u₀ _) (Submodule.subset_span rfl)
  · rw [← hu₀_eig i, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      sd.hproj_symm i, specVec_proj_other sd u₀ q hi, inner_zero_right]

lemma inner_specVec_specVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q₁ q₂ : Fin (specCard sd u₀)) :
    ⟪specVec sd u₀ q₁, specVec sd u₀ q₂⟫_ℝ = if q₁ = q₂ then 1 else 0 := by
  by_cases hch : specChan sd u₀ q₁ = specChan sd u₀ q₂
  · by_cases hq : q₁ = q₂
    · subst hq
      simp only [↓reduceIte]
      have h1 : ‖specVec sd u₀ q₁‖ = 1 :=
        (specBasis sd u₀ (specEquiv sd u₀ q₁).1).orthonormal.1 (specEquiv sd u₀ q₁).2
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    · simp only [hq, ↓reduceIte]
      have heq_s : specEquiv sd u₀ q₁ ≠ specEquiv sd u₀ q₂ := fun h => hq ((specEquiv sd u₀).injective h)
      rcases hq1 : specEquiv sd u₀ q₁ with ⟨i1, r1⟩
      rcases hq2 : specEquiv sd u₀ q₂ with ⟨i2, r2⟩
      have hi_eq : i1 = i2 := by simpa [specChan, hq1, hq2] using hch
      subst hi_eq
      have hr_ne : r1 ≠ r2 := fun hr => heq_s (by rw [hq1, hq2, hr])
      have h1 : specVec sd u₀ q₁ = (specBasis sd u₀ i1 r1 : EuclideanSpace ℝ (Fin N)) :=
        specVec_eq_of_equiv sd u₀ hq1
      have h2 : specVec sd u₀ q₂ = (specBasis sd u₀ i1 r2 : EuclideanSpace ℝ (Fin N)) :=
        specVec_eq_of_equiv sd u₀ hq2
      rw [h1, h2]
      exact (specBasis sd u₀ i1).orthonormal.2 hr_ne
  · have hq : q₁ ≠ q₂ := fun h => hch (by rw [h])
    simp only [hq, ↓reduceIte]
    rw [← specVec_proj sd u₀ q₁, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      sd.hproj_symm, specVec_proj_other sd u₀ q₂ hch, inner_zero_right]

lemma euclid_decomp_eigenspace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (i : Fin sd.s) (x : EuclideanSpace ℝ (Fin N)) :
    matCLM (sd.proj i) x =
      ⟪u₀ i, x⟫_ℝ • u₀ i +
        ∑ r : Fin (Module.finrank ℝ (specSubspace sd u₀ i)),
          ⟪(specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)), x⟫_ℝ •
            (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) := by
  set w : EuclideanSpace ℝ (Fin N) := matCLM (sd.proj i) x - ⟪u₀ i, x⟫_ℝ • u₀ i
  have hw_eig : w ∈ LinearMap.range (matCLM (sd.proj i)).toLinearMap := by
    refine Submodule.sub_mem _ ⟨x, rfl⟩ ?_
    exact Submodule.smul_mem _ _ ⟨u₀ i, hu₀_eig i⟩
  have hw_orth : w ∈ (Submodule.span ℝ {u₀ i})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only [w]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hu₀_norm i, one_pow, mul_one, ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      sd.hproj_symm i, hu₀_eig i, real_inner_comm, sub_self]
  let w_sub : specSubspace sd u₀ i := ⟨w, hw_eig, hw_orth⟩
  have hw_sum := (specBasis sd u₀ i).sum_repr' w_sub
  have hw_val : w = ∑ r, ⟪(specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)), x⟫_ℝ •
      (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) := by
    have hcoe := congrArg (fun v : specSubspace sd u₀ i => (v : EuclideanSpace ℝ (Fin N))) hw_sum.symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hcoe
    change (w_sub : EuclideanSpace ℝ (Fin N)) = _
    rw [hcoe]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    change ⟪(specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)), w⟫_ℝ = _
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right]
    have hr_eig : matCLM (sd.proj i) (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) =
        (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) := by
      rcases ((specBasis sd u₀ i r).2).1 with ⟨y, hy⟩
      change matCLM (sd.proj i) y = _ at hy
      rw [← hy]; change (matCLM (sd.proj i)).comp (matCLM (sd.proj i)) y = _
      rw [matCLM_comp, sd.hproj_idem]
    have hr_orth : ⟪(specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)), u₀ i⟫_ℝ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp ((specBasis sd u₀ i r).2).2
        (u₀ i) (Submodule.subset_span rfl))
    rw [hr_orth, mul_zero, sub_zero, ← ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint,
      sd.hproj_symm i, hr_eig]
  have : matCLM (sd.proj i) x = ⟪u₀ i, x⟫_ℝ • u₀ i + w := by simp [w]
  rw [this, hw_val]

lemma euclid_decomp_full {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    x = (∑ i : Fin sd.s, ⟪u₀ i, x⟫_ℝ • u₀ i) +
        (∑ q : Fin (specCard sd u₀), ⟪specVec sd u₀ q, x⟫_ℝ • specVec sd u₀ q) := by
  have hx : x = ∑ i : Fin sd.s, matCLM (sd.proj i) x := by
    have h := congrArg (fun f => f x) (by rw [← matCLM_sum, sd.hproj_sum, matCLM_one] :
      ∑ i : Fin sd.s, matCLM (sd.proj i) = 1)
    simpa using h.symm
  conv_lhs => rw [hx]
  simp_rw [euclid_decomp_eigenspace sd hu₀_eig hu₀_norm]
  rw [Finset.sum_add_distrib]
  congr 1
  have hsig : ∑ i : Fin sd.s, ∑ r : Fin (Module.finrank ℝ (specSubspace sd u₀ i)),
      ⟪(specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)), x⟫_ℝ •
        (specBasis sd u₀ i r : EuclideanSpace ℝ (Fin N)) =
      ∑ p : SpecIdx sd u₀,
        ⟪(specBasis sd u₀ p.1 p.2 : EuclideanSpace ℝ (Fin N)), x⟫_ℝ •
          (specBasis sd u₀ p.1 p.2 : EuclideanSpace ℝ (Fin N)) :=
    (Fintype.sum_sigma (fun p : SpecIdx sd u₀ =>
      ⟪(specBasis sd u₀ p.1 p.2 : EuclideanSpace ℝ (Fin N)), x⟫_ℝ •
        (specBasis sd u₀ p.1 p.2 : EuclideanSpace ℝ (Fin N)))).symm
  rw [hsig]
  refine Fintype.sum_equiv (specEquiv sd u₀).symm _ _ fun p => ?_
  have hp : specVec sd u₀ ((specEquiv sd u₀).symm p) =
      (specBasis sd u₀ p.1 p.2 : EuclideanSpace ℝ (Fin N)) :=
    specVec_eq_of_equiv sd u₀ ((specEquiv sd u₀).apply_symm_apply p)
  rw [hp]

lemma euclid_parseval_real {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, y⟫_ℝ = (∑ i : Fin sd.s, ⟪u₀ i, x⟫_ℝ * ⟪u₀ i, y⟫_ℝ) +
        (∑ q : Fin (specCard sd u₀), ⟪specVec sd u₀ q, x⟫_ℝ * ⟪specVec sd u₀ q, y⟫_ℝ) := by
  conv_lhs => rw [euclid_decomp_full sd hu₀_eig hu₀_norm x, euclid_decomp_full sd hu₀_eig hu₀_norm y]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪∑ i : Fin sd.s, ⟪u₀ i, x⟫_ℝ • u₀ i, ∑ j : Fin sd.s, ⟪u₀ j, y⟫_ℝ • u₀ j⟫_ℝ =
      ∑ i : Fin sd.s, ⟪u₀ i, x⟫_ℝ * ⟪u₀ i, y⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_u₀_u₀ sd hu₀_eig hu₀_norm]; simp
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, inner_u₀_u₀ sd hu₀_eig hu₀_norm]
      simp [hji.symm]
    · simp
  have h2 : ⟪∑ i : Fin sd.s, ⟪u₀ i, x⟫_ℝ • u₀ i,
      ∑ q : Fin (specCard sd u₀), ⟪specVec sd u₀ q, y⟫_ℝ • specVec sd u₀ q⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_u₀_specVec sd hu₀_eig]; simp
  have h3 : ⟪∑ q : Fin (specCard sd u₀), ⟪specVec sd u₀ q, x⟫_ℝ • specVec sd u₀ q,
      ∑ i : Fin sd.s, ⟪u₀ i, y⟫_ℝ • u₀ i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_u₀_specVec sd hu₀_eig]; simp
  have h4 : ⟪∑ q₁ : Fin (specCard sd u₀), ⟪specVec sd u₀ q₁, x⟫_ℝ • specVec sd u₀ q₁,
      ∑ q₂ : Fin (specCard sd u₀), ⟪specVec sd u₀ q₂, y⟫_ℝ • specVec sd u₀ q₂⟫_ℝ =
      ∑ q : Fin (specCard sd u₀), ⟪specVec sd u₀ q, x⟫_ℝ * ⟪specVec sd u₀ q, y⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [inner_sum, Finset.sum_eq_single q₁]
    · rw [inner_smul_left, inner_smul_right, inner_specVec_specVec sd u₀]; simp
    · intro q₂ _ hq
      rw [inner_smul_left, inner_smul_right, inner_specVec_specVec sd u₀]
      simp [hq.symm]
    · simp
  rw [h1, h2, h3, h4, add_zero, zero_add]

/-- Every real symmetric matrix `A` (`0 < N`) has unit eigenvectors `u₀ i ∈ ran(Π_i)` for
its canonical `SpectralData.ofHermitian hN hA`. -/
lemma SpectralData.ofHermitian_exists_unit_eigenvectors {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    let sd := SpectralData.ofHermitian hN hA
    ∃ u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N),
      (∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i) ∧ (∀ i, ‖u₀ i‖ = 1) := by
  classical
  intro sd
  have hex : ∀ i : Fin sd.s, ∃ u : EuclideanSpace ℝ (Fin N),
      matCLM (sd.proj i) u = u ∧ ‖u‖ = 1 := by
    intro i
    set vals : Finset ℝ := Finset.univ.image hA.eigenvalues
    have hvals_ne : vals.Nonempty := ⟨hA.eigenvalues ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let e : Fin vals.card ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
    have hmem : sd.lam i ∈ vals := (e i).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    let u : EuclideanSpace ℝ (Fin N) := hA.eigenvectorBasis j
    refine ⟨u, ?_, hA.eigenvectorBasis.orthonormal.1 j⟩
    set U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary.1
    have hUL : Uᵀ * U = 1 := by
      have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
    have hu_col : u.ofLp = U *ᵥ Pi.single j (1 : ℝ) := by
      ext r
      change (hA.eigenvectorBasis j).ofLp r = (U *ᵥ Pi.single j (1 : ℝ)) r
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul, mul_one]
      exact (Matrix.IsHermitian.eigenvectorUnitary_apply hA r j).symm
    ext r
    change ((U * Matrix.diagonal (fun k : Fin N => if hA.eigenvalues k = sd.lam i then (1 : ℝ) else 0) * Uᵀ) *ᵥ u.ofLp) r = u.ofLp r
    have hdiag : (Matrix.diagonal (fun k : Fin N => if hA.eigenvalues k = sd.lam i then (1 : ℝ) else 0)) *ᵥ
        Pi.single j (1 : ℝ) = Pi.single j (1 : ℝ) := by
      ext k
      rw [Matrix.mulVec_diagonal]
      by_cases hk : k = j
      · subst hk; simp [hj]
      · simp [Pi.single_eq_of_ne hk]
    rw [hu_col, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hUL, Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag]
  choose u₀ hu₀_eig hu₀_norm using hex
  exact ⟨u₀, hu₀_eig, hu₀_norm⟩

/-- **Real `SheetSpace N` Endpoint Inverse-Moment Inequality** for `sheetJacobiTail`:
for `h_coup = tailSingleSheet m (∑ i, ξ i • u₀ i)` and any tail vector `z_2` (`head = 0`),
`⟪h_coup, z_2⟫_ℝ² ≤ (C_eff / α) * ⟪z_2, (α • 1 - σ • sheetJacobiTail ... α) z_2⟫_ℝ`
with `C_eff = ∑ i, (ξ i)² * C_μ i`, dropping all nonnegative `(m_i - 1)` spectator quadratic terms! -/
theorem sheetJacobiTail_endpoint_inverse_moment {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ C_μ : Fin sd.s → ℝ) (hC_nn : ∀ i, 0 ≤ C_μ i)
    {α σ : ℝ} (hα_pos : 0 < α) (hσ : σ ^ 2 = 1)
    (hmom : ∀ i : Fin sd.s,
      Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
      ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i)
    (z_2 : SheetSpace N) (hz_2 : (sheetEmbed m N).adjoint z_2 = 0) :
    let h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
    let J_tail : SheetSpace N →L[ℝ] SheetSpace N := sheetJacobiTail m sd μ hsupp α
    let C_eff : ℝ := ∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i
    ⟪h_coup, z_2⟫_ℝ ^ 2 ≤
      (C_eff / α) * ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ := by
  intro h_coup J_tail C_eff
  set w : SheetSpace N := (tailEmbed m N).adjoint z_2
  have hz_eq : z_2 = tailEmbed m N w := sheet_eq_tailEmbed_of_head_zero hz_2
  set a : Fin sd.s → RealSeq := fun i => vecInnerSeq (u₀ i) w
  set b : Fin (specCard sd u₀) → RealSeq := fun q => vecInnerSeq (specVec sd u₀ q) w
  have hinner_hc : ⟪h_coup, z_2⟫_ℝ =
      ∑ i : Fin sd.s, ξ i * ⟪constOneLpℝ (μ i), jacobiEquivℝ (μ i) (hsupp i) (a i)⟫_ℝ := by
    dsimp only [h_coup]
    rw [tailSingleSheet_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    congr 1
    have h0 : ⟪u₀ i, z_2 m⟫_ℝ = a i 0 := by
      rw [vecInnerSeq_apply]; dsimp only [w]; rw [tailEmbed_adjoint_apply, Nat.add_zero]
    have hsingle : a i 0 = ⟪lp.single 2 0 (1 : ℝ), a i⟫_ℝ := by
      rw [lp.inner_eq_tsum, tsum_eq_single 0]
      · simp [lp.single_apply, RCLike.inner_apply]
      · intro n hn; simp [lp.single_apply, hn]
    rw [h0, hsingle, ← (jacobiEquivℝ (μ i) (hsupp i)).inner_map_map, jacobiEquivℝ_single_zero]
  set S_op : SheetSpace N →L[ℝ] SheetSpace N :=
    ∑ i : Fin sd.s, (tensorSeqOp (jacobiOpℝ (μ i) (hsupp i))).comp (sheetMap (sd.proj i))
  set qA : Fin sd.s → ℝ := fun i =>
    ⟪jacobiEquivℝ (μ i) (hsupp i) (a i),
      ((1 : Lp ℝ 2 (μ i) →L[ℝ] Lp ℝ 2 (μ i)) - σ • mulCoordCLMℝ (μ i) (hsupp i))
        (jacobiEquivℝ (μ i) (hsupp i) (a i))⟫_ℝ
  set qB : Fin (specCard sd u₀) → ℝ := fun q =>
    ⟪jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q),
      ((1 : Lp ℝ 2 (μ (specChan sd u₀ q)) →L[ℝ] Lp ℝ 2 (μ (specChan sd u₀ q))) -
        σ • mulCoordCLMℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)))
        (jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q))⟫_ℝ
  have hquad_eq : ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ =
      α * ((∑ i : Fin sd.s, qA i) + (∑ q : Fin (specCard sd u₀), qB q)) := by
    have h1 : ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ =
        α * (⟪w, w⟫_ℝ - σ * ⟪w, S_op w⟫_ℝ) := by
      change ⟪z_2, α • z_2 - σ • J_tail z_2⟫_ℝ = _
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      have hww : ⟪z_2, z_2⟫_ℝ = ⟪w, w⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hz_eq, tailEmbed_norm]
      have hJw : ⟪z_2, J_tail z_2⟫_ℝ = α * ⟪w, S_op w⟫_ℝ := by
        dsimp only [J_tail, sheetJacobiTail, S_op, w]
        simp only [smul_apply, sum_apply,
          ContinuousLinearMap.comp_apply, inner_smul_right, inner_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left (tailEmbed m N)]
      rw [hww, hJw]; ring
    rw [h1]
    congr 1
    have hparseval_ww : ⟪w, w⟫_ℝ =
        (∑ i : Fin sd.s, ⟪a i, a i⟫_ℝ) + (∑ q : Fin (specCard sd u₀), ⟪b q, b q⟫_ℝ) := by
      rw [lp.inner_eq_tsum]
      have hpt : ∀ n : ℕ, ⟪w n, w n⟫_ℝ =
          (∑ i : Fin sd.s, ⟪a i n, a i n⟫_ℝ) +
          (∑ q : Fin (specCard sd u₀), ⟪b q n, b q n⟫_ℝ) := fun n => by
        rw [euclid_parseval_real sd hu₀_eig hu₀_norm (w n) (w n)]
        simp only [a, b, vecInnerSeq_apply, RCLike.inner_apply, conj_trivial]
      simp_rw [hpt]
      have hs1 : Summable (fun n : ℕ => ∑ i : Fin sd.s, ⟪a i n, a i n⟫_ℝ) :=
        summable_sum fun i _ => lp.summable_inner (𝕜 := ℝ) (a i) (a i)
      have hs2 : Summable (fun n : ℕ => ∑ q : Fin (specCard sd u₀), ⟪b q n, b q n⟫_ℝ) :=
        summable_sum fun q _ => lp.summable_inner (𝕜 := ℝ) (b q) (b q)
      rw [Summable.tsum_add hs1 hs2,
        Summable.tsum_finsetSum (fun i _ => lp.summable_inner (𝕜 := ℝ) (a i) (a i)),
        Summable.tsum_finsetSum (fun q _ => lp.summable_inner (𝕜 := ℝ) (b q) (b q))]
      have hL : ∑ i : Fin sd.s, ∑' n : ℕ, ⟪a i n, a i n⟫_ℝ = ∑ i : Fin sd.s, ⟪a i, a i⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => (lp.inner_eq_tsum (a i) (a i)).symm
      have hR : ∑ q : Fin (specCard sd u₀), ∑' n : ℕ, ⟪b q n, b q n⟫_ℝ =
          ∑ q : Fin (specCard sd u₀), ⟪b q, b q⟫_ℝ :=
        Finset.sum_congr rfl fun q _ => (lp.inner_eq_tsum (b q) (b q)).symm
      rw [hL, hR]
    have hS_u : ∀ i : Fin sd.s, vecInnerSeq (u₀ i) (S_op w) = jacobiOpℝ (μ i) (hsupp i) (a i) := by
      intro i
      dsimp only [S_op]
      have hsum_v : ∀ (s : Finset (Fin sd.s)) (f : Fin sd.s → SheetSpace N),
          vecInnerSeq (u₀ i) (∑ j ∈ s, f j) = ∑ j ∈ s, vecInnerSeq (u₀ i) (f j) := by
        intro s f
        refine lp.ext (funext fun n => ?_)
        have hlp_s : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → RealSeq),
            (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => simp
          | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        have hlp_sh : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → SheetSpace N),
            (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => simp
          | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rw [hlp_s, vecInnerSeq_apply, hlp_sh, inner_sum]
        refine Finset.sum_congr rfl fun j _ => (vecInnerSeq_apply (u₀ i) (f j) n).symm
      simp only [sum_apply, ContinuousLinearMap.comp_apply]
      rw [hsum_v, Finset.sum_eq_single i]
      · rw [vecInnerSeq_tensorSeqOp]
        congr 1
        refine lp.ext (funext fun n => ?_)
        rw [vecInnerSeq_apply, vecInnerSeq_apply, sheetMap_apply,
          ← ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint, sd.hproj_symm i, hu₀_eig i]
      · intro j _ hji
        rw [vecInnerSeq_tensorSeqOp]
        have h0 : vecInnerSeq (u₀ i) (sheetMap (sd.proj j) w) = 0 := by
          refine lp.ext (funext fun n => ?_)
          rw [vecInnerSeq_apply, sheetMap_apply, ← hu₀_eig i,
            ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint, sd.hproj_symm i,
            ← ContinuousLinearMap.comp_apply, matCLM_comp, sd.hproj_orth i j hji.symm,
            matCLM_zero, zero_apply, inner_zero_right]; rfl
        rw [h0, map_zero]
      · simp
    have hS_v : ∀ q : Fin (specCard sd u₀),
        vecInnerSeq (specVec sd u₀ q) (S_op w) =
          jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q) := by
      intro q
      dsimp only [S_op]
      have hsum_v : ∀ (s : Finset (Fin sd.s)) (f : Fin sd.s → SheetSpace N),
          vecInnerSeq (specVec sd u₀ q) (∑ j ∈ s, f j) = ∑ j ∈ s, vecInnerSeq (specVec sd u₀ q) (f j) := by
        intro s f
        refine lp.ext (funext fun n => ?_)
        have hlp_s : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → RealSeq),
            (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => simp
          | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        have hlp_sh : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → SheetSpace N),
            (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => simp
          | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rw [hlp_s, vecInnerSeq_apply, hlp_sh, inner_sum]
        refine Finset.sum_congr rfl fun j _ => (vecInnerSeq_apply (specVec sd u₀ q) (f j) n).symm
      simp only [sum_apply, ContinuousLinearMap.comp_apply]
      rw [hsum_v, Finset.sum_eq_single (specChan sd u₀ q)]
      · rw [vecInnerSeq_tensorSeqOp]
        congr 1
        refine lp.ext (funext fun n => ?_)
        rw [vecInnerSeq_apply, vecInnerSeq_apply, sheetMap_apply,
          ← ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint, sd.hproj_symm,
          specVec_proj sd u₀ q]
      · intro j _ hjq
        rw [vecInnerSeq_tensorSeqOp]
        have h0 : vecInnerSeq (specVec sd u₀ q) (sheetMap (sd.proj j) w) = 0 := by
          refine lp.ext (funext fun n => ?_)
          rw [vecInnerSeq_apply, sheetMap_apply, ← ContinuousLinearMap.adjoint_inner_left,
            matCLM_adjoint, sd.hproj_symm j, specVec_proj_other sd u₀ q hjq, inner_zero_left]; rfl
        rw [h0, map_zero]
      · simp
    have hparseval_wS : ⟪w, S_op w⟫_ℝ =
        (∑ i : Fin sd.s, ⟪a i, jacobiOpℝ (μ i) (hsupp i) (a i)⟫_ℝ) +
        (∑ q : Fin (specCard sd u₀),
          ⟪b q, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q)⟫_ℝ) := by
      rw [lp.inner_eq_tsum]
      have hpt : ∀ n : ℕ, ⟪w n, S_op w n⟫_ℝ =
          (∑ i : Fin sd.s, ⟪a i n, jacobiOpℝ (μ i) (hsupp i) (a i) n⟫_ℝ) +
          (∑ q : Fin (specCard sd u₀),
            ⟪b q n, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q) n⟫_ℝ) := fun n => by
        rw [euclid_parseval_real sd hu₀_eig hu₀_norm (w n) (S_op w n)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← vecInnerSeq_apply, ← vecInnerSeq_apply, hS_u i]
          dsimp only [a]
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [← vecInnerSeq_apply, ← vecInnerSeq_apply, hS_v q]
          dsimp only [b]
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [hpt]
      have hs1 : Summable (fun n : ℕ => ∑ i : Fin sd.s, ⟪a i n, jacobiOpℝ (μ i) (hsupp i) (a i) n⟫_ℝ) :=
        summable_sum fun i _ => lp.summable_inner (𝕜 := ℝ) (a i) (jacobiOpℝ (μ i) (hsupp i) (a i))
      have hs2 : Summable (fun n : ℕ => ∑ q : Fin (specCard sd u₀),
          ⟪b q n, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q) n⟫_ℝ) :=
        summable_sum fun q _ => lp.summable_inner (𝕜 := ℝ) (b q)
          (jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q))
      rw [Summable.tsum_add hs1 hs2,
        Summable.tsum_finsetSum (fun i _ => lp.summable_inner (𝕜 := ℝ) (a i) _),
        Summable.tsum_finsetSum (fun q _ => lp.summable_inner (𝕜 := ℝ) (b q) _)]
      have hL : ∑ i : Fin sd.s, ∑' n : ℕ, ⟪a i n, jacobiOpℝ (μ i) (hsupp i) (a i) n⟫_ℝ =
          ∑ i : Fin sd.s, ⟪a i, jacobiOpℝ (μ i) (hsupp i) (a i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => (lp.inner_eq_tsum (a i) _).symm
      have hR : ∑ q : Fin (specCard sd u₀), ∑' n : ℕ,
          ⟪b q n, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q) n⟫_ℝ =
          ∑ q : Fin (specCard sd u₀),
            ⟪b q, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q)⟫_ℝ :=
        Finset.sum_congr rfl fun q _ => (lp.inner_eq_tsum (b q) _).symm
      rw [hL, hR]
    rw [hparseval_ww, hparseval_wS, mul_add, Finset.mul_sum, Finset.mul_sum]
    have halg : ∀ (x₁ x₂ y₁ y₂ : ℝ), (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := fun _ _ _ _ => by ring
    rw [halg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hL : ∑ i : Fin sd.s, (⟪a i, a i⟫_ℝ - σ * ⟪a i, jacobiOpℝ (μ i) (hsupp i) (a i)⟫_ℝ) =
        ∑ i : Fin sd.s, qA i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [qA]
      change _ = ⟪jacobiEquivℝ (μ i) (hsupp i) (a i),
        jacobiEquivℝ (μ i) (hsupp i) (a i) - σ • mulCoordCLMℝ (μ i) (hsupp i) (jacobiEquivℝ (μ i) (hsupp i) (a i))⟫_ℝ
      rw [inner_sub_right, inner_smul_right, ← jacobiEquivℝ_jacobiOpℝ,
        (jacobiEquivℝ (μ i) (hsupp i)).inner_map_map, (jacobiEquivℝ (μ i) (hsupp i)).inner_map_map]
    have hR : ∑ q : Fin (specCard sd u₀),
        (⟪b q, b q⟫_ℝ - σ * ⟪b q, jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q)⟫_ℝ) =
        ∑ q : Fin (specCard sd u₀), qB q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [qB]
      change _ = ⟪jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q),
        jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q) -
          σ • mulCoordCLMℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
            (jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) (b q))⟫_ℝ
      rw [inner_sub_right, inner_smul_right, ← jacobiEquivℝ_jacobiOpℝ,
        (jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).inner_map_map,
        (jacobiEquivℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).inner_map_map]
    rw [hL, hR]
  have hqA_nn : ∀ i : Fin sd.s, 0 ≤ qA i := fun i =>
    mulCoordCLMℝ_quad_nonneg (μ i) (hsupp i) hσ _
  have hsp_nn : 0 ≤ ∑ q : Fin (specCard sd u₀), qB q :=
    Finset.sum_nonneg fun q _ => mulCoordCLMℝ_quad_nonneg (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) hσ _
  have hchannel_bound : ∀ i : Fin sd.s,
      |ξ i * ⟪constOneLpℝ (μ i), jacobiEquivℝ (μ i) (hsupp i) (a i)⟫_ℝ| ≤
        Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (qA i) := by
    intro i
    have hi := mulCoordCLMℝ_endpoint_inverse_moment (μ i) (hsupp i) hσ (hC_nn i)
      (hmom i).1 (hmom i).2 (jacobiEquivℝ (μ i) (hsupp i) (a i))
    have hsq : |ξ i * ⟪constOneLpℝ (μ i), jacobiEquivℝ (μ i) (hsupp i) (a i)⟫_ℝ| ^ 2 ≤
        (Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (qA i)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hC_nn i)),
        Real.sq_sqrt (hqA_nn i)]
      calc (ξ i) ^ 2 * ⟪constOneLpℝ (μ i), jacobiEquivℝ (μ i) (hsupp i) (a i)⟫_ℝ ^ 2
          ≤ (ξ i) ^ 2 * (C_μ i * qA i) := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
        _ = (ξ i) ^ 2 * C_μ i * qA i := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcs_sum : ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ C_eff * (∑ i : Fin sd.s, qA i) := by
    have h1 : |⟪h_coup, z_2⟫_ℝ| ≤ ∑ i : Fin sd.s, Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (qA i) := by
      rw [hinner_hc]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hchannel_bound i)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin sd.s => Real.sqrt ((ξ i) ^ 2 * C_μ i))
      (fun i : Fin sd.s => Real.sqrt (qA i))
    have hsq1 : ∑ i : Fin sd.s, (Real.sqrt ((ξ i) ^ 2 * C_μ i)) ^ 2 = C_eff :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hC_nn i))
    have hsq2 : ∑ i : Fin sd.s, (Real.sqrt (qA i)) ^ 2 = ∑ i : Fin sd.s, qA i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hqA_nn i)
    rw [hsq1, hsq2] at h2
    calc ⟪h_coup, z_2⟫_ℝ ^ 2 = |⟪h_coup, z_2⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin sd.s, Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (qA i)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ C_eff * ∑ i : Fin sd.s, qA i := h2
  have hC_eff_nn : 0 ≤ C_eff := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hC_nn i)
  rw [hquad_eq, show (C_eff / α) * (α * ((∑ i : Fin sd.s, qA i) + ∑ q : Fin (specCard sd u₀), qB q)) =
      C_eff * ((∑ i : Fin sd.s, qA i) + ∑ q : Fin (specCard sd u₀), qB q) by field_simp [hα_pos.ne']]
  exact hcs_sum.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsp_nn) hC_eff_nn)

end SheetJacobiTail

section SheetComplexificationAndTransfer

/-- Complexification of `SheetSpace N`: `ℓ²(ℕ) ⊗ ℂ^N`. -/
abbrev SheetSpaceℂ (N : ℕ) := lp (fun _ : ℕ => EuclideanSpace ℂ (Fin N)) 2

lemma sheetℂ_norm_sq_eq_tsum {N : ℕ} (z : SheetSpaceℂ N) :
    ‖z‖ ^ 2 = ∑' b : ℕ, ‖z b‖ ^ 2 := by
  have h : ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [h, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) z z
  have hre : (∑' b : ℕ, ⟪z b, z b⟫_ℂ).re = ∑' b : ℕ, (⟪z b, z b⟫_ℂ).re :=
    Complex.reCLM.map_tsum hs
  rw [hre]
  congr 1; funext b
  rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

lemma sheetℂ_summable_norm_sq {N : ℕ} (z : SheetSpaceℂ N) :
    Summable (fun b : ℕ => ‖z b‖ ^ 2) := by
  have h := (lp.summable_inner (𝕜 := ℂ) z z).norm
  refine h.congr fun b => ?_
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

lemma reSheet_memℓp {N : ℕ} (z : SheetSpaceℂ N) :
    Memℓp (fun b : ℕ => WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).re)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (sheetℂ_summable_norm_sq z)
  rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, norm_sq_complexVec_eq,
    dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin N) _ => sq_nonneg ((z b).ofLp j).im]

def reSheetVal {N : ℕ} (z : SheetSpaceℂ N) : SheetSpace N :=
  ⟨fun b => WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).re), reSheet_memℓp z⟩

def reSheet {N : ℕ} : SheetSpaceℂ N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := reSheetVal
      map_add' := fun x y => lp.ext (funext fun b => by
        ext j; change (((x + y) b).ofLp j).re = ((x b).ofLp j).re + ((y b).ofLp j).re
        rw [lp.coeFn_add, Pi.add_apply]; simp [Complex.add_re])
      map_smul' := fun c x => lp.ext (funext fun b => by
        ext j; change (((c • x) b).ofLp j).re = c * ((x b).ofLp j).re
        rw [lp.coeFn_smul, Pi.smul_apply]; simp [Complex.real_smul]) }
    1
    (fun z => by
      change ‖reSheetVal z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      have hsq : ‖reSheetVal z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheetℂ_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun b => ?_) (sheet_summable_norm_sq _) (sheetℂ_summable_norm_sq z)
        change ‖WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).re)‖ ^ 2 ≤ ‖z b‖ ^ 2
        rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, norm_sq_complexVec_eq,
          dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin N) _ => sq_nonneg ((z b).ofLp j).im]
      exact le_of_sq_le_sq hsq (norm_nonneg z))

lemma imSheet_memℓp {N : ℕ} (z : SheetSpaceℂ N) :
    Memℓp (fun b : ℕ => WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).im)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (sheetℂ_summable_norm_sq z)
  rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, norm_sq_complexVec_eq,
    dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin N) _ => sq_nonneg ((z b).ofLp j).re]

def imSheetVal {N : ℕ} (z : SheetSpaceℂ N) : SheetSpace N :=
  ⟨fun b => WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).im), imSheet_memℓp z⟩

def imSheet {N : ℕ} : SheetSpaceℂ N →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := imSheetVal
      map_add' := fun x y => lp.ext (funext fun b => by
        ext j; change (((x + y) b).ofLp j).im = ((x b).ofLp j).im + ((y b).ofLp j).im
        rw [lp.coeFn_add, Pi.add_apply]; simp [Complex.add_im])
      map_smul' := fun c x => lp.ext (funext fun b => by
        ext j; change (((c • x) b).ofLp j).im = c * ((x b).ofLp j).im
        rw [lp.coeFn_smul, Pi.smul_apply]; simp [Complex.real_smul]) }
    1
    (fun z => by
      change ‖imSheetVal z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      have hsq : ‖imSheetVal z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sheet_norm_sq_eq_tsum, sheetℂ_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun b => ?_) (sheet_summable_norm_sq _) (sheetℂ_summable_norm_sq z)
        change ‖WithLp.toLp 2 (fun j : Fin N => ((z b).ofLp j).im)‖ ^ 2 ≤ ‖z b‖ ^ 2
        rw [norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq, norm_sq_complexVec_eq,
          dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin N) _ => sq_nonneg ((z b).ofLp j).re]
      exact le_of_sq_le_sq hsq (norm_nonneg z))

lemma toComplexSheet_memℓp {N : ℕ} (x : SheetSpace N) :
    Memℓp (fun b : ℕ => toComplexVec (x b).ofLp) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (sheet_summable_norm_sq x).congr fun b => ?_
  rw [norm_sq_eq_dotProduct, norm_sq_complexVec_eq]
  simp [toComplexVec_apply]

def toComplexSheetVal {N : ℕ} (x : SheetSpace N) : SheetSpaceℂ N :=
  ⟨fun b => toComplexVec (x b).ofLp, toComplexSheet_memℓp x⟩

def toComplexSheet {N : ℕ} : SheetSpace N →L[ℝ] SheetSpaceℂ N :=
  LinearMap.mkContinuous
    { toFun := toComplexSheetVal
      map_add' := fun x y => lp.ext (funext fun b => by
        ext j; change (((x + y) b).ofLp j : ℂ) = ((x b).ofLp j : ℂ) + ((y b).ofLp j : ℂ)
        rw [lp.coeFn_add, Pi.add_apply]; simp)
      map_smul' := fun c x => lp.ext (funext fun b => by
        ext j; change (((c • x) b).ofLp j : ℂ) = (c : ℂ) * ((x b).ofLp j : ℂ)
        rw [lp.coeFn_smul, Pi.smul_apply]; simp) }
    1
    (fun x => by
      change ‖toComplexSheetVal x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖toComplexSheetVal x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [sheetℂ_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum]
        congr 1; funext b
        change ‖toComplexVec (x b).ofLp‖ ^ 2 = ‖x b‖ ^ 2
        rw [norm_sq_complexVec_eq, norm_sq_eq_dotProduct]
        simp [toComplexVec_apply]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

@[simp] lemma reSheet_apply {N : ℕ} (z : SheetSpaceℂ N) (b : ℕ) (j : Fin N) :
    (reSheet z b).ofLp j = ((z b).ofLp j).re := rfl
@[simp] lemma imSheet_apply {N : ℕ} (z : SheetSpaceℂ N) (b : ℕ) (j : Fin N) :
    (imSheet z b).ofLp j = ((z b).ofLp j).im := rfl
@[simp] lemma toComplexSheet_apply {N : ℕ} (x : SheetSpace N) (b : ℕ) (j : Fin N) :
    (toComplexSheet x b).ofLp j = ((x b).ofLp j : ℂ) := rfl

lemma toComplexSheet_injective {N : ℕ} : Function.Injective (toComplexSheet (N := N)) := by
  intro x y hxy
  refine lp.ext (funext fun b => ?_)
  ext j
  have := congrArg (fun z : SheetSpaceℂ N => (z b).ofLp j) hxy
  simpa using Complex.ofReal_injective this

lemma sheetℂ_norm_sq_re_im {N : ℕ} (z : SheetSpaceℂ N) :
    ‖z‖ ^ 2 = ‖reSheet z‖ ^ 2 + ‖imSheet z‖ ^ 2 := by
  rw [sheetℂ_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum, sheet_norm_sq_eq_tsum,
    ← Summable.tsum_add (sheet_summable_norm_sq _) (sheet_summable_norm_sq _)]
  congr 1; funext b
  rw [norm_sq_complexVec_eq, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct]; rfl

lemma reSheet_toComplexSheet_add_I_im {N : ℕ} (x y : SheetSpace N) :
    reSheet (toComplexSheet x + Complex.I • toComplexSheet y) = x := by
  refine lp.ext (funext fun b => ?_)
  ext j
  simp [reSheet_apply, lp.coeFn_smul, toComplexSheet_apply]

lemma imSheet_toComplexSheet_add_I_im {N : ℕ} (x y : SheetSpace N) :
    imSheet (toComplexSheet x + Complex.I • toComplexSheet y) = y := by
  refine lp.ext (funext fun b => ?_)
  ext j
  simp [imSheet_apply, lp.coeFn_smul, toComplexSheet_apply]

lemma sheetℂ_eq_re_add_I_im {N : ℕ} (z : SheetSpaceℂ N) :
    z = toComplexSheet (reSheet z) + Complex.I • toComplexSheet (imSheet z) := by
  refine lp.ext (funext fun b => ?_)
  ext j
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, toComplexSheet_apply, reSheet_apply, imSheet_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

lemma toComplexSheet_inner {N : ℕ} (x y : SheetSpace N) :
    ⟪toComplexSheet x, toComplexSheet y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hof := Complex.ofRealCLM.map_tsum (lp.summable_inner (𝕜 := ℝ) x y)
  simp only [Complex.ofRealCLM_apply] at hof
  rw [hof]
  congr 1; funext b
  simp only [PiLp.inner_apply, RCLike.inner_apply, toComplexSheet_apply, Complex.conj_ofReal,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Complexification of a real bounded operator `T : SheetSpace N →L[ℝ] SheetSpace N`
to `SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N`. -/
def complexifySheetCLM {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) :
    SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N :=
  LinearMap.mkContinuous
    { toFun := fun z => toComplexSheet (T (reSheet z)) + Complex.I • toComplexSheet (T (imSheet z))
      map_add' := fun x y => by simp only [map_add, smul_add]; abel
      map_smul' := fun c z => by
        have hre : reSheet (c • z) = c.re • reSheet z - c.im • imSheet z := by
          refine lp.ext (funext fun b => ?_)
          ext j
          simp only [reSheet_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.sub_apply, Pi.smul_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, imSheet_apply]
          exact Complex.mul_re c ((z b).ofLp j)
        have him : imSheet (c • z) = c.re • imSheet z + c.im • reSheet z := by
          refine lp.ext (funext fun b => ?_)
          ext j
          simp only [imSheet_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, reSheet_apply]
          rw [Complex.mul_im]
        rw [hre, him]
        simp only [map_sub, map_add, map_smul, RingHom.id_apply]
        refine lp.ext (funext fun b => ?_)
        ext j
        simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          toComplexSheet_apply, Complex.real_smul, smul_eq_mul]
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          rw [mul_comm Complex.I]; exact (Complex.re_add_im c).symm
        conv_rhs => rw [hc]
        ring_nf; rw [Complex.I_sq]; ring }
    ‖T‖
    (fun z => by
      change ‖toComplexSheet (T (reSheet z)) + Complex.I • toComplexSheet (T (imSheet z))‖ ≤ ‖T‖ * ‖z‖
      have hsq : ‖toComplexSheet (T (reSheet z)) + Complex.I • toComplexSheet (T (imSheet z))‖ ^ 2 ≤
          (‖T‖ * ‖z‖) ^ 2 := by
        rw [sheetℂ_norm_sq_re_im, reSheet_toComplexSheet_add_I_im, imSheet_toComplexSheet_add_I_im,
          mul_pow, sheetℂ_norm_sq_re_im z, mul_add]
        have h1 : ‖T (reSheet z)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖reSheet z‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (reSheet z)) 2
          rwa [mul_pow] at this
        have h2 : ‖T (imSheet z)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖imSheet z‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (imSheet z)) 2
          rwa [mul_pow] at this
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg T) (norm_nonneg z)))

lemma complexifySheetCLM_apply {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (z : SheetSpaceℂ N) :
    complexifySheetCLM T z =
      toComplexSheet (T (reSheet z)) + Complex.I • toComplexSheet (T (imSheet z)) := rfl

lemma reSheet_complexifySheetCLM {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (z : SheetSpaceℂ N) :
    reSheet (complexifySheetCLM T z) = T (reSheet z) :=
  reSheet_toComplexSheet_add_I_im (T (reSheet z)) (T (imSheet z))

lemma imSheet_complexifySheetCLM {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (z : SheetSpaceℂ N) :
    imSheet (complexifySheetCLM T z) = T (imSheet z) :=
  imSheet_toComplexSheet_add_I_im (T (reSheet z)) (T (imSheet z))

lemma complexifySheetCLM_toComplexSheet {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (x : SheetSpace N) :
    complexifySheetCLM T (toComplexSheet x) = toComplexSheet (T x) := by
  rw [complexifySheetCLM_apply]
  have hre : reSheet (toComplexSheet x) = x := by
    have := reSheet_toComplexSheet_add_I_im x (0 : SheetSpace N)
    simpa using this
  have him : imSheet (toComplexSheet x) = 0 := by
    have := imSheet_toComplexSheet_add_I_im x (0 : SheetSpace N)
    simpa using this
  rw [hre, him, map_zero, map_zero, smul_zero, add_zero]

lemma complexifySheetCLM_one {N : ℕ} :
    complexifySheetCLM (1 : SheetSpace N →L[ℝ] SheetSpace N) = 1 := by
  ext1 z
  change toComplexSheet (reSheet z) + Complex.I • toComplexSheet (imSheet z) = z
  exact (sheetℂ_eq_re_add_I_im z).symm

lemma complexifySheetCLM_add {N : ℕ} (S T : SheetSpace N →L[ℝ] SheetSpace N) :
    complexifySheetCLM (S + T) = complexifySheetCLM S + complexifySheetCLM T := by
  ext1 z
  simp only [complexifySheetCLM_apply, add_apply, map_add, smul_add]; abel

lemma complexifySheetCLM_sub {N : ℕ} (S T : SheetSpace N →L[ℝ] SheetSpace N) :
    complexifySheetCLM (S - T) = complexifySheetCLM S - complexifySheetCLM T := by
  ext1 z
  simp only [complexifySheetCLM_apply, sub_apply, map_sub, smul_sub]; abel

lemma complexifySheetCLM_smul {N : ℕ} (r : ℝ) (T : SheetSpace N →L[ℝ] SheetSpace N) :
    complexifySheetCLM (r • T) = (r : ℂ) • complexifySheetCLM T := by
  ext1 z
  change toComplexSheet (r • T (reSheet z)) + Complex.I • toComplexSheet (r • T (imSheet z)) =
    (r : ℂ) • (toComplexSheet (T (reSheet z)) + Complex.I • toComplexSheet (T (imSheet z)))
  rw [map_smul, map_smul, smul_add, Complex.coe_smul, Complex.coe_smul, smul_comm Complex.I r]; rfl

lemma complexifySheetCLM_comp {N : ℕ} (S T : SheetSpace N →L[ℝ] SheetSpace N) :
    complexifySheetCLM (S.comp T) = (complexifySheetCLM S).comp (complexifySheetCLM T) := by
  ext1 z
  change toComplexSheet (S (T (reSheet z))) + Complex.I • toComplexSheet (S (T (imSheet z))) =
    toComplexSheet (S (reSheet (complexifySheetCLM T z))) +
      Complex.I • toComplexSheet (S (imSheet (complexifySheetCLM T z)))
  rw [reSheet_complexifySheetCLM, imSheet_complexifySheetCLM]

lemma complexifySheetCLM_pow {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (n : ℕ) :
    complexifySheetCLM (T ^ n) = (complexifySheetCLM T) ^ n := by
  induction n with
  | zero => exact complexifySheetCLM_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change complexifySheetCLM ((T ^ n).comp T) = ((complexifySheetCLM T) ^ n).comp (complexifySheetCLM T)
    rw [complexifySheetCLM_comp, ih]

lemma complexifySheetCLM_selfAdj {N : ℕ} {T : SheetSpace N →L[ℝ] SheetSpace N}
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (z w : SheetSpaceℂ N) :
    ⟪complexifySheetCLM T z, w⟫_ℂ = ⟪z, complexifySheetCLM T w⟫_ℂ := by
  conv_lhs => rw [sheetℂ_eq_re_add_I_im w]
  conv_rhs => rw [sheetℂ_eq_re_add_I_im z]
  rw [complexifySheetCLM_apply, complexifySheetCLM_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    toComplexSheet_inner, hT]

lemma complexifySheetCLM_aeval_realPoly {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N)
    (p : Polynomial ℝ) (φ : SheetSpace N) :
    Polynomial.aeval (complexifySheetCLM T) (p.map (algebraMap ℝ ℂ)) (toComplexSheet φ) =
      toComplexSheet (Polynomial.aeval T p φ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, add_apply, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    have hlhs : ((algebraMap ℂ (SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) ((algebraMap ℝ ℂ) c)) *
        (complexifySheetCLM T) ^ n) (toComplexSheet φ) =
        (c : ℂ) • complexifySheetCLM (T ^ n) (toComplexSheet φ) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, complexifySheetCLM_pow]
      rfl
    have hrhs : ((algebraMap ℝ (SheetSpace N →L[ℝ] SheetSpace N) c) * T ^ n) φ = c • (T ^ n) φ := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
    rw [hlhs, hrhs, complexifySheetCLM_toComplexSheet, map_smul, Complex.coe_smul]; rfl

/-- Exact spectrum equivalence between a real bounded operator `T` on `SheetSpace N` and its
complexification `complexifySheetCLM T` at every real point `r : ℝ`. -/
theorem spectrum_real_iff_complex {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N) (r : ℝ) :
    r ∈ spectrum ℝ T ↔ (r : ℂ) ∈ spectrum ℂ (complexifySheetCLM T) := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine not_iff_not.mpr ?_
  set S : SheetSpace N →L[ℝ] SheetSpace N := r • (1 : SheetSpace N →L[ℝ] SheetSpace N) - T
  have hSℂ : (r : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) - complexifySheetCLM T =
      complexifySheetCLM S := by
    dsimp only [S]
    rw [complexifySheetCLM_sub, complexifySheetCLM_smul, complexifySheetCLM_one]
  rw [hSℂ]
  constructor
  · rintro ⟨u, hu⟩
    have hL : (u.inv : SheetSpace N →L[ℝ] SheetSpace N).comp S = 1 := by
      rw [← hu]; exact u.inv_mul
    have hR : S.comp (u.inv : SheetSpace N →L[ℝ] SheetSpace N) = 1 := by
      rw [← hu]; exact u.mul_inv
    refine ⟨⟨complexifySheetCLM S, complexifySheetCLM u.inv, ?_, ?_⟩, rfl⟩
    · change (complexifySheetCLM S).comp (complexifySheetCLM u.inv) = 1
      rw [← complexifySheetCLM_comp, hR, complexifySheetCLM_one]
    · change (complexifySheetCLM u.inv).comp (complexifySheetCLM S) = 1
      rw [← complexifySheetCLM_comp, hL, complexifySheetCLM_one]
  · rintro ⟨u, hu⟩
    set Rℂ : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N := ↑u⁻¹
    have hLR : ∀ z, complexifySheetCLM S (Rℂ z) = z := fun z => by
      have h : (↑u * (↑u⁻¹ : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) z =
          (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) z := by rw [u.mul_inv]
      rwa [hu] at h
    have hRL : ∀ z, Rℂ (complexifySheetCLM S z) = z := fun z => by
      have h : ((↑u⁻¹ : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) * ↑u) z =
          (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) z := by rw [u.inv_mul]
      rwa [hu] at h
    let Rℝ : SheetSpace N →L[ℝ] SheetSpace N :=
      reSheet.comp ((Rℂ.restrictScalars ℝ).comp toComplexSheet)
    refine ⟨⟨S, Rℝ, ?_, ?_⟩, rfl⟩
    · ext1 x
      change S (reSheet (Rℂ (toComplexSheet x))) = x
      rw [← reSheet_complexifySheetCLM S (Rℂ (toComplexSheet x)), hLR]
      simpa using reSheet_toComplexSheet_add_I_im x (0 : SheetSpace N)
    · ext1 x
      change reSheet (Rℂ (toComplexSheet (S x))) = x
      rw [← complexifySheetCLM_toComplexSheet S x, hRL]
      simpa using reSheet_toComplexSheet_add_I_im x (0 : SheetSpace N)

/-- Exact essential-spectrum equivalence between a real bounded self-adjoint operator `T` on
`SheetSpace N` and its complexification `complexifySheetCLM T` (both Fredholm and Weyl). -/
theorem essSpec_complexify_eq {N : ℕ} (T : SheetSpace N →L[ℝ] SheetSpace N)
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) :
    fredholmEssSpec (complexifySheetCLM T) = fredholmEssSpec T ∧
    weylEssSpec (complexifySheetCLM T) = weylEssSpec T := by
  have hfred : fredholmEssSpec (complexifySheetCLM T) = fredholmEssSpec T := by
    ext lam
    set S : SheetSpace N →L[ℝ] SheetSpace N := T - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)
    set Sℂ : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N :=
      complexifySheetCLM T - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)
    have hSℂ_eq : Sℂ = complexifySheetCLM S := by
      dsimp only [Sℂ, S]
      rw [complexifySheetCLM_sub, complexifySheetCLM_smul, complexifySheetCLM_one]
    -- Real-linear homeomorphism `SheetSpaceℂ N ≃L[ℝ] SheetSpace N × SheetSpace N`
    let eSh : SheetSpaceℂ N ≃L[ℝ] SheetSpace N × SheetSpace N :=
      { toFun := fun z => (reSheet z, imSheet z)
        invFun := fun p => toComplexSheet p.1 + Complex.I • toComplexSheet p.2
        map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun c x => Prod.ext (map_smul _ _ _) (map_smul _ _ _)
        left_inv := fun z => (sheetℂ_eq_re_add_I_im z).symm
        right_inv := fun p => Prod.ext (reSheet_toComplexSheet_add_I_im p.1 p.2)
          (imSheet_toComplexSheet_add_I_im p.1 p.2)
        continuous_toFun := reSheet.continuous.prodMk imSheet.continuous
        continuous_invFun := (toComplexSheet.continuous.comp continuous_fst).add
          ((toComplexSheet.continuous.comp continuous_snd).const_smul Complex.I) }
    -- Kernel identification `ker Sℂ ≃ₗ[ℝ] ker S × ker S`
    let eKer : LinearMap.ker Sℂ.toLinearMap ≃ₗ[ℝ]
        LinearMap.ker S.toLinearMap × LinearMap.ker S.toLinearMap :=
      { toFun := fun z =>
          (⟨reSheet z.1, by
              rw [LinearMap.mem_ker]
              change S (reSheet z.1) = 0
              have hz0 : Sℂ z.1 = 0 := z.2
              rw [← reSheet_complexifySheetCLM, ← hSℂ_eq, hz0, map_zero]⟩,
           ⟨imSheet z.1, by
              rw [LinearMap.mem_ker]
              change S (imSheet z.1) = 0
              have hz0 : Sℂ z.1 = 0 := z.2
              rw [← imSheet_complexifySheetCLM, ← hSℂ_eq, hz0, map_zero]⟩)
        invFun := fun p =>
          ⟨toComplexSheet p.1.1 + Complex.I • toComplexSheet p.2.1, by
            rw [LinearMap.mem_ker]
            change Sℂ (toComplexSheet p.1.1 + Complex.I • toComplexSheet p.2.1) = 0
            rw [hSℂ_eq, complexifySheetCLM_apply, reSheet_toComplexSheet_add_I_im,
              imSheet_toComplexSheet_add_I_im,
              show S p.1.1 = 0 from p.1.2, show S p.2.1 = 0 from p.2.2]
            simp⟩
        map_add' := fun _ _ => Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ => Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))
        left_inv := fun z => Subtype.ext (sheetℂ_eq_re_add_I_im z.1).symm
        right_inv := fun p => Prod.ext (Subtype.ext (reSheet_toComplexSheet_add_I_im p.1.1 p.2.1))
          (Subtype.ext (imSheet_toComplexSheet_add_I_im p.1.1 p.2.1)) }
    have hker_iff : Module.Finite ℂ (LinearMap.ker Sℂ.toLinearMap) ↔
        Module.Finite ℝ (LinearMap.ker S.toLinearMap) := by
      constructor
      · intro hℂ
        have hℝ : Module.Finite ℝ (LinearMap.ker Sℂ.toLinearMap) := Module.Finite.trans ℂ _
        have hprod : Module.Finite ℝ (LinearMap.ker S.toLinearMap × LinearMap.ker S.toLinearMap) :=
          Module.Finite.equiv eKer
        exact Module.Finite.of_surjective
          (LinearMap.fst ℝ (LinearMap.ker S.toLinearMap) (LinearMap.ker S.toLinearMap))
          Prod.fst_surjective
      · intro hℝ
        have hprod : Module.Finite ℝ (LinearMap.ker S.toLinearMap × LinearMap.ker S.toLinearMap) :=
          inferInstance
        have hkerℝ : Module.Finite ℝ (LinearMap.ker Sℂ.toLinearMap) := Module.Finite.equiv eKer.symm
        exact Module.Finite.of_restrictScalars_finite ℝ ℂ (LinearMap.ker Sℂ.toLinearMap)
    have hrange_set : (LinearMap.range Sℂ.toLinearMap : Set (SheetSpaceℂ N)) =
        eSh.toHomeomorph ⁻¹' ((LinearMap.range S.toLinearMap : Set (SheetSpace N)) ×ˢ
          (LinearMap.range S.toLinearMap : Set (SheetSpace N))) := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_prod, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_toHomeomorph]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨⟨reSheet w, by
            change S (reSheet w) = reSheet (Sℂ w)
            rw [hSℂ_eq, reSheet_complexifySheetCLM]⟩,
               ⟨imSheet w, by
            change S (imSheet w) = imSheet (Sℂ w)
            rw [hSℂ_eq, imSheet_complexifySheetCLM]⟩⟩
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        refine ⟨toComplexSheet x + Complex.I • toComplexSheet y, ?_⟩
        rw [hSℂ_eq, complexifySheetCLM_apply, reSheet_toComplexSheet_add_I_im,
          imSheet_toComplexSheet_add_I_im, hx, hy]
        exact (sheetℂ_eq_re_add_I_im z).symm
    have hrange_iff : IsClosed (LinearMap.range Sℂ.toLinearMap : Set (SheetSpaceℂ N)) ↔
        IsClosed (LinearMap.range S.toLinearMap : Set (SheetSpace N)) := by
      rw [hrange_set, eSh.toHomeomorph.isClosed_preimage]
      constructor
      · intro h
        have h1 : (LinearMap.range S.toLinearMap : Set (SheetSpace N)) =
            (fun x : SheetSpace N => (x, (0 : SheetSpace N))) ⁻¹'
              ((LinearMap.range S.toLinearMap : Set (SheetSpace N)) ×ˢ
                (LinearMap.range S.toLinearMap : Set (SheetSpace N))) := by
          ext x; simp [zero_mem]
        rw [h1]
        exact h.preimage (continuous_id.prodMk continuous_const)
      · intro h
        exact h.prod h
    simp only [fredholmEssSpec, Set.mem_ofPred_eq]
    change ¬ (Module.Finite ℂ (LinearMap.ker Sℂ.toLinearMap) ∧
        IsClosed (LinearMap.range Sℂ.toLinearMap : Set (SheetSpaceℂ N))) ↔
      ¬ (Module.Finite ℝ (LinearMap.ker S.toLinearMap) ∧
        IsClosed (LinearMap.range S.toLinearMap : Set (SheetSpace N)))
    rw [hker_iff, hrange_iff]
  have hweyl : weylEssSpec (complexifySheetCLM T) = weylEssSpec T := by
    rw [weylEssSpec_eq_fredholmEssSpec (complexifySheetCLM T) (complexifySheetCLM_selfAdj hT),
      weylEssSpec_eq_fredholmEssSpec T hT]
    exact hfred
  exact ⟨hfred, hweyl⟩

/-- Complexified active and spectator unit eigenvectors in `ℂ^N`. -/
def u₀ℂ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (i : Fin sd.s) : EuclideanSpace ℂ (Fin N) :=
  toComplexVec (u₀ i).ofLp

def specVecℂ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q : Fin (specCard sd u₀)) :
    EuclideanSpace ℂ (Fin N) :=
  toComplexVec (specVec sd u₀ q).ofLp

lemma inner_toComplexVec_toComplexVec {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪toComplexVec x.ofLp, toComplexVec y.ofLp⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]

lemma inner_u₀ℂ_u₀ℂ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (i j : Fin sd.s) :
    ⟪u₀ℂ sd u₀ i, u₀ℂ sd u₀ j⟫_ℂ = if i = j then 1 else 0 := by
  rw [u₀ℂ, u₀ℂ, inner_toComplexVec_toComplexVec, inner_u₀_u₀ sd hu₀_eig hu₀_norm]
  split_ifs <;> simp

lemma inner_u₀ℂ_specVecℂ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (i : Fin sd.s) (q : Fin (specCard sd u₀)) :
    ⟪u₀ℂ sd u₀ i, specVecℂ sd u₀ q⟫_ℂ = 0 := by
  rw [u₀ℂ, specVecℂ, inner_toComplexVec_toComplexVec, inner_u₀_specVec sd hu₀_eig, Complex.ofReal_zero]

lemma inner_specVecℂ_specVecℂ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (q₁ q₂ : Fin (specCard sd u₀)) :
    ⟪specVecℂ sd u₀ q₁, specVecℂ sd u₀ q₂⟫_ℂ = if q₁ = q₂ then 1 else 0 := by
  rw [specVecℂ, specVecℂ, inner_toComplexVec_toComplexVec, inner_specVec_specVec sd u₀]
  split_ifs <;> simp

lemma euclidℂ_decomp_full {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (x : EuclideanSpace ℂ (Fin N)) :
    x = (∑ i : Fin sd.s, ⟪u₀ℂ sd u₀ i, x⟫_ℂ • u₀ℂ sd u₀ i) +
        (∑ q : Fin (specCard sd u₀), ⟪specVecℂ sd u₀ q, x⟫_ℂ • specVecℂ sd u₀ q) := by
  set xR : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j => (x.ofLp j).re)
  set xI : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j => (x.ofLp j).im)
  have hx : x = toComplexVec xR.ofLp + Complex.I • toComplexVec xI.ofLp := by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, toComplexVec_apply, smul_eq_mul, xR, xI]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hdecR := euclid_decomp_full sd hu₀_eig hu₀_norm xR
  have hdecI := euclid_decomp_full sd hu₀_eig hu₀_norm xI
  have hlift : ∀ v : EuclideanSpace ℝ (Fin N),
      toComplexVec v.ofLp =
        (∑ i : Fin sd.s, (⟪u₀ i, v⟫_ℝ : ℂ) • u₀ℂ sd u₀ i) +
        (∑ q : Fin (specCard sd u₀), (⟪specVec sd u₀ q, v⟫_ℝ : ℂ) • specVecℂ sd u₀ q) := by
    intro v
    have hdv := euclid_decomp_full sd hu₀_eig hu₀_norm v
    ext j
    have hdvj := congrArg (fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp j : ℂ)) hdv
    simpa [toComplexVec_apply, u₀ℂ, specVecℂ, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul] using hdvj
  conv_lhs => rw [hx, hlift xR, hlift xI]
  have hinner_u : ∀ i : Fin sd.s,
      ⟪u₀ℂ sd u₀ i, x⟫_ℂ = (⟪u₀ i, xR⟫_ℝ : ℂ) + Complex.I * (⟪u₀ i, xI⟫_ℝ : ℂ) := fun i => by
    conv_lhs => rw [hx]
    rw [inner_add_right, inner_smul_right, u₀ℂ, inner_toComplexVec_toComplexVec,
      inner_toComplexVec_toComplexVec]
  have hinner_v : ∀ q : Fin (specCard sd u₀),
      ⟪specVecℂ sd u₀ q, x⟫_ℂ =
        (⟪specVec sd u₀ q, xR⟫_ℝ : ℂ) + Complex.I * (⟪specVec sd u₀ q, xI⟫_ℝ : ℂ) := fun q => by
    conv_lhs => rw [hx]
    rw [inner_add_right, inner_smul_right, specVecℂ, inner_toComplexVec_toComplexVec,
      inner_toComplexVec_toComplexVec]
  simp_rw [hinner_u, hinner_v, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
  abel

lemma euclidℂ_parseval_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (x : EuclideanSpace ℂ (Fin N)) :
    ‖x‖ ^ 2 = (∑ i : Fin sd.s, ‖⟪u₀ℂ sd u₀ i, x⟫_ℂ‖ ^ 2) +
        (∑ q : Fin (specCard sd u₀), ‖⟪specVecℂ sd u₀ q, x⟫_ℂ‖ ^ 2) := by
  have hre : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [hre]
  conv_lhs => rw [euclidℂ_decomp_full sd hu₀_eig hu₀_norm x]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪∑ i : Fin sd.s, ⟪u₀ℂ sd u₀ i, x⟫_ℂ • u₀ℂ sd u₀ i,
      ∑ j : Fin sd.s, ⟪u₀ℂ sd u₀ j, x⟫_ℂ • u₀ℂ sd u₀ j⟫_ℂ =
      ∑ i : Fin sd.s, ((‖⟪u₀ℂ sd u₀ i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]
      simp only [↓reduceIte, mul_one, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
      push_cast; rfl
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]
      simp [hji.symm]
    · simp
  have h2 : ⟪∑ i : Fin sd.s, ⟪u₀ℂ sd u₀ i, x⟫_ℂ • u₀ℂ sd u₀ i,
      ∑ q : Fin (specCard sd u₀), ⟪specVecℂ sd u₀ q, x⟫_ℂ • specVecℂ sd u₀ q⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_u₀ℂ_specVecℂ sd hu₀_eig]; simp
  have h3 : ⟪∑ q : Fin (specCard sd u₀), ⟪specVecℂ sd u₀ q, x⟫_ℂ • specVecℂ sd u₀ q,
      ∑ i : Fin sd.s, ⟪u₀ℂ sd u₀ i, x⟫_ℂ • u₀ℂ sd u₀ i⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h2, map_zero]
  have h4 : ⟪∑ q₁ : Fin (specCard sd u₀), ⟪specVecℂ sd u₀ q₁, x⟫_ℂ • specVecℂ sd u₀ q₁,
      ∑ q₂ : Fin (specCard sd u₀), ⟪specVecℂ sd u₀ q₂, x⟫_ℂ • specVecℂ sd u₀ q₂⟫_ℂ =
      ∑ q : Fin (specCard sd u₀), ((‖⟪specVecℂ sd u₀ q, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [inner_sum, Finset.sum_eq_single q₁]
    · rw [inner_smul_left, inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]
      simp only [↓reduceIte, mul_one, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
      push_cast; rfl
    · intro q₂ _ hq
      rw [inner_smul_left, inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]
      simp [hq.symm]
    · simp
  rw [h1, h2, h3, h4, add_zero, zero_add, Complex.add_re, Complex.re_sum, Complex.re_sum]
  rfl

/-- Uncoupled spectator Hilbert space `⊕_{q} L²(ℝ, dμ_{chan(q)}; ℂ)` of dimension
`∑_i (m_i - 1)` channels. -/
abbrev SpectatorSpace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) :=
  PiLp 2 (fun q : Fin (specCard sd u₀) => Lp ℂ 2 (μ (specChan sd u₀ q)))

instance spectatorSpace_complete_inst {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) :
    CompleteSpace (SpectatorSpace sd μ u₀) :=
  completeSpace_of_cle
    (PiLp.continuousLinearEquiv 2 ℂ (fun q : Fin (specCard sd u₀) => Lp ℂ 2 (μ (specChan sd u₀ q)))).symm

instance channelProdSpectator_complete_inst {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) :
    CompleteSpace (WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀)) :=
  completeSpace_of_cle
    (WithLp.prodContinuousLinearEquiv 2 ℂ (ChannelSpace m N μ) (SpectatorSpace sd μ u₀)).symm

/-- Tail inner-product sequence `n ↦ ⟪u, z (m + n)⟫_ℂ` in `ℓ²(ℕ; ℂ)`. -/
lemma tailInnerSeqℂ_memℓp (m : ℕ) {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) (z : SheetSpaceℂ N) :
    Memℓp (fun n : ℕ => ⟪u, z (m + n)⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable (fun n : ℕ => ‖u‖ ^ 2 * ‖z (m + n)‖ ^ 2) :=
    (((summable_nat_add_iff m).mpr (sheetℂ_summable_norm_sq z)).congr
      fun n => by rw [Nat.add_comm]).mul_left (‖u‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hs
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u (z (m + n))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rwa [mul_pow] at hsq

def tailInnerSeqℂ (m : ℕ) {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) (z : SheetSpaceℂ N) : ComplexSeq :=
  ⟨fun n => ⟪u, z (m + n)⟫_ℂ, tailInnerSeqℂ_memℓp m u z⟩

@[simp] lemma tailInnerSeqℂ_apply (m : ℕ) {N : ℕ} (u : EuclideanSpace ℂ (Fin N))
    (z : SheetSpaceℂ N) (n : ℕ) :
    tailInnerSeqℂ m u z n = ⟪u, z (m + n)⟫_ℂ := rfl

lemma tailInnerSeqℂ_add (m : ℕ) {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) (x y : SheetSpaceℂ N) :
    tailInnerSeqℂ m u (x + y) = tailInnerSeqℂ m u x + tailInnerSeqℂ m u y :=
  lp.ext (funext fun n => by simp [tailInnerSeqℂ_apply, inner_add_right])

lemma tailInnerSeqℂ_smul (m : ℕ) {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) (c : ℂ) (x : SheetSpaceℂ N) :
    tailInnerSeqℂ m u (c • x) = c • tailInnerSeqℂ m u x :=
  lp.ext (funext fun n => by simp [tailInnerSeqℂ_apply, lp.coeFn_smul, inner_smul_right])

lemma sheetChannelInv_memℓp (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (y : WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀)) :
    Memℓp (fun b : ℕ =>
      if h : b < m then
        WithLp.toLp 2 (fun j : Fin N => (WithLp.ofLp (WithLp.ofLp y).1).1.ofLp (⟨b, h⟩, j))
      else
        (∑ i : Fin sd.s,
          ((jacobiEquivℂ (μ i) (hsupp i)).symm ((WithLp.ofLp (WithLp.ofLp y).1).2 i) (b - m)) •
            u₀ℂ sd u₀ i) +
        (∑ q : Fin (specCard sd u₀),
          ((jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm
            ((WithLp.ofLp y).2 q) (b - m)) •
            specVecℂ sd u₀ q)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff m]
  set a : Fin sd.s → ComplexSeq :=
    fun i => (jacobiEquivℂ (μ i) (hsupp i)).symm ((WithLp.ofLp (WithLp.ofLp y).1).2 i)
  set c : Fin (specCard sd u₀) → ComplexSeq :=
    fun q => (jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm ((WithLp.ofLp y).2 q)
  have hsum : Summable (fun n : ℕ =>
      (∑ i : Fin sd.s, ‖a i n‖ ^ 2) + (∑ q : Fin (specCard sd u₀), ‖c q n‖ ^ 2)) :=
    (summable_sum fun i _ => complexSeq_summable_norm_sq (a i)).add
      (summable_sum fun q _ => complexSeq_summable_norm_sq (c q))
  refine hsum.congr fun n => ?_
  have hnot : ¬ n + m < m := by omega
  have hsub : n + m - m = n := by omega
  simp only [hnot, ↓reduceDIte, hsub]
  set v : EuclideanSpace ℂ (Fin N) :=
    (∑ i : Fin sd.s, a i n • u₀ℂ sd u₀ i) + (∑ q : Fin (specCard sd u₀), c q n • specVecℂ sd u₀ q)
  rw [euclidℂ_parseval_norm_sq sd hu₀_eig hu₀_norm v]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ⟪u₀ℂ sd u₀ i, v⟫_ℂ = a i n := by
      dsimp only [v]
      rw [inner_add_right, inner_sum, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]
        simp only [↓reduceIte, mul_one]
        have h0 : ∑ q : Fin (specCard sd u₀), ⟪u₀ℂ sd u₀ i, c q n • specVecℂ sd u₀ q⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun q _ => by
            rw [inner_smul_right, inner_u₀ℂ_specVecℂ sd hu₀_eig, mul_zero]
        rw [h0, add_zero]
      · intro j _ hji
        rw [inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]; simp [hji.symm]
      · simp
    rw [hi]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq : ⟪specVecℂ sd u₀ q, v⟫_ℂ = c q n := by
      dsimp only [v]
      rw [inner_add_right, inner_sum, inner_sum]
      have h0 : ∑ i : Fin sd.s, ⟪specVecℂ sd u₀ q, a i n • u₀ℂ sd u₀ i⟫_ℂ = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [inner_smul_right, ← inner_conj_symm, inner_u₀ℂ_specVecℂ sd hu₀_eig, map_zero, mul_zero]
      rw [h0, zero_add, Finset.sum_eq_single q]
      · rw [inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]; simp
      · intro q' _ hqq
        rw [inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]; simp [hqq.symm]
      · simp
    rw [hq]

/-- **Exact Unitary Equivalence** `sheetChannelEquiv : SheetSpaceℂ N ≃ₗᵢ[ℂ] ChannelSpace m N μ ⊕ SpectatorSpace sd μ u₀`:
preserves the finite head `Fin m × Fin N` identically, maps each active tail direction `u₀ i` via
`jacobiEquivℂ (μ i)` into `ChannelSpace`, and maps the remaining `∑_i (m_i - 1)` orthogonal
eigenvector directions into `SpectatorSpace`. -/
def sheetChannelEquiv (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) :
    SheetSpaceℂ N ≃ₗᵢ[ℂ] WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀) :=
  let fwd : SheetSpaceℂ N → WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀) := fun z =>
    WithLp.toLp 2
      (WithLp.toLp 2
        (WithLp.toLp 2 (fun p : Fin m × Fin N => (z p.1.1).ofLp p.2),
         WithLp.toLp 2 (fun i : Fin sd.s =>
           jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z))),
       WithLp.toLp 2 (fun q : Fin (specCard sd u₀) =>
         jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
           (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)))
  let inv : WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀) → SheetSpaceℂ N := fun y =>
    ⟨fun b =>
      if h : b < m then
        WithLp.toLp 2 (fun j : Fin N => (WithLp.ofLp (WithLp.ofLp y).1).1.ofLp (⟨b, h⟩, j))
      else
        (∑ i : Fin sd.s,
          ((jacobiEquivℂ (μ i) (hsupp i)).symm ((WithLp.ofLp (WithLp.ofLp y).1).2 i) (b - m)) •
            u₀ℂ sd u₀ i) +
        (∑ q : Fin (specCard sd u₀),
          ((jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm
            ((WithLp.ofLp y).2 q) (b - m)) •
            specVecℂ sd u₀ q),
      sheetChannelInv_memℓp m sd μ hsupp u₀ hu₀_eig hu₀_norm y⟩
  have hfwd_norm : ∀ z : SheetSpaceℂ N, ‖fwd z‖ = ‖z‖ := by
    intro z
    have hsq : ‖fwd z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        sheetℂ_norm_sq_eq_tsum z, ← (sheetℂ_summable_norm_sq z).sum_add_tsum_nat_add m]
      have hhead : ∑ p : Fin m × Fin N, ‖(z p.1.1).ofLp p.2‖ ^ 2 =
          ∑ b ∈ Finset.range m, ‖z b‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbm : b < m := Finset.mem_range.mp hb
        simp only [hbm, ↓reduceDIte, PiLp.norm_sq_eq_of_L2]
      have htail : (∑ i : Fin sd.s, ‖jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z)‖ ^ 2) +
          (∑ q : Fin (specCard sd u₀),
            ‖jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)‖ ^ 2) =
          ∑' n : ℕ, ‖z (n + m)‖ ^ 2 := by
        have h1 : ∀ i : Fin sd.s,
            ‖jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z)‖ ^ 2 =
              ∑' n : ℕ, ‖⟪u₀ℂ sd u₀ i, z (n + m)⟫_ℂ‖ ^ 2 := fun i => by
          rw [LinearIsometryEquiv.norm_map, complexSeq_norm_sq_eq_tsum]
          congr 1; funext n; simp [tailInnerSeqℂ_apply, Nat.add_comm]
        have h2 : ∀ q : Fin (specCard sd u₀),
            ‖jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)‖ ^ 2 =
              ∑' n : ℕ, ‖⟪specVecℂ sd u₀ q, z (n + m)⟫_ℂ‖ ^ 2 := fun q => by
          rw [LinearIsometryEquiv.norm_map, complexSeq_norm_sq_eq_tsum]
          congr 1; funext n; simp [tailInnerSeqℂ_apply, Nat.add_comm]
        simp_rw [h1, h2]
        have hs1 : ∀ i : Fin sd.s, Summable (fun n : ℕ => ‖⟪u₀ℂ sd u₀ i, z (n + m)⟫_ℂ‖ ^ 2) := fun i =>
          (complexSeq_summable_norm_sq (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z)).congr
            fun n => by simp [tailInnerSeqℂ_apply, Nat.add_comm]
        have hs2 : ∀ q : Fin (specCard sd u₀), Summable (fun n : ℕ => ‖⟪specVecℂ sd u₀ q, z (n + m)⟫_ℂ‖ ^ 2) := fun q =>
          (complexSeq_summable_norm_sq (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)).congr
            fun n => by simp [tailInnerSeqℂ_apply, Nat.add_comm]
        rw [← Summable.tsum_finsetSum (fun i _ => hs1 i),
          ← Summable.tsum_finsetSum (fun q _ => hs2 q),
          ← Summable.tsum_add (summable_sum fun i _ => hs1 i) (summable_sum fun q _ => hs2 q)]
        congr 1; funext n
        exact (euclidℂ_parseval_norm_sq sd hu₀_eig hu₀_norm (z (n + m))).symm
      dsimp only [fwd]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hleft : ∀ z : SheetSpaceℂ N, inv (fwd z) = z := by
    intro z
    refine lp.ext (funext fun b => ?_)
    change (if h : b < m then
        WithLp.toLp 2 (fun j : Fin N => (z b).ofLp j)
      else
        (∑ i : Fin sd.s,
          ((jacobiEquivℂ (μ i) (hsupp i)).symm
            (jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z)) (b - m)) •
            u₀ℂ sd u₀ i) +
        (∑ q : Fin (specCard sd u₀),
          ((jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm
            (jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)) (b - m)) •
            specVecℂ sd u₀ q)) = z b
    split_ifs with hbm
    · ext j; rfl
    · simp only [LinearIsometryEquiv.symm_apply_apply, tailInnerSeqℂ_apply,
        Nat.add_sub_of_le (Nat.le_of_not_lt hbm)]
      exact (euclidℂ_decomp_full sd hu₀_eig hu₀_norm (z b)).symm
  have hright : ∀ y : WithLp 2 (ChannelSpace m N μ × SpectatorSpace sd μ u₀), fwd (inv y) = y := by
    intro y
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · ext ⟨b, j⟩
        change ((inv y) b.1).ofLp j = (WithLp.ofLp (WithLp.ofLp y).1).1.ofLp (b, j)
        simp [inv, b.isLt]
      · apply WithLp.ofLp_injective 2; funext i
        change jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (inv y)) =
          (WithLp.ofLp (WithLp.ofLp y).1).2 i
        have hseq : tailInnerSeqℂ m (u₀ℂ sd u₀ i) (inv y) =
            (jacobiEquivℂ (μ i) (hsupp i)).symm ((WithLp.ofLp (WithLp.ofLp y).1).2 i) := by
          refine lp.ext (funext fun n => ?_)
          rw [tailInnerSeqℂ_apply]
          have hnot : ¬ m + n < m := by omega
          have hsub : m + n - m = n := by omega
          change ⟪u₀ℂ sd u₀ i, (if h : m + n < m then _ else _)⟫_ℂ = _
          simp only [hnot, ↓reduceDIte, hsub, inner_add_right, inner_sum]
          rw [Finset.sum_eq_single i]
          · rw [inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]
            simp only [↓reduceIte, mul_one]
            have h0 : ∑ q : Fin (specCard sd u₀),
                ⟪u₀ℂ sd u₀ i, ((jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm
                  ((WithLp.ofLp y).2 q) n) • specVecℂ sd u₀ q⟫_ℂ = 0 :=
              Finset.sum_eq_zero fun q _ => by
                rw [inner_smul_right, inner_u₀ℂ_specVecℂ sd hu₀_eig, mul_zero]
            rw [h0, add_zero]
          · intro j _ hji
            rw [inner_smul_right, inner_u₀ℂ_u₀ℂ sd hu₀_eig hu₀_norm]; simp [hji.symm]
          · simp
        rw [hseq, LinearIsometryEquiv.apply_symm_apply]
    · apply WithLp.ofLp_injective 2; funext q
      change jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
          (tailInnerSeqℂ m (specVecℂ sd u₀ q) (inv y)) = (WithLp.ofLp y).2 q
      have hseq : tailInnerSeqℂ m (specVecℂ sd u₀ q) (inv y) =
          (jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))).symm ((WithLp.ofLp y).2 q) := by
        refine lp.ext (funext fun n => ?_)
        rw [tailInnerSeqℂ_apply]
        have hnot : ¬ m + n < m := by omega
        have hsub : m + n - m = n := by omega
        change ⟪specVecℂ sd u₀ q, (if h : m + n < m then _ else _)⟫_ℂ = _
        simp only [hnot, ↓reduceDIte, hsub, inner_add_right, inner_sum]
        have h0 : ∑ i : Fin sd.s,
            ⟪specVecℂ sd u₀ q, ((jacobiEquivℂ (μ i) (hsupp i)).symm
              ((WithLp.ofLp (WithLp.ofLp y).1).2 i) n) • u₀ℂ sd u₀ i⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [inner_smul_right, ← inner_conj_symm, inner_u₀ℂ_specVecℂ sd hu₀_eig, map_zero, mul_zero]
        rw [h0, zero_add, Finset.sum_eq_single q]
        · rw [inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]; simp
        · intro q' _ hqq
          rw [inner_smul_right, inner_specVecℂ_specVecℂ sd u₀]; simp [hqq.symm]
        · simp
      rw [hseq, LinearIsometryEquiv.apply_symm_apply]
  LinearIsometryEquiv.ofBounds
    { toFun := fwd
      invFun := inv
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · apply WithLp.ofLp_injective 2
          refine Prod.ext ?_ ?_
          · ext ⟨b, j⟩; rfl
          · apply WithLp.ofLp_injective 2; funext i
            change jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (x + y)) =
              jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) x) +
              jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) y)
            rw [tailInnerSeqℂ_add, map_add]
        · apply WithLp.ofLp_injective 2; funext q
          change jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) (x + y)) =
            jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) x) +
            jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) y)
          rw [tailInnerSeqℂ_add, map_add]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · apply WithLp.ofLp_injective 2
          refine Prod.ext ?_ ?_
          · ext ⟨b, j⟩; rfl
          · apply WithLp.ofLp_injective 2; funext i
            change jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (c • x)) =
              c • jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) x)
            rw [tailInnerSeqℂ_smul, map_smul]
        · apply WithLp.ofLp_injective 2; funext q
          change jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) (c • x)) =
            c • jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
              (tailInnerSeqℂ m (specVecℂ sd u₀ q) x)
          rw [tailInnerSeqℂ_smul, map_smul]
      left_inv := hleft
      right_inv := hright }
    (fun z => (hfwd_norm z).le)
    (fun y => by
      have h := hfwd_norm (inv y)
      rw [hright y] at h
      exact h.symm.le)

lemma sheetChannelEquiv_toComplexSheet_head (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (x : Fin m × Fin N → ℝ) :
    sheetChannelEquiv m sd μ hsupp u₀ hu₀_eig hu₀_norm
      (toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x))) =
      WithLp.toLp 2 (channelFinEmbed m N μ x, (0 : SpectatorSpace sd μ u₀)) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext ⟨b, j⟩
      change ((sheetEmbed m N (WithLp.toLp 2 x) b.1).ofLp j : ℂ) = (x (b, j) : ℂ)
      simp [sheetEmbed_apply, b.isLt]
    · apply WithLp.ofLp_injective 2; funext i
      change jacobiEquivℂ (μ i) (hsupp i)
        (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x)))) = 0
      have h0 : tailInnerSeqℂ m (u₀ℂ sd u₀ i) (toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x))) = 0 := by
        refine lp.ext (funext fun n => ?_)
        rw [tailInnerSeqℂ_apply]
        have hv0 : toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x)) (m + n) = 0 := by
          ext j; simp [toComplexSheet_apply, sheetEmbed_apply, Nat.not_lt.mpr (Nat.le_add_right m n)]
        rw [hv0, inner_zero_right]; rfl
      rw [h0, map_zero]
  · apply WithLp.ofLp_injective 2; funext q
    change jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
      (tailInnerSeqℂ m (specVecℂ sd u₀ q) (toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x)))) = 0
    have h0 : tailInnerSeqℂ m (specVecℂ sd u₀ q) (toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x))) = 0 := by
      refine lp.ext (funext fun n => ?_)
      rw [tailInnerSeqℂ_apply]
      have hv0 : toComplexSheet (sheetEmbed m N (WithLp.toLp 2 x)) (m + n) = 0 := by
        ext j; simp [toComplexSheet_apply, sheetEmbed_apply, Nat.not_lt.mpr (Nat.le_add_right m n)]
      rw [hv0, inner_zero_right]; rfl
    rw [h0, map_zero]

lemma sheetChannelEquiv_toComplexSheet_coupling (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1) (ξ : Fin sd.s → ℝ) :
    sheetChannelEquiv m sd μ hsupp u₀ hu₀_eig hu₀_norm
      (toComplexSheet (tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i))) =
      WithLp.toLp 2 (channelCouplingVec m N μ ξ, (0 : SpectatorSpace sd μ u₀)) := by
  set h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext ⟨b, j⟩
      change ((h_coup b.1).ofLp j : ℂ) = 0
      dsimp only [h_coup]
      rw [tailSingleSheet_apply]
      simp [Nat.ne_of_lt b.isLt]
    · apply WithLp.ofLp_injective 2; funext i
      change jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (toComplexSheet h_coup)) =
        (ξ i : ℂ) • constOneLp (μ i)
      have hseq : tailInnerSeqℂ m (u₀ℂ sd u₀ i) (toComplexSheet h_coup) =
          (ξ i : ℂ) • lp.single 2 0 (1 : ℂ) := by
        refine lp.ext (funext fun n => ?_)
        rw [tailInnerSeqℂ_apply]
        by_cases hn : n = 0
        · subst hn
          have hvec : toComplexSheet h_coup (m + 0) =
              toComplexVec (∑ j : Fin sd.s, ξ j • u₀ j).ofLp := by
            ext k; dsimp only [h_coup]; simp [toComplexSheet_apply, tailSingleSheet_apply, toComplexVec_apply]
          rw [hvec, u₀ℂ, inner_toComplexVec_toComplexVec, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right, inner_u₀_u₀ sd hu₀_eig hu₀_norm]
            simp only [↓reduceIte, mul_one]
            change (ξ i : ℂ) = (ξ i : ℂ) * (lp.single 2 0 (1 : ℂ) : ComplexSeq) 0
            simp [lp.single_apply]
          · intro j _ hji
            rw [inner_smul_right, inner_u₀_u₀ sd hu₀_eig hu₀_norm]; simp [hji.symm]
          · simp
        · have hv0 : toComplexSheet h_coup (m + n) = 0 := by
            ext k; dsimp only [h_coup]
            simp [toComplexSheet_apply, tailSingleSheet_apply, hn]
          rw [hv0, inner_zero_right]
          change (0 : ℂ) = (ξ i : ℂ) * (lp.single 2 0 (1 : ℂ) : ComplexSeq) n
          simp [lp.single_apply, hn]
      rw [hseq, map_smul, jacobiEquivℂ_single_zero]
  · apply WithLp.ofLp_injective 2; funext q
    change jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
      (tailInnerSeqℂ m (specVecℂ sd u₀ q) (toComplexSheet h_coup)) = 0
    have h0 : tailInnerSeqℂ m (specVecℂ sd u₀ q) (toComplexSheet h_coup) = 0 := by
      refine lp.ext (funext fun n => ?_)
      rw [tailInnerSeqℂ_apply]
      by_cases hn : n = 0
      · subst hn
        have hvec : toComplexSheet h_coup (m + 0) =
            toComplexVec (∑ j : Fin sd.s, ξ j • u₀ j).ofLp := by
          ext k; dsimp only [h_coup]; simp [toComplexSheet_apply, tailSingleSheet_apply, toComplexVec_apply]
        rw [hvec, specVecℂ, inner_toComplexVec_toComplexVec, inner_sum]
        have hsum0 : ∑ j : Fin sd.s, ⟪specVec sd u₀ q, ξ j • u₀ j⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [inner_smul_right, real_inner_comm, inner_u₀_specVec sd hu₀_eig, mul_zero]
        rw [hsum0, Complex.ofReal_zero]; rfl
      · have hv0 : toComplexSheet h_coup (m + n) = 0 := by
          ext k; dsimp only [h_coup]
          simp [toComplexSheet_apply, tailSingleSheet_apply, hn]
        rw [hv0, inner_zero_right]; rfl
    rw [h0, map_zero]

/-- Uncoupled spectator multiplication operator `⊕_q (λ_{chan(q)} + α_tail M_t)`. -/
def spectatorTailOp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (α_tail : ℝ) :
    SpectatorSpace sd μ u₀ →L[ℂ] SpectatorSpace sd μ u₀ :=
  piDiagCLM fun q : Fin (specCard sd u₀) =>
    mulAffineCLM (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
      (sd.lam (specChan sd u₀ q)) α_tail

lemma spectatorTailOp_selfAdj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)) (α_tail : ℝ) :
    ∀ x y : SpectatorSpace sd μ u₀,
      ⟪spectatorTailOp sd μ hsupp u₀ α_tail x, y⟫_ℂ =
        ⟪x, spectatorTailOp sd μ hsupp u₀ α_tail y⟫_ℂ :=
  piDiagCLM_selfAdj fun q =>
    mulAffineCLM_selfAdj (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
      (sd.lam (specChan sd u₀ q)) α_tail

/-- Helper: `tailInnerSeqℂ` of `complexifySheetCLM (sheetJacobiTail ...)` along any eigenvector `u`
of `sd.proj i₀` equals `(α_tail : ℂ) • complexifySeqCLM (jacobiOpℝ (μ i₀) (hsupp i₀)) (tailInnerSeqℂ m uℂ z)`. -/
lemma tailInnerSeqℂ_complexify_sheetJacobiTail (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NoAtoms (μ i)] (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ)
    (i₀ : Fin sd.s) (u : EuclideanSpace ℝ (Fin N)) (hu_eig : matCLM (sd.proj i₀) u = u)
    (z : SheetSpaceℂ N) :
    tailInnerSeqℂ m (toComplexVec u.ofLp)
        (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z) =
      (α_tail : ℂ) • complexifySeqCLM (jacobiOpℝ (μ i₀) (hsupp i₀))
        (tailInnerSeqℂ m (toComplexVec u.ofLp) z) := by
  -- Prove separately on real and imaginary parts using `vecInnerSeq_tensorSeqOp`!
  have hreal : ∀ x : SheetSpace N,
      vecInnerSeq u ((tailEmbed m N).adjoint (sheetJacobiTail m sd μ hsupp α_tail x)) =
        α_tail • jacobiOpℝ (μ i₀) (hsupp i₀) (vecInnerSeq u ((tailEmbed m N).adjoint x)) := by
    intro x
    set w := (tailEmbed m N).adjoint x
    have hval : (tailEmbed m N).adjoint (sheetJacobiTail m sd μ hsupp α_tail x) =
        α_tail • ∑ i : Fin sd.s,
          tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) (sheetMap (sd.proj i) w) := by
      dsimp only [sheetJacobiTail, w]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg (fun f => f (tensorSeqOp (jacobiOpℝ (μ i) (hsupp i)) (sheetMap (sd.proj i) ((tailEmbed m N).adjoint x))))
        (tailEmbed_isometry m N)
      simpa using h
    rw [hval]
    have hlin : ∀ (c : ℝ) (y : SheetSpace N), vecInnerSeq u (c • y) = c • vecInnerSeq u y := fun c y =>
      lp.ext (funext fun n => by simp [vecInnerSeq_apply, lp.coeFn_smul, inner_smul_right])
    have hsum : ∀ (s : Finset (Fin sd.s)) (f : Fin sd.s → SheetSpace N),
        vecInnerSeq u (∑ j ∈ s, f j) = ∑ j ∈ s, vecInnerSeq u (f j) := by
      intro s f
      refine lp.ext (funext fun n => ?_)
      have hlp_s : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → RealSeq),
          (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
        intro t g
        induction t using Finset.cons_induction with
        | empty => simp
        | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
      have hlp_sh : ∀ (t : Finset (Fin sd.s)) (g : Fin sd.s → SheetSpace N),
          (∑ j ∈ t, g j) n = ∑ j ∈ t, g j n := by
        intro t g
        induction t using Finset.cons_induction with
        | empty => simp
        | cons c t hc ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
      rw [hlp_s, vecInnerSeq_apply, hlp_sh, inner_sum]
      refine Finset.sum_congr rfl fun j _ => (vecInnerSeq_apply u (f j) n).symm
    rw [hlin, hsum]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · rw [vecInnerSeq_tensorSeqOp]
      congr 1
      refine lp.ext (funext fun n => ?_)
      rw [vecInnerSeq_apply, vecInnerSeq_apply, sheetMap_apply,
        ← ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint, sd.hproj_symm i₀, hu_eig]
    · intro j _ hji
      rw [vecInnerSeq_tensorSeqOp]
      have h0 : vecInnerSeq u (sheetMap (sd.proj j) w) = 0 := by
        refine lp.ext (funext fun n => ?_)
        rw [vecInnerSeq_apply, sheetMap_apply, ← hu_eig,
          ← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint, sd.hproj_symm i₀,
          ← ContinuousLinearMap.comp_apply, matCLM_comp, sd.hproj_orth i₀ j hji.symm,
          matCLM_zero, zero_apply, inner_zero_right]; rfl
      rw [h0, map_zero]
    · simp
  have hre_seq : reSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z) =
      vecInnerSeq u ((tailEmbed m N).adjoint (reSheet z)) := by
    refine lp.ext (funext fun n => ?_)
    rw [reSeq_apply, tailInnerSeqℂ_apply, vecInnerSeq_apply, tailEmbed_adjoint_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      conj_trivial, reSheet_apply, mul_zero]
  have him_seq : imSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z) =
      vecInnerSeq u ((tailEmbed m N).adjoint (imSheet z)) := by
    refine lp.ext (funext fun n => ?_)
    rw [imSeq_apply, tailInnerSeqℂ_apply, vecInnerSeq_apply, tailEmbed_adjoint_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_add,
      conj_trivial, imSheet_apply, mul_zero]
  refine lp.ext (funext fun n => ?_)
  have hL_re : (tailInnerSeqℂ m (toComplexVec u.ofLp)
      (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z) n).re =
      (α_tail : ℝ) * jacobiOpℝ (μ i₀) (hsupp i₀) (vecInnerSeq u ((tailEmbed m N).adjoint (reSheet z))) n := by
    have := congrArg (fun a : RealSeq => a n) (hreal (reSheet z))
    rw [← reSheet_complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z] at this
    simpa [reSeq_apply, tailInnerSeqℂ_apply, vecInnerSeq_apply, tailEmbed_adjoint_apply,
      PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      conj_trivial, reSheet_apply, mul_zero] using this
  have hL_im : (tailInnerSeqℂ m (toComplexVec u.ofLp)
      (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z) n).im =
      (α_tail : ℝ) * jacobiOpℝ (μ i₀) (hsupp i₀) (vecInnerSeq u ((tailEmbed m N).adjoint (imSheet z))) n := by
    have := congrArg (fun a : RealSeq => a n) (hreal (imSheet z))
    rw [← imSheet_complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z] at this
    simpa [imSeq_apply, tailInnerSeqℂ_apply, vecInnerSeq_apply, tailEmbed_adjoint_apply,
      PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      conj_trivial, imSheet_apply, mul_zero] using this
  apply Complex.ext
  · rw [hL_re]
    change _ = ((α_tail : ℂ) * ((jacobiOpℝ (μ i₀) (hsupp i₀) (reSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z)) n : ℂ) +
      Complex.I * (jacobiOpℝ (μ i₀) (hsupp i₀) (imSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z)) n : ℂ))).re
    rw [hre_seq, him_seq]
    simp
  · rw [hL_im]
    change _ = ((α_tail : ℂ) * ((jacobiOpℝ (μ i₀) (hsupp i₀) (reSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z)) n : ℂ) +
      Complex.I * (jacobiOpℝ (μ i₀) (hsupp i₀) (imSeq (tailInnerSeqℂ m (toComplexVec u.ofLp) z)) n : ℂ))).im
    rw [hre_seq, him_seq]
    simp

/-- **Exact Operator Intertwining Theorem (`sheetChannelEquiv_intertwine`)**:
The unitary equivalence `sheetChannelEquiv` conjugates the complexified real sheet operator
`A_sh = A₀ + sheetPadOp Δ_fin + sheetJacobiTail m sd μ hsupp α_tail + ω (h_coup χ* + χ h_coup*)`
EXACTLY to the direct sum `prodDiagCLM (channelCoupledOp ...) (spectatorTailOp ...)`, preserving
the finite head, coupling, active channels, and all `∑_i (m_i - 1)` spectator channels. -/
theorem sheetChannelEquiv_intertwine (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ)
    (z : SheetSpaceℂ N) :
    let h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let A_sh : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetMap A + (sheetPadOp Δ_fin + sheetJacobiTail m sd μ hsupp α_tail +
        ω • (rankOne h_coup χ + rankOne χ h_coup))
    let A_ch := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω
    let U := sheetChannelEquiv m sd μ hsupp u₀ hu₀_eig hu₀_norm
    U (complexifySheetCLM A_sh z) =
      prodDiagCLM A_ch (spectatorTailOp sd μ hsupp u₀ α_tail) (U z) := by
  intro h_coup χ A_sh A_ch U
  -- Decompose `complexifySheetCLM A_sh` into its 4 additive parts
  have hsplit : complexifySheetCLM A_sh =
      complexifySheetCLM (sheetMap A) + complexifySheetCLM (sheetPadOp Δ_fin) +
      complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) +
      (ω : ℂ) • (rankOneK (𝕜 := ℂ) (toComplexSheet h_coup) (toComplexSheet χ) +
        rankOneK (𝕜 := ℂ) (toComplexSheet χ) (toComplexSheet h_coup)) := by
    have hrk : ∀ u v : SheetSpace N,
        complexifySheetCLM (rankOne u v) = rankOneK (𝕜 := ℂ) (toComplexSheet u) (toComplexSheet v) := by
      intro u v; ext1 w
      rw [complexifySheetCLM_apply, rankOne_apply, rankOne_apply, rankOneK_apply]
      have hinner : ⟪toComplexSheet v, w⟫_ℂ =
          (⟪v, reSheet w⟫_ℝ : ℂ) + Complex.I * (⟪v, imSheet w⟫_ℝ : ℂ) := by
        conv_lhs => rw [sheetℂ_eq_re_add_I_im w]
        rw [inner_add_right, inner_smul_right, toComplexSheet_inner, toComplexSheet_inner]
      have h1 : (⟪v, reSheet w⟫_ℝ : ℂ) • toComplexSheet u = ⟪v, reSheet w⟫_ℝ • toComplexSheet u :=
        Complex.coe_smul _ _
      have h2 : (Complex.I * (⟪v, imSheet w⟫_ℝ : ℂ)) • toComplexSheet u =
          Complex.I • (⟪v, imSheet w⟫_ℝ • toComplexSheet u) := by
        rw [mul_smul]
        exact congrArg (Complex.I • ·) (Complex.coe_smul _ _)
      rw [hinner, add_smul, map_smul, map_smul, h1, h2]
    dsimp only [A_sh]
    rw [complexifySheetCLM_add, complexifySheetCLM_add, complexifySheetCLM_add,
      complexifySheetCLM_smul, complexifySheetCLM_add, hrk, hrk]
    abel
  -- Action of `complexifySheetCLM (sheetMap M)` sheetwise equals `matCLMℂ M`
  have hsheetMap_pt : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (b : ℕ),
      complexifySheetCLM (sheetMap M) z b = matCLMℂ M (z b) := by
    intro M b; ext j
    simp only [complexifySheetCLM_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, toComplexSheet_apply, sheetMap_apply, matCLM_apply,
      matCLMℂ_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, smul_eq_mul, reSheet_apply, imSheet_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : (z b).ofLp k = (((z b).ofLp k).re : ℂ) + Complex.I * (((z b).ofLp k).im : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm
    conv_rhs => rw [hz]
    ring
  -- Action of `complexifySheetCLM (sheetPadOp Δ_fin)` on sheets
  have hpad_lt : ∀ (b : Fin m) (j : Fin N),
      (complexifySheetCLM (sheetPadOp Δ_fin) z b.1).ofLp j =
        (matCLMℂ Δ_fin (WithLp.toLp 2 (fun p : Fin m × Fin N => (z p.1.1).ofLp p.2))).ofLp (b, j) := by
    intro b j
    simp only [complexifySheetCLM_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, toComplexSheet_apply, sheetPadOp_apply, sheetEmbed_apply,
      b.isLt, ↓reduceDIte, matCLM_apply, sheetEmbed_adjoint_apply, matCLMℂ_apply, Matrix.mulVec,
      dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      smul_eq_mul, reSheet_apply, imSheet_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hz : (z p.1.1).ofLp p.2 = (((z p.1.1).ofLp p.2).re : ℂ) + Complex.I * (((z p.1.1).ofLp p.2).im : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm
    conv_rhs => rw [hz]
    ring
  have hpad_ge : ∀ (b : ℕ), m ≤ b → complexifySheetCLM (sheetPadOp Δ_fin) z b = 0 := by
    intro b hb
    ext j
    simp only [complexifySheetCLM_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, toComplexSheet_apply, sheetPadOp_eq_zero_of_ge Δ_fin _ hb,
      PiLp.zero_apply, Complex.ofReal_zero, smul_zero, add_zero]
  have hjac_lt : ∀ (b : Fin m), complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z b.1 = 0 := by
    intro b
    have h0 : ∀ x : SheetSpace N, sheetJacobiTail m sd μ hsupp α_tail x b.1 = 0 := fun x => by
      have hadj : (sheetEmbed m N).adjoint (sheetJacobiTail m sd μ hsupp α_tail x) = 0 := by
        have := congrArg (fun f => f x) (sheetEmbed_adjoint_comp_sheetJacobiTail m sd μ hsupp α_tail)
        simpa using this
      ext j
      have hj : ((sheetEmbed m N).adjoint (sheetJacobiTail m sd μ hsupp α_tail x)).ofLp (b, j) = 0 := by
        rw [hadj]; rfl
      rw [sheetEmbed_adjoint_apply] at hj; exact hj
    ext j
    simp only [complexifySheetCLM_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, toComplexSheet_apply, h0, PiLp.zero_apply,
      Complex.ofReal_zero, smul_zero, add_zero]
  have hA_u : ∀ (i : Fin sd.s) (v : EuclideanSpace ℂ (Fin N)),
      ⟪u₀ℂ sd u₀ i, matCLMℂ A v⟫_ℂ = (sd.lam i : ℂ) * ⟪u₀ℂ sd u₀ i, v⟫_ℂ := by
    intro i v
    have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_real] using sd.isHermitian.eq
    rw [← matCLMℂ_selfAdj hAt]
    have hAu : matCLMℂ A (u₀ℂ sd u₀ i) = (sd.lam i : ℂ) • u₀ℂ sd u₀ i := by
      rw [u₀ℂ, matCLMℂ_apply_toComplexVec]
      have hreal : matCLM A (u₀ i) = sd.lam i • u₀ i := by
        conv_lhs => rw [sd.hA_eq]
        rw [matCLM_sum, sum_apply, Finset.sum_eq_single i]
        · rw [matCLM_smul, smul_apply, hu₀_eig i]
        · intro j _ hji
          rw [matCLM_smul, smul_apply, ← hu₀_eig i, ← ContinuousLinearMap.comp_apply,
            matCLM_comp, sd.hproj_orth j i hji, matCLM_zero, zero_apply, smul_zero]
        · simp
      ext k
      have hk := congrArg (fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp k : ℂ)) hreal
      simpa [matCLM_apply, toComplexVec_apply] using hk
    rw [hAu, inner_smul_left, Complex.conj_ofReal]
  have hA_v : ∀ (q : Fin (specCard sd u₀)) (v : EuclideanSpace ℂ (Fin N)),
      ⟪specVecℂ sd u₀ q, matCLMℂ A v⟫_ℂ = (sd.lam (specChan sd u₀ q) : ℂ) * ⟪specVecℂ sd u₀ q, v⟫_ℂ := by
    intro q v
    have hAt : Aᵀ = A := by simpa [conjTranspose_eq_transpose_real] using sd.isHermitian.eq
    rw [← matCLMℂ_selfAdj hAt]
    have hAv : matCLMℂ A (specVecℂ sd u₀ q) = (sd.lam (specChan sd u₀ q) : ℂ) • specVecℂ sd u₀ q := by
      rw [specVecℂ, matCLMℂ_apply_toComplexVec]
      have hreal : matCLM A (specVec sd u₀ q) = sd.lam (specChan sd u₀ q) • specVec sd u₀ q := by
        have hAmat : matCLM A = ∑ j : Fin sd.s, sd.lam j • matCLM (sd.proj j) := by
          conv_lhs => rw [sd.hA_eq]
          rw [matCLM_sum]
          refine Finset.sum_congr rfl fun j _ => matCLM_smul _ _
        rw [hAmat, sum_apply, Finset.sum_eq_single (specChan sd u₀ q)]
        · rw [smul_apply, specVec_proj sd u₀ q]
        · intro j _ hjq
          rw [smul_apply, specVec_proj_other sd u₀ q hjq, smul_zero]
        · simp
      ext k
      have hk := congrArg (fun w : EuclideanSpace ℝ (Fin N) => (w.ofLp k : ℂ)) hreal
      simpa [matCLM_apply, toComplexVec_apply] using hk
    rw [hAv, inner_smul_left, Complex.conj_ofReal]
  have hU_rk : U (((ω : ℂ) • (rankOneK (𝕜 := ℂ) (toComplexSheet h_coup) (toComplexSheet χ) +
      rankOneK (𝕜 := ℂ) (toComplexSheet χ) (toComplexSheet h_coup))) z) =
      WithLp.toLp 2
        ((ω : ℂ) • (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
          rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))
          (WithLp.ofLp (U z)).1,
         (0 : SpectatorSpace sd μ u₀)) := by
    simp only [smul_apply, add_apply, rankOneK_apply, map_smul, map_add]
    rw [← U.inner_map_map (toComplexSheet χ) z, ← U.inner_map_map (toComplexSheet h_coup) z]
    have hUχ : U (toComplexSheet χ) = WithLp.toLp 2 (channelFinEmbed m N μ χ_fin, (0 : SpectatorSpace sd μ u₀)) :=
      sheetChannelEquiv_toComplexSheet_head m sd μ hsupp u₀ hu₀_eig hu₀_norm χ_fin
    have hUh : U (toComplexSheet h_coup) = WithLp.toLp 2 (channelCouplingVec m N μ ξ, (0 : SpectatorSpace sd μ u₀)) :=
      sheetChannelEquiv_toComplexSheet_coupling m sd μ hsupp u₀ hu₀_eig hu₀_norm ξ
    rw [hUχ, hUh]
    have hi1 : ⟪WithLp.toLp 2 (channelFinEmbed m N μ χ_fin, (0 : SpectatorSpace sd μ u₀)), U z⟫_ℂ =
        ⟪channelFinEmbed m N μ χ_fin, (WithLp.ofLp (U z)).1⟫_ℂ := by
      simp [WithLp.prod_inner_apply]
    have hi2 : ⟪WithLp.toLp 2 (channelCouplingVec m N μ ξ, (0 : SpectatorSpace sd μ u₀)), U z⟫_ℂ =
        ⟪channelCouplingVec m N μ ξ, (WithLp.ofLp (U z)).1⟫_ℂ := by
      simp [WithLp.prod_inner_apply]
    rw [hi1, hi2]
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, (WithLp.ofLp (U z)).1⟫_ℂ • (0 : SpectatorSpace sd μ u₀) +
      ⟪channelCouplingVec m N μ ξ, (WithLp.ofLp (U z)).1⟫_ℂ • (0 : SpectatorSpace sd μ u₀)) = 0
    simp
  have hU_head : (WithLp.ofLp (WithLp.ofLp (U z)).1).1 =
      WithLp.toLp 2 (fun p : Fin m × Fin N => (z p.1.1).ofLp p.2) := rfl
  rw [hsplit]
  simp only [add_apply, map_add, hU_rk]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext ⟨b, j⟩
      change ((complexifySheetCLM (sheetMap A) z b.1).ofLp j +
          (complexifySheetCLM (sheetPadOp Δ_fin) z b.1).ofLp j +
          (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z b.1).ofLp j) +
          (WithLp.ofLp ((ω : ℂ) •
            (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
              rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))
            (WithLp.ofLp (U z)).1)).1.ofLp (b, j) =
        ((matCLMℂ (coreMatrix m A) (WithLp.ofLp (WithLp.ofLp (U z)).1).1).ofLp (b, j) +
          ((matCLMℂ Δ_fin (WithLp.ofLp (WithLp.ofLp (U z)).1).1).ofLp (b, j) +
            (WithLp.ofLp ((ω : ℂ) •
              (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
                rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))
              (WithLp.ofLp (U z)).1)).1.ofLp (b, j)))
      rw [hsheetMap_pt A b.1, hpad_lt b j, hjac_lt b, ← hU_head]
      have hcore : (matCLMℂ A (z b.1)).ofLp j =
          (matCLMℂ (coreMatrix m A) (WithLp.ofLp (WithLp.ofLp (U z)).1).1).ofLp (b, j) := by
        rw [hU_head]
        simp only [matCLMℂ_apply, coreMatrix, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun k _ => by simp
        · intro b' _ hb'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hb']
        · simp
      rw [hcore, PiLp.zero_apply, add_zero, add_assoc]
    · apply WithLp.ofLp_injective 2; funext i
      have hhead0 : tailInnerSeqℂ m (u₀ℂ sd u₀ i) (complexifySheetCLM (sheetPadOp Δ_fin) z) = 0 := by
        refine lp.ext (funext fun n => ?_)
        rw [tailInnerSeqℂ_apply, hpad_ge (m + n) (Nat.le_add_right m n), inner_zero_right]; rfl
      have hcore_seq : tailInnerSeqℂ m (u₀ℂ sd u₀ i) (complexifySheetCLM (sheetMap A) z) =
          (sd.lam i : ℂ) • tailInnerSeqℂ m (u₀ℂ sd u₀ i) z := by
        refine lp.ext (funext fun n => ?_)
        rw [tailInnerSeqℂ_apply, hsheetMap_pt A (m + n), hA_u i]; rfl
      have hjac_seq := tailInnerSeqℂ_complexify_sheetJacobiTail m sd μ hsupp α_tail i (u₀ i) (hu₀_eig i) z
      change tailInnerSeqℂ m (u₀ℂ sd u₀ i) (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z) =
        (α_tail : ℂ) • complexifySeqCLM (jacobiOpℝ (μ i) (hsupp i))
          (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z) at hjac_seq
      change (jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (complexifySheetCLM (sheetMap A) z)) +
          jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) (complexifySheetCLM (sheetPadOp Δ_fin) z)) +
          jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i)
            (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z))) +
          (WithLp.ofLp ((ω : ℂ) •
            (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
              rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))
            (WithLp.ofLp (U z)).1)).2 i =
        (sd.lam i : ℂ) • jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z) +
          ((α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i)
            (jacobiEquivℂ (μ i) (hsupp i) (tailInnerSeqℂ m (u₀ℂ sd u₀ i) z)) +
          (WithLp.ofLp ((ω : ℂ) •
            (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
              rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))
            (WithLp.ofLp (U z)).1)).2 i)
      rw [hcore_seq, hhead0, hjac_seq, map_smul, map_zero, map_smul, jacobiEquivℂ_intertwine]
      abel
  · apply WithLp.ofLp_injective 2; funext q
    have hhead0 : tailInnerSeqℂ m (specVecℂ sd u₀ q) (complexifySheetCLM (sheetPadOp Δ_fin) z) = 0 := by
      refine lp.ext (funext fun n => ?_)
      rw [tailInnerSeqℂ_apply, hpad_ge (m + n) (Nat.le_add_right m n), inner_zero_right]; rfl
    have hcore_seq : tailInnerSeqℂ m (specVecℂ sd u₀ q) (complexifySheetCLM (sheetMap A) z) =
        (sd.lam (specChan sd u₀ q) : ℂ) • tailInnerSeqℂ m (specVecℂ sd u₀ q) z := by
      refine lp.ext (funext fun n => ?_)
      rw [tailInnerSeqℂ_apply, hsheetMap_pt A (m + n), hA_v q]; rfl
    have hjac_seq := tailInnerSeqℂ_complexify_sheetJacobiTail m sd μ hsupp α_tail
      (specChan sd u₀ q) (specVec sd u₀ q) (specVec_proj sd u₀ q) z
    change tailInnerSeqℂ m (specVecℂ sd u₀ q) (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z) =
      (α_tail : ℂ) • complexifySeqCLM (jacobiOpℝ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)))
        (tailInnerSeqℂ m (specVecℂ sd u₀ q) z) at hjac_seq
    change (jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
          (tailInnerSeqℂ m (specVecℂ sd u₀ q) (complexifySheetCLM (sheetMap A) z)) +
        jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
          (tailInnerSeqℂ m (specVecℂ sd u₀ q) (complexifySheetCLM (sheetPadOp Δ_fin) z)) +
        jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
          (tailInnerSeqℂ m (specVecℂ sd u₀ q)
            (complexifySheetCLM (sheetJacobiTail m sd μ hsupp α_tail) z))) + 0 =
      mulAffineCLM (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
        (sd.lam (specChan sd u₀ q)) α_tail
        (jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
          (tailInnerSeqℂ m (specVecℂ sd u₀ q) z))
    rw [hcore_seq, hhead0, hjac_seq, map_smul, map_zero, map_smul, jacobiEquivℂ_intertwine,
      add_zero, add_zero]
    set f_q := jacobiEquivℂ (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
      (tailInnerSeqℂ m (specVecℂ sd u₀ q) z)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((sd.lam (specChan sd u₀ q) : ℂ) • f_q)
        ((α_tail : ℂ) • mulCoordCLM (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) f_q),
      Lp.coeFn_smul (sd.lam (specChan sd u₀ q) : ℂ) f_q,
      Lp.coeFn_smul (α_tail : ℂ) (mulCoordCLM (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) f_q),
      mulCoordCLM_coeFn (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q)) f_q,
      mulAffineCLM_coeFn (μ (specChan sd u₀ q)) (hsupp (specChan sd u₀ q))
        (sd.lam (specChan sd u₀ q)) α_tail f_q] with t h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3, h4, h5]
    push_cast; ring

/-- Unitary invariance of Weyl essential spectrum under a linear isometry equivalence. -/
lemma weylEssSpec_conj_isometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (hconj : ∀ x : H₁, U (T₁ x) = T₂ (U x)) :
    weylEssSpec T₁ = weylEssSpec T₂ := by
  have hconj_symm : ∀ y : H₂, U.symm (T₂ y) = T₁ (U.symm y) := fun y => by
    apply U.injective; rw [U.apply_symm_apply, hconj, U.apply_symm_apply]
  ext lam
  simp only [weylEssSpec, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, htend⟩
    refine ⟨fun n => U (u n), ⟨fun n => by dsimp only; rw [U.norm_map]; exact hu.1 n,
      fun i j hij => by dsimp only; rw [U.inner_map_map]; exact hu.2 hij⟩, ?_⟩
    refine htend.congr fun n => ?_
    dsimp only
    rw [← U.norm_map _]
    congr 1
    change U (T₁ (u n) - (lam : ℂ) • u n) = T₂ (U (u n)) - (lam : ℂ) • U (u n)
    rw [map_sub, map_smul, hconj]
  · rintro ⟨v, hv, htend⟩
    refine ⟨fun n => U.symm (v n), ⟨fun n => by dsimp only; rw [U.symm.norm_map]; exact hv.1 n,
      fun i j hij => by dsimp only; rw [U.symm.inner_map_map]; exact hv.2 hij⟩, ?_⟩
    refine htend.congr fun n => ?_
    dsimp only
    rw [← U.symm.norm_map _]
    congr 1
    change U.symm (T₂ (v n) - (lam : ℂ) • v n) = T₁ (U.symm (v n)) - (lam : ℂ) • U.symm (v n)
    rw [map_sub, map_smul, hconj_symm]

/-- Unitary invariance of complex spectrum under a linear isometry equivalence. -/
lemma spectrum_conj_isometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (hconj : ∀ x : H₁, U (T₁ x) = T₂ (U x)) :
    spectrum ℂ T₁ = spectrum ℂ T₂ := by
  let Uc : H₁ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Ui : H₂ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  ext z
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine not_iff_not.mpr ?_
  constructor
  · rintro ⟨u, hu⟩
    let R₁ : H₁ →L[ℂ] H₁ := ↑u⁻¹
    have hLR : ∀ x, (z • (1 : H₁ →L[ℂ] H₁) - T₁) (R₁ x) = x := fun x => by
      have h : (↑u * (↑u⁻¹ : H₁ →L[ℂ] H₁)) x = (1 : H₁ →L[ℂ] H₁) x := by rw [u.mul_inv]
      rwa [hu] at h
    have hRL : ∀ x, R₁ ((z • (1 : H₁ →L[ℂ] H₁) - T₁) x) = x := fun x => by
      have h : ((↑u⁻¹ : H₁ →L[ℂ] H₁) * ↑u) x = (1 : H₁ →L[ℂ] H₁) x := by rw [u.inv_mul]
      rwa [hu] at h
    let S₂ := z • (1 : H₂ →L[ℂ] H₂) - T₂
    let R₂ := Uc.comp (R₁.comp Ui)
    refine ⟨⟨S₂, R₂, ?_, ?_⟩, rfl⟩
    · ext1 y
      change z • U (R₁ (U.symm y)) - T₂ (U (R₁ (U.symm y))) = y
      rw [← hconj, ← map_smul, ← map_sub]
      change U ((z • (1 : H₁ →L[ℂ] H₁) - T₁) (R₁ (U.symm y))) = y
      rw [hLR, U.apply_symm_apply]
    · ext1 y
      change U (R₁ (U.symm (z • y - T₂ y))) = y
      have hsub : U.symm (z • y - T₂ y) = (z • (1 : H₁ →L[ℂ] H₁) - T₁) (U.symm y) := by
        apply U.injective
        rw [U.apply_symm_apply]
        change z • y - T₂ y = U (z • U.symm y - T₁ (U.symm y))
        rw [map_sub, map_smul, U.apply_symm_apply, hconj, U.apply_symm_apply]
      rw [hsub, hRL, U.apply_symm_apply]
  · rintro ⟨u, hu⟩
    let R₂ : H₂ →L[ℂ] H₂ := ↑u⁻¹
    have hLR : ∀ y, (z • (1 : H₂ →L[ℂ] H₂) - T₂) (R₂ y) = y := fun y => by
      have h : (↑u * (↑u⁻¹ : H₂ →L[ℂ] H₂)) y = (1 : H₂ →L[ℂ] H₂) y := by rw [u.mul_inv]
      rwa [hu] at h
    have hRL : ∀ y, R₂ ((z • (1 : H₂ →L[ℂ] H₂) - T₂) y) = y := fun y => by
      have h : ((↑u⁻¹ : H₂ →L[ℂ] H₂) * ↑u) y = (1 : H₂ →L[ℂ] H₂) y := by rw [u.inv_mul]
      rwa [hu] at h
    let S₁ := z • (1 : H₁ →L[ℂ] H₁) - T₁
    let R₁ := Ui.comp (R₂.comp Uc)
    refine ⟨⟨S₁, R₁, ?_, ?_⟩, rfl⟩
    · ext1 x
      change z • U.symm (R₂ (U x)) - T₁ (U.symm (R₂ (U x))) = x
      apply U.injective
      rw [map_sub, map_smul, U.apply_symm_apply, hconj, U.apply_symm_apply]
      exact hLR (U x)
    · ext1 x
      change U.symm (R₂ (U (z • x - T₁ x))) = x
      rw [map_sub, map_smul, hconj]
      change U.symm (R₂ ((z • (1 : H₂ →L[ℂ] H₂) - T₂) (U x))) = x
      rw [hRL, U.symm_apply_apply]

/-- **Master Spectral-Measure Equality Theorem (`spectralMeasure_eq_of_aeval_inner_eq`)**:
If two bounded self-adjoint operators `T₁ : H₁ →L[ℂ] H₁` and `T₂ : H₂ →L[ℂ] H₂` have identical
real-polynomial moments `(⟪φ₁, aeval T₁ p φ₁⟫_ℂ).re = (⟪φ₂, aeval T₂ p φ₂⟫_ℂ).re` for all
`p : Polynomial ℝ`, then their Borel spectral measures are literally EQUAL:
`spectralMeasure T₁ hT₁ φ₁ = spectralMeasure T₂ hT₂ φ₂`. -/
theorem spectralMeasure_eq_of_aeval_inner_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T₁ : H₁ →L[ℂ] H₁) (hT₁ : IsSelfAdjoint T₁) (φ₁ : H₁)
    (T₂ : H₂ →L[ℂ] H₂) (hT₂ : IsSelfAdjoint T₂) (φ₂ : H₂)
    (hpoly : ∀ p : Polynomial ℝ,
      (⟪φ₁, Polynomial.aeval T₁ p φ₁⟫_ℂ).re = (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re) :
    spectralMeasure T₁ hT₁ φ₁ = spectralMeasure T₂ hT₂ φ₂ := by
  have hfunc : spectralFunctional T₁ hT₁ φ₁ = spectralFunctional T₂ hT₂ φ₂ := by
    ext f
    set M : ℝ := max ‖T₁‖ ‖T₂‖ + 1
    have hdiff_le : ∀ ε : ℝ, 0 < ε →
        |spectralFunctional T₁ hT₁ φ₁ f - spectralFunctional T₂ hT₂ φ₂ f| ≤
          ε * (‖φ₁‖ ^ 2 + ‖φ₂‖ ^ 2) := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M (fun t => f t)
        f.continuous.continuousOn ε hε
      have h1 : |spectralFunctional T₁ hT₁ φ₁ f - (⟪φ₁, Polynomial.aeval T₁ p φ₁⟫_ℂ).re| ≤
          ε * ‖φ₁‖ ^ 2 := by
        by_cases hH₁ : Nontrivial H₁
        · have : Nontrivial H₁ := hH₁
          have hspec1 : ∀ t ∈ spectrum ℝ T₁, t ∈ Set.Icc (-M) M := fun t ht => by
            have hle : |t| ≤ ‖T₁‖ := by
              have h := spectrum.norm_le_norm_of_mem ht; simpa [Real.norm_eq_abs] using h
            have hM : ‖T₁‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖T₁‖ ‖T₂‖]
            exact abs_le.mp (hle.trans hM)
          change |(⟪φ₁, cfc (f : ℝ → ℝ) T₁ φ₁⟫_ℂ).re - (⟪φ₁, Polynomial.aeval T₁ p φ₁⟫_ℂ).re| ≤ _
          rw [← cfc_realPoly_eq_aeval T₁ hT₁ p, ← Complex.sub_re, ← inner_sub_right,
            ← sub_apply, ← cfc_sub (f : ℝ → ℝ) (fun t => p.eval t) T₁
              f.continuous.continuousOn p.continuous.continuousOn]
          have hnorm : ‖cfc (fun t : ℝ => f t - p.eval t) T₁‖ ≤ ε :=
            norm_cfc_le hε.le fun t ht => by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t (hspec1 t ht)).le
          calc |(⟪φ₁, cfc (fun t : ℝ => f t - p.eval t) T₁ φ₁⟫_ℂ).re|
              ≤ ‖⟪φ₁, cfc (fun t : ℝ => f t - p.eval t) T₁ φ₁⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ ≤ ‖φ₁‖ * ‖cfc (fun t : ℝ => f t - p.eval t) T₁ φ₁‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
            _ ≤ ‖φ₁‖ * (‖cfc (fun t : ℝ => f t - p.eval t) T₁‖ * ‖φ₁‖) :=
                mul_le_mul_of_nonneg_left ((cfc _ T₁).le_opNorm φ₁) (norm_nonneg _)
            _ ≤ ‖φ₁‖ * (ε * ‖φ₁‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
            _ = ε * ‖φ₁‖ ^ 2 := by ring
        · have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.mp hH₁
          have hφ0 : φ₁ = 0 := Subsingleton.elim φ₁ 0
          subst hφ0
          change |(⟪(0 : H₁), _⟫_ℂ).re - (⟪(0 : H₁), _⟫_ℂ).re| ≤ _
          simp
      have h2 : |spectralFunctional T₂ hT₂ φ₂ f - (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re| ≤
          ε * ‖φ₂‖ ^ 2 := by
        by_cases hH₂ : Nontrivial H₂
        · have : Nontrivial H₂ := hH₂
          have hspec2 : ∀ t ∈ spectrum ℝ T₂, t ∈ Set.Icc (-M) M := fun t ht => by
            have hle : |t| ≤ ‖T₂‖ := by
              have h := spectrum.norm_le_norm_of_mem ht; simpa [Real.norm_eq_abs] using h
            have hM : ‖T₂‖ ≤ M := by dsimp only [M]; linarith [le_max_right ‖T₁‖ ‖T₂‖]
            exact abs_le.mp (hle.trans hM)
          change |(⟪φ₂, cfc (f : ℝ → ℝ) T₂ φ₂⟫_ℂ).re - (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re| ≤ _
          rw [← cfc_realPoly_eq_aeval T₂ hT₂ p, ← Complex.sub_re, ← inner_sub_right,
            ← sub_apply, ← cfc_sub (f : ℝ → ℝ) (fun t => p.eval t) T₂
              f.continuous.continuousOn p.continuous.continuousOn]
          have hnorm : ‖cfc (fun t : ℝ => f t - p.eval t) T₂‖ ≤ ε :=
            norm_cfc_le hε.le fun t ht => by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t (hspec2 t ht)).le
          calc |(⟪φ₂, cfc (fun t : ℝ => f t - p.eval t) T₂ φ₂⟫_ℂ).re|
              ≤ ‖⟪φ₂, cfc (fun t : ℝ => f t - p.eval t) T₂ φ₂⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ ≤ ‖φ₂‖ * ‖cfc (fun t : ℝ => f t - p.eval t) T₂ φ₂‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
            _ ≤ ‖φ₂‖ * (‖cfc (fun t : ℝ => f t - p.eval t) T₂‖ * ‖φ₂‖) :=
                mul_le_mul_of_nonneg_left ((cfc _ T₂).le_opNorm φ₂) (norm_nonneg _)
            _ ≤ ‖φ₂‖ * (ε * ‖φ₂‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
            _ = ε * ‖φ₂‖ ^ 2 := by ring
        · have : Subsingleton H₂ := not_nontrivial_iff_subsingleton.mp hH₂
          have hφ0 : φ₂ = 0 := Subsingleton.elim φ₂ 0
          subst hφ0
          change |(⟪(0 : H₂), _⟫_ℂ).re - (⟪(0 : H₂), _⟫_ℂ).re| ≤ _
          simp
      have htri : |spectralFunctional T₁ hT₁ φ₁ f - spectralFunctional T₂ hT₂ φ₂ f| ≤
          |spectralFunctional T₁ hT₁ φ₁ f - (⟪φ₁, Polynomial.aeval T₁ p φ₁⟫_ℂ).re| +
          |spectralFunctional T₂ hT₂ φ₂ f - (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re| := by
        rw [hpoly p]
        have heq : spectralFunctional T₁ hT₁ φ₁ f - spectralFunctional T₂ hT₂ φ₂ f =
            (spectralFunctional T₁ hT₁ φ₁ f - (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re) -
            (spectralFunctional T₂ hT₂ φ₂ f - (⟪φ₂, Polynomial.aeval T₂ p φ₂⟫_ℂ).re) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    by_contra hne
    set δ := |spectralFunctional T₁ hT₁ φ₁ f - spectralFunctional T₂ hT₂ φ₂ f|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    set C := ‖φ₁‖ ^ 2 + ‖φ₂‖ ^ 2 + 1
    have hC : 0 < C := by positivity
    have hbad := hdiff_le (δ / (2 * C)) (by positivity)
    have hle : (δ / (2 * C)) * (‖φ₁‖ ^ 2 + ‖φ₂‖ ^ 2) ≤ δ / 2 := by
      have h1 : ‖φ₁‖ ^ 2 + ‖φ₂‖ ^ 2 ≤ C := by dsimp only [C]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ.le (by positivity : (0 : ℝ) ≤ 2 * C))
      have h3 : (δ / (2 * C)) * C = δ / 2 := by field_simp [hC.ne']
      linarith
    linarith
  dsimp only [spectralMeasure]
  rw [hfunc]

/-- Transfer complex Lanczos nontermination of `complexifySheetCLM T` at `toComplexSheet φ`
back to real-space Lanczos nontermination of `T` at `φ` (polynomial non-annihilation,
linear independence over `ℝ`, and infinite-dimensional real Krylov subspace). -/
lemma real_nontermination_of_complex_nontermination {N : ℕ}
    (T : SheetSpace N →L[ℝ] SheetSpace N) (φ : SheetSpace N)
    (hpolyℂ : ∀ p : Polynomial ℂ, p ≠ 0 →
      Polynomial.aeval (complexifySheetCLM T) p (toComplexSheet φ) ≠ 0) :
    (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0) ∧
    LinearIndependent ℝ (fun n : ℕ => (T ^ n) φ) ∧
    ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (T ^ n) φ)) := by
  have hpolyℝ : ∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0 := by
    intro p hp h0
    have hpℂ : p.map (algebraMap ℝ ℂ) ≠ 0 := by
      intro hmap0
      exact hp (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by rwa [Polynomial.map_zero]))
    apply hpolyℂ (p.map (algebraMap ℝ ℂ)) hpℂ
    rw [complexifySheetCLM_aeval_realPoly, h0, map_zero]
  have hliℝ : LinearIndependent ℝ (fun n : ℕ => (T ^ n) φ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let p : Polynomial ℝ := ∑ k ∈ s, Polynomial.monomial k (g k)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc : (Polynomial.lcoeff ℝ i) p = 0 := by rw [hp0, map_zero]
      dsimp only [p] at hc
      rw [map_sum] at hc
      have hterm : ∀ k ∈ s, (Polynomial.lcoeff ℝ i) (Polynomial.monomial k (g k)) =
          if k = i then g k else 0 := fun k _ => by
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i g] at hc
      simp only [hi, ↓reduceIte] at hc
      exact hgi hc
    have haeval : Polynomial.aeval T p φ = 0 := by
      dsimp only [p]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∀ k ∈ s, (Polynomial.aeval T (Polynomial.monomial k (g k))) φ = g k • (T ^ k) φ := by
        intro k _
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_apply]
      rw [Finset.sum_congr rfl hterm, hsum]
    exact hpolyℝ p hp_ne haeval
  exact ⟨hpolyℝ, hliℝ, not_finite_span_of_linearIndependent_nat hliℝ⟩

end SheetComplexificationAndTransfer

section HeadlineFixedSheetSpaceTheorems

/-- Helper: if `μ i` are atom-free probability measures on `[-1, 1]` with
`∫ (1 - σ t)⁻¹ ∂(μ i) ≤ C_μ i` for `σ = 1` and `∑ i, (ξ i)² = 1`, then
`0 < ∑ i, (ξ i)² * C_μ i` (in fact `≥ 1/2`). -/
lemma pos_C_eff_of_endpoint_moment {s : ℕ}
    (μ : Fin s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ C_μ : Fin s → ℝ) (hξ : ∑ i : Fin s, (ξ i) ^ 2 = 1)
    (hmom : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin s,
      Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
      ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) :
    0 < ∑ i : Fin s, (ξ i) ^ 2 * C_μ i := by
  have hge : ∀ i : Fin s, (1 / 2 : ℝ) ≤ C_μ i := by
    intro i
    obtain ⟨hint, hle⟩ := hmom 1 (by norm_num) i
    have hne1 : ∀ᵐ t ∂(μ i), t ≠ (1 : ℝ) := by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ≠ (1 : ℝ)} = {(1 : ℝ)} := by ext t; simp
      rw [hset]
      exact noAtoms_singleton_zero (μ i) (1 : ℝ)
    have hpt : ∀ᵐ t ∂(μ i), (1 / 2 : ℝ) ≤ (1 - 1 * t)⁻¹ := by
      filter_upwards [ae_iff.mpr (hsupp i), hne1] with t ht h1
      have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa using ht
      have hle2 : 1 - 1 * t ≤ 2 := by linarith [hmem.1]
      have hpos : 0 < 1 - 1 * t := by linarith [lt_of_le_of_ne hmem.2 h1]
      rw [one_div]
      exact inv_anti₀ hpos hle2
    have hint_ge : (1 / 2 : ℝ) ≤ ∫ t : ℝ, (1 - 1 * t)⁻¹ ∂(μ i) := by
      have h1 := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hint hpt
      simpa [integral_const, measureReal_def] using h1
    exact hint_ge.trans hle
  have hsum_ge : (1 / 2 : ℝ) ≤ ∑ i : Fin s, (ξ i) ^ 2 * C_μ i := by
    calc (1 / 2 : ℝ) = ∑ i : Fin s, (ξ i) ^ 2 * (1 / 2 : ℝ) := by
            rw [← Finset.sum_mul, hξ, one_mul]
      _ ≤ ∑ i : Fin s, (ξ i) ^ 2 * C_μ i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (sq_nonneg _)
  linarith

private lemma spectralMeasure_congr_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T₁ T₂ : H →L[ℂ] H} (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂)
    (φ : H) (hT : T₁ = T₂) :
    spectralMeasure T₁ h₁ φ = spectralMeasure T₂ h₂ φ := by
  subst hT; rfl

private lemma aeval_realPoly_conj_isometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (hconj : ∀ x : H₁, U (T₁ x) = T₂ (U x)) (p : Polynomial ℝ) (x : H₁) :
    U (Polynomial.aeval T₁ p x) = Polynomial.aeval T₂ p (U x) := by
  have hpow : ∀ n : ℕ, U ((T₁ ^ n) x) = (T₂ ^ n) (U x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change U (T₁ ((T₁ ^ n) x)) = T₂ ((T₂ ^ n) (U x))
      rw [hconj, ih]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_apply, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
    change U (c • (T₁ ^ n) x) = c • (T₂ ^ n) (U x)
    rw [← Complex.coe_smul c ((T₁ ^ n) x), ← Complex.coe_smul c ((T₂ ^ n) (U x)),
      map_smul, hpow n]

private lemma aeval_realPoly_prodDiag_zero_right {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) (p : Polynomial ℝ) (x : H₁) :
    Polynomial.aeval (prodDiagCLM T₁ T₂) p (WithLp.toLp 2 (x, (0 : H₂))) =
      WithLp.toLp 2 (Polynomial.aeval T₁ p x, (0 : H₂)) := by
  have hpow : ∀ n : ℕ,
      ((prodDiagCLM T₁ T₂) ^ n) (WithLp.toLp 2 (x, (0 : H₂))) =
        WithLp.toLp 2 ((T₁ ^ n) x, (0 : H₂)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change (prodDiagCLM T₁ T₂) (((prodDiagCLM T₁ T₂) ^ n) (WithLp.toLp 2 (x, (0 : H₂)))) =
        WithLp.toLp 2 (T₁ ((T₁ ^ n) x), (0 : H₂))
      rw [ih]
      apply WithLp.ofLp_injective 2
      rw [prodDiagCLM_apply]
      exact Prod.ext rfl (map_zero T₂)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_apply, ihp, ihq]
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (add_zero (0 : H₂))
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
    change c • ((prodDiagCLM T₁ T₂) ^ n) (WithLp.toLp 2 (x, (0 : H₂))) =
      WithLp.toLp 2 (c • (T₁ ^ n) x, (0 : H₂))
    rw [hpow n]
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (smul_zero c)

/-- Helper: unit norm of the real coupling vector `h_coup = tailSingleSheet m (∑ i, ξ i • u₀ i)`. -/
lemma tailSingleSheet_coupling_norm {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N)}
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    {ξ : Fin sd.s → ℝ} (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1) :
    ‖tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)‖ = 1 := by
  rw [tailSingleSheet_norm]
  have hsq : ‖∑ i : Fin sd.s, ξ i • u₀ i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hsum : ∑ i : Fin sd.s, ⟪ξ i • u₀ i, ∑ j : Fin sd.s, ξ j • u₀ j⟫_ℝ =
        ∑ i : Fin sd.s, (ξ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          inner_u₀_u₀ sd hu₀_eig hu₀_norm]; simp [sq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          inner_u₀_u₀ sd hu₀_eig hu₀_norm]; simp [hji.symm]
      · simp
    rw [hsum, hξ]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- **Master Fixed-`SheetSpace N` Transfer Engine (`sheet_coupled_transfer_core`)**:
For ANY real symmetric finite perturbation `Δ_fin`, prescribed atom-free probability measures `μ`
on `[-1, 1]`, unit eigenvectors `u₀ i ∈ ran(Π_i)`, weights `ξ`, coupling vector `χ_fin`, starting
vector `φ_fin`, `α_tail > 0`, and `ω : ℝ`, the real coupled sheet operator
`A_sh = A₀ + sheetPadOp Δ_fin + sheetJacobiTail m sd μ hsupp α_tail + ω (h_coup χ* + χ h_coup*)`
and the complex channel operator `A_ch = channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω`
satisfy SIMULTANEOUSLY:
1. Self-adjointness of `A_sh`, `complexifySheetCLM A_sh`, and `A_ch`;
2. Exact Weyl & Fredholm essential spectra on BOTH real `A_sh` and `complexifySheetCLM A_sh`:
   `weylEssSpec A_sh = fredholmEssSpec A_sh = weylEssSpec (complexifySheetCLM A_sh) =
    fredholmEssSpec (complexifySheetCLM A_sh) = ⋃ i, (λ_i + α_tail · supp μ_i)`;
3. Literal equality of Borel spectral measures:
   `spectralMeasure (complexifySheetCLM A_sh) hA_sh_sa (toComplexSheet φ_sh) =
    spectralMeasure A_ch hA_ch_sa (channelFinEmbed m N μ φ_fin)`. -/
theorem sheet_coupled_transfer_core {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (χ_fin φ_fin : Fin m × Fin N → ℝ)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail) (ω : ℝ) :
    let h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let φ_sh : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 φ_fin)
    let A_sh : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetMap A + (sheetPadOp Δ_fin + sheetJacobiTail m sd μ hsupp α_tail +
        ω • (rankOne h_coup χ + rankOne χ h_coup))
    let A_ch := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω
    ∃ (hA_sh_sa : IsSelfAdjoint (complexifySheetCLM A_sh)) (hA_ch_sa : IsSelfAdjoint A_ch),
      (∀ x y : SheetSpace N, ⟪A_sh x, y⟫_ℝ = ⟪x, A_sh y⟫_ℝ) ∧
      weylEssSpec A_sh = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec A_sh = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      weylEssSpec (complexifySheetCLM A_sh) =
        ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec (complexifySheetCLM A_sh) =
        ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      spectralMeasure (complexifySheetCLM A_sh) hA_sh_sa (toComplexSheet φ_sh) =
        spectralMeasure A_ch hA_ch_sa (channelFinEmbed m N μ φ_fin) := by
  intro h_coup χ φ_sh A_sh A_ch
  have hA_sh_inner : ∀ x y : SheetSpace N, ⟪A_sh x, y⟫_ℝ = ⟪x, A_sh y⟫_ℝ := by
    intro x y
    have hΔ_h : Δ_fin.IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]; exact hΔ
    dsimp only [A_sh]
    simp only [add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [sheetMap_selfAdj sd.isHermitian, sheetPadOp_selfAdj hΔ_h,
      sheetJacobiTail_selfAdj m sd μ hsupp α_tail]
    have hrk : ⟪rankOne h_coup χ x, y⟫_ℝ + ⟪rankOne χ h_coup x, y⟫_ℝ =
        ⟪x, rankOne h_coup χ y⟫_ℝ + ⟪x, rankOne χ h_coup y⟫_ℝ := by
      simp only [rankOne_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm x h_coup, real_inner_comm x χ]; ring
    rw [hrk]
  have hA_sh_sa : IsSelfAdjoint (complexifySheetCLM A_sh) :=
    isSelfAdjoint_of_inner_eq (complexifySheetCLM_selfAdj hA_sh_inner)
  have hA_ch_inner := channelCoupledOp_selfAdj sd hΔ μ hsupp ξ χ_fin α_tail ω
  have hA_ch_sa : IsSelfAdjoint A_ch := isSelfAdjoint_of_inner_eq hA_ch_inner
  let U := sheetChannelEquiv m sd μ hsupp u₀ hu₀_eig hu₀_norm
  let T_sp := spectatorTailOp sd μ hsupp u₀ α_tail
  have hconj : ∀ z : SheetSpaceℂ N, U (complexifySheetCLM A_sh z) = prodDiagCLM A_ch T_sp (U z) :=
    sheetChannelEquiv_intertwine m sd Δ_fin μ hsupp u₀ hu₀_eig hu₀_norm ξ χ_fin α_tail ω
  -- Essential spectrum transfer (active union absorbs spectator copies)
  have hweyl_sp : weylEssSpec T_sp =
      ⋃ q : Fin (specCard sd u₀),
        (fun t => sd.lam (specChan sd u₀ q) + α_tail * t) '' (μ (specChan sd u₀ q)).support := by
    dsimp only [T_sp, spectatorTailOp]
    rw [weylEssSpec_piDiagCLM fun q => mulAffineCLM_selfAdj _ _ _ _]
    refine Set.iUnion_congr fun q => mulAffineCLM_essSpec_eq _ _ _ _ hαt_pos
  have hweyl_ch := (channelModel_essSpec_eq sd Δ_fin hΔ μ hsupp ξ χ_fin hαt_pos ω).1
  have hsp_sub : weylEssSpec T_sp ⊆ weylEssSpec A_ch := by
    rw [hweyl_sp, hweyl_ch]
    refine Set.iUnion_subset fun q => Set.subset_iUnion_of_subset (specChan sd u₀ q) Set.Subset.rfl
  have hweyl_shℂ : weylEssSpec (complexifySheetCLM A_sh) =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support := by
    rw [weylEssSpec_conj_isometryEquiv U (complexifySheetCLM A_sh) (prodDiagCLM A_ch T_sp) hconj,
      weylEssSpec_prodDiagCLM hA_ch_inner (spectatorTailOp_selfAdj sd μ hsupp u₀ α_tail),
      Set.union_eq_left.mpr hsp_sub, hweyl_ch]
  have hfred_shℂ : fredholmEssSpec (complexifySheetCLM A_sh) =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support :=
    (weylEssSpec_eq_fredholmEssSpec (complexifySheetCLM A_sh) (complexifySheetCLM_selfAdj hA_sh_inner)).symm.trans
      hweyl_shℂ
  obtain ⟨hfred_eq, hweyl_eq⟩ := essSpec_complexify_eq A_sh hA_sh_inner
  have hweyl_sh : weylEssSpec A_sh =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support :=
    hweyl_eq.symm.trans hweyl_shℂ
  have hfred_sh : fredholmEssSpec A_sh =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support :=
    hfred_eq.symm.trans hfred_shℂ
  -- Spectral measure equality via real-polynomial moment matching!
  have hmeas_eq : spectralMeasure (complexifySheetCLM A_sh) hA_sh_sa (toComplexSheet φ_sh) =
      spectralMeasure A_ch hA_ch_sa (channelFinEmbed m N μ φ_fin) := by
    refine spectralMeasure_eq_of_aeval_inner_eq (complexifySheetCLM A_sh) hA_sh_sa (toComplexSheet φ_sh)
      A_ch hA_ch_sa (channelFinEmbed m N μ φ_fin) fun p => ?_
    rw [← U.inner_map_map (toComplexSheet φ_sh),
      aeval_realPoly_conj_isometryEquiv U (complexifySheetCLM A_sh) (prodDiagCLM A_ch T_sp) hconj p,
      sheetChannelEquiv_toComplexSheet_head m sd μ hsupp u₀ hu₀_eig hu₀_norm φ_fin,
      aeval_realPoly_prodDiag_zero_right A_ch T_sp p (channelFinEmbed m N μ φ_fin),
      WithLp.prod_inner_apply, inner_zero_right, add_zero]
  exact ⟨hA_sh_sa, hA_ch_sa, hA_sh_inner, hweyl_sh, hfred_sh, hweyl_shℂ, hfred_shℂ, hmeas_eq⟩

/-- **Headline Theorem 1 (`BE-K159.02` & `BE-K159.03` on Fixed `SheetSpace N`)**:
For the manuscript's actual real operator `A_sh` on fixed `SheetSpace N` with canonical Jacobi
tail `sheetJacobiTail m sd μ hsupp α_tail` (handling arbitrary multiplicities `m_i ≥ 1` and any
chosen unit coupling directions `u₀ i ∈ ran(Π_i)`), BOTH the real operator `A_sh` AND its
complexification `complexifySheetCLM A_sh` have exact Weyl and Fredholm essential spectrum
`⋃ i, (λ_i + α_tail · supp μ_i)`.
Moreover, at full width (`α_tail = α`, `∀ i, (μ i).support = [-1, 1]`, `‖Δ_sh‖ ≤ α`),
`weylEssSpec A_sh = spectrum ℝ A_sh = Λ_α` AND `spectrum ℂ (complexifySheetCLM A_sh) = ((↑) '' Λ_α)`. -/
theorem sheet_prescribed_essSpec_and_full_width_eq {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail) (ω : ℝ) :
    let h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
    let χ : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 χ_fin)
    let Δ_sh : SheetSpace N →L[ℝ] SheetSpace N :=
      sheetPadOp Δ_fin + sheetJacobiTail m sd μ hsupp α_tail +
        ω • (rankOne h_coup χ + rankOne χ h_coup)
    let A_sh : SheetSpace N →L[ℝ] SheetSpace N := sheetMap A + Δ_sh
    let Λ_tail : Set ℝ := {lam : ℝ | ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α_tail}
    weylEssSpec A_sh = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
    fredholmEssSpec A_sh = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
    weylEssSpec (complexifySheetCLM A_sh) =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
    fredholmEssSpec (complexifySheetCLM A_sh) =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
    ((∀ i, (μ i).support = Set.Icc (-1 : ℝ) 1) → ‖Δ_sh‖ ≤ α_tail →
      weylEssSpec A_sh = Λ_tail ∧
      spectrum ℝ A_sh = Λ_tail ∧
      spectrum ℂ (complexifySheetCLM A_sh) = ((↑) : ℝ → ℂ) '' Λ_tail) := by
  intro h_coup χ Δ_sh A_sh Λ_tail
  obtain ⟨_, _, hA_sh_inner, hweyl_sh, hfred_sh, hweyl_shℂ, hfred_shℂ, _⟩ :=
    sheet_coupled_transfer_core sd Δ_fin hΔ μ hsupp u₀ hu₀_eig hu₀_norm ξ χ_fin 0 hαt_pos ω
  refine ⟨hweyl_sh, hfred_sh, hweyl_shℂ, hfred_shℂ, fun hfull hΔ_norm => ?_⟩
  have hband_eq : (⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support) = Λ_tail := by
    ext lam
    simp only [Set.mem_iUnion, Set.mem_image, hfull, Set.mem_Icc, Λ_tail, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [show sd.lam i + α_tail * t - sd.lam i = α_tail * t by ring, abs_mul, abs_of_pos hαt_pos]
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
      nlinarith
    · rintro ⟨i, hi⟩
      refine ⟨i, (lam - sd.lam i) / α_tail, ?_, by field_simp [hαt_pos.ne']; ring⟩
      have habs := abs_le.mp hi
      exact ⟨(le_div_iff₀ hαt_pos).mpr (by linarith), (div_le_iff₀ hαt_pos).mpr (by linarith)⟩
  rw [hband_eq] at hweyl_sh hweyl_shℂ
  have hspecℝ_sub : spectrum ℝ A_sh ⊆ Λ_tail := by
    intro lam hlam
    by_contra hnot
    simp only [Λ_tail, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hne : (Finset.univ.image fun i : Fin sd.s => |lam - sd.lam i|).Nonempty :=
      ⟨|lam - sd.lam ⟨0, sd.hs⟩|, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    set δ : ℝ := (Finset.univ.image fun i : Fin sd.s => |lam - sd.lam i|).min' hne
    have hδ_gt : α_tail < δ := by
      dsimp only [δ]
      rw [Finset.lt_min'_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hnot i
    have hlower : ∀ z : SheetSpace N, (δ - α_tail) * ‖z‖ ≤ ‖(A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ := by
      intro z
      have hcore_sq : δ ^ 2 * ‖z‖ ^ 2 ≤ ‖(sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ^ 2 := by
        rw [sd.coreOp_sub_smul_norm_sq lam z, sd.coreProj_norm_sq_sum z, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hδ_le : δ ≤ |sd.lam i - lam| := by
          rw [abs_sub_comm]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hsq_le : δ ^ 2 ≤ (sd.lam i - lam) ^ 2 := by
          rw [← sq_abs (sd.lam i - lam)]
          exact pow_le_pow_left₀ (le_trans hαt_pos.le hδ_gt.le) hδ_le 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      have hcore : δ * ‖z‖ ≤ ‖(sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ := by
        have h1 : (δ * ‖z‖) ^ 2 ≤ ‖(sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ^ 2 := by
          rwa [mul_pow]
        exact le_of_sq_le_sq h1 (norm_nonneg _)
      have hΔz : ‖Δ_sh z‖ ≤ α_tail * ‖z‖ :=
        (Δ_sh.le_opNorm z).trans (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg z))
      have htri : ‖(sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ ≤
          ‖(A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z‖ + ‖Δ_sh z‖ := by
        have heq : (sheetMap A - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z =
            (A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) z - Δ_sh z := by
          change sheetMap A z - lam • z = (sheetMap A z + Δ_sh z - lam • z) - Δ_sh z; abel
        rw [heq]; exact norm_sub_le _ _
      linarith
    have hS_sa : ∀ x y : SheetSpace N,
        ⟪(A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) x, y⟫_ℝ =
          ⟪x, (A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) y⟫_ℝ := fun x y => by
      change ⟪A_sh x - lam • x, y⟫_ℝ = ⟪x, A_sh y - lam • y⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hA_sh_inner]
    have hSℂ_eq : complexifySheetCLM (A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) =
        complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) := by
      rw [complexifySheetCLM_sub, complexifySheetCLM_smul, complexifySheetCLM_one]
    have hlowerℂ : ∀ z : SheetSpaceℂ N,
        (δ - α_tail) * ‖z‖ ≤
          ‖(complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) z‖ := by
      intro z
      have hsq : ((δ - α_tail) * ‖z‖) ^ 2 ≤
          ‖(complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) z‖ ^ 2 := by
        rw [← hSℂ_eq, mul_pow, sheetℂ_norm_sq_re_im z, mul_add,
          sheetℂ_norm_sq_re_im, reSheet_complexifySheetCLM, imSheet_complexifySheetCLM]
        have h1 : (δ - α_tail) ^ 2 * ‖reSheet z‖ ^ 2 ≤
            ‖(A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (reSheet z)‖ ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr hδ_gt).le (norm_nonneg _))
            (hlower (reSheet z)) 2
          rwa [mul_pow] at this
        have h2 : (δ - α_tail) ^ 2 * ‖imSheet z‖ ^ 2 ≤
            ‖(A_sh - lam • (1 : SheetSpace N →L[ℝ] SheetSpace N)) (imSheet z)‖ ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr hδ_gt).le (norm_nonneg _))
            (hlower (imSheet z)) 2
          rwa [mul_pow] at this
        linarith
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hSℂ_sa : ∀ x y : SheetSpaceℂ N,
        ⟪(complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) x, y⟫_ℂ =
          ⟪x, (complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) y⟫_ℂ := by
      rw [← hSℂ_eq]; exact complexifySheetCLM_selfAdj hS_sa
    have hunitℂ := complex_selfAdj_isUnit_of_boundedBelow hSℂ_sa (sub_pos.mpr hδ_gt) hlowerℂ
    have hunit' : IsUnit (algebraMap ℂ (SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) (lam : ℂ) -
        complexifySheetCLM A_sh) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hneg : (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) - complexifySheetCLM A_sh =
          -(complexifySheetCLM A_sh - (lam : ℂ) • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) := by abel
      rw [hneg]; exact hunitℂ.neg
    exact ((spectrum_real_iff_complex A_sh lam).mp hlam) hunit'
  have hspecℝ_eq : spectrum ℝ A_sh = Λ_tail := by
    refine Set.Subset.antisymm hspecℝ_sub fun lam hlam => ?_
    rw [← hweyl_sh] at hlam
    exact weylEssSpec_subset_spectrum A_sh hlam
  have hspecℂ_eq : spectrum ℂ (complexifySheetCLM A_sh) = ((↑) : ℝ → ℂ) '' Λ_tail := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      by_cases him : z.im ≠ 0
      · have hunit := complex_selfAdj_isUnit_of_im_ne_zero (complexifySheetCLM_selfAdj hA_sh_inner) him
        have hunit' : IsUnit (algebraMap ℂ (SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) z - complexifySheetCLM A_sh) := by
          rw [Algebra.algebraMap_eq_smul_one]
          have hneg : z • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N) - complexifySheetCLM A_sh =
              -(complexifySheetCLM A_sh - z • (1 : SheetSpaceℂ N →L[ℂ] SheetSpaceℂ N)) := by abel
          rw [hneg]; exact hunit.neg
        exact absurd hunit' hz
      · push Not at him
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
        rw [hz_eq] at hz
        have hre_mem : z.re ∈ Λ_tail := by
          rw [← hspecℝ_eq, spectrum_real_iff_complex]; exact hz
        exact ⟨z.re, hre_mem, hz_eq.symm⟩
    · rintro _ ⟨lam, hlam, rfl⟩
      rw [← hspecℝ_eq] at hlam
      exact (spectrum_real_iff_complex A_sh lam).mp hlam
  exact ⟨hweyl_sh, hspecℝ_eq, hspecℂ_eq⟩

/-- **Headline Theorem 2 — Corollary 3.3(ii) (`cor:cont-spec`, Complete Exact-`α_opt` Fixed-`SheetSpace N`
Prescribed-Measure AC Density & Nontermination Theorem)**:
Directly constructs a literal real `LiftedRealization hM sd T_under Q α_opt` on the manuscript's
**actual fixed Hilbert space `SheetSpace N`** (`real.Φ_plus = Φ_opt`, `real.D = D_opt`,
`‖real.B‖ = 1`), with arbitrary eigenvalue multiplicities `m_i ≥ 1`, chosen unit coupling
eigenvectors `u₀ i ∈ ran(Π_i)`, and arbitrary prescribed atom-free probability measures `{dμ_i}`
on `[-1, 1]` (permitting singular-continuous components alongside an active AC channel), at
EITHER sub-critical width `0 < α_tail < α_opt` OR full width `α_tail = α_opt` with finite endpoint
inverse moments `C_μ`, proving SIMULTANEOUSLY for **that exact same real realization `real`**:
1. `real.Φ_plus = Φ_opt`, `real.D = D_opt`, `‖real.B‖ = 1`, and `spectrum ℝ real.op ⊆ Λ_{α_opt}`;
2. Exact Weyl & Fredholm essential spectrum on `real.op` (`⋃ i, (λ_i + α_tail · supp μ_i)`);
3. Exact Appendix A line 519 transformed AC spectral density formula with strict positivity a.e.
   on `{w̃ > 0}` for `ν_sheet = spectralMeasure (complexifySheetCLM real.op) _ φ_sheetℂ`;
4. Strictly positive AC spectral mass, `φ_sheetℂ ∉ purePointSubspace (complexifySheetCLM real.op)`,
   complex Lanczos nontermination, AND **real-space Lanczos nontermination**
   (`∀ p : ℝ[X], p ≠ 0 → Polynomial.aeval real.op p φ_sheet ≠ 0`,
   `LinearIndependent ℝ (fun n => (real.op ^ n) φ_sheet)`, and infinite-dimensional real Krylov
   subspace). -/
theorem corollary_cont_spec_sheet_prescribed_complete {m N M_k M : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (φ_fin : Fin m × Fin N → ℝ) (d : ℕ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail ω : ℝ} (hαt_pos : 0 < α_tail) (hω : ω ≠ 0)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix m A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Ω_0 := (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) - U * Uᵀ - N_0 * N_0ᵀ
    let v_d := (B_opt ^ d) *ᵥ φ_fin
    let χ_fin := Ω_0 *ᵥ v_d
    let ν_d := v_d ⬝ᵥ χ_fin
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let φ_sheet : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 φ_fin)
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    0 < α_opt →
    (∀ ℓ : ℕ, ℓ < d → Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0) →
    Ω_0 *ᵥ v_d ≠ 0 →
    ((α_tail < α_opt ∧ ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail)) ∨
     (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
       (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
         Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
         ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
       ω ^ 2 * ν_d * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α_opt ^ 2)) →
    ∃ (real : LiftedRealization hM sd T_under Q α_opt)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_opt.IsHermitian),
      let ν_sheet : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet φ_sheet)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α_opt) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_sheet.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_sheet.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_sheet.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_sheet.rnDeriv volume)) Set.univ ∧
      toComplexSheet φ_sheet ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet φ_sheet) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet φ_sheet)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p φ_sheet ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) φ_sheet) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) φ_sheet)) := by
  intro U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Ω_0 v_d χ_fin ν_d Φ_opt J_opt D_opt
    φ_sheet w_tilde M_tail hα_pos hprev_Ω hvesc hω_cond
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, _, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  have hΔ_t : Δ_optᵀ = Δ_opt := by simpa [conjTranspose_eq_transpose_real] using hΔ_herm.eq
  have hΩ_t : Ω_0ᵀ = Ω_0 := by
    dsimp only [Ω_0]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩ_psd : ∀ x : Fin m × Fin N → ℝ, 0 ≤ x ⬝ᵥ (Ω_0 *ᵥ x) := by
    obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU_iso hG le_rfl
    have hNtU : N_0ᵀ * U = 0 := by
      have h := congrArg Matrix.transpose hUN
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    intro x
    set ux := Uᵀ *ᵥ x
    set x_perp := x - U *ᵥ ux
    have hUxp : Uᵀ *ᵥ x_perp = 0 := by
      dsimp only [x_perp, ux]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_iso, Matrix.one_mulVec, sub_self]
    have hpyth : x ⬝ᵥ x = ux ⬝ᵥ ux + x_perp ⬝ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      have horth : (U *ᵥ ux) ⬝ᵥ x_perp = 0 := by
        rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
      have hUu : (U *ᵥ ux) ⬝ᵥ (U *ᵥ ux) = ux ⬝ᵥ ux := by
        rw [dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
        dotProduct_comm x_perp _, horth, add_zero, zero_add]
    have hNx : N_0ᵀ *ᵥ x = N_0ᵀ *ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
    have hNle : (N_0ᵀ *ᵥ x_perp) ⬝ᵥ (N_0ᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
      have hNt : ‖N_0ᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
      simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
    have hquad : x ⬝ᵥ (Ω_0 *ᵥ x) = x ⬝ᵥ x - ux ⬝ᵥ ux - (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ux ⬝ᵥ ux := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : x ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ x) = (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hpyth, hNx]; linarith
  have hν_pos : 0 < ν_d := psd_quad_pos_of_mulVec_ne_zero hΩ_t hΩ_psd hvesc
  -- Step 1: Build the literal real `LiftedRealization` on fixed `SheetSpace N`!
  set J_tail : SheetSpace N →L[ℝ] SheetSpace N := sheetJacobiTail m sd μ hsupp α_tail
  set h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
  have hω_bound :
      (∃ α_t : ℝ, ‖J_tail‖ ≤ α_t ∧ α_t < α_opt ∧ ‖h_coup‖ = 1 ∧
          ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_t)) ∨
      (∃ C_eff : ℝ, 0 < C_eff ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ (C_eff / α_opt) *
            ⟪z_2, (α_opt • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * ν_d * C_eff ≤ α_opt ^ 2) := by
    rcases hω_cond with ⟨hαt_lt, hω_le⟩ | ⟨hαt_eq, C_μ, hC_nn, hC_mom, hω_le⟩
    · left
      exact ⟨α_tail, sheetJacobiTail_norm_le m sd μ hsupp hαt_pos.le, hαt_lt,
        tailSingleSheet_coupling_norm sd hu₀_eig hu₀_norm hξ, hω_le⟩
    · right
      refine ⟨∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i,
        pos_C_eff_of_endpoint_moment μ hsupp ξ C_μ hξ hC_mom,
        fun σ hσ z_2 hz_2 => ?_, hω_le⟩
      dsimp only [J_tail, h_coup]
      rw [hαt_eq]
      exact sheetJacobiTail_endpoint_inverse_moment sd μ hsupp u₀ hu₀_eig hu₀_norm ξ C_μ
        hC_nn hα_pos hσ (hC_mom σ hσ) z_2 hz_2
  obtain ⟨real, hB_eq, hΦ_eq, hD_eq, hB_norm, hspecℝ⟩ :=
    corollary_cont_spec_coupled hm hN hM sd hTk hGram hR v_d J_tail
      (sheetJacobiTail_selfAdj m sd μ hsupp α_tail)
      (sheetJacobiTail_comp_sheetEmbed m sd μ hsupp α_tail)
      (sheetEmbed_adjoint_comp_sheetJacobiTail m sd μ hsupp α_tail)
      h_coup (sheetEmbed_adjoint_tailSingleSheet m _) ω hα_pos hν_pos hω_bound
  have hop_eq : real.op = sheetMap A + (sheetPadOp Δ_opt + sheetJacobiTail m sd μ hsupp α_tail +
      ω • (rankOne h_coup (sheetEmbed m N (WithLp.toLp 2 χ_fin)) +
        rankOne (sheetEmbed m N (WithLp.toLp 2 χ_fin)) h_coup)) := by
    change sheetMap A + α_opt • real.B = _
    rw [hB_eq, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  -- Step 2: Transfer `σ_ess`, spectral measure, AC density, pure-point exclusion, and nontermination!
  obtain ⟨hA_sh_sa, hA_ch_sa, _, hweyl_sh, hfred_sh, _, _, hmeas_eq⟩ :=
    sheet_coupled_transfer_core sd Δ_opt hΔ_t μ hsupp u₀ hu₀_eig hu₀_norm ξ χ_fin φ_fin hαt_pos ω
  obtain ⟨hA_ch_sa', hB_herm, _, _, _, _, _, _, _, _, hae_form, hν_vol, hν_mass, _, _, _⟩ :=
    corollary_cont_spec_coupled_ac_density_and_nontermination hm hM sd hTk hGram hR φ_fin d
      μ hsupp ξ hξ hαt_pos hω hac_ch hα_pos hprev_Ω hvesc hω_cond
  have hA_real_sa : IsSelfAdjoint (complexifySheetCLM real.op) := by rwa [hop_eq]
  have hmeas_real : spectralMeasure (complexifySheetCLM real.op) hA_real_sa (toComplexSheet φ_sheet) =
      spectralMeasure (channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω) hA_ch_sa'
        (channelFinEmbed m N μ φ_fin) := by
    have h1 := spectralMeasure_congr_op hA_real_sa hA_sh_sa (toComplexSheet φ_sheet)
      (congrArg complexifySheetCLM hop_eq)
    have h2 := spectralMeasure_congr_op hA_ch_sa hA_ch_sa' (channelFinEmbed m N μ φ_fin) rfl
    exact h1.trans (hmeas_eq.trans h2)
  have hν_vol_real : 0 < volume {lam : ℝ |
      0 < ((spectralMeasure (complexifySheetCLM real.op) hA_real_sa (toComplexSheet φ_sheet)).rnDeriv
        volume lam).toReal} := by
    rwa [hmeas_real]
  obtain ⟨hnot_pp, hpolyℂ, hliℂ⟩ :=
    not_mem_purePoint_and_nontermination_of_ac_pos (complexifySheetCLM real.op) hA_real_sa
      (toComplexSheet φ_sheet) hν_vol_real
  obtain ⟨hpolyℝ, hliℝ, hinfℝ⟩ :=
    real_nontermination_of_complex_nontermination real.op φ_sheet hpolyℂ
  refine ⟨real, hA_real_sa, hB_herm, hΦ_eq, hD_eq, by rwa [hB_eq], hspecℝ,
    by rwa [hop_eq], by rwa [hop_eq], ?_, hν_vol_real, ?_, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩
  · dsimp only [w_tilde, M_tail]
    rw [hmeas_real]
    exact hae_form
  · rwa [hmeas_real]

/-- **Headline Theorem 3 — Corollary 3.3(ii) (`cor:cont-spec`, Strict-`α > α_opt` Fixed-`SheetSpace N`
Prescribed-Measure AC Density & Nontermination Theorem)**:
Directly constructs a literal real `LiftedRealization hM sd T_under Q α` on fixed `SheetSpace N`
for ANY `α > α_opt = ‖E‖`, ANY unit `χ_fin ∈ H_rem` with escape `∃ d₀, χ_fin ⬝ᵥ (B_α^{d₀} φ_fin) ≠ 0`,
and arbitrary prescribed atom-free probability measures `μ` on `[-1, 1]` (sub-critical or full width),
certifying exact `σ_ess`, exact Appendix A line 519 AC density, positive AC mass, pure-point
exclusion, and BOTH complex and real Lanczos nontermination on that exact same `real.op`. -/
theorem corollary_cont_spec_sheet_strict_alpha_complete {m N M_k M : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (α : ℝ) (χ_fin φ_fin : Fin m × Fin N → ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail ω : ℝ} (hαt_pos : 0 < α_tail) (hω : ω ≠ 0)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_α := davisDelta U E hG α
    let B_α := coreMatrix m A + Δ_α
    let c_α := 1 - ‖E‖ ^ 2 / α ^ 2
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let φ_sheet : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 φ_fin)
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    ‖E‖ < α → Uᵀ *ᵥ χ_fin = 0 → χ_fin ⬝ᵥ χ_fin = 1 →
    (∃ d₀ : ℕ, χ_fin ⬝ᵥ ((B_α ^ d₀) *ᵥ φ_fin) ≠ 0) →
    ((α_tail < α ∧ ω ^ 2 ≤ α * (α - α_tail) * c_α) ∨
     (α_tail = α ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
       (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
         Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
         ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
       ω ^ 2 * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α ^ 2 * c_α)) →
    ∃ (real : LiftedRealization hM sd T_under Q α)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_α.IsHermitian),
      let ν_sheet : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet φ_sheet)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_sheet.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_sheet.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_sheet.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_sheet.rnDeriv volume)) Set.univ ∧
      toComplexSheet φ_sheet ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet φ_sheet) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet φ_sheet)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p φ_sheet ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) φ_sheet) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) φ_sheet)) := by
  intro U_plus U E hU_plus hG Δ_α B_α c_α Φ_opt J_opt D_opt φ_sheet w_tilde M_tail
    hα_gt hUχ hχ_unit hescape hω_cond
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg E) hα_gt
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, _, _, _⟩ := davisDelta_properties hU_iso hG hα_gt.le
  have hΔ_t : Δ_αᵀ = Δ_α := by simpa [conjTranspose_eq_transpose_real] using hΔ_herm.eq
  set J_tail : SheetSpace N →L[ℝ] SheetSpace N := sheetJacobiTail m sd μ hsupp α_tail
  set h_coup : SheetSpace N := tailSingleSheet m (∑ i : Fin sd.s, ξ i • u₀ i)
  have hω_bound :
      (∃ α_t : ℝ, ‖J_tail‖ ≤ α_t ∧ α_t < α ∧ ‖h_coup‖ = 1 ∧
          ω ^ 2 ≤ α * (α - α_t) * c_α) ∨
      (∃ C_eff : ℝ, 0 < C_eff ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ z_2 : SheetSpace N, (sheetEmbed m N).adjoint z_2 = 0 →
          ⟪h_coup, z_2⟫_ℝ ^ 2 ≤ (C_eff / α) *
            ⟪z_2, (α • (1 : SheetSpace N →L[ℝ] SheetSpace N) - σ • J_tail) z_2⟫_ℝ) ∧
        ω ^ 2 * C_eff ≤ α ^ 2 * c_α) := by
    rcases hω_cond with ⟨hαt_lt, hω_le⟩ | ⟨hαt_eq, C_μ, hC_nn, hC_mom, hω_le⟩
    · left
      exact ⟨α_tail, sheetJacobiTail_norm_le m sd μ hsupp hαt_pos.le, hαt_lt,
        tailSingleSheet_coupling_norm sd hu₀_eig hu₀_norm hξ, hω_le⟩
    · right
      refine ⟨∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i,
        pos_C_eff_of_endpoint_moment μ hsupp ξ C_μ hξ hC_mom,
        fun σ hσ z_2 hz_2 => ?_, hω_le⟩
      dsimp only [J_tail, h_coup]
      rw [hαt_eq]
      exact sheetJacobiTail_endpoint_inverse_moment sd μ hsupp u₀ hu₀_eig hu₀_norm ξ C_μ
        hC_nn hα_pos hσ (hC_mom σ hσ) z_2 hz_2
  obtain ⟨real, hB_eq, hΦ_eq, hD_eq, _, hspecℝ⟩ :=
    corollary_cont_spec_strict_alpha hm hN hM sd hTk hGram hR α χ_fin J_tail
      (sheetJacobiTail_selfAdj m sd μ hsupp α_tail)
      (sheetJacobiTail_comp_sheetEmbed m sd μ hsupp α_tail)
      (sheetEmbed_adjoint_comp_sheetJacobiTail m sd μ hsupp α_tail)
      h_coup (sheetEmbed_adjoint_tailSingleSheet m _) ω hα_gt hUχ hχ_unit hω_bound
  have hop_eq : real.op = sheetMap A + (sheetPadOp Δ_α + sheetJacobiTail m sd μ hsupp α_tail +
      ω • (rankOne h_coup (sheetEmbed m N (WithLp.toLp 2 χ_fin)) +
        rankOne (sheetEmbed m N (WithLp.toLp 2 χ_fin)) h_coup)) := by
    change sheetMap A + α • real.B = _
    rw [hB_eq, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  obtain ⟨hA_sh_sa, hA_ch_sa, _, hweyl_sh, hfred_sh, _, _, hmeas_eq⟩ :=
    sheet_coupled_transfer_core sd Δ_α hΔ_t μ hsupp u₀ hu₀_eig hu₀_norm ξ χ_fin φ_fin hαt_pos ω
  obtain ⟨hA_ch_sa', hB_herm, _, _, _, _, _, _, _, _, hae_form, hν_vol, hν_mass, _, _, _⟩ :=
    corollary_cont_spec_strict_alpha_ac_density_and_nontermination hm hM sd hTk hGram hR α χ_fin φ_fin
      μ hsupp ξ hξ hαt_pos hω hac_ch hα_gt hUχ hχ_unit hescape hω_cond
  have hA_real_sa : IsSelfAdjoint (complexifySheetCLM real.op) := by rwa [hop_eq]
  have hmeas_real : spectralMeasure (complexifySheetCLM real.op) hA_real_sa (toComplexSheet φ_sheet) =
      spectralMeasure (channelCoupledOp sd Δ_α μ hsupp ξ χ_fin α_tail ω) hA_ch_sa'
        (channelFinEmbed m N μ φ_fin) := by
    have h1 := spectralMeasure_congr_op hA_real_sa hA_sh_sa (toComplexSheet φ_sheet)
      (congrArg complexifySheetCLM hop_eq)
    have h2 := spectralMeasure_congr_op hA_ch_sa hA_ch_sa' (channelFinEmbed m N μ φ_fin) rfl
    exact h1.trans (hmeas_eq.trans h2)
  have hν_vol_real : 0 < volume {lam : ℝ |
      0 < ((spectralMeasure (complexifySheetCLM real.op) hA_real_sa (toComplexSheet φ_sheet)).rnDeriv
        volume lam).toReal} := by
    rwa [hmeas_real]
  obtain ⟨hnot_pp, hpolyℂ, hliℂ⟩ :=
    not_mem_purePoint_and_nontermination_of_ac_pos (complexifySheetCLM real.op) hA_real_sa
      (toComplexSheet φ_sheet) hν_vol_real
  obtain ⟨hpolyℝ, hliℝ, hinfℝ⟩ :=
    real_nontermination_of_complex_nontermination real.op φ_sheet hpolyℂ
  refine ⟨real, hA_real_sa, hB_herm, hΦ_eq, hD_eq, hspecℝ,
    by rwa [hop_eq], by rwa [hop_eq], ?_, hν_vol_real, ?_, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩
  · dsimp only [w_tilde, M_tail]
    rw [hmeas_real]
    exact hae_form
  · rwa [hmeas_real]

/-- **Headline Theorem 4 — Theorem 6.1(i) (`thm:block-lift`, Complete Variable-Block Fixed-`SheetSpace N`
Prescribed-Measure AC Density & Nontermination Theorem)**:
Directly constructs a literal real `LiftedRealization hM sd T_under Q α_opt` on fixed `SheetSpace N`
(`real.Φ_plus = Φ_opt`, `real.D = D_opt`, `‖real.B‖ = 1`), extracts a unit first-block coordinate
vector `x₁ : Fin (bp.width 0) → ℝ` (`u₁ = Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))`),
coupling vector `χ_fin`, and `ω > 0`, and certifies SIMULTANEOUSLY on that **exact same** real
realization `real.op`:
1. `x₁ ⬝ᵥ x₁ = 1`, `‖u₁‖ = 1`, `0 < ω`, `real.Φ_plus = Φ_opt`, `real.D = D_opt`, `‖real.B‖ = 1`,
   and `spectrum ℝ real.op ⊆ Λ_{α_opt}`;
2. Exact Weyl & Fredholm essential spectrum on `real.op` (`⋃ i, (λ_i + α_tail · supp μ_i)`);
3. Exact Appendix A line 519 transformed AC spectral density formula with strict positivity a.e.
   on `{w̃ > 0}` for `ν_{u₁} = spectralMeasure (complexifySheetCLM real.op) _ (toComplexSheet u₁)`;
4. Positive AC spectral mass, `toComplexSheet u₁ ∉ purePointSubspace (complexifySheetCLM real.op)`,
   complex block Lanczos nontermination, AND **real-space block Lanczos nontermination**
   (`∀ p : ℝ[X], p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0`,
   `LinearIndependent ℝ (fun n => (real.op ^ n) u₁)`, and infinite-dimensional real Krylov subspace). -/
theorem theorem_block_lift_sheet_prescribed_complete {m k N : ℕ}
    (hmk : m = k + 1) (hN : 0 < N) (bp : BlockPartition m)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin bp.total) (Fin (bp.offset k)) ℝ}
    (hTk : ((prefixIncl (bp.offset_le_total k (by omega)))ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin bp.total) ℝ} {R : Matrix (Fin bp.total) (Fin bp.total) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (T_diag : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width j)) ℝ)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ)
    (B_pinv : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width (j + 1))) ℝ)
    (hB_surj : ∀ j : ℕ, j < k → B_sub j * B_pinv j = 1)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let hm : 0 < m := by omega
    let hM : bp.offset k ≤ bp.total := bp.offset_le_total k (by omega)
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix m A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Φ_opt : EuclideanSpace ℝ (Fin bp.total) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    (0 < k →
      B_opt * (U_plus * bp.blockInclNat 0) =
        (U_plus * bp.blockInclNat 0) * T_diag 0 + (U_plus * bp.blockInclNat 1) * B_sub 0) →
    (∀ j : ℕ, j + 1 < k →
      B_opt * (U_plus * bp.blockInclNat (j + 1)) =
        (U_plus * bp.blockInclNat j) * (B_sub j)ᵀ +
        (U_plus * bp.blockInclNat (j + 1)) * T_diag (j + 1) +
        (U_plus * bp.blockInclNat (j + 2)) * B_sub (j + 1)) →
    0 < α_opt →
    (∃ y : Fin (bp.width k) → ℝ,
      y ⬝ᵥ y = 1 ∧
      (N_0ᵀ *ᵥ ((U_plus * bp.blockInclNat k) *ᵥ y)) ⬝ᵥ
        (N_0ᵀ *ᵥ ((U_plus * bp.blockInclNat k) *ᵥ y)) < 1) →
    (α_tail < α_opt ∨
      (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i))) →
    ∃ (x₁ : Fin (bp.width 0) → ℝ) (χ_fin : Fin m × Fin N → ℝ) (ω : ℝ)
      (real : LiftedRealization hM sd T_under Q α_opt)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_opt.IsHermitian),
      let u₁ : SheetSpace N := Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))
      let φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
      let ν_u₁ : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet u₁)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      x₁ ⬝ᵥ x₁ = 1 ∧ ‖u₁‖ = 1 ∧ 0 < ω ∧
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α_opt) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_u₁.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_u₁.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_u₁.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_u₁.rnDeriv volume)) Set.univ ∧
      toComplexSheet u₁ ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet u₁) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet u₁)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) u₁) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) u₁)) := by
  classical
  intro hm hM U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Φ_opt J_opt D_opt w_tilde M_tail
    hrec_0 hrec_succ hα_pos ⟨y, hy1, hN_lt⟩ hwidth
  set Ω_0 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ := 1 - U * Uᵀ - N_0 * N_0ᵀ
  set φ_end : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat k) *ᵥ y
  have hpref_orth : (prefixIncl hM)ᵀ * bp.blockInclNat k = 0 := by
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, BlockPartition.blockInclNat,
      Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r.1 = c.1
    · have hc := c.2
      have h2 : c.1 ≠ bp.offset k + d.1 := by omega
      simp [h1, h2]
    · simp [h1]
  have hU_end : Uᵀ *ᵥ φ_end = 0 := by
    dsimp only [U, φ_end]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      hpref_orth, Matrix.zero_mulVec]
  have hφ_end_unit : φ_end ⬝ᵥ φ_end = 1 := by
    dsimp only [φ_end]
    rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      bp.blockInclNat_transpose_mul (by omega : k < m), Matrix.one_mulVec, hy1]
  have hΩ_end_pos : 0 < φ_end ⬝ᵥ (Ω_0 *ᵥ φ_end) := by
    have hquad : φ_end ⬝ᵥ (Ω_0 *ᵥ φ_end) =
        φ_end ⬝ᵥ φ_end - (Uᵀ *ᵥ φ_end) ⬝ᵥ (Uᵀ *ᵥ φ_end) -
          (N_0ᵀ *ᵥ φ_end) ⬝ᵥ (N_0ᵀ *ᵥ φ_end) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : φ_end ⬝ᵥ ((U * Uᵀ) *ᵥ φ_end) = (Uᵀ *ᵥ φ_end) ⬝ᵥ (Uᵀ *ᵥ φ_end) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : φ_end ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ φ_end) = (N_0ᵀ *ᵥ φ_end) ⬝ᵥ (N_0ᵀ *ᵥ φ_end) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hφ_end_unit, hU_end, dotProduct_zero, sub_zero]
    linarith
  have hΩ_end_ne : Ω_0 *ᵥ φ_end ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hΩ_end_pos; exact lt_irrefl 0 hΩ_end_pos
  have hreach := theorem_block_lift_krylov_reach k hmk bp B_opt U_plus T_diag B_sub B_pinv
    hB_surj hrec_0 hrec_succ k le_rfl y
  have hex_x0 : ∃ (d₀ : ℕ) (x₀ : Fin (bp.width 0) → ℝ),
      Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : (⨆ d : ℕ, LinearMap.range ((B_opt ^ d * (U_plus * bp.blockInclNat 0)).mulVecLin)) ≤
        LinearMap.ker Ω_0.mulVecLin := by
      refine iSup_le fun d => ?_
      rintro _ ⟨x₀, rfl⟩
      rw [LinearMap.mem_ker]
      change Ω_0 *ᵥ ((B_opt ^ d * (U_plus * bp.blockInclNat 0)) *ᵥ x₀) = 0
      rw [← Matrix.mulVec_mulVec]
      exact hall d x₀
    exact hΩ_end_ne (LinearMap.mem_ker.mp (hle hreach))
  obtain ⟨d₀, x₀, hx₀_ne⟩ := hex_x0
  have hx₀_nz : x₀ ≠ 0 := by intro h0; subst h0; simp at hx₀_ne
  have hx₀_sq_pos : 0 < x₀ ⬝ᵥ x₀ := by
    rw [dotProduct_self_eq_sum_sq]
    have hnn : 0 ≤ ∑ i, x₀ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx₀_nz (funext fun i => ?_))
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x₀ j))).mp h0 i
      (Finset.mem_univ i))
  set r₀ : ℝ := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀_sq_pos
  set x₁ : Fin (bp.width 0) → ℝ := r₀⁻¹ • x₀
  have hx₁_unit : x₁ ⬝ᵥ x₁ = 1 := by
    dsimp only [x₁]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r₀ ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt hx₀_sq_pos.le
    field_simp [hr₀_pos.ne']; linarith
  set φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
  have hescape : ∃ d₁ : ℕ, Ω_0 *ᵥ ((B_opt ^ d₁) *ᵥ φ₁_fin) ≠ 0 := by
    refine ⟨d₀, ?_⟩
    have hscale : Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ φ₁_fin) =
        r₀⁻¹ • (Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀))) := by
      dsimp only [φ₁_fin, x₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hscale]
    exact smul_ne_zero (inv_pos.mpr hr₀_pos).ne' hx₀_ne
  set d := Nat.find hescape
  set v_d := (B_opt ^ d) *ᵥ φ₁_fin
  set χ_fin := Ω_0 *ᵥ v_d
  set ν_d := v_d ⬝ᵥ χ_fin
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  have hΩ_t : Ω_0ᵀ = Ω_0 := by
    dsimp only [Ω_0]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩ_psd : ∀ x : Fin m × Fin N → ℝ, 0 ≤ x ⬝ᵥ (Ω_0 *ᵥ x) := by
    obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU_iso hG le_rfl
    have hNtU : N_0ᵀ * U = 0 := by
      have h := congrArg Matrix.transpose hUN
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    intro x
    set ux := Uᵀ *ᵥ x
    set x_perp := x - U *ᵥ ux
    have hUxp : Uᵀ *ᵥ x_perp = 0 := by
      dsimp only [x_perp, ux]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_iso, Matrix.one_mulVec, sub_self]
    have hpyth : x ⬝ᵥ x = ux ⬝ᵥ ux + x_perp ⬝ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      have horth : (U *ᵥ ux) ⬝ᵥ x_perp = 0 := by
        rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
      have hUu : (U *ᵥ ux) ⬝ᵥ (U *ᵥ ux) = ux ⬝ᵥ ux := by
        rw [dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
        dotProduct_comm x_perp _, horth, add_zero, zero_add]
    have hNx : N_0ᵀ *ᵥ x = N_0ᵀ *ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
    have hNle : (N_0ᵀ *ᵥ x_perp) ⬝ᵥ (N_0ᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
      have hNt : ‖N_0ᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
      simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
    have hquad : x ⬝ᵥ (Ω_0 *ᵥ x) = x ⬝ᵥ x - ux ⬝ᵥ ux - (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ux ⬝ᵥ ux := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : x ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ x) = (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hpyth, hNx]; linarith
  have hν_pos : 0 < ν_d := psd_quad_pos_of_mulVec_ne_zero hΩ_t hΩ_psd (Nat.find_spec hescape)
  have hω_exists : ∃ ω : ℝ, 0 < ω ∧
      ((α_tail < α_opt ∧ ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail)) ∨
       (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
         (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
           Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
           ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
         ω ^ 2 * ν_d * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α_opt ^ 2)) := by
    rcases hwidth with hlt | ⟨heq, C_μ, hC_nn, hC_mom⟩
    · refine ⟨Real.sqrt (α_opt * (α_opt - α_tail) / ν_d),
        Real.sqrt_pos.mpr (div_pos (mul_pos hα_pos (sub_pos.mpr hlt)) hν_pos), Or.inl ⟨hlt, ?_⟩⟩
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg hα_pos.le (sub_pos.mpr hlt).le) hν_pos.le),
        div_mul_cancel₀ _ hν_pos.ne']
    · set C_eff : ℝ := ∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i
      have hC_eff_nn : 0 ≤ C_eff := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hC_nn i)
      refine ⟨Real.sqrt (α_opt ^ 2 / (ν_d * (C_eff + 1))),
        Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hα_pos) (mul_pos hν_pos (by linarith))),
        Or.inr ⟨heq, C_μ, hC_nn, hC_mom, ?_⟩⟩
      rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) (mul_pos hν_pos (by linarith)).le)]
      have hdenom_pos : 0 < ν_d * (C_eff + 1) := mul_pos hν_pos (by linarith)
      have hle : α_opt ^ 2 / (ν_d * (C_eff + 1)) * ν_d * C_eff ≤
          α_opt ^ 2 / (ν_d * (C_eff + 1)) * (ν_d * (C_eff + 1)) := by
        have h1 : ν_d * C_eff ≤ ν_d * (C_eff + 1) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg α_opt) hdenom_pos.le)
        linarith
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at hle
  obtain ⟨ω, hω_pos, hω_cond⟩ := hω_exists
  obtain ⟨real, hA_sa, hB_herm, hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩ :=
    corollary_cont_spec_sheet_prescribed_complete hm hN hM sd hTk hGram hR φ₁_fin d
      μ hsupp u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω_pos.ne' hac_ch hα_pos
      (fun ℓ hℓ => not_not.mp (Nat.find_min hescape hℓ)) (Nat.find_spec hescape) hω_cond
  have hu₁_eq : Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁)) =
      sheetEmbed m N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (matCLM U_plus),
      matCLM_comp]
    congr 1
  have hu₁_norm : ‖Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))‖ = 1 := by
    rw [hu₁_eq, sheetEmbed_norm]
    have hsq : ‖WithLp.toLp 2 φ₁_fin‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct]
      dsimp only [φ₁_fin]
      rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
        bp.blockInclNat_transpose_mul hm, Matrix.one_mulVec, hx₁_unit]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨x₁, χ_fin, ω, real, hA_sa, hB_herm, hx₁_unit, hu₁_norm, hω_pos,
    hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred, ?_⟩
  rw [hu₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩

end HeadlineFixedSheetSpaceTheorems

section TrajectoryAssemblyTheorems

/-- Finite-dimensional complex linear embedding of `Fin m × Fin N → ℂ` onto sheets `0, …, m - 1`
of `SheetSpaceℂ N`. -/
private def sheetEmbedℂLin (m N : ℕ) : (Fin m × Fin N → ℂ) →ₗ[ℂ] SheetSpaceℂ N where
  toFun c := ∑ p : Fin m × Fin N,
    c p • toComplexSheet (sheetEmbed m N (WithLp.toLp 2 (Pi.single p (1 : ℝ))))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma sheetEmbedℂLin_ofReal {m N : ℕ} (v : Fin m × Fin N → ℝ) :
    sheetEmbedℂLin m N (fun p => (v p : ℂ)) =
      toComplexSheet (sheetEmbed m N (WithLp.toLp 2 v)) := by
  refine lp.ext (funext fun b => ?_)
  ext j
  have hsum_val : ∀ (s : Finset (Fin m × Fin N)) (f : Fin m × Fin N → SheetSpaceℂ N),
      ((∑ p ∈ s, f p) b).ofLp j = ∑ p ∈ s, (f p b).ofLp j := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, PiLp.add_apply, ih]
  change ((∑ p : Fin m × Fin N,
    (v p : ℂ) • toComplexSheet (sheetEmbed m N (WithLp.toLp 2 (Pi.single p (1 : ℝ))))) b).ofLp j = _
  rw [hsum_val]
  by_cases hbm : b < m
  · rw [Finset.sum_eq_single ((⟨b, hbm⟩ : Fin m), j)]
    · rw [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        toComplexSheet_apply, sheetEmbed_apply]
      simp [hbm]
    · intro p _ hp
      rw [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        toComplexSheet_apply, sheetEmbed_apply]
      have hne : ((⟨b, hbm⟩ : Fin m), j) ≠ p := Ne.symm hp
      simp [hbm, Pi.single_eq_of_ne hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [toComplexSheet_apply, sheetEmbed_apply, hbm]
    · intro p _
      rw [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        toComplexSheet_apply, sheetEmbed_apply]
      simp [hbm]

/-- **Finite-Head Real Orbit Pure-Point Membership**:
If a bounded real self-adjoint operator `T` on `SheetSpace N` keeps the entire Krylov orbit
`{(T ^ ℓ) φ : ℓ ∈ ℕ}` inside the finite `m`-sheet subspace `ran(sheetEmbed m N)`, then
`toComplexSheet φ ∈ purePointSubspace (complexifySheetCLM T)`. -/
theorem mem_purePointSubspace_of_real_head_orbit {m N : ℕ}
    (T : SheetSpace N →L[ℝ] SheetSpace N) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (φ : SheetSpace N)
    (horbit : ∀ ℓ : ℕ, ∃ v : Fin m × Fin N → ℝ, (T ^ ℓ) φ = sheetEmbed m N (WithLp.toLp 2 v)) :
    toComplexSheet φ ∈ purePointSubspace (complexifySheetCLM T) := by
  have hT_sa : IsSelfAdjoint (complexifySheetCLM T) :=
    isSelfAdjoint_of_inner_eq (complexifySheetCLM_selfAdj hT)
  let W : Submodule ℂ (SheetSpaceℂ N) := LinearMap.range (sheetEmbedℂLin m N)
  have : Module.Finite ℂ W := Module.Finite.range (sheetEmbedℂLin m N)
  refine mem_purePointSubspace_of_orbit_subset_finite (complexifySheetCLM T) hT_sa (W := W) ?_
  intro ℓ
  obtain ⟨v, hv⟩ := horbit ℓ
  refine ⟨fun p => (v p : ℂ), ?_⟩
  rw [sheetEmbedℂLin_ofReal, ← hv, ← complexifySheetCLM_toComplexSheet, complexifySheetCLM_pow]

/-- **Corollary 3.3(i) Uncoupled Spectrum, Essential Spectrum, and Pure-Point Membership (TeX 151)**:
For the uncoupled continuous-spectrum realization `A_cont = A₀ + Δ_opt ⊕ (α_opt T_tail ⊗ I_N)`
with `‖B_cont‖ = 1`, both the ordinary spectrum and the Weyl/Fredholm essential spectra equal
`Λ_{α_opt} = ⋃ i, [λ_i - α_opt, λ_i + α_opt]`, while every finite-head vector
`φ_sheet = sheetEmbed m N (WithLp.toLp 2 φ_fin)` (in particular `φ_1`) lies in the pure-point
subspace `purePointSubspace (complexifySheetCLM real.op)`. -/
theorem corollary_cont_spec_uncoupled_mem_purePoint {m N M_k M : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (hproj_ne : ∀ i : Fin sd.s, sd.proj i ≠ 0)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (hα_pos : 0 < ‖coreMatrix m A * (stackedLift m Q R * prefixIncl hM) -
      stackedLift m Q R * T_under‖) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let α_opt := ‖E‖
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    ∃ real : LiftedRealization hM sd T_under Q α_opt,
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      spectrum ℝ real.op = ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) ∧
      (∀ φ_fin : Fin m × Fin N → ℝ,
        toComplexSheet (sheetEmbed m N (WithLp.toLp 2 φ_fin)) ∈
          purePointSubspace (complexifySheetCLM real.op)) := by
  intro U_plus U E α_opt Φ_opt J_opt D_opt
  have hU_plus := stackedLift_isometry hm hGram hR
  have hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨_, _, hΔ_norm, _⟩ := davisDelta_properties hU_iso hG le_rfl
  obtain ⟨real, hB_eq, hΦ_eq, hD_eq, hB_norm, _, horbit⟩ :=
    corollary_cont_spec_uncoupled hm hN hM sd hTk hGram hR hα_pos
  have hop_eq : real.op = sheetMap A + sheetPadOp (davisDelta U E hG α_opt) + α_opt • tailCosine m N := by
    change sheetMap A + α_opt • real.B = _
    rw [hB_eq, smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, add_assoc]
  have hspec_eq : spectrum ℝ real.op =
      ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) := by
    rw [hop_eq]
    exact uncoupled_freeTail_spectrum_eq_Lambda hN sd hproj_ne (davisDelta U E hG α_opt) hα_pos hΔ_norm
  have hweyl_spec : weylEssSpec real.op = spectrum ℝ real.op := by
    ext t
    constructor
    · exact fun ht => weylEssSpec_subset_spectrum real.op ht
    · intro ht
      apply weylEssSpec_of_accPt_spectrum real.op real.op_selfAdj
      rw [hspec_eq] at ht ⊢
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      have hα : 0 < α_opt := hα_pos
      exact (accPt_Icc_of_lt (by linarith : sd.lam i - α_opt < sd.lam i + α_opt) hi).mono
        (Filter.principal_mono.mpr fun _ hz => Set.mem_iUnion.mpr ⟨i, hz⟩)
  have hweyl_eq : weylEssSpec real.op =
      ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) :=
    hweyl_spec.trans hspec_eq
  have hfred_eq : fredholmEssSpec real.op =
      ⋃ i : Fin sd.s, Set.Icc (sd.lam i - α_opt) (sd.lam i + α_opt) :=
    (weylEssSpec_eq_fredholmEssSpec real.op real.op_selfAdj).symm.trans hweyl_eq
  refine ⟨real, hΦ_eq, hD_eq, by rwa [hB_eq], hspec_eq, hweyl_eq, hfred_eq, fun φ_fin => ?_⟩
  refine mem_purePointSubspace_of_real_head_orbit (m := m) real.op real.op_selfAdj _ fun ℓ => ?_
  refine ⟨(((matCLM (coreMatrix m A + davisDelta U E hG α_opt)) ^ ℓ) (WithLp.toLp 2 φ_fin)).ofLp, ?_⟩
  simpa using horbit ℓ (WithLp.toLp 2 φ_fin)

/-- Helper: extract unit eigenvectors `u₀ i ∈ ran(sd.proj i)` from `∀ i, sd.proj i ≠ 0`. -/
private lemma exists_unit_eigenvectors_of_proj_ne {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (hproj_ne : ∀ i : Fin sd.s, sd.proj i ≠ 0) :
    ∃ u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N),
      (∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i) ∧ (∀ i, ‖u₀ i‖ = 1) := by
  classical
  have hex : ∀ i : Fin sd.s, ∃ u : EuclideanSpace ℝ (Fin N),
      matCLM (sd.proj i) u = u ∧ ‖u‖ = 1 := by
    intro i
    have hne : ∃ r c : Fin N, sd.proj i r c ≠ 0 := by
      by_contra hall; push Not at hall
      exact hproj_ne i (Matrix.ext fun r c => hall r c)
    obtain ⟨r, c, hrc⟩ := hne
    let v : EuclideanSpace ℝ (Fin N) := matCLM (sd.proj i) (WithLp.toLp 2 (Pi.single c (1 : ℝ)))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hr : v.ofLp r = 0 := by rw [hv0]; rfl
      have hval : v.ofLp r = sd.proj i r c := by
        simp [v, matCLM_apply]
      exact hrc (hval.symm.trans hr)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [map_smul]
      congr 1
      dsimp only [v]
      rw [← ContinuousLinearMap.comp_apply, matCLM_comp, sd.hproj_idem i]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  choose u₀ hu₀_eig hu₀_norm using hex
  exact ⟨u₀, hu₀_eig, hu₀_norm⟩

/-- **Corollary 3.3(ii) Exact Fixed-Frame Minimal-Norm Equivalence (`cor:cont-spec`, TeX 152)**:
On fixed `(Φ_opt, D_opt)` with `α_opt = ‖E‖ > 0` (and nonzero spectral projections `sd.proj i ≠ 0`),
there exists an admissible realization `real : LiftedRealization hM sd T_under Q α_opt` with
`real.Φ_plus = Φ_opt`, `real.D = D_opt`, and
`toComplexSheet φ_sheet ∉ purePointSubspace (complexifySheetCLM real.op)`
**if and only if** `K_0 ⊄ S_sat`, i.e., `∃ ℓ : ℕ, Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) ≠ 0`. -/
theorem corollary_cont_spec_exact_alpha_iff {m N M_k M : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (hproj_ne : ∀ i : Fin sd.s, sd.proj i ≠ 0)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (φ_fin : Fin m × Fin N → ℝ) :
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix m A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Ω_0 := (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) - U * Uᵀ - N_0 * N_0ᵀ
    let Φ_opt : EuclideanSpace ℝ (Fin M) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let φ_sheet : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 φ_fin)
    0 < α_opt →
    ((∃ real : LiftedRealization hM sd T_under Q α_opt,
        real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
        toComplexSheet φ_sheet ∉ purePointSubspace (complexifySheetCLM real.op)) ↔
     (∃ ℓ : ℕ, Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) ≠ 0)) := by
  classical
  intro U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Ω_0 Φ_opt J_opt D_opt φ_sheet hα_pos
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  constructor
  · -- Necessity (`→`): if `K_0 ⊆ S_sat`, every norm-`α_opt` realization traps `φ_sheet` in `H_pp`
    rintro ⟨real, hΦ_eq, _, hnot_pp⟩
    by_contra hsat
    push Not at hsat
    set Δ : SheetSpace N →L[ℝ] SheetSpace N := α_opt • real.B
    have hΔ_sa : ∀ x y : SheetSpace N, ⟪Δ x, y⟫_ℝ = ⟪x, Δ y⟫_ℝ := fun x y => by
      dsimp only [Δ]
      simp only [smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real.hB_sa]
    have hΔ_norm : ‖Δ‖ ≤ α_opt := by
      dsimp only [Δ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      calc α_opt * ‖real.B‖ ≤ α_opt * 1 := mul_le_mul_of_nonneg_left real.hB_norm hα_pos.le
        _ = α_opt := mul_one _
    have hΔ_interp : Δ.comp ((sheetEmbed m N).comp (matCLM U)) =
        -((sheetEmbed m N).comp (matCLM E)) := by
      have hrec := real.hrec
      rw [hΦ_eq] at hrec
      have hΦk_eq : Φ_opt.comp (matCLM (prefixIncl hM)) = (sheetEmbed m N).comp (matCLM U) := by
        dsimp only [Φ_opt, U]
        rw [ContinuousLinearMap.comp_assoc, matCLM_comp]
      rw [hΦk_eq, ContinuousLinearMap.add_comp] at hrec
      have hA_comp : (sheetMap A).comp ((sheetEmbed m N).comp (matCLM U)) =
          (sheetEmbed m N).comp (matCLM (coreMatrix m A * U)) := by
        rw [← ContinuousLinearMap.comp_assoc, sheetMap_comp_sheetEmbed,
          ContinuousLinearMap.comp_assoc, matCLM_comp]
      have hR_comp : Φ_opt.comp (matCLM T_under) = (sheetEmbed m N).comp (matCLM (U_plus * T_under)) := by
        dsimp only [Φ_opt]; rw [ContinuousLinearMap.comp_assoc, matCLM_comp]
      rw [hA_comp, hR_comp] at hrec
      have hsub : Δ.comp ((sheetEmbed m N).comp (matCLM U)) =
          (sheetEmbed m N).comp (matCLM (U_plus * T_under)) -
            (sheetEmbed m N).comp (matCLM (coreMatrix m A * U)) := eq_sub_of_add_eq' hrec
      rw [hsub]
      ext1 x
      simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ← map_sub, ← map_neg]
      congr 1
      rw [map_neg]
      change matCLM (U_plus * T_under) x - matCLM (coreMatrix m A * U) x =
        -(matCLM (coreMatrix m A * U - U_plus * T_under) x)
      rw [matCLM_sub, sub_apply]; abel
    have horbit_all := (corollary_cont_spec_necessity hU_iso hG hα_pos hΔ_sa hΔ_norm hΔ_interp).2.2
      φ_fin hsat
    have hpp : toComplexSheet φ_sheet ∈ purePointSubspace (complexifySheetCLM real.op) := by
      refine mem_purePointSubspace_of_real_head_orbit (m := m) real.op real.op_selfAdj φ_sheet fun ℓ => ?_
      exact ⟨(B_opt ^ ℓ) *ᵥ φ_fin, horbit_all ℓ⟩
    exact hnot_pp hpp
  · -- Sufficiency (`←`): minimal escape index `d = Nat.find` + uniform probability channel on `[-1, 1]`
    intro hesc
    set d := Nat.find hesc
    have hprev : ∀ ℓ : ℕ, ℓ < d → Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0 :=
      fun ℓ hℓ => not_not.mp (Nat.find_min hesc hℓ)
    have hvesc : Ω_0 *ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0 := Nat.find_spec hesc
    obtain ⟨u₀, hu₀_eig, hu₀_norm⟩ := exists_unit_eigenvectors_of_proj_ne sd hproj_ne
    let μ₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Icc (-1 : ℝ) 1))
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      dsimp only [μ₀]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
      have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = (2 : ℝ≥0∞) := by
        rw [show (1 : ℝ) - -1 = 2 by norm_num]; norm_num
      rw [h2]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    have hμ₀_noAtoms : NoAtoms μ₀ := by
      refine NoAtoms.mk' fun s hs hpos => ?_
      set A : Set ℝ := s ∩ Set.Icc (-1 : ℝ) 1
      have hA_le : volume A ≤ (2 : ℝ≥0∞) := by
        calc volume A ≤ volume (Set.Icc (-1 : ℝ) 1) := measure_mono Set.inter_subset_right
          _ = ENNReal.ofReal ((1 : ℝ) - -1) := Real.volume_Icc
          _ = 2 := by rw [show (1 : ℝ) - -1 = 2 by norm_num]; norm_num
      have hA_ne_top : volume A ≠ ⊤ := (lt_of_le_of_lt hA_le (by norm_num)).ne
      have hμs_eq : μ₀ s = (2 : ℝ≥0∞)⁻¹ * volume A := by
        dsimp only [μ₀, A]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      have hA_pos : 0 < volume A := by
        by_contra hle; push Not at hle
        have h0 : volume A = 0 := le_antisymm hle bot_le
        rw [hμs_eq, h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hAr_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hA_pos.ne' hA_ne_top
      let g : ℝ → ℝ := fun x => (volume (A ∩ Set.Iic x)).toReal
      have hg_mono_diff : ∀ {x y : ℝ}, x ≤ y → 0 ≤ g y - g x ∧ g y - g x ≤ y - x := by
        intro x y hxy
        have hsub : A ∩ Set.Iic x ⊆ A ∩ Set.Iic y :=
          Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hxy)
        have hle_top_y : volume (A ∩ Set.Iic y) ≠ ⊤ :=
          ne_top_of_le_ne_top hA_ne_top (measure_mono Set.inter_subset_left)
        have hle_top_x : volume (A ∩ Set.Iic x) ≠ ⊤ :=
          ne_top_of_le_ne_top hA_ne_top (measure_mono Set.inter_subset_left)
        have hmono : g x ≤ g y := ENNReal.toReal_mono hle_top_y (measure_mono hsub)
        have hunion : A ∩ Set.Iic y ⊆ (A ∩ Set.Iic x) ∪ Set.Ioc x y := by
          intro t ⟨htA, hty⟩
          by_cases htx : t ≤ x
          · exact Or.inl ⟨htA, htx⟩
          · exact Or.inr ⟨lt_of_not_ge htx, hty⟩
        have hvol_le : volume (A ∩ Set.Iic y) ≤ volume (A ∩ Set.Iic x) + ENNReal.ofReal (y - x) := by
          calc volume (A ∩ Set.Iic y)
              ≤ volume ((A ∩ Set.Iic x) ∪ Set.Ioc x y) := measure_mono hunion
            _ ≤ volume (A ∩ Set.Iic x) + volume (Set.Ioc x y) := measure_union_le _ _
            _ = volume (A ∩ Set.Iic x) + ENNReal.ofReal (y - x) := by rw [Real.volume_Ioc]
        have htoReal_le : g y ≤ g x + (y - x) := by
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hle_top_x, ENNReal.ofReal_ne_top⟩) hvol_le
          rw [ENNReal.toReal_add hle_top_x ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at h1
          exact h1
        exact ⟨sub_nonneg.mpr hmono, by linarith⟩
      have hg_cont : Continuous g := by
        rw [Metric.continuous_iff]
        intro x ε hε
        refine ⟨ε, hε, fun y hy => ?_⟩
        rw [Real.dist_eq] at hy ⊢
        rcases le_total x y with hxy | hyx
        · have h := hg_mono_diff hxy
          rw [abs_of_nonneg h.1]; rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy; linarith
        · have h := hg_mono_diff hyx
          rw [abs_sub_comm, abs_of_nonneg h.1]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy; linarith
      have hg_lo : g (-1) = 0 := by
        have hsub : A ∩ Set.Iic (-1 : ℝ) ⊆ {(-1 : ℝ)} := fun t ⟨⟨_, hIcc⟩, hIic⟩ => by
          have : t = -1 := le_antisymm hIic hIcc.1
          simpa using this
        have h0 : volume (A ∩ Set.Iic (-1 : ℝ)) = 0 := measure_mono_null hsub Real.volume_singleton
        dsimp only [g]; rw [h0, ENNReal.toReal_zero]
      have hg_hi : g 1 = (volume A).toReal := by
        have heq : A ∩ Set.Iic (1 : ℝ) = A := Set.inter_eq_left.mpr fun t ⟨_, hIcc⟩ => hIcc.2
        dsimp only [g]; rw [heq]
      have hmid_mem : (volume A).toReal / 2 ∈ Set.Icc (g (-1)) (g 1) := by
        rw [hg_lo, hg_hi]; exact ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hgc⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hg_cont.continuousOn hmid_mem
      have hμt_eq : μ₀ (s ∩ Set.Iic c) = (2 : ℝ≥0∞)⁻¹ * volume (A ∩ Set.Iic c) := by
        dsimp only [μ₀]
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hs.inter measurableSet_Iic)]
        have hset : (s ∩ Set.Iic c) ∩ Set.Icc (-1 : ℝ) 1 = A ∩ Set.Iic c := by
          ext t; simp only [A, Set.mem_inter_iff]; tauto
        rw [hset]
      have hne_top_c : volume (A ∩ Set.Iic c) ≠ ⊤ :=
        ne_top_of_le_ne_top hA_ne_top (measure_mono Set.inter_subset_left)
      refine ⟨s ∩ Set.Iic c, Set.inter_subset_left, ?_, ?_⟩
      · have hvol_pos : 0 < volume (A ∩ Set.Iic c) :=
          (ENNReal.toReal_pos_iff.mp (by change 0 < g c; rw [hgc]; linarith)).1
        rw [hμt_eq]
        exact ENNReal.mul_pos (by norm_num) hvol_pos.ne'
      · have hvol_lt : volume (A ∩ Set.Iic c) < volume A := by
          rw [← ENNReal.toReal_lt_toReal hne_top_c hA_ne_top]
          change g c < (volume A).toReal; rw [hgc]; linarith
        rw [hμt_eq, hμs_eq, mul_comm (2 : ℝ≥0∞)⁻¹, mul_comm (2 : ℝ≥0∞)⁻¹]
        exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hvol_lt
    have hμ₀_supp : μ₀ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      dsimp only [μ₀]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hμ₀_ac : μ₀ ≪ volume := by
      intro s hs
      dsimp only [μ₀]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
        measure_mono_null Set.inter_subset_left hs, mul_zero]
    have hμ₀_pos : 0 < volume {t : ℝ | 0 < (μ₀.rnDeriv volume t).toReal} := by
      by_contra h0
      have hvol0 : volume {t : ℝ | 0 < (μ₀.rnDeriv volume t).toReal} = 0 :=
        le_antisymm (not_lt.mp h0) bot_le
      have hae0 : ∀ᵐ t ∂(volume : Measure ℝ), μ₀.rnDeriv volume t = 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hvol0, Measure.rnDeriv_lt_top μ₀ volume] with t ht hlt
        have hle0 : (μ₀.rnDeriv volume t).toReal ≤ 0 := not_lt.mp ht
        have heq0 : (μ₀.rnDeriv volume t).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right hlt.ne
      have h1 : (1 : ℝ≥0∞) = μ₀ Set.univ := hμ₀_prob.measure_univ.symm
      rw [← Measure.withDensity_rnDeriv_eq μ₀ volume hμ₀_ac, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ] at h1
      have hlint0 : ∫⁻ t : ℝ, μ₀.rnDeriv volume t ∂volume = 0 := by
        rw [lintegral_congr_ae hae0, lintegral_zero]
      rw [hlint0] at h1
      exact one_ne_zero h1
    let μ : Fin sd.s → Measure ℝ := fun _ => μ₀
    have : ∀ i : Fin sd.s, IsProbabilityMeasure (μ i) := fun _ => hμ₀_prob
    have : ∀ i : Fin sd.s, NoAtoms (μ i) := fun _ => hμ₀_noAtoms
    let i₀ : Fin sd.s := ⟨0, sd.hs⟩
    let ξ : Fin sd.s → ℝ := Pi.single i₀ 1
    have hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [ξ]
      · intro j _ hji; simp [ξ, Pi.single_eq_of_ne hji]
      · simp
    have hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧
        0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal} :=
      ⟨i₀, by simp [ξ], hμ₀_pos⟩
    have hΩ_t : Ω_0ᵀ = Ω_0 := by
      dsimp only [Ω_0]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hΩ_psd : ∀ x : Fin m × Fin N → ℝ, 0 ≤ x ⬝ᵥ (Ω_0 *ᵥ x) := by
      obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU_iso hG le_rfl
      have hNtU : N_0ᵀ * U = 0 := by
        have h := congrArg Matrix.transpose hUN
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
      intro x
      set ux := Uᵀ *ᵥ x
      set x_perp := x - U *ᵥ ux
      have hUxp : Uᵀ *ᵥ x_perp = 0 := by
        dsimp only [x_perp, ux]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_iso, Matrix.one_mulVec, sub_self]
      have hpyth : x ⬝ᵥ x = ux ⬝ᵥ ux + x_perp ⬝ᵥ x_perp := by
        have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
        have horth : (U *ᵥ ux) ⬝ᵥ x_perp = 0 := by
          rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
        have hUu : (U *ᵥ ux) ⬝ᵥ (U *ᵥ ux) = ux ⬝ᵥ ux := by
          rw [dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
        conv_lhs => rw [hx]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
          dotProduct_comm x_perp _, horth, add_zero, zero_add]
      have hNx : N_0ᵀ *ᵥ x = N_0ᵀ *ᵥ x_perp := by
        have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
        conv_lhs => rw [hx]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
      have hNle : (N_0ᵀ *ᵥ x_perp) ⬝ᵥ (N_0ᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
        have hNt : ‖N_0ᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
        simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
      have hquad : x ⬝ᵥ (Ω_0 *ᵥ x) = x ⬝ᵥ x - ux ⬝ᵥ ux - (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
        dsimp only [Ω_0]
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
        have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ux ⬝ᵥ ux := by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
        have h2 : x ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ x) = (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
        rw [h1, h2]
      rw [hquad, hpyth, hNx]; linarith
    set ν_d := ((B_opt ^ d) *ᵥ φ_fin) ⬝ᵥ (Ω_0 *ᵥ ((B_opt ^ d) *ᵥ φ_fin))
    have hν_pos : 0 < ν_d := psd_quad_pos_of_mulVec_ne_zero hΩ_t hΩ_psd hvesc
    set α_tail := α_opt / 2
    have hαt_pos : 0 < α_tail := by dsimp only [α_tail]; linarith
    have hαt_lt : α_tail < α_opt := by dsimp only [α_tail]; linarith
    set ω := Real.sqrt (α_opt * (α_opt - α_tail) / ν_d)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (mul_pos hα_pos (sub_pos.mpr hαt_lt)) hν_pos)
    have hω_sq : ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail) := by
      dsimp only [ω]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg hα_pos.le (sub_pos.mpr hαt_lt).le) hν_pos.le),
        div_mul_cancel₀ _ hν_pos.ne']
    obtain ⟨real, _, _, hΦ_eq, hD_eq, _, _, _, _, _, _, _, hnot_pp, _, _, _, _, _⟩ :=
      corollary_cont_spec_sheet_prescribed_complete hm hN hM sd hTk hGram hR φ_fin d
        μ (fun _ => hμ₀_supp) u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω_pos.ne' hac_ch hα_pos
        hprev hvesc (Or.inl ⟨hαt_lt, hω_sq⟩)
    exact ⟨real, hΦ_eq, hD_eq, hnot_pp⟩

/-- **Scalar Prefix Transfer Theorem (`scalar_prefix_transfer`)**:
For any matrix `B : Matrix I I ℝ`, orthonormal columns `U : Matrix I (Fin (k + 1)) ℝ`
(`Uᵀ * U = 1`), and unreduced Hessenberg/tridiagonal matrix `Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ`
whose first `k` columns satisfy `(B * U) i j = (U * Z) i j` (with the last column unrestricted)
and positive subdiagonals `Z (j + 1) j = β j > 0`:
1. `(B ^ d) *ᵥ (U *ᵥ e₀) = U *ᵥ ((Z ^ d) *ᵥ e₀)` for every `d ≤ k`;
2. `(U *ᵥ e_k) ⬝ᵥ ((B ^ d) *ᵥ (U *ᵥ e₀)) = 0` for every `d < k`;
3. `(U *ᵥ e_k) ⬝ᵥ ((B ^ k) *ᵥ (U *ᵥ e₀)) = ∏ j ∈ Finset.range k, β j > 0`. -/
theorem scalar_prefix_transfer {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (U : Matrix I (Fin (k + 1)) ℝ)
    (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (β : ℕ → ℝ)
    (hU : Uᵀ * U = 1)
    (hrec : ∀ j : Fin (k + 1), j.1 < k → ∀ i : I, (B * U) i j = (U * Z) i j)
    (hsub : ∀ r c : Fin (k + 1), c.1 + 1 < r.1 → Z r c = 0)
    (hdiag : ∀ (j : ℕ) (hj : j + 1 < k + 1), Z ⟨j + 1, hj⟩ ⟨j, by omega⟩ = β j)
    (hpos : ∀ j < k, 0 < β j) :
    let e₀ : Fin (k + 1) → ℝ := Pi.single (0 : Fin (k + 1)) 1
    let start := U *ᵥ e₀
    let terminal := U *ᵥ Pi.single (Fin.last k) 1
    (∀ d ≤ k, (B ^ d) *ᵥ start = U *ᵥ ((Z ^ d) *ᵥ e₀)) ∧
    (∀ d < k, terminal ⬝ᵥ ((B ^ d) *ᵥ start) = 0) ∧
    terminal ⬝ᵥ ((B ^ k) *ᵥ start) = ∏ j ∈ Finset.range k, β j ∧
    0 < terminal ⬝ᵥ ((B ^ k) *ᵥ start) := by
  classical
  intro e₀ start terminal
  have coord := tridiag_monic_poly_bottom_entry Z β hsub hdiag
  have act : ∀ d ≤ k, (B ^ d) *ᵥ start = U *ᵥ ((Z ^ d) *ᵥ e₀) := by
    intro d hd
    induction d with
    | zero => simp [start]
    | succ d ih =>
      have hd' : d < k := by omega
      rw [pow_succ' B, ← Matrix.mulVec_mulVec, ih (by omega), pow_succ' Z,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec ((Z ^ d) *ᵥ e₀) B U,
        Matrix.mulVec_mulVec ((Z ^ d) *ᵥ e₀) U Z]
      ext i
      change (∑ j, (B * U) i j * ((Z ^ d) *ᵥ e₀) j) = ∑ j, (U * Z) i j * ((Z ^ d) *ᵥ e₀) j
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < k
      · rw [hrec j hj i]
      · have hz : ((Z ^ d) *ᵥ e₀) j = 0 := (coord d (by omega)).1 j (by omega)
        simp [hz]
  have entry : ∀ d ≤ k, terminal ⬝ᵥ ((B ^ d) *ᵥ start) = ((Z ^ d) *ᵥ e₀) (Fin.last k) := fun d hd => by
    dsimp only [terminal]
    rw [act d hd, mulVec_dotProduct_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec,
      single_dotProduct, one_mul]
  have hk : terminal ⬝ᵥ ((B ^ k) *ᵥ start) = ∏ j ∈ Finset.range k, β j :=
    (entry k le_rfl).trans (coord k (by omega)).2
  exact ⟨act,
    fun d hd => (entry d hd.le).trans ((coord d (by omega)).1 (Fin.last k) hd),
    hk,
    hk ▸ Finset.prod_pos fun j hj => hpos j (Finset.mem_range.mp hj)⟩

/-- Helper: leading `k × k` block of `tridiagUnder a b` is symmetric (`IsHermitian`). -/
lemma prefixIncl_transpose_tridiagUnder_isHermitian {k : ℕ} (a b : Fin k → ℝ) :
    ((prefixIncl (Nat.le_succ k))ᵀ * tridiagUnder a b).IsHermitian := by
  have heq : (prefixIncl (Nat.le_succ k))ᵀ * tridiagUnder a b = tridiagMat a b := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_succ_of_lt i.2⟩]
    · simp only [↓reduceIte, one_mul, tridiagUnder, tridiagMat, Matrix.of_apply]
    · intro r _ hr
      have : r.1 ≠ i.1 := fun h => hr (Fin.ext h)
      simp [this]
    · simp
  rw [heq, Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  ext i j
  simp only [Matrix.transpose_apply, tridiagMat, Matrix.of_apply]
  by_cases h1 : j.1 = i.1
  · have hij : i = j := Fin.ext h1.symm
    subst hij; simp
  · split_ifs <;> first | rfl | omega

/-- Helper: `tridiagPad a b * prefixIncl (Nat.le_succ k) = tridiagUnder a b`, plus Hessenberg and
subdiagonal identities for `tridiagPad a b`. -/
private lemma tridiagPad_properties {k : ℕ} (a b : Fin k → ℝ) :
    let Z := tridiagPad a b
    let β : ℕ → ℝ := fun j => if h : j < k then b ⟨j, h⟩ else 0
    Z * prefixIncl (Nat.le_succ k) = tridiagUnder a b ∧
    (∀ r c : Fin (k + 1), c.1 + 1 < r.1 → Z r c = 0) ∧
    (∀ (j : ℕ) (hj : j + 1 < k + 1), Z ⟨j + 1, hj⟩ ⟨j, by omega⟩ = β j) := by
  intro Z β
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
    · simp only [↓reduceIte, mul_one, Z, tridiagPad, tridiagMat, tridiagUnder, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · intro r _ hr
      have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
      simp [this]
    · simp
  · intro r c hrc
    simp only [Z, tridiagPad, tridiagMat, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · intro j hj
    have hjk : j < k := by omega
    simp only [Z, β, tridiagPad, tridiagMat, Matrix.of_apply, hjk, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

/-- **Corollary 3.3(ii) Scalar Unsaturated Exact-`α_opt` Theorem (`cor:cont-spec`, TeX 152)**:
For any nonterminated scalar `k`-step Lanczos trajectory (`T_under = tridiagUnder a b`,
`∀ j : Fin k, 0 < b j`, `m = k + 1`, `0 < α_opt`) whose terminal vector
`φ_m = U_plus *ᵥ e_k` is strictly unsaturated (`(N_0ᵀ *ᵥ φ_m) ⬝ᵥ (N_0ᵀ *ᵥ φ_m) < 1`),
proves that the minimal escape index of `φ_1 = U_plus *ᵥ e_0` is **literally `d = k`**
(`∀ ℓ < k, Ω_0 *ᵥ (B_opt ^ ℓ *ᵥ φ_1) = 0` and `Ω_0 *ᵥ (B_opt ^ k *ᵥ φ_1) ≠ 0`),
and produces the complete fixed-`SheetSpace N` exact-`α_opt` realization with exact `σ_ess`,
Appendix A transformed AC density, positive AC mass, pure-point exclusion, and BOTH complex and
real Lanczos nontermination (without assuming escape as a premise). -/
theorem corollary_cont_spec_sheet_scalar_unsat_exact {k N : ℕ}
    (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (a b : Fin k → ℝ) (hb_pos : ∀ j : Fin k, 0 < b j)
    {Q : Matrix (Fin N) (Fin (k + 1)) ℝ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ (k + 1) = 0)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail ω : ℝ} (hαt_pos : 0 < α_tail) (hω : ω ≠ 0)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let hm : 0 < k + 1 := Nat.succ_pos k
    let hM : k ≤ k + 1 := Nat.le_succ k
    let T_under := tridiagUnder a b
    let hTk := prefixIncl_transpose_tridiagUnder_isHermitian a b
    let U_plus := stackedLift (k + 1) Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix (k + 1) A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix (k + 1) A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Ω_0 := (1 : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℝ) - U * Uᵀ - N_0 * N_0ᵀ
    let φ₁_fin : Fin (k + 1) × Fin N → ℝ := U_plus *ᵥ Pi.single (0 : Fin (k + 1)) 1
    let φm_fin : Fin (k + 1) × Fin N → ℝ := U_plus *ᵥ Pi.single (Fin.last k) 1
    let v_k := (B_opt ^ k) *ᵥ φ₁_fin
    let χ_fin := Ω_0 *ᵥ v_k
    let ν_k := v_k ⬝ᵥ χ_fin
    let Φ_opt : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] SheetSpace N :=
      (sheetEmbed (k + 1) N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed (k + 1) N).comp (matCLM (diagIsometry (k + 1) N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      Real.sqrt ((k + 1 : ℕ) : ℝ) • J_opt.adjoint
    let φ₁_sheet : SheetSpace N := Φ_opt (WithLp.toLp 2 (Pi.single (0 : Fin (k + 1)) 1))
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    0 < α_opt →
    (N_0ᵀ *ᵥ φm_fin) ⬝ᵥ (N_0ᵀ *ᵥ φm_fin) < 1 →
    ((α_tail < α_opt ∧ ω ^ 2 * ν_k ≤ α_opt * (α_opt - α_tail)) ∨
     (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
       (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
         Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
         ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
       ω ^ 2 * ν_k * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α_opt ^ 2)) →
    (∀ ℓ < k, Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ₁_fin) = 0) ∧
    Ω_0 *ᵥ v_k ≠ 0 ∧
    ∃ (real : LiftedRealization hM sd T_under Q α_opt)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_opt.IsHermitian),
      let ν_sheet : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet φ₁_sheet)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin (k + 1) × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin (k + 1) × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α_opt) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_sheet.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_sheet.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_sheet.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_sheet.rnDeriv volume)) Set.univ ∧
      toComplexSheet φ₁_sheet ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet φ₁_sheet) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet φ₁_sheet)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p φ₁_sheet ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) φ₁_sheet) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) φ₁_sheet)) := by
  classical
  intro hm hM T_under hTk U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Ω_0 φ₁_fin φm_fin
    v_k χ_fin ν_k Φ_opt J_opt D_opt φ₁_sheet w_tilde M_tail hα_pos hN_lt hω_cond
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨_, hΔU, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  obtain ⟨_, hUN, _⟩ := davisN_properties hU_iso hG le_rfl
  have hNtU : N_0ᵀ * U = 0 := by
    have h := congrArg Matrix.transpose hUN
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  have hΩU : Ω_0 * U = 0 := by
    dsimp only [Ω_0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU_iso, Matrix.mul_one,
      sub_self, zero_sub, Matrix.mul_assoc, hNtU, Matrix.mul_zero, neg_zero]
  have hBU : B_opt * U = U_plus * T_under := by
    dsimp only [B_opt]
    rw [Matrix.add_mul, hΔU]
    abel
  set Z := tridiagPad a b
  set β : ℕ → ℝ := fun j => if h : j < k then b ⟨j, h⟩ else 0
  obtain ⟨hZ_agree, hZ_sub, hZ_diag⟩ := tridiagPad_properties a b
  have hrec : ∀ j : Fin (k + 1), j.1 < k → ∀ i : Fin (k + 1) × Fin N,
      (B_opt * U_plus) i j = (U_plus * Z) i j := by
    intro j hj i
    have hcol : ∀ (M_mat : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1)) ℝ),
        (M_mat * prefixIncl hM) i ⟨j.1, hj⟩ = M_mat i j := fun M_mat => by
      simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
        simp [this]
      · simp
    have h1 : (B_opt * U) i ⟨j.1, hj⟩ = (U_plus * T_under) i ⟨j.1, hj⟩ := by rw [hBU]
    dsimp only [U, T_under] at h1
    rw [← Matrix.mul_assoc, hcol (B_opt * U_plus), ← hZ_agree, ← Matrix.mul_assoc,
      hcol (U_plus * Z)] at h1
    exact h1
  have hβ_pos : ∀ j < k, 0 < β j := fun j hj => by simp [β, hj, hb_pos ⟨j, hj⟩]
  obtain ⟨hact, _, _, _⟩ := scalar_prefix_transfer B_opt U_plus Z β hU_plus hrec hZ_sub hZ_diag hβ_pos
  have hcoord := tridiag_monic_poly_bottom_entry Z β hZ_sub hZ_diag
  have hsplit_vec : ∀ w : Fin (k + 1) → ℝ,
      U_plus *ᵥ w = U *ᵥ (fun j : Fin k => w ⟨j.1, Nat.lt_succ_of_lt j.2⟩) +
        w (Fin.last k) • φm_fin := by
    intro w
    have hw : w = prefixIncl hM *ᵥ (fun j : Fin k => w ⟨j.1, Nat.lt_succ_of_lt j.2⟩) +
        w (Fin.last k) • Pi.single (Fin.last k) (1 : ℝ) := by
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        prefixIncl, Matrix.of_apply]
      by_cases hr : r.1 < k
      · rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · have hne : r ≠ Fin.last k := fun h => by subst h; simp at hr
          simp [Pi.single_eq_of_ne hne]
        · intro j _ hj
          have : r.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
          simp [this]
        · simp
      · have hrl : r = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hrl
        rw [Finset.sum_eq_zero]
        · simp
        · intro j _
          have : k ≠ j.1 := by omega
          simp [this]
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hprev_Ω : ∀ ℓ < k, Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ₁_fin) = 0 := by
    intro ℓ hℓ
    have hlast0 : ((Z ^ ℓ) *ᵥ Pi.single (0 : Fin (k + 1)) 1) (Fin.last k) = 0 :=
      (hcoord ℓ (by omega)).1 (Fin.last k) hℓ
    rw [hact ℓ hℓ.le, hsplit_vec, hlast0, zero_smul, add_zero,
      Matrix.mulVec_mulVec, hΩU, Matrix.zero_mulVec]
  have hΩ_vk : Ω_0 *ᵥ v_k = (∏ j ∈ Finset.range k, β j) • (Ω_0 *ᵥ φm_fin) := by
    dsimp only [v_k]
    have hlastk : ((Z ^ k) *ᵥ Pi.single (0 : Fin (k + 1)) 1) (Fin.last k) = ∏ j ∈ Finset.range k, β j :=
      (hcoord k (by omega)).2
    rw [hact k le_rfl, hsplit_vec, hlastk, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hΩU, Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul]
  have hU_φm : Uᵀ *ᵥ φm_fin = 0 := by
    dsimp only [U, φm_fin]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc, hU_plus, Matrix.mul_one]
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, prefixIncl, Matrix.of_apply,
      Pi.zero_apply]
    rw [Finset.sum_eq_single (Fin.last k)]
    · have : k ≠ j.1 := by omega
      simp [this]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · simp
  have hφm_unit : φm_fin ⬝ᵥ φm_fin = 1 := by
    dsimp only [φm_fin]
    rw [dotProduct_mulVec_self, hU_plus, Matrix.one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one]
  have hΩ_φm_pos : 0 < φm_fin ⬝ᵥ (Ω_0 *ᵥ φm_fin) := by
    have hquad : φm_fin ⬝ᵥ (Ω_0 *ᵥ φm_fin) =
        φm_fin ⬝ᵥ φm_fin - (Uᵀ *ᵥ φm_fin) ⬝ᵥ (Uᵀ *ᵥ φm_fin) -
          (N_0ᵀ *ᵥ φm_fin) ⬝ᵥ (N_0ᵀ *ᵥ φm_fin) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : φm_fin ⬝ᵥ ((U * Uᵀ) *ᵥ φm_fin) = (Uᵀ *ᵥ φm_fin) ⬝ᵥ (Uᵀ *ᵥ φm_fin) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : φm_fin ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ φm_fin) = (N_0ᵀ *ᵥ φm_fin) ⬝ᵥ (N_0ᵀ *ᵥ φm_fin) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hφm_unit, hU_φm, dotProduct_zero, sub_zero]; linarith
  have hΩ_φm_ne : Ω_0 *ᵥ φm_fin ≠ 0 := fun h0 => by
    rw [h0, dotProduct_zero] at hΩ_φm_pos; exact lt_irrefl 0 hΩ_φm_pos
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, β j :=
    Finset.prod_pos fun j hj => hβ_pos j (Finset.mem_range.mp hj)
  have hvesc : Ω_0 *ᵥ v_k ≠ 0 := by
    rw [hΩ_vk]; exact smul_ne_zero hprod_pos.ne' hΩ_φm_ne
  have hφ₁_eq : φ₁_sheet = sheetEmbed (k + 1) N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [φ₁_sheet, Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply]; rfl
  obtain ⟨real, hA_sa, hB_herm, hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩ :=
    corollary_cont_spec_sheet_prescribed_complete hm hN hM sd hTk hGram hR φ₁_fin k
      μ hsupp u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω hac_ch hα_pos hprev_Ω hvesc hω_cond
  refine ⟨hprev_Ω, hvesc, real, hA_sa, hB_herm, hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred, ?_⟩
  rw [hφ₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩

/-- **Corollary 3.3(ii) Scalar Strict-Slack Theorem (`cor:cont-spec`, TeX 159 & 521)**:
For ANY nonterminated scalar `k`-step Lanczos trajectory (`T_under = tridiagUnder a b`,
`∀ j : Fin k, 0 < b j`, `m = k + 1`) and ANY strict radius `α > α_opt = ‖E‖`, sets the canonical
terminal coupling vector `χ_fin = φ_m = U_plus *ᵥ e_k` and starting vector `φ_1 = U_plus *ᵥ e_0`,
derives directly (without any escape hypothesis) that:
- `∀ d < k, φ_m ⬝ᵥ ((B_α ^ d) *ᵥ φ_1) = 0`, and
- `φ_m ⬝ᵥ ((B_α ^ k) *ᵥ φ_1) = ∏ j : Fin k, b j > 0`,
and certifies the complete fixed-`SheetSpace N` realization `real : LiftedRealization hM sd T_under Q α`
with exact `σ_ess`, Appendix A transformed AC density, positive AC mass, pure-point exclusion, and
BOTH complex and real Lanczos nontermination + infinite-dimensional real Krylov subspace. -/
theorem corollary_cont_spec_sheet_scalar_strict_alpha {k N : ℕ}
    (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (a b : Fin k → ℝ) (hb_pos : ∀ j : Fin k, 0 < b j)
    {Q : Matrix (Fin N) (Fin (k + 1)) ℝ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ (k + 1) = 0)
    (α : ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail ω : ℝ} (hαt_pos : 0 < α_tail) (hω : ω ≠ 0)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let hm : 0 < k + 1 := Nat.succ_pos k
    let hM : k ≤ k + 1 := Nat.le_succ k
    let T_under := tridiagUnder a b
    let hTk := prefixIncl_transpose_tridiagUnder_isHermitian a b
    let U_plus := stackedLift (k + 1) Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix (k + 1) A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_α := davisDelta U E hG α
    let B_α := coreMatrix (k + 1) A + Δ_α
    let c_α := 1 - ‖E‖ ^ 2 / α ^ 2
    let φ₁_fin : Fin (k + 1) × Fin N → ℝ := U_plus *ᵥ Pi.single (0 : Fin (k + 1)) 1
    let φm_fin : Fin (k + 1) × Fin N → ℝ := U_plus *ᵥ Pi.single (Fin.last k) 1
    let Φ_opt : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] SheetSpace N :=
      (sheetEmbed (k + 1) N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed (k + 1) N).comp (matCLM (diagIsometry (k + 1) N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      Real.sqrt ((k + 1 : ℕ) : ℝ) • J_opt.adjoint
    let φ₁_sheet : SheetSpace N := Φ_opt (WithLp.toLp 2 (Pi.single (0 : Fin (k + 1)) 1))
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    ‖E‖ < α →
    ((α_tail < α ∧ ω ^ 2 ≤ α * (α - α_tail) * c_α) ∨
     (α_tail = α ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
       (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
         Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
         ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
       ω ^ 2 * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α ^ 2 * c_α)) →
    (∀ d < k, φm_fin ⬝ᵥ ((B_α ^ d) *ᵥ φ₁_fin) = 0) ∧
    φm_fin ⬝ᵥ ((B_α ^ k) *ᵥ φ₁_fin) = ∏ j : Fin k, b j ∧
    0 < φm_fin ⬝ᵥ ((B_α ^ k) *ᵥ φ₁_fin) ∧
    ∃ (real : LiftedRealization hM sd T_under Q α)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_α.IsHermitian),
      let ν_sheet : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet φ₁_sheet)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin (k + 1) × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φm_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin (k + 1) × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φm_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φm_fin)) / (hB_herm.eigenvalues j - lam)
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_sheet.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_sheet.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_sheet.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_sheet.rnDeriv volume)) Set.univ ∧
      toComplexSheet φ₁_sheet ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet φ₁_sheet) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet φ₁_sheet)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p φ₁_sheet ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) φ₁_sheet) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) φ₁_sheet)) := by
  classical
  intro hm hM T_under hTk U_plus U E hU_plus hG Δ_α B_α c_α φ₁_fin φm_fin
    Φ_opt J_opt D_opt φ₁_sheet w_tilde M_tail hα_gt hω_cond
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨_, hΔU, _, _⟩ := davisDelta_properties hU_iso hG hα_gt.le
  have hBU : B_α * U = U_plus * T_under := by
    dsimp only [B_α]
    rw [Matrix.add_mul, hΔU]
    abel
  set Z := tridiagPad a b
  set β : ℕ → ℝ := fun j => if h : j < k then b ⟨j, h⟩ else 0
  obtain ⟨hZ_agree, hZ_sub, hZ_diag⟩ := tridiagPad_properties a b
  have hrec : ∀ j : Fin (k + 1), j.1 < k → ∀ i : Fin (k + 1) × Fin N,
      (B_α * U_plus) i j = (U_plus * Z) i j := by
    intro j hj i
    have hcol : ∀ (M_mat : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1)) ℝ),
        (M_mat * prefixIncl hM) i ⟨j.1, hj⟩ = M_mat i j := fun M_mat => by
      simp only [Matrix.mul_apply, prefixIncl, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        have : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
        simp [this]
      · simp
    have h1 : (B_α * U) i ⟨j.1, hj⟩ = (U_plus * T_under) i ⟨j.1, hj⟩ := by rw [hBU]
    dsimp only [U, T_under] at h1
    rw [← Matrix.mul_assoc, hcol (B_α * U_plus), ← hZ_agree, ← Matrix.mul_assoc,
      hcol (U_plus * Z)] at h1
    exact h1
  have hβ_pos : ∀ j < k, 0 < β j := fun j hj => by simp [β, hj, hb_pos ⟨j, hj⟩]
  obtain ⟨_, hlt_zero, hk_eq, hk_pos⟩ :=
    scalar_prefix_transfer B_α U_plus Z β hU_plus hrec hZ_sub hZ_diag hβ_pos
  have hprod_eq : ∏ j ∈ Finset.range k, β j = ∏ j : Fin k, b j := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => β j) k]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [β, j.2]
  rw [hprod_eq] at hk_eq
  have hU_φm : Uᵀ *ᵥ φm_fin = 0 := by
    dsimp only [U, φm_fin]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc, hU_plus, Matrix.mul_one]
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, prefixIncl, Matrix.of_apply,
      Pi.zero_apply]
    rw [Finset.sum_eq_single (Fin.last k)]
    · have : k ≠ j.1 := by omega
      simp [this]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · simp
  have hφm_unit : φm_fin ⬝ᵥ φm_fin = 1 := by
    dsimp only [φm_fin]
    rw [dotProduct_mulVec_self, hU_plus, Matrix.one_mulVec, single_dotProduct, Pi.single_eq_same, mul_one]
  have hφ₁_eq : φ₁_sheet = sheetEmbed (k + 1) N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [φ₁_sheet, Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply]; rfl
  obtain ⟨real, hA_sa, hB_herm, hΦ_eq, hD_eq, hspecℝ, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩ :=
    corollary_cont_spec_sheet_strict_alpha_complete hm hN hM sd hTk hGram hR α φm_fin φ₁_fin
      μ hsupp u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω hac_ch hα_gt hU_φm hφm_unit
      ⟨k, hk_pos.ne'⟩ hω_cond
  refine ⟨hlt_zero, hk_eq, hk_pos, real, hA_sa, hB_herm, hΦ_eq, hD_eq, hspecℝ, hweyl, hfred, ?_⟩
  rw [hφ₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩

/-- **Block Krylov Reach Transfer Helper (`terminal_reach_implies_transfer`)**:
If a unit vector `χ` lies in the block Krylov span `⨆ d, range (B ^ d * V)`, then some power `d`
and starting coordinate `y` satisfy `χ ⬝ᵥ ((B ^ d) *ᵥ (V *ᵥ y)) ≠ 0`. -/
theorem terminal_reach_implies_transfer {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (B : Matrix I I ℝ) (V : Matrix I J ℝ) (χ : I → ℝ) (hunit : χ ⬝ᵥ χ = 1)
    (hreach : χ ∈ ⨆ d : ℕ, LinearMap.range ((B ^ d * V).mulVecLin)) :
    ∃ (d : ℕ) (y : J → ℝ), χ ⬝ᵥ ((B ^ d) *ᵥ (V *ᵥ y)) ≠ 0 := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => χ ⬝ᵥ x
      map_add' := fun x y => dotProduct_add χ x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  by_contra h
  push Not at h
  have hker : (⨆ d : ℕ, LinearMap.range ((B ^ d * V).mulVecLin)) ≤ LinearMap.ker L := by
    refine iSup_le fun d => ?_
    rintro _ ⟨y, rfl⟩
    change χ ⬝ᵥ ((B ^ d * V) *ᵥ y) = 0
    rw [← Matrix.mulVec_mulVec]
    exact h d y
  have hz : χ ⬝ᵥ χ = 0 := LinearMap.mem_ker.mp (hker hreach)
  linarith

/-- **Theorem 6.1(i) General Exact-`α_opt` Variable-Block Continuation (`thm:block-lift`, TeX 353)**:
Under the general block-orbit escape condition `K_0(B_opt, ran Φ_{opt,[1]}) ⊄ S_sat` (without
requiring an unsaturated terminal vector), extracts a unit first-block starting direction `x₁`,
coupling vector `χ_fin`, and `ω > 0`, and certifies the complete fixed-`SheetSpace N` realization
`real : LiftedRealization hM sd T_under Q α_opt` with exact `σ_ess`, Appendix A transformed AC
density, positive AC mass, `u₁ ∉ H_pp`, and complex + real nontermination (hence exact block
Lanczos continuation never terminates, allowing individual directions to deflate). -/
theorem theorem_block_lift_sheet_general_escape {m k N : ℕ}
    (hmk : m = k + 1) (hN : 0 < N) (bp : BlockPartition m)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin bp.total) (Fin (bp.offset k)) ℝ}
    (hTk : ((prefixIncl (bp.offset_le_total k (by omega)))ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin bp.total) ℝ} {R : Matrix (Fin bp.total) (Fin bp.total) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let hm : 0 < m := by omega
    let hM : bp.offset k ≤ bp.total := bp.offset_le_total k (by omega)
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix m A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Ω_0 := (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) - U * Uᵀ - N_0 * N_0ᵀ
    let Φ_opt : EuclideanSpace ℝ (Fin bp.total) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    0 < α_opt →
    (∃ (d₀ : ℕ) (x₀ : Fin (bp.width 0) → ℝ),
      Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀)) ≠ 0) →
    (α_tail < α_opt ∨
      (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i))) →
    ∃ (x₁ : Fin (bp.width 0) → ℝ) (χ_fin : Fin m × Fin N → ℝ) (ω : ℝ)
      (real : LiftedRealization hM sd T_under Q α_opt)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_opt.IsHermitian),
      let u₁ : SheetSpace N := Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))
      let φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
      let ν_u₁ : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet u₁)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      x₁ ⬝ᵥ x₁ = 1 ∧ ‖u₁‖ = 1 ∧ 0 < ω ∧
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α_opt) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_u₁.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_u₁.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_u₁.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_u₁.rnDeriv volume)) Set.univ ∧
      toComplexSheet u₁ ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet u₁) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet u₁)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) u₁) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) u₁)) := by
  classical
  intro hm hM U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Ω_0 Φ_opt J_opt D_opt w_tilde M_tail
    hα_pos ⟨d₀, x₀, hx₀_ne⟩ hwidth
  have hx₀_nz : x₀ ≠ 0 := by intro h0; subst h0; simp at hx₀_ne
  have hx₀_sq_pos : 0 < x₀ ⬝ᵥ x₀ := by
    rw [dotProduct_self_eq_sum_sq]
    have hnn : 0 ≤ ∑ i, x₀ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx₀_nz (funext fun i => ?_))
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x₀ j))).mp h0 i
      (Finset.mem_univ i))
  set r₀ : ℝ := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀_sq_pos
  set x₁ : Fin (bp.width 0) → ℝ := r₀⁻¹ • x₀
  have hx₁_unit : x₁ ⬝ᵥ x₁ = 1 := by
    dsimp only [x₁]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r₀ ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt hx₀_sq_pos.le
    field_simp [hr₀_pos.ne']; linarith
  set φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
  have hescape : ∃ d₁ : ℕ, Ω_0 *ᵥ ((B_opt ^ d₁) *ᵥ φ₁_fin) ≠ 0 := by
    refine ⟨d₀, ?_⟩
    have hscale : Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ φ₁_fin) =
        r₀⁻¹ • (Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀))) := by
      dsimp only [φ₁_fin, x₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hscale]
    exact smul_ne_zero (inv_pos.mpr hr₀_pos).ne' hx₀_ne
  set d := Nat.find hescape
  set v_d := (B_opt ^ d) *ᵥ φ₁_fin
  set χ_fin := Ω_0 *ᵥ v_d
  set ν_d := v_d ⬝ᵥ χ_fin
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  have hΩ_t : Ω_0ᵀ = Ω_0 := by
    dsimp only [Ω_0]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩ_psd : ∀ x : Fin m × Fin N → ℝ, 0 ≤ x ⬝ᵥ (Ω_0 *ᵥ x) := by
    obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU_iso hG le_rfl
    have hNtU : N_0ᵀ * U = 0 := by
      have h := congrArg Matrix.transpose hUN
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    intro x
    set ux := Uᵀ *ᵥ x
    set x_perp := x - U *ᵥ ux
    have hUxp : Uᵀ *ᵥ x_perp = 0 := by
      dsimp only [x_perp, ux]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_iso, Matrix.one_mulVec, sub_self]
    have hpyth : x ⬝ᵥ x = ux ⬝ᵥ ux + x_perp ⬝ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      have horth : (U *ᵥ ux) ⬝ᵥ x_perp = 0 := by
        rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
      have hUu : (U *ᵥ ux) ⬝ᵥ (U *ᵥ ux) = ux ⬝ᵥ ux := by
        rw [dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
        dotProduct_comm x_perp _, horth, add_zero, zero_add]
    have hNx : N_0ᵀ *ᵥ x = N_0ᵀ *ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
    have hNle : (N_0ᵀ *ᵥ x_perp) ⬝ᵥ (N_0ᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
      have hNt : ‖N_0ᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
      simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
    have hquad : x ⬝ᵥ (Ω_0 *ᵥ x) = x ⬝ᵥ x - ux ⬝ᵥ ux - (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ux ⬝ᵥ ux := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : x ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ x) = (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hpyth, hNx]; linarith
  have hν_pos : 0 < ν_d := psd_quad_pos_of_mulVec_ne_zero hΩ_t hΩ_psd (Nat.find_spec hescape)
  have hω_exists : ∃ ω : ℝ, 0 < ω ∧
      ((α_tail < α_opt ∧ ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail)) ∨
       (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
         (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
           Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
           ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
         ω ^ 2 * ν_d * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α_opt ^ 2)) := by
    rcases hwidth with hlt | ⟨heq, C_μ, hC_nn, hC_mom⟩
    · refine ⟨Real.sqrt (α_opt * (α_opt - α_tail) / ν_d),
        Real.sqrt_pos.mpr (div_pos (mul_pos hα_pos (sub_pos.mpr hlt)) hν_pos), Or.inl ⟨hlt, ?_⟩⟩
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg hα_pos.le (sub_pos.mpr hlt).le) hν_pos.le),
        div_mul_cancel₀ _ hν_pos.ne']
    · set C_eff : ℝ := ∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i
      have hC_eff_nn : 0 ≤ C_eff := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hC_nn i)
      refine ⟨Real.sqrt (α_opt ^ 2 / (ν_d * (C_eff + 1))),
        Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hα_pos) (mul_pos hν_pos (by linarith))),
        Or.inr ⟨heq, C_μ, hC_nn, hC_mom, ?_⟩⟩
      rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) (mul_pos hν_pos (by linarith)).le)]
      have hdenom_pos : 0 < ν_d * (C_eff + 1) := mul_pos hν_pos (by linarith)
      have hle : α_opt ^ 2 / (ν_d * (C_eff + 1)) * ν_d * C_eff ≤
          α_opt ^ 2 / (ν_d * (C_eff + 1)) * (ν_d * (C_eff + 1)) := by
        have h1 : ν_d * C_eff ≤ ν_d * (C_eff + 1) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg α_opt) hdenom_pos.le)
        linarith
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at hle
  obtain ⟨ω, hω_pos, hω_cond⟩ := hω_exists
  obtain ⟨real, hA_sa, hB_herm, hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩ :=
    corollary_cont_spec_sheet_prescribed_complete hm hN hM sd hTk hGram hR φ₁_fin d
      μ hsupp u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω_pos.ne' hac_ch hα_pos
      (fun ℓ hℓ => not_not.mp (Nat.find_min hescape hℓ)) (Nat.find_spec hescape) hω_cond
  have hu₁_eq : Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁)) =
      sheetEmbed m N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (matCLM U_plus),
      matCLM_comp]
    congr 1
  have hu₁_norm : ‖Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))‖ = 1 := by
    rw [hu₁_eq, sheetEmbed_norm]
    have hsq : ‖WithLp.toLp 2 φ₁_fin‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct]
      dsimp only [φ₁_fin]
      rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
        bp.blockInclNat_transpose_mul hm, Matrix.one_mulVec, hx₁_unit]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨x₁, χ_fin, ω, real, hA_sa, hB_herm, hx₁_unit, hu₁_norm, hω_pos,
    hΦ_eq, hD_eq, hB_norm, hspecℝ, hweyl, hfred, ?_⟩
  rw [hu₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩

/-- **Theorem 6.1(i) Unconditional Strict-Slack (`α > α_opt`) Variable-Block Continuation (`thm:block-lift`, TeX 353)**:
For ANY nonterminated variable-block Lanczos recurrence (`B_sub j * B_pinv j = 1` for `j < k`) and
ANY strict radius `α > α_opt = ‖E‖` (with ZERO saturation/escape hypotheses!), automatically transfers
the prefix block recurrence from `B_opt` to `B_α`, applies `theorem_block_lift_krylov_reach` and
`terminal_reach_implies_transfer` on a unit terminal direction `χ_fin ∈ ran(Φ_{opt,[m]})`, normalizes
the selected first-block starting direction `x₁`, and certifies the complete fixed-`SheetSpace N`
realization `real : LiftedRealization hM sd T_under Q α` with exact `σ_ess`, Appendix A transformed
AC density, positive AC mass, `u₁ ∉ H_pp`, and complex + real nontermination (hence exact block
Lanczos continuation never terminates, while allowing individual directions to deflate). -/
theorem theorem_block_lift_sheet_strict_alpha {m k N : ℕ}
    (hmk : m = k + 1) (hN : 0 < N) (bp : BlockPartition m)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin bp.total) (Fin (bp.offset k)) ℝ}
    (hTk : ((prefixIncl (bp.offset_le_total k (by omega)))ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin bp.total) ℝ} {R : Matrix (Fin bp.total) (Fin bp.total) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (T_diag : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width j)) ℝ)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ)
    (B_pinv : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width (j + 1))) ℝ)
    (hB_surj : ∀ j : ℕ, j < k → B_sub j * B_pinv j = 1)
    (α : ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (u₀ : Fin sd.s → EuclideanSpace ℝ (Fin N))
    (hu₀_eig : ∀ i, matCLM (sd.proj i) (u₀ i) = u₀ i)
    (hu₀_norm : ∀ i, ‖u₀ i‖ = 1)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail)
    (hac_ch : ∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    let hm : 0 < m := by omega
    let hM : bp.offset k ≤ bp.total := bp.offset_le_total k (by omega)
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let Δ_opt := davisDelta U E hG ‖E‖
    let B_opt := coreMatrix m A + Δ_opt
    let Δ_α := davisDelta U E hG α
    let B_α := coreMatrix m A + Δ_α
    let Φ_opt : EuclideanSpace ℝ (Fin bp.total) →L[ℝ] SheetSpace N := (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    let w_tilde := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    (0 < k →
      B_opt * (U_plus * bp.blockInclNat 0) =
        (U_plus * bp.blockInclNat 0) * T_diag 0 + (U_plus * bp.blockInclNat 1) * B_sub 0) →
    (∀ j : ℕ, j + 1 < k →
      B_opt * (U_plus * bp.blockInclNat (j + 1)) =
        (U_plus * bp.blockInclNat j) * (B_sub j)ᵀ +
        (U_plus * bp.blockInclNat (j + 1)) * T_diag (j + 1) +
        (U_plus * bp.blockInclNat (j + 2)) * B_sub (j + 1)) →
    ‖E‖ < α →
    (α_tail < α ∨
      (α_tail = α ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i))) →
    ∃ (x₁ : Fin (bp.width 0) → ℝ) (χ_fin : Fin m × Fin N → ℝ) (ω : ℝ)
      (real : LiftedRealization hM sd T_under Q α)
      (hA_sa : IsSelfAdjoint (complexifySheetCLM real.op))
      (hB_herm : B_α.IsHermitian),
      let u₁ : SheetSpace N := Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))
      let φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
      let ν_u₁ : Measure ℝ := spectralMeasure (complexifySheetCLM real.op) hA_sa (toComplexSheet u₁)
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      x₁ ⬝ᵥ x₁ = 1 ∧ ‖u₁‖ = 1 ∧ 0 < ω ∧
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧
      (∀ lam ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α) ∧
      weylEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec real.op = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_u₁.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (Real.pi * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_u₁.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_u₁.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_u₁.rnDeriv volume)) Set.univ ∧
      toComplexSheet u₁ ∉ purePointSubspace (complexifySheetCLM real.op) ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (complexifySheetCLM real.op) p (toComplexSheet u₁) ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => ((complexifySheetCLM real.op) ^ n) (toComplexSheet u₁)) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) u₁) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) u₁)) := by
  classical
  intro hm hM U_plus U E hU_plus hG Δ_opt B_opt Δ_α B_α Φ_opt J_opt D_opt w_tilde M_tail
    hrec_0 hrec_succ hα_gt hwidth
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg E) hα_gt
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨_, hΔoptU, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  obtain ⟨_, hΔαU, _, _⟩ := davisDelta_properties hU_iso hG hα_gt.le
  -- `B_α` and `B_opt` agree on every prefix block `j < k` because `blockInclNat j` factors through `prefixIncl hM`!
  have hB_agree : ∀ j : ℕ, j < k →
      B_α * (U_plus * bp.blockInclNat j) = B_opt * (U_plus * bp.blockInclNat j) := by
    intro j hjk
    let P_j : Matrix (Fin (bp.offset k)) (Fin (bp.width j)) ℝ :=
      Matrix.of fun r c => if r.1 = bp.offset j + c.1 then 1 else 0
    have hfac : prefixIncl hM * P_j = bp.blockInclNat j := by
      ext r c
      simp only [Matrix.mul_apply, prefixIncl, P_j, BlockPartition.blockInclNat, Matrix.of_apply]
      by_cases hrc : r.1 = bp.offset j + c.1
      · have hbound : bp.offset j + c.1 < bp.offset k := by
          have h1 : bp.offset j + c.1 < bp.offset j + bp.width j := by omega
          have h2 : bp.offset j + bp.width j = bp.offset (j + 1) :=
            (bp.offset_succ_width (by omega : j < m)).symm
          have h3 : bp.offset (j + 1) ≤ bp.offset k := bp.offset_mono (Nat.succ_le_of_lt hjk)
          omega
        rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
        · simp [hrc]
        · intro t _ ht
          have : r.1 ≠ t.1 := fun h => ht (Fin.ext h.symm)
          simp [this]
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [hrc]
        · intro t _
          by_cases hrt : r.1 = t.1
          · have : t.1 ≠ bp.offset j + c.1 := by omega
            simp [hrt, this]
          · simp [hrt]
    rw [← hfac, ← Matrix.mul_assoc U_plus, show U_plus * prefixIncl hM = U from rfl,
      ← Matrix.mul_assoc B_α, ← Matrix.mul_assoc B_opt]
    have hBU_eq : B_α * U = B_opt * U := by
      dsimp only [B_α, B_opt]; rw [Matrix.add_mul, Matrix.add_mul, hΔαU, hΔoptU]
    rw [hBU_eq]
  have hrec_0' : 0 < k →
      B_α * (U_plus * bp.blockInclNat 0) =
        (U_plus * bp.blockInclNat 0) * T_diag 0 + (U_plus * bp.blockInclNat 1) * B_sub 0 :=
    fun hk => (hB_agree 0 hk).trans (hrec_0 hk)
  have hrec_succ' : ∀ j : ℕ, j + 1 < k →
      B_α * (U_plus * bp.blockInclNat (j + 1)) =
        (U_plus * bp.blockInclNat j) * (B_sub j)ᵀ +
        (U_plus * bp.blockInclNat (j + 1)) * T_diag (j + 1) +
        (U_plus * bp.blockInclNat (j + 2)) * B_sub (j + 1) :=
    fun j hj => (hB_agree (j + 1) hj).trans (hrec_succ j hj)
  -- Pick canonical unit vector `y` in the terminal block `k` and lift to `χ_fin`
  have hwk : 0 < bp.width k := bp.width_pos k
  let y : Fin (bp.width k) → ℝ := Pi.single ⟨0, hwk⟩ 1
  have hy1 : y ⬝ᵥ y = 1 := by simp [y]
  set χ_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat k) *ᵥ y
  have hpref_orth : (prefixIncl hM)ᵀ * bp.blockInclNat k = 0 := by
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, BlockPartition.blockInclNat,
      Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r.1 = c.1
    · have hc := c.2
      have h2 : c.1 ≠ bp.offset k + d.1 := by omega
      simp [h1, h2]
    · simp [h1]
  have hUχ : Uᵀ *ᵥ χ_fin = 0 := by
    dsimp only [U, χ_fin]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      hpref_orth, Matrix.zero_mulVec]
  have hχ_unit : χ_fin ⬝ᵥ χ_fin = 1 := by
    dsimp only [χ_fin]
    rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      bp.blockInclNat_transpose_mul (by omega : k < m), Matrix.one_mulVec, hy1]
  have hreach := theorem_block_lift_krylov_reach k hmk bp B_α U_plus T_diag B_sub B_pinv
    hB_surj hrec_0' hrec_succ' k le_rfl y
  obtain ⟨d₀, x₀, hx₀_ne⟩ :=
    terminal_reach_implies_transfer B_α (U_plus * bp.blockInclNat 0) χ_fin hχ_unit hreach
  have hx₀_nz : x₀ ≠ 0 := by intro h0; subst h0; simp at hx₀_ne
  have hx₀_sq_pos : 0 < x₀ ⬝ᵥ x₀ := by
    rw [dotProduct_self_eq_sum_sq]
    have hnn : 0 ≤ ∑ i, x₀ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx₀_nz (funext fun i => ?_))
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x₀ j))).mp h0 i
      (Finset.mem_univ i))
  set r₀ : ℝ := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀_sq_pos
  set x₁ : Fin (bp.width 0) → ℝ := r₀⁻¹ • x₀
  have hx₁_unit : x₁ ⬝ᵥ x₁ = 1 := by
    dsimp only [x₁]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r₀ ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt hx₀_sq_pos.le
    field_simp [hr₀_pos.ne']; linarith
  set φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
  have hescape : ∃ d₁ : ℕ, χ_fin ⬝ᵥ ((B_α ^ d₁) *ᵥ φ₁_fin) ≠ 0 := by
    refine ⟨d₀, ?_⟩
    have hscale : χ_fin ⬝ᵥ ((B_α ^ d₀) *ᵥ φ₁_fin) =
        r₀⁻¹ * (χ_fin ⬝ᵥ ((B_α ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀))) := by
      dsimp only [φ₁_fin, x₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hscale]
    exact mul_ne_zero (inv_pos.mpr hr₀_pos).ne' hx₀_ne
  set c_α : ℝ := 1 - ‖E‖ ^ 2 / α ^ 2
  have hc_α_pos : 0 < c_α := by
    dsimp only [c_α]
    rw [sub_pos, div_lt_one (sq_pos_of_pos hα_pos)]
    exact pow_lt_pow_left₀ hα_gt (norm_nonneg E) two_ne_zero
  have hω_exists : ∃ ω : ℝ, 0 < ω ∧
      ((α_tail < α ∧ ω ^ 2 ≤ α * (α - α_tail) * c_α) ∨
       (α_tail = α ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
         (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
           Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
           ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
         ω ^ 2 * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α ^ 2 * c_α)) := by
    rcases hwidth with hlt | ⟨heq, C_μ, hC_nn, hC_mom⟩
    · refine ⟨Real.sqrt (α * (α - α_tail) * c_α),
        Real.sqrt_pos.mpr (mul_pos (mul_pos hα_pos (sub_pos.mpr hlt)) hc_α_pos), Or.inl ⟨hlt, ?_⟩⟩
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hα_pos.le (sub_pos.mpr hlt).le) hc_α_pos.le)]
    · set C_eff : ℝ := ∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i
      have hC_eff_nn : 0 ≤ C_eff := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hC_nn i)
      refine ⟨Real.sqrt (α ^ 2 * c_α / (C_eff + 1)),
        Real.sqrt_pos.mpr (div_pos (mul_pos (sq_pos_of_pos hα_pos) hc_α_pos) (by linarith)),
        Or.inr ⟨heq, C_μ, hC_nn, hC_mom, ?_⟩⟩
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _) hc_α_pos.le) (by linarith))]
      have hdenom_pos : 0 < C_eff + 1 := by linarith
      have hle : α ^ 2 * c_α / (C_eff + 1) * C_eff ≤ α ^ 2 * c_α / (C_eff + 1) * (C_eff + 1) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg (mul_nonneg (sq_nonneg α) hc_α_pos.le) hdenom_pos.le)
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at hle
  obtain ⟨ω, hω_pos, hω_cond⟩ := hω_exists
  obtain ⟨real, hA_sa, hB_herm, hΦ_eq, hD_eq, hspecℝ, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩ :=
    corollary_cont_spec_sheet_strict_alpha_complete hm hN hM sd hTk hGram hR α χ_fin φ₁_fin
      μ hsupp u₀ hu₀_eig hu₀_norm ξ hξ hαt_pos hω_pos.ne' hac_ch hα_gt hUχ hχ_unit hescape hω_cond
  have hu₁_eq : Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁)) =
      sheetEmbed m N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (matCLM U_plus),
      matCLM_comp]
    congr 1
  have hu₁_norm : ‖Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))‖ = 1 := by
    rw [hu₁_eq, sheetEmbed_norm]
    have hsq : ‖WithLp.toLp 2 φ₁_fin‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct]
      dsimp only [φ₁_fin]
      rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
        bp.blockInclNat_transpose_mul hm, Matrix.one_mulVec, hx₁_unit]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨x₁, χ_fin, ω, real, hA_sa, hB_herm, hx₁_unit, hu₁_norm, hω_pos,
    hΦ_eq, hD_eq, hspecℝ, hweyl, hfred, ?_⟩
  rw [hu₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpolyℂ, hliℂ, hpolyℝ, hliℝ, hinfℝ⟩

end TrajectoryAssemblyTheorems

end

end BackwardError
