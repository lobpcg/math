module

public import BackwardError.SpectralMeasure
public import BackwardError.BorelBoundary
public import BackwardError.BlockLanczos

/-!
# Stage 2: Exact Coupled AC Spectral Density and Nontermination on Prescribed-Measure Channels

Combining:
- `BackwardError.ChannelModel` (unified complex prescribed-measure channel operator `A_coup`,
  exact norm `α_opt`, exact `k`-step Lanczos prefix, exact essential spectrum `σ_ess`, upper-half-plane
  Sherman–Morrison resolvent formula, and minimal-escape transfer zero finiteness),
- `BackwardError.SpectralMeasure` (Borel spectral measure `ν_φ = spectralMeasure A_coup hA_sa φ`,
  exact resolvent Borel-transform identity, pure-point singularity, and positive-AC-density
  pure-point exclusion + Lanczos nontermination), and
- `BackwardError.BorelBoundary` (vertical imaginary-part Poisson boundary limit, affine-weighted
  sum Radon–Nikodym formula, and Cayley–Fatou–Jensen a.e. finite vertical real-part Borel limit),

this module completes Stage 2 in pure stock Mathlib (zero external library dependencies):

1. **`channelModel_coupled_ac_density_formula`**: on the exact same prescribed-measure coupled
   operator `A_coup` with arbitrary atom-free probability measures `{dμ_i}` on `[-1, 1]` (permitting
   arbitrary singular-continuous components), proves the exact Appendix A transformed AC density
   formula
   `(ν_φ.rnDeriv volume λ).toReal = (ω² φ_1(λ)² w̃(λ)) / ((1 - ω² φ_2(λ) m(λ))² + (π ω² φ_2(λ) w̃(λ))²)`
   with `> 0` a.e. on `{w̃ > 0}`, positive AC spectral mass, `φ_ch ∉ purePointSubspace A_coup`, and
   exact Lanczos nontermination (`∀ p ≠ 0, p(A_coup) φ_ch ≠ 0` and linear independence of the
   Krylov orbit).
2. **`corollary_cont_spec_coupled_ac_density_and_nontermination`**: full end-to-end certification of
   Corollary 3.3(ii) (`cor:cont-spec`, eq. (3.3), Appendix A pp. 19–20) at the exact minimal norm
   `α = α_opt` (both sub-critical tail width `0 < α_tail < α_opt` and full width `α_tail = α_opt`
   under finite prescribed-measure endpoint inverse moments `C_eff = ∑ ξ_i² C_{μ_i}`).
3. **`corollary_cont_spec_strict_alpha_ac_density_and_nontermination`**: full end-to-end
   certification of Corollary 3.3(ii)'s strict-`α > α_opt` restoration (`Δ_α`, `c_α = 1 - α_opt² / α² > 0`,
   arbitrary unit `χ_fin ∈ H_rem`, including `φ_m`) on the exact same prescribed-measure channel model.
4. **`theorem_block_lift_coupled_ac_density_and_nontermination`**: full end-to-end variable-block
   counterpart for Theorem 6.1(i) (`thm:block-lift`), extracting a unit first-block vector
   `u₁ ∈ ran(Φ_{opt,[1]})` via `theorem_block_lift_krylov_reach` and proving exact norm `α_opt`,
   exact `k`-step block Lanczos prefix, exact essential spectrum, exact transformed AC density
   formula, `u₁_ch ∉ purePointSubspace A_coup`, and block Lanczos nontermination on that same
   coupled operator.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal ComplexConjugate Real Topology
open MeasureTheory ContinuousLinearMap Filter Set

namespace BackwardError

noncomputable section

section TailMeasureAndFiniteResolvent

/-- Global `CompleteSpace` instance for `ChannelSpace m N μ`. -/
instance channelSpace_complete_inst {m N s : ℕ} (μ : Fin s → Measure ℝ) :
    CompleteSpace (ChannelSpace m N μ) :=
  channelSpace_complete μ

/-- Convert symmetric inner-product self-adjointness to `IsSelfAdjoint T` on a complex Hilbert space. -/
lemma isSelfAdjoint_of_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) :
    IsSelfAdjoint T := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext1 x
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hT_sa]

/-- Total pushed-forward tail measure
`μ_tot = ∑ i, (ξ i)^2 • (μ i).map (fun t => lam_i i + α_tail * t)`. -/
def channelTailMeasure {s : ℕ} (lam_i ξ : Fin s → ℝ) (μ : Fin s → Measure ℝ) (α_tail : ℝ) :
    Measure ℝ :=
  ∑ i : Fin s, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t : ℝ => lam_i i + α_tail * t)

/-- Aggregate prescribed-measure AC tail density
`w̃(λ) = ∑ i, (ξ i)^2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((λ - lam_i i) / α_tail)).toReal`. -/
def channelTailDensity {s : ℕ} (lam_i ξ : Fin s → ℝ) (μ : Fin s → Measure ℝ) (α_tail : ℝ)
    (lam : ℝ) : ℝ :=
  ∑ i : Fin s, (ξ i) ^ 2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((lam - lam_i i) / α_tail)).toReal

lemma channelTailMeasure_isFinite {s : ℕ} (lam_i ξ : Fin s → ℝ) (μ : Fin s → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (α_tail : ℝ) :
    IsFiniteMeasure (channelTailMeasure lam_i ξ μ α_tail) := by
  have hfin : ∀ S : Finset (Fin s),
      IsFiniteMeasure (∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) •
        (μ i).map (fun t : ℝ => lam_i i + α_tail * t)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp; infer_instance
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : IsFiniteMeasure (ENNReal.ofReal ((ξ a) ^ 2) •
          (μ a).map (fun t : ℝ => lam_i a + α_tail * t)) := ⟨by
        rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
          Set.preimage_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ a) Set.univ)⟩
      exact inferInstance
  exact hfin Finset.univ

/-- Exact identification of the channel tail Borel transform `M_tail(z)` with the Borel transform
of the single finite pushed-forward measure `channelTailMeasure lam_i ξ μ α_tail`. -/
lemma channelTail_borelTransform_eq {s : ℕ} (lam_i ξ : Fin s → ℝ) (μ : Fin s → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (α_tail : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (∑ i : Fin s, (((ξ i) ^ 2 : ℝ) : ℂ) *
      ∫ t : ℝ, (((lam_i i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)) =
    ∫ u : ℝ, ((u : ℂ) - z)⁻¹ ∂(channelTailMeasure lam_i ξ μ α_tail) := by
  let f : ℝ → ℂ := fun u => ((u : ℂ) - z)⁻¹
  have hf_cont : Continuous f := by
    dsimp only [f]
    have hne : ∀ u : ℝ, (u : ℂ) - z ≠ 0 := fun u h0 => by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
      exact hz.ne' him
    fun_prop (disch := assumption)
  have hf_int : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hf_cont.aestronglyMeasurable z.im⁻¹ (Eventually.of_forall fun u => by
      dsimp only [f]
      rw [norm_inv]
      refine inv_anti₀ hz ?_
      have h := Complex.abs_im_le_norm ((u : ℂ) - z)
      simpa [Complex.sub_im, Complex.ofReal_im, abs_of_pos hz] using h)
  have hsum : ∀ (S : Finset (Fin s)),
      (∑ i ∈ S, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((lam_i i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)) =
      ∫ u : ℝ, f u ∂(∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) •
        (μ i).map (fun t : ℝ => lam_i i + α_tail * t)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      set ν₁ : Measure ℝ := ENNReal.ofReal ((ξ a) ^ 2) • (μ a).map (fun t : ℝ => lam_i a + α_tail * t)
      set ν₂ : Measure ℝ := ∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t : ℝ => lam_i i + α_tail * t)
      have hfin₁ : IsFiniteMeasure ν₁ := ⟨by
        dsimp only [ν₁]
        rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
          Set.preimage_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ a) Set.univ)⟩
      have hfin₂ : IsFiniteMeasure ν₂ := by
        dsimp only [ν₂]
        clear ih hfin₁ ν₁ ν₂ ha a
        induction S using Finset.induction_on with
        | empty => simp; infer_instance
        | insert b S' hb ihS =>
          rw [Finset.sum_insert hb]
          have hb_fin : IsFiniteMeasure (ENNReal.ofReal ((ξ b) ^ 2) •
              (μ b).map (fun t : ℝ => lam_i b + α_tail * t)) := ⟨by
            rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
              Set.preimage_univ]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ b) Set.univ)⟩
          exact inferInstance
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (hf_int ν₁) (hf_int ν₂), ← ih]
      congr 1
      dsimp only [ν₁]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
      congr 1
      symm
      exact integral_map (by fun_prop) hf_cont.aestronglyMeasurable
  exact hsum Finset.univ

/-- If at least one active channel (`ξ i ≠ 0`) carries positive absolutely continuous density on a
positive-Lebesgue-measure set, then `{λ | 0 < channelTailDensity lam_i ξ μ α_tail λ}` has strictly
positive Lebesgue measure. -/
lemma pos_volume_channelTailDensity_of_ac_pos {s : ℕ} (lam_i ξ : Fin s → ℝ)
    (μ : Fin s → Measure ℝ) {α_tail : ℝ} (hα : 0 < α_tail)
    (hac : ∃ i : Fin s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) :
    0 < volume {lam : ℝ | 0 < channelTailDensity lam_i ξ μ α_tail lam} := by
  obtain ⟨i₀, hξ₀, hvol₀⟩ := hac
  let E₀ : Set ℝ := {t : ℝ | 0 < ((μ i₀).rnDeriv volume t).toReal}
  let g : ℝ → ℝ := fun lam => (lam - lam_i i₀) / α_tail
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv (μ i₀) volume).ennreal_toReal
  have hsub : g ⁻¹' E₀ ⊆ {lam : ℝ | 0 < channelTailDensity lam_i ξ μ α_tail lam} := by
    intro lam hlam
    show 0 < ∑ i : Fin s, (ξ i) ^ 2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((lam - lam_i i) / α_tail)).toReal
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_pos.mpr hα).le) ENNReal.toReal_nonneg
    · exact mul_pos (mul_pos (sq_pos_of_ne_zero hξ₀) (inv_pos.mpr hα)) hlam
  have hmap_g : Measure.map g (volume : Measure ℝ) = ENNReal.ofReal α_tail • (volume : Measure ℝ) := by
    have hg_eq : g = (fun x : ℝ => α_tail⁻¹ * x) ∘ (fun lam : ℝ => lam + (-lam_i i₀)) := by
      ext lam; dsimp only [g, Function.comp_apply]; ring
    rw [hg_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
      (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-lam_i i₀)).map_eq]
    have hmul : Measure.map (fun x : ℝ => α_tail⁻¹ * x) (volume : Measure ℝ) =
        ENNReal.ofReal |(α_tail⁻¹)⁻¹| • (volume : Measure ℝ) := by
      simpa using Real.map_volume_mul_left (inv_pos.mpr hα).ne'
    rw [hmul, inv_inv, abs_of_pos hα]
  have hpre_pos : 0 < volume (g ⁻¹' E₀) := by
    rw [← Measure.map_apply (by fun_prop : Measurable g) hE₀_meas, hmap_g,
      smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hα).ne' hvol₀.ne'
  exact lt_of_lt_of_le hpre_pos (measure_mono hsub)

/-- Spectral resolvent expansion on the finite block of `channelUncoupledOp`:
for ANY real symmetric `B_fin = coreMatrix m A + Δ_fin`, ANY real vectors `u, v : Fin m × Fin N → ℝ`,
and ANY left inverse `R_unc` of `A_unc - z • 1` at `z` with `z.im ≠ 0`,
`⟪channelFinEmbed m N μ u, R_unc (channelFinEmbed m N μ v)⟫_ℂ` equals the exact finite-part
spectral sum `∑ j, (((b j ⬝ᵥ u) * (b j ⬝ᵥ v) : ℝ) : ℂ) / ((eig j : ℂ) - z)`. -/
lemma channelUncoupled_finEmbed_resolvent_spectral {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (B_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (hB : B_fin.IsHermitian)
    (μ : Fin sd.s → Measure ℝ) (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (α_tail : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {R_unc : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ}
    (hR_left : R_unc.comp (channelUncoupledOp sd B_fin μ hsupp α_tail - z • 1) = 1)
    (u v : Fin m × Fin N → ℝ) :
    ⟪channelFinEmbed m N μ u, R_unc (channelFinEmbed m N μ v)⟫_ℂ =
      ∑ j : Fin m × Fin N,
        ((((hB.eigenvectorBasis j).ofLp ⬝ᵥ u) * ((hB.eigenvectorBasis j).ofLp ⬝ᵥ v) : ℝ) : ℂ) /
          ((hB.eigenvalues j : ℂ) - z) := by
  let b := hB.eigenvectorBasis
  let eig := hB.eigenvalues
  let A_unc := channelUncoupledOp sd B_fin μ hsupp α_tail
  have heig_ne : ∀ j : Fin m × Fin N, (eig j : ℂ) - z ≠ 0 := fun j h0 => by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hz him
  have hAunc_eig : ∀ j : Fin m × Fin N,
      (A_unc - z • 1) (channelFinEmbed m N μ (b j).ofLp) =
        ((eig j : ℂ) - z) • channelFinEmbed m N μ (b j).ofLp := fun j => by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change matCLMℂ B_fin (toComplexVec (b j).ofLp) - z • toComplexVec (b j).ofLp =
        ((eig j : ℂ) - z) • toComplexVec (b j).ofLp
      rw [matCLMℂ_apply_toComplexVec, hB.mulVec_eigenvectorBasis j]
      ext p
      dsimp only [eig, b]
      simp [toComplexVec_apply, sub_mul]
    · change channelTailOp sd μ hsupp α_tail 0 - z • (0 : ChannelTail μ) =
        ((eig j : ℂ) - z) • (0 : ChannelTail μ)
      simp
  have hR_eig : ∀ j : Fin m × Fin N,
      R_unc (channelFinEmbed m N μ (b j).ofLp) =
        (((eig j : ℂ) - z)⁻¹) • channelFinEmbed m N μ (b j).ofLp := fun j => by
    have h1 := congrArg (fun f => f (channelFinEmbed m N μ (b j).ofLp)) hR_left
    change R_unc ((A_unc - z • 1) (channelFinEmbed m N μ (b j).ofLp)) =
      channelFinEmbed m N μ (b j).ofLp at h1
    rw [hAunc_eig j, map_smul] at h1
    have h2 := congrArg (fun x => (((eig j : ℂ) - z)⁻¹) • x) h1
    rw [smul_smul, inv_mul_cancel₀ (heig_ne j), one_smul] at h2
    exact h2
  have hv_repr : channelFinEmbed m N μ v =
      ∑ j : Fin m × Fin N, (((b j).ofLp ⬝ᵥ v : ℝ) : ℂ) • channelFinEmbed m N μ (b j).ofLp := by
    have hr := b.sum_repr' (WithLp.toLp 2 v)
    have hval := congrArg WithLp.ofLp hr
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change toComplexVec v = (WithLp.ofLp (∑ j : Fin m × Fin N,
        (((b j).ofLp ⬝ᵥ v : ℝ) : ℂ) • channelFinEmbed m N μ (b j).ofLp)).1
      rw [WithLp.ofLp_sum, Prod.fst_sum]
      ext p
      have hp := congrFun hval p
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hp
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hp
      rw [toComplexVec_apply, ← hp, Complex.ofReal_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [WithLp.ofLp_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, channelFinEmbed,
        toComplexVec_apply, Complex.ofReal_mul, dotProduct_comm]
    · change (0 : ChannelTail μ) = (WithLp.ofLp (∑ j : Fin m × Fin N,
        (((b j).ofLp ⬝ᵥ v : ℝ) : ℂ) • channelFinEmbed m N μ (b j).ofLp)).2
      rw [WithLp.ofLp_sum, Prod.snd_sum]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      change (((b j).ofLp ⬝ᵥ v : ℝ) : ℂ) • (0 : ChannelTail μ) = 0
      rw [smul_zero]
  rw [hv_repr, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hR_eig j, inner_smul_right, inner_smul_right]
  have hinner_b : ⟪channelFinEmbed m N μ u, channelFinEmbed m N μ (b j).ofLp⟫_ℂ =
      (((b j).ofLp ⬝ᵥ u : ℝ) : ℂ) := by
    simp only [channelFinEmbed, WithLp.prod_inner_apply, inner_zero_right, add_zero,
      PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
      dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hinner_b]
  push_cast; ring

/-- Off the finite eigenvalue set `{hB.eigenvalues j}`, the spectral resolvent sum converges
vertically as `y ↓ 0` to its real value `∑ j, c j / (eig j - lam)`. -/
lemma finite_spectral_sum_tendsto_real {ι : Type*} [Fintype ι] (eig c : ι → ℝ) {lam : ℝ}
    (hlam : ∀ j : ι, eig j ≠ lam) :
    Tendsto (fun y : ℝ => ∑ j : ι, (c j : ℂ) / ((eig j : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (((∑ j : ι, c j / (eig j - lam) : ℝ) : ℂ))) := by
  rw [Complex.ofReal_sum]
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  have hne_r : eig j - lam ≠ 0 := sub_ne_zero.mpr (hlam j)
  have hne_c : (eig j : ℂ) - (lam : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hne_r
  have hden : Tendsto (fun y : ℝ => (eig j : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ((eig j : ℂ) - (lam : ℂ))) := by
    have hy0 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h1 := (tendsto_const_nhds (x := (eig j : ℂ))).sub
      ((tendsto_const_nhds (x := (lam : ℂ))).add (hy0.mul (tendsto_const_nhds (x := Complex.I))))
    simpa only [zero_mul, add_zero] using h1
  have hdiv : Tendsto (fun y : ℝ => (c j : ℂ) / ((eig j : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 ((c j : ℂ) / ((eig j : ℂ) - (lam : ℂ)))) :=
    (tendsto_const_nhds (x := (c j : ℂ))).div hden hne_c
  simpa only [Complex.ofReal_div, Complex.ofReal_sub] using hdiv

/-- General `[Fintype ι]` version of real-zero finiteness for the finite-part spectral transfer
function `φ_1(z) = ∑ j, c_j / (eig_j - z)` under minimal escape degree `d`. -/
lemma finite_real_zeros_of_min_escape {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B_opt : Matrix ι ι ℝ} (hB : B_opt.IsHermitian)
    (χ_fin φ_fin : ι → ℝ) (d : ℕ)
    (hprev : ∀ ℓ : ℕ, ℓ < d → χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0)
    (hν_ne : χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0) :
    let eig : ι → ℝ := hB.eigenvalues
    let c : ι → ℝ := fun j =>
      ((hB.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) * ((hB.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)
    let φ_1 : ℂ → ℂ := fun z => ∑ j : ι, (c j : ℂ) / ((eig j : ℂ) - z)
    Set.Finite {r : ℝ | φ_1 (r : ℂ) = 0} := by
  intro eig c φ_1
  let b := hB.eigenvectorBasis
  have hmom : ∀ ℓ : ℕ, ∑ j : ι, c j * (eig j) ^ ℓ = χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) := by
    intro ℓ
    have heig_vec : ∀ j : ι, B_opt *ᵥ (b j).ofLp = eig j • (b j).ofLp := fun j =>
      hB.mulVec_eigenvectorBasis j
    have heig_pow : ∀ j : ι, (B_opt ^ ℓ) *ᵥ (b j).ofLp = (eig j) ^ ℓ • (b j).ofLp := by
      intro j
      induction ℓ with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig_vec j, smul_smul,
          pow_succ, mul_comm (eig j ^ k)]
    have hrepr : φ_fin = ∑ j : ι, ((b j).ofLp ⬝ᵥ φ_fin) • (b j).ofLp := by
      have hr := b.sum_repr' (WithLp.toLp 2 φ_fin)
      have hval := congrArg WithLp.ofLp hr
      ext p
      have hp := congrFun hval p
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hp
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hp
      rw [Finset.sum_apply, ← hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct_comm]
    conv_rhs => rw [hrepr]
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, heig_pow j, smul_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm χ_fin (b j).ofLp]
    dsimp only [c]; ring
  have hpart2 : Tendsto (fun r : ℝ => (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ)) atTop
      (𝓝 (-((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))) := by
    set Rmax : ℝ := (∑ j : ι, |eig j|) + 1
    have hRmax_pos : 0 < Rmax := by dsimp only [Rmax]; positivity
    have heig_lt : ∀ j : ι, |eig j| < Rmax := fun j => by
      have hle : |eig j| ≤ ∑ i : ι, |eig i| :=
        Finset.single_le_sum (f := fun i : ι => |eig i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [Rmax]; linarith
    have hexpand : ∀ᶠ r : ℝ in atTop,
        (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ) =
          -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ) +
          ∑ j : ι, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := by
      filter_upwards [eventually_gt_atTop Rmax] with r hr
      have hgeom : ∀ j : ι,
          (r : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ)) =
            -(∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
            (eig j : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ)) := by
        intro j
        have hne : (eig j : ℂ) - (r : ℂ) ≠ 0 := by
          intro h0
          have heq : eig j = r := Complex.ofReal_injective (sub_eq_zero.mp h0)
          linarith [le_abs_self (eig j), heig_lt j]
        have htele : ((eig j : ℂ) - (r : ℂ)) *
            (∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) =
            (eig j : ℂ) ^ (d + 1) - (r : ℂ) ^ (d + 1) := by
          clear hne hr hprev hν_ne hmom
          induction d with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add]
            have hshift : ∑ ℓ ∈ Finset.range (k + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (k + 1 - ℓ) =
                (r : ℂ) * ∑ ℓ ∈ Finset.range (k + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (k - ℓ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              have hexp : k + 1 - ℓ = (k - ℓ) + 1 := by omega
              rw [hexp, pow_succ']; ring
            rw [hshift, ← mul_assoc, mul_comm ((eig j : ℂ) - (r : ℂ)) (r : ℂ), mul_assoc, ih]
            simp only [Nat.sub_self, pow_zero, mul_one]; ring
        field_simp [hne]
        linear_combination htele
      dsimp only [φ_1]
      rw [Finset.mul_sum]
      have hterm : ∀ j : ι,
          (r : ℂ) ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - (r : ℂ))) =
            -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
            ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := fun j => by
        calc (r : ℂ) ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - (r : ℂ)))
            = (c j : ℂ) * ((r : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ))) := by ring
          _ = (c j : ℂ) * (-(∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
                (eig j : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ))) := by rw [hgeom j]
          _ = -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
                ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := by
                rw [mul_add, mul_neg, Finset.mul_sum]
                congr 1
                · congr 1; refine Finset.sum_congr rfl fun ℓ _ => by ring
                · dsimp only [c]; push_cast; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · simp only [Nat.sub_self, pow_zero, mul_one]
        congr 1
        have hm := hmom d
        rw [← hm]; push_cast; rfl
      · intro ℓ hℓ
        have hlt : ℓ < d := Finset.mem_range.mp hℓ
        have hfactor : ∑ j : ι, (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ) =
            (∑ j : ι, (c j : ℂ) * (eig j : ℂ) ^ ℓ) * (r : ℂ) ^ (d - ℓ) :=
          (Finset.sum_mul _ _ _).symm
        rw [hfactor]
        have h0 : ∑ j : ι, (c j : ℂ) * (eig j : ℂ) ^ ℓ = 0 := by
          have hm := hmom ℓ
          rw [hprev ℓ hlt] at hm
          exact_mod_cast hm
        rw [h0, zero_mul]
    have hrem_zero : Tendsto (fun r : ℝ =>
        ∑ j : ι, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ))) atTop (𝓝 0) := by
      have hfin : ∀ s : Finset ι, Tendsto (fun r : ℝ =>
          ∑ j ∈ s, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ))) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha_tend : Tendsto (fun r : ℝ =>
              ((c a * (eig a) ^ (d + 1) : ℝ) : ℂ) / ((eig a : ℂ) - (r : ℂ))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
              (show Tendsto (fun r : ℝ => |c a * (eig a) ^ (d + 1)| * (r - Rmax)⁻¹) atTop (𝓝 0) by
                have hinv : Tendsto (fun r : ℝ => (r - Rmax)⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
                simpa only [mul_zero] using (tendsto_const_nhds (x := |c a * (eig a) ^ (d + 1)|)).mul hinv)
            filter_upwards [eventually_gt_atTop Rmax] with r hr
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) ?_) (abs_nonneg _)
            have hlt := heig_lt a
            have hle : r - Rmax ≤ r - eig a := by linarith [le_abs_self (eig a)]
            calc r - Rmax ≤ r - eig a := hle
              _ = |r - eig a| := (abs_of_pos (by linarith)).symm
              _ = |eig a - r| := abs_sub_comm _ _
          have hadd := ha_tend.add ih
          rw [add_zero] at hadd
          exact hadd.congr fun r => (Finset.sum_insert ha).symm
      exact hfin Finset.univ
    have hlim := (tendsto_const_nhds (x := -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))).add hrem_zero
    rw [add_zero] at hlim
    exact hlim.congr' (hexpand.mono fun _ h => h.symm)
  let P : Polynomial ℂ :=
    ∑ j : ι, Polynomial.C (c j : ℂ) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)
  let Q : Polynomial ℂ := ∏ i : ι, (Polynomial.C (eig i : ℂ) - Polynomial.X)
  have hPQ : ∀ z : ℂ, (∀ j : ι, (eig j : ℂ) ≠ z) → P.eval z = Q.eval z * φ_1 z := by
    intro z hne
    dsimp only [P, Q, φ_1]
    change Polynomial.evalRingHom z
        (∑ j : ι, Polynomial.C (c j : ℂ) *
          ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)) = _
    rw [map_sum, Polynomial.eval_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Polynomial.C (c j : ℂ) *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)).eval z = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod : (∏ i : ι, (Polynomial.C (eig i : ℂ) - Polynomial.X).eval z) =
        ((eig j : ℂ) - z) *
          ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X).eval z := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp
    rw [hprod]
    have hnej : (eig j : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hne j)
    field_simp [hnej]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hφ_ev : ∀ᶠ r : ℝ in atTop, φ_1 (r : ℂ) = 0 := by
      set Rmax : ℝ := (∑ j : ι, |eig j|) + 1
      filter_upwards [eventually_gt_atTop Rmax] with r hr
      have hne : ∀ j : ι, (eig j : ℂ) ≠ (r : ℂ) := fun j h0 => by
        have heq := Complex.ofReal_injective h0
        have hle : |eig j| ≤ ∑ i : ι, |eig i| :=
          Finset.single_le_sum (f := fun i : ι => |eig i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [le_abs_self (eig j)]
      have hQne : Q.eval (r : ℂ) ≠ 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j _
        simpa using sub_ne_zero.mpr (hne j)
      have h := hPQ (r : ℂ) hne
      rw [hP0, Polynomial.eval_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hQne
    have hzero : Tendsto (fun r : ℝ => (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hφ_ev.mono fun r hr => by dsimp only; rw [hr, mul_zero])
    have heq0 := tendsto_nhds_unique hpart2 hzero
    have hne0 : -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν_ne)
    exact hne0 heq0
  have hsub : {r : ℝ | φ_1 (r : ℂ) = 0} ⊆
      (Set.range eig) ∪ ((Complex.ofReal) ⁻¹' (P.roots.toFinset : Set ℂ)) := by
    intro r hr
    by_cases hex : ∃ j : ι, eig j = r
    · exact Or.inl hex
    · right
      push Not at hex
      have hne : ∀ j : ι, (eig j : ℂ) ≠ (r : ℂ) := fun j h0 =>
        hex j (Complex.ofReal_injective h0)
      have hP0 : P.eval (r : ℂ) = 0 := by
        rw [hPQ (r : ℂ) hne, hr, mul_zero]
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hP0
  refine ((Set.finite_range eig).union ?_).subset hsub
  exact (P.roots.toFinset.finite_toSet).preimage Complex.ofReal_injective.injOn

/-- **Exact Appendix A Line 519 Sherman–Morrison Imaginary-Part Limit**:
If `f₀ y → (r₀ : ℂ)`, `f₁ y → (a : ℂ)`, `f₂ y → (b : ℂ)`, `(M y).re → m`, and
`π⁻¹ * (M y).im → w` with `0 < w`, then as `y ↓ 0`:
`π⁻¹ * (f₀ y + ω² (f₁ y)² M y / (1 - ω² f₂ y M y)).im → (ω² a² w) / ((1 - ω² b m)² + (π ω² b w)²)`. -/
lemma complex_shermanMorrison_im_limit {f₀ f₁ f₂ M : ℝ → ℂ} {r₀ a b m w ω : ℝ}
    (hw : 0 < w)
    (hf₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 (r₀ : ℂ)))
    (hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 (a : ℂ)))
    (hf₂ : Tendsto f₂ (𝓝[>] 0) (𝓝 (b : ℂ)))
    (hM_re : Tendsto (fun y : ℝ => (M y).re) (𝓝[>] 0) (𝓝 m))
    (hM_im : Tendsto (fun y : ℝ => π⁻¹ * (M y).im) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun y : ℝ =>
      π⁻¹ * (f₀ y + (ω : ℂ) ^ 2 * (f₁ y) ^ 2 * M y / (1 - (ω : ℂ) ^ 2 * f₂ y * M y)).im)
      (𝓝[>] 0)
      (𝓝 ((ω ^ 2 * a ^ 2 * w) /
        ((1 - ω ^ 2 * b * m) ^ 2 + (π * ω ^ 2 * b * w) ^ 2))) := by
  have hM_im' : Tendsto (fun y : ℝ => (M y).im) (𝓝[>] 0) (𝓝 (π * w)) := by
    have h1 := hM_im.const_mul π
    refine h1.congr fun y => ?_
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
  let M_lim : ℂ := (m : ℂ) + ((π * w : ℝ) : ℂ) * Complex.I
  have hM_lim : Tendsto M (𝓝[>] 0) (𝓝 M_lim) := by
    have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hM_re
    have him_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hM_im').mul
      (tendsto_const_nhds (x := Complex.I))
    exact (hre_c.add him_c).congr fun y => Complex.re_add_im (M y)
  let D_lim : ℂ := 1 - (ω : ℂ) ^ 2 * (b : ℂ) * M_lim
  have hD_re : D_lim.re = 1 - ω ^ 2 * b * m := by
    dsimp only [D_lim, M_lim]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_im,
      Complex.add_im, sq, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  have hD_im : D_lim.im = -(π * ω ^ 2 * b * w) := by
    dsimp only [D_lim, M_lim]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      sq, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
    ring
  have hD_normSq : Complex.normSq D_lim = (1 - ω ^ 2 * b * m) ^ 2 + (π * ω ^ 2 * b * w) ^ 2 := by
    rw [Complex.normSq_apply, hD_re, hD_im]
    ring
  have hD_pos : 0 < Complex.normSq D_lim := by
    rw [hD_normSq]
    by_cases hwb : ω ^ 2 * b = 0
    · have h0 : π * ω ^ 2 * b * w = 0 := by
        rw [show π * ω ^ 2 * b * w = π * (ω ^ 2 * b) * w by ring, hwb]; ring
      rw [hwb, h0]; norm_num
    · have h2 : π * ω ^ 2 * b * w ≠ 0 := by
        have : π * ω ^ 2 * b * w = π * (ω ^ 2 * b) * w := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero Real.pi_pos.ne' hwb) hw.ne'
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  have hD_ne : D_lim ≠ 0 := Complex.normSq_pos.mp hD_pos
  have hnum_lim : Tendsto (fun y : ℝ => (ω : ℂ) ^ 2 * (f₁ y) ^ 2 * M y) (𝓝[>] 0)
      (𝓝 ((ω : ℂ) ^ 2 * (a : ℂ) ^ 2 * M_lim)) :=
    ((tendsto_const_nhds.mul (hf₁.pow 2)).mul hM_lim)
  have hden_lim : Tendsto (fun y : ℝ => 1 - (ω : ℂ) ^ 2 * f₂ y * M y) (𝓝[>] 0) (𝓝 D_lim) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hf₂).mul hM_lim)
  have htot : Tendsto (fun y : ℝ =>
      f₀ y + (ω : ℂ) ^ 2 * (f₁ y) ^ 2 * M y / (1 - (ω : ℂ) ^ 2 * f₂ y * M y)) (𝓝[>] 0)
      (𝓝 ((r₀ : ℂ) + (ω : ℂ) ^ 2 * (a : ℂ) ^ 2 * M_lim / D_lim)) :=
    hf₀.add (hnum_lim.div hden_lim hD_ne)
  have him_tot := (Complex.continuous_im.continuousAt.tendsto.comp htot).const_mul π⁻¹
  have hval : π⁻¹ * ((r₀ : ℂ) + (ω : ℂ) ^ 2 * (a : ℂ) ^ 2 * M_lim / D_lim).im =
      (ω ^ 2 * a ^ 2 * w) / ((1 - ω ^ 2 * b * m) ^ 2 + (π * ω ^ 2 * b * w) ^ 2) := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_im, hD_normSq]
    set N_lim : ℂ := (ω : ℂ) ^ 2 * (a : ℂ) ^ 2 * M_lim
    have hN_re : N_lim.re = ω ^ 2 * a ^ 2 * m := by
      dsimp only [N_lim, M_lim]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        sq, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
    have hN_im : N_lim.im = π * ω ^ 2 * a ^ 2 * w := by
      dsimp only [N_lim, M_lim]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        sq, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
      ring
    rw [hN_re, hN_im, hD_re, hD_im]
    have hden_pos' : (1 - ω ^ 2 * b * m) ^ 2 + (π * ω ^ 2 * b * w) ^ 2 ≠ 0 := by
      rw [← hD_normSq]; exact hD_pos.ne'
    field_simp [Real.pi_pos.ne', hden_pos']
    ring
  rwa [hval] at him_tot

end TailMeasureAndFiniteResolvent

section MasterACDensityTheorem

/-- **Master Coupled AC Spectral Density and Nontermination Theorem on `ChannelSpace m N μ`**:
For ANY finite real symmetric perturbation `Δ_fin` (`hΔ : Δ_finᵀ = Δ_fin`), ANY prescribed
probability measures `μ : Fin sd.s → Measure ℝ` supported in `[-1, 1]` (permitting arbitrary
singular-continuous components), ANY unit channel weights `ξ` (`∑ i, (ξ i)² = 1`), ANY
`0 < α_tail`, `ω ≠ 0`, and ANY real vectors `χ_fin, φ_fin` with minimal escape degree `d : ℕ`
for `B_fin := coreMatrix m A + Δ_fin`:
- `∀ ℓ < d, χ_fin ⬝ᵥ ((B_fin ^ ℓ) *ᵥ φ_fin) = 0` and
- `χ_fin ⬝ᵥ ((B_fin ^ d) *ᵥ φ_fin) ≠ 0`,

on the unified complex coupled operator `A_coup = channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω`
and starting vector `φ_ch = channelFinEmbed m N μ φ_fin`, let `ν_φ = spectralMeasure A_coup hA_sa φ_ch`.
Then:
1. **(Exact Appendix A line 519 transformed AC density formula):** for Lebesgue-a.e. `lam : ℝ` with
   `0 < w̃(lam)`, the vertical real-part limit `m_re = lim_{y ↓ 0} Re M_tail(lam + i y)` exists and
   is finite, `φ_1(lam) ≠ 0`, and
   `(ν_φ.rnDeriv volume lam).toReal = (ω² φ_1(lam)² w̃(lam)) / ((1 - ω² φ_2(lam) m_re)² + (π ω² φ_2(lam) w̃(lam))²) > 0`.
2. **(Positive AC mass, pure-point exclusion, and Lanczos nontermination):** whenever at least one
   active channel has positive AC density (`∃ i, ξ i ≠ 0 ∧ 0 < volume {t | 0 < ((μ i).rnDeriv volume t).toReal}`),
   - `0 < volume {lam | 0 < (ν_φ.rnDeriv volume lam).toReal}`,
   - `0 < (volume.withDensity (ν_φ.rnDeriv volume)) Set.univ`,
   - `φ_ch ∉ purePointSubspace A_coup`,
   - `∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval A_coup p φ_ch ≠ 0`, and
   - `LinearIndependent ℂ (fun n : ℕ => (A_coup ^ n) φ_ch)`. -/
theorem channelModel_coupled_ac_density_formula {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    (χ_fin φ_fin : Fin m × Fin N → ℝ) {α_tail ω : ℝ}
    (hαt_pos : 0 < α_tail) (hω : ω ≠ 0)
    (d : ℕ)
    (hprev : ∀ ℓ : ℕ, ℓ < d → χ_fin ⬝ᵥ (((coreMatrix m A + Δ_fin) ^ ℓ) *ᵥ φ_fin) = 0)
    (hν_ne : χ_fin ⬝ᵥ (((coreMatrix m A + Δ_fin) ^ d) *ᵥ φ_fin) ≠ 0) :
    let B_fin := coreMatrix m A + Δ_fin
    let hB_herm : B_fin.IsHermitian := by
      have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
        simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_add, hAt, hΔ]
    let A_coup := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω
    let hA_sa : IsSelfAdjoint A_coup :=
      isSelfAdjoint_of_inner_eq (channelCoupledOp_selfAdj sd hΔ μ hsupp ξ χ_fin α_tail ω)
    let φ_ch := channelFinEmbed m N μ φ_fin
    let ν_φ : Measure ℝ := spectralMeasure A_coup hA_sa φ_ch
    let φ_1_real : ℝ → ℝ := fun lam =>
      ∑ j : Fin m × Fin N,
        (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
          ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)) / (hB_herm.eigenvalues j - lam)
    let φ_2_real : ℝ → ℝ := fun lam =>
      ∑ j : Fin m × Fin N,
        (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
          ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
    let w_tilde : ℝ → ℝ := channelTailDensity sd.lam ξ μ α_tail
    let M_tail : ℂ → ℂ := fun z =>
      ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)
    (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
      ∃ m_re : ℝ,
        Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
        φ_1_real lam ≠ 0 ∧
        (ν_φ.rnDeriv volume lam).toReal =
          (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
            ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
              (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
        0 < (ν_φ.rnDeriv volume lam).toReal) ∧
    ((∃ i : Fin sd.s, ξ i ≠ 0 ∧ 0 < volume {t : ℝ | 0 < ((μ i).rnDeriv volume t).toReal}) →
      0 < volume {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_φ.rnDeriv volume)) Set.univ ∧
      φ_ch ∉ purePointSubspace A_coup ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval A_coup p φ_ch ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => (A_coup ^ n) φ_ch)) := by
  intro B_fin hB_herm A_coup hA_sa φ_ch ν_φ φ_1_real φ_2_real w_tilde M_tail
  let μ_tot : Measure ℝ := channelTailMeasure sd.lam ξ μ α_tail
  have : IsFiniteMeasure μ_tot := channelTailMeasure_isFinite sd.lam ξ μ α_tail
  -- Spectral coefficients for `φ_0`, `φ_1`, `φ_2`
  let eig : Fin m × Fin N → ℝ := hB_herm.eigenvalues
  let c₀ : Fin m × Fin N → ℝ := fun j =>
    ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin) * ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)
  let c₁ : Fin m × Fin N → ℝ := fun j =>
    ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) * ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)
  let c₂ : Fin m × Fin N → ℝ := fun j =>
    ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) * ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)
  let φ_0_ℂ : ℂ → ℂ := fun z => ∑ j : Fin m × Fin N, (c₀ j : ℂ) / ((eig j : ℂ) - z)
  let φ_1_ℂ : ℂ → ℂ := fun z => ∑ j : Fin m × Fin N, (c₁ j : ℂ) / ((eig j : ℂ) - z)
  let φ_2_ℂ : ℂ → ℂ := fun z => ∑ j : Fin m × Fin N, (c₂ j : ℂ) / ((eig j : ℂ) - z)
  -- Null sets: eigenvalues of `B_fin` and real zeros of `φ_1`
  have heig_null : (volume : Measure ℝ) (Set.range eig) = 0 :=
    (Set.finite_range eig).countable.measure_zero volume
  have hzeros_fin : Set.Finite {r : ℝ | φ_1_ℂ (r : ℂ) = 0} :=
    finite_real_zeros_of_min_escape hB_herm χ_fin φ_fin d hprev hν_ne
  have hzeros_null : (volume : Measure ℝ) {r : ℝ | φ_1_ℂ (r : ℂ) = 0} = 0 :=
    hzeros_fin.countable.measure_zero volume
  -- Gather all six a.e. boundary properties simultaneously!
  have hae_ν := borelTransform_im_tendsto_rnDeriv_ae ν_φ
  have hae_μ_im := borelTransform_im_tendsto_rnDeriv_ae μ_tot
  have hae_μ_rn := affine_sum_rnDeriv_ae sd.lam ξ μ hαt_pos
  have hae_μ_re := borelTransform_re_tendsto_finite_ae μ_tot
  have hae_formula :
      ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_φ.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_φ.rnDeriv volume lam).toReal := by
    filter_upwards [hae_ν, hae_μ_im, hae_μ_rn, hae_μ_re,
      measure_eq_zero_iff_ae_notMem.mp heig_null,
      measure_eq_zero_iff_ae_notMem.mp hzeros_null] with
      lam hν_lim hμ_im_lim hμ_rn ⟨m_re, hμ_re_lim⟩ hnot_eig hnot_zero hw_pos
    have hlam_ne_eig : ∀ j : Fin m × Fin N, eig j ≠ lam := fun j h => hnot_eig ⟨j, h⟩
    have hφ1_ne : φ_1_real lam ≠ 0 := by
      intro h0
      apply hnot_zero
      have heq : φ_1_ℂ (lam : ℂ) = (φ_1_real lam : ℂ) := by
        dsimp only [φ_1_ℂ, φ_1_real, c₁, eig]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Complex.ofReal_div, Complex.ofReal_sub]
      rw [heq, h0, Complex.ofReal_zero]
    -- Identify `M_tail (lam + y I) = ∫ (u - (lam + y I))⁻¹ ∂μ_tot` for all `y > 0`
    have hM_eq_tot : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        M_tail ((lam : ℂ) + (y : ℂ) * Complex.I) =
          ∫ u : ℝ, ((u : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ_tot := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hz_im : 0 < ((lam : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
      exact channelTail_borelTransform_eq sd.lam ξ μ α_tail hz_im
    have hM_re_tend : Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re)
        (𝓝[>] 0) (𝓝 m_re) :=
      hμ_re_lim.congr' (hM_eq_tot.mono fun y hy => congrArg Complex.re hy.symm)
    have hM_im_tend : Tendsto (fun y : ℝ => π⁻¹ * (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (w_tilde lam)) := by
      have hμ_rn' : (μ_tot.rnDeriv volume lam).toReal = w_tilde lam := hμ_rn
      have h1 : Tendsto (fun y : ℝ =>
          π⁻¹ * (∫ u : ℝ, ((u : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ_tot).im)
          (𝓝[>] 0) (𝓝 (w_tilde lam)) := by
        rwa [hμ_rn'] at hμ_im_lim
      exact h1.congr' (hM_eq_tot.mono fun y hy => congrArg (fun z : ℂ => π⁻¹ * z.im) hy.symm)
    -- Finite-part resolvent limits off `Set.range eig`
    have hf₀ : Tendsto (fun y : ℝ => φ_0_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 (((∑ j : Fin m × Fin N, c₀ j / (eig j - lam) : ℝ) : ℂ))) :=
      finite_spectral_sum_tendsto_real eig c₀ hlam_ne_eig
    have hf₁ : Tendsto (fun y : ℝ => φ_1_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 ((φ_1_real lam : ℂ))) :=
      finite_spectral_sum_tendsto_real eig c₁ hlam_ne_eig
    have hf₂ : Tendsto (fun y : ℝ => φ_2_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 ((φ_2_real lam : ℂ))) :=
      finite_spectral_sum_tendsto_real eig c₂ hlam_ne_eig
    have hsm_lim := complex_shermanMorrison_im_limit (ω := ω) hw_pos hf₀ hf₁ hf₂ hM_re_tend hM_im_tend
    -- Match `∫ (t - (lam + y I))⁻¹ ∂ν_φ` with Sherman–Morrison formula for all `y > 0`!
    have hν_eq_sm : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        π⁻¹ * (∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂ν_φ).im =
          π⁻¹ * (φ_0_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I) +
            (ω : ℂ) ^ 2 * (φ_1_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I)) ^ 2 *
              M_tail ((lam : ℂ) + (y : ℂ) * Complex.I) /
            (1 - (ω : ℂ) ^ 2 * φ_2_ℂ ((lam : ℂ) + (y : ℂ) * Complex.I) *
              M_tail ((lam : ℂ) + (y : ℂ) * Complex.I))).im := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      set z : ℂ := (lam : ℂ) + (y : ℂ) * Complex.I
      have hz_im : 0 < z.im := by simp [z, hy]
      obtain ⟨R_unc, R_coup, hR_unc_left, _, _, hR_coup_right, hM_eq, _, _, hres_id⟩ :=
        channelModel_upperHalfPlane_resolvent sd Δ_fin hΔ μ hsupp ξ hξ χ_fin φ_fin α_tail ω hz_im
      have hspec_eq : ⟪φ_ch, R_coup φ_ch⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ν_φ :=
        spectralMeasure_resolvent_eq A_coup hA_sa φ_ch hz_im.ne' hR_coup_right
      have h0_eq : ⟪φ_ch, R_unc φ_ch⟫_ℂ = φ_0_ℂ z :=
        channelUncoupled_finEmbed_resolvent_spectral sd B_fin hB_herm μ hsupp α_tail hz_im.ne'
          hR_unc_left φ_fin φ_fin
      have h1_eq : ⟪channelFinEmbed m N μ χ_fin, R_unc φ_ch⟫_ℂ = φ_1_ℂ z :=
        channelUncoupled_finEmbed_resolvent_spectral sd B_fin hB_herm μ hsupp α_tail hz_im.ne'
          hR_unc_left χ_fin φ_fin
      have h2_eq : ⟪channelFinEmbed m N μ χ_fin, R_unc (channelFinEmbed m N μ χ_fin)⟫_ℂ = φ_2_ℂ z :=
        channelUncoupled_finEmbed_resolvent_spectral sd B_fin hB_herm μ hsupp α_tail hz_im.ne'
          hR_unc_left χ_fin χ_fin
      rw [← hspec_eq, hres_id, h0_eq, h1_eq, h2_eq, hM_eq]
    have hd_eq : (ν_φ.rnDeriv volume lam).toReal =
        (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
          ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
            (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) :=
      tendsto_nhds_unique (hν_lim.congr' hν_eq_sm) hsm_lim
    have hd_pos : 0 < (ν_φ.rnDeriv volume lam).toReal := by
      rw [hd_eq]
      refine div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hω) (sq_pos_of_ne_zero hφ1_ne)) hw_pos) ?_
      by_cases hwb : ω ^ 2 * φ_2_real lam = 0
      · have h0 : π * ω ^ 2 * φ_2_real lam * w_tilde lam = 0 := by
          rw [show π * ω ^ 2 * φ_2_real lam * w_tilde lam = π * (ω ^ 2 * φ_2_real lam) * w_tilde lam by ring, hwb]; ring
        rw [hwb, h0]; norm_num
      · have h2 : π * ω ^ 2 * φ_2_real lam * w_tilde lam ≠ 0 := by
          have : π * ω ^ 2 * φ_2_real lam * w_tilde lam = π * (ω ^ 2 * φ_2_real lam) * w_tilde lam := by ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero Real.pi_pos.ne' hwb) hw_pos.ne'
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    exact ⟨m_re, hM_re_tend, hφ1_ne, hd_eq, hd_pos⟩
  refine ⟨hae_formula, fun hac_ch => ?_⟩
  have hw_vol_pos : 0 < volume {lam : ℝ | 0 < w_tilde lam} :=
    pos_volume_channelTailDensity_of_ac_pos sd.lam ξ μ hαt_pos hac_ch
  have hν_vol_pos : 0 < volume {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} := by
    by_contra hnot
    have hzero : volume {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} = 0 :=
      le_antisymm (le_of_not_gt hnot) bot_le
    have hae_not_pos : ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), ¬ (0 < w_tilde lam) := by
      filter_upwards [hae_formula, measure_eq_zero_iff_ae_notMem.mp hzero] with lam hform hnotmem hw
      obtain ⟨_, _, _, _, hpos⟩ := hform hw
      exact hnotmem hpos
    have hw_zero : volume {lam : ℝ | 0 < w_tilde lam} = 0 := by
      simpa only [not_not] using ae_iff.mp hae_not_pos
    exact hw_vol_pos.ne' hw_zero
  have hac_mass_pos : 0 < (volume.withDensity (ν_φ.rnDeriv volume)) Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    by_contra hnot
    have hzero : ∫⁻ lam : ℝ, ν_φ.rnDeriv volume lam ∂volume = 0 :=
      le_antisymm (le_of_not_gt hnot) bot_le
    have hae0 : ν_φ.rnDeriv volume =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν_φ volume)).mp hzero
    have hsub : {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} ⊆
        {lam : ℝ | ν_φ.rnDeriv volume lam ≠ 0} := fun lam hlam h0 => by
      simp [h0] at hlam
    exact hν_vol_pos.ne' (measure_mono_null hsub (ae_iff.mp hae0))
  obtain ⟨hnot_pp, hpoly, hli⟩ := not_mem_purePoint_and_nontermination_of_ac_pos A_coup hA_sa φ_ch hν_vol_pos
  exact ⟨hν_vol_pos, hac_mass_pos, hnot_pp, hpoly, hli⟩

end MasterACDensityTheorem

section HeadlineStage2Theorems

/-- **Corollary 3.3(ii) (`cor:cont-spec`, Complete Exact-`α_opt` Prescribed-Measure AC Density &
Nontermination Theorem)**:
Under Theorem 3.1's exact minimal-norm Davis–Kahan construction (`α_opt = ‖E‖ > 0`), for ANY
starting vector `φ_fin` with minimal escape degree `d : ℕ` from `S_sat`
(`∀ ℓ < d, Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0` and `Ω_0 *ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0`, setting
`v_d = (B_opt ^ d) *ᵥ φ_fin`, `χ_fin = Ω_0 *ᵥ v_d`, `ν_d = v_d ⬝ᵥ χ_fin > 0`).
For arbitrary atom-free probability measures `μ : Fin sd.s → Measure ℝ` supported in `[-1, 1]`
(allowing arbitrary singular-continuous components), unit weights `ξ` (`∑ i, (ξ i)² = 1`) with at
least one active channel carrying positive AC density, and EITHER:
- sub-critical width `0 < α_tail < α_opt` with `ω² ν_d ≤ α_opt (α_opt - α_tail)`, OR
- full width `α_tail = α_opt` with finite endpoint inverse moments `C_μ` (`∫ (1 - σ t)⁻¹ dμ_i ≤ C_μ i`)
  and `ω² ν_d (∑ i, (ξ i)² C_μ i) ≤ α_opt²`,

the **exact same** complex coupled operator `A_coup = channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω`
satisfies SIMULTANEOUSLY:
1. Self-adjointness (`IsSelfAdjoint A_coup`) and exact minimal perturbation norm `‖Δ_coup‖ = α_opt`;
2. Isometric lift `Φ_ch`, exact `k`-step Lanczos prefix `A_coup ∘ Φ_ch ∘ I_under = Φ_ch ∘ T_under`,
   exact recovery `D_ch ∘ Φ_ch = matCLMℂ Q`, and core alignment `D_ch ∘ A₀_ch = matCLMℂ A ∘ D_ch`;
3. Complex spectral containment `spectrum ℂ A_coup ⊆ ((↑) '' Λ_{α_opt})` and exact coupled essential
   spectrum `weylEssSpec A_coup = fredholmEssSpec A_coup = ⋃ i, (λ_i + α_tail · supp μ_i)`;
4. Exact Appendix A line 519 transformed AC spectral density formula with strict positivity a.e.
   on `{w̃ > 0}`;
5. Strictly positive AC spectral mass for `φ_ch = channelFinEmbed m N μ φ_fin`, pure-point exclusion
   `φ_ch ∉ purePointSubspace A_coup`, and exact Lanczos nontermination
   (`∀ p ≠ 0, Polynomial.aeval A_coup p φ_ch ≠ 0` and `LinearIndependent ℂ (fun n => (A_coup ^ n) φ_ch)`). -/
theorem corollary_cont_spec_coupled_ac_density_and_nontermination {m N M_k M : ℕ}
    (hm : 0 < m) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (φ_fin : Fin m × Fin N → ℝ) (d : ℕ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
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
    let Δ_coup := channelCoupledDelta Δ_opt μ hsupp ξ χ_fin α_tail ω
    let A_coup := channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω
    let φ_ch := channelFinEmbed m N μ φ_fin
    let Φ_ch : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelSpace m N μ :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).symm.toContinuousLinearMap.comp
        ((matCLMℂ U_plus).prod (0 : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelTail μ))
    let D_ch : ChannelSpace m N μ →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      ((Real.sqrt m : ℝ) : ℂ) •
        (matCLMℂ (diagIsometry m N)ᵀ).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).toContinuousLinearMap)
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
    ∃ (hA_sa : IsSelfAdjoint A_coup) (hB_herm : B_opt.IsHermitian),
      let ν_φ : Measure ℝ := spectralMeasure A_coup hA_sa φ_ch
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      ‖Δ_coup‖ = α_opt ∧
      (∀ x : EuclideanSpace ℂ (Fin M), ‖Φ_ch x‖ = ‖x‖) ∧
      A_coup.comp (Φ_ch.comp (matCLMℂ (prefixIncl hM))) = Φ_ch.comp (matCLMℂ T_under) ∧
      D_ch.comp Φ_ch = matCLMℂ Q ∧
      D_ch.comp (channelCoreOp m sd μ) = (matCLMℂ A).comp D_ch ∧
      (∀ z ∈ spectrum ℂ A_coup, z.im = 0 ∧ ∃ i : Fin sd.s, |z.re - sd.lam i| ≤ α_opt) ∧
      weylEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_φ.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_φ.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_φ.rnDeriv volume)) Set.univ ∧
      φ_ch ∉ purePointSubspace A_coup ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval A_coup p φ_ch ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => (A_coup ^ n) φ_ch) := by
  intro U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Ω_0 v_d χ_fin ν_d Δ_coup A_coup φ_ch
    Φ_ch D_ch w_tilde M_tail hα_pos hprev_Ω hvesc hω_cond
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
  have hprev : ∀ ℓ : ℕ, ℓ < d → χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0 := by
    intro ℓ hℓ
    have h0 : Ω_0 *ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0 := hprev_Ω ℓ hℓ
    dsimp only [χ_fin]
    rw [mulVec_dotProduct_transpose, hΩ_t, h0, dotProduct_zero]
  have hν_ne : χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0 := by
    have : χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) = ν_d := by
      dsimp only [ν_d, v_d]; rw [dotProduct_comm]
    rw [this]; exact hν_pos.ne'
  obtain ⟨_, hA_inner, hΔ_norm, hΦ_iso, hrec, hD_recov, hD_core, hspec⟩ :=
    channelModel_coupled_admissible hm hM sd hTk hGram hR v_d μ hsupp ξ hξ hαt_pos ω
      hα_pos hν_pos hω_cond
  obtain ⟨hweyl, hfred⟩ := channelModel_essSpec_eq sd Δ_opt hΔ_t μ hsupp ξ χ_fin hαt_pos ω
  have hA_sa : IsSelfAdjoint A_coup := isSelfAdjoint_of_inner_eq hA_inner
  have hB_herm : B_opt.IsHermitian := by
    have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
      simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_add, hAt, hΔ_t]
  obtain ⟨hae_form, hac_res⟩ :=
    channelModel_coupled_ac_density_formula sd Δ_opt hΔ_t μ hsupp ξ hξ χ_fin φ_fin hαt_pos hω
      d hprev hν_ne
  obtain ⟨hν_vol, hν_mass, hnot_pp, hpoly, hli⟩ := hac_res hac_ch
  exact ⟨hA_sa, hB_herm, hΔ_norm, hΦ_iso, hrec, hD_recov, hD_core, hspec, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpoly, hli⟩

/-- **Corollary 3.3(ii) (`cor:cont-spec`, Strict-`α > α_opt` Prescribed-Measure AC Density &
Nontermination Theorem)**:
For ANY `α > α_opt = ‖E‖`, ANY unit vector `χ_fin ∈ H_rem` (`Uᵀ *ᵥ χ_fin = 0`, `χ_fin ⬝ᵥ χ_fin = 1`,
including `φ_m` in the scalar case or any unit `φ_end ∈ ran(Φ_{opt,[m]})` in the variable-block case),
ANY starting vector `φ_fin` whose `B_α`-orbit has a nonzero inner product with `χ_fin`
(`∃ d₀, χ_fin ⬝ᵥ ((B_α ^ d₀) *ᵥ φ_fin) ≠ 0`), arbitrary atom-free probability measures `μ` on
`[-1, 1]` with at least one active AC channel, and EITHER sub-critical width
`α_tail < α ∧ ω² ≤ α (α - α_tail) c_α` OR full width
`α_tail = α ∧ ∃ C_μ, ... ∧ ω² (∑ i, (ξ i)² C_μ i) ≤ α² c_α` (where `c_α = 1 - ‖E‖² / α² > 0`),
the **exact same** coupled operator `A_coup = channelCoupledOp sd Δ_α μ hsupp ξ χ_fin α_tail ω`
satisfies `‖Δ_coup‖ ≤ α`, exact `k`-step Lanczos prefix, `spectrum ℂ A_coup ⊆ ((↑) '' Λ_α)`, exact
`σ_ess`, exact Appendix A line 519 transformed AC density formula, positive AC mass,
`φ_ch ∉ purePointSubspace A_coup`, and exact Lanczos nontermination. -/
theorem corollary_cont_spec_strict_alpha_ac_density_and_nontermination {m N M_k M : ℕ}
    (hm : 0 < m) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (α : ℝ) (χ_fin φ_fin : Fin m × Fin N → ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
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
    let Δ_coup := channelCoupledDelta Δ_α μ hsupp ξ χ_fin α_tail ω
    let A_coup := channelCoupledOp sd Δ_α μ hsupp ξ χ_fin α_tail ω
    let φ_ch := channelFinEmbed m N μ φ_fin
    let Φ_ch : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelSpace m N μ :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).symm.toContinuousLinearMap.comp
        ((matCLMℂ U_plus).prod (0 : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelTail μ))
    let D_ch : ChannelSpace m N μ →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      ((Real.sqrt m : ℝ) : ℂ) •
        (matCLMℂ (diagIsometry m N)ᵀ).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).toContinuousLinearMap)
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
    ∃ (hA_sa : IsSelfAdjoint A_coup) (hB_herm : B_α.IsHermitian),
      let ν_φ : Measure ℝ := spectralMeasure A_coup hA_sa φ_ch
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      ‖Δ_coup‖ ≤ α ∧
      (∀ x : EuclideanSpace ℂ (Fin M), ‖Φ_ch x‖ = ‖x‖) ∧
      A_coup.comp (Φ_ch.comp (matCLMℂ (prefixIncl hM))) = Φ_ch.comp (matCLMℂ T_under) ∧
      D_ch.comp Φ_ch = matCLMℂ Q ∧
      D_ch.comp (channelCoreOp m sd μ) = (matCLMℂ A).comp D_ch ∧
      (∀ z ∈ spectrum ℂ A_coup, z.im = 0 ∧ ∃ i : Fin sd.s, |z.re - sd.lam i| ≤ α) ∧
      weylEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_φ.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_φ.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_φ.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_φ.rnDeriv volume)) Set.univ ∧
      φ_ch ∉ purePointSubspace A_coup ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval A_coup p φ_ch ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => (A_coup ^ n) φ_ch) := by
  classical
  intro U_plus U E hU_plus hG Δ_α B_α c_α Δ_coup A_coup φ_ch Φ_ch D_ch w_tilde M_tail
    hα_gt hUχ hχ_unit hescape hω_cond
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg E) hα_gt
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, hΔ_eq, _, _⟩ := davisDelta_properties hU_iso hG hα_gt.le
  have hΔ_t : Δ_αᵀ = Δ_α := by simpa [conjTranspose_eq_transpose_real] using hΔ_herm.eq
  obtain ⟨_, hc_pos, hΩ_ge⟩ := davisN_strict_alpha_bound hU_iso hG hα_gt
  have hc_pos' : 0 < c_α := hc_pos
  have hν_pos : 0 < c_α⁻¹ := inv_pos.mpr hc_pos'
  have hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ v : Fin m × Fin N → ℝ,
      0 ≤ α * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_α *ᵥ v)) ∧
      (χ_fin ⬝ᵥ v) ^ 2 ≤ (c_α⁻¹ / α) * (α * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_α *ᵥ v))) := by
    intro σ hσ v
    set vp := v - U *ᵥ (Uᵀ *ᵥ v)
    have hvp_nn : 0 ≤ vp ⬝ᵥ vp := by
      rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hds := davis_slack_quad hU_iso hG hα_gt.le hσ v
    conv_rhs at hds =>
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hge : α * c_α * (vp ⬝ᵥ vp) ≤ α * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_α *ᵥ v)) := by
      have h2 := mul_le_mul_of_nonneg_left (hΩ_ge v) hα_pos.le
      linarith
    have hχ_cs : (χ_fin ⬝ᵥ v) ^ 2 ≤ vp ⬝ᵥ vp := by
      have hχ_vp : χ_fin ⬝ᵥ v = χ_fin ⬝ᵥ vp := by
        dsimp only [vp]
        rw [dotProduct_sub]
        have h0 : χ_fin ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v)) = 0 := by
          rw [dotProduct_comm, mulVec_dotProduct_transpose, hUχ, dotProduct_zero]
        rw [h0, sub_zero]
      rw [hχ_vp]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ χ_fin vp
      have hχ1 : ∑ i, χ_fin i ^ 2 = 1 := by rwa [← dotProduct_self_eq_sum_sq]
      rw [hχ1, one_mul] at h1
      simpa [dotProduct, sq] using h1
    refine ⟨(mul_nonneg (mul_nonneg hα_pos.le hc_pos'.le) hvp_nn).trans hge, ?_⟩
    have h2 : (c_α⁻¹ / α) * (α * c_α * (vp ⬝ᵥ vp)) = vp ⬝ᵥ vp := by
      field_simp [hα_pos.ne', hc_pos'.ne']
    rw [← h2] at hχ_cs
    exact hχ_cs.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  have hω_cond' :
      (α_tail < α ∧ ω ^ 2 * c_α⁻¹ ≤ α * (α - α_tail)) ∨
      (α_tail = α ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
        ω ^ 2 * c_α⁻¹ * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α ^ 2) := by
    rcases hω_cond with ⟨h1, h2⟩ | ⟨h1, C_μ, h2, h3, h4⟩
    · left
      refine ⟨h1, ?_⟩
      rw [← div_eq_mul_inv, div_le_iff₀ hc_pos']
      exact h2
    · right
      refine ⟨h1, C_μ, h2, h3, ?_⟩
      have heq : ω ^ 2 * c_α⁻¹ * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) =
          (ω ^ 2 * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i)) / c_α := by ring
      rw [heq, div_le_iff₀ hc_pos']
      exact h4
  have hΔ_sa := channelCoupledDelta_selfAdj hΔ_t μ hsupp ξ χ_fin α_tail ω
  have hA_inner := channelCoupledOp_selfAdj sd hΔ_t μ hsupp ξ χ_fin α_tail ω
  have hΔ_norm_le : ‖Δ_coup‖ ≤ α :=
    channelCoupledDelta_opNorm_le hΔ_t μ hsupp ξ hξ χ_fin hα_pos hν_pos hαt_pos ω hslack hω_cond'
  have hΦ_apply : ∀ y : EuclideanSpace ℂ (Fin M),
      Φ_ch y = WithLp.toLp 2 (matCLMℂ U_plus y, (0 : ChannelTail μ)) := fun _ => rfl
  have hrec : A_coup.comp (Φ_ch.comp (matCLMℂ (prefixIncl hM))) = Φ_ch.comp (matCLMℂ T_under) := by
    ext1 x
    have hχ_orth : ⟪channelFinEmbed m N μ χ_fin, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ = 0 := by
      rw [hΦ_apply]
      simp only [channelFinEmbed, WithLp.prod_inner_apply, inner_zero_right, add_zero]
      have hcomp_val : matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x) = matCLMℂ U x := by
        rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp]
      rw [hcomp_val, PiLp.inner_apply]
      simp only [RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal, matCLMℂ_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsum : ∑ p : Fin m × Fin N, (U p j : ℂ) * x.ofLp j * (χ_fin p : ℂ) =
          (((Uᵀ *ᵥ χ_fin) j : ℝ) : ℂ) * x.ofLp j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsum, hUχ, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
    have hh_orth : ⟪channelCouplingVec m N μ ξ, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ = 0 := by
      rw [hΦ_apply]; simp [channelCouplingVec, WithLp.prod_inner_apply]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change (matCLMℂ (coreMatrix m A) (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
          (matCLMℂ Δ_α (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
            (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • 0 +
              ⟪channelCouplingVec m N μ ξ, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • toComplexVec χ_fin))) =
        matCLMℂ U_plus (matCLMℂ T_under x)
      rw [hχ_orth, hh_orth, zero_smul, zero_smul, add_zero, smul_zero, add_zero]
      have h1 : matCLMℂ (coreMatrix m A) (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
          matCLMℂ Δ_α (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) =
          matCLMℂ ((coreMatrix m A + Δ_α) * U) x := by
        rw [← ContinuousLinearMap.comp_apply (matCLMℂ U_plus), matCLMℂ_comp,
          ← ContinuousLinearMap.comp_apply (matCLMℂ (coreMatrix m A)), matCLMℂ_comp,
          ← ContinuousLinearMap.comp_apply (matCLMℂ Δ_α), matCLMℂ_comp,
          ← add_apply, ← matCLMℂ_add, Matrix.add_mul]
      have h2 : matCLMℂ U_plus (matCLMℂ T_under x) = matCLMℂ (U_plus * T_under) x := by
        rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp]
      have hmat : (coreMatrix m A + Δ_α) * U = U_plus * T_under := by
        rw [Matrix.add_mul, hΔ_eq]; abel
      rw [h1, h2, hmat]
    · change (piDiagCLM fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i))) (0 : ChannelTail μ) +
          (channelTailPert μ hsupp α_tail (0 : ChannelTail μ) +
            (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ •
                WithLp.toLp 2 (fun i : Fin sd.s => (ξ i : ℂ) • constOneLp (μ i)) +
              ⟪channelCouplingVec m N μ ξ, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • 0)) = 0
      rw [hχ_orth, hh_orth, map_zero, map_zero, zero_smul, zero_smul, add_zero, smul_zero,
        add_zero, add_zero]
  have hΦ_iso : ∀ x : EuclideanSpace ℂ (Fin M), ‖Φ_ch x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Φ_ch x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hΦ_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [norm_sq_complexVec_eq, norm_sq_complexVec_eq]
      have hre : (fun p => ((matCLMℂ U_plus x).ofLp p).re) = U_plus *ᵥ fun j => (x.ofLp j).re := by
        ext p; rw [matCLMℂ_apply, Complex.re_sum, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]
      have him : (fun p => ((matCLMℂ U_plus x).ofLp p).im) = U_plus *ᵥ fun j => (x.ofLp j).im := by
        ext p; rw [matCLMℂ_apply, Complex.im_sum, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_im]
      rw [hre, him, dotProduct_mulVec_self, dotProduct_mulVec_self, hU_plus, Matrix.one_mulVec,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hD_recov : D_ch.comp Φ_ch = matCLMℂ Q := by
    have hmat_recov : Real.sqrt m • ((diagIsometry m N)ᵀ * U_plus) = Q := by
      rw [← Matrix.smul_mul, ← blockSumMap_eq_sqrt_mul_diagIsometry hm]
      exact stackedLift_blockSum_recovery hm hR
    ext x i
    change ((Real.sqrt m : ℝ) : ℂ) * (matCLMℂ (diagIsometry m N)ᵀ (matCLMℂ U_plus x)).ofLp i =
      (matCLMℂ Q x).ofLp i
    rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp, matCLMℂ_apply, matCLMℂ_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : Real.sqrt m * ((diagIsometry m N)ᵀ * U_plus) i j = Q i j := by
      have := congrFun (congrFun hmat_recov i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using this
    rw [← mul_assoc, ← Complex.ofReal_mul, hij]
  have hD_core : D_ch.comp (channelCoreOp m sd μ) = (matCLMℂ A).comp D_ch := by
    have hcomm : (diagIsometry m N)ᵀ * coreMatrix m A = A * (diagIsometry m N)ᵀ := by
      have h := blockSumMap_mul_coreMatrix (m := m) A
      rw [blockSumMap_eq_sqrt_mul_diagIsometry hm, Matrix.smul_mul, Matrix.mul_smul] at h
      have hsq : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hsq hij
    ext x i
    change ((Real.sqrt m : ℝ) : ℂ) *
        (matCLMℂ (diagIsometry m N)ᵀ (matCLMℂ (coreMatrix m A) (WithLp.ofLp x).1)).ofLp i =
      (matCLMℂ A (((Real.sqrt m : ℝ) : ℂ) • matCLMℂ (diagIsometry m N)ᵀ (WithLp.ofLp x).1)).ofLp i
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp,
      ← ContinuousLinearMap.comp_apply (matCLMℂ A), matCLMℂ_comp, hcomm]
  have hspec := channelCoreOp_add_spectrum_subset sd μ Δ_coup hΔ_sa hΔ_norm_le
  obtain ⟨hweyl, hfred⟩ := channelModel_essSpec_eq sd Δ_α hΔ_t μ hsupp ξ χ_fin hαt_pos ω
  have hA_sa : IsSelfAdjoint A_coup := isSelfAdjoint_of_inner_eq hA_inner
  have hB_herm : B_α.IsHermitian := by
    have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
      simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_add, hAt, hΔ_t]
  set d := Nat.find hescape
  have hν_ne : χ_fin ⬝ᵥ ((B_α ^ d) *ᵥ φ_fin) ≠ 0 := Nat.find_spec hescape
  have hprev : ∀ ℓ : ℕ, ℓ < d → χ_fin ⬝ᵥ ((B_α ^ ℓ) *ᵥ φ_fin) = 0 := fun ℓ hℓ =>
    not_not.mp (Nat.find_min hescape hℓ)
  obtain ⟨hae_form, hac_res⟩ :=
    channelModel_coupled_ac_density_formula sd Δ_α hΔ_t μ hsupp ξ hξ χ_fin φ_fin hαt_pos hω
      d hprev hν_ne
  obtain ⟨hν_vol, hν_mass, hnot_pp, hpoly, hli⟩ := hac_res hac_ch
  exact ⟨hA_sa, hB_herm, hΔ_norm_le, hΦ_iso, hrec, hD_recov, hD_core, hspec, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpoly, hli⟩

/-- **Theorem 6.1(i) (`thm:block-lift`, Complete Variable-Block Prescribed-Measure AC Density &
Nontermination Theorem)**:
For any variable-block `k`-step Lanczos factorization (`m = k + 1`, `bp : BlockPartition m`) with
full-rank subdiagonal blocks `B_sub j * B_pinv j = 1` (`j < k`), `α_opt = ‖E‖ > 0`, and nonsaturated
final-block vector (`∃ y, y ⬝ᵥ y = 1 ∧ ‖N_0ᵀ φ_end‖² < 1`), for arbitrary prescribed atom-free
probability measures `μ : Fin sd.s → Measure ℝ` supported in `[-1, 1]` with at least one active AC
channel and EITHER sub-critical tail width `0 < α_tail < α_opt` OR full width `α_tail = α_opt` with
finite endpoint inverse moments `C_μ`:

there exist a unit first-block coordinate vector `x₁ : Fin (bp.width 0) → ℝ` (`x₁ ⬝ᵥ x₁ = 1`,
giving unit starting vector `u₁_ch = Φ_ch (matCLMℂ (bp.blockInclNat 0) (toComplexVec x₁))`), a
coupling vector `χ_fin`, and a nonzero coupling strength `ω > 0` such that the **exact same**
coupled operator `A_coup = channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω` satisfies
SIMULTANEOUSLY:
1. Exact minimal perturbation norm `‖Δ_coup‖ = α_opt`, isometric `Φ_ch`, exact `k`-step block
   Lanczos prefix, exact recovery `D_ch ∘ Φ_ch = matCLMℂ Q`, and core alignment;
2. `spectrum ℂ A_coup ⊆ ((↑) '' Λ_{α_opt})` and exact coupled essential spectrum
   `weylEssSpec A_coup = fredholmEssSpec A_coup = ⋃ i, (λ_i + α_tail · supp μ_i)`;
3. Exact Appendix A line 519 transformed AC spectral density formula for `u₁_ch` with strict
   positivity a.e. on `{w̃ > 0}`;
4. Positive AC spectral mass, `u₁_ch ∉ purePointSubspace A_coup`, and exact block Lanczos
   nontermination (`∀ p ≠ 0, Polynomial.aeval A_coup p u₁_ch ≠ 0` and
   `LinearIndependent ℂ (fun n => (A_coup ^ n) u₁_ch)`). -/
theorem theorem_block_lift_coupled_ac_density_and_nontermination {m k N : ℕ}
    (hmk : m = k + 1) (bp : BlockPartition m)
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
    let Φ_ch : EuclideanSpace ℂ (Fin bp.total) →L[ℂ] ChannelSpace m N μ :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).symm.toContinuousLinearMap.comp
        ((matCLMℂ U_plus).prod (0 : EuclideanSpace ℂ (Fin bp.total) →L[ℂ] ChannelTail μ))
    let D_ch : ChannelSpace m N μ →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      ((Real.sqrt m : ℝ) : ℂ) •
        (matCLMℂ (diagIsometry m N)ᵀ).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).toContinuousLinearMap)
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
      (hA_sa : IsSelfAdjoint (channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω))
      (hB_herm : B_opt.IsHermitian),
      let Δ_coup := channelCoupledDelta Δ_opt μ hsupp ξ χ_fin α_tail ω
      let A_coup := channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω
      let u₁_ch : ChannelSpace m N μ := Φ_ch (matCLMℂ (bp.blockInclNat 0) (toComplexVec x₁))
      let φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
      let ν_u₁ : Measure ℝ := spectralMeasure A_coup hA_sa u₁_ch
      let φ_1_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ φ₁_fin)) / (hB_herm.eigenvalues j - lam)
      let φ_2_real : ℝ → ℝ := fun lam =>
        ∑ j : Fin m × Fin N,
          (((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) *
            ((hB_herm.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin)) / (hB_herm.eigenvalues j - lam)
      x₁ ⬝ᵥ x₁ = 1 ∧ ‖u₁_ch‖ = 1 ∧ 0 < ω ∧
      ‖Δ_coup‖ = α_opt ∧
      (∀ x : EuclideanSpace ℂ (Fin bp.total), ‖Φ_ch x‖ = ‖x‖) ∧
      A_coup.comp (Φ_ch.comp (matCLMℂ (prefixIncl hM))) = Φ_ch.comp (matCLMℂ T_under) ∧
      D_ch.comp Φ_ch = matCLMℂ Q ∧
      D_ch.comp (channelCoreOp m sd μ) = (matCLMℂ A).comp D_ch ∧
      (∀ z ∈ spectrum ℂ A_coup, z.im = 0 ∧ ∃ i : Fin sd.s, |z.re - sd.lam i| ≤ α_opt) ∧
      weylEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      fredholmEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
      (∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), 0 < w_tilde lam →
        ∃ m_re : ℝ,
          Tendsto (fun y : ℝ => (M_tail ((lam : ℂ) + (y : ℂ) * Complex.I)).re) (𝓝[>] 0) (𝓝 m_re) ∧
          φ_1_real lam ≠ 0 ∧
          (ν_u₁.rnDeriv volume lam).toReal =
            (ω ^ 2 * (φ_1_real lam) ^ 2 * w_tilde lam) /
              ((1 - ω ^ 2 * φ_2_real lam * m_re) ^ 2 +
                (π * ω ^ 2 * φ_2_real lam * w_tilde lam) ^ 2) ∧
          0 < (ν_u₁.rnDeriv volume lam).toReal) ∧
      0 < volume {lam : ℝ | 0 < (ν_u₁.rnDeriv volume lam).toReal} ∧
      0 < (volume.withDensity (ν_u₁.rnDeriv volume)) Set.univ ∧
      u₁_ch ∉ purePointSubspace A_coup ∧
      (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval A_coup p u₁_ch ≠ 0) ∧
      LinearIndependent ℂ (fun n : ℕ => (A_coup ^ n) u₁_ch) := by
  classical
  intro hm hM U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Φ_ch D_ch w_tilde M_tail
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
  -- Show `0 < ν_d`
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
  -- Choose an explicit `ω > 0` satisfying the admissibility budget in either width regime!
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
  obtain ⟨hA_sa, hB_herm, hΔ_norm, hΦ_iso, hrec, hD_recov, hD_core, hspec, hweyl, hfred,
    hae_form, hν_vol, hν_mass, hnot_pp, hpoly, hli⟩ :=
    corollary_cont_spec_coupled_ac_density_and_nontermination hm hM sd hTk hGram hR φ₁_fin d
      μ hsupp ξ hξ hαt_pos hω_pos.ne' hac_ch hα_pos
      (fun ℓ hℓ => not_not.mp (Nat.find_min hescape hℓ)) (Nat.find_spec hescape) hω_cond
  -- Identify `u₁_ch = channelFinEmbed m N μ φ₁_fin` and prove `‖u₁_ch‖ = 1`!
  have hu₁_eq : Φ_ch (matCLMℂ (bp.blockInclNat 0) (toComplexVec x₁)) =
      channelFinEmbed m N μ φ₁_fin := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change matCLMℂ U_plus (matCLMℂ (bp.blockInclNat 0) (toComplexVec x₁)) = toComplexVec φ₁_fin
    rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp, matCLMℂ_apply_toComplexVec]
  have hu₁_norm : ‖Φ_ch (matCLMℂ (bp.blockInclNat 0) (toComplexVec x₁))‖ = 1 := by
    rw [hu₁_eq]
    have hsq : ‖channelFinEmbed m N μ φ₁_fin‖ ^ 2 = 1 := by
      rw [channelFinEmbed, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [norm_sq_complexVec_eq]
      simp only [toComplexVec_apply, Complex.ofReal_re, Complex.ofReal_im]
      rw [show (fun _ : Fin m × Fin N => (0 : ℝ)) ⬝ᵥ (fun _ : Fin m × Fin N => (0 : ℝ)) = 0 by simp,
        add_zero]
      dsimp only [φ₁_fin]
      rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
        bp.blockInclNat_transpose_mul hm, Matrix.one_mulVec, hx₁_unit]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨x₁, χ_fin, ω, hA_sa, hB_herm, hx₁_unit, hu₁_norm, hω_pos, hΔ_norm, hΦ_iso, hrec,
    hD_recov, hD_core, hspec, hweyl, hfred, ?_⟩
  rw [hu₁_eq]
  exact ⟨hae_form, hν_vol, hν_mass, hnot_pp, hpoly, hli⟩

end HeadlineStage2Theorems

end

end BackwardError
