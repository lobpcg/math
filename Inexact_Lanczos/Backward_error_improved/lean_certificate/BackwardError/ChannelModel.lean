module

public import BackwardError.EssentialSpectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# ChannelModel (Prescribed-Measure `L²(dμ_i)` Channels, Essential Spectrum, and Complex Resolvent)

Unified complex Hilbert-space channel model serving both Stage 1 (exact essential spectrum,
full-width spectral equality, and arbitrary prescribed-measure endpoint-moment coupling) and
Stage 2 (exact upper-half-plane resolvent and minimal-escape finite-zero transfer on the
exact same coupled operator):

1. **Bounded multiplication on `Lp ℂ 2 μ`** (`mulFunCLM`, `mulCoordCLM`, `mulAffineCLM`):
   - Self-adjoint affine coordinate operator `(lam + α_tail * t) • f(t)` on `Lp ℂ 2 μ` for any
     atom-free probability measure `μ` supported in `[-1, 1]` (`μ (Icc (-1) 1)ᶜ = 0`, allowing
     arbitrary singular-continuous components alongside absolutely continuous parts).
   - Exact upper-half-plane inverse `R_μ(z)` (`z.im ≠ 0`) with `⟪1, R_μ(z) 1⟫_ℂ = ∫ (lam + α_tail t - z)⁻¹ dμ`
     and strictly positive imaginary part for `0 < z.im`.
   - Exact Weyl essential spectrum and spectrum (`mulAffineCLM_essSpec_eq`, `mulAffineCLM_spectrum_eq`):
     `weylEssSpec (mulAffineCLM ...) = (fun t => lam + α_tail * t) '' μ.support`.
   - Endpoint inverse-moment Cauchy–Schwarz inequality (`mulCoordCLM_endpoint_inverse_moment`):
     `‖⟪1, f⟫_ℂ‖² ≤ C_μ * Re ⟪f, (1 - σ • mulCoordCLM) f⟫_ℂ` whenever `∫ (1 - σ t)⁻¹ dμ ≤ C_μ`.
2. **Unified complex channel operator `channelCoupledOp`** on
   `ChannelSpace m N μ := WithLp 2 (EuclideanSpace ℂ (Fin m × Fin N) × PiLp 2 (fun i => Lp ℂ 2 (μ i)))`:
   - **`channelModel_coupled_admissible`**: exact norm `‖Δ_coup‖ = α_opt` (both sub-critical width
     `α_tail < α_opt` and full width `α_tail = α_opt` with exact prescribed-measure effective moment
     `C_eff = ∑ i, (ξ i)² * C_μ i`), exact `k`-step Lanczos prefix, core eigenspace alignment, and
     complex spectral containment `spectrum ℂ A_coup ⊆ ((↑) '' Λ_{α_opt})`.
   - **`channelModel_essSpec_eq`**: exact coupled Weyl & Fredholm essential spectrum
     `weylEssSpec A_coup = fredholmEssSpec A_coup = ⋃ i, (fun t => sd.lam i + α_tail * t) '' (μ i).support`.
   - **`channelModel_full_width_spectrum_eq`**: when `α_tail = α_opt` and `∀ i, (μ i).support = [-1, 1]`,
     `weylEssSpec A_coup = Λ_{α_opt}` and `spectrum ℂ A_coup = ((↑) '' Λ_{α_opt})`.
   - **`channelModel_upperHalfPlane_resolvent`** & **`channelModel_transfer_finite_zeros`**:
     for every `z : ℂ` with `0 < z.im`, proves `0 < (M_tail z).im`, `1 - ω² φ_2(z) M_tail(z) ≠ 0`,
     exact Sherman–Morrison resolvent formula
     `⟪φ_1, (A_coup - z I)⁻¹ φ_1⟫_ℂ = ⟪φ_1, R_unc(z) φ_1⟫_ℂ + ω² φ_1(z)² M_tail(z) / (1 - ω² φ_2(z) M_tail(z))`,
     exact minimal-escape asymptotic `r^{d+1} φ_1(r) → -ν_d` (`ν_d > 0`), and finiteness of the real
     zero set of the transfer function `φ_1`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal ComplexConjugate
open MeasureTheory ContinuousLinearMap Filter Topology

namespace BackwardError

noncomputable section

section ComplexSelfAdjHelpers

/-- Polarization bound for bounded self-adjoint operators on a complex Hilbert space:
if `|(⟪x, T x⟫_ℂ).re| ≤ M ‖x‖²` for all `x`, then `‖T‖ ≤ M`. -/
lemma complex_selfAdj_opNorm_le_of_re_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ x : H, |(⟪x, T x⟫_ℂ).re| ≤ M * ‖x‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x => ?_
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTxn : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  set y : H := ((‖x‖ / ‖T x‖ : ℝ) : ℂ) • T x
  have hy_norm : ‖y‖ = ‖x‖ := by
    dsimp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hxn hTxn),
      div_mul_cancel₀ _ hTxn.ne']
  have hinner_xy : (⟪x, T y⟫_ℂ).re = ‖x‖ * ‖T x‖ := by
    rw [← hT_sa x y]
    dsimp only [y]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    have hmul : ((‖x‖ / ‖T x‖ : ℝ) : ℂ) * ((‖T x‖ : ℂ) ^ 2) = ((‖x‖ * ‖T x‖ : ℝ) : ℂ) := by
      push_cast
      field_simp [hTxn.ne']
    rw [hmul, Complex.ofReal_re]
  have hinner_yx : (⟪y, T x⟫_ℂ).re = ‖x‖ * ‖T x‖ := by
    have hsymm : ⟪y, T x⟫_ℂ = conj ⟪T x, y⟫_ℂ := (inner_conj_symm y (T x)).symm
    rw [hsymm, Complex.conj_re, hT_sa x y, hinner_xy]
  have hpol : 4 * (‖x‖ * ‖T x‖) = (⟪x + y, T (x + y)⟫_ℂ).re - (⟪x - y, T (x - y)⟫_ℂ).re := by
    have h1 : (⟪x + y, T (x + y)⟫_ℂ).re =
        (⟪x, T x⟫_ℂ).re + (⟪x, T y⟫_ℂ).re + (⟪y, T x⟫_ℂ).re + (⟪y, T y⟫_ℂ).re := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [Complex.add_re]; ring
    have h2 : (⟪x - y, T (x - y)⟫_ℂ).re =
        (⟪x, T x⟫_ℂ).re - (⟪x, T y⟫_ℂ).re - (⟪y, T x⟫_ℂ).re + (⟪y, T y⟫_ℂ).re := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [Complex.sub_re]; ring
    rw [h1, h2, hinner_xy, hinner_yx]; ring
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hp := parallelogram_law_with_norm (𝕜 := ℂ) x y
    rw [hy_norm] at hp
    nlinarith
  have hle1 : (⟪x + y, T (x + y)⟫_ℂ).re ≤ M * ‖x + y‖ ^ 2 := (le_abs_self _).trans (hquad (x + y))
  have hle2 : -(⟪x - y, T (x - y)⟫_ℂ).re ≤ M * ‖x - y‖ ^ 2 := (neg_le_abs _).trans (hquad (x - y))
  have h4 : 4 * (‖x‖ * ‖T x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by nlinarith
  nlinarith

/-- Self-adjoint bounded operator on a complex Hilbert space minus `z • 1` with `z.im ≠ 0` is
bounded below by `|z.im|`. -/
lemma complex_selfAdj_sub_smul_norm_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (z : ℂ) (x : H) :
    |z.im| * ‖x‖ ≤ ‖(T - z • (1 : H →L[ℂ] H)) x‖ := by
  have hT_re : (⟪x, T x⟫_ℂ).im = 0 := by
    have hc : conj ⟪x, T x⟫_ℂ = ⟪x, T x⟫_ℂ := by rw [inner_conj_symm, hT_sa]
    exact Complex.conj_eq_iff_im.mp hc
  have him : (⟪x, (T - z • (1 : H →L[ℂ] H)) x⟫_ℂ).im = -z.im * ‖x‖ ^ 2 := by
    change (⟪x, T x - z • x⟫_ℂ).im = -z.im * ‖x‖ ^ 2
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.sub_im, hT_re, zero_sub]
    have hmul : (z * ((‖x‖ : ℂ) ^ 2)).im = z.im * ‖x‖ ^ 2 := by
      have : ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [hmul]; ring
  have hcs : |z.im| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖(T - z • (1 : H →L[ℂ] H)) x‖ := by
    have h1 : |z.im| * ‖x‖ ^ 2 = |(⟪x, (T - z • (1 : H →L[ℂ] H)) x⟫_ℂ).im| := by
      rw [him, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖x‖)]
    have h2 : |(⟪x, (T - z • (1 : H →L[ℂ] H)) x⟫_ℂ).im| ≤ ‖⟪x, (T - z • (1 : H →L[ℂ] H)) x⟫_ℂ‖ :=
      Complex.abs_im_le_norm _
    exact (h1.le.trans h2).trans (norm_inner_le_norm (𝕜 := ℂ) x _)
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    nlinarith

/-- Self-adjoint bounded operator on a complex Hilbert space has real spectrum: for every
`z : ℂ` with `z.im ≠ 0`, `T - z • 1` is a unit. -/
lemma complex_selfAdj_isUnit_of_im_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (T - z • (1 : H →L[ℂ] H)) := by
  set S : H →L[ℂ] H := T - z • (1 : H →L[ℂ] H)
  set c : ℝ := |z.im|
  have hc : 0 < c := abs_pos.mpr hz
  have hbound : ∀ x : H, c * ‖x‖ ≤ ‖S x‖ := complex_selfAdj_sub_smul_norm_ge hT_sa z
  have hinj : Function.Injective S := by
    intro x y hxy
    have h0 : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hclosed : IsClosed (LinearMap.range S.toLinearMap : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend => ?_
    choose x hx using hu_mem
    have hx' : ∀ n, S (x n) = u n := hx
    have hu_cau : CauchySeq u := hu_tend.cauchySeq
    have hx_cau : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hu_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu_cau (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm, ← hx' m, ← hx' n, ← map_sub] at h1
      have h2 := hbound (x m - x n)
      rw [dist_eq_norm]; nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cau
    have htend : Tendsto (fun n => S (x n)) atTop (𝓝 (S x₀)) :=
      (S.continuous.continuousAt.tendsto).comp hx₀
    have hfun : (fun n => S (x n)) = u := funext hx'
    rw [hfun] at htend
    exact ⟨x₀, (tendsto_nhds_unique hu_tend htend).symm⟩
  have hsurj : Function.Surjective S := by
    have hbot : (LinearMap.range S.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hSstar : (T - conj z • (1 : H →L[ℂ] H)) w = 0 := by
        have h0 : ∀ x : H, ⟪x, (T - conj z • (1 : H →L[ℂ] H)) w⟫_ℂ = 0 := fun x => by
          have hmem := (Submodule.mem_orthogonal _ _).mp hw (S x) ⟨x, rfl⟩
          have heq : ⟪S x, w⟫_ℂ = ⟪x, (T - conj z • (1 : H →L[ℂ] H)) w⟫_ℂ := by
            change ⟪T x - z • x, w⟫_ℂ = ⟪x, T w - conj z • w⟫_ℂ
            rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hT_sa]
          rwa [← heq]
        exact inner_self_eq_zero.mp (h0 ((T - conj z • (1 : H →L[ℂ] H)) w))
      have hbound_c := complex_selfAdj_sub_smul_norm_ge hT_sa (conj z) w
      rw [hSstar, norm_zero, Complex.conj_im, abs_neg] at hbound_c
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
    have : CompleteSpace (LinearMap.range S.toLinearMap) := hclosed.completeSpace_coe
    have htop : LinearMap.range S.toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range S.toLinearMap), hbot,
        Submodule.bot_orthogonal_eq_top]
    intro y
    have : y ∈ LinearMap.range S.toLinearMap := by rw [htop]; trivial
    exact this
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨S, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩, rfl⟩

/-- Self-adjoint bounded operator on a complex Hilbert space minus a real scalar `r • 1` is a unit
whenever it is bounded below by `c > 0`. -/
lemma complex_selfAdj_isUnit_of_boundedBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
    (hS_sa : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x : H, c * ‖x‖ ≤ ‖S x‖) :
    IsUnit S := by
  have hinj : Function.Injective S := by
    intro x y hxy
    have h0 : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hclosed : IsClosed (LinearMap.range S.toLinearMap : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend => ?_
    choose x hx using hu_mem
    have hx' : ∀ n, S (x n) = u n := hx
    have hu_cau : CauchySeq u := hu_tend.cauchySeq
    have hx_cau : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hu_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu_cau (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm, ← hx' m, ← hx' n, ← map_sub] at h1
      have h2 := hbound (x m - x n)
      rw [dist_eq_norm]; nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cau
    have htend : Tendsto (fun n => S (x n)) atTop (𝓝 (S x₀)) :=
      (S.continuous.continuousAt.tendsto).comp hx₀
    have hfun : (fun n => S (x n)) = u := funext hx'
    rw [hfun] at htend
    exact ⟨x₀, (tendsto_nhds_unique hu_tend htend).symm⟩
  have hsurj : Function.Surjective S := by
    have hbot : (LinearMap.range S.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hSw : S w = 0 := by
        have h0 : ⟪S w, S w⟫_ℂ = 0 := by
          rw [hS_sa w (S w)]
          have hm := (Submodule.mem_orthogonal _ _).mp hw (S (S w)) ⟨S w, rfl⟩
          exact inner_eq_zero_symm.mp hm
        exact inner_self_eq_zero.mp h0
      have hle := hbound w
      rw [hSw, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
    have : CompleteSpace (LinearMap.range S.toLinearMap) := hclosed.completeSpace_coe
    have htop : LinearMap.range S.toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range S.toLinearMap), hbot,
        Submodule.bot_orthogonal_eq_top]
    intro y
    have : y ∈ LinearMap.range S.toLinearMap := by rw [htop]; trivial
    exact this
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨S, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩, rfl⟩

end ComplexSelfAdjHelpers

section L2MultiplicationOperators

/-- Pointwise multiplication by an `a.e.` bounded measurable function `g : ℝ → ℂ` preserves `L²(μ)`. -/
lemma mulFunMemLp (μ : Measure ℝ) (g : ℝ → ℂ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (f : Lp ℂ 2 μ) :
    MemLp (fun t => g t * f t) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C) (hg.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hb] with t ht
  change ‖g t * f t‖ ≤ C * ‖f t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- Bounded multiplication operator `f ↦ g · f` on `Lp ℂ 2 μ`. -/
def mulFunCLM (μ : Measure ℝ) (g : ℝ → ℂ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulFunMemLp μ g hg C hb f).toLp (fun t => g t * f t)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb (f₁ + f₂)),
          Lp.coeFn_add ((mulFunMemLp μ g hg C hb f₁).toLp _) ((mulFunMemLp μ g hg C hb f₂).toLp _),
          MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb f₁),
          MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb f₂),
          Lp.coeFn_add f₁ f₂] with t h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb (c • f)),
          Lp.coeFn_smul c ((mulFunMemLp μ g hg C hb f).toLp _),
          MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb f),
          Lp.coeFn_smul c f] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    C
    (fun f => by
      change ‖(mulFunMemLp μ g hg C hb f).toLp (fun t => g t * f t)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm ((mulFunMemLp μ g hg C hb f).toLp (fun t => g t * f t)) 2 μ ≤
          ENNReal.ofReal C * eLpNorm f 2 μ := by
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb f))]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.mul (Lp.aestronglyMeasurable f)) ?_ 2
        filter_upwards [hb] with t ht
        change ‖g t * f t‖ ≤ C * ‖f t‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      have hfin : ENNReal.ofReal C * eLpNorm f 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      calc (eLpNorm ((mulFunMemLp μ g hg C hb f).toLp (fun t => g t * f t)) 2 μ).toReal
          ≤ (ENNReal.ofReal C * eLpNorm f 2 μ).toReal := ENNReal.toReal_mono hfin hle
        _ = (ENNReal.ofReal C).toReal * (eLpNorm f 2 μ).toReal := ENNReal.toReal_mul
        _ = C * (eLpNorm f 2 μ).toReal := by rw [ENNReal.toReal_ofReal hC])

lemma mulFunCLM_coeFn (μ : Measure ℝ) (g : ℝ → ℂ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (f : Lp ℂ 2 μ) :
    ((mulFunCLM μ g hg C hC hb f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun t => g t * f t :=
  MemLp.coeFn_toLp (mulFunMemLp μ g hg C hb f)

lemma mulFunCLM_norm_le (μ : Measure ℝ) (g : ℝ → ℂ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    ‖mulFunCLM μ g hg C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Constant function `1` in `Lp ℂ 2 μ` for any finite measure `μ`. -/
def constOneLp (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp ℂ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)

lemma constOneLp_coeFn (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ((constOneLp μ : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun _ => (1 : ℂ) := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ)
    (hs := MeasurableSet.univ) (hμs := measure_ne_top μ Set.univ) (c := (1 : ℂ))] with t ht
  change (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)) t = 1
  rw [ht, Set.indicator_univ]

lemma constOneLp_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] : ‖constOneLp μ‖ = 1 := by
  have hsq : ‖constOneLp μ‖ ^ 2 = 1 := by
    have hre : ‖constOneLp μ‖ ^ 2 = RCLike.re ⟪constOneLp μ, constOneLp μ⟫_ℂ :=
      (inner_self_eq_norm_sq (constOneLp μ)).symm
    rw [hre, constOneLp, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp [Measure.real]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

lemma inner_constOneLp_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    ⟪constOneLp μ, f⟫_ℂ = ∫ t, f t ∂μ := by
  rw [constOneLp, L2.inner_indicatorConstLp_one, setIntegral_univ]

lemma inner_constOneLp_mulFunCLM (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℂ) (hg : AEStronglyMeasurable g μ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    ⟪constOneLp μ, mulFunCLM μ g hg C hC hb (constOneLp μ)⟫_ℂ = ∫ t, g t ∂μ := by
  rw [inner_constOneLp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulFunCLM_coeFn μ g hg C hC hb (constOneLp μ), constOneLp_coeFn μ] with t h1 h2
  rw [h1, h2, mul_one]

/-- Coordinate multiplication operator `(M_t f)(t) = t · f(t)` on `Lp ℂ 2 μ` for a measure `μ`
supported in `[-1, 1]`. -/
def mulCoordCLM (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulFunCLM μ (fun t : ℝ => (t : ℂ)) (Complex.continuous_ofReal.aestronglyMeasurable)
    1 zero_le_one
    (by
      have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.mpr hsupp
      filter_upwards [hae] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨ht.1, ht.2⟩)

lemma mulCoordCLM_coeFn (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (f : Lp ℂ 2 μ) :
    ((mulCoordCLM μ hsupp f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun t => (t : ℂ) * f t :=
  mulFunCLM_coeFn _ _ _ _ _ _ f

lemma mulCoordCLM_norm_le_one (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ‖mulCoordCLM μ hsupp‖ ≤ 1 :=
  mulFunCLM_norm_le _ _ _ _ _ _

lemma mulCoordCLM_selfAdj (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ f g : Lp ℂ 2 μ, ⟪mulCoordCLM μ hsupp f, g⟫_ℂ = ⟪f, mulCoordCLM μ hsupp g⟫_ℂ := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCoordCLM_coeFn μ hsupp f, mulCoordCLM_coeFn μ hsupp g] with t hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Affine coordinate operator `(M_{lam, α_tail} f)(t) = (lam + α_tail * t) · f(t)` on `Lp ℂ 2 μ`. -/
def mulAffineCLM (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (lam α_tail : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (lam : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) + (α_tail : ℂ) • mulCoordCLM μ hsupp

lemma mulAffineCLM_coeFn (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (lam α_tail : ℝ) (f : Lp ℂ 2 μ) :
    ((mulAffineCLM μ hsupp lam α_tail f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ]
      fun t => ((lam + α_tail * t : ℝ) : ℂ) * f t := by
  change (((lam : ℂ) • f + (α_tail : ℂ) • mulCoordCLM μ hsupp f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add ((lam : ℂ) • f) ((α_tail : ℂ) • mulCoordCLM μ hsupp f),
    Lp.coeFn_smul (lam : ℂ) f, Lp.coeFn_smul (α_tail : ℂ) (mulCoordCLM μ hsupp f),
    mulCoordCLM_coeFn μ hsupp f] with t h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  rw [h1, h2, h3, h4]
  push_cast; ring

lemma mulAffineCLM_selfAdj (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (lam α_tail : ℝ) :
    ∀ f g : Lp ℂ 2 μ, ⟪mulAffineCLM μ hsupp lam α_tail f, g⟫_ℂ =
      ⟪f, mulAffineCLM μ hsupp lam α_tail g⟫_ℂ := by
  intro f g
  change ⟪(lam : ℂ) • f + (α_tail : ℂ) • mulCoordCLM μ hsupp f, g⟫_ℂ =
    ⟪f, (lam : ℂ) • g + (α_tail : ℂ) • mulCoordCLM μ hsupp g⟫_ℂ
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, mulCoordCLM_selfAdj]

/-- Exact two-sided resolvent of `mulAffineCLM` at any `z : ℂ` bounded a.e. away from
`lam + α_tail * t`. -/
lemma mulAffineCLM_isUnit_and_inv_of_dist (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (lam α_tail : ℝ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ᵐ t ∂μ, δ ≤ ‖((lam + α_tail * t : ℝ) : ℂ) - z‖) :
    let g : ℝ → ℂ := fun t => (((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹
    have hg : AEStronglyMeasurable g μ := by
      have hc : Continuous (fun t : ℝ => ((lam + α_tail * t : ℝ) : ℂ) - z) := by fun_prop
      exact hc.measurable.inv.aestronglyMeasurable
    have hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ δ⁻¹ := by
      filter_upwards [hdist] with t ht
      dsimp only [g]
      rw [norm_inv]
      exact inv_anti₀ hδ ht
    let R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulFunCLM μ g hg δ⁻¹ (inv_pos.mpr hδ).le hb
    R.comp (mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) = 1 ∧
    (mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).comp R = 1 := by
  intro g hg hb R
  have hsub_coe : ∀ f : Lp ℂ 2 μ,
      (((mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) f : Lp ℂ 2 μ) : ℝ → ℂ)
        =ᵐ[μ] fun t => (((lam + α_tail * t : ℝ) : ℂ) - z) * f t := by
    intro f
    change ((mulAffineCLM μ hsupp lam α_tail f - z • f : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (mulAffineCLM μ hsupp lam α_tail f) (z • f),
      mulAffineCLM_coeFn μ hsupp lam α_tail f, Lp.coeFn_smul z f] with t h1 h2 h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3 ⊢
    rw [h1, h2, h3]; ring
  constructor
  · ext1 f
    apply Lp.ext
    filter_upwards [mulFunCLM_coeFn μ g hg δ⁻¹ (inv_pos.mpr hδ).le hb
        ((mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) f),
      hsub_coe f, hdist] with t h1 h2 h3
    have hne : ((lam + α_tail * t : ℝ) : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ h3)
    change R ((mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) f) t = f t
    rw [h1, h2]
    dsimp only [g]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · ext1 f
    apply Lp.ext
    filter_upwards [hsub_coe (R f),
      mulFunCLM_coeFn μ g hg δ⁻¹ (inv_pos.mpr hδ).le hb f, hdist] with t h1 h2 h3
    have hne : ((lam + α_tail * t : ℝ) : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ h3)
    change (mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (R f) t = f t
    rw [h1, h2]
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Spectral inclusion for `mulAffineCLM`:
`spectrum ℂ (mulAffineCLM μ hsupp lam α_tail) ⊆ ((↑) : ℝ → ℂ) '' ((fun t => lam + α_tail * t) '' μ.support)`. -/
lemma mulAffineCLM_spectrum_subset (μ : Measure ℝ) (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (lam α_tail : ℝ) :
    spectrum ℂ (mulAffineCLM μ hsupp lam α_tail) ⊆
      ((↑) : ℝ → ℂ) '' ((fun t => lam + α_tail * t) '' μ.support) := by
  intro z hz
  by_contra hnot
  by_cases him : z.im ≠ 0
  · have hunit := complex_selfAdj_isUnit_of_im_ne_zero (mulAffineCLM_selfAdj μ hsupp lam α_tail) him
    have hunit' : IsUnit (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulAffineCLM μ hsupp lam α_tail) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hneg : z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - mulAffineCLM μ hsupp lam α_tail =
          -(mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by abel
      rw [hneg]; exact hunit.neg
    exact hz hunit'
  · push Not at him
    set r : ℝ := z.re
    have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simpa using him)
    have hr_not : r ∉ (fun t => lam + α_tail * t) '' μ.support := fun hr =>
      hnot ⟨r, hr, hz_eq.symm⟩
    have hsupp_sub : μ.support ⊆ Set.Icc (-1 : ℝ) 1 :=
      Measure.support_subset_of_isClosed isClosed_Icc hsupp
    have hcomp : IsCompact ((fun t => lam + α_tail * t) '' μ.support) :=
      (isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsupp_sub).image (by fun_prop)
    have hopen : IsOpen ((fun t => lam + α_tail * t) '' μ.support)ᶜ := hcomp.isClosed.isOpen_compl
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen r hr_not
    have hdist : ∀ᵐ t ∂μ, δ ≤ ‖((lam + α_tail * t : ℝ) : ℂ) - z‖ := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
      rw [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_contra hlt
      push Not at hlt
      have hmem : lam + α_tail * t ∈ Metric.ball r δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hlt
      exact hball hmem ⟨t, ht, rfl⟩
    obtain ⟨hL, hR⟩ := mulAffineCLM_isUnit_and_inv_of_dist μ hsupp lam α_tail z hδ_pos hdist
    have hunit : IsUnit (mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) :=
      ⟨⟨_, _, hR, hL⟩, rfl⟩
    have hunit' : IsUnit (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulAffineCLM μ hsupp lam α_tail) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hneg : z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - mulAffineCLM μ hsupp lam α_tail =
          -(mulAffineCLM μ hsupp lam α_tail - z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by abel
      rw [hneg]; exact hunit.neg
    exact hz hunit'

/-- For an atom-free finite measure `μ` on `ℝ` and any `t₀ ∈ μ.support`, there exist pairwise
disjoint measurable positive-measure sets `E_n ⊆ Metric.ball t₀ (1 / (n + 1))`. -/
lemma exists_disjoint_pos_measure_balls (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    {t₀ : ℝ} (ht₀ : t₀ ∈ μ.support) :
    ∃ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) ∧ (∀ n, 0 < μ (E n)) ∧
      (∀ n, E n ⊆ Metric.ball t₀ (1 / ((n : ℝ) + 1))) ∧ Pairwise (Function.onFun Disjoint E) := by
  have hsing : μ ({t₀} : Set ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < μ ({t₀} : Set ℝ) := pos_iff_ne_zero.mpr hne
    exact (NoAtoms.not_isAtom (μ := μ) ({t₀} : Set ℝ)) (Measure.isAtom_singleton_iff.mpr hpos)
  have hshrink : ∀ r : ℝ, 0 < r → ∀ bound : ℝ, 0 < bound →
      ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ r' ≤ bound ∧ μ (Metric.ball t₀ r') < μ (Metric.ball t₀ r) := by
    intro r hr bound hbound
    have hpos_r : 0 < μ (Metric.ball t₀ r) :=
      (Measure.mem_support_iff_forall t₀).mp ht₀ (Metric.ball t₀ r) (Metric.ball_mem_nhds t₀ hr)
    let B : ℕ → Set ℝ := fun k => Metric.ball t₀ (min bound (r / ((k : ℝ) + 2)))
    have hB_anti : Antitone B := fun m n hmn =>
      Metric.ball_subset_ball (min_le_min_left bound
        (div_le_div_of_nonneg_left hr.le (by positivity) (by gcongr)))
    have hB_meas : ∀ k, NullMeasurableSet (B k) μ := fun k =>
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have hInter : (⋂ k : ℕ, B k) = {t₀} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_singleton_iff, B, Metric.mem_ball]
      constructor
      · intro hall
        by_contra hne
        have hd : 0 < dist x t₀ := dist_pos.mpr hne
        obtain ⟨k, hk⟩ := exists_nat_gt (r / dist x t₀)
        have hlt := lt_of_lt_of_le (hall k) (min_le_right _ _)
        have h1 : r < (k : ℝ) * dist x t₀ := (div_lt_iff₀ hd).mp hk
        have h2 : dist x t₀ * ((k : ℝ) + 2) < r := (lt_div_iff₀ (by positivity)).mp hlt
        nlinarith
      · rintro rfl k
        rw [dist_self]
        exact lt_min hbound (by positivity)
    have htend : Tendsto (fun k => μ (B k)) atTop (𝓝 (μ ({t₀} : Set ℝ))) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top μ _⟩
    rw [hsing] at htend
    have hev : ∀ᶠ k in atTop, μ (B k) < μ (Metric.ball t₀ r) :=
      htend.eventually (gt_mem_nhds hpos_r)
    obtain ⟨k, hk⟩ := hev.exists
    set r' := min bound (r / ((k : ℝ) + 2))
    have hr'_pos : 0 < r' := lt_min hbound (by positivity)
    have hr'_lt : r' < r := lt_of_le_of_lt (min_le_right _ _) (by
      rw [div_lt_iff₀ (by positivity)]; nlinarith)
    exact ⟨r', hr'_pos, hr'_lt, min_le_left _ _, hk⟩
  let buildR : (n : ℕ) → { r : ℝ // 0 < r ∧ r ≤ 1 / ((n : ℝ) + 1) } :=
    Nat.rec
      ⟨1, zero_lt_one, by norm_num⟩
      (fun n prev =>
        let h := hshrink prev.1 prev.2.1 (1 / ((n : ℝ) + 2)) (by positivity)
        ⟨Classical.choose h, (Classical.choose_spec h).1,
          by
            have h2 : ((n.succ : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
            rw [h2]
            exact (Classical.choose_spec h).2.2.1⟩)
  let r : ℕ → ℝ := fun n => (buildR n).1
  have hr_step : ∀ n : ℕ, r (n + 1) < r n ∧ μ (Metric.ball t₀ (r (n + 1))) < μ (Metric.ball t₀ (r n)) := by
    intro n
    let prev := buildR n
    let h := hshrink prev.1 prev.2.1 (1 / ((n : ℝ) + 2)) (by positivity)
    exact ⟨(Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2.2⟩
  have hr_anti : ∀ {m n : ℕ}, m ≤ n → r n ≤ r m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k hmk ih => exact (hr_step k).1.le.trans ih
  let E : ℕ → Set ℝ := fun n => Metric.ball t₀ (r n) \ Metric.ball t₀ (r (n + 1))
  refine ⟨E, fun n => Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet,
    fun n => ?_, fun n => ?_, fun m n hmn => ?_⟩
  · have hsub : Metric.ball t₀ (r (n + 1)) ⊆ Metric.ball t₀ (r n) :=
      Metric.ball_subset_ball (hr_step n).1.le
    rw [measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet (measure_ne_top μ _)]
    exact tsub_pos_of_lt (hr_step n).2
  · exact Set.sdiff_subset.trans (Metric.ball_subset_ball (buildR n).2.2)
  · rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : r n ≤ r (m + 1) := hr_anti (Nat.succ_le_of_lt hlt)
      exact hxm.2 (Metric.ball_subset_ball hle hxn.1)
    · have hle : r m ≤ r (n + 1) := hr_anti (Nat.succ_le_of_lt hgt)
      exact hxn.2 (Metric.ball_subset_ball hle hxm.1)

/-- **Exact Weyl essential spectrum of `mulAffineCLM`**:
for any atom-free probability measure `μ` supported in `[-1, 1]` and `0 < α_tail`,
`weylEssSpec (mulAffineCLM μ hsupp lam α_tail) = (fun t => lam + α_tail * t) '' μ.support`. -/
theorem mulAffineCLM_essSpec_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (lam α_tail : ℝ) (hα : 0 < α_tail) :
    weylEssSpec (mulAffineCLM μ hsupp lam α_tail) =
      (fun t => lam + α_tail * t) '' μ.support := by
  apply Set.Subset.antisymm
  · intro x hx
    have hspec := mulAffineCLM_spectrum_subset μ hsupp lam α_tail
      (weylEssSpec_subset_spectrum (mulAffineCLM μ hsupp lam α_tail) hx)
    rcases hspec with ⟨y, hy, hyx⟩
    have hxy : y = x := Complex.ofReal_injective hyx
    rwa [← hxy]
  · rintro _ ⟨t₀, ht₀, rfl⟩
    obtain ⟨E, hE_meas, hE_pos, hE_ball, hE_disj⟩ := exists_disjoint_pos_measure_balls μ ht₀
    have hμ_real_pos : ∀ n, 0 < μ.real (E n) := fun n =>
      ENNReal.toReal_pos (hE_pos n).ne' (measure_ne_top μ (E n))
    let u : ℕ → Lp ℂ 2 μ := fun n =>
      (((Real.sqrt (μ.real (E n)))⁻¹ : ℝ) : ℂ) •
        indicatorConstLp 2 (hE_meas n) (measure_ne_top μ (E n)) (1 : ℂ)
    have hu_orth : Orthonormal ℂ u := by
      refine ⟨fun n => ?_, fun m n hmn => ?_⟩
      · have hsq : ‖u n‖ ^ 2 = 1 := by
          have hre : ‖u n‖ ^ 2 = RCLike.re ⟪u n, u n⟫_ℂ := (inner_self_eq_norm_sq (u n)).symm
          rw [hre]
          dsimp only [u]
          rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            L2.inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self]
          have hsr_pos : 0 < Real.sqrt (μ.real (E n)) := Real.sqrt_pos.mpr (hμ_real_pos n)
          have hmul : (((Real.sqrt (μ.real (E n)))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (μ.real (E n)))⁻¹ : ℝ) : ℂ) * ((μ.real (E n) : ℝ) : ℂ) = 1 := by
            norm_cast
            have hsq_sr : Real.sqrt (μ.real (E n)) * Real.sqrt (μ.real (E n)) = μ.real (E n) :=
              Real.mul_self_sqrt (hμ_real_pos n).le
            field_simp [hsr_pos.ne']
            linarith [hsq_sr]
          rw [RCLike.re_eq_complex_re, RCLike.ofReal_eq_complex_ofReal, ← mul_assoc, hmul, Complex.one_re]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      · dsimp only [u]
        rw [inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
        have hinter : E m ∩ E n = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hE_disj hmn)
        rw [hinter]
        simp [Measure.real]
    refine ⟨u, hu_orth, ?_⟩
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n : ℕ => α_tail * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := α_tail)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hdiff_coe : (((mulAffineCLM μ hsupp lam α_tail -
        ((lam + α_tail * t₀ : ℝ) : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (u n) : Lp ℂ 2 μ) : ℝ → ℂ)
        =ᵐ[μ] fun t => ((α_tail * (t - t₀) : ℝ) : ℂ) * (u n) t := by
      change ((mulAffineCLM μ hsupp lam α_tail (u n) - ((lam + α_tail * t₀ : ℝ) : ℂ) • u n : Lp ℂ 2 μ) : ℝ → ℂ)
        =ᵐ[μ] _
      filter_upwards [Lp.coeFn_sub (mulAffineCLM μ hsupp lam α_tail (u n))
          (((lam + α_tail * t₀ : ℝ) : ℂ) • u n),
        mulAffineCLM_coeFn μ hsupp lam α_tail (u n),
        Lp.coeFn_smul ((lam + α_tail * t₀ : ℝ) : ℂ) (u n)] with t h1 h2 h3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3 ⊢
      rw [h1, h2, h3]
      push_cast; ring
    have hu_zero_outside : ∀ᵐ t ∂μ, t ∉ E n → (u n) t = 0 := by
      filter_upwards [Lp.coeFn_smul (((Real.sqrt (μ.real (E n)))⁻¹ : ℝ) : ℂ)
          (indicatorConstLp 2 (hE_meas n) (measure_ne_top μ (E n)) (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (s := E n) (hs := hE_meas n)
          (hμs := measure_ne_top μ (E n)) (c := (1 : ℂ))] with t h1 h2 ht
      dsimp only [u]
      rw [h1, Pi.smul_apply, h2, Set.indicator_of_notMem ht, smul_zero]
    have hpt : ∀ᵐ t ∂μ,
        ‖((mulAffineCLM μ hsupp lam α_tail -
          ((lam + α_tail * t₀ : ℝ) : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (u n)) t‖ ≤
        (α_tail * (1 / ((n : ℝ) + 1))) * ‖(u n) t‖ := by
      filter_upwards [hdiff_coe, hu_zero_outside] with t h1 h2
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hα]
      by_cases ht : t ∈ E n
      · have hdist : |t - t₀| < 1 / ((n : ℝ) + 1) := by
          simpa [Metric.mem_ball, Real.dist_eq] using hE_ball n ht
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist.le hα.le) (norm_nonneg _)
      · rw [h2 ht, norm_zero, mul_zero, mul_zero]
    have hel := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hpt 2
    have hfin : ENNReal.ofReal (α_tail * (1 / ((n : ℝ) + 1))) * eLpNorm (u n) 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (u n))
    rw [Lp.norm_def]
    calc (eLpNorm _ 2 μ).toReal
        ≤ (ENNReal.ofReal (α_tail * (1 / ((n : ℝ) + 1))) * eLpNorm (u n) 2 μ).toReal :=
          ENNReal.toReal_mono hfin hel
      _ = (ENNReal.ofReal (α_tail * (1 / ((n : ℝ) + 1)))).toReal * (eLpNorm (u n) 2 μ).toReal :=
          ENNReal.toReal_mul
      _ = (α_tail * (1 / ((n : ℝ) + 1))) * ‖u n‖ := by
          rw [ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def]
      _ = α_tail * (1 / ((n : ℝ) + 1)) := by rw [hu_orth.1 n, mul_one]

/-- Exact complex spectrum of `mulAffineCLM` for an atom-free probability measure `μ`. -/
theorem mulAffineCLM_spectrum_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (lam α_tail : ℝ) (hα : 0 < α_tail) :
    spectrum ℂ (mulAffineCLM μ hsupp lam α_tail) =
      ((↑) : ℝ → ℂ) '' ((fun t => lam + α_tail * t) '' μ.support) := by
  apply Set.Subset.antisymm (mulAffineCLM_spectrum_subset μ hsupp lam α_tail)
  rintro _ ⟨x, hx, rfl⟩
  rw [← mulAffineCLM_essSpec_eq μ hsupp lam α_tail hα] at hx
  exact weylEssSpec_subset_spectrum (mulAffineCLM μ hsupp lam α_tail) hx

/-- **Endpoint inverse-moment Cauchy–Schwarz bound on `Lp ℂ 2 μ`**:
for any atom-free probability measure `μ` supported in `[-1, 1]`, sign `σ ∈ {±1}`, and finite
endpoint inverse moment `∫ (1 - σ * t)⁻¹ ∂μ ≤ C_μ`, every `f : Lp ℂ 2 μ` satisfies
`‖⟪constOneLp μ, f⟫_ℂ‖² ≤ C_μ * (⟪f, (1 - σ • mulCoordCLM μ hsupp) f⟫_ℂ).re`. -/
theorem mulCoordCLM_endpoint_inverse_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {σ : ℝ} (hσ : σ ^ 2 = 1) {C_μ : ℝ} (hC_nn : 0 ≤ C_μ)
    (hint : Integrable (fun t : ℝ => (1 - σ * t)⁻¹) μ)
    (hC : ∫ t, (1 - σ * t)⁻¹ ∂μ ≤ C_μ) (f : Lp ℂ 2 μ) :
    ‖⟪constOneLp μ, f⟫_ℂ‖ ^ 2 ≤
      C_μ * (⟪f, ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) f⟫_ℂ).re := by
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using this)
  have hsing : μ ({σ} : Set ℝ) = 0 := by
    by_contra hne
    exact (NoAtoms.not_isAtom (μ := μ) ({σ} : Set ℝ))
      (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hne))
  have hae_pos : ∀ᵐ t ∂μ, 0 < 1 - σ * t := by
    have hae_icc : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.mpr hsupp
    have hae_ne : ∀ᵐ t ∂μ, t ≠ σ := by
      have : ({σ} : Set ℝ)ᶜ ∈ ae μ := mem_ae_iff.mpr (by simpa using hsing)
      exact this
    filter_upwards [hae_icc, hae_ne] with t ht hne
    have hprod_le : σ * t ≤ 1 := by
      have h1 : |σ * t| ≤ 1 := by
        rw [abs_mul, hσ_abs, one_mul, abs_le]; exact ⟨ht.1, ht.2⟩
      exact (le_abs_self _).trans h1
    have hprod_ne : σ * t ≠ 1 := by
      intro heq
      have ht_eq : t = σ := by
        calc t = (σ ^ 2) * t := by rw [hσ, one_mul]
          _ = σ * (σ * t) := by ring
          _ = σ := by rw [heq, mul_one]
      exact hne ht_eq
    linarith [lt_of_le_of_ne hprod_le hprod_ne]
  have hf_int_sq : Integrable (fun t => ‖f t‖ ^ 2) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) f f
    refine (h.re).congr ?_
    filter_upwards with t
    change (⟪f t, f t⟫_ℂ).re = ‖f t‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      show ((‖f t‖ : ℂ) ^ 2) = ((‖f t‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hf_int_norm : Integrable (fun t => ‖f t‖) μ :=
    ((Lp.memLp f).integrable one_le_two).norm
  have hQ_int : Integrable (fun t => (1 - σ * t) * ‖f t‖ ^ 2) μ := by
    refine (hf_int_sq.const_mul 2).mono'
      (((continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        hf_int_sq.aestronglyMeasurable) ?_
    have hae_icc : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.mpr hsupp
    filter_upwards [hae_icc] with t ht
    have h1 : |1 - σ * t| ≤ 2 := by
      have hst : |σ * t| ≤ 1 := by rw [abs_mul, hσ_abs, one_mul, abs_le]; exact ⟨ht.1, ht.2⟩
      calc |1 - σ * t| ≤ |1| + |σ * t| := abs_sub _ _
        _ ≤ 1 + 1 := by rw [abs_one]; linarith
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f t‖)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hQ_eq : (⟪f, ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) f⟫_ℂ).re =
      ∫ t, (1 - σ * t) * ‖f t‖ ^ 2 ∂μ := by
    have hinner : ⟪f, ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) f⟫_ℂ =
        ∫ t, (((1 - σ * t) * ‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f ((σ : ℂ) • mulCoordCLM μ hsupp f),
        Lp.coeFn_smul (σ : ℂ) (mulCoordCLM μ hsupp f), mulCoordCLM_coeFn μ hsupp f] with t h1 h2 h3
      change ⟪f t, (f - (σ : ℂ) • mulCoordCLM μ hsupp f) t⟫_ℂ = _
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, h3, RCLike.inner_apply]
      have hmul : f t * conj (f t) = ((‖f t‖ : ℂ) ^ 2) := by
        rw [RCLike.mul_conj, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      linear_combination (1 - (σ : ℂ) * (t : ℂ)) * hmul
    rw [hinner]
    have hcomm := (Complex.reCLM.integral_comp_comm hQ_int.ofReal).symm
    exact hcomm.trans (integral_congr_ae (Eventually.of_forall fun t => Complex.ofReal_re _))
  set X : ℝ := ‖⟪constOneLp μ, f⟫_ℂ‖
  set Q : ℝ := (⟪f, ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - (σ : ℂ) • mulCoordCLM μ hsupp) f⟫_ℂ).re
  have hX_nn : 0 ≤ X := norm_nonneg _
  have hQ_nn : 0 ≤ Q := by
    rw [show Q = ∫ t, (1 - σ * t) * ‖f t‖ ^ 2 ∂μ from hQ_eq]
    exact integral_nonneg_of_ae (hae_pos.mono fun t ht => mul_nonneg ht.le (sq_nonneg _))
  have hX_le : X ≤ ∫ t, ‖f t‖ ∂μ := by
    dsimp only [X]
    rw [inner_constOneLp_eq_integral]
    exact norm_integral_le_integral_norm _
  have hamgm : ∀ r : ℝ, 0 < r → 2 * X ≤ r * C_μ + r⁻¹ * Q := by
    intro r hr
    have hpt : ∀ᵐ t ∂μ, 2 * ‖f t‖ ≤ r * (1 - σ * t)⁻¹ + r⁻¹ * ((1 - σ * t) * ‖f t‖ ^ 2) := by
      filter_upwards [hae_pos] with t ht
      have hsq : 0 ≤ (r * (1 - σ * t)⁻¹ - ‖f t‖) ^ 2 := sq_nonneg _
      have hne : r * (1 - σ * t)⁻¹ ≠ 0 := mul_ne_zero hr.ne' (inv_ne_zero ht.ne')
      have hpos : 0 < r * (1 - σ * t)⁻¹ := mul_pos hr (inv_pos.mpr ht)
      have h1 : 0 ≤ r * (1 - σ * t)⁻¹ + r⁻¹ * ((1 - σ * t) * ‖f t‖ ^ 2) - 2 * ‖f t‖ := by
        have hid : r * (1 - σ * t)⁻¹ + r⁻¹ * ((1 - σ * t) * ‖f t‖ ^ 2) - 2 * ‖f t‖ =
            (r * (1 - σ * t)⁻¹)⁻¹ * (r * (1 - σ * t)⁻¹ - ‖f t‖) ^ 2 := by
          field_simp [hr.ne', ht.ne']; ring
        rw [hid]
        exact mul_nonneg (inv_pos.mpr hpos).le hsq
      linarith
    have hrhs_int : Integrable (fun t => r * (1 - σ * t)⁻¹ + r⁻¹ * ((1 - σ * t) * ‖f t‖ ^ 2)) μ :=
      (hint.const_mul r).add (hQ_int.const_mul r⁻¹)
    have hint_le := integral_mono_ae (hf_int_norm.const_mul 2) hrhs_int hpt
    rw [integral_const_mul, integral_add (hint.const_mul r) (hQ_int.const_mul r⁻¹),
      integral_const_mul, integral_const_mul, ← hQ_eq] at hint_le
    have hC_step : r * ∫ t, (1 - σ * t)⁻¹ ∂μ ≤ r * C_μ := mul_le_mul_of_nonneg_left hC hr.le
    linarith
  by_cases hC0 : C_μ = 0
  · have hX0 : X = 0 := by
      by_contra hne
      have hXp : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hne)
      have h := hamgm ((Q + 1) / X) (by positivity)
      rw [hC0, mul_zero, zero_add] at h
      have hinv : ((Q + 1) / X)⁻¹ * Q = X * Q / (Q + 1) := by field_simp [hXp.ne']
      rw [hinv] at h
      have hlt : X * Q / (Q + 1) < X := by
        rw [div_lt_iff₀ (by linarith : 0 < Q + 1)]; nlinarith
      linarith
    rw [hX0, hC0]; norm_num
  · by_cases hQ0 : Q = 0
    · have hX0 : X = 0 := by
        by_contra hne
        have hXp : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hne)
        have hCp : 0 < C_μ := lt_of_le_of_ne hC_nn (Ne.symm hC0)
        have h := hamgm (X / C_μ) (div_pos hXp hCp)
        rw [hQ0, mul_zero, add_zero, div_mul_cancel₀ _ hCp.ne'] at h
        linarith
      rw [hX0, hQ0]; norm_num
    · have hCp : 0 < C_μ := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      have hQp : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
      set r := Real.sqrt (Q / C_μ)
      have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hQp hCp)
      have h := hamgm r hr
      have hr2 : r ^ 2 = Q / C_μ := Real.sq_sqrt (div_nonneg hQp.le hCp.le)
      have hrhs : r * C_μ + r⁻¹ * Q = 2 * Real.sqrt (C_μ * Q) := by
        have h1 : r * C_μ = Real.sqrt (C_μ * Q) := by
          have hsq : (r * C_μ) ^ 2 = C_μ * Q := by
            rw [mul_pow, hr2]; field_simp [hCp.ne']
          rw [← hsq, Real.sqrt_sq (mul_nonneg hr.le hCp.le)]
        have h2 : r⁻¹ * Q = Real.sqrt (C_μ * Q) := by
          have hsq : (r⁻¹ * Q) ^ 2 = C_μ * Q := by
            rw [mul_pow, inv_pow, hr2]; field_simp [hCp.ne', hQp.ne']
          rw [← hsq, Real.sqrt_sq (mul_nonneg (inv_pos.mpr hr).le hQp.le)]
        linarith
      rw [hrhs] at h
      have hle : X ≤ Real.sqrt (C_μ * Q) := by linarith
      calc X ^ 2 ≤ (Real.sqrt (C_μ * Q)) ^ 2 := pow_le_pow_left₀ hX_nn hle 2
        _ = C_μ * Q := Real.sq_sqrt (mul_nonneg hCp.le hQp.le)

/-- Strictly positive imaginary part of the upper-half-plane Borel transform of a probability
measure supported in `[-1, 1]`. -/
lemma borelTransform_im_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (lam α_tail : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (∫ t : ℝ, (((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂μ).im := by
  have hg_cont : Continuous (fun t : ℝ => (((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact hz.ne' him
  have hbd : ∀ t : ℝ, ‖(((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := fun t => by
    rw [norm_inv]
    have him : z.im ≤ ‖((lam + α_tail * t : ℝ) : ℂ) - z‖ := by
      have h := Complex.abs_im_le_norm (((lam + α_tail * t : ℝ) : ℂ) - z)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
      exact h
    exact inv_anti₀ hz him
  have hg_int : Integrable (fun t : ℝ => (((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹) μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable z.im⁻¹ (Eventually.of_forall hbd)
  have him_eq : (∫ t : ℝ, (((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂μ).im =
      ∫ t : ℝ, ((((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹).im ∂μ :=
    (Complex.imCLM.integral_comp_comm hg_int).symm
  rw [him_eq]
  set M : ℝ := |lam| + |α_tail| + |z.re| + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set c : ℝ := z.im / (M ^ 2 + z.im ^ 2)
  have hc_pos : 0 < c := div_pos hz (by positivity)
  have hpt : ∀ᵐ t ∂μ, c ≤ ((((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹).im := by
    have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.mpr hsupp
    filter_upwards [hae] with t ht
    have hre_le : |lam + α_tail * t - z.re| ≤ M := by
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      have h1 : |lam + α_tail * t - z.re| ≤ |lam| + |α_tail| * |t| + |z.re| := by
        calc |lam + α_tail * t - z.re|
            ≤ |lam + α_tail * t| + |z.re| := abs_sub _ _
          _ ≤ |lam| + |α_tail * t| + |z.re| := add_le_add (abs_add_le _ _) le_rfl
          _ = |lam| + |α_tail| * |t| + |z.re| := by rw [abs_mul]
      have h2 : |α_tail| * |t| ≤ |α_tail| := by
        calc |α_tail| * |t| ≤ |α_tail| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
          _ = |α_tail| := mul_one _
      dsimp only [M]; linarith
    have him_form : ((((lam + α_tail * t : ℝ) : ℂ) - z)⁻¹).im =
        z.im / ((lam + α_tail * t - z.re) ^ 2 + z.im ^ 2) := by
      rw [Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        zero_sub, neg_neg, mul_neg, neg_mul, neg_neg]
      ring
    rw [him_form]
    have hden_le : (lam + α_tail * t - z.re) ^ 2 + z.im ^ 2 ≤ M ^ 2 + z.im ^ 2 := by
      have hsq : (lam + α_tail * t - z.re) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      linarith
    exact div_le_div_of_nonneg_left hz.le (by positivity) hden_le
  have hle := integral_mono_ae (integrable_const c) hg_int.im hpt
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hle
  exact lt_of_lt_of_le hc_pos hle

end L2MultiplicationOperators

section ComplexFiniteMatrices

/-- Embedding a real vector `v : ι → ℝ` into `EuclideanSpace ℂ ι`. -/
def toComplexVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => (v i : ℂ))

@[simp]
lemma toComplexVec_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    (toComplexVec v).ofLp i = (v i : ℂ) := rfl

/-- Complexification of a real matrix `M : Matrix ι₁ ι₂ ℝ` as a bounded `ℂ`-linear map
`EuclideanSpace ℂ ι₂ →L[ℂ] EuclideanSpace ℂ ι₁`. -/
def matCLMℂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ ℝ) :
    EuclideanSpace ℂ ι₂ →L[ℂ] EuclideanSpace ℂ ι₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (M.map Complex.ofReal *ᵥ x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }

@[simp]
lemma matCLMℂ_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℂ ι₂) (i : ι₁) :
    (matCLMℂ M x).ofLp i = ∑ j : ι₂, (M i j : ℂ) * x.ofLp j := rfl

lemma matCLMℂ_comp {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (M : Matrix ι₁ ι₂ ℝ) (K : Matrix ι₂ ι₃ ℝ) :
    (matCLMℂ M).comp (matCLMℂ K) = matCLMℂ (M * K) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, matCLMℂ_apply, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

lemma matCLMℂ_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matCLMℂ (1 : Matrix ι ι ℝ) = (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  ext x i
  simp only [matCLMℂ_apply, one_apply_eq_self, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

lemma matCLMℂ_add {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M K : Matrix ι₁ ι₂ ℝ) :
    matCLMℂ (M + K) = matCLMℂ M + matCLMℂ K := by
  ext x i
  simp only [matCLMℂ_apply, add_apply, PiLp.add_apply, Matrix.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib]

lemma matCLMℂ_apply_toComplexVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (v : ι₂ → ℝ) :
    matCLMℂ M (toComplexVec v) = toComplexVec (M *ᵥ v) := by
  ext i
  simp [matCLMℂ_apply, toComplexVec_apply, Matrix.mulVec, dotProduct]

lemma matCLMℂ_selfAdj {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    ∀ x y : EuclideanSpace ℂ ι, ⟪matCLMℂ M x, y⟫_ℂ = ⟪x, matCLMℂ M y⟫_ℂ := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, matCLMℂ_apply, map_sum, map_mul,
    Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]; ring

lemma matCLMℂ_re_quad_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x : EuclideanSpace ℂ ι) :
    (⟪x, matCLMℂ M x⟫_ℂ).re =
      (fun j => (x.ofLp j).re) ⬝ᵥ (M *ᵥ fun j => (x.ofLp j).re) +
      (fun j => (x.ofLp j).im) ⬝ᵥ (M *ᵥ fun j => (x.ofLp j).im) := by
  set a : ι → ℝ := fun j => (x.ofLp j).re
  set b : ι → ℝ := fun j => (x.ofLp j).im
  have h1 : (⟪x, matCLMℂ M x⟫_ℂ).re =
      ∑ i : ι, ∑ j : ι, M i j * (a i * a j + b i * b j) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, matCLMℂ_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre : (((M i j : ℂ) * x.ofLp j) * conj (x.ofLp i)).re =
        M i j * (a i * a j + b i * b j) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, a, b]
      ring
    exact hre
  have h2 : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) =
      ∑ i : ι, ∑ j : ι, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact h1.trans h2.symm

lemma norm_sq_complexVec_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 =
      (fun j => (x.ofLp j).re) ⬝ᵥ (fun j => (x.ofLp j).re) +
      (fun j => (x.ofLp j).im) ⬝ᵥ (fun j => (x.ofLp j).im) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Complex.sq_norm (x.ofLp i)
  rw [Complex.normSq_apply] at h
  linarith

lemma norm_sq_inner_toComplexVec {ι : Type*} [Fintype ι] (v : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ‖⟪toComplexVec v, x⟫_ℂ‖ ^ 2 =
      (v ⬝ᵥ fun j => (x.ofLp j).re) ^ 2 + (v ⬝ᵥ fun j => (x.ofLp j).im) ^ 2 := by
  have hre : (⟪toComplexVec v, x⟫_ℂ).re = v ⬝ᵥ fun j => (x.ofLp j).re := by
    rw [PiLp.inner_apply, Complex.re_sum, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [RCLike.inner_apply, toComplexVec_apply, mul_comm]
  have him : (⟪toComplexVec v, x⟫_ℂ).im = v ⬝ᵥ fun j => (x.ofLp j).im := by
    rw [PiLp.inner_apply, Complex.im_sum, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [RCLike.inner_apply, toComplexVec_apply, mul_comm]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring

lemma inner_toComplexVec_symm_of_realSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (z : ℂ)
    (R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hR_right : (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).comp R = 1)
    (u v : ι → ℝ) :
    ⟪toComplexVec u, R (toComplexVec v)⟫_ℂ = ⟪toComplexVec v, R (toComplexVec u)⟫_ℂ := by
  -- Use complex conjugation map `conjVec` on `EuclideanSpace ℂ ι`: `conj (R x) = R* (conj x)`
  let conjVec : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun x => WithLp.toLp 2 (fun i => conj (x.ofLp i))
  have hconj_invol : ∀ x, conjVec (conjVec x) = x := fun x => by ext i; simp [conjVec]
  have hconj_inner : ∀ x y, ⟪conjVec x, conjVec y⟫_ℂ = ⟪y, x⟫_ℂ := fun x y => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conjVec, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hconj_real : ∀ w : ι → ℝ, conjVec (toComplexVec w) = toComplexVec w := fun w => by
    ext i; simp [conjVec, toComplexVec]
  have hconj_M : ∀ x, matCLMℂ M (conjVec x) = conjVec (matCLMℂ M x) := fun x => by
    ext i
    simp only [matCLMℂ_apply, conjVec, map_sum, map_mul, Complex.conj_ofReal]
  have hconj_S : ∀ x,
      (matCLMℂ M - conj z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) (conjVec x) =
      conjVec ((matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) x) := fun x => by
    ext i
    change (matCLMℂ M (conjVec x)).ofLp i - conj z * (conjVec x).ofLp i =
      conj ((matCLMℂ M x).ofLp i - z * x.ofLp i)
    rw [hconj_M x, map_sub, map_mul]
  set x := R (toComplexVec u)
  set y := R (toComplexVec v)
  have hSx : (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) x = toComplexVec u := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (toComplexVec u)) hR_right
  have hSy : (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) y = toComplexVec v := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (toComplexVec v)) hR_right
  have hSstar_adj : ∀ a b,
      ⟪(matCLMℂ M - conj z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) a, b⟫_ℂ =
      ⟪a, (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) b⟫_ℂ := fun a b => by
    change ⟪matCLMℂ M a - conj z • a, b⟫_ℂ = ⟪a, matCLMℂ M b - z • b⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_conj, matCLMℂ_selfAdj hM]
  set x := R (toComplexVec u)
  set y := R (toComplexVec v)
  have hSx : (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) x = toComplexVec u := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (toComplexVec u)) hR_right
  have hSy : (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) y = toComplexVec v := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (toComplexVec v)) hR_right
  calc ⟪toComplexVec u, y⟫_ℂ
      = ⟪conjVec (toComplexVec u), y⟫_ℂ := by rw [hconj_real u]
    _ = ⟪conjVec ((matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) x), y⟫_ℂ := by
          rw [hSx]
    _ = ⟪(matCLMℂ M - conj z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) (conjVec x), y⟫_ℂ := by
          rw [← hconj_S x]
    _ = ⟪conjVec x, (matCLMℂ M - z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) y⟫_ℂ :=
          hSstar_adj (conjVec x) y
    _ = ⟪conjVec x, toComplexVec v⟫_ℂ := by rw [hSy]
    _ = ⟪conjVec x, conjVec (toComplexVec v)⟫_ℂ := by rw [hconj_real v]
    _ = ⟪toComplexVec v, x⟫_ℂ := hconj_inner x (toComplexVec v)

end ComplexFiniteMatrices

section UnifiedChannelModel

/-- Complex prescribed-measure tail Hilbert space `⊕_{i=1}^s L²(ℝ, dμ_i; ℂ)`. -/
abbrev ChannelTail {s : ℕ} (μ : Fin s → Measure ℝ) :=
  PiLp 2 (fun i : Fin s => Lp ℂ 2 (μ i))

/-- Unified complex channel Hilbert space `ℂ^{mN} ⊕₂ (⊕_{i=1}^s L²(ℝ, dμ_i; ℂ))`. -/
abbrev ChannelSpace (m N : ℕ) {s : ℕ} (μ : Fin s → Measure ℝ) :=
  WithLp 2 (EuclideanSpace ℂ (Fin m × Fin N) × ChannelTail μ)

/-- Complex tail operator `⊕_i mulAffineCLM (μ i) (hsupp i) (sd.lam i) α_tail`. -/
def channelTailOp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    ChannelTail μ →L[ℂ] ChannelTail μ :=
  piDiagCLM fun i => mulAffineCLM (μ i) (hsupp i) (sd.lam i) α_tail

/-- Complex tail perturbation `⊕_i α_tail • mulCoordCLM (μ i) (hsupp i)`. -/
def channelTailPert {s : ℕ} (μ : Fin s → Measure ℝ)
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    ChannelTail μ →L[ℂ] ChannelTail μ :=
  piDiagCLM fun i => (α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i)

/-- Complex core operator `A₀_ch = (I_m ⊗ A) ⊕ (⊕_i λ_i I_{L²(μ_i)})`. -/
def channelCoreOp (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) :
    ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ :=
  prodDiagCLM (matCLMℂ (coreMatrix m A))
    (piDiagCLM fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i)))

/-- Complex tail coupling vector `h_coup = (0, (ξ_i • 1_{L²(μ_i)})_i)`. -/
def channelCouplingVec (m N : ℕ) {s : ℕ} (μ : Fin s → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ξ : Fin s → ℝ) :
    ChannelSpace m N μ :=
  WithLp.toLp 2 ((0 : EuclideanSpace ℂ (Fin m × Fin N)),
    WithLp.toLp 2 (fun i : Fin s => (ξ i : ℂ) • constOneLp (μ i)))

/-- Finite-part embedding `(v, 0)` into `ChannelSpace m N μ`. -/
def channelFinEmbed (m N : ℕ) {s : ℕ} (μ : Fin s → Measure ℝ)
    (v : Fin m × Fin N → ℝ) : ChannelSpace m N μ :=
  WithLp.toLp 2 (toComplexVec v, (0 : ChannelTail μ))

/-- Complex uncoupled channel operator `A_unc = B_fin ⊕ (⊕_i (λ_i + α_tail M_t))`. -/
def channelUncoupledOp {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (B_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (μ : Fin sd.s → Measure ℝ) (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ :=
  prodDiagCLM (matCLMℂ B_fin) (channelTailOp sd μ hsupp α_tail)

/-- Complex coupled perturbation `Δ_coup = (Δ_fin ⊕ J_tail) + ω (h_coup χ* + χ h_coup*)`. -/
def channelCoupledDelta {m N : ℕ} {s : ℕ}
    (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (μ : Fin s → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ) :
    ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ :=
  prodDiagCLM (matCLMℂ Δ_fin) (channelTailPert μ hsupp α_tail) +
    (ω : ℂ) • (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
      rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ))

/-- Unified complex coupled channel operator `A_coup = A₀_ch + Δ_coup`. -/
def channelCoupledOp {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ) :
    ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ :=
  channelCoreOp m sd μ + channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω

lemma channelCoupledOp_eq_uncoupled_add {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ) :
    channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω =
      channelUncoupledOp sd (coreMatrix m A + Δ_fin) μ hsupp α_tail +
        (ω : ℂ) • (rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
          rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ)) := by
  dsimp only [channelCoupledOp, channelCoupledDelta]
  rw [← add_assoc]
  congr 1
  ext1 x
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change matCLMℂ (coreMatrix m A) (WithLp.ofLp x).1 + matCLMℂ Δ_fin (WithLp.ofLp x).1 =
      matCLMℂ (coreMatrix m A + Δ_fin) (WithLp.ofLp x).1
    rw [matCLMℂ_add, add_apply]
  · ext i
    rfl

lemma channelSpace_complete {m N s : ℕ} (μ : Fin s → Measure ℝ) :
    CompleteSpace (ChannelSpace m N μ) := by
  have : CompleteSpace (ChannelTail μ) :=
    completeSpace_of_cle (PiLp.continuousLinearEquiv 2 ℂ (fun i : Fin s => Lp ℂ 2 (μ i))).symm
  exact completeSpace_of_cle
    (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).symm

lemma channelTailOp_selfAdj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    ∀ x y : ChannelTail μ,
      ⟪channelTailOp sd μ hsupp α_tail x, y⟫_ℂ = ⟪x, channelTailOp sd μ hsupp α_tail y⟫_ℂ :=
  piDiagCLM_selfAdj fun i => mulAffineCLM_selfAdj (μ i) (hsupp i) (sd.lam i) α_tail

lemma channelTailPert_selfAdj {s : ℕ} (μ : Fin s → Measure ℝ)
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (α_tail : ℝ) :
    ∀ x y : ChannelTail μ,
      ⟪channelTailPert μ hsupp α_tail x, y⟫_ℂ = ⟪x, channelTailPert μ hsupp α_tail y⟫_ℂ :=
  piDiagCLM_selfAdj fun i f g => by
    change ⟪(α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i) f, g⟫_ℂ =
      ⟪f, (α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i) g⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mulCoordCLM_selfAdj]

lemma channelCoreOp_selfAdj (m : ℕ) {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (μ : Fin sd.s → Measure ℝ) :
    ∀ x y : ChannelSpace m N μ, ⟪channelCoreOp m sd μ x, y⟫_ℂ = ⟪x, channelCoreOp m sd μ y⟫_ℂ := by
  have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
    simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
  refine prodDiagCLM_selfAdj (matCLMℂ_selfAdj hAt) (piDiagCLM_selfAdj fun i f g => ?_)
  change ⟪(sd.lam i : ℂ) • f, g⟫_ℂ = ⟪f, (sd.lam i : ℂ) • g⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

lemma channelCoupledDelta_selfAdj {m N s : ℕ}
    {Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin s → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ) :
    ∀ x y : ChannelSpace m N μ,
      ⟪channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω x, y⟫_ℂ =
      ⟪x, channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω y⟫_ℂ := by
  intro x y
  set D := prodDiagCLM (matCLMℂ Δ_fin) (channelTailPert μ hsupp α_tail)
  set R2 := rankOneK (𝕜 := ℂ) (channelCouplingVec m N μ ξ) (channelFinEmbed m N μ χ_fin) +
      rankOneK (𝕜 := ℂ) (channelFinEmbed m N μ χ_fin) (channelCouplingVec m N μ ξ)
  have hD : ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ :=
    prodDiagCLM_selfAdj (matCLMℂ_selfAdj hΔ) (channelTailPert_selfAdj μ hsupp α_tail) x y
  have hR2 : ⟪R2 x, y⟫_ℂ = ⟪x, R2 y⟫_ℂ := rankOneK_symm_selfAdj _ _ x y
  change ⟪D x + (ω : ℂ) • R2 x, y⟫_ℂ = ⟪x, D y + (ω : ℂ) • R2 y⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hD, hR2]

lemma channelCoupledOp_selfAdj {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ) :
    ∀ x y : ChannelSpace m N μ,
      ⟪channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω x, y⟫_ℂ =
      ⟪x, channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω y⟫_ℂ := by
  intro x y
  have h1 := channelCoreOp_selfAdj m sd μ x y
  have h2 := channelCoupledDelta_selfAdj hΔ μ hsupp ξ χ_fin α_tail ω x y
  show ⟪channelCoreOp m sd μ x + channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω x, y⟫_ℂ =
    ⟪x, channelCoreOp m sd μ y + channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω y⟫_ℂ
  rw [inner_add_left, inner_add_right, h1, h2]

/-- **Complex spectral containment for any bounded perturbation `‖Δ‖ ≤ α` of `channelCoreOp`**:
every `z ∈ spectrum ℂ (channelCoreOp m sd μ + Δ)` is real and lies in
`Λ_α = ⋃_i [λ_i - α, λ_i + α]`. -/
lemma channelCoreOp_add_spectrum_subset {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (μ : Fin sd.s → Measure ℝ)
    (Δ : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)
    (hΔ_sa : ∀ x y, ⟪Δ x, y⟫_ℂ = ⟪x, Δ y⟫_ℂ) {α : ℝ} (hΔ_norm : ‖Δ‖ ≤ α) :
    ∀ z ∈ spectrum ℂ (channelCoreOp m sd μ + Δ),
      z.im = 0 ∧ ∃ i : Fin sd.s, |z.re - sd.lam i| ≤ α := by
  have : CompleteSpace (ChannelSpace m N μ) := channelSpace_complete μ
  have hT_sa : ∀ x y : ChannelSpace m N μ,
      ⟪(channelCoreOp m sd μ + Δ) x, y⟫_ℂ = ⟪x, (channelCoreOp m sd μ + Δ) y⟫_ℂ := fun x y => by
    change ⟪channelCoreOp m sd μ x + Δ x, y⟫_ℂ = ⟪x, channelCoreOp m sd μ y + Δ y⟫_ℂ
    rw [inner_add_left, inner_add_right, channelCoreOp_selfAdj m sd μ, hΔ_sa]
  intro z hz
  have him : z.im = 0 := by
    by_contra hne
    have hunit := complex_selfAdj_isUnit_of_im_ne_zero hT_sa hne
    have hunit' : IsUnit (algebraMap ℂ _ z - (channelCoreOp m sd μ + Δ)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hneg : z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ) - (channelCoreOp m sd μ + Δ) =
          -((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) := by abel
      rw [hneg]; exact hunit.neg
    exact hz hunit'
  refine ⟨him, ?_⟩
  by_contra hnone
  push Not at hnone
  set r : ℝ := z.re
  have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hne_u : (Finset.univ : Finset (Fin sd.s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sd.hs⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin sd.s => |sd.lam i - r|) hne_u
  set d_min : ℝ := |sd.lam i₀ - r|
  have hd_gt : α < d_min := by
    have := hnone i₀
    rwa [abs_sub_comm] at this
  have hc_pos : 0 < d_min - α := by linarith
  have hd_nn : 0 ≤ d_min := abs_nonneg _
  have hd_le : ∀ i : Fin sd.s, d_min ≤ |sd.lam i - r| := fun i => hi₀ i (Finset.mem_univ i)
  have hcore_lb : ∀ x : ChannelSpace m N μ,
      d_min * ‖x‖ ≤ ‖(channelCoreOp m sd μ - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x‖ := by
    intro x
    have hsq : (d_min * ‖x‖) ^ 2 ≤
        ‖(channelCoreOp m sd μ - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x‖ ^ 2 := by
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
      set x₁ := (WithLp.ofLp x).1
      set x₂ := (WithLp.ofLp x).2
      -- Finite block `I_m ⊗ A - r I` lower bound via spectral projections `coreMatrix m (sd.proj i)`
      have hfin : d_min ^ 2 * ‖x₁‖ ^ 2 ≤
          ‖(matCLMℂ (coreMatrix m A) - (r : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin N) →L[ℂ]
            EuclideanSpace ℂ (Fin m × Fin N))) x₁‖ ^ 2 := by
        -- Split into real and imaginary parts `a, b : Fin m × Fin N → ℝ` and apply `sd` directly
        set a : Fin m × Fin N → ℝ := fun p => (x₁.ofLp p).re
        set b : Fin m × Fin N → ℝ := fun p => (x₁.ofLp p).im
        have hreal_lb : ∀ v : Fin m × Fin N → ℝ,
            d_min ^ 2 * (v ⬝ᵥ v) ≤
            ((coreMatrix m A - r • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ v) ⬝ᵥ
            ((coreMatrix m A - r • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ v) := by
          intro v
          let zv : SheetSpace N := sheetEmbed m N (WithLp.toLp 2 v)
          have hzn : ‖zv‖ ^ 2 = v ⬝ᵥ v := by
            rw [sheetEmbed_norm, norm_sq_eq_dotProduct]
          have hcore_zv : ‖(sheetMap A - r • (1 : SheetSpace N →L[ℝ] SheetSpace N)) zv‖ ^ 2 =
              ((coreMatrix m A - r • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ v) ⬝ᵥ
              ((coreMatrix m A - r • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ v) := by
            have heq : (sheetMap A - r • (1 : SheetSpace N →L[ℝ] SheetSpace N)) zv =
                sheetEmbed m N (WithLp.toLp 2
                  ((coreMatrix m A - r • (1 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)) *ᵥ v)) := by
              refine lp.ext (funext fun k => ?_)
              change matCLM A (zv k) - r • zv k = _
              rw [sheetEmbed_apply]
              dsimp only [zv]
              rw [sheetEmbed_apply]
              split_ifs with hk
              · ext j
                simp only [PiLp.sub_apply, PiLp.smul_apply, matCLM_apply, Matrix.sub_mulVec,
                  Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  coreMatrix_mulVec]
              · simp
            rw [heq, sheetEmbed_norm, norm_sq_eq_dotProduct]
          rw [← hzn, ← hcore_zv, sd.coreProj_norm_sq_sum zv, sd.coreOp_sub_smul_norm_sq r zv,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hdi : d_min ^ 2 ≤ (sd.lam i - r) ^ 2 := by
            rw [← sq_abs (sd.lam i - r)]
            exact pow_le_pow_left₀ hd_nn (hd_le i) 2
          exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
        have hLHS : ‖x₁‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := norm_sq_complexVec_eq x₁
        have hRHS : ‖(matCLMℂ (coreMatrix m A) - (r : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin N) →L[ℂ]
              EuclideanSpace ℂ (Fin m × Fin N))) x₁‖ ^ 2 =
            ((coreMatrix m A - r • 1) *ᵥ a) ⬝ᵥ ((coreMatrix m A - r • 1) *ᵥ a) +
            ((coreMatrix m A - r • 1) *ᵥ b) ⬝ᵥ ((coreMatrix m A - r • 1) *ᵥ b) := by
          have hvec : (matCLMℂ (coreMatrix m A) - (r : ℂ) • (1 : EuclideanSpace ℂ (Fin m × Fin N) →L[ℂ]
                EuclideanSpace ℂ (Fin m × Fin N))) x₁ =
              matCLMℂ (coreMatrix m A - r • 1) x₁ := by
            apply WithLp.ofLp_injective 2
            funext p
            change (matCLMℂ (coreMatrix m A) x₁).ofLp p - (r : ℂ) * x₁.ofLp p =
              (matCLMℂ (coreMatrix m A - r • 1) x₁).ofLp p
            simp only [matCLMℂ_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp; simp [Ne.symm hqp]
            · simp
          rw [hvec, norm_sq_complexVec_eq]
          have hre_eq : (fun p => ((matCLMℂ (coreMatrix m A - r • 1) x₁).ofLp p).re) =
              (coreMatrix m A - r • 1) *ᵥ a := by
            ext p
            rw [matCLMℂ_apply, Complex.re_sum, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp [Complex.mul_re, a]
          have him_eq : (fun p => ((matCLMℂ (coreMatrix m A - r • 1) x₁).ofLp p).im) =
              (coreMatrix m A - r • 1) *ᵥ b := by
            ext p
            rw [matCLMℂ_apply, Complex.im_sum, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp [Complex.mul_im, b]
          rw [hre_eq, him_eq]
        rw [hLHS, hRHS, mul_add]
        exact add_le_add (hreal_lb a) (hreal_lb b)
      -- Tail block `⊕_i (λ_i - r) I` lower bound
      have htail : d_min ^ 2 * ‖x₂‖ ^ 2 ≤
          ‖(piDiagCLM (fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i))) -
            (r : ℂ) • (1 : ChannelTail μ →L[ℂ] ChannelTail μ)) x₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcomp : ((piDiagCLM (fun j => (sd.lam j : ℂ) • (1 : Lp ℂ 2 (μ j) →L[ℂ] Lp ℂ 2 (μ j))) -
            (r : ℂ) • (1 : ChannelTail μ →L[ℂ] ChannelTail μ)) x₂) i =
            ((sd.lam i - r : ℝ) : ℂ) • (x₂ i) := by
          change (sd.lam i : ℂ) • x₂ i - (r : ℂ) • x₂ i = _
          rw [← sub_smul]; push_cast; rfl
        rw [hcomp, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hdi : d_min ^ 2 ≤ |sd.lam i - r| ^ 2 :=
          pow_le_pow_left₀ hd_nn (hd_le i) 2
        exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      have hsplit1 : (WithLp.ofLp ((channelCoreOp m sd μ - z • 1) x)).1 =
          (matCLMℂ (coreMatrix m A) - (r : ℂ) • 1) x₁ := by
        rw [hz_eq]; rfl
      have hsplit2 : (WithLp.ofLp ((channelCoreOp m sd μ - z • 1) x)).2 =
          (piDiagCLM (fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i))) -
            (r : ℂ) • 1) x₂ := by
        rw [hz_eq]; rfl
      change d_min ^ 2 * ‖x₁‖ ^ 2 + d_min ^ 2 * ‖x₂‖ ^ 2 ≤
        ‖(WithLp.ofLp ((channelCoreOp m sd μ - z • 1) x)).1‖ ^ 2 +
        ‖(WithLp.ofLp ((channelCoreOp m sd μ - z • 1) x)).2‖ ^ 2
      rw [hsplit1, hsplit2]
      exact add_le_add hfin htail
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hlb : ∀ x : ChannelSpace m N μ,
      (d_min - α) * ‖x‖ ≤
      ‖((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x‖ := by
    intro x
    have hsplit : (channelCoreOp m sd μ - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x =
        ((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x - Δ x := by
      change channelCoreOp m sd μ x - z • x = (channelCoreOp m sd μ x + Δ x - z • x) - Δ x; abel
    have htri := norm_sub_le
      (((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x) (Δ x)
    rw [← hsplit] at htri
    have hΔx : ‖Δ x‖ ≤ α * ‖x‖ :=
      (Δ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg x))
    linarith [hcore_lb x]
  have hS_sa : ∀ x y : ChannelSpace m N μ,
      ⟪((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) x, y⟫_ℂ =
      ⟪x, ((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) y⟫_ℂ := by
    intro x y
    rw [hz_eq]
    change ⟪(channelCoreOp m sd μ + Δ) x - (r : ℂ) • x, y⟫_ℂ =
      ⟪x, (channelCoreOp m sd μ + Δ) y - (r : ℂ) • y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hT_sa]
  have hunit := complex_selfAdj_isUnit_of_boundedBelow hS_sa hc_pos hlb
  have hunit' : IsUnit (algebraMap ℂ _ z - (channelCoreOp m sd μ + Δ)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hneg : z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ) - (channelCoreOp m sd μ + Δ) =
        -((channelCoreOp m sd μ + Δ) - z • (1 : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ)) := by abel
    rw [hneg]; exact hunit.neg
  exact hz hunit'

/-- **Exact Coupled Essential Spectrum (`BE-K159.02`)**:
For arbitrary prescribed atom-free probability measures `μ : Fin sd.s → Measure ℝ` supported in
`[-1, 1]` (allowing arbitrary singular-continuous components alongside AC parts), ANY `0 < α_tail`,
ANY channel weights `ξ`, ANY finite self-adjoint perturbation `Δ_fin`, and ANY coupling `ω : ℝ`,
the coupled channel operator `A_coup = channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω` has
EXACT Weyl and Fredholm essential spectrum
`σ_ess(A_coup) = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support`. -/
theorem channelModel_essSpec_eq {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail) (ω : ℝ) :
    let A_coup := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω
    weylEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support ∧
    fredholmEssSpec A_coup = ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support := by
  intro A_coup
  have : CompleteSpace (ChannelSpace m N μ) := channelSpace_complete μ
  have : CompleteSpace (ChannelTail μ) :=
    completeSpace_of_cle (PiLp.continuousLinearEquiv 2 ℂ (fun i : Fin sd.s => Lp ℂ 2 (μ i))).symm
  have hA_sa := channelCoupledOp_selfAdj sd hΔ μ hsupp ξ χ_fin α_tail ω
  have hB_t : (coreMatrix m A + Δ_fin)ᵀ = coreMatrix m A + Δ_fin := by
    have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
      simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
    rw [Matrix.transpose_add, hAt, hΔ]
  have hweyl : weylEssSpec A_coup =
      ⋃ i : Fin sd.s, (fun t => sd.lam i + α_tail * t) '' (μ i).support := by
    dsimp only [A_coup]
    rw [channelCoupledOp_eq_uncoupled_add, weylEssSpec_add_rankTwo,
      channelUncoupledOp,
      weylEssSpec_prodDiagCLM_finite_left (matCLMℂ_selfAdj hB_t) (channelTailOp_selfAdj sd μ hsupp α_tail),
      channelTailOp,
      weylEssSpec_piDiagCLM fun i => mulAffineCLM_selfAdj (μ i) (hsupp i) (sd.lam i) α_tail]
    refine Set.iUnion_congr fun i => mulAffineCLM_essSpec_eq (μ i) (hsupp i) (sd.lam i) α_tail hαt_pos
  exact ⟨hweyl, (weylEssSpec_eq_fredholmEssSpec A_coup hA_sa).symm.trans hweyl⟩

/-- **Full-Width Spectrum and Essential Spectrum Equality (`BE-K159.03`)**:
Whenever `α_tail = α`, `∀ i, (μ i).support = Set.Icc (-1) 1`, and `‖Δ_coup‖ ≤ α`, BOTH the
essential spectrum AND the full complex spectrum of `A_coup` coincide with the band union
`Λ_α = ⋃_i [λ_i - α, λ_i + α]`. -/
theorem channelModel_full_width_spectrum_eq {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hfull : ∀ i, (μ i).support = Set.Icc (-1 : ℝ) 1)
    (ξ : Fin sd.s → ℝ) (χ_fin : Fin m × Fin N → ℝ)
    {α : ℝ} (hα_pos : 0 < α) (ω : ℝ)
    (hΔ_norm : ‖channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α ω‖ ≤ α) :
    let A_coup := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α ω
    let Λ_α : Set ℝ := {lam : ℝ | ∃ i : Fin sd.s, |lam - sd.lam i| ≤ α}
    weylEssSpec A_coup = Λ_α ∧
    fredholmEssSpec A_coup = Λ_α ∧
    spectrum ℂ A_coup = ((↑) : ℝ → ℂ) '' Λ_α := by
  intro A_coup Λ_α
  obtain ⟨hweyl, hfred⟩ := channelModel_essSpec_eq sd Δ_fin hΔ μ hsupp ξ χ_fin hα_pos ω
  have hband_eq : (⋃ i : Fin sd.s, (fun t => sd.lam i + α * t) '' (μ i).support) = Λ_α := by
    ext lam
    simp only [Set.mem_iUnion, Set.mem_image, hfull, Set.mem_Icc, Λ_α, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [show sd.lam i + α * t - sd.lam i = α * t by ring, abs_mul, abs_of_pos hα_pos]
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
      nlinarith
    · rintro ⟨i, hi⟩
      refine ⟨i, (lam - sd.lam i) / α, ?_, by field_simp [hα_pos.ne']; ring⟩
      have habs := abs_le.mp hi
      exact ⟨(le_div_iff₀ hα_pos).mpr (by linarith), (div_le_iff₀ hα_pos).mpr (by linarith)⟩
  rw [hband_eq] at hweyl hfred
  refine ⟨hweyl, hfred, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    dsimp only [A_coup, channelCoupledOp] at hz
    obtain ⟨him, i, hi⟩ := channelCoreOp_add_spectrum_subset sd μ
      (channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α ω)
      (channelCoupledDelta_selfAdj hΔ μ hsupp ξ χ_fin α ω) hΔ_norm z hz
    exact ⟨z.re, ⟨i, hi⟩, Complex.ext rfl (by simpa using him.symm)⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    rw [← hweyl] at hlam
    exact weylEssSpec_subset_spectrum A_coup hlam

/-- Elementary AM-GM helper for the rank-2 coupling cross-term. -/
lemma real_abs_cross_le_sum {Q₁ Q₂ σ ω a b r : ℝ} (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hσ : σ ^ 2 = 1) (hprod : ω ^ 2 * a ^ 2 * b ^ 2 ≤ Q₁ * Q₂) (hr : |r| ≤ a * b) :
    |2 * σ * ω * r| ≤ Q₁ + Q₂ := by
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using this)
  have h1 : |2 * σ * ω * r| ≤ 2 * |ω| * (a * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hσ_abs, mul_one]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have h2 : |2 * σ * ω * r| ^ 2 ≤ 4 * (ω ^ 2 * a ^ 2 * b ^ 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (2 * |ω| * (a * b)) ^ 2 = 4 * (ω ^ 2 * a ^ 2 * b ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith
  have h3 : 4 * (Q₁ * Q₂) ≤ (Q₁ + Q₂) ^ 2 := by nlinarith [sq_nonneg (Q₁ - Q₂)]
  have h4 : |2 * σ * ω * r| ^ 2 ≤ (Q₁ + Q₂) ^ 2 := by linarith
  exact (sq_le_sq₀ (abs_nonneg _) (add_nonneg hQ₁ hQ₂)).mp h4

/-- General operator-norm bound `‖Δ_coup‖ ≤ α` on `ChannelSpace m N μ` from a finite-part
slack inequality and either sub-critical tail width (`α_tail < α`) or full width (`α_tail = α`)
with prescribed-measure finite endpoint inverse moments `C_eff = ∑ i, (ξ i)² * C_μ i`. -/
lemma channelCoupledDelta_opNorm_le {m N s : ℕ}
    {Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} (hΔ_t : Δ_finᵀ = Δ_fin)
    (μ : Fin s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin s → ℝ) (hξ : ∑ i : Fin s, (ξ i) ^ 2 = 1)
    (χ_fin : Fin m × Fin N → ℝ) {α ν_d α_tail : ℝ}
    (hα_pos : 0 < α) (hν_pos : 0 < ν_d) (hαt_pos : 0 < α_tail) (ω : ℝ)
    (hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ v : Fin m × Fin N → ℝ,
      0 ≤ α * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_fin *ᵥ v)) ∧
      (χ_fin ⬝ᵥ v) ^ 2 ≤ (ν_d / α) * (α * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_fin *ᵥ v))))
    (hω_cond :
      (α_tail < α ∧ ω ^ 2 * ν_d ≤ α * (α - α_tail)) ∨
      (α_tail = α ∧ ∃ C_μ : Fin s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
        ω ^ 2 * ν_d * (∑ i : Fin s, (ξ i) ^ 2 * C_μ i) ≤ α ^ 2)) :
    ‖channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω‖ ≤ α := by
  set Δ_coup := channelCoupledDelta Δ_fin μ hsupp ξ χ_fin α_tail ω
  have hΔ_sa := channelCoupledDelta_selfAdj hΔ_t μ hsupp ξ χ_fin α_tail ω
  refine complex_selfAdj_opNorm_le_of_re_quad hΔ_sa hα_pos.le fun x => ?_
  set x₁ : EuclideanSpace ℂ (Fin m × Fin N) := (WithLp.ofLp x).1
  set x₂ : ChannelTail μ := (WithLp.ofLp x).2
  have hnorm_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
  rw [abs_le]
  have hsign : ∀ σ : ℝ, σ ^ 2 = 1 →
      0 ≤ α * ‖x‖ ^ 2 - σ * (⟪x, Δ_coup x⟫_ℂ).re := by
    intro σ hσ
    set h_tail : ChannelTail μ := WithLp.toLp 2 (fun i : Fin s => (ξ i : ℂ) • constOneLp (μ i))
    have hre_split : (⟪x, Δ_coup x⟫_ℂ).re =
        (⟪x₁, matCLMℂ Δ_fin x₁⟫_ℂ).re +
        (⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ).re +
        2 * ω * (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re := by
      dsimp only [Δ_coup, channelCoupledDelta]
      change (⟪x, prodDiagCLM (matCLMℂ Δ_fin) (channelTailPert μ hsupp α_tail) x +
          (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, x⟫_ℂ • channelCouplingVec m N μ ξ +
            ⟪channelCouplingVec m N μ ξ, x⟫_ℂ • channelFinEmbed m N μ χ_fin)⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        WithLp.prod_inner_apply, prodDiagCLM_apply]
      have h1 : ⟪channelFinEmbed m N μ χ_fin, x⟫_ℂ = ⟪toComplexVec χ_fin, x₁⟫_ℂ := by
        simp [channelFinEmbed, WithLp.prod_inner_apply, x₁]
      have h2 : ⟪channelCouplingVec m N μ ξ, x⟫_ℂ = ⟪h_tail, x₂⟫_ℂ := by
        simp [channelCouplingVec, h_tail, WithLp.prod_inner_apply, x₂]
      have h3 : ⟪x, channelCouplingVec m N μ ξ⟫_ℂ = conj ⟪h_tail, x₂⟫_ℂ := by
        rw [← inner_conj_symm, h2]
      have h4 : ⟪x, channelFinEmbed m N μ χ_fin⟫_ℂ = conj ⟪toComplexVec χ_fin, x₁⟫_ℂ := by
        rw [← inner_conj_symm, h1]
      rw [h1, h2, h3, h4]
      have hre_conj : (⟪toComplexVec χ_fin, x₁⟫_ℂ * conj ⟪h_tail, x₂⟫_ℂ).re =
          (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re := by
        have hc : conj (⟪toComplexVec χ_fin, x₁⟫_ℂ * conj ⟪h_tail, x₂⟫_ℂ) =
            ⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ := by
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [← Complex.conj_re, hc]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hre_conj]
      ring
    set Q₁ : ℝ := α * ‖x₁‖ ^ 2 - σ * (⟪x₁, matCLMℂ Δ_fin x₁⟫_ℂ).re
    have hQ₁ : 0 ≤ Q₁ ∧ ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2 ≤ (ν_d / α) * Q₁ := by
      set a : Fin m × Fin N → ℝ := fun p => (x₁.ofLp p).re
      set b : Fin m × Fin N → ℝ := fun p => (x₁.ofLp p).im
      have hQ₁_eq : Q₁ = (α * (a ⬝ᵥ a) - σ * (a ⬝ᵥ (Δ_fin *ᵥ a))) +
          (α * (b ⬝ᵥ b) - σ * (b ⬝ᵥ (Δ_fin *ᵥ b))) := by
        dsimp only [Q₁]
        rw [norm_sq_complexVec_eq x₁, matCLMℂ_re_quad_eq Δ_fin x₁]; ring
      rw [hQ₁_eq, norm_sq_inner_toComplexVec, mul_add]
      exact ⟨add_nonneg (hslack σ hσ a).1 (hslack σ hσ b).1,
        add_le_add (hslack σ hσ a).2 (hslack σ hσ b).2⟩
    set Q₂ : ℝ := α * ‖x₂‖ ^ 2 - σ * (⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ).re
    have hQ₂_and_prod : 0 ≤ Q₂ ∧
        ω ^ 2 * ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2 ≤ Q₁ * Q₂ := by
      rcases hω_cond with ⟨hαt_lt, hω_le⟩ | ⟨hαt_eq, C_μ, hC_nn, hC_mom, hω_le⟩
      · have hJ_le : |(⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ).re| ≤ α_tail * ‖x₂‖ ^ 2 := by
          have h1 : |(⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ).re| ≤
              ‖⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ‖ := Complex.abs_re_le_norm _
          have h2 := norm_inner_le_norm (𝕜 := ℂ) x₂ (channelTailPert μ hsupp α_tail x₂)
          have hJnorm : ‖channelTailPert μ hsupp α_tail x₂‖ ≤ α_tail * ‖x₂‖ := by
            have hsq : ‖channelTailPert μ hsupp α_tail x₂‖ ^ 2 ≤ (α_tail * ‖x₂‖) ^ 2 := by
              rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              change ‖(α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i) (x₂ i)‖ ^ 2 ≤ α_tail ^ 2 * ‖x₂ i‖ ^ 2
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαt_pos, mul_pow]
              have hci := (mulCoordCLM (μ i) (hsupp i)).le_opNorm (x₂ i)
              have hci1 := hci.trans ((mul_le_mul_of_nonneg_right (mulCoordCLM_norm_le_one (μ i) (hsupp i))
                (norm_nonneg _)).trans_eq (one_mul _))
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hci1 2) (sq_nonneg _)
            exact le_of_sq_le_sq hsq (mul_nonneg hαt_pos.le (norm_nonneg _))
          have h3 : ‖x₂‖ * ‖channelTailPert μ hsupp α_tail x₂‖ ≤ α_tail * ‖x₂‖ ^ 2 := by
            nlinarith [norm_nonneg x₂]
          exact (h1.trans h2).trans h3
        have hσ_abs : |σ| = 1 := by
          have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
          exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using this)
        have hQ₂_ge : (α - α_tail) * ‖x₂‖ ^ 2 ≤ Q₂ := by
          have habs : |σ * (⟪x₂, channelTailPert μ hsupp α_tail x₂⟫_ℂ).re| ≤ α_tail * ‖x₂‖ ^ 2 := by
            rw [abs_mul, hσ_abs, one_mul]; exact hJ_le
          have hle := (le_abs_self _).trans habs
          dsimp only [Q₂]; linarith
        have hh_norm : ‖h_tail‖ = 1 := by
          have hsq : ‖h_tail‖ ^ 2 = 1 := by
            rw [PiLp.norm_sq_eq_of_L2]
            have hterm : ∀ i : Fin s, ‖h_tail i‖ ^ 2 = (ξ i) ^ 2 := fun i => by
              change ‖(ξ i : ℂ) • constOneLp (μ i)‖ ^ 2 = (ξ i) ^ 2
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, constOneLp_norm, mul_one, sq_abs]
            simp only [hterm, hξ]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
        have hh_cs : ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 ≤ ‖x₂‖ ^ 2 := by
          have h := norm_inner_le_norm (𝕜 := ℂ) h_tail x₂
          rw [hh_norm, one_mul] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
        refine ⟨le_trans (mul_nonneg (by linarith) (sq_nonneg _)) hQ₂_ge, ?_⟩
        have hstep1 : ω ^ 2 * ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2 ≤
            (ω ^ 2 * (ν_d / α)) * Q₁ * ‖x₂‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hQ₁.2 (mul_nonneg (sq_nonneg ω) (sq_nonneg ‖⟪h_tail, x₂⟫_ℂ‖))
          have h2 := mul_le_mul_of_nonneg_right hh_cs
            (mul_nonneg (mul_nonneg (sq_nonneg ω) (div_nonneg hν_pos.le hα_pos.le)) hQ₁.1)
          nlinarith
        have hcoef : ω ^ 2 * (ν_d / α) ≤ α - α_tail := by
          rw [← mul_div_assoc, div_le_iff₀ hα_pos]; linarith
        calc ω ^ 2 * ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2
            ≤ (ω ^ 2 * (ν_d / α)) * Q₁ * ‖x₂‖ ^ 2 := hstep1
          _ ≤ (α - α_tail) * Q₁ * ‖x₂‖ ^ 2 := by
              have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hQ₁.1 (sq_nonneg ‖x₂‖))
              linarith
          _ = Q₁ * ((α - α_tail) * ‖x₂‖ ^ 2) := by ring
          _ ≤ Q₁ * Q₂ := mul_le_mul_of_nonneg_left hQ₂_ge hQ₁.1
      · set C_eff : ℝ := ∑ i : Fin s, (ξ i) ^ 2 * C_μ i
        have hC_eff_nn : 0 ≤ C_eff :=
          Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hC_nn i)
        set q : Fin s → ℝ := fun i =>
          (⟪x₂ i, ((1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i)) -
            (σ : ℂ) • mulCoordCLM (μ i) (hsupp i)) (x₂ i)⟫_ℂ).re
        have hq_nn : ∀ i : Fin s, 0 ≤ q i := fun i => by
          have hσ_abs : |σ| = 1 := by
            have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
            exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using this)
          have hJ : |(⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re| ≤ ‖x₂ i‖ ^ 2 := by
            have ha := Complex.abs_re_le_norm (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ)
            have hb := norm_inner_le_norm (𝕜 := ℂ) (x₂ i) (mulCoordCLM (μ i) (hsupp i) (x₂ i))
            have hc := ((mulCoordCLM (μ i) (hsupp i)).le_opNorm (x₂ i)).trans
              ((mul_le_mul_of_nonneg_right (mulCoordCLM_norm_le_one (μ i) (hsupp i))
                (norm_nonneg _)).trans_eq (one_mul _))
            have hd : ‖x₂ i‖ * ‖mulCoordCLM (μ i) (hsupp i) (x₂ i)‖ ≤ ‖x₂ i‖ ^ 2 := by
              nlinarith [norm_nonneg (x₂ i)]
            exact (ha.trans hb).trans hd
          have hre_q : q i = ‖x₂ i‖ ^ 2 - σ * (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re := by
            dsimp only [q]
            change (⟪x₂ i, x₂ i - (σ : ℂ) • mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re = _
            rw [inner_sub_right, inner_smul_right, Complex.sub_re,
              show (⟪x₂ i, x₂ i⟫_ℂ).re = ‖x₂ i‖ ^ 2 by
                simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (x₂ i),
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hprod : |σ * (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re| ≤ ‖x₂ i‖ ^ 2 := by
            rw [abs_mul, hσ_abs, one_mul]; exact hJ
          rw [hre_q]; linarith [le_abs_self (σ * (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re)]
        have hQ₂_eq : Q₂ = α * ∑ i : Fin s, q i := by
          dsimp only [Q₂]
          rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hre_q : q i = ‖x₂ i‖ ^ 2 - σ * (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re := by
            dsimp only [q]
            change (⟪x₂ i, x₂ i - (σ : ℂ) • mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re = _
            rw [inner_sub_right, inner_smul_right, Complex.sub_re,
              show (⟪x₂ i, x₂ i⟫_ℂ).re = ‖x₂ i‖ ^ 2 by
                simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (x₂ i),
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hterm : (⟪x₂ i, channelTailPert μ hsupp α_tail x₂ i⟫_ℂ).re =
              α * (⟪x₂ i, mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re := by
            change (⟪x₂ i, (α_tail : ℂ) • mulCoordCLM (μ i) (hsupp i) (x₂ i)⟫_ℂ).re = _
            rw [hαt_eq, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
          rw [hre_q, hterm]; ring
        have htail_cs : ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 ≤ (C_eff / α) * Q₂ := by
          have hsum_le : ‖⟪h_tail, x₂⟫_ℂ‖ ≤ ∑ i : Fin s, |ξ i| * ‖⟪constOneLp (μ i), x₂ i⟫_ℂ‖ := by
            rw [PiLp.inner_apply]
            calc ‖∑ i : Fin s, ⟪h_tail i, x₂ i⟫_ℂ‖
                ≤ ∑ i : Fin s, ‖⟪h_tail i, x₂ i⟫_ℂ‖ := norm_sum_le _ _
              _ = ∑ i : Fin s, |ξ i| * ‖⟪constOneLp (μ i), x₂ i⟫_ℂ‖ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  change ‖⟪(ξ i : ℂ) • constOneLp (μ i), x₂ i⟫_ℂ‖ = _
                  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
                    Real.norm_eq_abs]
          have hper : ∀ i : Fin s, |ξ i| * ‖⟪constOneLp (μ i), x₂ i⟫_ℂ‖ ≤
              Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (q i) := fun i => by
            have hmom := mulCoordCLM_endpoint_inverse_moment (μ i) (hsupp i) hσ (hC_nn i)
              (hC_mom σ hσ i).1 (hC_mom σ hσ i).2 (x₂ i)
            have hsq : (|ξ i| * ‖⟪constOneLp (μ i), x₂ i⟫_ℂ‖) ^ 2 ≤
                (Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (q i)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hC_nn i)),
                Real.sq_sqrt (hq_nn i)]
              have := mul_le_mul_of_nonneg_left hmom (sq_nonneg (ξ i))
              linarith
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
            (f := fun i : Fin s => Real.sqrt ((ξ i) ^ 2 * C_μ i))
            (g := fun i : Fin s => Real.sqrt (q i))
          have h1 : ‖⟪h_tail, x₂⟫_ℂ‖ ≤
              ∑ i : Fin s, Real.sqrt ((ξ i) ^ 2 * C_μ i) * Real.sqrt (q i) :=
            hsum_le.trans (Finset.sum_le_sum fun i _ => hper i)
          have hsq1 : ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 ≤
              (∑ i : Fin s, Real.sqrt ((ξ i) ^ 2 * C_μ i) ^ 2) *
              (∑ i : Fin s, Real.sqrt (q i) ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs_fin
          have hs1 : ∑ i : Fin s, Real.sqrt ((ξ i) ^ 2 * C_μ i) ^ 2 = C_eff :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hC_nn i))
          have hs2 : ∑ i : Fin s, Real.sqrt (q i) ^ 2 = ∑ i : Fin s, q i :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq_nn i)
          rw [hs1, hs2] at hsq1
          rw [hQ₂_eq]
          have hrhs : (C_eff / α) * (α * ∑ i : Fin s, q i) =
              C_eff * ∑ i : Fin s, q i := by field_simp [hα_pos.ne']
          rwa [hrhs]
        have hQ₂_nn : 0 ≤ Q₂ := by
          rw [hQ₂_eq]
          exact mul_nonneg hα_pos.le (Finset.sum_nonneg fun i _ => hq_nn i)
        refine ⟨hQ₂_nn, ?_⟩
        have hprod : ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2 ≤
            ((C_eff / α) * (ν_d / α)) * (Q₁ * Q₂) := by
          have h1 := mul_le_mul htail_cs hQ₁.2 (sq_nonneg _)
            (mul_nonneg (div_nonneg hC_eff_nn hα_pos.le) hQ₂_nn)
          linarith
        have hcoef : ω ^ 2 * ((C_eff / α) * (ν_d / α)) ≤ 1 := by
          have heq : ω ^ 2 * ((C_eff / α) * (ν_d / α)) = (ω ^ 2 * ν_d * C_eff) / α ^ 2 := by
            ring
          rw [heq, div_le_one (sq_pos_of_pos hα_pos)]
          exact hω_le
        calc ω ^ 2 * ‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2
            = ω ^ 2 * (‖⟪h_tail, x₂⟫_ℂ‖ ^ 2 * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ ^ 2) := by ring
          _ ≤ ω ^ 2 * (((C_eff / α) * (ν_d / α)) * (Q₁ * Q₂)) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg ω)
          _ = (ω ^ 2 * ((C_eff / α) * (ν_d / α))) * (Q₁ * Q₂) := by ring
          _ ≤ 1 * (Q₁ * Q₂) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hQ₁.1 hQ₂_nn)
          _ = Q₁ * Q₂ := one_mul _
    have hre_le : |(⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re| ≤
        ‖⟪h_tail, x₂⟫_ℂ‖ * ‖⟪toComplexVec χ_fin, x₁⟫_ℂ‖ := by
      have h1 := Complex.abs_re_le_norm (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ)
      rw [norm_mul, Complex.norm_conj] at h1
      exact h1
    have hcross : |2 * σ * ω * (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re| ≤ Q₁ + Q₂ :=
      real_abs_cross_le_sum hQ₁.1 hQ₂_and_prod.1 hσ hQ₂_and_prod.2 hre_le
    have htot : α * ‖x‖ ^ 2 - σ * (⟪x, Δ_coup x⟫_ℂ).re =
        Q₁ + Q₂ - 2 * σ * ω * (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re := by
      rw [hnorm_sq, hre_split]; dsimp only [Q₁, Q₂]; ring
    rw [htot]
    have hle_abs := le_abs_self (2 * σ * ω * (⟪h_tail, x₂⟫_ℂ * conj ⟪toComplexVec χ_fin, x₁⟫_ℂ).re)
    exact sub_nonneg.mpr (hle_abs.trans hcross)
  have hpos1 := hsign 1 (by norm_num)
  have hneg1 := hsign (-1) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Prescribed-Measure Coupled Realization Admissibility (`BE-K152.08`, `BE-K159.01`)**:
Under Theorem 3.1's exact minimal-norm Davis–Kahan construction (`α_opt = ‖E‖ > 0`, `ν_d > 0`),
for arbitrary atom-free probability measures `μ : Fin sd.s → Measure ℝ` supported in `[-1, 1]`,
weights `ξ` (`∑ i, (ξ i)² = 1`), and EITHER:
- **(Sub-critical width)** `0 < α_tail < α_opt` and `ω² ν_d ≤ α_opt (α_opt - α_tail)`, OR
- **(Full width with finite prescribed-measure endpoint moments)** `α_tail = α_opt`,
  `C_μ : Fin sd.s → ℝ` (`0 ≤ C_μ i`, `∫ (1 - σ t)⁻¹ ∂(μ i) ≤ C_μ i` for `σ ∈ {±1}`), and
  `ω² ν_d (∑ i, (ξ i)² C_μ i) ≤ α_opt²`,
the unified complex coupled operator `A_coup = channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω`
satisfies:
1. Self-adjointness of `Δ_coup` and `A_coup`;
2. Exact perturbation norm `‖Δ_coup‖ = α_opt` (equivalently `‖α_opt⁻¹ • Δ_coup‖ = 1`);
3. Exact `k`-step Lanczos prefix `A_coup (Φ_ch (matCLMℂ (prefixIncl hM) x)) = Φ_ch (matCLMℂ T_under x)`
   with isometric `Φ_ch`, exact recovery `D_ch ∘ Φ_ch = matCLMℂ Q`, and core alignment
   `D_ch ∘ A₀_ch = matCLMℂ A ∘ D_ch`;
4. Exact complex spectral containment `spectrum ℂ A_coup ⊆ ((↑) '' Λ_{α_opt})`. -/
theorem channelModel_coupled_admissible {m N M_k M : ℕ}
    (hm : 0 < m) (hM : M_k ≤ M)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin M) (Fin M_k) ℝ}
    (hTk : ((prefixIncl hM)ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (v_d : Fin m × Fin N → ℝ)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    {α_tail : ℝ} (hαt_pos : 0 < α_tail) (ω : ℝ) :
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
    let Δ_coup := channelCoupledDelta Δ_opt μ hsupp ξ χ_fin α_tail ω
    let A_coup := channelCoupledOp sd Δ_opt μ hsupp ξ χ_fin α_tail ω
    let Φ_ch : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelSpace m N μ :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).symm.toContinuousLinearMap.comp
        ((matCLMℂ U_plus).prod (0 : EuclideanSpace ℂ (Fin M) →L[ℂ] ChannelTail μ))
    let D_ch : ChannelSpace m N μ →L[ℂ] EuclideanSpace ℂ (Fin N) :=
      ((Real.sqrt m : ℝ) : ℂ) •
        (matCLMℂ (diagIsometry m N)ᵀ).comp
          ((ContinuousLinearMap.fst ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ (Fin m × Fin N)) (ChannelTail μ)).toContinuousLinearMap)
    0 < α_opt → 0 < ν_d →
    ((α_tail < α_opt ∧ ω ^ 2 * ν_d ≤ α_opt * (α_opt - α_tail)) ∨
     (α_tail = α_opt ∧ ∃ C_μ : Fin sd.s → ℝ, (∀ i, 0 ≤ C_μ i) ∧
        (∀ σ : ℝ, σ ^ 2 = 1 → ∀ i : Fin sd.s,
          Integrable (fun t : ℝ => (1 - σ * t)⁻¹) (μ i) ∧
          ∫ t : ℝ, (1 - σ * t)⁻¹ ∂(μ i) ≤ C_μ i) ∧
        ω ^ 2 * ν_d * (∑ i : Fin sd.s, (ξ i) ^ 2 * C_μ i) ≤ α_opt ^ 2)) →
    (∀ x y, ⟪Δ_coup x, y⟫_ℂ = ⟪x, Δ_coup y⟫_ℂ) ∧
    (∀ x y, ⟪A_coup x, y⟫_ℂ = ⟪x, A_coup y⟫_ℂ) ∧
    ‖Δ_coup‖ = α_opt ∧
    (∀ x : EuclideanSpace ℂ (Fin M), ‖Φ_ch x‖ = ‖x‖) ∧
    A_coup.comp (Φ_ch.comp (matCLMℂ (prefixIncl hM))) = Φ_ch.comp (matCLMℂ T_under) ∧
    D_ch.comp Φ_ch = matCLMℂ Q ∧
    D_ch.comp (channelCoreOp m sd μ) = (matCLMℂ A).comp D_ch ∧
    (∀ z ∈ spectrum ℂ A_coup, z.im = 0 ∧ ∃ i : Fin sd.s, |z.re - sd.lam i| ≤ α_opt) := by
  intro U_plus U E hU_plus hG α_opt Δ_opt N_0 Ω_0 χ_fin ν_d Δ_coup A_coup Φ_ch D_ch
    hα_pos hν_pos hω_cond
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  obtain ⟨hΔ_herm, hΔ_eq, _, _⟩ := davisDelta_properties hU_iso hG le_rfl
  have hΔ_t : Δ_optᵀ = Δ_opt := by simpa [conjTranspose_eq_transpose_real] using hΔ_herm.eq
  obtain ⟨hUχ, hΩ_psd, hχ_cs⟩ := davis_omega_cauchy_schwarz hU_iso hG le_rfl v_d hν_pos
  have hΔ_sa := channelCoupledDelta_selfAdj hΔ_t μ hsupp ξ χ_fin α_tail ω
  have hA_sa := channelCoupledOp_selfAdj sd hΔ_t μ hsupp ξ χ_fin α_tail ω
  -- 1. Upper bound `‖Δ_coup‖ ≤ α_opt` via `channelCoupledDelta_opNorm_le`
  have hslack : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ v : Fin m × Fin N → ℝ,
      0 ≤ α_opt * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_opt *ᵥ v)) ∧
      (χ_fin ⬝ᵥ v) ^ 2 ≤ (ν_d / α_opt) * (α_opt * (v ⬝ᵥ v) - σ * (v ⬝ᵥ (Δ_opt *ᵥ v))) := by
    intro σ hσ v
    have hds := davis_slack_quad hU_iso hG (le_rfl : ‖E‖ ≤ α_opt) hσ v
    conv_rhs at hds =>
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hnn : 0 ≤ α_opt * (v ⬝ᵥ (Ω_0 *ᵥ v)) := mul_nonneg hα_pos.le (hΩ_psd v)
    refine ⟨hnn.trans hds, ?_⟩
    have h1 := hχ_cs v
    have h2 : (ν_d / α_opt) * (α_opt * (v ⬝ᵥ (Ω_0 *ᵥ v))) = ν_d * (v ⬝ᵥ (Ω_0 *ᵥ v)) := by
      field_simp [hα_pos.ne']
    rw [← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hds (div_nonneg hν_pos.le hα_pos.le))
  have hΔ_norm_le : ‖Δ_coup‖ ≤ α_opt :=
    channelCoupledDelta_opNorm_le hΔ_t μ hsupp ξ hξ χ_fin hα_pos hν_pos hαt_pos ω hslack hω_cond
  -- 2. Exact `k`-step Lanczos prefix `A_coup ∘ Φ_ch ∘ I_under = Φ_ch ∘ T_under`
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
      rw [hΦ_apply]
      simp [channelCouplingVec, WithLp.prod_inner_apply]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · -- First component: `(coreMatrix m A + Δ_opt) U x = U_plus T_under x`
      change (matCLMℂ (coreMatrix m A) (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
          (matCLMℂ Δ_opt (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
            (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • 0 +
              ⟪channelCouplingVec m N μ ξ, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • toComplexVec χ_fin))) =
        matCLMℂ U_plus (matCLMℂ T_under x)
      rw [hχ_orth, hh_orth, zero_smul, zero_smul, add_zero, smul_zero, add_zero]
      have h1 : matCLMℂ (coreMatrix m A) (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) +
          matCLMℂ Δ_opt (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) x)) =
          matCLMℂ ((coreMatrix m A + Δ_opt) * U) x := by
        rw [← ContinuousLinearMap.comp_apply (matCLMℂ U_plus), matCLMℂ_comp,
          ← ContinuousLinearMap.comp_apply (matCLMℂ (coreMatrix m A)), matCLMℂ_comp,
          ← ContinuousLinearMap.comp_apply (matCLMℂ Δ_opt), matCLMℂ_comp,
          ← add_apply, ← matCLMℂ_add, Matrix.add_mul]
      have h2 : matCLMℂ U_plus (matCLMℂ T_under x) = matCLMℂ (U_plus * T_under) x := by
        rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp]
      have hmat : (coreMatrix m A + Δ_opt) * U = U_plus * T_under := by
        rw [Matrix.add_mul, hΔ_eq]; abel
      rw [h1, h2, hmat]
    · -- Second component: `0 = 0`
      change (piDiagCLM fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i))) (0 : ChannelTail μ) +
          (channelTailPert μ hsupp α_tail (0 : ChannelTail μ) +
            (ω : ℂ) • (⟪channelFinEmbed m N μ χ_fin, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ •
                WithLp.toLp 2 (fun i : Fin sd.s => (ξ i : ℂ) • constOneLp (μ i)) +
              ⟪channelCouplingVec m N μ ξ, Φ_ch (matCLMℂ (prefixIncl hM) x)⟫_ℂ • 0)) = 0
      rw [hχ_orth, hh_orth, map_zero, map_zero, zero_smul, zero_smul, add_zero, smul_zero,
        add_zero, add_zero]
  -- 3. Lower bound `α_opt ≤ ‖Δ_coup‖` from `‖Δ_coup (Φ_ch (I_under x))‖ = ‖matCLMℂ E x‖`
  have hΔ_norm_ge : α_opt ≤ ‖Δ_coup‖ := by
    have hE_le : ‖E‖ ≤ ‖Δ_coup‖ := by
      rw [l2_opNorm_le_iff_dotProduct (norm_nonneg Δ_coup)]
      intro v
      let xv : EuclideanSpace ℂ (Fin M_k) := toComplexVec v
      let z : ChannelSpace m N μ := Φ_ch (matCLMℂ (prefixIncl hM) xv)
      have hz_norm : ‖z‖ ^ 2 = v ⬝ᵥ v := by
        have h1 : ‖z‖ ^ 2 = ‖matCLMℂ U xv‖ ^ 2 := by
          dsimp only [z]
          rw [hΦ_apply, WithLp.prod_norm_sq_eq_of_L2]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
            zero_pow (by norm_num : 2 ≠ 0), add_zero]
          rw [← ContinuousLinearMap.comp_apply, matCLMℂ_comp]
        have h2 : matCLMℂ U xv = toComplexVec (U *ᵥ v) := matCLMℂ_apply_toComplexVec U v
        rw [h1, h2, norm_sq_complexVec_eq]
        simp only [toComplexVec_apply, Complex.ofReal_re, Complex.ofReal_im,
          dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
        simp [dotProduct]
      have hΔz : Δ_coup z = WithLp.toLp 2 (toComplexVec (-E *ᵥ v), 0) := by
        have hrec_z : A_coup z = Φ_ch (matCLMℂ T_under xv) :=
          congrArg (fun f => f xv) hrec
        have hsub : Δ_coup z = A_coup z - channelCoreOp m sd μ z := by
          change Δ_coup z = (channelCoreOp m sd μ z + Δ_coup z) - channelCoreOp m sd μ z
          abel
        rw [hsub, hrec_z]
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · change matCLMℂ U_plus (matCLMℂ T_under xv) -
              matCLMℂ (coreMatrix m A) (matCLMℂ U_plus (matCLMℂ (prefixIncl hM) xv)) =
            toComplexVec (-E *ᵥ v)
          rw [← ContinuousLinearMap.comp_apply (matCLMℂ U_plus) (matCLMℂ T_under), matCLMℂ_comp,
            ← ContinuousLinearMap.comp_apply (matCLMℂ U_plus) (matCLMℂ (prefixIncl hM)), matCLMℂ_comp,
            ← ContinuousLinearMap.comp_apply (matCLMℂ (coreMatrix m A)), matCLMℂ_comp,
            matCLMℂ_apply_toComplexVec, matCLMℂ_apply_toComplexVec]
          ext p
          simp only [PiLp.sub_apply, toComplexVec_apply, Matrix.neg_mulVec, Pi.neg_apply,
            E, Matrix.sub_mulVec, Pi.sub_apply]
          push_cast; ring
        · change (0 : ChannelTail μ) -
              (piDiagCLM fun i => (sd.lam i : ℂ) • (1 : Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i))) (0 : ChannelTail μ) = 0
          rw [map_zero, sub_self]
      have hΔz_norm : ‖Δ_coup z‖ ^ 2 = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
        rw [hΔz, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero]
        rw [norm_sq_complexVec_eq]
        simp only [toComplexVec_apply, Complex.ofReal_re, Complex.ofReal_im,
          Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
        simp [dotProduct]
      have hle := Δ_coup.le_opNorm z
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow, hΔz_norm, hz_norm] at hsq
      exact hsq
    exact hE_le
  -- 4. Isometry of `Φ_ch`, exact recovery `D_ch ∘ Φ_ch = matCLMℂ Q`, and core alignment
  have hΦ_iso : ∀ x : EuclideanSpace ℂ (Fin M), ‖Φ_ch x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Φ_ch x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hΦ_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [norm_sq_complexVec_eq, norm_sq_complexVec_eq]
      have hre : (fun p => ((matCLMℂ U_plus x).ofLp p).re) = U_plus *ᵥ fun j => (x.ofLp j).re := by
        ext p
        rw [matCLMℂ_apply, Complex.re_sum, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]
      have him : (fun p => ((matCLMℂ U_plus x).ofLp p).im) = U_plus *ᵥ fun j => (x.ofLp j).im := by
        ext p
        rw [matCLMℂ_apply, Complex.im_sum, Matrix.mulVec, dotProduct]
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
  exact ⟨hΔ_sa, hA_sa, le_antisymm hΔ_norm_le hΔ_norm_ge, hΦ_iso, hrec, hD_recov, hD_core,
    channelCoreOp_add_spectrum_subset sd μ Δ_coup hΔ_sa hΔ_norm_le⟩

/-- **Exact Upper-Half-Plane Coupled Resolvent Formula on the Unified Channel Operator**:
For EVERY `z : ℂ` with `0 < z.im`, on the EXACT SAME complex coupled operator
`A_coup = channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω` (with `Δ_finᵀ = Δ_fin`,
`∑ i, (ξ i)² = 1`, `IsProbabilityMeasure (μ i)`):
1. Both `A_unc - z I` and `A_coup - z I` are invertible (`R_unc`, `R_coup`),
2. The tail Borel transform `M_tail z = ⟪h_coup, R_unc h_coup⟫_ℂ = ∑ i, (ξ i)² ∫ (λ_i + α_tail t - z)⁻¹ dμ_i`
   satisfies `0 < (M_tail z).im`,
3. The Sherman–Morrison denominator satisfies `1 - ω² φ_2 z * M_tail z ≠ 0`, and
4. For ANY real starting vector `φ_fin`, setting `φ_ch = channelFinEmbed m N μ φ_fin`,
   `φ_1 z = ⟪χ_ch, R_unc φ_ch⟫_ℂ`, `φ_2 z = ⟪χ_ch, R_unc χ_ch⟫_ℂ`:
   `⟪φ_ch, R_coup φ_ch⟫_ℂ = ⟪φ_ch, R_unc φ_ch⟫_ℂ + ω² (φ_1 z)² M_tail z / (1 - ω² φ_2 z M_tail z)`. -/
theorem channelModel_upperHalfPlane_resolvent {m N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (sd : SpectralData A) (Δ_fin : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ) (hΔ : Δ_finᵀ = Δ_fin)
    (μ : Fin sd.s → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (ξ : Fin sd.s → ℝ) (hξ : ∑ i : Fin sd.s, (ξ i) ^ 2 = 1)
    (χ_fin φ_fin : Fin m × Fin N → ℝ) (α_tail ω : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    let A_unc := channelUncoupledOp sd (coreMatrix m A + Δ_fin) μ hsupp α_tail
    let A_coup := channelCoupledOp sd Δ_fin μ hsupp ξ χ_fin α_tail ω
    let h_coup := channelCouplingVec m N μ ξ
    let χ_ch := channelFinEmbed m N μ χ_fin
    let φ_ch := channelFinEmbed m N μ φ_fin
    ∃ (R_unc R_coup : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ),
      R_unc.comp (A_unc - z • 1) = 1 ∧ (A_unc - z • 1).comp R_unc = 1 ∧
      R_coup.comp (A_coup - z • 1) = 1 ∧ (A_coup - z • 1).comp R_coup = 1 ∧
      let M_tail : ℂ := ⟪h_coup, R_unc h_coup⟫_ℂ
      let φ_1 : ℂ := ⟪χ_ch, R_unc φ_ch⟫_ℂ
      let φ_2 : ℂ := ⟪χ_ch, R_unc χ_ch⟫_ℂ
      M_tail = ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i) ∧
      0 < M_tail.im ∧
      1 - (ω : ℂ) ^ 2 * φ_2 * M_tail ≠ 0 ∧
      ⟪φ_ch, R_coup φ_ch⟫_ℂ =
        ⟪φ_ch, R_unc φ_ch⟫_ℂ +
          (ω : ℂ) ^ 2 * φ_1 ^ 2 * M_tail / (1 - (ω : ℂ) ^ 2 * φ_2 * M_tail) := by
  intro A_unc A_coup h_coup χ_ch φ_ch
  have : CompleteSpace (ChannelSpace m N μ) := channelSpace_complete μ
  have hB_t : (coreMatrix m A + Δ_fin)ᵀ = coreMatrix m A + Δ_fin := by
    have hAt : (coreMatrix m A)ᵀ = coreMatrix m A := by
      simpa [conjTranspose_eq_transpose_real] using (coreMatrix_isHermitian m sd.isHermitian).eq
    rw [Matrix.transpose_add, hAt, hΔ]
  -- 1. Construct explicit block-diagonal inverse `R_unc = prodDiagCLM R_0 R_tail`
  have h0_unit : IsUnit (matCLMℂ (coreMatrix m A + Δ_fin) -
      z • (1 : EuclideanSpace ℂ (Fin m × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin m × Fin N))) :=
    complex_selfAdj_isUnit_of_im_ne_zero (matCLMℂ_selfAdj hB_t) hz.ne'
  obtain ⟨U₀, hU₀⟩ := h0_unit
  let R₀ : EuclideanSpace ℂ (Fin m × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin m × Fin N) := ↑U₀⁻¹
  have hR₀_left : R₀.comp (matCLMℂ (coreMatrix m A + Δ_fin) - z • 1) = 1 := by
    rw [← hU₀]; exact Units.inv_mul U₀
  have hR₀_right : (matCLMℂ (coreMatrix m A + Δ_fin) - z • 1).comp R₀ = 1 := by
    rw [← hU₀]; exact Units.mul_inv U₀
  have hdist_i : ∀ i : Fin sd.s, ∀ᵐ t ∂(μ i), z.im ≤ ‖((sd.lam i + α_tail * t : ℝ) : ℂ) - z‖ :=
    fun i => Eventually.of_forall fun t => by
      have h := Complex.abs_im_le_norm (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
      exact h
  let g_i : Fin sd.s → ℝ → ℂ := fun i t => (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹
  have hg_i : ∀ i : Fin sd.s, AEStronglyMeasurable (g_i i) (μ i) := fun i => by
    have hc : Continuous (fun t : ℝ => ((sd.lam i + α_tail * t : ℝ) : ℂ) - z) := by fun_prop
    exact hc.measurable.inv.aestronglyMeasurable
  have hb_i : ∀ i : Fin sd.s, ∀ᵐ t ∂(μ i), ‖g_i i t‖ ≤ z.im⁻¹ := fun i =>
    (hdist_i i).mono fun t ht => by dsimp only [g_i]; rw [norm_inv]; exact inv_anti₀ hz ht
  let R_tail_i : ∀ i : Fin sd.s, Lp ℂ 2 (μ i) →L[ℂ] Lp ℂ 2 (μ i) :=
    fun i => mulFunCLM (μ i) (g_i i) (hg_i i) z.im⁻¹ (inv_pos.mpr hz).le (hb_i i)
  let R_tail : ChannelTail μ →L[ℂ] ChannelTail μ := piDiagCLM R_tail_i
  let R_unc : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ := prodDiagCLM R₀ R_tail
  have hR_unc_left : R_unc.comp (A_unc - z • 1) = 1 := by
    ext1 x; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change R₀ ((matCLMℂ (coreMatrix m A + Δ_fin) - z • 1) (WithLp.ofLp x).1) = (WithLp.ofLp x).1
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (WithLp.ofLp x).1) hR₀_left
    · apply WithLp.ofLp_injective 2; funext i
      have hi := (mulAffineCLM_isUnit_and_inv_of_dist (μ i) (hsupp i) (sd.lam i) α_tail z hz
        (hdist_i i)).1
      exact congrArg (fun f => f ((WithLp.ofLp x).2 i)) hi
  have hR_unc_right : (A_unc - z • 1).comp R_unc = 1 := by
    ext1 x; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change (matCLMℂ (coreMatrix m A + Δ_fin) - z • 1) (R₀ (WithLp.ofLp x).1) = (WithLp.ofLp x).1
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (WithLp.ofLp x).1) hR₀_right
    · apply WithLp.ofLp_injective 2; funext i
      have hi := (mulAffineCLM_isUnit_and_inv_of_dist (μ i) (hsupp i) (sd.lam i) α_tail z hz
        (hdist_i i)).2
      exact congrArg (fun f => f ((WithLp.ofLp x).2 i)) hi
  -- 2. Coupled inverse `R_coup` from self-adjointness of `A_coup`
  have hA_coup_sa := channelCoupledOp_selfAdj sd hΔ μ hsupp ξ χ_fin α_tail ω
  obtain ⟨Uc, hUc⟩ := complex_selfAdj_isUnit_of_im_ne_zero hA_coup_sa hz.ne'
  let R_coup : ChannelSpace m N μ →L[ℂ] ChannelSpace m N μ := ↑Uc⁻¹
  have hR_coup_left : R_coup.comp (A_coup - z • 1) = 1 := by rw [← hUc]; exact Units.inv_mul Uc
  have hR_coup_right : (A_coup - z • 1).comp R_coup = 1 := by rw [← hUc]; exact Units.mul_inv Uc
  -- 3. Explicit `M_tail` formula and `0 < M_tail.im`
  set M_tail : ℂ := ⟪h_coup, R_unc h_coup⟫_ℂ
  set φ_1 : ℂ := ⟪χ_ch, R_unc φ_ch⟫_ℂ
  set φ_2 : ℂ := ⟪χ_ch, R_unc χ_ch⟫_ℂ
  have hM_eq : M_tail = ∑ i : Fin sd.s, (((ξ i) ^ 2 : ℝ) : ℂ) *
      ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i) := by
    dsimp only [M_tail, h_coup, channelCouplingVec, R_unc, R_tail]
    rw [WithLp.prod_inner_apply, prodDiagCLM_apply, map_zero, inner_zero_left, zero_add,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(ξ i : ℂ) • constOneLp (μ i), R_tail_i i ((ξ i : ℂ) • constOneLp (μ i))⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_constOneLp_mulFunCLM (μ i) (g_i i) (hg_i i) z.im⁻¹ (inv_pos.mpr hz).le (hb_i i)]
    dsimp only [g_i]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq]
  have hM_im_pos : 0 < M_tail.im := by
    rw [hM_eq, Complex.im_sum]
    have hnonneg : ∀ i : Fin sd.s,
        0 ≤ ((((ξ i) ^ 2 : ℝ) : ℂ) *
          ∫ t : ℝ, (((sd.lam i + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i)).im := fun i => by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (sq_nonneg _)
        (borelTransform_im_pos (μ i) (hsupp i) (sd.lam i) α_tail hz).le
    have hex : ∃ i : Fin sd.s, (ξ i) ^ 2 > 0 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i : Fin sd.s, (ξ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (sq_nonneg _)
      linarith [hξ]
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos_i₀ : 0 < ((((ξ i₀) ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, (((sd.lam i₀ + α_tail * t : ℝ) : ℂ) - z)⁻¹ ∂(μ i₀)).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hi₀ (borelTransform_im_pos (μ i₀) (hsupp i₀) (sd.lam i₀) α_tail hz)
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  -- Orthogonality between finite head and tail under `R_unc`
  have hh_Rχ : ⟪h_coup, R_unc χ_ch⟫_ℂ = 0 := by
    simp [h_coup, χ_ch, channelCouplingVec, channelFinEmbed, R_unc, WithLp.prod_inner_apply]
  have hχ_Rh : ⟪χ_ch, R_unc h_coup⟫_ℂ = 0 := by
    simp [h_coup, χ_ch, channelCouplingVec, channelFinEmbed, R_unc, WithLp.prod_inner_apply]
  have hh_Rφ : ⟪h_coup, R_unc φ_ch⟫_ℂ = 0 := by
    simp [h_coup, φ_ch, channelCouplingVec, channelFinEmbed, R_unc, WithLp.prod_inner_apply]
  have hφ_Rh : ⟪φ_ch, R_unc h_coup⟫_ℂ = 0 := by
    simp [h_coup, φ_ch, channelCouplingVec, channelFinEmbed, R_unc, WithLp.prod_inner_apply]
  -- 4. Nonvanishing denominator `1 - ω² φ_2 M_tail ≠ 0`
  have hden_ne : 1 - (ω : ℂ) ^ 2 * φ_2 * M_tail ≠ 0 := by
    intro hden0
    set v : ChannelSpace m N μ := R_unc χ_ch - ((ω : ℂ) * φ_2) • R_unc h_coup
    have hAunc_v : (A_unc - z • 1) v = χ_ch - ((ω : ℂ) * φ_2) • h_coup := by
      dsimp only [v]
      rw [map_sub, map_smul]
      have h1 := congrArg (fun f => f χ_ch) hR_unc_right
      have h2 := congrArg (fun f => f h_coup) hR_unc_right
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
      rw [h1, h2]
    have hχ_v : ⟪χ_ch, v⟫_ℂ = φ_2 := by
      dsimp only [v]
      rw [inner_sub_right, inner_smul_right, hχ_Rh, mul_zero, sub_zero]
    have hh_v : ⟪h_coup, v⟫_ℂ = -((ω : ℂ) * φ_2) * M_tail := by
      dsimp only [v]
      rw [inner_sub_right, inner_smul_right, hh_Rχ, zero_sub, neg_mul]
    have hAcoup_v : (A_coup - z • 1) v = 0 := by
      have hsplit : A_coup - z • 1 = (A_unc - z • 1) +
          (ω : ℂ) • (rankOneK (𝕜 := ℂ) h_coup χ_ch + rankOneK (𝕜 := ℂ) χ_ch h_coup) := by
        dsimp only [A_coup, A_unc, h_coup, χ_ch]
        rw [channelCoupledOp_eq_uncoupled_add]; abel
      rw [hsplit]
      change (A_unc - z • 1) v + (ω : ℂ) • (⟪χ_ch, v⟫_ℂ • h_coup + ⟪h_coup, v⟫_ℂ • χ_ch) = 0
      rw [hAunc_v, hχ_v, hh_v, smul_add, smul_smul, smul_smul]
      have hcoeff : (1 : ℂ) + (ω : ℂ) * (-((ω : ℂ) * φ_2) * M_tail) =
          1 - (ω : ℂ) ^ 2 * φ_2 * M_tail := by ring
      calc χ_ch - ((ω : ℂ) * φ_2) • h_coup +
            (((ω : ℂ) * φ_2) • h_coup + ((ω : ℂ) * (-((ω : ℂ) * φ_2) * M_tail)) • χ_ch)
          = (1 + (ω : ℂ) * (-((ω : ℂ) * φ_2) * M_tail)) • χ_ch := by
            rw [add_smul, one_smul]; abel
        _ = (1 - (ω : ℂ) ^ 2 * φ_2 * M_tail) • χ_ch := by rw [hcoeff]
        _ = 0 := by rw [hden0, zero_smul]
    have hv0 : v = 0 := by
      have h1 := congrArg (fun f => f v) hR_coup_left
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1
      rw [hAcoup_v, map_zero] at h1
      exact h1.symm
    rw [hv0, map_zero] at hAunc_v
    have hχ0 : χ_ch = 0 := by
      have h1 := congrArg (fun w : ChannelSpace m N μ => (WithLp.ofLp w).1) hAunc_v
      simp only [WithLp.ofLp_zero, Prod.fst_zero, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.fst_sub, Prod.smul_fst, h_coup, channelCouplingVec, smul_zero, sub_zero] at h1
      apply WithLp.ofLp_injective 2
      refine Prod.ext h1.symm rfl
    have hφ2_zero : φ_2 = 0 := by dsimp only [φ_2]; rw [hχ0, inner_zero_left]
    rw [hφ2_zero, mul_zero, zero_mul, sub_zero] at hden0
    exact one_ne_zero hden0
  -- 5. Exact Sherman–Morrison rank-2 resolvent identity
  have hres_id : ⟪φ_ch, R_coup φ_ch⟫_ℂ =
      ⟪φ_ch, R_unc φ_ch⟫_ℂ +
        (ω : ℂ) ^ 2 * φ_1 ^ 2 * M_tail / (1 - (ω : ℂ) ^ 2 * φ_2 * M_tail) := by
    set u : ChannelSpace m N μ := R_coup φ_ch
    have hAcoup_u : (A_coup - z • 1) u = φ_ch := by
      simpa [u, ContinuousLinearMap.comp_apply] using congrArg (fun f => f φ_ch) hR_coup_right
    have hsplit : A_coup - z • 1 = (A_unc - z • 1) +
        (ω : ℂ) • (rankOneK (𝕜 := ℂ) h_coup χ_ch + rankOneK (𝕜 := ℂ) χ_ch h_coup) := by
      dsimp only [A_coup, A_unc, h_coup, χ_ch]
      rw [channelCoupledOp_eq_uncoupled_add]; abel
    rw [hsplit] at hAcoup_u
    have hbase : u + ((ω : ℂ) * ⟪χ_ch, u⟫_ℂ) • R_unc h_coup +
        ((ω : ℂ) * ⟪h_coup, u⟫_ℂ) • R_unc χ_ch = R_unc φ_ch := by
      have h1 := congrArg R_unc hAcoup_u
      change R_unc ((A_unc - z • 1) u +
          (ω : ℂ) • (⟪χ_ch, u⟫_ℂ • h_coup + ⟪h_coup, u⟫_ℂ • χ_ch)) = R_unc φ_ch at h1
      have hRu : R_unc ((A_unc - z • 1) u) = u := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f u) hR_unc_left
      rw [map_add, hRu, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
        ← add_assoc] at h1
      exact h1
    have heq_h : ⟪h_coup, u⟫_ℂ + (ω : ℂ) * ⟪χ_ch, u⟫_ℂ * M_tail = 0 := by
      have h1 := congrArg (fun w => ⟪h_coup, w⟫_ℂ) hbase
      simp only [inner_add_right, inner_smul_right, hh_Rχ, mul_zero, add_zero, hh_Rφ] at h1
      exact h1
    have heq_χ : ⟪χ_ch, u⟫_ℂ + (ω : ℂ) * ⟪h_coup, u⟫_ℂ * φ_2 = φ_1 := by
      have h1 := congrArg (fun w => ⟪χ_ch, w⟫_ℂ) hbase
      simp only [inner_add_right, inner_smul_right, hχ_Rh, mul_zero, add_zero] at h1
      exact h1
    have hhu_eq : ⟪h_coup, u⟫_ℂ = -(ω : ℂ) * ⟪χ_ch, u⟫_ℂ * M_tail := by
      linear_combination heq_h
    have hχu_mul : (1 - (ω : ℂ) ^ 2 * φ_2 * M_tail) * ⟪χ_ch, u⟫_ℂ = φ_1 := by
      rw [hhu_eq] at heq_χ
      linear_combination heq_χ
    have hχu_eq : ⟪χ_ch, u⟫_ℂ = φ_1 / (1 - (ω : ℂ) ^ 2 * φ_2 * M_tail) :=
      eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hχu_mul)
    have hφ_Rχ : ⟪φ_ch, R_unc χ_ch⟫_ℂ = φ_1 := by
      dsimp only [φ_1, φ_ch, χ_ch, channelFinEmbed, R_unc]
      simp only [WithLp.prod_inner_apply, prodDiagCLM_apply, map_zero, inner_zero_right, add_zero]
      exact inner_toComplexVec_symm_of_realSymm hB_t z R₀ hR₀_right φ_fin χ_fin
    have heq_φ := congrArg (fun w => ⟪φ_ch, w⟫_ℂ) hbase
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hφ_Rh, mul_zero, add_zero, hφ_Rχ] at heq_φ
    have hgoal : ⟪φ_ch, u⟫_ℂ = ⟪φ_ch, R_unc φ_ch⟫_ℂ - (ω : ℂ) * ⟪h_coup, u⟫_ℂ * φ_1 := by
      linear_combination heq_φ
    rw [hgoal, hhu_eq, hχu_eq]
    field_simp [hden_ne]
    ring
  exact ⟨R_unc, R_coup, hR_unc_left, hR_unc_right, hR_coup_left, hR_coup_right,
    hM_eq, hM_im_pos, hden_ne, hres_id⟩

/-- **Minimal-Escape Transfer Asymptotic and Finiteness of Real Zeros (Stage 2 Bridge)**:
For any finite real symmetric matrix `B_opt` (`hB : B_opt.IsHermitian`) and real vectors
`χ_fin, φ_fin` with minimal escape degree `d : ℕ`:
- `∀ ℓ < d, χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0`, and
- `ν_d := χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0`,
define the exact finite-part rational transfer function via the spectral decomposition of `B_opt`:
`φ_1(z) := ∑ j, (((u_j ⬝ᵥ χ_fin) * (u_j ⬝ᵥ φ_fin) : ℝ) : ℂ) / ((eig_j : ℂ) - z)`.
Then:
1. For every `z : ℂ` with `z.im ≠ 0` and resolvent `R₀` (`(matCLMℂ B_opt - z • 1) R₀ = 1`),
   `⟪toComplexVec χ_fin, R₀ (toComplexVec φ_fin)⟫_ℂ = φ_1 z`;
2. Exact large-`r` asymptotic along the positive real ray:
   `Tendsto (fun r : ℝ => (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ)) atTop (𝓝 (-(ν_d : ℂ)))`;
3. **Finiteness of real zeros**: the set `{r : ℝ | φ_1 (r : ℂ) = 0}` is **finite**
   (in particular `φ_1` cannot vanish on any positive-Lebesgue-measure subset of `ℝ`);
4. **Complex large-modulus asymptotic (Appendix A, TeX line 517)**:
   `Tendsto (fun z : ℂ => z ^ (d + 1) * φ_1 z) (Filter.cocompact ℂ) (𝓝 (-(ν_d : ℂ)))`;
5. **Exact zero-count bound off the poles (Appendix A, TeX line 517)**:
   there is a finite set `S : Finset ℂ` of cardinality `S.card ≤ n - 1` containing every complex
   zero `z` of `φ_1` away from the poles `{eig j}` (in particular at most `n - 1` zeros off the poles). -/
theorem channelModel_transfer_finite_zeros {n : ℕ}
    {B_opt : Matrix (Fin n) (Fin n) ℝ} (hB : B_opt.IsHermitian)
    (χ_fin φ_fin : Fin n → ℝ) (d : ℕ)
    (hprev : ∀ ℓ : ℕ, ℓ < d → χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) = 0)
    (hν_ne : χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) ≠ 0) :
    let eig : Fin n → ℝ := hB.eigenvalues
    let c : Fin n → ℝ := fun j =>
      ((hB.eigenvectorBasis j).ofLp ⬝ᵥ χ_fin) * ((hB.eigenvectorBasis j).ofLp ⬝ᵥ φ_fin)
    let φ_1 : ℂ → ℂ := fun z => ∑ j : Fin n, (c j : ℂ) / ((eig j : ℂ) - z)
    (∀ (z : ℂ) (R₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      (matCLMℂ B_opt - z • 1).comp R₀ = 1 → (∀ j : Fin n, (eig j : ℂ) ≠ z) →
      ⟪toComplexVec χ_fin, R₀ (toComplexVec φ_fin)⟫_ℂ = φ_1 z) ∧
    Tendsto (fun r : ℝ => (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ)) atTop
      (𝓝 (-((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))) ∧
    Set.Finite {r : ℝ | φ_1 (r : ℂ) = 0} ∧
    Tendsto (fun z : ℂ => z ^ (d + 1) * φ_1 z) (Filter.cocompact ℂ)
      (𝓝 (-((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))) ∧
    (∃ S : Finset ℂ, S.card ≤ n - 1 ∧
      ∀ z : ℂ, (∀ j : Fin n, (eig j : ℂ) ≠ z) → φ_1 z = 0 → z ∈ S) := by
  intro eig c φ_1
  let b := hB.eigenvectorBasis
  have hBt : B_optᵀ = B_opt := by simpa [conjTranspose_eq_transpose_real] using hB.eq
  -- Moment identity: `∑ j, c j * eig j ^ ℓ = χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin)`
  have hmom : ∀ ℓ : ℕ, ∑ j : Fin n, c j * (eig j) ^ ℓ = χ_fin ⬝ᵥ ((B_opt ^ ℓ) *ᵥ φ_fin) := by
    intro ℓ
    have heig_vec : ∀ j : Fin n, B_opt *ᵥ (b j).ofLp = eig j • (b j).ofLp := fun j =>
      hB.mulVec_eigenvectorBasis j
    have heig_pow : ∀ j : Fin n, (B_opt ^ ℓ) *ᵥ (b j).ofLp = (eig j) ^ ℓ • (b j).ofLp := by
      intro j
      induction ℓ with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig_vec j, smul_smul,
          pow_succ, mul_comm (eig j ^ k)]
    have hrepr : φ_fin = ∑ j : Fin n, ((b j).ofLp ⬝ᵥ φ_fin) • (b j).ofLp := by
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
  -- Part 1: spectral representation of `⟪toComplexVec χ_fin, R₀ (toComplexVec φ_fin)⟫_ℂ`
  have hpart1 : ∀ (z : ℂ) (R₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      (matCLMℂ B_opt - z • 1).comp R₀ = 1 → (∀ j : Fin n, (eig j : ℂ) ≠ z) →
      ⟪toComplexVec χ_fin, R₀ (toComplexVec φ_fin)⟫_ℂ = φ_1 z := by
    intro z R₀ hR₀ hne
    have hB_eigℂ : ∀ j : Fin n,
        (matCLMℂ B_opt - z • 1) (toComplexVec (b j).ofLp) =
        (((eig j : ℂ) - z)) • toComplexVec (b j).ofLp := fun j => by
      change matCLMℂ B_opt (toComplexVec (b j).ofLp) - z • toComplexVec (b j).ofLp = _
      rw [matCLMℂ_apply_toComplexVec, hB.mulVec_eigenvectorBasis j]
      ext p
      dsimp only [eig, b]
      simp [toComplexVec_apply, sub_mul]
    have hR₀_eigℂ : ∀ j : Fin n,
        R₀ (toComplexVec (b j).ofLp) = (((eig j : ℂ) - z)⁻¹) • toComplexVec (b j).ofLp := fun j => by
      have hne_j : (eig j : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hne j)
      have h1 : (matCLMℂ B_opt - z • 1) ((((eig j : ℂ) - z)⁻¹) • toComplexVec (b j).ofLp) =
          toComplexVec (b j).ofLp := by
        rw [map_smul, hB_eigℂ j, smul_smul, inv_mul_cancel₀ hne_j, one_smul]
      -- Since `B_opt - z I` has right inverse `R₀` on finite-dim space, it is bijective, so `R₀ ∘ (B_opt - z I) = 1`
      have hsurj : Function.Surjective (matCLMℂ B_opt - z • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ]
          EuclideanSpace ℂ (Fin n))) := fun y =>
        ⟨R₀ y, by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f y) hR₀⟩
      have hinj : Function.Injective (matCLMℂ B_opt - z • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ]
          EuclideanSpace ℂ (Fin n))) :=
        LinearMap.injective_iff_surjective.mpr hsurj
      refine hinj ?_
      have h2 : (matCLMℂ B_opt - z • 1) (R₀ (toComplexVec (b j).ofLp)) = toComplexVec (b j).ofLp := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f => f (toComplexVec (b j).ofLp)) hR₀
      rw [h1, h2]
    have hreprℂ : toComplexVec φ_fin =
        ∑ j : Fin n, (((b j).ofLp ⬝ᵥ φ_fin : ℝ) : ℂ) • toComplexVec (b j).ofLp := by
      have hr := b.sum_repr' (WithLp.toLp 2 φ_fin)
      have hval := congrArg WithLp.ofLp hr
      ext p
      have hp := congrFun hval p
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hp
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hp
      rw [toComplexVec_apply, ← hp, WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toComplexVec_apply,
        Complex.ofReal_mul, dotProduct_comm]
    rw [hreprℂ, map_sum, inner_sum]
    dsimp only [φ_1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hR₀_eigℂ j, inner_smul_right, inner_smul_right]
    have hinner_b : ⟪toComplexVec χ_fin, toComplexVec (b j).ofLp⟫_ℂ = (((b j).ofLp ⬝ᵥ χ_fin : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, toComplexVec_apply, Complex.conj_ofReal,
        dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hinner_b]
    dsimp only [c]; push_cast; ring
  -- Part 2: large-`r` asymptotic `r^{d+1} * φ_1(r) → -ν_d`
  have hpart2 : Tendsto (fun r : ℝ => (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ)) atTop
      (𝓝 (-((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))) := by
    set Rmax : ℝ := (∑ j : Fin n, |eig j|) + 1
    have hRmax_pos : 0 < Rmax := by dsimp only [Rmax]; positivity
    have heig_lt : ∀ j : Fin n, |eig j| < Rmax := fun j => by
      have hle : |eig j| ≤ ∑ i : Fin n, |eig i| :=
        Finset.single_le_sum (f := fun i : Fin n => |eig i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [Rmax]; linarith
    -- Exact geometric expansion for `r > Rmax`:
    -- `(r : ℂ)^(d+1) * φ_1(r) = -(ν_d : ℂ) + ∑ j, (c j * (eig j)^(d+1) : ℂ) / ((eig j : ℂ) - r)`
    have hexpand : ∀ᶠ r : ℝ in atTop,
        (r : ℂ) ^ (d + 1) * φ_1 (r : ℂ) =
          -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ) +
          ∑ j : Fin n, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := by
      filter_upwards [eventually_gt_atTop Rmax] with r hr
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hRmax_pos hr).ne'
      have hgeom : ∀ j : Fin n,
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
          clear hne hr hr_ne hprev hν_ne hmom hpart1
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
      have hterm : ∀ j : Fin n,
          (r : ℂ) ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - (r : ℂ))) =
            -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
            ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := fun j => by
        calc (r : ℂ) ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - (r : ℂ)))
            = (c j : ℂ) * ((r : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ))) := by ring
          _ = (c j : ℂ) * (-(∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
                (eig j : ℂ) ^ (d + 1) / ((eig j : ℂ) - (r : ℂ))) := by rw [hgeom j]
          _ = -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ)) +
                ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ)) := by
                rw [mul_add, mul_neg, Finset.mul_sum]; push_cast
                congr 1
                · congr 1; refine Finset.sum_congr rfl fun ℓ _ => by ring
                · ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · simp only [Nat.sub_self, pow_zero, mul_one]
        congr 1
        have hm := hmom d
        rw [← hm]
        push_cast; rfl
      · intro ℓ hℓ
        have hlt : ℓ < d := Finset.mem_range.mp hℓ
        have hfactor : ∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ * (r : ℂ) ^ (d - ℓ) =
            (∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ) * (r : ℂ) ^ (d - ℓ) :=
          (Finset.sum_mul _ _ _).symm
        rw [hfactor]
        have h0 : ∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ = 0 := by
          have hm := hmom ℓ
          rw [hprev ℓ hlt] at hm
          exact_mod_cast hm
        rw [h0, zero_mul]
    have hrem_zero : Tendsto (fun r : ℝ =>
        ∑ j : Fin n, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - (r : ℂ))) atTop (𝓝 0) := by
      have hfin : ∀ s : Finset (Fin n), Tendsto (fun r : ℝ =>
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
  -- Part 4: Complex large-modulus asymptotic `z^{d+1} * φ_1(z) → -ν_d` as `‖z‖ → ∞`
  have hpart4 : Tendsto (fun z : ℂ => z ^ (d + 1) * φ_1 z) (Filter.cocompact ℂ)
      (𝓝 (-((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))) := by
    set Rmax : ℝ := (∑ j : Fin n, |eig j|) + 1
    have heig_lt : ∀ j : Fin n, |eig j| < Rmax := fun j => by
      have hle : |eig j| ≤ ∑ i : Fin n, |eig i| :=
        Finset.single_le_sum (f := fun i : Fin n => |eig i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [Rmax]; linarith
    have hev_gt : ∀ᶠ z : ℂ in Filter.cocompact ℂ, Rmax < ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop Rmax)
    have hexpandℂ : ∀ᶠ z : ℂ in Filter.cocompact ℂ,
        z ^ (d + 1) * φ_1 z =
          -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ) +
          ∑ j : Fin n, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - z) := by
      filter_upwards [hev_gt] with z hz
      have hgeom : ∀ j : Fin n,
          z ^ (d + 1) / ((eig j : ℂ) - z) =
            -(∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * z ^ (d - ℓ)) +
            (eig j : ℂ) ^ (d + 1) / ((eig j : ℂ) - z) := by
        intro j
        have hne : (eig j : ℂ) - z ≠ 0 := by
          intro h0
          have heq : (eig j : ℂ) = z := sub_eq_zero.mp h0
          have hnorm : |eig j| = ‖z‖ := by
            rw [← heq, Complex.norm_real, Real.norm_eq_abs]
          linarith [heig_lt j]
        have htele : ((eig j : ℂ) - z) *
            (∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * z ^ (d - ℓ)) =
            (eig j : ℂ) ^ (d + 1) - z ^ (d + 1) := by
          clear hne hz hprev hν_ne hmom hpart1 hpart2
          induction d with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add]
            have hshift : ∑ ℓ ∈ Finset.range (k + 1), (eig j : ℂ) ^ ℓ * z ^ (k + 1 - ℓ) =
                z * ∑ ℓ ∈ Finset.range (k + 1), (eig j : ℂ) ^ ℓ * z ^ (k - ℓ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              have hexp : k + 1 - ℓ = (k - ℓ) + 1 := by omega
              rw [hexp, pow_succ']; ring
            rw [hshift, ← mul_assoc, mul_comm ((eig j : ℂ) - z) z, mul_assoc, ih]
            simp only [Nat.sub_self, pow_zero, mul_one]; ring
        field_simp [hne]
        linear_combination htele
      dsimp only [φ_1]
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin n,
          z ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - z)) =
            -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * z ^ (d - ℓ)) +
            ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - z) := fun j => by
        calc z ^ (d + 1) * ((c j : ℂ) / ((eig j : ℂ) - z))
            = (c j : ℂ) * (z ^ (d + 1) / ((eig j : ℂ) - z)) := by ring
          _ = (c j : ℂ) * (-(∑ ℓ ∈ Finset.range (d + 1), (eig j : ℂ) ^ ℓ * z ^ (d - ℓ)) +
                (eig j : ℂ) ^ (d + 1) / ((eig j : ℂ) - z)) := by rw [hgeom j]
          _ = -(∑ ℓ ∈ Finset.range (d + 1), (c j : ℂ) * (eig j : ℂ) ^ ℓ * z ^ (d - ℓ)) +
                ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - z) := by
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
        have hfactor : ∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ * z ^ (d - ℓ) =
            (∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ) * z ^ (d - ℓ) :=
          (Finset.sum_mul _ _ _).symm
        rw [hfactor]
        have h0 : ∑ j : Fin n, (c j : ℂ) * (eig j : ℂ) ^ ℓ = 0 := by
          have hm := hmom ℓ
          rw [hprev ℓ hlt] at hm
          exact_mod_cast hm
        rw [h0, zero_mul]
    have hrem_zeroℂ : Tendsto (fun z : ℂ =>
        ∑ j : Fin n, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - z))
        (Filter.cocompact ℂ) (𝓝 0) := by
      have hfin : ∀ s : Finset (Fin n), Tendsto (fun z : ℂ =>
          ∑ j ∈ s, ((c j * (eig j) ^ (d + 1) : ℝ) : ℂ) / ((eig j : ℂ) - z))
          (Filter.cocompact ℂ) (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha_tend : Tendsto (fun z : ℂ =>
              ((c a * (eig a) ^ (d + 1) : ℝ) : ℂ) / ((eig a : ℂ) - z))
              (Filter.cocompact ℂ) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
              (show Tendsto (fun z : ℂ => |c a * (eig a) ^ (d + 1)| * (‖z‖ - Rmax)⁻¹)
                  (Filter.cocompact ℂ) (𝓝 0) by
                have hinv : Tendsto (fun z : ℂ => (‖z‖ - Rmax)⁻¹) (Filter.cocompact ℂ) (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp
                    ((tendsto_id.atTop_add tendsto_const_nhds).comp tendsto_norm_cocompact_atTop)
                simpa only [mul_zero] using (tendsto_const_nhds (x := |c a * (eig a) ^ (d + 1)|)).mul hinv)
            filter_upwards [hev_gt] with z hz
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) ?_) (abs_nonneg _)
            have htri := norm_sub_norm_le z (eig a : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at htri
            linarith [heig_lt a]
          have hadd := ha_tend.add ih
          rw [add_zero] at hadd
          exact hadd.congr fun z => (Finset.sum_insert ha).symm
      exact hfin Finset.univ
    have hlim := (tendsto_const_nhds (x := -((χ_fin ⬝ᵥ ((B_opt ^ d) *ᵥ φ_fin) : ℝ) : ℂ))).add hrem_zeroℂ
    rw [add_zero] at hlim
    exact hlim.congr' (hexpandℂ.mono fun _ h => h.symm)
  -- Part 3 & Part 5: cleared-denominator polynomial `P` of degree `≤ n - 1`
  let P : Polynomial ℂ :=
    ∑ j : Fin n, Polynomial.C (c j : ℂ) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)
  let Q : Polynomial ℂ := ∏ i : Fin n, (Polynomial.C (eig i : ℂ) - Polynomial.X)
  have hPQ : ∀ z : ℂ, (∀ j : Fin n, (eig j : ℂ) ≠ z) → P.eval z = Q.eval z * φ_1 z := by
    intro z hne
    dsimp only [P, Q, φ_1]
    change Polynomial.evalRingHom z
        (∑ j : Fin n, Polynomial.C (c j : ℂ) *
          ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)) = _
    rw [map_sum, Polynomial.eval_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Polynomial.C (c j : ℂ) *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X)).eval z = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod : (∏ i : Fin n, (Polynomial.C (eig i : ℂ) - Polynomial.X).eval z) =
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
      set Rmax : ℝ := (∑ j : Fin n, |eig j|) + 1
      filter_upwards [eventually_gt_atTop Rmax] with r hr
      have hne : ∀ j : Fin n, (eig j : ℂ) ≠ (r : ℂ) := fun j h0 => by
        have heq := Complex.ofReal_injective h0
        have hle : |eig j| ≤ ∑ i : Fin n, |eig i| :=
          Finset.single_le_sum (f := fun i : Fin n => |eig i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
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
  have hpart3 : Set.Finite {r : ℝ | φ_1 (r : ℂ) = 0} := by
    have hsub : {r : ℝ | φ_1 (r : ℂ) = 0} ⊆
        (Set.range eig) ∪ ((Complex.ofReal) ⁻¹' (P.roots.toFinset : Set ℂ)) := by
      intro r hr
      by_cases hex : ∃ j : Fin n, eig j = r
      · exact Or.inl hex
      · right
        push Not at hex
        have hne : ∀ j : Fin n, (eig j : ℂ) ≠ (r : ℂ) := fun j h0 =>
          hex j (Complex.ofReal_injective h0)
        have hP0 : P.eval (r : ℂ) = 0 := by
          rw [hPQ (r : ℂ) hne, hr, mul_zero]
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        exact hP0
    refine ((Set.finite_range eig).union ?_).subset hsub
    exact (P.roots.toFinset.finite_toSet).preimage Complex.ofReal_injective.injOn
  have hP_deg : P.natDegree ≤ n - 1 := by
    dsimp only [P]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hlin : ∀ i ∈ Finset.univ.erase j,
        (Polynomial.C (eig i : ℂ) - Polynomial.X).natDegree ≤ (1 : ℕ) :=
      fun i _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hsum_le : ∑ i ∈ Finset.univ.erase j, (Polynomial.C (eig i : ℂ) - Polynomial.X).natDegree ≤
        ∑ _i ∈ Finset.univ.erase j, (1 : ℕ) := Finset.sum_le_sum hlin
    have hcard : ∑ _i ∈ Finset.univ.erase j, (1 : ℕ) = n - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact hsum_le.trans_eq hcard
  have hpart5 : ∃ S : Finset ℂ, S.card ≤ n - 1 ∧
      ∀ z : ℂ, (∀ j : Fin n, (eig j : ℂ) ≠ z) → φ_1 z = 0 → z ∈ S := by
    refine ⟨P.roots.toFinset, ?_, fun z hne hz0 => ?_⟩
    · exact (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg)
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hPQ z hne, hz0, mul_zero]
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end UnifiedChannelModel

end

end BackwardError

