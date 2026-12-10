module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Borel Transform Vertical Boundary Limits (Imaginary and Real Parts) in Pure Mathlib

For any finite Borel measure `μ : Measure ℝ` (which may carry arbitrary singular-continuous and
pure-point components alongside its absolutely continuous part), this module proves in pure stock
Mathlib:

1. **Vertical imaginary-part Poisson boundary limit (`borelTransform_im_tendsto_rnDeriv_ae`):**
   for Lebesgue-a.e. `lam : ℝ`,
   `π⁻¹ * (∫ t, ((t : ℂ) - (lam + y I))⁻¹ ∂μ).im → (μ.rnDeriv volume lam).toReal` as `y ↓ 0`.
2. **Affine pushforward Radon–Nikodym formula (`affine_sum_rnDeriv_ae`):**
   exact a.e. identification of the Lebesgue density of
   `μ_tot := ∑ i, ENNReal.ofReal ((ξ i)^2) • (μ i).map (fun t => lam_i i + α_tail * t)`.
3. **Non-tangential Disk Fatou theorem (`diskPoisson_nontangential_tendsto_ae`)** and **Hardy
   `H^∞(𝔻)` Poisson representation + Jensen boundary nonvanishing (`disk_boundary_ae_ne_one`)**.
4. **Full a.e. finite complex and real-part vertical limits (`borelTransform_tendsto_finite_ae`,
   `borelTransform_re_tendsto_finite_ae`):**
   for Lebesgue-a.e. `lam : ℝ`, `∫ t, ((t : ℂ) - (lam + y I))⁻¹ ∂μ` converges to a finite complex
   limit as `y ↓ 0` (in particular its real part has a finite vertical limit a.e.).
-/

@[expose] public section

open scoped ENNReal NNReal Real Topology BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Metric Filter Set

namespace BackwardError

noncomputable section

section RealPoissonBoundary

/-- Real Poisson kernel `P_y(u) = (1 / π) * y / (u^2 + y^2)`. -/
def poissonKernelReal (y u : ℝ) : ℝ :=
  π⁻¹ * (y / (u ^ 2 + y ^ 2))

/-- Radial derivative `-P_y'(r) = (2 / π) * y * r / (r^2 + y^2)^2` for `r ≥ 0, y > 0`. -/
def poissonDerivKernel (y r : ℝ) : ℝ :=
  (2 / π) * (y * r) / (r ^ 2 + y ^ 2) ^ 2

lemma poissonKernelReal_nonneg {y : ℝ} (hy : 0 < y) (u : ℝ) : 0 ≤ poissonKernelReal y u := by
  unfold poissonKernelReal; positivity

lemma poissonDerivKernel_nonneg {y r : ℝ} (hy : 0 < y) (hr : 0 ≤ r) :
    0 ≤ poissonDerivKernel y r := by
  unfold poissonDerivKernel; positivity

lemma poissonKernelReal_le_inv_pi_y {y : ℝ} (hy : 0 < y) (u : ℝ) :
    poissonKernelReal y u ≤ (π * y)⁻¹ := by
  unfold poissonKernelReal
  have h1 : y / (u ^ 2 + y ^ 2) ≤ y / y ^ 2 :=
    div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith [sq_nonneg u])
  have h2 : y / y ^ 2 = y⁻¹ := by field_simp [hy.ne']
  rw [h2] at h1
  calc π⁻¹ * (y / (u ^ 2 + y ^ 2)) ≤ π⁻¹ * y⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)
    _ = (π * y)⁻¹ := by rw [mul_inv]

lemma poissonKernelReal_tendsto_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ => poissonKernelReal y δ) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun y : ℝ => poissonKernelReal y δ) 0 := by
    unfold poissonKernelReal
    have hden : δ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h0 : poissonKernelReal 0 δ = 0 := by simp [poissonKernelReal]
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [h0] at ht

/-- Exact antiderivative of `poissonDerivKernel y`:
`d/dr (-poissonKernelReal y r) = poissonDerivKernel y r`. -/
lemma hasDerivAt_neg_poissonKernelReal {y : ℝ} (hy : 0 < y) (r : ℝ) :
    HasDerivAt (fun x : ℝ => -poissonKernelReal y x) (poissonDerivKernel y r) r := by
  have hden : r ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hd_sq : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (y ^ 2)
  have hd_inv : HasDerivAt (fun x : ℝ => (x ^ 2 + y ^ 2)⁻¹) (-(2 * r) / (r ^ 2 + y ^ 2) ^ 2) r :=
    hd_sq.inv hden
  have hfull : HasDerivAt (fun x : ℝ => -(π⁻¹ * (y * (x ^ 2 + y ^ 2)⁻¹)))
      (-(π⁻¹ * (y * (-(2 * r) / (r ^ 2 + y ^ 2) ^ 2)))) r :=
    ((hd_inv.const_mul y).const_mul π⁻¹).neg
  have heq_fn : (fun x : ℝ => -poissonKernelReal y x) =
      (fun x : ℝ => -(π⁻¹ * (y * (x ^ 2 + y ^ 2)⁻¹))) := by
    ext x; unfold poissonKernelReal; rw [div_eq_mul_inv]
  have heq_val : -(π⁻¹ * (y * (-(2 * r) / (r ^ 2 + y ^ 2) ^ 2))) = poissonDerivKernel y r := by
    unfold poissonDerivKernel; field_simp [Real.pi_pos.ne', hden]
  rw [heq_fn, ← heq_val]
  exact hfull

/-- Layer-cake FTC identity on `(a, ∞)`:
`∫ r in Ioi a, poissonDerivKernel y r = poissonKernelReal y a` for `a ≥ 0, y > 0`. -/
lemma integral_poissonDerivKernel_Ioi {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a) :
    ∫ r in Ioi a, poissonDerivKernel y r = poissonKernelReal y a := by
  have htend : Tendsto (fun r : ℝ => -poissonKernelReal y r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun r : ℝ => -(π⁻¹ * y) * (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(π⁻¹ * y))).mul h1
    refine h2.congr fun r => ?_
    unfold poissonKernelReal; ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ => hasDerivAt_neg_poissonKernelReal hy r)
    (fun r hr => poissonDerivKernel_nonneg hy (ha.trans (le_of_lt hr)))
    htend
  simpa using h

/-- Exact antiderivative of `2 * r * poissonDerivKernel y r`:
`F_y(r) = (2 / π) * (arctan (r / y) - y * r / (r^2 + y^2))`. -/
def poissonWeightAntideriv (y r : ℝ) : ℝ :=
  (2 / π) * (Real.arctan (r / y) - y * r / (r ^ 2 + y ^ 2))

lemma hasDerivAt_poissonWeightAntideriv {y : ℝ} (hy : 0 < y) (r : ℝ) :
    HasDerivAt (poissonWeightAntideriv y) (2 * r * poissonDerivKernel y r) r := by
  have hden : r ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hd_div : HasDerivAt (fun x : ℝ => x / y) (1 / y) r := by
    simpa using (hasDerivAt_id r).div_const y
  have hd_atan : HasDerivAt (fun x : ℝ => Real.arctan (x / y))
      ((1 + (r / y) ^ 2)⁻¹ * (1 / y)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (r / y)).comp r hd_div
  have hd_num : HasDerivAt (fun x : ℝ => y * x) y r := by
    simpa using (hasDerivAt_id r).const_mul y
  have hd_den : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (y ^ 2)
  have hd_frac : HasDerivAt (fun x : ℝ => y * x / (x ^ 2 + y ^ 2))
      ((y * (r ^ 2 + y ^ 2) - y * r * (2 * r)) / (r ^ 2 + y ^ 2) ^ 2) r :=
    hd_num.div hd_den hden
  have hfull : HasDerivAt (fun x : ℝ => (2 / π) * (Real.arctan (x / y) - y * x / (x ^ 2 + y ^ 2)))
      ((2 / π) * ((1 + (r / y) ^ 2)⁻¹ * (1 / y) -
        (y * (r ^ 2 + y ^ 2) - y * r * (2 * r)) / (r ^ 2 + y ^ 2) ^ 2)) r :=
    (hd_atan.sub hd_frac).const_mul (2 / π)
  have heq : (2 / π) * ((1 + (r / y) ^ 2)⁻¹ * (1 / y) -
        (y * (r ^ 2 + y ^ 2) - y * r * (2 * r)) / (r ^ 2 + y ^ 2) ^ 2) =
      2 * r * poissonDerivKernel y r := by
    unfold poissonDerivKernel
    have hden2 : 1 + (r / y) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hy.ne', hden, hden2]
    ring
  rw [← heq]
  exact hfull

lemma tendsto_poissonWeightAntideriv_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (poissonWeightAntideriv y) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => Real.arctan (r / y)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Filter.Tendsto.atTop_div_const hy tendsto_id)
  have h2 : Tendsto (fun r : ℝ => y * r / (r ^ 2 + y ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : ℝ => y * r⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y)).mul tendsto_inv_atTop_zero
    refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun r hr => by positivity) ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hle : r ^ 2 ≤ r ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
    calc y * r / (r ^ 2 + y ^ 2) ≤ y * r / r ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = y * r⁻¹ := by field_simp [hr.ne']
  have h3 := (h1.sub h2).const_mul (2 / π)
  have hval : (2 / π) * (π / 2 - 0) = 1 := by field_simp [Real.pi_pos.ne']; ring
  rwa [hval] at h3

lemma integral_two_mul_poissonDerivKernel_Ioi {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a) :
    ∫ r in Ioi a, 2 * r * poissonDerivKernel y r = 1 - poissonWeightAntideriv y a := by
  exact integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ => hasDerivAt_poissonWeightAntideriv hy r)
    (fun r hr => mul_nonneg (mul_nonneg (by norm_num) (ha.trans (le_of_lt hr)))
      (poissonDerivKernel_nonneg hy (ha.trans (le_of_lt hr))))
    (tendsto_poissonWeightAntideriv_atTop hy)

lemma integral_two_mul_poissonDerivKernel_Ioi_zero {y : ℝ} (hy : 0 < y) :
    ∫ r in Ioi (0 : ℝ), 2 * r * poissonDerivKernel y r = 1 := by
  rw [integral_two_mul_poissonDerivKernel_Ioi hy le_rfl]
  simp [poissonWeightAntideriv]

lemma integral_two_mul_poissonDerivKernel_Ioo {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    ∫ r in Ioo 0 δ, 2 * r * poissonDerivKernel y r = poissonWeightAntideriv y δ := by
  have hint_all : IntegrableOn (fun r : ℝ => 2 * r * poissonDerivKernel y r) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun r _ => hasDerivAt_poissonWeightAntideriv hy r)
      (fun r hr => mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr))
        (poissonDerivKernel_nonneg hy (le_of_lt hr)))
      (tendsto_poissonWeightAntideriv_atTop hy)
  have hsplit : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hr; rcases lt_or_ge r δ with h | h; exact Or.inl ⟨hr, h⟩; exact Or.inr h
    · rintro (⟨hr, _⟩ | hr); exact hr; exact hδ.trans_le hr
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ici δ) :=
    Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h2 h1.2
  have hsum : ∫ r in Ioi (0 : ℝ), 2 * r * poissonDerivKernel y r =
      (∫ r in Ioo 0 δ, 2 * r * poissonDerivKernel y r) +
      (∫ r in Ici δ, 2 * r * poissonDerivKernel y r) := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj measurableSet_Ici
      (hint_all.mono_set (by rw [hsplit]; exact subset_union_left))
      (hint_all.mono_set (by rw [hsplit]; exact subset_union_right))
  rw [integral_two_mul_poissonDerivKernel_Ioi_zero hy,
    MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_two_mul_poissonDerivKernel_Ioi hy hδ.le] at hsum
  linarith

lemma tendsto_poissonWeightAntideriv_nhdsGT {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ => poissonWeightAntideriv y δ) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun y : ℝ => δ / y) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun y : ℝ => Real.arctan (δ / y)) (𝓝[>] 0) (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have h2 : Tendsto (fun y : ℝ => y * δ / (δ ^ 2 + y ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ => y * δ / (δ ^ 2 + y ^ 2)) 0 := by
      have hden : δ ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have h0 : (0 : ℝ) * δ / (δ ^ 2 + (0 : ℝ) ^ 2) = 0 := by simp
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  have h3 := (h1.sub h2).const_mul (2 / π)
  have hval : (2 / π) * (π / 2 - 0) = 1 := by field_simp [Real.pi_pos.ne']; ring
  rwa [hval] at h3

/-- Tonelli layer-cake formula expressing the Poisson integral of any finite measure `μ` on `ℝ`
in terms of closed-ball measures `μ (closedBall lam r)`. -/
lemma lintegral_poissonKernelReal_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ t : ℝ, ENNReal.ofReal (poissonKernelReal y (t - lam)) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) := by
  have hpt : ∀ t : ℝ, ENNReal.ofReal (poissonKernelReal y (t - lam)) =
      ∫⁻ r in Ioi (0 : ℝ),
        (if |t - lam| ≤ r then ENNReal.ofReal (poissonDerivKernel y r) else 0) := by
    intro t
    have hint_pos : IntegrableOn (poissonDerivKernel y) (Ioi |t - lam|) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (fun r _ => hasDerivAt_neg_poissonKernelReal hy r)
        (fun r hr => poissonDerivKernel_nonneg hy ((abs_nonneg _).trans (le_of_lt hr)))
        (by
          have h1 : Tendsto (fun r : ℝ => (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
          have h2 : Tendsto (fun r : ℝ => -(π⁻¹ * y) * (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := -(π⁻¹ * y))).mul h1
          exact h2.congr fun r => by unfold poissonKernelReal; ring)
    have hval : ∫ r in Ioi |t - lam|, poissonDerivKernel y r = poissonKernelReal y (t - lam) := by
      rw [integral_poissonDerivKernel_Ioi hy (abs_nonneg _)]
      unfold poissonKernelReal; rw [sq_abs]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_pos
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
        poissonDerivKernel_nonneg hy ((abs_nonneg _).trans (le_of_lt hr)))]
    have hsub : Ioi |t - lam| ⊆ Ioi (0 : ℝ) := fun r hr => (abs_nonneg _).trans_lt hr
    rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator measurableSet_Ioi]
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    have hne_pt : ∀ᵐ (r : ℝ) ∂(volume : Measure ℝ), r ≠ |t - lam| := by
      rw [ae_iff]; simp
    filter_upwards [hne_pt] with r hr _
    by_cases hlt : |t - lam| < r
    · simp [Set.indicator_of_mem (show r ∈ Ioi |t - lam| from hlt), hlt.le]
    · have hgt : ¬ (|t - lam| ≤ r) := fun hle => hlt (lt_of_le_of_ne hle hr.symm)
      simp [Set.indicator_of_notMem (show r ∉ Ioi |t - lam| from hlt), hgt]
  simp_rw [hpt]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      if |p.1 - lam| ≤ p.2 then ENNReal.ofReal (poissonDerivKernel y p.2) else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | |p.1 - lam| ≤ p.2} :=
      isClosed_le (by fun_prop) continuous_snd |>.measurableSet
    exact Measurable.ite hset (by unfold poissonDerivKernel; fun_prop) measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have hset_eq : {t : ℝ | |t - lam| ≤ r} = Metric.closedBall lam r := by
    ext t; simp [Metric.mem_closedBall, Real.dist_eq]
  have hfun : (fun t : ℝ => if |t - lam| ≤ r then ENNReal.ofReal (poissonDerivKernel y r) else 0) =
      (Metric.closedBall lam r).indicator (fun _ => ENNReal.ofReal (poissonDerivKernel y r)) := by
    ext t; rw [← hset_eq]; by_cases h : |t - lam| ≤ r <;> simp [h]
  rw [hfun, lintegral_indicator measurableSet_closedBall, setLIntegral_const]

/-- Pointwise convergence of the real Poisson integral at any Lebesgue differentiation point of `μ`. -/
theorem poisson_tendsto_of_closedBall_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lam : ℝ) {w_e : ℝ≥0∞} (hw_ne : w_e ≠ ⊤)
    (hdiff : Tendsto (fun r : ℝ => μ (Metric.closedBall lam r) / volume (Metric.closedBall lam r))
      (𝓝[>] 0) (𝓝 w_e)) :
    Tendsto (fun y : ℝ => ∫ t : ℝ, poissonKernelReal y (t - lam) ∂μ) (𝓝[>] 0) (𝓝 w_e.toReal) := by
  set w : ℝ := w_e.toReal
  have hw_nn : 0 ≤ w := ENNReal.toReal_nonneg
  have hdiff_real : Tendsto
      (fun r : ℝ => (μ (Metric.closedBall lam r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 w) := by
    have h1 := (ENNReal.continuousAt_toReal hw_ne).tendsto.comp hdiff
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply, Real.volume_closedBall, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * r)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
      |(μ (Metric.closedBall lam r)).toReal / (2 * r) - w| < ε / 2 := by
    have hev := Metric.tendsto_nhds.mp hdiff_real (ε / 2) hε2
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδp, hδf⟩ := hev
    exact ⟨δ, hδp, fun r hr => by
      have h := hδf (by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2) hr.1
      simpa [Real.dist_eq] using h⟩
  -- For `y > 0`, `∫ P_y(t - lam) dμ = (∫⁻ r in Ioi 0, K_y(r) * μ(B(lam, r))).toReal`
  have hint_eq : ∀ y > 0, ∫ t : ℝ, poissonKernelReal y (t - lam) ∂μ =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)).toReal := by
    intro y hy
    rw [← lintegral_poissonKernelReal_eq μ lam hy]
    have hnn : 0 ≤ᵐ[μ] fun t => poissonKernelReal y (t - lam) :=
      Eventually.of_forall fun t => poissonKernelReal_nonneg hy _
    have haesm : AEStronglyMeasurable (fun t => poissonKernelReal y (t - lam)) μ := by
      have hc : Continuous (fun t : ℝ => poissonKernelReal y (t - lam)) := by
        unfold poissonKernelReal
        have hne : ∀ t : ℝ, (t - lam) ^ 2 + y ^ 2 ≠ 0 := fun t => by positivity
        fun_prop (disch := assumption)
      exact hc.aestronglyMeasurable
    exact integral_eq_lintegral_of_nonneg_ae hnn haesm
  -- Upper and lower bounds as `y ↓ 0`
  have htail_tend : Tendsto (fun y : ℝ => (μ Set.univ).toReal * poissonKernelReal y δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (μ Set.univ).toReal)).mul (poissonKernelReal_tendsto_zero hδ_pos)
  have hwt_tend : Tendsto (fun y : ℝ => poissonWeightAntideriv y δ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_poissonWeightAntideriv_nhdsGT hδ_pos
  have hev_tail : ∀ᶠ y in 𝓝[>] 0, (μ Set.univ).toReal * poissonKernelReal y δ < ε / 2 :=
    (tendsto_order.mp htail_tend).2 (ε / 2) hε2
  have hev_wt : ∀ᶠ y in 𝓝[>] 0,
      w * (1 - poissonWeightAntideriv y δ) < ε / 2 ∧
      poissonWeightAntideriv y δ ≤ 1 := by
    have h1 : Tendsto (fun y : ℝ => w * (1 - poissonWeightAntideriv y δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hwt_tend)
    filter_upwards [(tendsto_order.mp h1).2 (ε / 2) hε2, self_mem_nhdsWithin] with y hy1 (hy : 0 < y)
    refine ⟨hy1, ?_⟩
    have hnn_int : 0 ≤ ∫ r in Ici δ, 2 * r * poissonDerivKernel y r :=
      setIntegral_nonneg measurableSet_Ici fun r hr =>
        mul_nonneg (mul_nonneg (by norm_num) (hδ_pos.le.trans hr))
          (poissonDerivKernel_nonneg hy (hδ_pos.le.trans hr))
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_two_mul_poissonDerivKernel_Ioi hy hδ_pos.le] at hnn_int
    linarith
  filter_upwards [self_mem_nhdsWithin, hev_tail, hev_wt] with y (hy : 0 < y) htail ⟨hwt1, hwt_le1⟩
  rw [hint_eq y hy, Real.dist_eq, abs_lt]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hr; rcases lt_or_ge r δ with h | h; exact Or.inl ⟨hr, h⟩; exact Or.inr h
    · rintro (⟨hr, _⟩ | hr); exact hr; exact hδ_pos.trans_le hr
  have hdisj : Disjoint (Ioo (0 : ℝ) δ) (Ici δ) :=
    Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h2 h1.2
  have hl_split :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) =
      (∫⁻ r in Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)) +
      (∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)) := by
    conv_lhs => rw [hsplit]
    exact lintegral_union measurableSet_Ici hdisj
  -- Integrability of `2 * r * poissonDerivKernel y r` on `Ioo 0 δ`
  have hint_core : IntegrableOn (fun r : ℝ => 2 * r * poissonDerivKernel y r) (Ioo 0 δ) :=
    (integrableOn_Ioi_deriv_of_nonneg'
      (fun r _ => hasDerivAt_poissonWeightAntideriv hy r)
      (fun r hr => mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr))
        (poissonDerivKernel_nonneg hy (le_of_lt hr)))
      (tendsto_poissonWeightAntideriv_atTop hy)).mono_set fun r hr => hr.1
  have hl_core_eq : ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (2 * r * poissonDerivKernel y r) =
      ENNReal.ofReal (poissonWeightAntideriv y δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_core
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        mul_nonneg (mul_nonneg (by norm_num) hr.1.le) (poissonDerivKernel_nonneg hy hr.1.le)),
      integral_two_mul_poissonDerivKernel_Ioo hy hδ_pos]
  -- Core upper bound
  have hcore_upper :
      ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) ≤
      ENNReal.ofReal ((w + ε / 2) * poissonWeightAntideriv y δ) := by
    have hpt : ∀ r ∈ Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) ≤
        ENNReal.ofReal (w + ε / 2) * ENNReal.ofReal (2 * r * poissonDerivKernel y r) := by
      intro r hr
      have hlt := (abs_lt.mp (hδ r hr)).2
      have hμ_le : (μ (Metric.closedBall lam r)).toReal ≤ (w + ε / 2) * (2 * r) := by
        have h2r : 0 < 2 * r := by linarith [hr.1]
        have := (div_lt_iff₀ h2r).mp (by linarith : (μ (Metric.closedBall lam r)).toReal / (2 * r) < w + ε / 2)
        linarith
      have hμ_enn : μ (Metric.closedBall lam r) ≤ ENNReal.ofReal ((w + ε / 2) * (2 * r)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hμ_le
      calc ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)
          ≤ ENNReal.ofReal (poissonDerivKernel y r) * ENNReal.ofReal ((w + ε / 2) * (2 * r)) := by
            gcongr
        _ = ENNReal.ofReal (w + ε / 2) * ENNReal.ofReal (2 * r * poissonDerivKernel y r) := by
            rw [← ENNReal.ofReal_mul (poissonDerivKernel_nonneg hy hr.1.le),
              ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
    calc ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)
        ≤ ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (w + ε / 2) * ENNReal.ofReal (2 * r * poissonDerivKernel y r) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ENNReal.ofReal (w + ε / 2) * ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (2 * r * poissonDerivKernel y r) :=
          lintegral_const_mul _ (by unfold poissonDerivKernel; fun_prop)
      _ = ENNReal.ofReal ((w + ε / 2) * poissonWeightAntideriv y δ) := by
          rw [hl_core_eq, ← ENNReal.ofReal_mul (by linarith)]
  -- Tail upper bound
  have htail_upper :
      ∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) ≤
      ENNReal.ofReal ((μ Set.univ).toReal * poissonKernelReal y δ) := by
    have hint_tail : IntegrableOn (poissonDerivKernel y) (Ioi δ) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (fun r _ => hasDerivAt_neg_poissonKernelReal hy r)
        (fun r hr => poissonDerivKernel_nonneg hy (hδ_pos.le.trans (le_of_lt hr)))
        (by
          have h1 : Tendsto (fun r : ℝ => (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
          have h2 : Tendsto (fun r : ℝ => -(π⁻¹ * y) * (r ^ 2 + y ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := -(π⁻¹ * y))).mul h1
          exact h2.congr fun r => by unfold poissonKernelReal; ring)
    have hl_tail_eq : ∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r) =
        ENNReal.ofReal (poissonKernelReal y δ) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        ← ofReal_integral_eq_lintegral_ofReal hint_tail
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
            poissonDerivKernel_nonneg hy (hδ_pos.le.trans (le_of_lt hr))),
        integral_poissonDerivKernel_Ioi hy hδ_pos.le]
    calc ∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)
        ≤ ∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r) * μ Set.univ :=
          setLIntegral_mono' measurableSet_Ici fun r _ => by gcongr; exact subset_univ _
      _ = (∫⁻ r in Ici δ, ENNReal.ofReal (poissonDerivKernel y r)) * μ Set.univ :=
          lintegral_mul_const _ (by unfold poissonDerivKernel; fun_prop)
      _ = ENNReal.ofReal ((μ Set.univ).toReal * poissonKernelReal y δ) := by
          conv_lhs => rw [hl_tail_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
          rw [← ENNReal.ofReal_mul (poissonKernelReal_nonneg hy δ), mul_comm]
  -- Core lower bound
  have hcore_lower :
      ENNReal.ofReal (max 0 (w - ε / 2) * poissonWeightAntideriv y δ) ≤
      ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) := by
    have hpt : ∀ r ∈ Ioo 0 δ,
        ENNReal.ofReal (max 0 (w - ε / 2)) * ENNReal.ofReal (2 * r * poissonDerivKernel y r) ≤
        ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) := by
      intro r hr
      have hgt := (abs_lt.mp (hδ r hr)).1
      have hμ_ge : max 0 (w - ε / 2) * (2 * r) ≤ (μ (Metric.closedBall lam r)).toReal := by
        have h2r : 0 < 2 * r := by linarith [hr.1]
        by_cases hwε : 0 ≤ w - ε / 2
        · rw [max_eq_right hwε]
          have := (lt_div_iff₀ h2r).mp (by linarith : w - ε / 2 < (μ (Metric.closedBall lam r)).toReal / (2 * r))
          linarith
        · rw [max_eq_left (le_of_not_ge hwε), zero_mul]
          exact ENNReal.toReal_nonneg
      have hμ_enn : ENNReal.ofReal (max 0 (w - ε / 2) * (2 * r)) ≤ μ (Metric.closedBall lam r) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hμ_ge
      calc ENNReal.ofReal (max 0 (w - ε / 2)) * ENNReal.ofReal (2 * r * poissonDerivKernel y r)
          = ENNReal.ofReal (poissonDerivKernel y r) * ENNReal.ofReal (max 0 (w - ε / 2) * (2 * r)) := by
            rw [← ENNReal.ofReal_mul (le_max_left _ _),
              ← ENNReal.ofReal_mul (poissonDerivKernel_nonneg hy hr.1.le)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) := by gcongr
    calc ENNReal.ofReal (max 0 (w - ε / 2) * poissonWeightAntideriv y δ)
        = ENNReal.ofReal (max 0 (w - ε / 2)) * ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (2 * r * poissonDerivKernel y r) := by
          rw [hl_core_eq, ← ENNReal.ofReal_mul (le_max_left _ _)]
      _ = ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (max 0 (w - ε / 2)) * ENNReal.ofReal (2 * r * poissonDerivKernel y r) :=
          (lintegral_const_mul _ (by unfold poissonDerivKernel; fun_prop)).symm
      _ ≤ ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) :=
          setLIntegral_mono' measurableSet_Ioo hpt
  have hwt_nn : 0 ≤ poissonWeightAntideriv y δ := by
    rw [← integral_two_mul_poissonDerivKernel_Ioo hy hδ_pos]
    exact setIntegral_nonneg measurableSet_Ioo fun r hr =>
      mul_nonneg (mul_nonneg (by norm_num) hr.1.le) (poissonDerivKernel_nonneg hy hr.1.le)
  have hterm1_nn : 0 ≤ (w + ε / 2) * poissonWeightAntideriv y δ :=
    mul_nonneg (by linarith) hwt_nn
  have hterm2_nn : 0 ≤ (μ Set.univ).toReal * poissonKernelReal y δ :=
    mul_nonneg ENNReal.toReal_nonneg (poissonKernelReal_nonneg hy δ)
  -- Combine upper and lower bounds in `ℝ`
  have htot_upper_enn :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) ≤
      ENNReal.ofReal ((w + ε / 2) * poissonWeightAntideriv y δ + (μ Set.univ).toReal * poissonKernelReal y δ) := by
    rw [hl_split, ENNReal.ofReal_add hterm1_nn hterm2_nn]
    exact add_le_add hcore_upper htail_upper
  have htot_ne_top :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_upper_enn
  have htot_upper :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)).toReal ≤
      (w + ε / 2) * poissonWeightAntideriv y δ + (μ Set.univ).toReal * poissonKernelReal y δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_upper_enn
    rwa [ENNReal.toReal_ofReal (add_nonneg hterm1_nn hterm2_nn)] at h
  have htot_lower :
      max 0 (w - ε / 2) * poissonWeightAntideriv y δ ≤
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r)).toReal := by
    have h1 : ENNReal.ofReal (max 0 (w - ε / 2) * poissonWeightAntideriv y δ) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (poissonDerivKernel y r) * μ (Metric.closedBall lam r) := by
      rw [hl_split]; exact hcore_lower.trans le_self_add
    have h2 := ENNReal.toReal_mono htot_ne_top h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (le_max_left _ _) hwt_nn)] at h2
  constructor
  · have hlow1 : (w - ε / 2) * poissonWeightAntideriv y δ ≤ max 0 (w - ε / 2) * poissonWeightAntideriv y δ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hwt_nn
    nlinarith
  · nlinarith

/-- **Vertical Imaginary-Part Borel Transform Boundary Theorem (Pure Stock Mathlib)**:
For ANY finite Borel measure `μ : Measure ℝ`, for Lebesgue-a.e. `lam : ℝ`:
`π⁻¹ * (∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ).im → (μ.rnDeriv volume lam).toReal`
as `y ↓ 0`. -/
theorem borelTransform_im_tendsto_rnDeriv_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ),
      Tendsto (fun y : ℝ =>
        π⁻¹ * (∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ).im)
        (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume lam).toReal)) := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
  have hae_diff : ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ),
      Tendsto (fun a => μ a / volume a) (v.filterAt lam) (𝓝 (μ.rnDeriv volume lam)) :=
    v.ae_tendsto_rnDeriv μ
  have hae_lt_top : ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), μ.rnDeriv volume lam < ⊤ :=
    Measure.rnDeriv_lt_top μ volume
  filter_upwards [hae_diff, hae_lt_top] with lam hdiff hlt
  have hball_tend' : Tendsto (fun r : ℝ => Metric.closedBall lam r) (𝓝[>] 0) (v.filterAt lam) :=
    IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (volume : Measure ℝ)
      (fun _ => lam) id tendsto_id
      (Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) => by
        rw [one_mul]; exact Metric.mem_closedBall_self hr.le)
  have hpois := poisson_tendsto_of_closedBall_tendsto μ lam hlt.ne (hdiff.comp hball_tend')
  refine hpois.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hint_c : Integrable (fun t : ℝ => ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹) μ := by
    have hcont : Continuous (fun t : ℝ => ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹) := by
      have hne : ∀ t : ℝ, (t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun t h0 => by
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add,
          zero_sub, Complex.zero_im, neg_eq_zero] at him
        exact hy.ne' him
      fun_prop (disch := assumption)
    refine Integrable.of_bound hcont.aestronglyMeasurable y⁻¹ (Eventually.of_forall fun t => ?_)
    rw [norm_inv]
    refine inv_anti₀ hy ?_
    have h := Complex.abs_im_le_norm ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add,
      zero_sub, abs_neg, abs_of_pos hy] at h
    exact h
  have him_comm := Complex.imCLM.integral_comp_comm hint_c
  simp only [Complex.imCLM_apply] at him_comm
  rw [← him_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hpt : (((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹).im = y / ((t - lam) ^ 2 + y ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add, zero_sub,
      neg_neg, neg_mul, sq]
    ring
  dsimp only
  rw [hpt, poissonKernelReal]

/-- Exact Radon–Nikodym derivative of a single affine pushforward `μ.map (fun t => c + a * t)`
with `0 < a`: for Lebesgue-a.e. `lam`,
`((μ.map (fun t => c + a * t)).rnDeriv volume lam).toReal = a⁻¹ * (μ.rnDeriv volume ((lam - c) / a)).toReal`. -/
lemma affine_map_rnDeriv_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ lam ∂(volume : Measure ℝ),
      ((μ.map (fun t : ℝ => c + a * t)).rnDeriv volume lam).toReal =
        a⁻¹ * (μ.rnDeriv volume ((lam - c) / a)).toReal := by
  let f : ℝ → ℝ := fun t => c + a * t
  let g : ℝ → ℝ := fun u => (u - c) / a
  have hfg : ∀ u : ℝ, f (g u) = u := fun u => by dsimp only [f, g]; field_simp [ha.ne']; ring
  have hgf : ∀ t : ℝ, g (f t) = t := fun t => by dsimp only [f, g]; field_simp [ha.ne']; ring
  have hf_emb : MeasurableEmbedding f :=
    (Homeomorph.mk (Equiv.mk f g hgf hfg) (by fun_prop) (by fun_prop)).measurableEmbedding
  have hmap_vol : (volume : Measure ℝ).map f = ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    rw [show f = (fun x => c + x) ∘ (fun t => a * t) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop)]
    have hmul : Measure.map (fun t : ℝ => a * t) (volume : Measure ℝ) =
        ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
      simpa using Real.map_volume_mul_left ha.ne'
    have hadd_vol : Measure.map (fun x : ℝ => c + x) (volume : Measure ℝ) = volume :=
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) c).map_eq
    rw [hmul, Measure.map_smul, hadd_vol, abs_of_pos (inv_pos.mpr ha)]
    fun_prop
  have hrn_map := hf_emb.rnDeriv_map μ (volume : Measure ℝ)
  let c_nn : ℝ≥0 := Real.toNNReal a⁻¹
  have hc_coe : (c_nn : ℝ≥0∞) = ENNReal.ofReal a⁻¹ := rfl
  have hc_pos : c_nn ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr ha)).ne'
  have hsm_meas : (ENNReal.ofReal a⁻¹) • (volume : Measure ℝ) = c_nn • (volume : Measure ℝ) := by
    rw [← hc_coe]; rfl
  have hrn_smul : (μ.map f).rnDeriv (ENNReal.ofReal a⁻¹ • (volume : Measure ℝ)) =ᵐ[volume]
      fun u => (ENNReal.ofReal a⁻¹)⁻¹ * (μ.map f).rnDeriv volume u := by
    have h := Measure.rnDeriv_smul_right' (μ.map f) (volume : Measure ℝ) hc_pos
    filter_upwards [h] with u hu
    rw [hsm_meas, hu, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc_pos, hc_coe]
  -- Transfer `∀ᵐ t ∂volume, (μ.map f).rnDeriv (volume.map f) (f t) = μ.rnDeriv volume t` to `u = f t`
  have hrn_u : ∀ᵐ (u : ℝ) ∂(volume : Measure ℝ),
      (μ.map f).rnDeriv (volume.map f) u = μ.rnDeriv volume (g u) := by
    set S : Set ℝ := {u : ℝ | (μ.map f).rnDeriv (volume.map f) u ≠ μ.rnDeriv volume (g u)}
    have hnull_t : volume {t : ℝ | (μ.map f).rnDeriv (volume.map f) (f t) ≠ μ.rnDeriv volume t} = 0 :=
      ae_iff.mp hrn_map
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    have hS_meas : MeasurableSet S :=
      (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _)
        ((Measure.measurable_rnDeriv _ _).comp hg_meas)).compl
    have hmap_null : (volume.map f) S = 0 := by
      rw [Measure.map_apply hf_emb.measurable hS_meas]
      have hpre : f ⁻¹' S =
          {t : ℝ | (μ.map f).rnDeriv (volume.map f) (f t) ≠ μ.rnDeriv volume t} := by
        ext t; simp [S, hgf t]
      rw [hpre]; exact hnull_t
    rw [hmap_vol, smul_apply, smul_eq_mul, mul_eq_zero] at hmap_null
    have hvol_null : volume S = 0 :=
      hmap_null.resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
    exact ae_iff.mpr hvol_null
  filter_upwards [hrn_u, hrn_smul] with u hu hsm
  rw [hmap_vol] at hu
  have hcomb : (ENNReal.ofReal a⁻¹)⁻¹ * (μ.map f).rnDeriv volume u = μ.rnDeriv volume (g u) :=
    hsm.symm.trans hu
  have hmul_a : (μ.map f).rnDeriv volume u = ENNReal.ofReal a⁻¹ * μ.rnDeriv volume (g u) := by
    have h1 := congrArg (fun x => ENNReal.ofReal a⁻¹ * x) hcomb
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
      ENNReal.ofReal_ne_top, one_mul] at h1
    exact h1
  rw [hmul_a, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr ha).le]

/-- **Exact Affine-Weighted Sum Radon–Nikodym Formula**:
For finite weights `ξ : Fin s → ℝ`, finite measures `μ : Fin s → Measure ℝ`, centers `lam_i : Fin s → ℝ`,
and `0 < α_tail`, the total pushed-forward tail measure
`μ_tot := ∑ i : Fin s, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t => lam_i i + α_tail * t)`
has Lebesgue Radon–Nikodym derivative equal a.e. to
`∑ i : Fin s, (ξ i) ^ 2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((lam - lam_i i) / α_tail)).toReal`. -/
theorem affine_sum_rnDeriv_ae {s : ℕ} (lam_i ξ : Fin s → ℝ) (μ : Fin s → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] {α_tail : ℝ} (hα : 0 < α_tail) :
    let μ_tot : Measure ℝ :=
      ∑ i : Fin s, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t : ℝ => lam_i i + α_tail * t)
    ∀ᵐ lam ∂(volume : Measure ℝ),
      (μ_tot.rnDeriv volume lam).toReal =
        ∑ i : Fin s, (ξ i) ^ 2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((lam - lam_i i) / α_tail)).toReal := by
  intro μ_tot
  -- Prove by Finset induction on `Finset.univ`
  have hfin : ∀ S : Finset (Fin s),
      IsFiniteMeasure (∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t : ℝ => lam_i i + α_tail * t)) ∧
      ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ),
        ((∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t : ℝ => lam_i i + α_tail * t)).rnDeriv
          volume lam).toReal =
        ∑ i ∈ S, (ξ i) ^ 2 * α_tail⁻¹ * ((μ i).rnDeriv volume ((lam - lam_i i) / α_tail)).toReal := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp; infer_instance, ?_⟩
      filter_upwards [Measure.rnDeriv_zero (volume : Measure ℝ)] with lam hlam
      simp [hlam]
    | insert a S ha ih =>
      obtain ⟨hfin₂, ih_ae⟩ := ih
      set ν₁ : Measure ℝ := ENNReal.ofReal ((ξ a) ^ 2) • (μ a).map (fun t => lam_i a + α_tail * t)
      set ν₂ : Measure ℝ := ∑ i ∈ S, ENNReal.ofReal ((ξ i) ^ 2) • (μ i).map (fun t => lam_i i + α_tail * t)
      have hfin₁ : IsFiniteMeasure ν₁ := ⟨by
        dsimp only [ν₁]
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      have hfin_ins : IsFiniteMeasure (ν₁ + ν₂) := inferInstance
      refine ⟨by simpa [Finset.sum_insert ha] using hfin_ins, ?_⟩
      have hadd := Measure.rnDeriv_add' ν₁ ν₂ (volume : Measure ℝ)
      let c_nn : ℝ≥0 := Real.toNNReal ((ξ a) ^ 2)
      have hc_coe : (c_nn : ℝ≥0∞) = ENNReal.ofReal ((ξ a) ^ 2) := rfl
      have hsm_nn := Measure.rnDeriv_smul_left' ((μ a).map (fun t => lam_i a + α_tail * t))
        (volume : Measure ℝ) c_nn
      have hsm : ν₁.rnDeriv volume =ᵐ[volume]
          fun lam => ENNReal.ofReal ((ξ a) ^ 2) * ((μ a).map (fun t => lam_i a + α_tail * t)).rnDeriv volume lam := by
        filter_upwards [hsm_nn] with lam hlam
        have hν₁ : ν₁ = c_nn • (μ a).map (fun t => lam_i a + α_tail * t) := by
          dsimp only [ν₁]; rw [← hc_coe]; rfl
        rw [hν₁, hlam, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, hc_coe]
      have haff := affine_map_rnDeriv_ae (μ a) (lam_i a) hα
      have hlt₁ : ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), ν₁.rnDeriv volume lam < ⊤ := Measure.rnDeriv_lt_top ν₁ volume
      have hlt₂ : ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ), ν₂.rnDeriv volume lam < ⊤ := Measure.rnDeriv_lt_top ν₂ volume
      filter_upwards [hadd, hsm, haff, ih_ae, hlt₁, hlt₂] with lam hlam_add hlam_sm hlam_aff hlam_ih h1 h2
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((ν₁ + ν₂).rnDeriv volume lam).toReal = _
      rw [hlam_add, Pi.add_apply, ENNReal.toReal_add h1.ne h2.ne, hlam_ih]
      congr 1
      rw [hlam_sm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), hlam_aff, mul_assoc]
  exact (hfin Finset.univ).2

end RealPoissonBoundary

section DiskNonTangentialFatou

/-- Disk Poisson integral on `ball (0 : ℂ) 1` for a bounded measurable function `f : ℝ → ℂ`
on `Ioc 0 (2 * π)`. -/
def diskPoissonIntegral (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π),
    (((1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 : ℝ) : ℂ) * f θ

lemma diskPoissonIntegral_const_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    diskPoissonIntegral (fun _ => (1 : ℂ)) w = 1 := by
  have h1 : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have hpois := h1.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage_def] at hpois
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hpois
  have hsm : ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π),
      (poissonKernel 0 w (circleMap 0 1 θ) • (1 : ℂ)) = 1 := hpois
  conv_rhs => rw [← hsm]
  unfold diskPoissonIntegral
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [poissonKernel_def]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.real_smul]

/-- Elementary chord-vs-angle lower bound via Jordan's inequality `Real.mul_le_sin`:
for `|θ - θ₀| ≤ π`, `(2 / π) * |θ - θ₀| ≤ ‖exp (θ I) - exp (θ₀ I)‖`. -/
lemma chord_ge_two_div_pi_mul_abs {θ θ₀ : ℝ} (h : |θ - θ₀| ≤ π) :
    (2 / π) * |θ - θ₀| ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ := by
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin ((θ - θ₀) / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ = Real.cos (θ - θ₀) :=
      (Real.cos_sub θ θ₀).symm
    have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcs2 : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have hhalf : 1 - Real.cos (θ - θ₀) = 2 * Real.sin ((θ - θ₀) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ - θ₀) / 2)
      have h2 : 2 * ((θ - θ₀) / 2) = θ - θ₀ := by ring
      rw [h2] at this
      nlinarith [Real.cos_sq_add_sin_sq ((θ - θ₀) / 2)]
    nlinarith [hcos, hcs1, hcs2, hhalf]
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ - θ₀) / 2)| := by
    have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ^ 2 =
        (2 * |Real.sin ((θ - θ₀) / 2)|) ^ 2 := by
      rw [hnorm_sq, mul_pow, mul_pow, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1
  rw [hnorm_eq]
  have habs_sin : |Real.sin ((θ - θ₀) / 2)| = Real.sin (|θ - θ₀| / 2) := by
    rcases le_or_gt 0 (θ - θ₀) with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
        have := abs_of_nonneg hge; linarith))]
    · rw [abs_of_neg hlt]
      have hneg : -(θ - θ₀) / 2 = -((θ - θ₀) / 2) := by ring
      have hsn : |Real.sin ((θ - θ₀) / 2)| = |Real.sin (-((θ - θ₀) / 2))| := by
        rw [Real.sin_neg, abs_neg]
      rw [hsn, ← hneg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
        have := abs_of_neg hlt; linarith))]
  rw [habs_sin]
  have hj := Real.mul_le_sin (x := |θ - θ₀| / 2) (by positivity) (by linarith)
  linarith

/-- Core non-tangential disk Poisson kernel domination by the real Poisson kernel `P_{1 - ‖w‖}(θ - θ₀)`. -/
lemma diskPoisson_le_realPoisson {θ θ₀ C : ℝ} {w : ℂ}
    (hθ : |θ - θ₀| ≤ π) (hw : ‖w‖ < 1) (hC : 1 ≤ C)
    (hnt : ‖Complex.exp ((θ₀ : ℂ) * Complex.I) - w‖ ≤ C * (1 - ‖w‖)) :
    (2 * π)⁻¹ * ((1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2) ≤
      (π ^ 2 * (C + 1) ^ 2 / 2) * poissonKernelReal (1 - ‖w‖) (θ - θ₀) := by
  set y : ℝ := 1 - ‖w‖
  have hy : 0 < y := sub_pos.mpr hw
  have h1 : y ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
    have htri := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) w
    rw [Complex.norm_exp_ofReal_mul_I] at htri
    exact htri
  have h2 : (2 / π) * |θ - θ₀| ≤ (C + 1) * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
    calc (2 / π) * |θ - θ₀|
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ :=
          chord_ge_two_div_pi_mul_abs hθ
      _ = ‖(Complex.exp ((θ : ℂ) * Complex.I) - w) - (Complex.exp ((θ₀ : ℂ) * Complex.I) - w)‖ := by
          congr 1; ring
      _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ + ‖Complex.exp ((θ₀ : ℂ) * Complex.I) - w‖ :=
          norm_sub_le _ _
      _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ + C * y := by linarith
      _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ + C * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
          nlinarith
      _ = (C + 1) * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by ring
  have hsq1 : y ^ 2 ≤ (C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
    have hle : y ≤ (C + 1) * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by nlinarith
    have := pow_le_pow_left₀ hy.le hle 2
    rwa [mul_pow] at this
  have hsq2 : (2 / π) ^ 2 * (θ - θ₀) ^ 2 ≤ (C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [mul_pow, sq_abs, mul_pow] at this
  have hpi2 : (4 / π ^ 2) ≤ 1 := by
    have hpi : 2 ≤ π := Real.two_le_pi
    rw [div_le_one (by positivity)]
    nlinarith
  have hden_ge : (2 / π ^ 2) * ((θ - θ₀) ^ 2 + y ^ 2) ≤
      (C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
    have h4 : (4 / π ^ 2) * (θ - θ₀) ^ 2 ≤ (C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
      have : (2 / π) ^ 2 = 4 / π ^ 2 := by ring
      rwa [← this]
    have hy4 : (4 / π ^ 2) * y ^ 2 ≤ (C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg y) hpi2).trans hsq1
    have hsplit : (2 / π ^ 2) * ((θ - θ₀) ^ 2 + y ^ 2) =
        ((4 / π ^ 2) * (θ - θ₀) ^ 2 + (4 / π ^ 2) * y ^ 2) / 2 := by ring
    linarith
  have hnum_le : 1 - ‖w‖ ^ 2 ≤ 2 * y := by
    have : 1 - ‖w‖ ^ 2 = (1 + ‖w‖) * y := by dsimp only [y]; ring
    rw [this]; nlinarith [norm_nonneg w]
  have hpos_d1 : 0 < ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
    have : 0 < ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := hy.trans_le h1
    positivity
  have hpos_d2 : 0 < (θ - θ₀) ^ 2 + y ^ 2 := by positivity
  unfold poissonKernelReal
  have hquot : (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≤
      (π ^ 2 * (C + 1) ^ 2) * (y / ((θ - θ₀) ^ 2 + y ^ 2)) := by
    rw [div_le_iff₀ hpos_d1]
    have hstep : (2 / π ^ 2) * ((θ - θ₀) ^ 2 + y ^ 2) * (1 - ‖w‖ ^ 2) ≤
        ((C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2) * (2 * y) :=
      mul_le_mul hden_ge hnum_le (by nlinarith [norm_nonneg w]) (by positivity)
    have hstep2 : (1 - ‖w‖ ^ 2) ≤
        (π ^ 2 * (C + 1) ^ 2 * y / ((θ - θ₀) ^ 2 + y ^ 2)) * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
      have hdiv_pos : 0 < (2 / π ^ 2) * ((θ - θ₀) ^ 2 + y ^ 2) := by positivity
      rw [← mul_le_mul_iff_right₀ hdiv_pos]
      have hrhs : (2 / π ^ 2) * ((θ - θ₀) ^ 2 + y ^ 2) *
          ((π ^ 2 * (C + 1) ^ 2 * y / ((θ - θ₀) ^ 2 + y ^ 2)) *
            ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2) =
          ((C + 1) ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2) * (2 * y) := by
        field_simp [Real.pi_pos.ne', hpos_d2.ne']
      rw [hrhs]
      exact hstep
    calc 1 - ‖w‖ ^ 2
        ≤ (π ^ 2 * (C + 1) ^ 2 * y / ((θ - θ₀) ^ 2 + y ^ 2)) *
            ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := hstep2
      _ = π ^ 2 * (C + 1) ^ 2 * (y / ((θ - θ₀) ^ 2 + y ^ 2)) *
            ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by ring
  calc (2 * π)⁻¹ * ((1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2)
      ≤ (2 * π)⁻¹ * (π ^ 2 * (C + 1) ^ 2 * (y / ((θ - θ₀) ^ 2 + y ^ 2))) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = π ^ 2 * (C + 1) ^ 2 / 2 * (π⁻¹ * (y / ((θ - θ₀) ^ 2 + y ^ 2))) := by
        field_simp [Real.pi_pos.ne']

/-- **Non-Tangential Disk Fatou Theorem**:
For any measurable bounded function `f : ℝ → ℂ` (`∀ θ, ‖f θ‖ ≤ 1`), for Lebesgue-a.e.
`θ₀ ∈ Ioo (0 : ℝ) (2 * π)` and EVERY non-tangential approach `w j → exp (θ₀ I)`
(`‖w j‖ < 1`, `‖exp (θ₀ I) - w j‖ ≤ C * (1 - ‖w j‖)`, `1 - ‖w j‖ → 0⁺`),
`diskPoissonIntegral f (w j) → f θ₀`. -/
theorem diskPoisson_nontangential_tendsto_ae {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_bd : ∀ θ : ℝ, ‖f θ‖ ≤ 1) :
    ∀ᵐ (θ₀ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) (2 * π))),
      ∀ {ι : Type*} {l : Filter ι} (w : ι → ℂ) (C : ℝ), 1 ≤ C →
        (∀ᶠ j in l, ‖w j‖ < 1 ∧ ‖Complex.exp ((θ₀ : ℂ) * Complex.I) - w j‖ ≤ C * (1 - ‖w j‖)) →
        Tendsto (fun j => 1 - ‖w j‖) l (𝓝[>] 0) →
        Tendsto (fun j => diskPoissonIntegral f (w j)) l (𝓝 (f θ₀)) := by
  have hloc' : LocallyIntegrable f (volume : Measure ℝ) := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_closedBall]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall hf_bd)
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure ℝ)) hloc' 1
  filter_upwards [ae_restrict_of_ae hleb, ae_restrict_mem measurableSet_Ioo] with θ₀ hθ₀_leb hθ₀_mem
  intro ι l w C hC hnt hy_tend
  -- Define finite error measure `μ_err` supported on `Ioc 0 (2 * π)` with density `‖f θ - f θ₀‖`
  let μ_err : Measure ℝ :=
    (volume.restrict (Ioc (0 : ℝ) (2 * π))).withDensity (fun θ => ENNReal.ofReal ‖f θ - f θ₀‖)
  have hμ_fin : IsFiniteMeasure μ_err := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal ‖f θ - f θ₀‖ ≤
        ∫⁻ _ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal 2 :=
      setLIntegral_mono' measurableSet_Ioc fun θ _ =>
        ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith [hf_bd θ, hf_bd θ₀]))
    refine hle.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Show `μ_err (closedBall θ₀ r) / volume (closedBall θ₀ r) → 0` as `r ↓ 0`
  have hδ0 : 0 < min θ₀ (2 * π - θ₀) := lt_min hθ₀_mem.1 (sub_pos.mpr hθ₀_mem.2)
  have hdiff0 : Tendsto (fun r : ℝ => μ_err (Metric.closedBall θ₀ r) / volume (Metric.closedBall θ₀ r))
      (𝓝[>] 0) (𝓝 0) := by
    have havg : Tendsto (fun r : ℝ => ⨍ θ in Metric.closedBall θ₀ r, ‖f θ - f θ₀‖ ∂volume)
        (𝓝[>] 0) (𝓝 0) :=
      hθ₀_leb (fun _ => θ₀) id tendsto_id
        (Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) => by
          rw [one_mul]; exact Metric.mem_closedBall_self hr.le)
    have havg_enn : Tendsto (fun r : ℝ => ENNReal.ofReal (⨍ θ in Metric.closedBall θ₀ r, ‖f θ - f θ₀‖ ∂volume))
        (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal havg
    refine havg_enn.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
    have hsub : Metric.closedBall θ₀ r ⊆ Ioc (0 : ℝ) (2 * π) := by
      intro θ hθ
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hθ
      have hr1 : r < θ₀ := lt_of_lt_of_le hr.2 (min_le_left _ _)
      have hr2 : r < 2 * π - θ₀ := lt_of_lt_of_le hr.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    rw [setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by linarith [hr.1])]
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall θ₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_closedBall]; exact ENNReal.ofReal_lt_top⟩
    have hint_ball : IntegrableOn (fun θ => ‖f θ - f θ₀‖) (Metric.closedBall θ₀ r) volume := by
      refine Integrable.of_bound (by exact (hf_meas.sub measurable_const).norm.aestronglyMeasurable) 2
        (Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hf_bd θ, hf_bd θ₀]))
    have hl_ball : μ_err (Metric.closedBall θ₀ r) =
        ENNReal.ofReal (∫ θ in Metric.closedBall θ₀ r, ‖f θ - f θ₀‖) := by
      rw [withDensity_apply _ measurableSet_closedBall, Measure.restrict_restrict_of_subset hsub,
        ofReal_integral_eq_lintegral_ofReal hint_ball (Eventually.of_forall fun _ => norm_nonneg _)]
    rw [hl_ball,
      ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [hr.1])),
      ENNReal.ofReal_inv_of_pos (by linarith [hr.1]), div_eq_mul_inv, mul_comm]
  have hpois0 := poisson_tendsto_of_closedBall_tendsto μ_err θ₀ (by simp) hdiff0
  simp only [ENNReal.toReal_zero] at hpois0
  -- Choose `δ := min (min θ₀ (2 * π - θ₀) / 2) (π / 2)` so `[θ₀ - δ, θ₀ + δ] ⊆ Ioo 0 (2 * π)` and `δ ≤ π / 2`
  let δ : ℝ := min (min θ₀ (2 * π - θ₀) / 2) (π / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0) (half_pos Real.pi_pos)
  have hδ_le_pi : δ ≤ π := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  -- Chord lower bound outside `|θ - θ₀| < δ` for `θ ∈ Ioc 0 (2 * π)`
  let cδ : ℝ := (2 / π) * δ
  have hcδ_pos : 0 < cδ := by positivity
  have hchord_tail : ∀ θ ∈ Ioc (0 : ℝ) (2 * π), δ ≤ |θ - θ₀| →
      cδ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ := by
    intro θ hθ hfar
    by_cases hle : |θ - θ₀| ≤ π
    · exact (mul_le_mul_of_nonneg_left hfar (by positivity)).trans (chord_ge_two_div_pi_mul_abs hle)
    · -- Wrap around `2 * π`: `|θ - θ₀| > π`, so `2 * π - |θ - θ₀| < π` and `≥ δ`!
      push Not at hle
      have hwrap_pos : δ ≤ 2 * π - |θ - θ₀| := by
        have hδ1 : δ ≤ θ₀ / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have hδ2 : δ ≤ (2 * π - θ₀) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        rcases le_or_gt θ₀ θ with h1 | h2
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [hθ.2]
        · rw [abs_of_neg (sub_neg.mpr h2)]
          linarith [hθ.1]
      rcases le_or_gt θ₀ θ with h1 | h2
      · have hθ_shift : Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp (((θ - 2 * π : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.exp_two_pi_mul_I, div_one]
        rw [hθ_shift]
        have habs : |(θ - 2 * π) - θ₀| = 2 * π - |θ - θ₀| := by
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (by linarith [hθ.2, hθ₀_mem.1])]
          ring
        have hle_pi : |(θ - 2 * π) - θ₀| ≤ π := by rw [habs]; linarith
        exact (mul_le_mul_of_nonneg_left (by rwa [habs]) (by positivity)).trans
          (chord_ge_two_div_pi_mul_abs hle_pi)
      · have hθ_shift : Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
        rw [hθ_shift]
        have habs : |(θ + 2 * π) - θ₀| = 2 * π - |θ - θ₀| := by
          rw [abs_of_neg (sub_neg.mpr h2), abs_of_nonneg (by linarith [hθ.1, hθ₀_mem.2])]
          ring
        have hle_pi : |(θ + 2 * π) - θ₀| ≤ π := by rw [habs]; linarith
        exact (mul_le_mul_of_nonneg_left (by rwa [habs]) (by positivity)).trans
          (chord_ge_two_div_pi_mul_abs hle_pi)
  -- Now prove `‖diskPoissonIntegral f (w j) - f θ₀‖ → 0` via squeeze!
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K_core : ℝ := π ^ 2 * (C + 1) ^ 2 / 2
  let bound : ι → ℝ := fun j =>
    K_core * (∫ t : ℝ, poissonKernelReal (1 - ‖w j‖) (t - θ₀) ∂μ_err) +
    (16 / cδ ^ 2) * (1 - ‖w j‖)
  have hbound_tend : Tendsto bound l (𝓝 0) := by
    have h1 : Tendsto (fun j => K_core * ∫ t : ℝ, poissonKernelReal (1 - ‖w j‖) (t - θ₀) ∂μ_err) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K_core)).mul (hpois0.comp hy_tend)
    have h2 : Tendsto (fun j => (16 / cδ ^ 2) * (1 - ‖w j‖)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 16 / cδ ^ 2)).mul (tendsto_nhds_of_tendsto_nhdsWithin hy_tend)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_tend
  have hsmall : ∀ᶠ j in l, C * (1 - ‖w j‖) ≤ cδ / 2 := by
    have ht : Tendsto (fun j => C * (1 - ‖w j‖)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (tendsto_nhds_of_tendsto_nhdsWithin hy_tend)
    exact (tendsto_order.mp ht).2 (cδ / 2) (half_pos hcδ_pos) |>.mono fun _ h => h.le
  filter_upwards [hnt, hsmall] with j ⟨hw_lt, hw_nt⟩ hw_small
  set y : ℝ := 1 - ‖w j‖
  have hy : 0 < y := sub_pos.mpr hw_lt
  have hw_ball : w j ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hw_lt
  -- Rewrite `diskPoissonIntegral f (w j) - f θ₀` as single integral of `P(w j, θ) * (f θ - f θ₀)`
  have hker_pos : ∀ θ : ℝ, 0 < ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ := fun θ => by
    have htri := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) (w j)
    rw [Complex.norm_exp_ofReal_mul_I] at htri
    linarith
  let P_w : ℝ → ℝ := fun θ => (1 - ‖w j‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2
  have hP_nn : ∀ θ : ℝ, 0 ≤ P_w θ := fun θ => div_nonneg (by nlinarith [norm_nonneg (w j)]) (sq_nonneg _)
  have hP_cont : Continuous P_w := by
    unfold P_w
    have hne : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2 ≠ 0 := fun θ =>
      pow_ne_zero 2 (hker_pos θ).ne'
    fun_prop (disch := assumption)
  have hP_le : ∀ θ : ℝ, P_w θ ≤ 2 / y := fun θ => by
    unfold P_w
    have hlow : y ^ 2 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2 := by
      have htri := norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) (w j)
      rw [Complex.norm_exp_ofReal_mul_I] at htri
      exact pow_le_pow_left₀ hy.le htri 2
    calc (1 - ‖w j‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2
        ≤ (2 * y) / y ^ 2 := by
          refine div_le_div₀ (by positivity) (by
            have : 1 - ‖w j‖ ^ 2 = (1 + ‖w j‖) * y := by dsimp only [y]; ring
            rw [this]; nlinarith [norm_nonneg (w j)]) (by positivity) hlow
      _ = 2 / y := by field_simp [hy.ne']
  have hint_P : IntegrableOn (fun θ => (P_w θ : ℂ)) (Ioc (0 : ℝ) (2 * π)) volume :=
    Integrable.of_bound (Complex.continuous_ofReal.comp hP_cont).aestronglyMeasurable (2 / y)
      (Eventually.of_forall fun θ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_nn θ)]; exact hP_le θ)
  have hint_Pf : IntegrableOn (fun θ => (P_w θ : ℂ) * f θ) (Ioc (0 : ℝ) (2 * π)) volume :=
    Integrable.of_bound
      ((Complex.continuous_ofReal.comp hP_cont).aestronglyMeasurable.mul hf_meas.aestronglyMeasurable)
      (2 / y) (Eventually.of_forall fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_nn θ)]
        exact (mul_le_mul_of_nonneg_left (hf_bd θ) (hP_nn θ)).trans (by linarith [hP_le θ]))
  have hdiff_eq : diskPoissonIntegral f (w j) - f θ₀ =
      ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * (f θ - f θ₀) := by
    have h1 := diskPoissonIntegral_const_one hw_ball
    have hsub : diskPoissonIntegral f (w j) - diskPoissonIntegral (fun _ => 1) (w j) * f θ₀ =
        ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * (f θ - f θ₀) := by
      unfold diskPoissonIntegral
      change ((2 * π)⁻¹ : ℝ) • (∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * f θ) -
          (((2 * π)⁻¹ : ℝ) • (∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * 1)) * f θ₀ = _
      simp only [mul_one]
      rw [smul_mul_assoc, ← smul_sub, ← integral_mul_const,
        ← integral_sub hint_Pf (hint_P.mul_const (f θ₀))]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => by ring
    rwa [h1, one_mul] at hsub
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm_le : (2 * π)⁻¹ * ‖∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * (f θ - f θ₀)‖ ≤
      ∫ θ in Ioc (0 : ℝ) (2 * π), (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ := by
    calc (2 * π)⁻¹ * ‖∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * (f θ - f θ₀)‖
        ≤ (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), ‖(P_w θ : ℂ) * (f θ - f θ₀)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ θ in Ioc (0 : ℝ) (2 * π), (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_nn θ), mul_assoc]
  -- Pointwise bound on `Ioc 0 (2 * π)`: core `|θ - θ₀| < δ` vs tail `δ ≤ |θ - θ₀|`
  have hpt_bd : ∀ θ ∈ Ioc (0 : ℝ) (2 * π),
      (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ ≤
        K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖ + (8 / (π * cδ ^ 2)) * y := by
    intro θ hθ
    by_cases hnear : |θ - θ₀| < δ
    · have hdom := diskPoisson_le_realPoisson (hnear.le.trans hδ_le_pi) hw_lt hC hw_nt
      have h1 : (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ ≤ K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖ :=
        mul_le_mul_of_nonneg_right hdom (norm_nonneg _)
      linarith [show (0 : ℝ) ≤ (8 / (π * cδ ^ 2)) * y by positivity]
    · push Not at hnear
      have hch := hchord_tail θ hθ hnear
      have hdist_ge : cδ / 2 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ := by
        have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ≤
            ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ + ‖Complex.exp ((θ₀ : ℂ) * Complex.I) - w j‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (Complex.exp ((θ : ℂ) * Complex.I) - w j)
              (Complex.exp ((θ₀ : ℂ) * Complex.I) - w j)
        linarith
      have hP_tail : P_w θ ≤ 8 * y / cδ ^ 2 := by
        unfold P_w
        have hsq : (cδ / 2) ^ 2 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist_ge 2
        have hnum : 1 - ‖w j‖ ^ 2 ≤ 2 * y := by
          have : 1 - ‖w j‖ ^ 2 = (1 + ‖w j‖) * y := by dsimp only [y]; ring
          rw [this]; nlinarith [norm_nonneg (w j)]
        calc (1 - ‖w j‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w j‖ ^ 2
            ≤ (2 * y) / (cδ / 2) ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hsq
          _ = 8 * y / cδ ^ 2 := by ring
      have hf_diff : ‖f θ - f θ₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf_bd θ, hf_bd θ₀])
      have h2 : (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ ≤ (8 / (π * cδ ^ 2)) * y := by
        calc (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖
            ≤ (2 * π)⁻¹ * (8 * y / cδ ^ 2) * 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hP_tail (by positivity)) hf_diff
                (norm_nonneg _) (by positivity)
          _ = (8 / (π * cδ ^ 2)) * y := by field_simp [Real.pi_pos.ne', hcδ_pos.ne']
      have hnn : 0 ≤ K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖ :=
        mul_nonneg (mul_nonneg (by positivity) (poissonKernelReal_nonneg hy _)) (norm_nonneg _)
      linarith
  have hint_lhs : IntegrableOn (fun θ => (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖) (Ioc (0 : ℝ) (2 * π)) volume := by
    refine Integrable.of_bound
      ((continuous_const.mul hP_cont).aestronglyMeasurable.mul
        (hf_meas.sub measurable_const).norm.aestronglyMeasurable)
      ((2 * π)⁻¹ * (2 / y) * 2) (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hP_nn θ])]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hP_le θ) (by positivity))
      ((norm_sub_le _ _).trans (by linarith [hf_bd θ, hf_bd θ₀])) (norm_nonneg _) (by positivity)
  have hP_real_cont : Continuous (fun θ : ℝ => poissonKernelReal y (θ - θ₀)) := by
    unfold poissonKernelReal
    have hne : ∀ θ : ℝ, (θ - θ₀) ^ 2 + y ^ 2 ≠ 0 := fun θ => by positivity
    fun_prop (disch := assumption)
  have hint_rhs1 : IntegrableOn (fun θ => K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖)
      (Ioc (0 : ℝ) (2 * π)) volume := by
    refine Integrable.of_bound
      ((continuous_const.mul hP_real_cont).aestronglyMeasurable.mul
        (hf_meas.sub measurable_const).norm.aestronglyMeasurable)
      (K_core * (π * y)⁻¹ * 2) (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [poissonKernelReal_nonneg hy (θ - θ₀)])]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (poissonKernelReal_le_inv_pi_y hy _) (by positivity))
      ((norm_sub_le _ _).trans (by linarith [hf_bd θ, hf_bd θ₀])) (norm_nonneg _) (by positivity)
  have hint_rhs2 : IntegrableOn (fun _ : ℝ => (8 / (π * cδ ^ 2)) * y) (Ioc (0 : ℝ) (2 * π)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hwd : ∫ θ in Ioc (0 : ℝ) (2 * π), poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖ =
      ∫ t : ℝ, poissonKernelReal y (t - θ₀) ∂μ_err := by
    symm
    have hm : Measurable (fun θ : ℝ => ENNReal.ofReal ‖f θ - f θ₀‖) := by fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm]
  calc (2 * π)⁻¹ * ‖∫ θ in Ioc (0 : ℝ) (2 * π), (P_w θ : ℂ) * (f θ - f θ₀)‖
      ≤ ∫ θ in Ioc (0 : ℝ) (2 * π), (2 * π)⁻¹ * P_w θ * ‖f θ - f θ₀‖ := hnorm_le
    _ ≤ ∫ θ in Ioc (0 : ℝ) (2 * π),
          (K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖ + (8 / (π * cδ ^ 2)) * y) :=
        setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2) measurableSet_Ioc hpt_bd
    _ = (∫ θ in Ioc (0 : ℝ) (2 * π), K_core * poissonKernelReal y (θ - θ₀) * ‖f θ - f θ₀‖) +
        (∫ _ in Ioc (0 : ℝ) (2 * π), (8 / (π * cδ ^ 2)) * y) :=
        integral_add hint_rhs1 hint_rhs2
    _ = K_core * (∫ t : ℝ, poissonKernelReal y (t - θ₀) ∂μ_err) + (16 / cδ ^ 2) * y := by
        congr 1
        · rw [← hwd, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => by ring
        · rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (by positivity)]
          field_simp [Real.pi_pos.ne', hcδ_pos.ne']
          norm_num

end DiskNonTangentialFatou

section HardyDiskAndJensen

/-- Orthogonality of Fourier characters `θ ↦ exp (n θ I)` on `Ioc 0 (2 * π)`. -/
lemma integral_fourier_orthog (m n : ℕ) :
    ∫ θ in Ioc (0 : ℝ) (2 * π),
      star (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if m = n then (2 * π : ℂ) else 0 := by
  have hconj : ∀ (k : ℕ) (θ : ℝ),
      star (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := fun k θ => by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hprod : ∀ θ : ℝ,
      star (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ => by
    rw [hconj, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hprod]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, ite_true]
    rw [setIntegral_const, Complex.real_smul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
    push_cast; rfl
  · simp only [hmn, ite_false]
    set k : ℤ := (n : ℤ) - (m : ℤ)
    have hk_ne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn))) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) / ((k : ℂ) * Complex.I)
    have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt F (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
      have hd1 : HasDerivAt (fun x : ℝ => ((k : ℂ) * Complex.I) * (x : ℂ))
          ((k : ℂ) * Complex.I * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul ((k : ℂ) * Complex.I)
      have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (x : ℂ)))
          (Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) * ((k : ℂ) * Complex.I)) θ := by
        simpa [mul_one] using hd1.cexp
      have hd3 := hd2.div_const ((k : ℂ) * Complex.I)
      have hfun : F = fun x : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (x : ℂ)) / ((k : ℂ) * Complex.I) := by
        ext x; dsimp only [F]; congr 2; ring
      have hval : Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) * ((k : ℂ) * Complex.I) /
          ((k : ℂ) * Complex.I) = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hk_ne]; congr 1; ring
      rw [hfun, ← hval]
      exact hd3
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * π) :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp only [F]
    have h2pi : Complex.exp ((k : ℂ) * ((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      have heq : (k : ℂ) * ((2 * π : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * ↑π * Complex.I) := by
        push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi]
    simp

/-- **Hardy `H^∞(𝔻)` Boundary Function and Poisson Representation**:
Every bounded holomorphic function `H : ℂ → ℂ` on `ball (0 : ℂ) 1` (`∀ w ∈ ball 0 1, ‖H w‖ ≤ 1`)
admits a measurable boundary function `H_inf : ℝ → ℂ` with `∀ θ, ‖H_inf θ‖ ≤ 1` such that
`H w = diskPoissonIntegral H_inf w` for every `w ∈ ball 0 1`. -/
theorem bounded_holomorphic_disk_poisson_repr {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hH_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖H w‖ ≤ 1) :
    ∃ H_inf : ℝ → ℂ, Measurable H_inf ∧ (∀ θ : ℝ, ‖H_inf θ‖ ≤ 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, H w = diskPoissonIntegral H_inf w := by
  let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hμT_fin : IsFiniteMeasure μT :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμT_univ : (μT Set.univ).toReal = 2 * π := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  -- 1. Extract universal Taylor coefficients `a n` on `ball 0 1`
  let R0 : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hR0_pos : (0 : ℝ≥0) < R0 := by show (0 : ℝ) < 1 / 2; norm_num
  let p0 : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries H 0 R0
  let a : ℕ → ℂ := fun n => p0 n (fun _ => 1)
  have hpower : ∀ (R : ℝ≥0), 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall H p0 0 R := by
    intro R hR_pos hR_lt
    have hsub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_lt hR_lt
    have hpR : HasFPowerSeriesOnBall H (cauchyPowerSeries H 0 R) 0 R :=
      (hH_diff.mono hsub).hasFPowerSeriesOnBall hR_pos
    have hsub0 : Metric.closedBall (0 : ℂ) (R0 : ℝ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_lt (by show (1 / 2 : ℝ) < 1; norm_num)
    have hp0 : HasFPowerSeriesOnBall H p0 0 R0 :=
      (hH_diff.mono hsub0).hasFPowerSeriesOnBall hR0_pos
    have heq_p : cauchyPowerSeries H 0 R = p0 :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp0.hasFPowerSeriesAt
    rwa [heq_p] at hpR
  have hterm_eq : ∀ (n : ℕ) (w : ℂ), p0 n (fun _ => w) = a n * w ^ n := fun n w => by
    have h1 : (fun _ : Fin n => w) = (fun _ : Fin n => w • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, a]
  have hhasSum_H : ∀ (w : ℂ), ‖w‖ < 1 → HasSum (fun n : ℕ => a n * w ^ n) (H w) := by
    intro w hw
    let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    have hR_pos : 0 < R := by show (0 : ℝ) < (‖w‖ + 1) / 2; linarith [norm_nonneg w]
    have hR_lt : (R : ℝ) < 1 := by show (‖w‖ + 1) / 2 < 1; linarith
    have hpR := hpower R hR_pos hR_lt
    have hw_eb : w ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff (norm_nonneg w)]
      show ‖w‖ < (‖w‖ + 1) / 2; linarith
    have hs := hpR.hasSum_sub hw_eb
    simp only [sub_zero, hterm_eq] at hs
    exact hs
  have hsumm_norm : ∀ (r : ℝ), 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
    intro r hr0 hr1
    let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
    have hR_pos : 0 < R := by show (0 : ℝ) < (r + 1) / 2; linarith
    have hR_lt : (R : ℝ) < 1 := by show (r + 1) / 2 < 1; linarith
    have hpR := hpower R hR_pos hR_lt
    let rNN : ℝ≥0 := ⟨r, hr0⟩
    have hr_nn : rNN < R := by show r < (r + 1) / 2; linarith
    have hr_rad : (rNN : ℝ≥0∞) < p0.radius :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr_nn) hpR.r_le
    have hsm := p0.summable_norm_mul_pow hr_rad
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsm
    have ha_le : ‖a n‖ ≤ ‖p0 n‖ := by
      dsimp only [a]
      calc ‖p0 n (fun _ => 1)‖ ≤ ‖p0 n‖ * ∏ _ : Fin n, ‖(1 : ℂ)‖ := (p0 n).le_opNorm _
        _ = ‖p0 n‖ := by simp
    exact mul_le_mul_of_nonneg_right ha_le (pow_nonneg hr0 n)
  -- 2. Orthonormal basis elements `e_Lp n` in `Lp ℂ 2 μT` and Bessel's inequality `∑ ‖a n‖^2 ≤ 1`
  let eFun : ℕ → ℝ → ℂ := fun n θ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  have he_norm : ∀ (n : ℕ) (θ : ℝ), ‖eFun n θ‖ = 1 := fun n θ => by
    dsimp only [eFun]
    rw [show (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have he_memLp : ∀ n : ℕ, MemLp (eFun n) 2 μT := fun n =>
    MemLp.of_bound (by unfold eFun; fun_prop : Continuous (eFun n)).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => (he_norm n θ).le)
  let eLp : ℕ → Lp ℂ 2 μT := fun n => (he_memLp n).toLp (eFun n)
  have heLp_inner : ∀ m n : ℕ, ⟪eLp m, eLp n⟫_ℂ = if m = n then (2 * π : ℂ) else 0 := fun m n => by
    rw [L2.inner_def]
    have hae : (fun θ : ℝ => ⟪(eLp m : ℝ → ℂ) θ, (eLp n : ℝ → ℂ) θ⟫_ℂ) =ᵐ[μT]
        fun θ : ℝ => star (eFun m θ) * eFun n θ := by
      filter_upwards [(he_memLp m).coeFn_toLp, (he_memLp n).coeFn_toLp] with θ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm, Complex.star_def]
    rw [integral_congr_ae hae]
    exact integral_fourier_orthog m n
  -- For any `r ∈ (0, 1)`, define `H_r_Lp ∈ Lp ℂ 2 μT` and show `H_r_Lp = ∑' n, (a n * r^n) • eLp n`
  let hFun : ℝ → ℝ → ℂ := fun r θ => H ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hh_memLp : ∀ r : ℝ, 0 ≤ r → r < 1 → MemLp (hFun r) 2 μT := fun r hr0 hr1 => by
    have hcont : Continuous (hFun r) := by
      refine ContinuousOn.comp_continuous hH_diff.continuousOn (by fun_prop) fun θ => ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    refine MemLp.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun θ => ?_)
    refine hH_bd _ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hnorm_eLp : ∀ n : ℕ, ‖eLp n‖ = Real.sqrt (2 * π) := fun n => by
    have hsq : ‖eLp n‖ ^ 2 = 2 * π := by
      have h := heLp_inner n n
      simp only [ite_true] at h
      have h1 : (⟪eLp n, eLp n⟫_ℂ).re = ‖eLp n‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← h1, h]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hsq, Real.sq_sqrt (by positivity)])
  have hHr_eq_tsum : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1),
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (a n * (r : ℂ) ^ n) • eLp n)
        atTop (𝓝 ((hh_memLp r hr0 hr1).toLp (hFun r))) := by
    intro r hr0 hr1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsm := hsumm_norm r hr0 hr1
    have htail : Tendsto (fun N : ℕ => Real.sqrt (2 * π) * ∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N)) atTop (𝓝 0) :=
        tendsto_sum_nat_add (f := fun n => ‖a n‖ * r ^ n)
      simpa using (tendsto_const_nhds (x := Real.sqrt (2 * π))).mul h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    -- Pointwise norm bound on `Ioc 0 (2 * π)` gives `L^2` norm bound `≤ √(2π) * tail`
    set SN : Lp ℂ 2 μT := ∑ n ∈ Finset.range N, (a n * (r : ℂ) ^ n) • eLp n
    have hae_SN : (SN : ℝ → ℂ) =ᵐ[μT]
        fun θ => ∑ n ∈ Finset.range N, a n * (r : ℂ) ^ n * eFun n θ := by
      clear htail
      induction N with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℂ 2 μT] with θ hθ
        simpa [SN] using hθ
      | succ k ih =>
        have hstep : ∑ n ∈ Finset.range (k + 1), (a n * (r : ℂ) ^ n) • eLp n =
            (∑ n ∈ Finset.range k, (a n * (r : ℂ) ^ n) • eLp n) +
            (a k * (r : ℂ) ^ k) • eLp k := Finset.sum_range_succ _ _
        dsimp only [SN]
        rw [hstep]
        filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range k, (a n * (r : ℂ) ^ n) • eLp n)
            ((a k * (r : ℂ) ^ k) • eLp k),
          ih, Lp.coeFn_smul (a k * (r : ℂ) ^ k) (eLp k),
          (he_memLp k).coeFn_toLp] with θ hadd hik hsmul hek
        rw [hadd, Pi.add_apply, hik, hsmul, Pi.smul_apply, hek, smul_eq_mul, Finset.sum_range_succ]
    have hpt_diff : ∀ᵐ θ ∂μT,
        ‖(SN : ℝ → ℂ) θ - ((hh_memLp r hr0 hr1).toLp (hFun r) : ℝ → ℂ) θ‖ ≤
          ∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N) := by
      filter_upwards [hae_SN, (hh_memLp r hr0 hr1).coeFn_toLp] with θ hSN hHr
      rw [hSN, hHr, norm_sub_rev]
      have hw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
      have hhs := hhasSum_H _ hw
      have hterm : ∀ n : ℕ, a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
          a n * (r : ℂ) ^ n * eFun n θ := fun n => by
        dsimp only [eFun]
        rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
        congr 1; congr 1; ring
      simp_rw [hterm] at hhs
      have hdiff_hs : HasSum (fun n : ℕ => a (n + N) * (r : ℂ) ^ (n + N) * eFun (n + N) θ)
          (hFun r θ - ∑ n ∈ Finset.range N, a n * (r : ℂ) ^ n * eFun n θ) := by
        have h1 := (hasSum_nat_add_iff' N).mpr hhs
        exact h1
      rw [← hdiff_hs.tsum_eq]
      have hsm_sh : Summable (fun n : ℕ => ‖a (n + N)‖ * r ^ (n + N)) :=
        (summable_nat_add_iff N).mpr hsm
      calc ‖∑' n : ℕ, a (n + N) * (r : ℂ) ^ (n + N) * eFun (n + N) θ‖
          ≤ ∑' n : ℕ, ‖a (n + N) * (r : ℂ) ^ (n + N) * eFun (n + N) θ‖ :=
            norm_tsum_le_tsum_norm (hsm_sh.congr fun n => by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hr0, he_norm, mul_one])
        _ = ∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N) := by
            congr 1; ext n
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hr0, he_norm, mul_one]
    -- Convert pointwise `ae` bound `≤ M` to `L^2` norm bound `≤ √(2π) * M`
    set M : ℝ := ∑' n : ℕ, ‖a (n + N)‖ * r ^ (n + N)
    have hM_nn : 0 ≤ M := tsum_nonneg fun n => by positivity
    have hL2_sq : ‖SN - (hh_memLp r hr0 hr1).toLp (hFun r)‖ ^ 2 ≤ (Real.sqrt (2 * π) * M) ^ 2 := by
      have h1 : ‖SN - (hh_memLp r hr0 hr1).toLp (hFun r)‖ ^ 2 =
          ∫ θ, ‖((SN - (hh_memLp r hr0 hr1).toLp (hFun r) : Lp ℂ 2 μT) : ℝ → ℂ) θ‖ ^ 2 ∂μT := by
        have h := L2.inner_def (𝕜 := ℂ) (SN - (hh_memLp r hr0 hr1).toLp (hFun r))
          (SN - (hh_memLp r hr0 hr1).toLp (hFun r))
        have hre : (⟪SN - (hh_memLp r hr0 hr1).toLp (hFun r),
            SN - (hh_memLp r hr0 hr1).toLp (hFun r)⟫_ℂ).re =
            ‖SN - (hh_memLp r hr0 hr1).toLp (hFun r)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        rw [← hre, h]
        have hre_int := Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜 := ℂ) (SN - (hh_memLp r hr0 hr1).toLp (hFun r))
            (SN - (hh_memLp r hr0 hr1).toLp (hFun r)))
        simp only [Complex.reCLM_apply] at hre_int
        rw [← hre_int]
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        dsimp only
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h1]
      have hae_sq : ∀ᵐ θ ∂μT,
          ‖((SN - (hh_memLp r hr0 hr1).toLp (hFun r) : Lp ℂ 2 μT) : ℝ → ℂ) θ‖ ^ 2 ≤ M ^ 2 := by
        filter_upwards [Lp.coeFn_sub SN ((hh_memLp r hr0 hr1).toLp (hFun r)), hpt_diff] with θ hsub hd
        rw [hsub, Pi.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) hd 2
      calc ∫ θ, ‖((SN - (hh_memLp r hr0 hr1).toLp (hFun r) : Lp ℂ 2 μT) : ℝ → ℂ) θ‖ ^ 2 ∂μT
          ≤ ∫ _, M ^ 2 ∂μT :=
            integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num)) (integrable_const _) hae_sq
        _ = (2 * π) * M ^ 2 := by
            rw [integral_const, smul_eq_mul, measureReal_def, hμT_univ]
        _ = (Real.sqrt (2 * π) * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hL2_sq
  -- Exact Pythagoras formula for finite Fourier combinations in `Lp ℂ 2 μT`
  have hpyth : ∀ (S : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ n ∈ S, c n • eLp n‖ ^ 2 = (2 * π) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    intro S c
    have hre : ‖∑ n ∈ S, c n • eLp n‖ ^ 2 = (⟪∑ n ∈ S, c n • eLp n, ∑ n ∈ S, c n • eLp n⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hre, sum_inner]
    have hterm : ∀ m ∈ S, ⟪c m • eLp m, ∑ n ∈ S, c n • eLp n⟫_ℂ = (((2 * π) * ‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [inner_sum]
      have hinner : ∀ n ∈ S, ⟪c m • eLp m, c n • eLp n⟫_ℂ =
          if m = n then (((2 * π) * ‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ => by
        rw [inner_smul_left, inner_smul_right, heLp_inner m n]
        split_ifs with hmn
        · subst hmn
          have hmul : (starRingEnd ℂ) (c m) * (c m * (2 * ↑π)) =
              (2 * ↑π) * ((starRingEnd ℂ) (c m) * c m) := by ring
          rw [hmul, Complex.conj_mul', Complex.ofReal_mul]
          push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq S m]
      simp only [hm, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]
  -- Deduce `∑ n ∈ range N, ‖a n‖^2 ≤ 1` for every `N`, hence `Summable (fun n => ‖a n‖^2)`!
  have hsum_a_sq_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤ 1 := by
    intro N
    have hfor_r : ∀ r : ℝ, 0 < r → r < 1 →
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) ≤ 1 := by
      intro r hr0 hr1
      have hnorm_Hr : ‖(hh_memLp r hr0.le hr1).toLp (hFun r)‖ ^ 2 ≤ 2 * π := by
        have h1 : ‖(hh_memLp r hr0.le hr1).toLp (hFun r)‖ ^ 2 =
            ∫ θ, ‖((hh_memLp r hr0.le hr1).toLp (hFun r) : ℝ → ℂ) θ‖ ^ 2 ∂μT := by
          have h := L2.inner_def (𝕜 := ℂ) ((hh_memLp r hr0.le hr1).toLp (hFun r))
            ((hh_memLp r hr0.le hr1).toLp (hFun r))
          have hre : (⟪(hh_memLp r hr0.le hr1).toLp (hFun r),
              (hh_memLp r hr0.le hr1).toLp (hFun r)⟫_ℂ).re =
              ‖(hh_memLp r hr0.le hr1).toLp (hFun r)‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
              Complex.ofReal_re]
          rw [← hre, h]
          have hre_int := Complex.reCLM.integral_comp_comm
            (L2.integrable_inner (𝕜 := ℂ) ((hh_memLp r hr0.le hr1).toLp (hFun r))
              ((hh_memLp r hr0.le hr1).toLp (hFun r)))
          simp only [Complex.reCLM_apply] at hre_int
          rw [← hre_int]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          dsimp only
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        rw [h1]
        have hae1 : ∀ᵐ θ ∂μT, ‖((hh_memLp r hr0.le hr1).toLp (hFun r) : ℝ → ℂ) θ‖ ^ 2 ≤ 1 := by
          filter_upwards [(hh_memLp r hr0.le hr1).coeFn_toLp] with θ hθ
          rw [hθ]
          have hle1 : ‖hFun r θ‖ ≤ 1 := hH_bd _ (by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1)
          nlinarith [norm_nonneg (hFun r θ)]
        calc ∫ θ, ‖((hh_memLp r hr0.le hr1).toLp (hFun r) : ℝ → ℂ) θ‖ ^ 2 ∂μT
            ≤ ∫ _, (1 : ℝ) ∂μT :=
              integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num)) (integrable_const _) hae1
          _ = 2 * π := by rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hμT_univ]
      have hlim_norm : Tendsto (fun M : ℕ =>
          (2 * π) * ∑ n ∈ Finset.range M, ‖a n * (r : ℂ) ^ n‖ ^ 2) atTop
          (𝓝 (‖(hh_memLp r hr0.le hr1).toLp (hFun r)‖ ^ 2)) := by
        have ht := ((hHr_eq_tsum r hr0.le hr1).norm).pow 2
        refine ht.congr fun M => hpyth (Finset.range M) (fun n => a n * (r : ℂ) ^ n)
      have hmono : ∀ M ≥ N, (2 * π) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) ≤
          (2 * π) * ∑ n ∈ Finset.range M, ‖a n * (r : ℂ) ^ n‖ ^ 2 := fun M hMN => by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hterm : ∀ n, ‖a n * (r : ℂ) ^ n‖ ^ 2 = ‖a n‖ ^ 2 * r ^ (2 * n) := fun n => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0.le,
            mul_pow, ← pow_mul, mul_comm n 2]
        simp_rw [hterm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) (fun _ _ _ => by positivity)
      have hle_2pi : (2 * π) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) ≤ 2 * π :=
        (ge_of_tendsto hlim_norm (eventually_ge_atTop N |>.mono hmono)).trans hnorm_Hr
      exact le_of_mul_le_mul_left (by simpa using hle_2pi) (by positivity : (0 : ℝ) < 2 * π)
    have htend : Tendsto (fun k : ℕ =>
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * (1 - 1 / ((k : ℝ) + 2)) ^ (2 * n)) atTop
        (𝓝 (∑ n ∈ Finset.range N, ‖a n‖ ^ 2)) := by
      have hcont : Continuous (fun r : ℝ => ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n)) := by fun_prop
      have hr_tend : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have htend0 : Tendsto (fun k : ℕ =>
          ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * (1 - 1 / ((k : ℝ) + 2)) ^ (2 * n)) atTop
          (𝓝 (∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * (1 : ℝ) ^ (2 * n))) :=
        hcont.continuousAt.tendsto.comp hr_tend
      simpa only [one_pow, mul_one] using htend0
    exact le_of_tendsto htend (Eventually.of_forall fun k =>
      hfor_r (1 - 1 / ((k : ℝ) + 2))
        (by have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one this).mpr (by linarith)
            linarith)
        (by have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            linarith))
  have hsumm_a2 : Summable (fun n : ℕ => ‖a n‖ ^ 2) :=
    summable_of_sum_range_le (fun n => sq_nonneg _) hsum_a_sq_le
  -- 3. Construct strong `L^2` limit `H_inf_Lp` of partial sums `S N = ∑ n < N, a n • eLp n`
  let S : ℕ → Lp ℂ 2 μT := fun N => ∑ n ∈ Finset.range N, a n • eLp n
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail := tendsto_sum_nat_add (f := fun n => ‖a n‖ ^ 2)
    have hε' : 0 < ε ^ 2 / (2 * π) := by positivity
    obtain ⟨N0, hN0⟩ := (tendsto_order.mp htail).2 (ε ^ 2 / (2 * π)) hε' |>.exists_forall_of_atTop
    refine ⟨N0, fun m hm n hn => ?_⟩
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    have hdiff : S m - S n = ∑ k ∈ Finset.Ico n m, a k • eLp k := by
      dsimp only [S]
      rw [← Finset.sum_range_add_sum_Ico (fun k => a k • eLp k) hmn, add_sub_cancel_left]
    have hsq : ‖S m - S n‖ ^ 2 < ε ^ 2 := by
      rw [hdiff, hpyth]
      have hle_tail : ∑ k ∈ Finset.Ico n m, ‖a k‖ ^ 2 ≤ ∑' k : ℕ, ‖a (k + N0)‖ ^ 2 := by
        have hsub : ∑ k ∈ Finset.Ico n m, ‖a k‖ ^ 2 ≤ ∑ k ∈ Finset.Ico N0 m, ‖a k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hn)
            (fun _ _ _ => sq_nonneg _)
        have hshift : ∑ k ∈ Finset.Ico N0 m, ‖a k‖ ^ 2 =
            ∑ k ∈ Finset.range (m - N0), ‖a (k + N0)‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => by ring_nf
        rw [hshift] at hsub
        exact hsub.trans (Summable.sum_le_tsum (Finset.range (m - N0)) (fun _ _ => sq_nonneg _)
          ((summable_nat_add_iff N0).mpr hsumm_a2))
      have hlt := hN0 N0 le_rfl
      calc (2 * π) * ∑ k ∈ Finset.Ico n m, ‖a k‖ ^ 2
          ≤ (2 * π) * ∑' k : ℕ, ‖a (k + N0)‖ ^ 2 := mul_le_mul_of_nonneg_left hle_tail (by positivity)
        _ < (2 * π) * (ε ^ 2 / (2 * π)) := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε ^ 2 := by field_simp [Real.pi_pos.ne']
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨H_inf_Lp, hH_inf_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  -- 4. Strong `L^2` convergence `H_{r_k}_Lp → H_inf_Lp` as `r_k = 1 - 1 / (k + 2) ↑ 1`
  let rk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hrk_pos : ∀ k : ℕ, 0 < rk k := fun k => by
    dsimp only [rk]
    have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one h1).mpr (by linarith)
    linarith
  have hrk_lt : ∀ k : ℕ, rk k < 1 := fun k => by
    dsimp only [rk]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hrk_tend : Tendsto rk atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rk] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let Hk_Lp : ℕ → Lp ℂ 2 μT := fun k => (hh_memLp (rk k) (hrk_pos k).le (hrk_lt k)).toLp (hFun (rk k))
  have hHk_tend : Tendsto Hk_Lp atTop (𝓝 H_inf_Lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq : ∀ k : ℕ, ‖Hk_Lp k - H_inf_Lp‖ ^ 2 =
        (2 * π) * ∑' n : ℕ, ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2 := by
      intro k
      have hdiff_lim : Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.range N, (a n * ((rk k : ℂ) ^ n - 1)) • eLp n)
          atTop (𝓝 (Hk_Lp k - H_inf_Lp)) := by
        have h1 := (hHr_eq_tsum (rk k) (hrk_pos k).le (hrk_lt k)).sub hH_inf_lim
        refine h1.congr fun N => ?_
        dsimp only [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by rw [← sub_smul]; congr 1; ring
      have hnorm_lim := (hdiff_lim.norm).pow 2
      have htsum_lim : Tendsto (fun N : ℕ =>
          (2 * π) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2) atTop
          (𝓝 ((2 * π) * ∑' n : ℕ, ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2)) := by
        have hsm : Summable (fun n : ℕ => ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2) := by
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsumm_a2
          have h01 : 0 ≤ (rk k) ^ n ∧ (rk k) ^ n ≤ 1 :=
            ⟨pow_nonneg (hrk_pos k).le n, pow_le_one₀ (hrk_pos k).le (hrk_lt k).le⟩
          have hsq1 : (1 - (rk k) ^ n) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖a n‖]
        exact (hsm.hasSum.tendsto_sum_nat).const_mul (2 * π)
      refine tendsto_nhds_unique (hnorm_lim.congr fun N => ?_) htsum_lim
      rw [hpyth]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, mul_pow]
      congr 1
      have hsub : ((rk k : ℂ) ^ n - 1) = ((((rk k) ^ n - 1 : ℝ) : ℂ)) := by push_cast; rfl
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hsq_tend : Tendsto (fun k : ℕ => ‖Hk_Lp k - H_inf_Lp‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      have htsum0 : Tendsto (fun k : ℕ => ∑' n : ℕ, ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2) atTop (𝓝 0) := by
        have hdom := tendsto_tsum_of_dominated_convergence (f := fun k n => ‖a n‖ ^ 2 * (1 - (rk k) ^ n) ^ 2)
          (g := fun _ => (0 : ℝ)) (bound := fun n => ‖a n‖ ^ 2) hsumm_a2
          (fun n => by
            have h1 : Tendsto (fun k : ℕ => (rk k) ^ n) atTop (𝓝 1) := by
              simpa using hrk_tend.pow n
            simpa only [sub_self, zero_pow two_ne_zero, mul_zero] using
              (tendsto_const_nhds (x := ‖a n‖ ^ 2)).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2))
          (Eventually.of_forall fun k n => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h01 : 0 ≤ (rk k) ^ n ∧ (rk k) ^ n ≤ 1 :=
              ⟨pow_nonneg (hrk_pos k).le n, pow_le_one₀ (hrk_pos k).le (hrk_lt k).le⟩
            have hsq1 : (1 - (rk k) ^ n) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg ‖a n‖])
        simpa using hdom
      simpa using (tendsto_const_nhds (x := 2 * π)).mul htsum0
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (‖Hk_Lp k - H_inf_Lp‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  -- 5. Extract a.e. bound `‖H_inf_Lp θ‖ ≤ 1` via convergence in measure, and build measurable `H_inf`
  have hae_bd : ∀ᵐ θ ∂μT, ‖(H_inf_Lp : ℝ → ℂ) θ‖ ≤ 1 := by
    have hinm : TendstoInMeasure μT (fun k => (Hk_Lp k : ℝ → ℂ)) atTop (H_inf_Lp : ℝ → ℂ) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
      have hnorm0 : Tendsto (fun k => ‖Hk_Lp k - H_inf_Lp‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hHk_tend
      have henn := ENNReal.tendsto_ofReal hnorm0
      rw [ENNReal.ofReal_zero] at henn
      refine henn.congr fun k => ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (Hk_Lp k) H_inf_Lp)
    obtain ⟨φ, -, hφ_ae⟩ := hinm.exists_seq_tendsto_ae
    have hbd_all : ∀ᵐ θ ∂μT, ∀ j : ℕ, ‖(Hk_Lp (φ j) : ℝ → ℂ) θ‖ ≤ 1 := by
      rw [ae_all_iff]
      intro j
      filter_upwards [(hh_memLp (rk (φ j)) (hrk_pos _).le (hrk_lt _)).coeFn_toLp] with θ hθ
      rw [hθ]
      exact hH_bd _ (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hrk_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrk_lt _)
    filter_upwards [hφ_ae, hbd_all] with θ hθ_lim hθ_bd
    exact le_of_tendsto hθ_lim.norm (Eventually.of_forall hθ_bd)
  let H_raw : ℝ → ℂ := (Lp.memLp H_inf_Lp).aestronglyMeasurable.mk (H_inf_Lp : ℝ → ℂ)
  have hH_raw_meas : Measurable H_raw :=
    (Lp.memLp H_inf_Lp).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hH_raw_ae : (H_inf_Lp : ℝ → ℂ) =ᵐ[μT] H_raw :=
    (Lp.memLp H_inf_Lp).aestronglyMeasurable.ae_eq_mk
  let H_inf : ℝ → ℂ := fun θ => if ‖H_raw θ‖ ≤ 1 then H_raw θ else 0
  have hH_inf_meas : Measurable H_inf :=
    Measurable.ite (measurableSet_le hH_raw_meas.norm measurable_const) hH_raw_meas measurable_const
  have hH_inf_bd : ∀ θ : ℝ, ‖H_inf θ‖ ≤ 1 := fun θ => by
    dsimp only [H_inf]; split_ifs with h; exact h; simp
  have hH_inf_ae : (H_inf_Lp : ℝ → ℂ) =ᵐ[μT] H_inf := by
    filter_upwards [hH_raw_ae, hae_bd] with θ hraw hbd
    dsimp only [H_inf]
    rw [hraw] at hbd ⊢
    simp only [hbd, ↓reduceIte]
  -- 6. Pass to `k → ∞` in Mathlib's Poisson integral formula on `ball 0 (rk k)`!
  refine ⟨H_inf, hH_inf_meas, hH_inf_bd, fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hfk_eq : ∀ᶠ k in atTop,
      H w = ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π),
        (poissonKernel 0 w ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) *
          hFun (rk k) θ := by
    filter_upwards [(tendsto_order.mp hrk_tend).1 ‖w‖ hw] with k hk
    have hsub : Metric.closedBall (0 : ℂ) (rk k) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.trans_lt (hrk_lt k)
    have hdiff_k : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) (rk k)) :=
      ⟨hH_diff.mono (Metric.ball_subset_closedBall.trans hsub),
       (hH_diff.mono hsub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hw_k : w ∈ Metric.ball (0 : ℂ) (rk k) := by rwa [Metric.mem_ball, dist_zero_right]
    have hpois := hdiff_k.circleAverage_poissonKernel_smul hw_k
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hpois
    rw [← hpois]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [circleMap, zero_add, hFun]
    change (poissonKernel 0 w ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℝ) •
      H ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
    rw [Complex.real_smul]
  have hlim_rhs : Tendsto (fun k : ℕ =>
      ((2 * π)⁻¹ : ℝ) • ∫ θ in Ioc (0 : ℝ) (2 * π),
        (poissonKernel 0 w ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) *
          hFun (rk k) θ) atTop (𝓝 (diskPoissonIntegral H_inf w)) := by
    unfold diskPoissonIntegral
    refine Tendsto.const_smul ?_ _
    -- Split `∫ P_k * h_k - ∫ P_1 * H_inf = ∫ (P_k - P_1) * h_k + ∫ P_1 * (h_k - H_inf)`
    set P1 : ℝ → ℝ := fun θ => (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2
    set Pk : ℕ → ℝ → ℝ := fun k θ => poissonKernel 0 w ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hP1_le : ∀ θ : ℝ, |P1 θ| ≤ 2 / (1 - ‖w‖) := fun θ => by
      have h1 : 1 - ‖w‖ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
        simpa [Complex.norm_exp_ofReal_mul_I] using
          norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) w
      have hy : 0 < 1 - ‖w‖ := sub_pos.mpr hw
      have hnn : 0 ≤ P1 θ := div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
      rw [abs_of_nonneg hnn]
      dsimp only [P1]
      calc (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2
          ≤ (2 * (1 - ‖w‖)) / (1 - ‖w‖) ^ 2 :=
            div_le_div₀ (by positivity) (by nlinarith [norm_nonneg w]) (by positivity)
              (pow_le_pow_left₀ hy.le h1 2)
        _ = 2 / (1 - ‖w‖) := by field_simp [hy.ne']
    have hP1_cont : Continuous P1 := by
      dsimp only [P1]
      have hne : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := fun θ => by
        have h1 : 1 - ‖w‖ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
          simpa [Complex.norm_exp_ofReal_mul_I] using
            norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) w
        exact pow_ne_zero 2 (by linarith)
      fun_prop (disch := assumption)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Show uniform convergence `sup_θ |Pk k θ - P1 θ| → 0`
    let gap : ℝ := (1 - ‖w‖) / 2
    have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hw)
    have hterm1_tend : Tendsto (fun k : ℕ =>
        ∫ θ in Ioc (0 : ℝ) (2 * π), |Pk k θ - P1 θ|) atTop (𝓝 0) := by
      have hpt_tend : ∀ θ : ℝ, Tendsto (fun k : ℕ => |Pk k θ - P1 θ|) atTop (𝓝 0) := fun θ => by
        have hden_ne : ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := by
          have h1 : 1 - ‖w‖ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
            simpa [Complex.norm_exp_ofReal_mul_I] using
              norm_sub_norm_le (Complex.exp ((θ : ℂ) * Complex.I)) w
          exact pow_ne_zero 2 (by linarith)
        have hPk_tend : Tendsto (fun k : ℕ => Pk k θ) atTop (𝓝 (P1 θ)) := by
          have heq : ∀ k : ℕ, Pk k θ =
              ((rk k) ^ 2 - ‖w‖ ^ 2) / ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := fun k => by
            dsimp only [Pk]; rw [poissonKernel_def]
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrk_pos k).le]
          simp_rw [heq]
          have hnum : Tendsto (fun k : ℕ => (rk k) ^ 2 - ‖w‖ ^ 2) atTop (𝓝 (1 - ‖w‖ ^ 2)) := by
            simpa using (hrk_tend.pow 2).sub tendsto_const_nhds
          have hden : Tendsto (fun k : ℕ =>
              ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2) atTop
              (𝓝 (‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2)) := by
            have h1 : Tendsto (fun k : ℕ => (rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w)
                atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I) - w)) := by
              simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrk_tend).mul
                tendsto_const_nhds).sub tendsto_const_nhds
            exact (h1.norm).pow 2
          exact hnum.div hden hden_ne
        simpa only [sub_self, abs_zero] using (hPk_tend.sub (tendsto_const_nhds (x := P1 θ))).abs
      have hev_bd : ∀ᶠ k in atTop, ∀ θ : ℝ, ‖|Pk k θ - P1 θ|‖ ≤ 2 / gap ^ 2 + 2 / (1 - ‖w‖) := by
        filter_upwards [(tendsto_order.mp hrk_tend).1 (‖w‖ + gap) (by dsimp only [gap]; linarith)] with k hk θ
        rw [Real.norm_eq_abs, abs_abs]
        have hPk_bd : |Pk k θ| ≤ 2 / gap ^ 2 := by
          dsimp only [Pk]; rw [poissonKernel_def]
          simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlow : gap ≤ ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
            have htri := norm_sub_norm_le ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) w
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
            linarith
          have hnn : 0 ≤ (rk k ^ 2 - ‖w‖ ^ 2) / ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 :=
            div_nonneg (by nlinarith [norm_nonneg w, hrk_pos k]) (sq_nonneg _)
          rw [abs_of_nonneg hnn]
          exact div_le_div₀ (by positivity) (by nlinarith [hrk_lt k, hrk_pos k, norm_nonneg w])
            (by positivity) (pow_le_pow_left₀ hgap_pos.le hlow 2)
        exact (abs_sub _ _).trans (add_le_add hPk_bd (hP1_le θ))
      have hmeas_k : ∀ᶠ k in atTop, AEStronglyMeasurable (fun θ : ℝ => |Pk k θ - P1 θ|) μT := by
        filter_upwards [(tendsto_order.mp hrk_tend).1 (‖w‖ + gap) (by dsimp only [gap]; linarith)] with k hk
        have hPk_cont : Continuous (Pk k) := by
          have hne : ∀ θ : ℝ, ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := fun θ => by
            have htri := norm_sub_norm_le ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) w
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
            exact pow_ne_zero 2 (by linarith)
          have heq : Pk k = fun (θ : ℝ) => ((rk k) ^ 2 - ‖w‖ ^ 2) /
              ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
            ext θ; dsimp only [Pk]; rw [poissonKernel_def]
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrk_pos k).le]
          rw [heq]; fun_prop (disch := assumption)
        exact (hPk_cont.sub hP1_cont).abs.aestronglyMeasurable
      have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μT)
        (bound := fun _ => 2 / gap ^ 2 + 2 / (1 - ‖w‖)) hmeas_k
        (hev_bd.mono fun k hk => Eventually.of_forall hk)
        (integrable_const _) (Eventually.of_forall hpt_tend)
      simpa using hdom
    have hterm2_tend : Tendsto (fun k : ℕ =>
        (2 / (1 - ‖w‖)) * (Real.sqrt (2 * π) * ‖Hk_Lp k - H_inf_Lp‖)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => ‖Hk_Lp k - H_inf_Lp‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hHk_tend
      simpa using ((tendsto_const_nhds (x := Real.sqrt (2 * π))).mul h0).const_mul (2 / (1 - ‖w‖))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [add_zero] using hterm1_tend.add hterm2_tend)
    filter_upwards [(tendsto_order.mp hrk_tend).1 (‖w‖ + gap) (by dsimp only [gap]; linarith)] with k hk
    have hPk_cont : Continuous (Pk k) := by
      have hne : ∀ θ : ℝ, ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := fun θ => by
        have htri := norm_sub_norm_le ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) w
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
        exact pow_ne_zero 2 (by linarith)
      have heq : Pk k = fun (θ : ℝ) => ((rk k) ^ 2 - ‖w‖ ^ 2) /
          ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 := by
        ext θ; dsimp only [Pk]; rw [poissonKernel_def]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrk_pos k).le]
      rw [heq]; fun_prop (disch := assumption)
    have hint_k : Integrable (fun θ => (Pk k θ : ℂ) * hFun (rk k) θ) μT := by
      have hPk_bd : ∀ θ : ℝ, |Pk k θ| ≤ 2 / gap ^ 2 := fun θ => by
        dsimp only [Pk]; rw [poissonKernel_def]
        simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hlow : gap ≤ ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ := by
          have htri := norm_sub_norm_le ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) w
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
          linarith
        rw [abs_of_nonneg (div_nonneg (by nlinarith [norm_nonneg w, hrk_pos k]) (sq_nonneg _))]
        exact div_le_div₀ (by positivity) (by nlinarith [hrk_lt k, hrk_pos k, norm_nonneg w])
          (by positivity) (pow_le_pow_left₀ hgap_pos.le hlow 2)
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp hPk_cont).aestronglyMeasurable.mul
          (hh_memLp (rk k) (hrk_pos k).le (hrk_lt k)).aestronglyMeasurable)
        (2 / gap ^ 2) (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hh1 : ‖hFun (rk k) θ‖ ≤ 1 := hH_bd _ (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrk_lt k)
      exact (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)).trans (by simpa using hPk_bd θ)
    have hint_1 : Integrable (fun θ => (P1 θ : ℂ) * H_inf θ) μT := by
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp hP1_cont).aestronglyMeasurable.mul hH_inf_meas.aestronglyMeasurable)
        (2 / (1 - ‖w‖)) (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hH_inf_bd θ) (abs_nonneg _)).trans (by simpa using hP1_le θ)
    have hint_mid : Integrable (fun θ => (P1 θ : ℂ) * hFun (rk k) θ) μT := by
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp hP1_cont).aestronglyMeasurable.mul
          (hh_memLp (rk k) (hrk_pos k).le (hrk_lt k)).aestronglyMeasurable)
        (2 / (1 - ‖w‖)) (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hh1 : ‖hFun (rk k) θ‖ ≤ 1 := hH_bd _ (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrk_lt k)
      exact (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)).trans (by simpa using hP1_le θ)
    have hsplit : (∫ θ in Ioc (0 : ℝ) (2 * π), (Pk k θ : ℂ) * hFun (rk k) θ) -
        (∫ θ in Ioc (0 : ℝ) (2 * π), (P1 θ : ℂ) * H_inf θ) =
        (∫ θ, ((Pk k θ - P1 θ : ℝ) : ℂ) * hFun (rk k) θ ∂μT) +
        (∫ θ, (P1 θ : ℂ) * (hFun (rk k) θ - H_inf θ) ∂μT) := by
      have h1 : (∫ θ, (Pk k θ : ℂ) * hFun (rk k) θ ∂μT) - (∫ θ, (P1 θ : ℂ) * hFun (rk k) θ ∂μT) =
          ∫ θ, ((Pk k θ - P1 θ : ℝ) : ℂ) * hFun (rk k) θ ∂μT := by
        rw [← integral_sub hint_k hint_mid]
        refine integral_congr_ae (Eventually.of_forall fun θ => by push_cast; ring)
      have h2 : (∫ θ, (P1 θ : ℂ) * hFun (rk k) θ ∂μT) - (∫ θ, (P1 θ : ℂ) * H_inf θ ∂μT) =
          ∫ θ, (P1 θ : ℂ) * (hFun (rk k) θ - H_inf θ) ∂μT := by
        rw [← integral_sub hint_mid hint_1]
        refine integral_congr_ae (Eventually.of_forall fun θ => by ring)
      calc (∫ θ in Ioc (0 : ℝ) (2 * π), (Pk k θ : ℂ) * hFun (rk k) θ) -
            (∫ θ in Ioc (0 : ℝ) (2 * π), (P1 θ : ℂ) * H_inf θ)
          = ((∫ θ, (Pk k θ : ℂ) * hFun (rk k) θ ∂μT) - (∫ θ, (P1 θ : ℂ) * hFun (rk k) θ ∂μT)) +
            ((∫ θ, (P1 θ : ℂ) * hFun (rk k) θ ∂μT) - (∫ θ, (P1 θ : ℂ) * H_inf θ ∂μT)) := by abel
        _ = _ := by rw [h1, h2]
    rw [hsplit]
    have hbound1 : ‖∫ θ, ((Pk k θ - P1 θ : ℝ) : ℂ) * hFun (rk k) θ ∂μT‖ ≤
        ∫ θ, |Pk k θ - P1 θ| ∂μT := by
      calc ‖∫ θ, ((Pk k θ - P1 θ : ℝ) : ℂ) * hFun (rk k) θ ∂μT‖
          ≤ ∫ θ, ‖((Pk k θ - P1 θ : ℝ) : ℂ) * hFun (rk k) θ‖ ∂μT := norm_integral_le_integral_norm _
        _ ≤ ∫ θ, |Pk k θ - P1 θ| ∂μT := by
            refine integral_mono ((hint_k.sub hint_mid).norm.congr (Eventually.of_forall fun θ => by
                simp only [Pi.sub_apply]; congr 1; push_cast; ring))
              ((hPk_cont.sub hP1_cont).abs.integrableOn_Ioc) fun θ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hh1 : ‖hFun (rk k) θ‖ ≤ 1 := hH_bd _ (by
              rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrk_lt k)
            exact (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)).trans (by linarith)
    have hbound2 : ‖∫ θ, (P1 θ : ℂ) * (hFun (rk k) θ - H_inf θ) ∂μT‖ ≤
        (2 / (1 - ‖w‖)) * (Real.sqrt (2 * π) * ‖Hk_Lp k - H_inf_Lp‖) := by
      -- Cauchy–Schwarz on `μT`: `∫ ‖f‖ ≤ √(2π) * ‖f‖_{L^2}`
      have hdiff_ae : (fun θ => hFun (rk k) θ - H_inf θ) =ᵐ[μT]
          ((Hk_Lp k - H_inf_Lp : Lp ℂ 2 μT) : ℝ → ℂ) := by
        filter_upwards [(hh_memLp (rk k) (hrk_pos k).le (hrk_lt k)).coeFn_toLp, hH_inf_ae,
          Lp.coeFn_sub (Hk_Lp k) H_inf_Lp] with θ h1 h2 hsub
        rw [hsub, Pi.sub_apply, h1, h2]
      have hL1_le_L2 : ∫ θ, ‖((Hk_Lp k - H_inf_Lp : Lp ℂ 2 μT) : ℝ → ℂ) θ‖ ∂μT ≤
          Real.sqrt (2 * π) * ‖Hk_Lp k - H_inf_Lp‖ := by
        -- Use inner product `⟪1, |g|⟫` or `‖g‖_1 ≤ √(2π) ‖g‖_2` via `(∫ ‖g‖)^2 ≤ (2π) ∫ ‖g‖^2`
        set g : Lp ℂ 2 μT := Hk_Lp k - H_inf_Lp
        have hcs : ∀ c : ℝ, 0 < c →
            ∫ θ, ‖(g : ℝ → ℂ) θ‖ ∂μT ≤ (2 * π) * (c / 2) + ‖g‖ ^ 2 / (2 * c) := by
          intro c hc
          have hpt : ∀ θ : ℝ, ‖(g : ℝ → ℂ) θ‖ ≤ c / 2 + ‖(g : ℝ → ℂ) θ‖ ^ 2 / (2 * c) := fun θ => by
            have h0 : 0 ≤ (‖(g : ℝ → ℂ) θ‖ - c) ^ 2 / (2 * c) := by positivity
            have : c / 2 + ‖(g : ℝ → ℂ) θ‖ ^ 2 / (2 * c) - ‖(g : ℝ → ℂ) θ‖ =
                (‖(g : ℝ → ℂ) θ‖ - c) ^ 2 / (2 * c) := by field_simp [hc.ne']; ring
            linarith
          have hg_sq : ∫ θ, ‖(g : ℝ → ℂ) θ‖ ^ 2 ∂μT = ‖g‖ ^ 2 := by
            have h := L2.inner_def (𝕜 := ℂ) g g
            have hre : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
                Complex.ofReal_re]
            rw [← hre, h]
            have hre_int := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) g g)
            simp only [Complex.reCLM_apply] at hre_int
            rw [← hre_int]
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
              Complex.ofReal_re]
          calc ∫ θ, ‖(g : ℝ → ℂ) θ‖ ∂μT
              ≤ ∫ θ, (c / 2 + ‖(g : ℝ → ℂ) θ‖ ^ 2 / (2 * c)) ∂μT :=
                integral_mono ((Lp.memLp g).integrable one_le_two).norm
                  ((integrable_const _).add (((Lp.memLp g).integrable_norm_pow (by norm_num)).div_const _))
                  hpt
            _ = (∫ _, c / 2 ∂μT) + (∫ θ, ‖(g : ℝ → ℂ) θ‖ ^ 2 ∂μT) / (2 * c) := by
                rw [integral_add (integrable_const _)
                  (((Lp.memLp g).integrable_norm_pow (by norm_num)).div_const _)]
                congr 1
                exact integral_div _ _
            _ = (2 * π) * (c / 2) + ‖g‖ ^ 2 / (2 * c) := by
                rw [integral_const, smul_eq_mul, measureReal_def, hμT_univ, hg_sq]
        by_cases hg0 : ‖g‖ = 0
        · have hg_zero : g = 0 := norm_eq_zero.mp hg0
          rw [hg0, mul_zero]
          have h0 : ∫ θ, ‖(g : ℝ → ℂ) θ‖ ∂μT = 0 := by
            rw [hg_zero]
            refine integral_eq_zero_of_ae ?_
            filter_upwards [Lp.coeFn_zero ℂ 2 μT] with θ hθ
            rw [hθ]; simp
          linarith
        · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
          have hc_pos : 0 < ‖g‖ / Real.sqrt (2 * π) := div_pos hg_pos (Real.sqrt_pos.mpr (by positivity))
          have h := hcs (‖g‖ / Real.sqrt (2 * π)) hc_pos
          have hval : (2 * π) * ((‖g‖ / Real.sqrt (2 * π)) / 2) +
              ‖g‖ ^ 2 / (2 * (‖g‖ / Real.sqrt (2 * π))) = Real.sqrt (2 * π) * ‖g‖ := by
            have hsq : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
            have hsr : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsr, hg_pos.ne']
            nlinarith [hsq]
          linarith
      calc ‖∫ θ, (P1 θ : ℂ) * (hFun (rk k) θ - H_inf θ) ∂μT‖
          ≤ ∫ θ, ‖(P1 θ : ℂ) * (hFun (rk k) θ - H_inf θ)‖ ∂μT := norm_integral_le_integral_norm _
        _ ≤ ∫ θ, (2 / (1 - ‖w‖)) * ‖hFun (rk k) θ - H_inf θ‖ ∂μT := by
            refine integral_mono
              ((hint_mid.sub hint_1).norm.congr (Eventually.of_forall fun θ => by
                simp only [Pi.sub_apply]; rw [← mul_sub]))
              ((((hh_memLp (rk k) (hrk_pos k).le (hrk_lt k)).integrable one_le_two).sub
                (Integrable.of_bound hH_inf_meas.aestronglyMeasurable 1
                  (Eventually.of_forall hH_inf_bd))).norm.const_mul _)
              fun θ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hP1_le θ) (norm_nonneg _)
        _ = (2 / (1 - ‖w‖)) * ∫ θ, ‖hFun (rk k) θ - H_inf θ‖ ∂μT := integral_const_mul _ _
        _ = (2 / (1 - ‖w‖)) * ∫ θ, ‖((Hk_Lp k - H_inf_Lp : Lp ℂ 2 μT) : ℝ → ℂ) θ‖ ∂μT := by
            congr 1; exact integral_congr_ae (hdiff_ae.mono fun θ hθ => by simp [hθ])
        _ ≤ (2 / (1 - ‖w‖)) * (Real.sqrt (2 * π) * ‖Hk_Lp k - H_inf_Lp‖) :=
            mul_le_mul_of_nonneg_left hL1_le_L2 (by positivity [sub_pos.mpr hw])
    exact (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hfk_eq) hlim_rhs

/-- **Jensen Boundary Nonvanishing Theorem (`disk_boundary_ae_ne_one`)**:
If `H : ℂ → ℂ` is holomorphic on `ball (0 : ℂ) 1` with `∀ w ∈ ball 0 1, ‖H w‖ ≤ 1`,
`H 0 ≠ 1`, and `H w = diskPoissonIntegral H_inf w` for a bounded measurable `H_inf`,
then `volume {θ ∈ Ioc (0 : ℝ) (2 * π) | H_inf θ = 1} = 0`. -/
theorem disk_boundary_ae_ne_one {H : ℂ → ℂ} {H_inf : ℝ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hH_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖H w‖ ≤ 1)
    (hH0_ne : H 0 ≠ 1)
    (hH_inf_meas : Measurable H_inf)
    (hH_inf_bd : ∀ θ : ℝ, ‖H_inf θ‖ ≤ 1)
    (hrepr : ∀ w ∈ Metric.ball (0 : ℂ) 1, H w = diskPoissonIntegral H_inf w) :
    volume {θ ∈ Ioc (0 : ℝ) (2 * π) | H_inf θ = 1} = 0 := by
  let F : ℂ → ℂ := fun w => 1 - H w
  have hF0_ne : F 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hH0_ne)
  have hF_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 2 := fun w hw =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hH_bd w hw])
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 : ℂ)).sub hH_diff
  -- 1. Radial convergence `H (r_k * exp (θ I)) → H_inf θ` a.e. on `Ioo 0 (2 * π)`
  let rk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hrk_pos : ∀ k : ℕ, 0 < rk k := fun k => by
    dsimp only [rk]
    have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one h1).mpr (by linarith)
    linarith
  have hrk_lt : ∀ k : ℕ, rk k < 1 := fun k => by
    dsimp only [rk]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hrk_tend : Tendsto rk atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rk] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrad_ae : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
      Tendsto (fun k : ℕ => F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        atTop (𝓝 (1 - H_inf θ)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [diskPoisson_nontangential_tendsto_ae hH_inf_meas hH_inf_bd] with θ hθ
    have hnt_rad : Tendsto (fun k : ℕ => diskPoissonIntegral H_inf
        ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) atTop (𝓝 (H_inf θ)) := by
      refine hθ (fun k => (rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 le_rfl
        (Eventually.of_forall fun k => ?_) ?_
      · have hnorm : ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = rk k := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrk_pos k).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        refine ⟨by rw [hnorm]; exact hrk_lt k, ?_⟩
        rw [hnorm, one_mul]
        have hsub : Complex.exp ((θ : ℂ) * Complex.I) -
            (rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
            ((1 - rk k : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hrk_lt k).le), Complex.norm_exp_ofReal_mul_I, mul_one]
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k => ?_)
        · have h1 : (fun k : ℕ => 1 - ‖(rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) =
              fun k => 1 - rk k := by
            ext k
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrk_pos k).le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [h1]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrk_tend
        · rw [mem_Ioi, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact sub_pos.mpr (hrk_lt k)
    have hH_rad : Tendsto (fun k : ℕ => H ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        atTop (𝓝 (H_inf θ)) := by
      refine hnt_rad.congr fun k => (hrepr _ ?_).symm
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrk_lt k
    exact tendsto_const_nhds.sub hH_rad
  -- 2. For every `ε ∈ (0, 1]`, Jensen's formula on `closedBall 0 (rk k)` gives
  --    `log ‖F 0‖ ≤ (2π)⁻¹ ∫_0^{2π} log (‖1 - H_inf θ‖ + ε) dθ`
  have hjensen_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Real.log ‖F 0‖ ≤ (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), Real.log (‖1 - H_inf θ‖ + ε) := by
    intro ε hε hε1
    have hfor_k : ∀ k : ℕ, Real.log ‖F 0‖ ≤
        (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
          Real.log (‖F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε) := by
      intro k
      have hsub : Metric.closedBall (0 : ℂ) |rk k| ⊆ Metric.ball (0 : ℂ) 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos (hrk_pos k)] at hz
        rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans_lt (hrk_lt k)
      have hana : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) |rk k|) :=
        (hF_diff.analyticOnNhd Metric.isOpen_ball).mono hsub
      have hjen := hana.circleAverage_log_norm hF0_ne
      -- Show the divisor sum in Jensen's formula is `≥ 0`
      have hdiv_nn : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor F (Metric.closedBall (0 : ℂ) |rk k|) u *
          Real.log (rk k * ‖(0 : ℂ) - u‖⁻¹) := by
        refine finsum_nonneg fun u => ?_
        by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |rk k|
        · by_cases hu0 : u = 0
          · subst hu0
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana (by simp),
              (hana 0 (by simp)).analyticOrderAt_eq_zero.mpr hF0_ne]
            simp
          · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana u) ?_
            refine Real.log_nonneg ?_
            rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos (hrk_pos k)] at hu
            rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
            exact hu
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      have hlog_le_avg : Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 (rk k) := by
        linarith
      -- Compare `log ‖F z‖ ≤ log (‖F z‖ + ε)` a.e. on `sphere 0 (rk k)`!
      have hci1 : CircleIntegrable (fun z => Real.log ‖F z‖) 0 (rk k) :=
        (hana.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      have hci2 : CircleIntegrable (fun z => Real.log (‖F z‖ + ε)) 0 (rk k) := by
        have hcont : ContinuousOn (fun z => Real.log (‖F z‖ + ε)) (Metric.sphere 0 |rk k|) := by
          refine ContinuousOn.log
            ((hana.continuousOn.mono Metric.sphere_subset_closedBall).norm.add continuousOn_const)
            fun z _ => (by positivity : 0 < ‖F z‖ + ε).ne'
        exact hcont.circleIntegrable'
      -- Zero set of `F` on `closedBall 0 |rk k|` is finite (isolated zeros since `F 0 ≠ 0` and connected)!
      have hzeros_fin : ({z ∈ Metric.closedBall (0 : ℂ) |rk k| | F z = 0}).Finite := by
        have hne_top : ∀ u ∈ Metric.closedBall (0 : ℂ) |rk k|, meromorphicOrderAt F u ≠ ⊤ := by
          have hconn : IsPreconnected (Metric.closedBall (0 : ℂ) |rk k|) :=
            (convex_closedBall (0 : ℂ) |rk k|).isPreconnected
          have h0_ne : meromorphicOrderAt F 0 ≠ ⊤ := by
            rw [(hana 0 (by simp)).meromorphicOrderAt_eq]
            simp [(hana 0 (by simp)).analyticOrderAt_eq_zero.mpr hF0_ne]
          have hall := (hana.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
            ⟨⟨0, by simp⟩, hconn⟩).mp ⟨⟨0, by simp⟩, h0_ne⟩
          exact fun u hu => hall ⟨u, hu⟩
        have hsub_supp : {z ∈ Metric.closedBall (0 : ℂ) |rk k| | F z = 0} ⊆
            Function.support (MeromorphicOn.divisor F (Metric.closedBall (0 : ℂ) |rk k|)) := by
          intro z ⟨hz_mem, hz0⟩
          rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hana hz_mem]
          have hord_ne0 : analyticOrderAt F z ≠ 0 := by
            intro h0
            exact ((hana z hz_mem).analyticOrderAt_eq_zero.mp h0) hz0
          have hord_ne_top : analyticOrderAt F z ≠ ⊤ := by
            intro htop
            have h1 := hne_top z hz_mem
            rw [(hana z hz_mem).meromorphicOrderAt_eq, htop] at h1
            exact h1 rfl
          cases h : analyticOrderAt F z with
          | top => exact absurd h hord_ne_top
          | coe n =>
            have hn0 : n ≠ 0 := fun h0 => hord_ne0 (by simp [h, h0])
            simp only [ENat.map]
            exact Int.natCast_ne_zero.mpr hn0
        exact ((MeromorphicOn.divisor F (Metric.closedBall (0 : ℂ) |rk k|)).finiteSupport
          (isCompact_closedBall _ _)).subset hsub_supp
      have hae_le : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))),
          Real.log ‖F (circleMap 0 (rk k) θ)‖ ≤ Real.log (‖F (circleMap 0 (rk k) θ)‖ + ε) := by
        have hnull : volume {θ : ℝ | F (circleMap 0 (rk k) θ) = 0} = 0 := by
          have hsub_pre : {θ : ℝ | F (circleMap 0 (rk k) θ) = 0} ⊆
              (circleMap 0 (rk k)) ⁻¹' {z ∈ Metric.closedBall (0 : ℂ) |rk k| | F z = 0} := by
            intro θ hθ
            refine ⟨?_, hθ⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]
          have hcount : ((circleMap 0 (rk k)) ⁻¹' {z ∈ Metric.closedBall (0 : ℂ) |rk k| | F z = 0}).Countable :=
            hzeros_fin.countable.preimage_circleMap 0 (hrk_pos k).ne'
          exact measure_mono_null hsub_pre (hcount.measure_zero volume)
        filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)] with θ hθ
        have hpos : 0 < ‖F (circleMap 0 (rk k) θ)‖ := norm_pos_iff.mpr hθ
        exact Real.log_le_log hpos (by linarith)
      have havg_le : Real.circleAverage (fun z => Real.log ‖F z‖) 0 (rk k) ≤
          Real.circleAverage (fun z => Real.log (‖F z‖ + ε)) 0 (rk k) := by
        rw [Real.circleAverage_def, Real.circleAverage_def,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        simp only [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left
          (integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hci1)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hci2) hae_le)
          (by positivity)
      have hle_k := hlog_le_avg.trans havg_le
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hle_k
      simpa [circleMap, smul_eq_mul] using hle_k
    -- Dominated convergence as `k → ∞`!
    have hdom_tend : Tendsto (fun k : ℕ =>
        (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π),
          Real.log (‖F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε)) atTop
        (𝓝 ((2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), Real.log (‖1 - H_inf θ‖ + ε))) := by
      refine Tendsto.const_mul (2 * π)⁻¹ ?_
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Ioc (0 : ℝ) (2 * π)))
        (bound := fun _ => max |Real.log ε| |Real.log (2 + ε)|)
        (Eventually.of_forall fun k => by
          have hcont : Continuous (fun θ : ℝ =>
              Real.log (‖F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε)) := by
            have hFc : Continuous (fun θ : ℝ => F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
              hF_diff.continuousOn.comp_continuous (by fun_prop) fun θ => by
                rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrk_lt k
            exact (hFc.norm.add continuous_const).log fun θ => (by positivity : 0 < ‖_‖ + ε).ne'
          exact hcont.aestronglyMeasurable)
        (Eventually.of_forall fun k => Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs]
          have hlow : Real.log ε ≤ Real.log (‖F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε) :=
            Real.log_le_log hε (by linarith [norm_nonneg (F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))])
          have hup : Real.log (‖F ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ε) ≤ Real.log (2 + ε) :=
            Real.log_le_log (by positivity) (by
              have hb := hF_bd ((rk k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (by
                rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hrk_pos k).le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrk_lt k)
              linarith)
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (2 + ε)|]
          · linarith [le_abs_self (Real.log (2 + ε)), le_max_right |Real.log ε| |Real.log (2 + ε)|])
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        (by
          filter_upwards [hrad_ae] with θ hθ
          exact (Real.continuousAt_log (by positivity : ‖1 - H_inf θ‖ + ε ≠ 0)).tendsto.comp
            (hθ.norm.add tendsto_const_nhds))
      exact hdom
    exact ge_of_tendsto hdom_tend (Eventually.of_forall hfor_k)
  -- 3. Conclude `volume E = 0` by sending `ε ↓ 0`!
  set E : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * π) | H_inf θ = 1}
  have hE_meas : MeasurableSet E :=
    measurableSet_Ioc.inter (measurableSet_eq_fun hH_inf_meas measurable_const)
  have hE_sub : E ⊆ Ioc (0 : ℝ) (2 * π) := fun _ h => h.1
  have hE_fin : volume E < ⊤ :=
    (measure_mono hE_sub).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  by_contra hE_ne0
  have hE_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE_ne0 hE_fin.ne
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Real.log ‖F 0‖ ≤ ((volume E).toReal / (2 * π)) * Real.log ε + Real.log (2 + ε) := by
    intro ε hε hε1
    have h1 := hjensen_eps ε hε hε1
    have hint_log : IntegrableOn (fun θ => Real.log (‖1 - H_inf θ‖ + ε)) (Ioc (0 : ℝ) (2 * π)) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound
        (((measurable_const.sub hH_inf_meas).norm.add measurable_const).log.aestronglyMeasurable)
        (max |Real.log ε| |Real.log (2 + ε)|) (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hlow : Real.log ε ≤ Real.log (‖1 - H_inf θ‖ + ε) :=
        Real.log_le_log hε (by linarith [norm_nonneg (1 - H_inf θ)])
      have hup : Real.log (‖1 - H_inf θ‖ + ε) ≤ Real.log (2 + ε) :=
        Real.log_le_log (by positivity) (by
          have hb : ‖1 - H_inf θ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hH_inf_bd θ])
          linarith)
      exact ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log (2 + ε)|],
             by linarith [le_abs_self (Real.log (2 + ε)), le_max_right |Real.log ε| |Real.log (2 + ε)|]⟩
    have hpt_bd : ∀ θ ∈ Ioc (0 : ℝ) (2 * π),
        Real.log (‖1 - H_inf θ‖ + ε) ≤
          E.indicator (fun _ => Real.log ε) θ + Real.log (2 + ε) := by
      intro θ hθ
      by_cases hmem : θ ∈ E
      · have h1θ : H_inf θ = 1 := hmem.2
        rw [Set.indicator_of_mem hmem, h1θ, sub_self, norm_zero, zero_add]
        have hnn : 0 ≤ Real.log (2 + ε) := Real.log_nonneg (by linarith)
        linarith
      · rw [Set.indicator_of_notMem hmem, zero_add]
        refine Real.log_le_log (by positivity) ?_
        have hb : ‖1 - H_inf θ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hH_inf_bd θ])
        linarith
    have hint_ind : IntegrableOn (E.indicator (fun _ => Real.log ε)) (Ioc (0 : ℝ) (2 * π)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).indicator hE_meas
    have hint_c : IntegrableOn (fun _ : ℝ => Real.log (2 + ε)) (Ioc (0 : ℝ) (2 * π)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hint_le : ∫ θ in Ioc (0 : ℝ) (2 * π), Real.log (‖1 - H_inf θ‖ + ε) ≤
        (volume E).toReal * Real.log ε + (2 * π) * Real.log (2 + ε) := by
      calc ∫ θ in Ioc (0 : ℝ) (2 * π), Real.log (‖1 - H_inf θ‖ + ε)
          ≤ ∫ θ in Ioc (0 : ℝ) (2 * π), (E.indicator (fun _ => Real.log ε) θ + Real.log (2 + ε)) :=
            setIntegral_mono_on hint_log (hint_ind.add hint_c) measurableSet_Ioc hpt_bd
        _ = (∫ θ in Ioc (0 : ℝ) (2 * π), E.indicator (fun _ => Real.log ε) θ) +
            (∫ _ in Ioc (0 : ℝ) (2 * π), Real.log (2 + ε)) := integral_add hint_ind hint_c
        _ = (volume E).toReal * Real.log ε + (2 * π) * Real.log (2 + ε) := by
            congr 1
            · rw [setIntegral_indicator hE_meas, Set.inter_eq_right.mpr hE_sub,
                setIntegral_const, smul_eq_mul, measureReal_def]
            · rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    have hsimp : (2 * π)⁻¹ * ((volume E).toReal * Real.log ε + (2 * π) * Real.log (2 + ε)) =
        ((volume E).toReal / (2 * π)) * Real.log ε + Real.log (2 + ε) := by
      field_simp [Real.pi_pos.ne']
    linarith
  -- Choose `ε := min 1 (Real.exp ((2 * π) / (volume E).toReal * (Real.log ‖F 0‖ - Real.log 3 - 1)))`
  let c : ℝ := (volume E).toReal / (2 * π)
  have hc_pos : 0 < c := div_pos hE_pos (by positivity)
  let t0 : ℝ := min 0 ((Real.log ‖F 0‖ - Real.log 3 - 1) / c)
  let ε : ℝ := Real.exp t0
  have hε_pos : 0 < ε := Real.exp_pos t0
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
  have hbd := hbound_eps ε hε_pos hε_le1
  have hlog3 : Real.log (2 + ε) ≤ Real.log 3 := Real.log_le_log (by positivity) (by linarith)
  have hlogε : Real.log ε ≤ (Real.log ‖F 0‖ - Real.log 3 - 1) / c := by
    rw [Real.log_exp]; exact min_le_right _ _
  have hmul_log : c * Real.log ε ≤ Real.log ‖F 0‖ - Real.log 3 - 1 := by
    have := mul_le_mul_of_nonneg_left hlogε hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
  linarith

end HardyDiskAndJensen

section ComplexBorelBoundaryLimit

/-- Holomorphy of the Borel/Stieltjes transform `M_μ(z) = ∫ t, ((t : ℂ) - z)⁻¹ ∂μ` on `{z | 0 < z.im}`. -/
lemma borelTransform_differentiableOn (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let r : ℝ := z₀.im / 2
  have hr_pos : 0 < r := half_pos hz₀_pos
  have hdist : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, r ≤ ‖(t : ℂ) - z‖ := fun z hz t => by
    have hz_im : r < z.im := by
      have h1 : |z.im - z₀.im| < r := by
        calc |z.im - z₀.im| = |(z - z₀).im| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
          _ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hlow := (abs_lt.mp h1).1
      dsimp only [r] at hlow ⊢
      linarith
    have h2 := Complex.abs_im_le_norm ((t : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg,
      abs_of_pos (hr_pos.trans hz_im)] at h2
    exact hz_im.le.trans h2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := z₀) (s := Metric.ball z₀ r)
    (F := fun z t => ((t : ℂ) - z)⁻¹)
    (F' := fun z t => ((t : ℂ) - z) ^ (-2 : ℤ))
    (bound := fun _ => (r ^ 2)⁻¹)
    (Metric.ball_mem_nhds z₀ hr_pos)
    (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr_pos) fun z hz => by
      have hc : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) := by
        have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t => norm_pos_iff.mp (hr_pos.trans_le (hdist z hz t))
        fun_prop (disch := assumption)
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous (fun t : ℝ => ((t : ℂ) - z₀)⁻¹) := by
        have hne : ∀ t : ℝ, (t : ℂ) - z₀ ≠ 0 := fun t =>
          norm_pos_iff.mp (hr_pos.trans_le (hdist z₀ (Metric.mem_ball_self hr_pos) t))
        fun_prop (disch := assumption)
      exact Integrable.of_bound hc.aestronglyMeasurable r⁻¹ (Eventually.of_forall fun t => by
        rw [norm_inv]; exact inv_anti₀ hr_pos (hdist z₀ (Metric.mem_ball_self hr_pos) t)))
    (by
      have hc : Continuous (fun t : ℝ => ((t : ℂ) - z₀) ^ (-2 : ℤ)) := by
        have hne : ∀ t : ℝ, (t : ℂ) - z₀ ≠ 0 := fun t =>
          norm_pos_iff.mp (hr_pos.trans_le (hdist z₀ (Metric.mem_ball_self hr_pos) t))
        have heq : (fun t : ℝ => ((t : ℂ) - z₀) ^ (-2 : ℤ)) = fun t : ℝ => (((t : ℂ) - z₀) ^ 2)⁻¹ := by
          ext t; simp [zpow_neg]
        rw [heq]
        exact ((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀
          fun t => pow_ne_zero 2 (hne t)
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun t z hz => by
      have hne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (hdist z hz t))
      rw [show ((t : ℂ) - z) ^ (-2 : ℤ) = (((t : ℂ) - z) ^ 2)⁻¹ by simp [zpow_neg],
        norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr_pos.le (hdist z hz t) 2))
    (integrable_const _)
    (Eventually.of_forall fun t z hz => by
      have hne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le (hdist z hz t))
      have hd1 : HasDerivAt (fun w : ℂ => (t : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub _
      have hd2 := hd1.inv hne
      have heq : -(-1 : ℂ) / ((t : ℂ) - z) ^ 2 = ((t : ℂ) - z) ^ (-2 : ℤ) := by
        simp [zpow_neg, div_eq_mul_inv]
      rwa [heq] at hd2)
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Strict positivity of `(∫ (t - z)⁻¹ dμ).im` for any nonzero finite measure `μ` and `0 < z.im`. -/
lemma borelTransform_im_pos_of_ne_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ).im := by
  have hcont : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) := by
    have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 => by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
      exact hz.ne' him
    fun_prop (disch := assumption)
  have hint : Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) μ :=
    Integrable.of_bound hcont.aestronglyMeasurable z.im⁻¹ (Eventually.of_forall fun t => by
      rw [norm_inv]; refine inv_anti₀ hz ?_
      have h := Complex.abs_im_le_norm ((t : ℂ) - z)
      simpa [Complex.sub_im, Complex.ofReal_im, abs_of_pos hz] using h)
  have him_comm := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at him_comm
  rw [← him_comm]
  have hpt_pos : ∀ t : ℝ, 0 < (((t : ℂ) - z)⁻¹).im := fun t => by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      zero_sub, neg_neg, neg_mul_neg]
    exact div_pos hz (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hz hz))
  have hint_im : Integrable (fun t : ℝ => (((t : ℂ) - z)⁻¹).im) μ :=
    Complex.imCLM.integrable_comp hint
  have hμ_pos : 0 < μ Set.univ := by
    by_contra h0
    have hz0 : μ Set.univ = 0 := le_antisymm (le_of_not_gt h0) bot_le
    exact hμ (Measure.measure_univ_eq_zero.mp hz0)
  have hne0 : ∫ t : ℝ, (((t : ℂ) - z)⁻¹).im ∂μ ≠ 0 := by
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun t => (hpt_pos t).le) hint_im).mp h0
    have hset : {t : ℝ | (((t : ℂ) - z)⁻¹).im ≠ 0} = Set.univ := by
      ext t; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact (hpt_pos t).ne'
    have hvol0 : μ Set.univ = 0 := by rw [← hset]; exact ae_iff.mp hae
    exact hμ_pos.ne' hvol0
  exact lt_of_le_of_ne (integral_nonneg fun t => (hpt_pos t).le) (Ne.symm hne0)

/-- Cayley boundary angle map `θ(lam) = π + 2 * arctan lam ∈ (0, 2 * π)`. -/
def cayleyAngle (lam : ℝ) : ℝ :=
  π + 2 * Real.arctan lam

lemma cayleyAngle_mem_Ioo (lam : ℝ) : cayleyAngle lam ∈ Ioo (0 : ℝ) (2 * π) := by
  unfold cayleyAngle
  have h1 := Real.neg_pi_div_two_lt_arctan lam
  have h2 := Real.arctan_lt_pi_div_two lam
  exact ⟨by linarith, by linarith⟩

lemma exp_cayleyAngle_eq (lam : ℝ) :
    Complex.exp ((cayleyAngle lam : ℂ) * Complex.I) = ((lam : ℂ) - Complex.I) / ((lam : ℂ) + Complex.I) := by
  have hden : (lam : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  apply mul_left_cancel₀ hden
  rw [mul_div_cancel₀ _ hden]
  rw [Complex.exp_mul_I]
  unfold cayleyAngle
  have hcos : Real.cos (π + 2 * Real.arctan lam) = (lam ^ 2 - 1) / (lam ^ 2 + 1) := by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_one_mul,
      Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + lam ^ 2)]
    have hne : 1 + lam ^ 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hsin : Real.sin (π + 2 * Real.arctan lam) = (-2 * lam) / (lam ^ 2 + 1) := by
    rw [Real.sin_add, Real.sin_pi, Real.cos_pi, zero_mul, zero_add, neg_one_mul,
      Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hne : 1 + lam ^ 2 ≠ 0 := by positivity
    have hsq : Real.sqrt (1 + lam ^ 2) * Real.sqrt (1 + lam ^ 2) = 1 + lam ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have h1 : 2 * (lam / Real.sqrt (1 + lam ^ 2)) * (1 / Real.sqrt (1 + lam ^ 2)) =
        2 * lam / (1 + lam ^ 2) := by
      rw [mul_assoc, div_mul_div_comm, mul_one, hsq]; ring
    rw [show 2 * (lam / Real.sqrt (1 + lam ^ 2)) * (1 / Real.sqrt (1 + lam ^ 2)) =
      2 * lam / (1 + lam ^ 2) from h1]
    field_simp [hne]; ring
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_im, mul_zero, sub_zero,
      Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, mul_one, Complex.sub_re, hcos, hsin]
    have hne : lam ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  · simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_one, mul_zero,
      sub_zero, Complex.sub_im, hcos, hsin]
    have hne : lam ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hne]; ring

/-- Preimage of any Lebesgue-null set under `cayleyAngle` is Lebesgue-null (via 1D change of variables). -/
lemma volume_preimage_cayleyAngle_eq_zero {N : Set ℝ} (hN : volume N = 0) :
    volume (cayleyAngle ⁻¹' N) = 0 := by
  obtain ⟨N', hNN', hN'_meas, hN'_zero⟩ := exists_measurable_superset_of_null hN
  have hpre_meas : MeasurableSet (cayleyAngle ⁻¹' N') :=
    hN'_meas.preimage (by unfold cayleyAngle; fun_prop)
  have hderiv : ∀ x ∈ cayleyAngle ⁻¹' N',
      HasDerivWithinAt cayleyAngle (2 * (1 + x ^ 2)⁻¹) (cayleyAngle ⁻¹' N') x := fun x _ => by
    have hd : HasDerivAt cayleyAngle (2 * (1 + x ^ 2)⁻¹) x := by
      unfold cayleyAngle
      simpa using ((Real.hasDerivAt_arctan x).const_mul 2).const_add π
    exact hd.hasDerivWithinAt
  have hinj : InjOn cayleyAngle (cayleyAngle ⁻¹' N') := fun x _ y _ hxy => by
    unfold cayleyAngle at hxy
    have h1 : Real.arctan x = Real.arctan y := by linarith
    exact Real.arctan_injective h1
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    hpre_meas hderiv hinj (fun _ => (1 : ℝ≥0∞))
  have hlhs : ∫⁻ _ in cayleyAngle '' (cayleyAngle ⁻¹' N'), (1 : ℝ≥0∞) = 0 := by
    rw [setLIntegral_one]
    exact measure_mono_null (Set.image_preimage_subset cayleyAngle N') hN'_zero
  rw [hlhs] at hchg
  have hint0 : ∫⁻ x in cayleyAngle ⁻¹' N', ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹| = 0 := by
    simpa only [mul_one] using hchg.symm
  have hmeas_fn : Measurable (fun x : ℝ => ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹|) := by fun_prop
  have hae0 := (lintegral_eq_zero_iff hmeas_fn).mp hint0
  have hzero' : volume (cayleyAngle ⁻¹' N') = 0 := by
    have hnot : ∀ᵐ x ∂(volume.restrict (cayleyAngle ⁻¹' N')), False := by
      filter_upwards [hae0] with x hx
      have hpos : 0 < ENNReal.ofReal |2 * (1 + x ^ 2)⁻¹| :=
        ENNReal.ofReal_pos.mpr (abs_pos.mpr (by positivity))
      exact hpos.ne' hx
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hnot
  exact measure_mono_null (Set.preimage_mono hNN') hzero'

/-- **Full A.E. Finite Complex Vertical Limit of the Borel Transform (Pure Stock Mathlib)**:
For ANY finite Borel measure `μ : Measure ℝ`, for Lebesgue-a.e. `lam : ℝ`, the Borel transform
`M_μ(lam + i y) = ∫ t, ((t : ℂ) - (lam + y I))⁻¹ ∂μ` converges to a finite complex limit `L : ℂ`
as `y ↓ 0`. -/
theorem borelTransform_tendsto_finite_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ),
      ∃ L : ℂ, Tendsto (fun y : ℝ =>
        ∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ) (𝓝[>] 0) (𝓝 L) := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine Eventually.of_forall fun _ => ⟨0, ?_⟩
    simp
  let M : ℂ → ℂ := fun z => ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ
  let ψ : ℂ → ℂ := fun w => Complex.I * (1 + w) / (1 - w)
  have hψ_im_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (ψ w).im := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hw; exact lt_irrefl _ hw)
    dsimp only [ψ]
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1w)
    have hsq : w.re ^ 2 + w.im ^ 2 < 1 := by
      have h1 := pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero
      rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      zero_mul, one_mul, zero_add, zero_sub]
    nlinarith
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hw; exact lt_irrefl _ hw)
    have hnum : DifferentiableAt ℂ (fun u : ℂ => Complex.I * (1 + u)) w := by fun_prop
    have hden : DifferentiableAt ℂ (fun u : ℂ => 1 - u) w := by fun_prop
    exact (hnum.div hden h1w).differentiableWithinAt
  let H : ℂ → ℂ := fun w => (M (ψ w) - Complex.I) / (M (ψ w) + Complex.I)
  have hMψ_im : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (M (ψ w)).im := fun w hw =>
    borelTransform_im_pos_of_ne_zero μ hμ0 (hψ_im_pos w hw)
  have hMψ_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, M (ψ w) + Complex.I ≠ 0 := fun w hw h0 => by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith [hMψ_im w hw]
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) := by
    have hMψ : DifferentiableOn ℂ (fun w => M (ψ w)) (Metric.ball (0 : ℂ) 1) :=
      (borelTransform_differentiableOn μ).comp hψ_diff (fun w hw => hψ_im_pos w hw)
    exact (hMψ.sub (differentiableOn_const _)).div (hMψ.add (differentiableOn_const _)) hMψ_ne
  have hH_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖H w‖ ≤ 1 := fun w hw => by
    dsimp only [H]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hMψ_ne w hw))]
    have hsq : ‖M (ψ w) - Complex.I‖ ^ 2 ≤ ‖M (ψ w) + Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, sub_zero, add_zero]
      nlinarith [hMψ_im w hw]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hH0_ne : H 0 ≠ 1 := by
    dsimp only [H]
    intro h1
    have hne := hMψ_ne 0 (Metric.mem_ball_self zero_lt_one)
    have h2 : M (ψ 0) - Complex.I = M (ψ 0) + Complex.I := (div_eq_one_iff_eq hne).mp h1
    have him := congrArg Complex.im h2
    simp only [Complex.sub_im, Complex.add_im, Complex.I_im] at him
    linarith
  obtain ⟨H_inf, hH_inf_meas, hH_inf_bd, hrepr⟩ := bounded_holomorphic_disk_poisson_repr hH_diff hH_bd
  have hne1_null : volume {θ ∈ Ioc (0 : ℝ) (2 * π) | H_inf θ = 1} = 0 :=
    disk_boundary_ae_ne_one hH_diff hH_bd hH0_ne hH_inf_meas hH_inf_bd hrepr
  have hfatou : ∀ᵐ (θ₀ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) (2 * π))),
      ∀ (w : ℝ → ℂ) (C : ℝ), 1 ≤ C →
        (∀ᶠ y in 𝓝[>] (0 : ℝ), ‖w y‖ < 1 ∧ ‖Complex.exp ((θ₀ : ℂ) * Complex.I) - w y‖ ≤ C * (1 - ‖w y‖)) →
        Tendsto (fun y => 1 - ‖w y‖) (𝓝[>] 0) (𝓝[>] 0) →
        Tendsto (fun y => diskPoissonIntegral H_inf (w y)) (𝓝[>] 0) (𝓝 (H_inf θ₀)) := by
    filter_upwards [diskPoisson_nontangential_tendsto_ae hH_inf_meas hH_inf_bd] with θ₀ hθ₀
    exact fun w C hC hnt ht => hθ₀ w C hC hnt ht
  -- Combine good set on `Ioo 0 (2 * π)` and pull back via `cayleyAngle`!
  let N_bad : Set ℝ :=
    {θ ∈ Ioo (0 : ℝ) (2 * π) | ¬ (∀ (w : ℝ → ℂ) (C : ℝ), 1 ≤ C →
      (∀ᶠ y in 𝓝[>] (0 : ℝ), ‖w y‖ < 1 ∧ ‖Complex.exp ((θ : ℂ) * Complex.I) - w y‖ ≤ C * (1 - ‖w y‖)) →
      Tendsto (fun y => 1 - ‖w y‖) (𝓝[>] 0) (𝓝[>] 0) →
      Tendsto (fun y => diskPoissonIntegral H_inf (w y)) (𝓝[>] 0) (𝓝 (H_inf θ)))} ∪
    {θ ∈ Ioc (0 : ℝ) (2 * π) | H_inf θ = 1}
  have hN_bad_null : volume N_bad = 0 := by
    refine measure_union_null ?_ hne1_null
    have h1 := ae_iff.mp hfatou
    rw [Measure.restrict_apply' measurableSet_Ioo] at h1
    convert h1 using 2
    ext θ
    simp [Set.mem_inter_iff, and_comm]
  have hpre_null := volume_preimage_cayleyAngle_eq_zero hN_bad_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpre_null] with lam hlam_good
  have hθ_mem : cayleyAngle lam ∈ Ioo (0 : ℝ) (2 * π) := cayleyAngle_mem_Ioo lam
  have hθ_not_bad : cayleyAngle lam ∉ N_bad := hlam_good
  have hθ_ne1 : H_inf (cayleyAngle lam) ≠ 1 := fun h1 =>
    hθ_not_bad (Or.inr ⟨⟨hθ_mem.1, hθ_mem.2.le⟩, h1⟩)
  have hθ_fatou : ∀ (w : ℝ → ℂ) (C : ℝ), 1 ≤ C →
      (∀ᶠ y in 𝓝[>] (0 : ℝ), ‖w y‖ < 1 ∧ ‖Complex.exp ((cayleyAngle lam : ℂ) * Complex.I) - w y‖ ≤ C * (1 - ‖w y‖)) →
      Tendsto (fun y => 1 - ‖w y‖) (𝓝[>] 0) (𝓝[>] 0) →
      Tendsto (fun y => diskPoissonIntegral H_inf (w y)) (𝓝[>] 0) (𝓝 (H_inf (cayleyAngle lam))) := by
    by_contra hnot
    exact hθ_not_bad (Or.inl ⟨hθ_mem, hnot⟩)
  -- Apply non-tangential Fatou along `w y := ((lam + y I) - I) / ((lam + y I) + I)` with `C = 2`!
  let wy : ℝ → ℂ := fun y =>
    (((lam : ℂ) + (y : ℂ) * Complex.I) - Complex.I) / (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I)
  have hwy_den : ∀ y : ℝ, 0 < y → ((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I ≠ 0 := fun y hy h0 => by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add, Complex.zero_im] at him
    linarith
  have hwy_norm_sq : ∀ y : ℝ, 0 < y →
      ‖wy y‖ ^ 2 = (lam ^ 2 + (y - 1) ^ 2) / (lam ^ 2 + (y + 1) ^ 2) := fun y hy => by
    dsimp only [wy]
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    ring
  have hwy_lt1 : ∀ y : ℝ, 0 < y → ‖wy y‖ < 1 := fun y hy => by
    have hsq : ‖wy y‖ ^ 2 < 1 ^ 2 := by
      rw [hwy_norm_sq y hy, one_pow, div_lt_one (by positivity : 0 < lam ^ 2 + (y + 1) ^ 2)]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hwy_nt : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      ‖wy y‖ < 1 ∧ ‖Complex.exp ((cayleyAngle lam : ℂ) * Complex.I) - wy y‖ ≤ 2 * (1 - ‖wy y‖) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y ⟨hy0, hy1⟩
    refine ⟨hwy_lt1 y hy0, ?_⟩
    have h1_lt : ‖wy y‖ < 1 := hwy_lt1 y hy0
    have hsub_eq : Complex.exp ((cayleyAngle lam : ℂ) * Complex.I) - wy y =
        (2 * (y : ℂ)) / (((lam : ℂ) + Complex.I) * (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I)) := by
      rw [exp_cayleyAngle_eq lam]
      dsimp only [wy]
      have hd1 : (lam : ℂ) + Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this
      have hd2 := hwy_den y hy0
      rw [div_sub_div _ _ hd1 hd2]
      congr 1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-2 * (y : ℂ)) * hI2
    have hnorm_sub : ‖Complex.exp ((cayleyAngle lam : ℂ) * Complex.I) - wy y‖ =
        (2 * y) / (Real.sqrt (lam ^ 2 + 1) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2)) := by
      rw [hsub_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy0]
      have hn1 : ‖(lam : ℂ) + Complex.I‖ = Real.sqrt (lam ^ 2 + 1) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have hn2 : ‖((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I‖ = Real.sqrt (lam ^ 2 + (y + 1) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        congr 1; ring
      rw [hn1, hn2]
    have h1_sub_ge : (2 * y) / (lam ^ 2 + (y + 1) ^ 2) ≤ 1 - ‖wy y‖ := by
      have h12 : 1 - ‖wy y‖ ^ 2 = (4 * y) / (lam ^ 2 + (y + 1) ^ 2) := by
        rw [hwy_norm_sq y hy0]
        have hne : lam ^ 2 + (y + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      have hfac : 1 - ‖wy y‖ ^ 2 = (1 + ‖wy y‖) * (1 - ‖wy y‖) := by ring
      have hle2 : 1 + ‖wy y‖ ≤ 2 := by linarith
      have h2x : 2 * ((2 * y) / (lam ^ 2 + (y + 1) ^ 2)) = (4 * y) / (lam ^ 2 + (y + 1) ^ 2) := by ring
      nlinarith [sub_pos.mpr h1_lt, h2x]
    have hratio : Real.sqrt (lam ^ 2 + (y + 1) ^ 2) ≤ 2 * Real.sqrt (lam ^ 2 + 1) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    rw [hnorm_sub]
    have hstep : (2 * y) / (Real.sqrt (lam ^ 2 + 1) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2)) ≤
        2 * ((2 * y) / (lam ^ 2 + (y + 1) ^ 2)) := by
      have hs1 : 0 < Real.sqrt (lam ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs2 : 0 < Real.sqrt (lam ^ 2 + (y + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : Real.sqrt (lam ^ 2 + (y + 1) ^ 2) ^ 2 = lam ^ 2 + (y + 1) ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hs1 hs2) (by positivity)]
      have hmul_hr : (2 * y) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) ^ 2 ≤
          2 * (2 * y) * (Real.sqrt (lam ^ 2 + 1) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2)) := by
        have hpos_m : 0 < (2 * y) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) := mul_pos (by linarith) hs2
        have hmul := mul_le_mul_of_nonneg_left hratio hpos_m.le
        linarith [show (2 * y) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) =
          (2 * y) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) ^ 2 by ring,
          show (2 * y) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2) * (2 * Real.sqrt (lam ^ 2 + 1)) =
          2 * (2 * y) * (Real.sqrt (lam ^ 2 + 1) * Real.sqrt (lam ^ 2 + (y + 1) ^ 2)) by ring]
      rwa [hsq2] at hmul_hr
    linarith
  have hwy_1sub_tend : Tendsto (fun y : ℝ => 1 - ‖wy y‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) => sub_pos.mpr (hwy_lt1 y hy))
    have hcont : ContinuousAt (fun y : ℝ => 1 - ‖wy y‖) 0 := by
      dsimp only [wy]
      have hd0 : ((lam : ℂ) + (0 : ℝ) * Complex.I) + Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this
      fun_prop (disch := assumption)
    have h0 : 1 - ‖wy 0‖ = 0 := by
      have hsq : ‖wy 0‖ ^ 2 = 1 := by
        dsimp only [wy]
        rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.sub_re, Complex.ofReal_re,
          Complex.I_re, sub_zero, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub,
          Complex.add_re, Complex.add_im, zero_add, neg_mul, mul_one]
        have hne : lam * lam + 1 ≠ 0 := by nlinarith [mul_self_nonneg lam]
        field_simp [hne]
      have h1 : ‖wy 0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      linarith
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  have hH_tend : Tendsto (fun y : ℝ => H (wy y)) (𝓝[>] 0) (𝓝 (H_inf (cayleyAngle lam))) := by
    have ht := hθ_fatou wy 2 (by norm_num) hwy_nt hwy_1sub_tend
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (hrepr (wy y) (by simpa [Metric.mem_ball] using hwy_lt1 y hy)).symm
  -- Invert Cayley transform: `M (lam + y I) = I * (1 + H (wy y)) / (1 - H (wy y))`
  have hψ_wy : ∀ y : ℝ, 0 < y → ψ (wy y) = (lam : ℂ) + (y : ℂ) * Complex.I := fun y hy => by
    dsimp only [ψ, wy]
    have hd := hwy_den y hy
    have h1sub : 1 - (((lam : ℂ) + (y : ℂ) * Complex.I) - Complex.I) /
        (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I) =
        (2 * Complex.I) / (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I) := by
      field_simp [hd]; ring
    have h1add : 1 + (((lam : ℂ) + (y : ℂ) * Complex.I) - Complex.I) /
        (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I) =
        (2 * ((lam : ℂ) + (y : ℂ) * Complex.I)) / (((lam : ℂ) + (y : ℂ) * Complex.I) + Complex.I) := by
      field_simp [hd]; ring
    rw [h1add, h1sub]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hd, h2I]
    have hd' : (lam : ℂ) + Complex.I * (y : ℂ) + Complex.I ≠ 0 := by
      simpa [mul_comm Complex.I] using hd
    rw [mul_div_cancel_right₀ _ hd']
  have hM_eq_cayley : ∀ y : ℝ, 0 < y →
      M ((lam : ℂ) + (y : ℂ) * Complex.I) = Complex.I * (1 + H (wy y)) / (1 - H (wy y)) := fun y hy => by
    have hwy_ball : wy y ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hwy_lt1 y hy
    have hden_M := hMψ_ne (wy y) hwy_ball
    rw [hψ_wy y hy] at hden_M
    dsimp only [H]
    rw [hψ_wy y hy]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hden_M, h2I]
    ring
  refine ⟨Complex.I * (1 + H_inf (cayleyAngle lam)) / (1 - H_inf (cayleyAngle lam)), ?_⟩
  have hden_lim : 1 - H_inf (cayleyAngle lam) ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_ne1)
  have hlim : Tendsto (fun y : ℝ => Complex.I * (1 + H (wy y)) / (1 - H (wy y))) (𝓝[>] 0)
      (𝓝 (Complex.I * (1 + H_inf (cayleyAngle lam)) / (1 - H_inf (cayleyAngle lam)))) :=
    ((tendsto_const_nhds.add hH_tend).const_mul Complex.I).div (tendsto_const_nhds.sub hH_tend) hden_lim
  exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) => (hM_eq_cayley y hy).symm)

/-- **A.E. Finite Vertical Limit of the Real Part of the Borel Transform (Pure Stock Mathlib)**:
For ANY finite Borel measure `μ : Measure ℝ`, for Lebesgue-a.e. `lam : ℝ`, there exists `m : ℝ` such that
`(∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ).re → m` as `y ↓ 0`. -/
theorem borelTransform_re_tendsto_finite_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ (lam : ℝ) ∂(volume : Measure ℝ),
      ∃ m : ℝ, Tendsto (fun y : ℝ =>
        (∫ t : ℝ, ((t : ℂ) - ((lam : ℂ) + (y : ℂ) * Complex.I))⁻¹ ∂μ).re) (𝓝[>] 0) (𝓝 m) := by
  filter_upwards [borelTransform_tendsto_finite_ae μ] with lam ⟨L, hL⟩
  exact ⟨L.re, Complex.continuous_re.continuousAt.tendsto.comp hL⟩

end ComplexBorelBoundaryLimit

end

end BackwardError
