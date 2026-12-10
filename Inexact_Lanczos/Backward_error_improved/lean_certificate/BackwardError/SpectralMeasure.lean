module

public import BackwardError.ChannelModel
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Borel Spectral Measures of Bounded Self-Adjoint Operators via CFC and Riesz–Markov–Kakutani

For any bounded self-adjoint operator `T : H →L[ℂ] H` on a complex Hilbert space `H` and any vector
`φ : H`, this module constructs the exact compactly supported finite regular Borel spectral measure
`spectralMeasure T hT φ : Measure ℝ` using Mathlib's continuous functional calculus (`cfc`) on the
`C*`-algebra `H →L[ℂ] H` together with the real Riesz–Markov–Kakutani theorem
(`RealRMK.rieszMeasure`), proving:

- `spectralMeasure_support_subset`: `spectralMeasure T hT φ (Set.Icc (-‖T‖) ‖T‖)ᶜ = 0`;
- `spectralMeasure_isFiniteMeasure` and `spectralMeasure_univ`: total mass `‖φ‖ ^ 2`;
- `spectralMeasure_integral_eq`: `∫ t, f t ∂(spectralMeasure T hT φ) = (⟪φ, cfc f T φ⟫_ℂ).re`
  for every continuous `f : ℝ → ℝ`;
- `spectralMeasure_resolvent_eq`: exact Borel/Stieltjes transform identity
  `⟪φ, R φ⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure T hT φ)` for every `z ∈ ℂ` with
  `z.im ≠ 0` and resolvent `R` of `T - z • 1`;
- `spectralMeasure_aeval_norm_sq`: exact polynomial norm identity
  `‖Polynomial.aeval T p φ‖ ^ 2 = ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂(spectralMeasure T hT φ)`
  for every `p : Polynomial ℂ`;
- `spectralMeasure_singular_of_mem_purePoint`: every `φ ∈ purePointSubspace T` has a purely
  countable-support spectral measure, hence `spectralMeasure T hT φ ⟂ₘ volume` and
  `(spectralMeasure T hT φ).rnDeriv volume =ᵐ[volume] 0`;
- `not_mem_purePoint_and_nontermination_of_ac_pos`: positive Lebesgue measure of
  `{lam : ℝ | 0 < ((spectralMeasure T hT φ).rnDeriv volume lam).toReal}` implies
  `φ ∉ purePointSubspace T`, `∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0`, and
  `LinearIndependent ℂ (fun n : ℕ => (T ^ n) φ)`;
- `mem_purePointSubspace_of_finite_invariant_subspace` and
  `mem_purePointSubspace_of_orbit_subset_finite`: any vector contained in a finite-dimensional
  `T`-invariant subspace (in particular, any vector whose Krylov orbit `{(T ^ n) φ}` stays inside
  a finite-dimensional subspace `W`) lies in `purePointSubspace T`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal CompactlySupported Topology ComplexConjugate
open MeasureTheory ContinuousLinearMap Filter Set CompactlySupportedContinuousMap

namespace BackwardError

noncomputable section

section SpectralMeasureCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Piecewise-linear compactly supported bump function `ℝ → ℝ` equal to `1` on `[-R, R]`,
vanishing outside `[-(R + 1), R + 1]`, and valued in `[0, 1]`. -/
def bumpFun (R : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |t|))

lemma bumpFun_continuous (R : ℝ) : Continuous (bumpFun R) := by
  unfold bumpFun; fun_prop

lemma bumpFun_nonneg (R t : ℝ) : 0 ≤ bumpFun R t := le_max_left _ _

lemma bumpFun_le_one (R t : ℝ) : bumpFun R t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma bumpFun_eq_one_of_abs_le {R t : ℝ} (ht : |t| ≤ R) : bumpFun R t = 1 := by
  unfold bumpFun
  have h1 : 1 ≤ R + 1 - |t| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma bumpFun_eq_zero_of_abs_ge {R t : ℝ} (ht : R + 1 ≤ |t|) : bumpFun R t = 0 := by
  unfold bumpFun
  have h1 : R + 1 - |t| ≤ 0 := by linarith
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma bumpFun_hasCompactSupport {R : ℝ} (hR : 0 ≤ R) : HasCompactSupport (bumpFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  have habs : R + 1 ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith : t < 0)]; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ t)]; linarith
  exact ht (bumpFun_eq_zero_of_abs_ge habs)

/-- Compactly supported continuous bump function `C_c(ℝ, ℝ)` equal to `1` on `[-R, R]`. -/
def bumpCc {R : ℝ} (hR : 0 ≤ R) : C_c(ℝ, ℝ) :=
  ⟨⟨bumpFun R, bumpFun_continuous R⟩, bumpFun_hasCompactSupport hR⟩

/-- For any bounded operator `T : H →L[ℂ] H`, `spectrum ℝ T ⊆ [-‖T‖, ‖T‖]`. -/
lemma realSpectrum_subset_Icc_norm (T : H →L[ℂ] H) :
    spectrum ℝ T ⊆ Set.Icc (-‖T‖) ‖T‖ := by
  intro t ht
  have h1 : ‖t‖ ≤ ‖T‖ * ‖(1 : H →L[ℂ] H)‖ := spectrum.norm_le_norm_mul_of_mem ht
  have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hle : |t| ≤ ‖T‖ := by
    rw [← Real.norm_eq_abs]
    exact h1.trans (by nlinarith [norm_nonneg T])
  exact abs_le.mp hle

/-- In the `C*`-algebra `H →L[ℂ] H`, `star S` is the Hilbert-space adjoint `S†`, so
`IsSelfAdjoint S` implies `⟪φ, S φ⟫_ℂ` is real (`(⟪φ, S φ⟫_ℂ).im = 0`). -/
lemma inner_self_im_eq_zero_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (φ : H) :
    (⟪φ, S φ⟫_ℂ).im = 0 := by
  have hsym : ⟪S φ, φ⟫_ℂ = ⟪φ, S φ⟫_ℂ := by
    calc ⟪S φ, φ⟫_ℂ = ⟪φ, ContinuousLinearMap.adjoint S φ⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right S φ φ).symm
      _ = ⟪φ, S φ⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
  have hconj : starRingEnd ℂ ⟪φ, S φ⟫_ℂ = ⟪φ, S φ⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  exact Complex.conj_eq_iff_im.mp hconj

lemma inner_self_eq_re_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (φ : H) :
    ⟪φ, S φ⟫_ℂ = ((⟪φ, S φ⟫_ℂ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using inner_self_im_eq_zero_of_isSelfAdjoint hS φ

/-- For any self-adjoint `T : H →L[ℂ] H` and nonnegative continuous `f : ℝ → ℝ`,
`⟪φ, cfc f T φ⟫_ℂ` equals `‖cfc (sqrt ∘ f) T φ‖ ^ 2`, in particular its real part is nonnegative. -/
lemma inner_cfc_nonneg_eq_norm_sq (T : H →L[ℂ] H) (_hT : IsSelfAdjoint T) (φ : H)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ t : ℝ, 0 ≤ f t) :
    (⟪φ, cfc f T φ⟫_ℂ).re = ‖cfc (fun t => Real.sqrt (f t)) T φ‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.sqrt (f t)
  have hg : Continuous g := Real.continuous_sqrt.comp hf
  have hmul : cfc f T = cfc g T * cfc g T := by
    rw [← cfc_mul g g T hg.continuousOn hg.continuousOn]
    refine cfc_congr fun t _ => ?_
    dsimp only [g]
    exact (Real.mul_self_sqrt (hnn t)).symm
  have hg_sa : IsSelfAdjoint (cfc g T) := cfc_predicate g T
  have hinner : ⟪φ, cfc f T φ⟫_ℂ = ⟪cfc g T φ, cfc g T φ⟫_ℂ := by
    rw [hmul]
    change ⟪φ, cfc g T (cfc g T φ)⟫_ℂ = _
    calc ⟪φ, cfc g T (cfc g T φ)⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint (cfc g T) φ, cfc g T φ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (cfc g T) (cfc g T φ) φ).symm
      _ = ⟪cfc g T φ, cfc g T φ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hg_sa.star_eq]
  rw [hinner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Positive `ℝ`-linear functional `f ↦ (⟪φ, cfc f T φ⟫_ℂ).re` on `C_c(ℝ, ℝ)`. -/
def spectralFunctional (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (⟪φ, cfc (f : ℝ → ℝ) T φ⟫_ℂ).re
  map_add' f g := by
    have hadd : cfc (fun t => (f + g) t) T = cfc (f : ℝ → ℝ) T + cfc (g : ℝ → ℝ) T :=
      cfc_add (a := T) (f := (f : ℝ → ℝ)) (g := (g : ℝ → ℝ))
        f.continuous.continuousOn g.continuous.continuousOn
    change (⟪φ, cfc (fun t => (f + g) t) T φ⟫_ℂ).re = _
    rw [hadd, _root_.add_apply, inner_add_right, Complex.add_re]
  map_smul' c f := by
    have hsmul : cfc (fun t => (c • f) t) T = c • cfc (f : ℝ → ℝ) T :=
      cfc_smul (a := T) (f := (f : ℝ → ℝ)) c f.continuous.continuousOn
    change (⟪φ, cfc (fun t => (c • f) t) T φ⟫_ℂ).re = _
    rw [hsmul, _root_.smul_apply]
    have hre : (⟪φ, c • cfc (f : ℝ → ℝ) T φ⟫_ℂ).re = c * (⟪φ, cfc (f : ℝ → ℝ) T φ⟫_ℂ).re := by
      rw [show c • cfc (f : ℝ → ℝ) T φ = (c : ℂ) • cfc (f : ℝ → ℝ) T φ from
          (algebraMap_smul ℂ c (cfc (f : ℝ → ℝ) T φ)).symm, inner_smul_right]
      simp [Complex.mul_re]
    simpa only [RingHom.id_apply, smul_eq_mul] using hre
  monotone' f g hfg := by
    have hsub : cfc (fun t => g t - f t) T = cfc (g : ℝ → ℝ) T - cfc (f : ℝ → ℝ) T :=
      cfc_sub (a := T) (f := (g : ℝ → ℝ)) (g := (f : ℝ → ℝ))
        g.continuous.continuousOn f.continuous.continuousOn
    have hcont_sub : Continuous (fun t : ℝ => g t - f t) := by fun_prop
    have hnn : 0 ≤ (⟪φ, cfc (fun t => g t - f t) T φ⟫_ℂ).re := by
      rw [inner_cfc_nonneg_eq_norm_sq T hT φ hcont_sub (fun t => sub_nonneg.mpr (hfg t))]
      exact sq_nonneg _
    rw [hsub, _root_.sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith

/-- The exact regular Borel spectral measure `ν_φ` of a bounded self-adjoint operator
`T : H →L[ℂ] H` at `φ : H`, constructed via `cfc` and `RealRMK.rieszMeasure`. -/
def spectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) : Measure ℝ :=
  RealRMK.rieszMeasure (spectralFunctional T hT φ)

instance spectralMeasure_regular (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    (spectralMeasure T hT φ).Regular := by
  unfold spectralMeasure; infer_instance

lemma spectralMeasure_integral_cc (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) (f : C_c(ℝ, ℝ)) :
    ∫ t : ℝ, f t ∂(spectralMeasure T hT φ) = (⟪φ, cfc (f : ℝ → ℝ) T φ⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (spectralFunctional T hT φ) f

/-- **Compact support containment**: `spectralMeasure T hT φ` is supported inside `[-‖T‖, ‖T‖]`. -/
theorem spectralMeasure_support_subset (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    spectralMeasure T hT φ (Set.Icc (-‖T‖) ‖T‖)ᶜ = 0 := by
  set U : Set ℝ := (Set.Icc (-‖T‖) ‖T‖)ᶜ
  have hU_open : IsOpen U := isClosed_Icc.isOpen_compl
  have hK_zero : ∀ K : Set ℝ, K ⊆ U → IsCompact K → spectralMeasure T hT φ K = 0 := by
    intro K hKU hK
    obtain ⟨f0, hf1, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU_open hKU
    let f : C_c(ℝ, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hcfc0 : cfc (f : ℝ → ℝ) T = 0 := by
      rw [← cfc_zero (R := ℝ) (a := T)]
      refine cfc_congr fun t ht => ?_
      have ht_icc : t ∈ Set.Icc (-‖T‖) ‖T‖ := realSpectrum_subset_Icc_norm T ht
      have ht_not : t ∉ tsupport (f : ℝ → ℝ) := fun hmem => (hf3.1 hmem) ht_icc
      exact image_eq_zero_of_notMem_tsupport ht_not
    have hle : spectralMeasure T hT φ K ≤ ENNReal.ofReal (spectralFunctional T hT φ f) :=
      RealRMK.rieszMeasure_le_of_eq_one (spectralFunctional T hT φ) (fun t => (hf3.2 t).1) hK hf1
    have hval0 : spectralFunctional T hT φ f = 0 := by
      change (⟪φ, cfc (f : ℝ → ℝ) T φ⟫_ℂ).re = 0
      rw [hcfc0, _root_.zero_apply, inner_zero_right, Complex.zero_re]
    rw [hval0, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle bot_le
  have hreg := (spectralMeasure_regular T hT φ).innerRegular
  rw [hreg.measure_eq_iSup hU_open]
  exact le_antisymm (iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => (hK_zero K hKU hK).le)
    bot_le

/-- **Total mass and finiteness**: `spectralMeasure T hT φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2)`. -/
theorem spectralMeasure_univ (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    spectralMeasure T hT φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  set K : Set ℝ := Set.Icc (-‖T‖) ‖T‖
  have hcompl : spectralMeasure T hT φ Kᶜ = 0 := spectralMeasure_support_subset T hT φ
  have huniv_eq : spectralMeasure T hT φ Set.univ = spectralMeasure T hT φ K := by
    have hpart := measure_add_measure_compl (μ := spectralMeasure T hT φ) (s := K) measurableSet_Icc
    rw [hcompl, add_zero] at hpart
    exact hpart.symm
  have hcfc_bump : cfc (bumpCc (norm_nonneg T) : ℝ → ℝ) T = 1 := by
    rw [← cfc_one (R := ℝ) (a := T)]
    refine cfc_congr fun t ht => ?_
    have ht_icc := realSpectrum_subset_Icc_norm T ht
    exact bumpFun_eq_one_of_abs_le (abs_le.mpr ht_icc)
  have hval_bump : spectralFunctional T hT φ (bumpCc (norm_nonneg T)) = ‖φ‖ ^ 2 := by
    change (⟪φ, cfc (bumpCc (norm_nonneg T) : ℝ → ℝ) T φ⟫_ℂ).re = ‖φ‖ ^ 2
    rw [hcfc_bump, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hle : spectralMeasure T hT φ K ≤ ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [← hval_bump]
    refine RealRMK.rieszMeasure_le_of_eq_one (spectralFunctional T hT φ)
      (fun t => bumpFun_nonneg ‖T‖ t) isCompact_Icc fun t ht => ?_
    exact bumpFun_eq_one_of_abs_le (abs_le.mpr ht)
  have hfin : IsFiniteMeasure (spectralMeasure T hT φ) :=
    ⟨by rw [huniv_eq]; exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  have hae : (fun t : ℝ => bumpCc (norm_nonneg T) t) =ᵐ[spectralMeasure T hT φ] (fun _ => (1 : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl] with t ht
    rw [mem_compl_iff, not_not] at ht
    exact bumpFun_eq_one_of_abs_le (abs_le.mpr ht)
  have hint := spectralMeasure_integral_cc T hT φ (bumpCc (norm_nonneg T))
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def] at hint
  have hre : (spectralMeasure T hT φ Set.univ).toReal = ‖φ‖ ^ 2 := by
    change (spectralMeasure T hT φ Set.univ).toReal = spectralFunctional T hT φ (bumpCc (norm_nonneg T)) at hint
    rw [hint, hval_bump]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spectralMeasure T hT φ) Set.univ), hre]

instance spectralMeasure_isFiniteMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H) :
    IsFiniteMeasure (spectralMeasure T hT φ) :=
  ⟨by rw [spectralMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- **Continuous-function integration identity**: for EVERY continuous `f : ℝ → ℝ`,
`∫ t, f t ∂(spectralMeasure T hT φ) = (⟪φ, cfc f T φ⟫_ℂ).re` and `f` is integrable. -/
theorem spectralMeasure_integral_eq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (spectralMeasure T hT φ) ∧
    ∫ t : ℝ, f t ∂(spectralMeasure T hT φ) = (⟪φ, cfc f T φ⟫_ℂ).re := by
  let g : C_c(ℝ, ℝ) :=
    ⟨⟨fun t => bumpFun ‖T‖ t * f t, (bumpFun_continuous ‖T‖).mul hf⟩,
      (bumpFun_hasCompactSupport (norm_nonneg T)).mul_right⟩
  have hcompl := spectralMeasure_support_subset T hT φ
  have hae : (fun t : ℝ => g t) =ᵐ[spectralMeasure T hT φ] f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl] with t ht
    rw [mem_compl_iff, not_not] at ht
    change bumpFun ‖T‖ t * f t = f t
    rw [bumpFun_eq_one_of_abs_le (abs_le.mpr ht), one_mul]
  have hint_g : Integrable (g : ℝ → ℝ) (spectralMeasure T hT φ) := g.integrable
  have hint_f : Integrable f (spectralMeasure T hT φ) := hint_g.congr hae
  have hcfc_eq : cfc (g : ℝ → ℝ) T = cfc f T := by
    refine cfc_congr fun t ht => ?_
    have ht_icc := realSpectrum_subset_Icc_norm T ht
    change bumpFun ‖T‖ t * f t = f t
    rw [bumpFun_eq_one_of_abs_le (abs_le.mpr ht_icc), one_mul]
  have heq : ∫ t : ℝ, f t ∂(spectralMeasure T hT φ) = (⟪φ, cfc f T φ⟫_ℂ).re := by
    rw [← integral_congr_ae hae, spectralMeasure_integral_cc T hT φ g, hcfc_eq]
  exact ⟨hint_f, heq⟩

/-- **Exact Resolvent Borel-Transform Identity**:
For ANY `z : ℂ` with `z.im ≠ 0` and resolvent `R : H →L[ℂ] H` (`(T - z • 1).comp R = 1`),
`⟪φ, R φ⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure T hT φ)`. -/
theorem spectralMeasure_resolvent_eq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H)
    {z : ℂ} (hz : z.im ≠ 0) {R : H →L[ℂ] H}
    (hR : (T - z • (1 : H →L[ℂ] H)).comp R = 1) :
    ⟪φ, R φ⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure T hT φ) := by
  let a : ℝ := z.re
  let b : ℝ := z.im
  let denom : ℝ → ℝ := fun t => (t - a) ^ 2 + b ^ 2
  have hden_pos : ∀ t : ℝ, 0 < denom t := fun t => by
    dsimp only [denom]; positivity
  let r_z : ℝ → ℝ := fun t => (t - a) / denom t
  let s_z : ℝ → ℝ := fun t => b / denom t
  have hr_cont : Continuous r_z := by
    unfold r_z denom; exact (continuous_id.sub continuous_const).div (by fun_prop) (fun t => (hden_pos t).ne')
  have hs_cont : Continuous s_z := by
    unfold s_z denom; exact continuous_const.div (by fun_prop) (fun t => (hden_pos t).ne')
  let R_cfc : H →L[ℂ] H := cfc r_z T + Complex.I • cfc s_z T
  have hT_sub_z : T - z • (1 : H →L[ℂ] H) =
      cfc (fun t : ℝ => t - a) T - (b • Complex.I) • (1 : H →L[ℂ] H) := by
    have hz_eq : z = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hcfc_ta : cfc (fun t : ℝ => t - a) T = T - (a : ℂ) • (1 : H →L[ℂ] H) := by
      rw [cfc_sub (fun t : ℝ => t) (fun _ : ℝ => a) T continuous_id.continuousOn
        continuous_const.continuousOn, cfc_id' ℝ T, cfc_const a T]
      ext x
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hcfc_ta, hz_eq, add_smul, Complex.real_smul, sub_add_eq_sub_sub]
  have hleft_inv : (T - z • (1 : H →L[ℂ] H)) * R_cfc = 1 := by
    have hmul1 : cfc (fun t : ℝ => t - a) T * cfc r_z T +
        b • cfc s_z T = 1 := by
      have hc1 : Continuous (fun t : ℝ => (t - a) * r_z t) :=
        (continuous_id.sub continuous_const).mul hr_cont
      have hc2 : Continuous (fun t : ℝ => b • s_z t) := by fun_prop
      rw [← cfc_mul (a := T) (f := fun t : ℝ => t - a) (g := r_z)
        (continuous_id.sub continuous_const).continuousOn hr_cont.continuousOn,
        ← cfc_smul (a := T) (f := s_z) b hs_cont.continuousOn,
        ← cfc_add (a := T) (f := fun t : ℝ => (t - a) * r_z t) (g := fun t : ℝ => b • s_z t)
          hc1.continuousOn hc2.continuousOn,
        ← cfc_one (R := ℝ) (a := T)]
      refine cfc_congr fun t _ => ?_
      dsimp only [r_z, s_z, denom, smul_eq_mul]
      simp only [Pi.one_apply]
      have hd : (t - a) ^ 2 + b ^ 2 ≠ 0 := (hden_pos t).ne'
      field_simp [hd]
    have hmul2 : cfc (fun t : ℝ => t - a) T * cfc s_z T -
        b • cfc r_z T = 0 := by
      have hc1 : Continuous (fun t : ℝ => (t - a) * s_z t) :=
        (continuous_id.sub continuous_const).mul hs_cont
      have hc2 : Continuous (fun t : ℝ => b • r_z t) := by fun_prop
      rw [← cfc_mul (a := T) (f := fun t : ℝ => t - a) (g := s_z)
        (continuous_id.sub continuous_const).continuousOn hs_cont.continuousOn,
        ← cfc_smul (a := T) (f := r_z) b hr_cont.continuousOn,
        ← cfc_sub (a := T) (f := fun t : ℝ => (t - a) * s_z t) (g := fun t : ℝ => b • r_z t)
          hc1.continuousOn hc2.continuousOn,
        ← cfc_zero (R := ℝ) (a := T)]
      refine cfc_congr fun t _ => ?_
      dsimp only [r_z, s_z, denom, smul_eq_mul]
      simp only [Pi.zero_apply]
      have hd : (t - a) ^ 2 + b ^ 2 ≠ 0 := (hden_pos t).ne'
      field_simp [hd]
      ring
    rw [hT_sub_z]
    dsimp only [R_cfc]
    have hexpand : (cfc (fun t : ℝ => t - a) T - (b • Complex.I) • (1 : H →L[ℂ] H)) *
        (cfc r_z T + Complex.I • cfc s_z T) =
        (cfc (fun t : ℝ => t - a) T * cfc r_z T + b • cfc s_z T) +
        Complex.I • (cfc (fun t : ℝ => t - a) T * cfc s_z T - b • cfc r_z T) := by
      have hIb : Complex.I * ((b : ℂ) * Complex.I) = -(b : ℂ) := by
        rw [mul_comm (b : ℂ) Complex.I, ← mul_assoc, Complex.I_mul_I]; ring
      have hb_smul : ∀ S : H →L[ℂ] H, (b : ℂ) • S = b • S := fun S =>
        algebraMap_smul ℂ b S
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, Complex.real_smul,
        smul_sub, smul_smul, hIb, neg_smul, sub_neg_eq_add, hb_smul]
      rw [show Complex.I • (b • cfc r_z T) = ((b : ℂ) * Complex.I) • cfc r_z T by
        rw [← hb_smul, smul_smul, mul_comm]]
      abel
    rw [hexpand, hmul1, hmul2, smul_zero, add_zero]
  -- Uniqueness of inverse for `T - z • 1`: since `T - z • 1` is a unit (`IsUnit`), `R = R_cfc`.
  have hT_symm : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
  have hunit := complex_selfAdj_isUnit_of_im_ne_zero hT_symm hz
  obtain ⟨U, hU⟩ := hunit
  have hR_eq : R = R_cfc := by
    have hmul_eq : (↑U : H →L[ℂ] H) * R = (↑U : H →L[ℂ] H) * R_cfc := by
      rw [hU, hleft_inv]; exact hR
    calc R = (↑U⁻¹ : H →L[ℂ] H) * ((↑U : H →L[ℂ] H) * R) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑U⁻¹ : H →L[ℂ] H) * ((↑U : H →L[ℂ] H) * R_cfc) := by rw [hmul_eq]
      _ = R_cfc := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hR_eq]
  dsimp only [R_cfc]
  rw [_root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right]
  have hr_int := spectralMeasure_integral_eq T hT φ hr_cont
  have hs_int := spectralMeasure_integral_eq T hT φ hs_cont
  have hr_real := inner_self_eq_re_of_isSelfAdjoint (cfc_predicate r_z T) φ
  have hs_real := inner_self_eq_re_of_isSelfAdjoint (cfc_predicate s_z T) φ
  rw [hr_real, hs_real, ← hr_int.2, ← hs_int.2]
  have hpt : ∀ t : ℝ, ((t : ℂ) - z)⁻¹ = (r_z t : ℂ) + Complex.I * (s_z t : ℂ) := fun t => by
    have hne : (t : ℂ) - z ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
      exact hz him
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, zero_mul, sub_zero, one_mul, zero_add, zero_sub, Complex.one_re]
      dsimp only [r_z, s_z, denom, a, b]
      have hd : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 := (hden_pos t).ne'
      field_simp [hd]
      ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re,
        Complex.sub_re, zero_mul, sub_zero, one_mul, zero_add, zero_sub, Complex.one_im]
      dsimp only [r_z, s_z, denom, a, b]
      have hd : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 := (hden_pos t).ne'
      field_simp [hd]
      ring
  simp_rw [hpt]
  symm
  have hrC : Integrable (fun t : ℝ => (r_z t : ℂ)) (spectralMeasure T hT φ) := hr_int.1.ofReal
  have hsC : Integrable (fun t : ℝ => Complex.I * (s_z t : ℂ)) (spectralMeasure T hT φ) :=
    hs_int.1.ofReal.const_mul Complex.I
  rw [integral_add hrC hsC, integral_const_mul]
  have h1 := Complex.ofRealCLM.integral_comp_comm hr_int.1
  have h2 := Complex.ofRealCLM.integral_comp_comm hs_int.1
  simpa [Complex.ofRealCLM_apply] using congrArg₂ (fun x y => x + Complex.I * y) h1 h2

/-- Helper: `cfc (fun t => p.eval t) T = Polynomial.aeval T p` for real polynomials `p`. -/
lemma cfc_realPoly_eq_aeval (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (p : Polynomial ℝ) :
    cfc (fun t : ℝ => p.eval t) T = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hp : Continuous (fun t : ℝ => p.eval t) := p.continuous
    have hq : Continuous (fun t : ℝ => q.eval t) := q.continuous
    simp only [map_add]
    have hfun : (fun t : ℝ => (p + q).eval t) = (fun t : ℝ => p.eval t + q.eval t) := by
      ext t; exact Polynomial.eval_add
    rw [hfun, cfc_add (a := T) (f := fun t => p.eval t) (g := fun t => q.eval t)
      hp.continuousOn hq.continuousOn, ihp, ihq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial]
    have hpow : Continuous (fun t : ℝ => t ^ n) := continuous_pow n
    have hfun : (fun t : ℝ => (Polynomial.monomial n c).eval t) = (fun t : ℝ => c • (t ^ n)) := by
      ext t; simp [Polynomial.eval_monomial, smul_eq_mul]
    rw [hfun, cfc_smul (a := T) (f := fun t : ℝ => t ^ n) c hpow.continuousOn,
      cfc_pow_id (R := ℝ) T n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **Exact Polynomial Norm Identity**:
For every complex polynomial `p : Polynomial ℂ`,
`‖Polynomial.aeval T p φ‖ ^ 2 = ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂(spectralMeasure T hT φ)`. -/
theorem spectralMeasure_aeval_norm_sq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (φ : H)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval T p φ‖ ^ 2 =
      ∫ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 ∂(spectralMeasure T hT φ) := by
  let pRe : Polynomial ℝ := ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).re
  let pIm : Polynomial ℝ := ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im
  have hp_eval : ∀ t : ℝ,
      p.eval (t : ℂ) = ((pRe.eval t : ℝ) : ℂ) + Complex.I * ((pIm.eval t : ℝ) : ℂ) := by
    intro t
    have hre_eval : pRe.eval t = ∑ k ∈ p.support, (p.coeff k).re * t ^ k := by
      change (Polynomial.evalRingHom t) pRe = _
      dsimp only [pRe]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]
    have him_eval : pIm.eval t = ∑ k ∈ p.support, (p.coeff k).im * t ^ k := by
      change (Polynomial.evalRingHom t) pIm = _
      dsimp only [pIm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]
    have hp_sum : p.eval (t : ℂ) = ∑ k ∈ p.support, p.coeff k * (t : ℂ) ^ k := by
      conv_lhs => rw [p.as_sum_support]
      change (Polynomial.evalRingHom (t : ℂ)) (∑ k ∈ p.support, Polynomial.monomial k (p.coeff k)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_monomial]
    rw [hp_sum, hre_eval, him_eval, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    have hc : p.coeff k = ((p.coeff k).re : ℂ) + Complex.I * ((p.coeff k).im : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (p.coeff k)).symm
    conv_lhs => rw [hc]
    ring
  have hp_aeval : Polynomial.aeval T p =
      cfc (fun t : ℝ => pRe.eval t) T + Complex.I • cfc (fun t : ℝ => pIm.eval t) T := by
    rw [cfc_realPoly_eq_aeval T hT pRe, cfc_realPoly_eq_aeval T hT pIm]
    conv_lhs => rw [p.as_sum_support]
    dsimp only [pRe, pIm]
    rw [map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.aeval_monomial]
    have hc : p.coeff k = ((p.coeff k).re : ℂ) + Complex.I * ((p.coeff k).im : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (p.coeff k)).symm
    have hsm : ∀ r : ℝ, (algebraMap ℝ (H →L[ℂ] H) r) * T ^ k = (r : ℂ) • T ^ k := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      ext x; simp
    rw [hsm, hsm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul]
  have hp_norm_sq : ∀ t : ℝ, ‖p.eval (t : ℂ)‖ ^ 2 = (pRe.eval t) ^ 2 + (pIm.eval t) ^ 2 := by
    intro t
    rw [hp_eval t, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]
  let A_re : H →L[ℂ] H := cfc (fun t : ℝ => pRe.eval t) T
  let A_im : H →L[ℂ] H := cfc (fun t : ℝ => pIm.eval t) T
  have hre_sa : IsSelfAdjoint A_re := cfc_predicate _ T
  have him_sa : IsSelfAdjoint A_im := cfc_predicate _ T
  have hcomm : A_re * A_im = A_im * A_re := cfc_commute_cfc _ _ T
  have hstar_mul : star (Polynomial.aeval T p) * Polynomial.aeval T p =
      A_re * A_re + A_im * A_im := by
    rw [hp_aeval]
    change star (A_re + Complex.I • A_im) * (A_re + Complex.I • A_im) = A_re * A_re + A_im * A_im
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hre_sa.star_eq, him_sa.star_eq]
    have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (A_re + (-Complex.I) • A_im) * (A_re + Complex.I • A_im)
        = A_re * A_re + Complex.I • (A_re * A_im) + (-Complex.I) • (A_im * A_re) +
            (Complex.I * (-Complex.I)) • (A_im * A_im) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
      _ = A_re * A_re + A_im * A_im := by
          rw [hcomm, hI2, one_smul, neg_smul]; abel
  have hcfc_sq : A_re * A_re + A_im * A_im =
      cfc (fun t : ℝ => (pRe.eval t) ^ 2 + (pIm.eval t) ^ 2) T := by
    have h1 : A_re * A_re = cfc (fun t : ℝ => (pRe.eval t) ^ 2) T := by
      dsimp only [A_re]
      rw [← cfc_mul (a := T) (f := fun t => pRe.eval t) (g := fun t => pRe.eval t)
        pRe.continuous.continuousOn pRe.continuous.continuousOn]
      exact cfc_congr fun t _ => (sq _).symm
    have h2 : A_im * A_im = cfc (fun t : ℝ => (pIm.eval t) ^ 2) T := by
      dsimp only [A_im]
      rw [← cfc_mul (a := T) (f := fun t => pIm.eval t) (g := fun t => pIm.eval t)
        pIm.continuous.continuousOn pIm.continuous.continuousOn]
      exact cfc_congr fun t _ => (sq _).symm
    rw [h1, h2, ← cfc_add (a := T) (f := fun t => (pRe.eval t) ^ 2) (g := fun t => (pIm.eval t) ^ 2)
      (pRe.continuous.pow 2).continuousOn (pIm.continuous.pow 2).continuousOn]
  have hnorm_inner : ‖Polynomial.aeval T p φ‖ ^ 2 =
      (⟪φ, (star (Polynomial.aeval T p) * Polynomial.aeval T p) φ⟫_ℂ).re := by
    have h1 : ⟪Polynomial.aeval T p φ, Polynomial.aeval T p φ⟫_ℂ =
        ⟪φ, (star (Polynomial.aeval T p) * Polynomial.aeval T p) φ⟫_ℂ := by
      change _ = ⟪φ, (ContinuousLinearMap.adjoint (Polynomial.aeval T p)) (Polynomial.aeval T p φ)⟫_ℂ
      exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    rw [← h1, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hnorm_inner, hstar_mul, hcfc_sq]
  have hcont : Continuous (fun t : ℝ => (pRe.eval t) ^ 2 + (pIm.eval t) ^ 2) :=
    (pRe.continuous.pow 2).add (pIm.continuous.pow 2)
  rw [← (spectralMeasure_integral_eq T hT φ hcont).2]
  simp_rw [hp_norm_sq]

/-- The pure-point subspace `H_pp(T)` of a bounded self-adjoint operator `T : H →L[ℂ] H`:
the closed linear span of all real eigenvectors of `T`. -/
def purePointSubspace (T : H →L[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ {v : H | ∃ lam : ℝ, T v = (lam : ℂ) • v}).topologicalClosure

/-- Key 5-line algebraic annihilation lemma: if `T v = lam • v` and `g : ℝ → ℝ` is continuous and
vanishes on an open neighborhood `U` of `lam`, then `cfc g T v = 0`. -/
lemma cfc_apply_eigenvector_eq_zero_of_eventually_zero (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {v : H} {lam : ℝ} (hv : T v = (lam : ℂ) • v) {g : ℝ → ℝ} (hg : Continuous g)
    {U : Set ℝ} (hU : IsOpen U) (hlam : lam ∈ U) (hgU : ∀ t ∈ U, g t = 0) :
    cfc g T v = 0 := by
  let h : ℝ → ℝ := fun t => if t = lam then 0 else g t / (t - lam)
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = lam
    · subst ht
      have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hlam] with s hs
        dsimp only [h]
        split_ifs with hst
        · rfl
        · rw [hgU s hs, zero_div]
      exact continuousAt_const.congr hev.symm
    · have hev : h =ᶠ[𝓝 t] fun s => g s / (s - lam) := by
        filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds (by simpa using ht)] with s hs
        have hne : s ≠ lam := by simpa using hs
        simp [h, hne]
      have hca : ContinuousAt (fun s => g s / (s - lam)) t :=
        hg.continuousAt.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht)
      exact hca.congr hev.symm
  have hfac : ∀ t : ℝ, g t = h t * (t - lam) := fun t => by
    dsimp only [h]
    split_ifs with ht
    · subst ht; simp [hgU t hlam]
    · exact (div_mul_cancel₀ (g t) (sub_ne_zero.mpr ht)).symm
  have hcfc_eq : cfc g T = cfc h T * cfc (fun t : ℝ => t - lam) T := by
    rw [← cfc_mul h (fun t : ℝ => t - lam) T hh_cont.continuousOn
      (continuous_id.sub continuous_const).continuousOn]
    exact cfc_congr fun t _ => hfac t
  have hT_sub : cfc (fun t : ℝ => t - lam) T v = 0 := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ : ℝ => lam) T continuous_id.continuousOn
      continuous_const.continuousOn, cfc_id' ℝ T, cfc_const lam T]
    change T v - (Algebra.algebraMap ℝ (H →L[ℂ] H) lam) v = 0
    rw [hv, Algebra.algebraMap_eq_smul_one]
    simp
  rw [hcfc_eq]
  change cfc h T (cfc (fun t : ℝ => t - lam) T v) = 0
  rw [hT_sub, map_zero]

/-- Every element of the linear span of eigenvectors lies in a finite-eigenvalue span. -/
lemma mem_span_eigenvectors_exists_finset (T : H →L[ℂ] H) {u : H}
    (hu : u ∈ Submodule.span ℂ {v : H | ∃ lam : ℝ, T v = (lam : ℂ) • v}) :
    ∃ (S : Finset ℝ), ∀ {g : ℝ → ℝ}, Continuous g →
      (∀ lam ∈ S, ∃ U : Set ℝ, IsOpen U ∧ lam ∈ U ∧ ∀ t ∈ U, g t = 0) →
      ∀ (_hT : IsSelfAdjoint T), cfc g T u = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨lam, hlam⟩ := hv
    refine ⟨{lam}, fun hg hloc hT => ?_⟩
    obtain ⟨U, hU, hmem, hgU⟩ := hloc lam (Finset.mem_singleton_self lam)
    exact cfc_apply_eigenvector_eq_zero_of_eventually_zero T hT hlam hg hU hmem hgU
  | zero =>
    exact ⟨∅, fun _ _ _ => map_zero _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Sx, hSx⟩ := ihx
    obtain ⟨Sy, hSy⟩ := ihy
    classical
    refine ⟨Sx ∪ Sy, fun hg hloc hT => ?_⟩
    rw [map_add,
      hSx hg (fun lam h => hloc lam (Finset.mem_union_left Sy h)) hT,
      hSy hg (fun lam h => hloc lam (Finset.mem_union_right Sx h)) hT, add_zero]
  | smul c x _ ihx =>
    obtain ⟨Sx, hSx⟩ := ihx
    refine ⟨Sx, fun hg hloc hT => ?_⟩
    rw [map_smul, hSx hg hloc hT, smul_zero]

/-- **Pure-Point Spectral Singularity Theorem**:
Every vector `φ ∈ purePointSubspace T` has spectral measure concentrated on a countable set of
Lebesgue measure zero, hence `spectralMeasure T hT φ ⟂ₘ volume` and
`(spectralMeasure T hT φ).rnDeriv volume =ᵐ[volume] 0`. -/
theorem spectralMeasure_singular_of_mem_purePoint (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {φ : H} (hφ : φ ∈ purePointSubspace T) :
    spectralMeasure T hT φ ⟂ₘ volume ∧
    (spectralMeasure T hT φ).rnDeriv volume =ᵐ[volume] 0 := by
  have happrox : ∀ n : ℕ, ∃ u ∈ Submodule.span ℂ {v : H | ∃ lam : ℝ, T v = (lam : ℂ) • v},
      ‖φ - u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hcl : φ ∈ closure (Submodule.span ℂ {v : H | ∃ lam : ℝ, T v = (lam : ℂ) • v} : Set H) := hφ
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) hpos
    exact ⟨u, hu, by rwa [dist_eq_norm] at hdist⟩
  choose u hu_mem hu_dist using happrox
  choose S hS using fun n => mem_span_eigenvectors_exists_finset T (hu_mem n)
  let Sall : Set ℝ := ⋃ n : ℕ, (S n : Set ℝ)
  have hSall_meas : MeasurableSet Sall :=
    MeasurableSet.iUnion fun n => (S n).finite_toSet.measurableSet
  have hSall_vol : volume Sall = 0 :=
    (Set.countable_iUnion fun n => (S n).countable_toSet).measure_zero volume
  have hbound : ∀ n : ℕ, spectralMeasure T hT φ (S n : Set ℝ)ᶜ ≤
      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) := by
    intro n
    have hopen : IsOpen (S n : Set ℝ)ᶜ := (S n).finite_toSet.isClosed.isOpen_compl
    have hK_le : ∀ K : Set ℝ, K ⊆ (S n : Set ℝ)ᶜ → IsCompact K →
        spectralMeasure T hT φ K ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) := by
      intro K hKU hK
      obtain ⟨f0, hf1, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hopen hKU
      let f : C_c(ℝ, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
      let g : ℝ → ℝ := fun t => Real.sqrt (f t)
      have hg_cont : Continuous g := Real.continuous_sqrt.comp f.continuous
      have hgu : cfc g T (u n) = 0 := by
        refine hS n hg_cont ?_ hT
        intro lam hlam
        refine ⟨(tsupport (f : ℝ → ℝ))ᶜ, (isClosed_tsupport (f : ℝ → ℝ)).isOpen_compl, ?_,
          fun t ht => ?_⟩
        · exact fun hmem => (hf3.1 hmem) hlam
        · dsimp only [g]
          rw [image_eq_zero_of_notMem_tsupport ht, Real.sqrt_zero]
      have hg_eq : cfc g T φ = cfc g T (φ - u n) := by
        rw [map_sub, hgu, sub_zero]
      have hf_cont : Continuous (f : ℝ → ℝ) := f.continuous
      have hval_le : spectralFunctional T hT φ f ≤ ‖φ - u n‖ ^ 2 := by
        change (⟪φ, cfc (f : ℝ → ℝ) T φ⟫_ℂ).re ≤ ‖φ - u n‖ ^ 2
        rw [inner_cfc_nonneg_eq_norm_sq T hT φ hf_cont (fun t => (hf3.2 t).1), hg_eq,
          ← inner_cfc_nonneg_eq_norm_sq T hT (φ - u n) hf_cont (fun t => (hf3.2 t).1),
          ← spectralMeasure_integral_cc T hT (φ - u n) f]
        calc ∫ t : ℝ, f t ∂(spectralMeasure T hT (φ - u n))
            ≤ ∫ _ : ℝ, (1 : ℝ) ∂(spectralMeasure T hT (φ - u n)) :=
              integral_mono f.integrable (integrable_const 1) fun t => (hf3.2 t).2
          _ = (spectralMeasure T hT (φ - u n) Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
          _ = ‖φ - u n‖ ^ 2 := by
              rw [spectralMeasure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]
      calc spectralMeasure T hT φ K
          ≤ ENNReal.ofReal (spectralFunctional T hT φ f) :=
            RealRMK.rieszMeasure_le_of_eq_one (spectralFunctional T hT φ) (fun t => (hf3.2 t).1) hK hf1
        _ ≤ ENNReal.ofReal (‖φ - u n‖ ^ 2) := ENNReal.ofReal_le_ofReal hval_le
        _ ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hu_dist n).le 2)
    rw [(spectralMeasure_regular T hT φ).innerRegular.measure_eq_iSup hopen]
    refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => hK_le K hKU hK
  have hSall_compl_zero : spectralMeasure T hT φ Sallᶜ = 0 := by
    have hle_all : ∀ n : ℕ, spectralMeasure T hT φ Sallᶜ ≤
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) := fun n =>
      (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion (fun k => (S k : Set ℝ)) n))).trans
        (hbound n)
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.pow 2
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_all)) bot_le
  have hsing : spectralMeasure T hT φ ⟂ₘ volume :=
    ⟨Sallᶜ, hSall_meas.compl, hSall_compl_zero, by simpa using hSall_vol⟩
  exact ⟨hsing, hsing.rnDeriv_ae_eq_zero⟩

/-- **Pure-Point Exclusion and Exact Lanczos Nontermination from Positive AC Density**:
If `spectralMeasure T hT φ` has positive Lebesgue AC density on a set of positive Lebesgue measure,
then:
1. `φ ∉ purePointSubspace T`;
2. `∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0`;
3. `LinearIndependent ℂ (fun n : ℕ => (T ^ n) φ)`. -/
theorem not_mem_purePoint_and_nontermination_of_ac_pos (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (φ : H)
    (hac : 0 < volume {lam : ℝ | 0 < ((spectralMeasure T hT φ).rnDeriv volume lam).toReal}) :
    φ ∉ purePointSubspace T ∧
    (∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0) ∧
    LinearIndependent ℂ (fun n : ℕ => (T ^ n) φ) := by
  set ν := spectralMeasure T hT φ
  have hnot_pp : φ ∉ purePointSubspace T := by
    intro hmem
    have hae0 := (spectralMeasure_singular_of_mem_purePoint T hT hmem).2
    have hsub : {lam : ℝ | 0 < (ν.rnDeriv volume lam).toReal} ⊆
        {lam : ℝ | ν.rnDeriv volume lam ≠ 0} := fun lam hlam h0 => by
      simp [h0] at hlam
    have hzero : volume {lam : ℝ | 0 < (ν.rnDeriv volume lam).toReal} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae0)
    exact hac.ne' hzero
  have hpoly : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval T p φ ≠ 0 := by
    intro p hp h0
    have hnorm0 : ‖Polynomial.aeval T p φ‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [spectralMeasure_aeval_norm_sq T hT φ p] at hnorm0
    have hint_p : Integrable (fun t : ℝ => ‖p.eval (t : ℂ)‖ ^ 2) ν :=
      (spectralMeasure_integral_eq T hT φ ((p.continuous.comp Complex.continuous_ofReal).norm.pow 2)).1
    have hae_ν : ∀ᵐ (t : ℝ) ∂ν, ‖p.eval (t : ℂ)‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hint_p).mp hnorm0
    have hae_vol : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
        ν.rnDeriv volume t ≠ 0 → ‖p.eval (t : ℂ)‖ ^ 2 = 0 :=
      Measure.ae_rnDeriv_ne_zero_imp_of_ae (volume : Measure ℝ) hae_ν
    -- The set of real roots of `p ≠ 0` is finite, hence Lebesgue-null
    have hroots_null : (volume : Measure ℝ) {t : ℝ | p.eval (t : ℂ) = 0} = 0 := by
      have hfin : Set.Finite {t : ℝ | p.eval (t : ℂ) = 0} := by
        have hsub : {t : ℝ | p.eval (t : ℂ) = 0} ⊆
            (Complex.ofReal) ⁻¹' (p.roots.toFinset : Set ℂ) := by
          intro t ht
          simp only [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
          exact ht
        exact ((p.roots.toFinset.finite_toSet).preimage Complex.ofReal_injective.injOn).subset hsub
      exact hfin.countable.measure_zero volume
    have hpos_null : (volume : Measure ℝ) {lam : ℝ | 0 < (ν.rnDeriv volume lam).toReal} = 0 := by
      have hae_not : ∀ᵐ t ∂(volume : Measure ℝ), ¬ (0 < (ν.rnDeriv volume t).toReal) := by
        filter_upwards [hae_vol, measure_eq_zero_iff_ae_notMem.mp hroots_null] with t ht hnotroot hpos
        have hne0 : ν.rnDeriv volume t ≠ 0 := by
          intro h0'; simp [h0'] at hpos
        have hsq0 := ht hne0
        have hp0 : p.eval (t : ℂ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        exact hnotroot hp0
      simpa only [not_not] using ae_iff.mp hae_not
    exact hac.ne' hpos_null
  have hli : LinearIndependent ℂ (fun n : ℕ => (T ^ n) φ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let p : Polynomial ℂ := ∑ k ∈ s, Polynomial.monomial k (g k)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc : (Polynomial.lcoeff ℂ i) p = 0 := by rw [hp0, map_zero]
      dsimp only [p] at hc
      rw [map_sum] at hc
      have hterm : ∀ k ∈ s, (Polynomial.lcoeff ℂ i) (Polynomial.monomial k (g k)) =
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
          _root_.smul_apply]
      rw [Finset.sum_congr rfl hterm, hsum]
    exact hpoly p hp_ne haeval
  exact ⟨hnot_pp, hpoly, hli⟩

/-- **Finite-Dimensional Invariant Subspace Pure-Point Membership**:
If `T : H →L[ℂ] H` is bounded self-adjoint and `K : Submodule ℂ H` is a finite-dimensional
`T`-invariant subspace, then `K ≤ purePointSubspace T` (every `φ ∈ K` is a finite linear
combination of real eigenvectors of `T`). -/
theorem mem_purePointSubspace_of_finite_invariant_subspace (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (K : Submodule ℂ H) [Module.Finite ℂ K]
    (hK_inv : ∀ x ∈ K, T x ∈ K) {φ : H} (hφ : φ ∈ K) :
    φ ∈ purePointSubspace T := by
  have hT_inner : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := fun x y => by
    have h := ContinuousLinearMap.adjoint_inner_right T x y
    have hadj : ContinuousLinearMap.adjoint T = T := hT
    rw [hadj] at h
    exact h.symm
  let TK : K →ₗ[ℂ] K := T.toLinearMap.restrict hK_inv
  have hTK_symm : TK.IsSymmetric := fun x y => hT_inner x.1 y.1
  let d : ℕ := Module.finrank ℂ K
  let b := hTK_symm.eigenvectorBasis (rfl : Module.finrank ℂ K = d)
  have hφ_eq : (⟨φ, hφ⟩ : K) = ∑ i : Fin d, ⟪b i, (⟨φ, hφ⟩ : K)⟫_ℂ • b i :=
    (b.sum_repr' ⟨φ, hφ⟩).symm
  have hφ_H : φ = ∑ i : Fin d, ⟪b i, (⟨φ, hφ⟩ : K)⟫_ℂ • ((b i : K) : H) := by
    have h := congrArg Subtype.val hφ_eq
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  have hspan : φ ∈ Submodule.span ℂ {v : H | ∃ lam : ℝ, T v = (lam : ℂ) • v} := by
    rw [hφ_H]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨hTK_symm.eigenvalues (rfl : Module.finrank ℂ K = d) i, ?_⟩
    have heig := hTK_symm.apply_eigenvectorBasis (rfl : Module.finrank ℂ K = d) i
    have hval := congrArg Subtype.val heig
    change T ((b i : K) : H) = hTK_symm.eigenvalues (rfl : Module.finrank ℂ K = d) i • ((b i : K) : H) at hval
    rw [← Complex.coe_smul] at hval
    exact hval
  exact Submodule.le_topologicalClosure _ hspan

/-- **Finite-Orbit Krylov Pure-Point Membership**:
If `T : H →L[ℂ] H` is bounded self-adjoint and the entire Krylov orbit `{(T ^ n) φ : n ∈ ℕ}` lies
inside some finite-dimensional subspace `W : Submodule ℂ H`, then `φ ∈ purePointSubspace T`. -/
theorem mem_purePointSubspace_of_orbit_subset_finite (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {φ : H} {W : Submodule ℂ H} [Module.Finite ℂ W]
    (horbit : ∀ n : ℕ, (T ^ n) φ ∈ W) :
    φ ∈ purePointSubspace T := by
  let K : Submodule ℂ H := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) φ)
  have hKW : K ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact horbit n
  have : Module.Finite ℂ K :=
    Module.Finite.of_injective (Submodule.inclusion hKW) (Submodule.inclusion_injective hKW)
  have hK_inv : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨n, rfl⟩
      refine Submodule.subset_span ⟨n + 1, ?_⟩
      dsimp only
      rw [pow_succ']
      rfl
    | zero => rw [map_zero]; exact K.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact K.add_mem ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact K.smul_mem c ihx
  have hφK : φ ∈ K := Submodule.subset_span ⟨0, by simp⟩
  exact mem_purePointSubspace_of_finite_invariant_subspace T hT K hK_inv hφK

end SpectralMeasureCore

end

end BackwardError
