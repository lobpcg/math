import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace Saddle.ContinuousMultiplier

abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev H := Lp ℂ 2 μ

private theorem on_interval : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=(1:ℝ)))] with x hx
  exact ⟨hx.1.le,hx.2.le⟩

private theorem bounded_mem {f : ℝ → ℂ} (hm : Measurable f) (hc : ContinuousOn f (Icc 0 1)) :
    MemLp f ⊤ μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc.norm
  apply memLp_top_of_bound hm.aestronglyMeasurable C
  filter_upwards [on_interval] with x hx
  exact hC ⟨x,hx,rfl⟩

def mulOp (f : ℝ → ℂ) (hf : MemLp f ⊤ μ) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hf.toLp f)

theorem mulOp_ae (f : ℝ → ℂ) (hf : MemLp f ⊤ μ) (u : H) :
    mulOp f hf u =ᵐ[μ] fun x => f x * u x := by
  unfold mulOp
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) (hf.toLp f) u,
    hf.coeFn_toLp] with x ha hb
  simpa [hb] using ha

def op (f : ℝ → ℂ) (hf : Continuous f) : H →L[ℂ] H :=
  mulOp f (bounded_mem hf.measurable hf.continuousOn)

theorem op_ae (f : ℝ → ℂ) (hf : Continuous f) (u : H) :
    op f hf u =ᵐ[μ] fun x => f x * u x := mulOp_ae _ _ _

private def shift (f : ℝ → ℂ) (hf : Continuous f) (s : ℂ) : H →L[ℂ] H :=
  algebraMap ℂ (H →L[ℂ] H) s - op f hf

private theorem shift_ae (f : ℝ → ℂ) (hf : Continuous f) (s : ℂ) (u : H) :
    shift f hf s u =ᵐ[μ] fun x => (s-f x)*u x := by
  change (s • u - op f hf u : H) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (s • u) (op f hf u),Lp.coeFn_smul s u,op_ae f hf u] with x ha hb hc
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ha hb
  rw [ha,hb,hc]; ring

private theorem outside {f : ℝ → ℂ} (hf : Continuous f) {s : ℂ}
    (hs : s ∉ f '' Icc 0 1) : s ∉ spectrum ℂ (op f hf) := by
  let g := fun x => (s-f x)⁻¹
  have hn : ∀ x ∈ Icc (0:ℝ) 1, s-f x ≠ 0 := by
    intro x hx he; apply hs; exact ⟨x,hx,(sub_eq_zero.mp he).symm⟩
  have hg : MemLp g ⊤ μ := bounded_mem (by dsimp [g]; fun_prop)
    ((continuousOn_const.sub hf.continuousOn).inv₀ hn)
  rw [spectrum.notMem_iff]
  change IsUnit (shift f hf s)
  apply isUnit_iff_exists.mpr
  refine ⟨mulOp g hg,?_,?_⟩
  · ext u
    change shift f hf s (mulOp g hg u) =ᵐ[μ] u
    filter_upwards [shift_ae f hf s (mulOp g hg u),mulOp_ae g hg u,on_interval] with x ha hb hx
    rw [ha,hb]; dsimp [g]; field_simp [hn x hx]
  · ext u
    change mulOp g hg (shift f hf s u) =ᵐ[μ] u
    filter_upwards [mulOp_ae g hg (shift f hf s u),shift_ae f hf s u,on_interval] with x ha hb hx
    rw [ha,hb]; dsimp [g]; field_simp [hn x hx]

private theorem local_witness {f : ℝ → ℂ} (hf : Continuous f) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : H, 0 < ‖u‖ ∧ ‖shift f hf (f a) u‖ ≤ δ*‖u‖ := by
  let U := f ⁻¹' Metric.ball (f a) δ
  let S := U ∩ Ioo (0:ℝ) 1
  have hU : IsOpen U := Metric.isOpen_ball.preimage hf
  have hS : IsOpen S := hU.inter isOpen_Ioo
  have hne : S.Nonempty := by
    have hcl : a ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ha
    apply (mem_closure_iff.mp hcl) U hU
    change f a ∈ Metric.ball (f a) δ
    exact Metric.mem_ball_self hδ
  have hm : μ S = volume S := by
    rw [Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr (show S ⊆ Ioo 0 1 from inter_subset_right)]
  have hpos : μ S ≠ 0 := hm ▸ (hS.measure_pos volume hne).ne'
  have hfin : μ S ≠ ⊤ := by
    rw [hm]; apply ne_top_of_le_ne_top _ (measure_mono (show S ⊆ Ioo (0:ℝ) 1 from inter_subset_right))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let u : H := indicatorConstLp 2 hS.measurableSet hfin (1:ℂ)
  refine ⟨u,?_,?_⟩
  · dsimp [u]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,measureReal_def]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos hfin) _
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [shift_ae f hf (f a) u,indicatorConstLp_coeFn (p:=2) (hs:=hS.measurableSet)
      (hμs:=hfin) (c:=(1:ℂ))] with x hs hu
    change u x = _ at hu
    rw [hs,hu]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, mul_one,norm_one,mul_one]
      have hh : dist (f x) (f a) < δ := hx.1
      simpa [dist_eq_norm, norm_sub_rev] using hh.le
    · simp [Set.indicator_of_notMem hx]

theorem spectrum_eq_image (f : ℝ → ℂ) (hf : Continuous f) :
    spectrum ℂ (op f hf) = f '' Icc (0:ℝ) 1 := by
  ext s
  constructor
  · intro h; by_contra hn
    exact outside hf hn h
  · rintro ⟨x,hx,rfl⟩
    rw [spectrum.mem_iff]
    change ¬IsUnit (shift f hf (f x))
    rintro ⟨U,hU⟩
    let T : H →L[ℂ] H := ↑U⁻¹
    have hT : T * shift f hf (f x) = 1 := by rw [←hU]; exact U.inv_mul
    have hp : 0 < ‖T‖+1 := by positivity
    obtain ⟨u,hu,hsmall⟩ := local_witness hf hx (inv_pos.mpr hp)
    have hid : T (shift f hf (f x) u) = u := congrArg (fun (L : H →L[ℂ] H) => L u) hT
    have hm := T.le_opNorm (shift f hf (f x) u)
    rw [hid] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg T))
    have hc : ‖T‖*(‖T‖+1)⁻¹ < 1 := by
      rw [←div_eq_mul_inv,div_lt_one hp]; linarith
    exact (not_lt_of_ge hh) (by simpa [mul_assoc] using mul_lt_mul_of_pos_right hc hu)

def coefficient (J x : ℝ) : ℂ := (↑(1+(J-1)*x) : ℂ)

theorem coefficient_continuous (J : ℝ) : Continuous (coefficient J) := by unfold coefficient; fun_prop

def TJ (J : ℝ) : H →L[ℂ] H := op (coefficient J) (coefficient_continuous J)

theorem multiplier_spectrum {J : ℝ} (hJ : 1 < J) :
    spectrum ℂ (TJ J) = Complex.ofReal '' Icc 1 J := by
  rw [TJ,spectrum_eq_image]
  ext s
  constructor
  · rintro ⟨x,⟨hl,hr⟩,rfl⟩
    refine ⟨1+(J-1)*x,⟨?_,?_⟩,rfl⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hJ.le) hl]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hJ.le) (sub_nonneg.mpr hr)]
  · rintro ⟨t,⟨ht,htJ⟩,rfl⟩
    refine ⟨(t-1)/(J-1),⟨div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hJ.le),?_⟩,?_⟩
    · rw [div_le_one (by linarith : 0<J-1)]; linarith
    · unfold coefficient
      congr 1
      field_simp [show J-1 ≠ 0 by linarith]; ring

theorem no_eigenvectors {J : ℝ} (hJ : 1 < J) (s : ℂ) (u : H)
    (he : TJ J u = s • u) : u=0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  let a := (s.re-1)/(J-1)
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]; simpa only [not_not,Set.ofPred_eq_eq_singleton] using (Real.volume_singleton (a:=a))
  have h2 := ae_restrict_of_ae (s:=Ioo 0 1) h1
  have he' := (Lp.ext_iff.mp he)
  filter_upwards [h2,he',op_ae (coefficient J) (coefficient_continuous J) u,Lp.coeFn_smul s u]
    with x hx heq hop hsm
  change u x = 0
  change (TJ J u) x = _ at hop
  rw [hop,hsm] at heq
  change coefficient J x*u x = s*u x at heq
  apply (mul_eq_zero.mp (show (coefficient J x-s)*u x=0 by rw [sub_mul,heq,sub_self])).resolve_left
  intro hh; apply hx
  have hr := congrArg Complex.re (sub_eq_zero.mp hh)
  change 1+(J-1)*x = s.re at hr
  apply (eq_div_iff (show J-1 ≠ 0 by linarith)).2
  linarith


theorem multiplier_selfAdjoint (J : ℝ) : IsSelfAdjoint (TJ J) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [op_ae (coefficient J) (coefficient_continuous J) u,
    op_ae (coefficient J) (coefficient_continuous J) v] with x hu hv
  change inner ℂ ((TJ J u) x) (v x) = inner ℂ (u x) ((TJ J v) x)
  change (TJ J u) x = _ at hu
  change (TJ J v) x = _ at hv
  rw [hu,hv,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  simp only [coefficient,Complex.conj_ofReal]
  ring

/-- Every point of the segment belongs to the continuous spectrum in the
    sense of an injective shifted operator with dense, nonsurjective range. -/
theorem continuous_spectrum {J s : ℝ} (hJ : 1 < J) (hs : s ∈ Icc 1 J) :
    let L : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) (s:ℂ) - TJ J
    Function.Injective L ∧ DenseRange L ∧ ¬Function.Surjective L := by
  let L : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) (s:ℂ) - TJ J
  change Function.Injective L ∧ DenseRange L ∧ ¬Function.Surjective L
  have hker : L.ker=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    change (s:ℂ) • u - TJ J u = 0 at hu
    exact no_eigenvectors hJ s u (sub_eq_zero.mp hu).symm
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp hker
  have hself : IsSelfAdjoint L := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ ((s:ℂ) • u - TJ J u) v = inner ℂ u ((s:ℂ) • v - TJ J v)
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    exact congrArg (fun z : ℂ => (s:ℂ)*inner ℂ u v - z)
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (multiplier_selfAdjoint J)) u v)
  have hr : L.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,L.orthogonal_range,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hself,hker]
  refine ⟨hi,?_,?_⟩
  · change Dense (L.range : Set H)
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,hr,Submodule.top_coe]
  · intro hsur
    have hspec : (s:ℂ) ∈ spectrum ℂ (TJ J) := by rw [multiplier_spectrum hJ]; exact ⟨s,hs,rfl⟩
    exact (spectrum.mem_iff.mp hspec) (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi, hsur⟩)

end Saddle.ContinuousMultiplier
