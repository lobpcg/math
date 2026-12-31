import Saddle.LawResolvent

namespace VectorLaw
open Saddle Set MeasureTheory ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem resolventIntegral (A : H →L[ℝ] H) (ha : A.IsPositive)
    {M : ℝ} (hM : 0 < M) (hmax : ‖A‖ ≤ M) (x : H) (hx : ‖x‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 M)ᶜ = 0)
    (htail : Tail A ha x μ M) {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    (y : H) (hy : d • y + s • A y = x) :
    inner ℝ y x = ∫ w, (d + s*w)⁻¹ ∂μ := by
  let F := sample_nonnegativeCuts A ha
  let E := powerThresholdSpace A
  let (t : ℝ) : CompleteSpace (E t) := powerThreshold_complete A ha t
  let P := fun t => (E t).starProjection
  let m (t : ℝ) := μ.real (Icc t M)
  let f (t : ℝ) := (d + s*t)⁻¹
  let J (t : ℝ) := ∫ w in Icc t M, f w ∂μ
  obtain ⟨R,hR,hL⟩ := shifted_positive_inverse A ha hd hs.le
  let K (t : ℝ) := inner ℝ (R (P t x)) (P t x)
  have mass {t : ℝ} (ht : t ∈ Icc 0 M) : m t = ‖P t x‖^2 :=
    atNode A ha x hx μ hsupp htail ht
  have comm {t : ℝ} (ht : 0 ≤ t) (z : H) : P t (A z) = A (P t z) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact F.invariant t ht _ ((E t).orthogonalProjectionOnto z).property
    intro w hw
    rw [←map_sub]
    exact (ha.isSymmetric _ _).trans ((E t).starProjection_inner_eq_zero z _ (F.invariant t ht _ hw))
  have inv {t : ℝ} (ht : 0 ≤ t) (z : H) : P t (R z) = R (P t z) := by
    have hh := congrArg (P t) (hR z)
    rw [map_add,map_smul,map_smul,comm ht] at hh
    rw [← hh,hL]
  have upper {t : ℝ} (ht : 0 ≤ t) (z : H) (hz : z ∈ E t) :
      inner ℝ (R z) z ≤ f t*‖z‖^2 := by
    have h : R z ∈ E t := Submodule.starProjection_eq_self_iff.mp (by
      change P t (R z) = R z
      rw [inv ht]; exact congrArg R (Submodule.starProjection_eq_self_iff.mpr hz))
    exact inverseHigh A hd hs ht z _ (hR z) (F.high t ht _ h)
  have endpt : K M = J M := by
    have top : J M = f M * m M := by
      have he : EqOn f (fun _ => f M) (Icc M M) := by
        intro w hw
        rw [le_antisymm hw.2 hw.1]
      unfold J
      rw [setIntegral_congr_fun measurableSet_Icc he,setIntegral_const,smul_eq_mul,mul_comm]
    rw [top,mass ⟨hM.le,le_rfl⟩]
    refine le_antisymm (upper hM.le _ ((E M).orthogonalProjectionOnto x).property)
      (inverseLow A ha hd hs hM.le _ _ (hR _) ?_)
    exact (form_global_upper A _).trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  have step (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ M) :
      |K u-J u-(K v-J v)| ≤ s/(d*d) * (v-u) * (m u-m v) := by
    have hv0 := hu.trans huv.le
    have nest : E v ≤ E u := F.nested u hu v hv0 huv.le
    have sel : P v (P u x) = P v x := nested_proj _ _ nest x
    let z := P u x-P v x
    have hz : z ∈ E u := (E u).sub_mem ((E u).orthogonalProjectionOnto x).property
      (nest ((E v).orthogonalProjectionOnto x).property)
    have hperp : z ∈ (E v)ᗮ := by
      have hh : P u x-P v (P u x) ∈ (E v)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      rwa [sel] at hh
    have split := split_inner (E v) (R (P u x)) (P u x)
    change inner ℝ (R (P u x)-P v (R (P u x))) (P u x-P v (P u x)) +
      inner ℝ (P v (R (P u x))) (P v (P u x)) = _ at split
    rw [inv hv0,sel,←map_sub] at split
    have sq := split_inner (E v) (P u x) (P u x)
    change inner ℝ (P u x-P v (P u x)) (P u x-P v (P u x)) +
      inner ℝ (P v (P u x)) (P v (P u x)) = inner ℝ (P u x) (P u x) at sq
    simp only [sel,real_inner_self_eq_norm_sq] at sq
    have he : m u-m v = ‖z‖^2 := by
      rw [mass ⟨hu,huv.le.trans hv⟩,mass ⟨hv0,hv⟩]
      exact sub_eq_of_eq_add sq.symm
    have hform : K u-K v = inner ℝ (R z) z := sub_eq_of_eq_add split.symm
    obtain ⟨hl,hr⟩ := scalarBand μ hd hs hu huv hv
    change f v*(m u-m v) ≤ J u-J v at hl
    change J u-J v ≤ f u*(m u-m v) at hr
    rw [show K u-J u-(K v-J v) = K u-K v-(J u-J v) by ring,hform]
    refine matchedForms ?_ ?_ hl hr ?_
    · rw [he]
      exact inverseLow A ha hd hs hv0 z _ (hR z) (powerThreshold_low_form A ha hv0 z hperp)
    · rw [he];exact upper hu z hz
    rw [←sub_mul,he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hh : f u - f v = (s/((d+s*u)*(d+s*v)))*(v-u) := by
      unfold f
      have hvp : 0 < d+s*v := by positivity
      have hup : 0 < d+s*u := by positivity
      field_simp;ring
    rw [hh]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hs.le (by positivity) ?_) (sub_nonneg.mpr huv.le)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) hd.le (by positivity)
  have all := exactIncrement (D:=fun t => K t-J t) (m:=m) hM
    (by positivity : 0 < s/(d*d)) (fun _ _ => measureReal_nonneg) (law0 μ hsupp) step
  have h0 : P 0 x = x := Submodule.starProjection_eq_self_iff.mpr (by
    unfold E;rw [at_zero_cut A ha]; trivial)
  have he : R x = y := by rw [←hy,hL]
  rw [endpt,sub_self] at all
  have hj : K 0 = J 0 := sub_eq_zero.mp all
  unfold K J at hj
  rwa [h0,he,Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_compl_zero hsupp)] at hj
end
end VectorLaw
