import Saddle.LawComparison
namespace VectorLaw
open Saddle Set MeasureTheory ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem capIdentity (A : H →L[ℝ] H) (ha : A.IsPositive) (x : H) (hx : ‖x‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : μ (Icc 0 M)ᶜ = 0) (htail : Tail A ha x μ M)
    {t : ℝ} (ht : t ∈ Ioc 0 M) :
    inner ℝ (hilbertCap A ha t x) x = ∫ u in Ioc 0 t, μ.real (Icc u M) := by
  let m (u : ℝ) := μ.real (Icc u M)
  have hm : Antitone m := fun _ _ h => measureReal_mono (fun _ ha => ⟨h.trans ha.1,ha.2⟩)
  let F (u : ℝ) := inner ℝ (hilbertCap A ha u x) x
  let I (u : ℝ) := ∫ w in (0:ℝ)..u, m w
  have h := exactIncrement (D := fun u => I u - F u) (m := m)
      ht.1 zero_lt_one (fun _ _ => measureReal_nonneg) (law0 μ hsupp)
  have hd (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ t) :
      |(I u - F u) - (I v - F v)| ≤ 1 * (v-u) * (m u - m v) := by
    have node1 := atNode A ha x hx μ hsupp htail ⟨hu,huv.le.trans (hv.trans ht.2)⟩
    have node2 := atNode A ha x hx μ hsupp htail ⟨hu.trans huv.le,hv.trans ht.2⟩
    have low : (v-u)*m v ≤ F v - F u := by
      unfold m; rw [node2]; exact sample_cap_increase_lower A ha hu huv x
    have high : F v - F u ≤ (v-u)*m u := by
      unfold m;rw [node1];exact cap_increase_le A ha hu huv x
    have step : I v - I u = ∫ w in Ioc u v, m w := by
      have add := intervalIntegral.integral_add_adjacent_intervals
        (hm.intervalIntegrable (a:=0) (b:=u) (μ:=volume))
        (hm.intervalIntegrable (a:=u) (b:=v) (μ:=volume))
      rw [intervalIntegral.integral_of_le huv.le] at add
      exact sub_eq_of_eq_add' add.symm
    rw [show I u-F u-(I v-F v) = F v-F u - (I v-I u) by ring,step]
    apply matchedForms low high _ _ (by ring_nf;exact le_rfl)
    · have le := setIntegral_mono_on (integrableOn_const (C:=m v) (by simp [Real.volume_Ioc]))
        (hm.intervalIntegrable (a:=u) (b:=v) (μ:=volume)).1 measurableSet_Ioc
        (fun _ hw => hm hw.2)
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le huv.le] at le
      exact le
    · have le := setIntegral_mono_on (hm.intervalIntegrable (a:=u) (b:=v) (μ:=volume)).1
        (integrableOn_const (C:=m u) (by simp [Real.volume_Ioc])) measurableSet_Ioc (fun _ hw => hm hw.1.le)
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le huv.le] at le
      exact le
  have hz := h hd
  dsimp only [I,F,m] at hz
  rw [intervalIntegral.integral_same,hilbertCap_at_zero,zero_apply,
    inner_zero_left,sub_self,intervalIntegral.integral_of_le ht.1.le] at hz
  exact (sub_eq_zero.mp hz.symm).symm
end
end VectorLaw
