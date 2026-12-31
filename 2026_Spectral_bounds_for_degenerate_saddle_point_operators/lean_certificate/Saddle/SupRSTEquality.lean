import Saddle.RSTIndices
import Saddle.Applications

/-!
# Equality and strictness in the normalized RST comparison

The endpoint comparison is weak in general. The case z = 0 in the normalized
family gives equality for the optimized lists and for the actual spectrum.
-/

namespace Saddle

/-- A tied cut uses the saturated one-level cubic. -/
theorem rst_tied_cut {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    root 1 m m = m := by
  rw [saturated_root hm one_pos, min_eq_left hm1]

/-- A positive cosine at a maximizing index with a genuine level increase
suffices for strict improvement after both lists have been maximized. -/
theorem rst_maximum_strict {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (t c j : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hv : ∀ p ∈ s, m ≤ t p ∧ t p ≤ 1 ∧ 0 ≤ c p ∧ c p ≤ j p ∧ j p ≤ 1)
    (p : ι) (hp : p ∈ s) (ht : m < t p) (hc : 0 < c p)
    (hmax : s.sup' hs (fun i => min (t i/2) ((m+(4/5)*(c i)^2*t i)/(1+(4/5)*(c i)^2))) =
      min (t p/2) ((m+(4/5)*(c p)^2*t p)/(1+(4/5)*(c p)^2))) :
    s.sup' hs (fun i => min (t i/2) ((m+(4/5)*(c i)^2*t i)/(1+(4/5)*(c i)^2))) <
      s.sup' hs (fun i => if m<t i then edge 1 m (t i) 1 (j i) else m) := by
  obtain ⟨_,ht1,_,hcj,hj1⟩ := hv p hp
  rw [hmax]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => if m<t i then edge 1 m (t i) 1 (j i) else m) hp)
  rw [ite_eq_left ht]
  exact lt_of_le_of_lt (min_le_right _ _)
    ((rst_fraction_lt ht hc hcj).trans_le
      (SaddleReview.normalized_lower hm ht ht1 (hc.le.trans hcj) hj1))

theorem rst_zero_edge : edge 1 (1/4) 1 1 0 = 1/4 := by
  classical
  have hw : envelope 1 (1/4) 1 1 0 (1/4) = 1 := by norm_num [envelope]
  have h : ∃ x : ℝ, (0<x ∧ x<1) ∧ envelope 1 (1/4) 1 1 0 x = 1 := ⟨1/4,by norm_num,hw⟩
  unfold edge
  rw [dite_eq_left h]
  exact two_root_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h.choose_spec.1.1 h.choose_spec.1.2 (by norm_num) (by norm_num) h.choose_spec.2 hw

/-- The uncoupled first coordinate and its place in the six-dimensional spectrum. -/
theorem rst_zero_spectrum :
    let e : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim ![1,0,0,0] ![0,0]
    e ≠ 0 ∧ (normalizedSaddle 0 1).mulVec e = (1/4:ℝ) • e ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (normalizedSaddle 0 1)} (1/4) := by
  intro e
  refine ⟨?_,?_,⟨by norm_num,?_⟩,?_⟩
  · intro h
    have := congrFun h (Sum.inl 0)
    norm_num [e] at this
  · ext i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [e,normalizedSaddle,normalizedB,normalizedA,Matrix.mulVec,dotProduct,
        Fintype.sum_sum_type,Fin.sum_univ_succ,Matrix.fromBlocks]
  · rw [normalized_full_spectrum 0 1 0 _ (by norm_num) (by norm_num)]
    norm_num [SaddleReview.q]
  · rintro s ⟨hs,h⟩
    rw [normalized_full_spectrum 0 1 0 _ (by norm_num) (by norm_num)] at h
    have hfactor : SaddleReview.q 0 s = (s-1/4)*(s^2-s-1) := by
      unfold SaddleReview.q
      ring
    rw [hfactor] at h
    by_contra! hsmall
    have hquad : s^2-s-1 < 0 := by nlinarith [mul_pos hs (show 0<1-s by linarith)]
    exact (mul_pos
      (mul_pos_of_neg_of_neg (show s-1/4 < 0 by linarith) hquad)
      (mul_pos_of_neg_of_neg hquad (show s-1 < 0 by linarith))).ne' h

/-- All eligible indices, both actual matrix angular extrema, row normalization,
leading Rayleigh extrema, and both optimized values in the boundary case. -/
theorem rst_zero_equality :
    let B := normalizedB 0 1
    let values := {r : ℝ | ∃ x : Fin 4 → ℝ, dot x x=1 ∧ dot (normalizedA.mulVec x) x=r}
    let s : Finset ℕ := {1}
    (∀ p, rstEligible 4 2 p ↔ p ∈ s) ∧
    B * B.transpose = 1 ∧
    (IsLeast values (1/4) ∧ IsGreatest values 1) ∧
    {r : ℝ | ∃ x : Fin 4 → ℝ, x 1=0 ∧ x 2=0 ∧ x 3=0 ∧ dot x x=1 ∧
       dot ((B.transpose*B).mulVec x) ((B.transpose*B).mulVec x)=r} = {0} ∧
    IsLeast {w : ℝ | ∃ x : Fin 4 → ℝ, B.mulVec x=0 ∧
      dot x x=1 ∧ x 1^2+x 2^2+x 3^2=w} 0 ∧
    s.sup' (by simp [s]) (fun _ => min (1/2 : ℝ) ((1/4+(4/5)*0^2*1)/(1+(4/5)*0^2))) = 1/4 ∧
    s.sup' (by simp [s]) (fun _ => if (1/4:ℝ)<1 then edge 1 (1/4) 1 1 0 else 1/4) = 1/4 := by
  intro B values s
  refine ⟨?_,normalized_rows 0 1 0 (by norm_num) (by norm_num),normalized_leading_extrema,
    rst_normalized_first_cosine 0 1 0 (by norm_num) (by norm_num),
    normalized_high_angle 0 1 0 (by norm_num) (by norm_num),?_,?_⟩
  · intro p
    simpa [s] using rst_four_two_eligible p
  · norm_num [s]
  · norm_num [s,rst_zero_edge]

end Saddle
