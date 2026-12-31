import Saddle.RSTIndices

/-! The remaining positive eigenvalues in the last paragraph of Appendix A. -/
namespace Saddle

/-- Complete positive spectral set of the normalized matrix. -/
theorem rst_positive_family {a c z s : ℝ} (ha : a^2 = z) (hc : c^2 = 1-z) (hs : 0 < s) :
    s ∈ spectrum ℝ (normalizedSaddle a c) ↔
    SaddleReview.q z s = 0 ∨ s = 1 ∨ s = (1 + Real.sqrt 5) / 2 := by
  rw [normalized_full_spectrum a c z s ha hc,mul_eq_zero,mul_eq_zero]
  have hq : s^2-s-1=0 ↔ s=(1+Real.sqrt 5)/2 := by
    constructor
    · intro h
      have h1 : 1 < s := by
        by_contra! hn
        nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hn)]
      have h2 : Real.sqrt 5 = 2*s-1 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by linarith)]
        linarith
      linarith
    · intro h
      rw [h]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  rw [hq,sub_eq_zero]
  exact or_congr Iff.rfl or_comm

/-- Both the spectral edge and the scalar threshold computation attain
    equality in the sharp coefficient comparison on one normalized pair. -/
theorem rst_sharp_same_pair :
    let z : ℝ := 5/12
    let j := Real.sqrt z
    let c := Real.sqrt (1-z)
    let B := normalizedB j c
    B * B.transpose = 1 ∧
    (∀ p : ℕ, rstEligible 4 2 p ↔ p = 1) ∧
    IsLeast {w : ℝ | ∃ x : Fin 4 → ℝ, B.mulVec x = 0 ∧ dot x x = 1 ∧
      x 1^2 + x 2^2 + x 3^2 = w} z ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (normalizedSaddle j c)} (1/2) ∧
    edge 1 (1/4) 1 1 j = 1/2 ∧
    (1/4:ℝ) + (4/5)*z*(1-1/4) = 1/2 ∧
    ∀ C : ℝ, 1/4 + C*j^2*(1-1/4) ≤ edge 1 (1/4) 1 1 j → C ≤ 4/5 := by
  intro z j c B
  have hj : j^2 = z := Real.sq_sqrt (by norm_num [z])
  have hc : c^2 = 1-z := Real.sq_sqrt (by norm_num [z])
  refine ⟨normalized_rows _ _ _ hj hc,rst_four_two_eligible,
    normalized_high_angle _ _ _ hj hc,normalized_full_sharp _ _ hj hc,
    SaddleReview.exact_scalar_edge,by norm_num [z],?_⟩
  intro C h
  have he : edge 1 (1/4) 1 1 j = 1/2 := SaddleReview.exact_scalar_edge
  rw [he,hj] at h
  exact SaddleReview.coefficient_obstruction C h

end Saddle
