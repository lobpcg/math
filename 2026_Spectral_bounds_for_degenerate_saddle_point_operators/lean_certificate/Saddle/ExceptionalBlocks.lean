import Saddle.NonclosedTail

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- With a zero leading block the positive and negative parts of the nonzero
spectrum are the two signed square roots of the positive Gram spectrum. -/
theorem zero_leading_spectrum (B : H →L[ℝ] V) {s : ℝ} (hs : s ≠ 0) :
    s ∈ spectrum ℝ (block 0 B) ↔ s^2 ∈ spectrum ℝ (B.adjoint.comp B) := by
  apply not_iff_not.mp
  rw [spectrum_iff_pencil 0 B hs,spectrum.notMem_iff]
  rw [← IsUnit.neg_iff,neg_sub,ContinuousLinearMap.isUnit_iff_bijective]
  have h : pencil (0 : H →L[ℝ] H) B s =
      ⇑(B.adjoint.comp B - algebraMap ℝ (H →L[ℝ] H) (s^2)) := by
    funext x
    simp [pencil,Algebra.algebraMap_eq_smul_one]
  rw [h]

theorem zero_constraint_spectrum (A : H →L[ℝ] H) {s : ℝ} (hs : s≠0) :
    s ∈ spectrum ℝ (block A (0 : H →L[ℝ] V)) ↔ s ∈ spectrum ℝ A := by
  have h : block A (0 : H →L[ℝ] V) = A.prodMap (0 : V →L[ℝ] V) := by
    ext p <;> simp [block]
  rw [h,direct_sum_spectrum,Set.mem_union]
  have hn : s ∉ spectrum ℝ (0 : V →L[ℝ] V) := by
    rw [spectrum.notMem_iff,sub_zero]
    exact (isUnit_iff_ne_zero.mpr hs).map (algebraMap ℝ (V →L[ℝ] V))
  simp [hn]

theorem empty_constraint_kernel_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hker : B.ker=⊥) {b s : ℝ} (hs : 0<s) (hsb : s<b)
    (bound : ∀ x ∈ B.kerᗮ, b*‖x‖≤‖B x‖) : s ∉ spectrum ℝ (block A B) := by
  apply (spectrum_iff_pencil A B hs.ne').mpr
  have hb := hs.trans hsb
  apply coercive_bijective (pencilMap A B s) (show 0<b^2-s^2 by
    nlinarith [mul_pos (sub_pos.mpr hsb) (by linarith : 0<b+s)])
  intro x
  rw [pencil_energy]
  unfold energy
  have hl := bound x (by rw [hker]; simp)
  have h := sq_le_sq' (show -‖B x‖ ≤ b*‖x‖ by
    linarith [norm_nonneg (B x),mul_nonneg hb.le (norm_nonneg x)]) hl
  nlinarith only [h,mul_nonneg hs.le (ha.inner_nonneg_left x)]

theorem zero_penrose (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    let T : E →L[ℝ] E := 0
    T*T*T=T ∧ T*T*T=T ∧ (T*T).adjoint=T*T ∧ (T*T).adjoint=T*T ∧ ‖T‖=0 := by simp
end Saddle
