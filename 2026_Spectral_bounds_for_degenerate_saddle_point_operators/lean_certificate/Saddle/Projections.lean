import Saddle.Comparison

namespace Saddle
open BigOperators ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem split_inner (D : Submodule ℝ H) [D.HasOrthogonalProjection] (x y : H) :
    inner ℝ (x-D.starProjection x) (y-D.starProjection y) +
    inner ℝ (D.starProjection x) (D.starProjection y) = inner ℝ x y := by
  have h1 := D.starProjection_inner_eq_zero x (D.starProjection y) (D.orthogonalProjectionOnto y).property
  have h2 := D.starProjection_inner_eq_zero y (D.starProjection x) (D.orthogonalProjectionOnto x).property
  rw [real_inner_comm (D.starProjection x) (y-D.starProjection y)] at h2
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  rw [inner_sub_left] at h1
  rw [inner_sub_right] at h2
  linarith

omit [CompleteSpace H] in
theorem nested_proj (D E : Submodule ℝ H) [D.HasOrthogonalProjection] [E.HasOrthogonalProjection]
    (hed : E ≤ D) (x : H) : E.starProjection (D.starProjection x) = E.starProjection x := by
  have hz : x-D.starProjection x ∈ Eᗮ := Submodule.orthogonal_le hed (Submodule.sub_starProjection_mem_orthogonal (K:=D) x)
  have h := E.starProjection_apply_eq_zero_iff.mpr hz
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

/-- The conclusion of (5.8) on real Hilbert spaces for two actual nested orthogonal projections.
The spectral-cut comparison is the only assumption here involving the leading operator. -/
theorem threshold_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (D E : Submodule ℝ H)
    [D.HasOrthogonalProjection] [E.HasOrthogonalProjection] (hed : E ≤ D)
    {m t b k j s : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hb : 0 < b) (hk : 0 < k)
    (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hA : ∀ x, m*‖D.starProjection x‖^2+(t-m)*‖E.starProjection x‖^2 ≤ inner ℝ (A x) x)
    (hK : ∀ n, B n=0 → k*‖n‖ ≤ ‖D.starProjection n‖)
    (hJ : ∀ n, B n=0 → j*‖n‖ ≤ ‖E.starProjection n‖)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0 < s) (hsmall : s < edge b m t k j) : s ∉ spectrum ℝ (block A B) := by
  let U : Fin 3 → H → H := ![fun x => x-D.starProjection x,
      fun x => D.starProjection x-E.starProjection x,fun x => E.starProjection x]
  have cross (x y : H) := split_inner E (D.starProjection x) (D.starProjection y)
  have mid (x : H) : ‖D.starProjection x-E.starProjection x‖^2+‖E.starProjection x‖^2 = ‖D.starProjection x‖^2 := by
    simpa only [nested_proj D E hed,real_inner_self_eq_norm_sq] using cross x x
  have sqbd {q : ℝ} (hq : 0 ≤ q) {n z : H} (h : q*‖n‖ ≤ ‖z‖) : q^2*‖n‖^2 ≤ ‖z‖^2 := by
    nlinarith [sq_le_sq' (show -‖z‖ ≤ q*‖n‖ by linarith [norm_nonneg z,mul_nonneg hq (norm_nonneg n)]) h]
  apply two_band_exclusion A B U hs (hsmall.trans_le (edge_positive hb).2) hm.le hmt _ _ _ _ hB
    (below_edge hm hmt hk hk1 hj hjk hs hsmall hb)
  · intro x y
    have h := cross x y
    simp only [nested_proj D E hed] at h
    simp [U,Fin.sum_univ_three]
    linarith only [h,split_inner D x y]
  · intro x
    simp [U,levels,Fin.sum_univ_three]
    nlinarith only [hA x,congrArg (m*·) (mid x)]
  · intro n hn; change _ ≤ ‖D.starProjection n-E.starProjection n‖^2+‖E.starProjection n‖^2
    rw [mid]; exact sqbd hk.le (hK n hn)
  · intro n hn; exact sqbd hj (hJ n hn)

end Saddle
