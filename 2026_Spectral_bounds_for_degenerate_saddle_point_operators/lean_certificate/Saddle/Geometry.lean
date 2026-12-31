import Saddle.Resolvent
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace Saddle
open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem proj_energy (D : Submodule ℝ H) [D.HasOrthogonalProjection] (x : H) :
    inner ℝ (D.starProjection x) x = ‖D.starProjection x‖^2 :=
  D.re_inner_starProjection_eq_normSq x

theorem one_angle_positive (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {m b k s : ℝ} (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) (hk1 : k ≤ 1)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hK : ∀ n, B n=0 → k*‖n‖ ≤ ‖A.kerᗮ.starProjection n‖)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0 < s) (hsr : s < root b m (m*k^2)) : s ∉ spectrum ℝ (block A B) := by
  let D := A.kerᗮ
  let C := m • D.starProjection
  have Cf (x : H) : C x=m • D.starProjection x := rfl
  have Ce (x : H) : inner ℝ (C x) x=m*‖D.starProjection x‖^2 := by rw [Cf,real_inner_smul_left,proj_energy]
  have hC : C.IsPositive := by
    apply (C.isPositive_iff).mpr
    constructor
    · intro x y
      change inner ℝ (C x) y = inner ℝ x (C y)
      rw [Cf,Cf,real_inner_smul_left,real_inner_smul_right,D.inner_starProjection_left_eq_right]
    · intro x; rw [Ce]; positivity
  apply positive_exclusion A C B hb (mul_pos hm (sq_pos_of_pos hk)) _ hs hsr hC _ _ _ hB
  · nlinarith [mul_nonneg hm.le (show 0 ≤ 1-k^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ 1+k by linarith)])]
  · intro x
    let z := D.starProjection x
    have hmem : z ∈ D := (D.orthogonalProjectionOnto x).property
    have hp := Submodule.sub_starProjection_mem_orthogonal (K:=D) x
    change x-z ∈ A.kerᗮᗮ at hp
    rw [Submodule.orthogonal_orthogonal] at hp
    have he : A x = A z := by
      change A (x-z)=0 at hp; simpa [sub_eq_zero] using hp
    have hi : inner ℝ (A x) x = inner ℝ (A z) z := by
      calc
        _ = inner ℝ (A z) x := by rw [he]
        _ = inner ℝ z (A x) := hA.isSymmetric z x
        _ = inner ℝ (A z) z := by rw [he,real_inner_comm (A z) z]
    rw [Ce,hi]
    exact hD z hmem
  · intro x
    rw [Ce,real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_le_sq' (by linarith [norm_nonneg x,norm_nonneg (D.starProjection x)]) (D.norm_starProjection_apply_le x)]) hm.le
  · intro n hn
    rw [Ce,real_inner_self_eq_norm_sq]
    have hlow := hK n hn
    have hl : (k*‖n‖)^2 ≤ ‖D.starProjection n‖^2 := sq_le_sq' (by
      linarith [norm_nonneg (D.starProjection n),mul_nonneg hk.le (norm_nonneg n)]) hlow
    nlinarith only [mul_le_mul_of_nonneg_left hl hm.le]

omit [CompleteSpace H] in
/-- Orthogonal projection onto the image of the constraint kernel used in Proposition 5.4. -/
theorem projected_image (D N : Submodule ℝ H) [D.HasOrthogonalProjection]
    [(N.map D.starProjection.toLinearMap).HasOrthogonalProjection] {x : H} (hx : x ∈ N) :
    (N.map D.starProjection.toLinearMap).starProjection x = D.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨x,hx,rfl⟩
  · apply Submodule.orthogonal_le (show N.map D.starProjection.toLinearMap ≤ D from ?_)
      (Submodule.sub_starProjection_mem_orthogonal (K:=D) x)
    rintro _ ⟨v,_,rfl⟩; exact (D.orthogonalProjectionOnto v).property

omit [CompleteSpace H] in
theorem projection_norm_mono (L D : Submodule ℝ H) [L.HasOrthogonalProjection]
    [D.HasOrthogonalProjection] (hLD : L ≤ D) (x : H) : ‖L.starProjection x‖ ≤ ‖D.starProjection x‖ := by
  have hz : x-D.starProjection x ∈ Lᗮ :=
    Submodule.orthogonal_le hLD (Submodule.sub_starProjection_mem_orthogonal (K:=D) x)
  have hu := (L.starProjection_apply_eq_zero_iff).mpr hz
  rw [map_sub,sub_eq_zero] at hu
  rw [hu]
  exact L.norm_starProjection_apply_le _

end Saddle
