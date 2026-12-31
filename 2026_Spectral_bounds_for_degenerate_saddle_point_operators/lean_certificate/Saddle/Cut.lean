import Saddle.Projections

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Energy inequality from an invariant high subspace; no spectral cutoff axiom. -/
theorem invariant_band_energy (A : H →L[ℝ] H) (hA : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] (hed : E ≤ A.kerᗮ) {m t : ℝ}
    (hm : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (ht : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hinv : ∀ z ∈ E, A z ∈ E) (x : H) :
    m*‖A.kerᗮ.starProjection x‖^2+(t-m)*‖E.starProjection x‖^2 ≤ inner ℝ (A x) x := by
  let D := A.kerᗮ
  let z := D.starProjection x
  let y := E.starProjection x
  have hz : z ∈ D := (D.orthogonalProjectionOnto x).property
  have hy : y ∈ E := (E.orthogonalProjectionOnto x).property
  have hp := Submodule.sub_starProjection_mem_orthogonal (K:=D) x
  change x-z ∈ A.kerᗮᗮ at hp
  rw [Submodule.orthogonal_orthogonal] at hp
  change A (x-z)=0 at hp
  have haz : A x=A z := by simpa [sub_eq_zero] using hp
  have hez : inner ℝ (A x) x=inner ℝ (A z) z := by
    calc
      _ = inner ℝ (A z) x := by rw [haz]
      _ = inner ℝ z (A x) := hA.isSymmetric z x
      _ = _ := by rw [haz,real_inner_comm (A z) z]
  have hsplit := split_inner E z z
  rw [nested_proj D E hed] at hsplit
  change inner ℝ (z-y) (z-y) + inner ℝ y y = inner ℝ z z at hsplit
  simp only [real_inner_self_eq_norm_sq] at hsplit
  have horth := E.starProjection_inner_eq_zero z (A y) (hinv y hy)
  rw [nested_proj D E hed] at horth
  change inner ℝ (z-y) (A y)=0 at horth
  have hc₁ : inner ℝ (A (z-y)) y=0 := (hA.isSymmetric (z-y) y).trans horth
  have hc₂ : inner ℝ (A y) (z-y)=0 := (real_inner_comm _ _).trans horth
  have hadd : inner ℝ (A z) z = inner ℝ (A (z-y)) (z-y)+inner ℝ (A y) y := by
    calc
      _ = inner ℝ (A ((z-y)+y)) ((z-y)+y) := by rw [sub_add_cancel]
      _ = _ := by simp only [map_add,inner_add_left,inner_add_right,hc₁,hc₂,zero_add,add_zero]
  rw [hez,hadd]
  change m*‖z‖^2+(t-m)*‖y‖^2 ≤ _
  nlinarith only [hm (z-y) (D.sub_mem hz (hed hy)),ht y hy,congrArg (m*·) hsplit]

theorem invariant_threshold_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hed : E ≤ A.kerᗮ)
    {m t b k j s : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hb : 0 < b) (hk : 0 < k)
    (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E)
    (hK : ∀ n, B n=0 → k*‖n‖ ≤ ‖A.kerᗮ.starProjection n‖)
    (hJ : ∀ n, B n=0 → j*‖n‖ ≤ ‖E.starProjection n‖)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0 < s) (hsmall : s < edge b m t k j) : s ∉ spectrum ℝ (block A B) :=
  threshold_exclusion A B A.kerᗮ E hed hm hmt hb hk hk1 hj hjk
    (invariant_band_energy A hA E hed hD hE hI) hK hJ hB hs hsmall

end Saddle
