import Saddle.Angle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Saddle
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Transposition of the least cosine for two subspaces of equal dimension. -/
theorem equal_rank_gap_le (N L : Submodule ℝ H) (h : Module.finrank ℝ N = Module.finrank ℝ L)
    (x₀ : N) (hx : ‖x₀‖=1) (y₀ : L) (hy : ‖y₀‖=1) :
    projectionGap N L ≤ projectionGap L N := by
  let k := projectionGap N L
  have hp := gap_properties N L x₀ hx
  have hn := (gap_properties L N y₀ hy).1
  by_cases hk : 0<k
  · let T := L.orthogonalProjectionOnto.comp N.subtypeL
    have lower (x : N) : k*‖x‖ ≤ ‖T x‖ := hp.2.2 x
    have hi : Function.Injective T := by
      apply (LinearMap.ker_eq_bot).mp
      apply le_antisymm _ bot_le
      intro x hx'
      have hz : T x=0 := hx'
      have hh := lower x
      rw [hz,norm_zero] at hh
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hk) (norm_nonneg x))
    have onto : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi
    apply le_csInf (show {v : ℝ | ∃ y : L, ‖y‖=1 ∧ ‖N.starProjection (y:H)‖=v}.Nonempty from
      ⟨_,y₀,hy,rfl⟩)
    rintro _ ⟨y,hy',rfl⟩
    have ha := adjoint_lower_of_surjective T onto hk (fun z _ => lower z) y
    rw [hy',mul_one] at ha
    simpa [T, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto] using ha
  · exact (le_of_not_gt hk).trans hn

theorem equal_rank_gap (N L : Submodule ℝ H) (h : Module.finrank ℝ N = Module.finrank ℝ L)
    (x₀ : N) (hx : ‖x₀‖=1) (y₀ : L) (hy : ‖y₀‖=1) :
    projectionGap N L = projectionGap L N :=
  le_antisymm (equal_rank_gap_le N L h x₀ hx y₀ hy) (equal_rank_gap_le L N h.symm y₀ hy x₀ hx)

/-- The projection onto the image of N in D realizes the original lower projection gap. -/
theorem image_gap_value (N D : Submodule ℝ H) :
    projectionGap N (N.map D.starProjection.toLinearMap) = projectionGap N D := by
  unfold projectionGap
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨x,hx,he⟩ <;> refine ⟨x,hx,?_⟩
  · rwa [projected_image D N x.property] at he
  · rwa [projected_image D N x.property]

/-- Rank of the proposed image and its pointwise optimality for the angular factor. -/
theorem angle_optimal_image (N D : Submodule ℝ H) (x₀ : N) (hx : ‖x₀‖=1)
    (hker : Disjoint N Dᗮ) :
    let L := N.map D.starProjection.toLinearMap
    Module.finrank ℝ L = Module.finrank ℝ N ∧ L ≤ D ∧ projectionGap L N = projectionGap N D ∧
    ∀ L' : Submodule ℝ H, L' ≤ D → Module.finrank ℝ L' = Module.finrank ℝ N →
      ∀ y : L', ‖y‖=1 → projectionGap L' N ≤ projectionGap L N := by
  let T := D.starProjection.toLinearMap.domRestrict N
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx'
    have hz : D.starProjection (x:H)=0 := hx'
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hker) (x:H) x.property (D.starProjection_apply_eq_zero_iff.mp hz)
  let L := N.map D.starProjection.toLinearMap
  have dim : Module.finrank ℝ L = Module.finrank ℝ N := by
    have hr := LinearMap.finrank_range_of_inj hi
    have hrange : T.range=L := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
    rwa [hrange] at hr
  have sub : L ≤ D := by
    rintro _ ⟨v,_,rfl⟩
    exact (D.orthogonalProjectionOnto v).property
  have xne : x₀ ≠ 0 := by intro hz; simp [hz] at hx
  let v : L := ⟨T x₀,x₀,x₀.property,rfl⟩
  have vne : v ≠ 0 := by
    intro h
    apply xne
    apply hi
    simpa [v] using congrArg ((↑) : L → H) h
  let y := ‖v‖⁻¹ • v
  have vy : ‖y‖=1 := by
    have hz : ‖(v:H)‖≠0 := norm_ne_zero_iff.mpr (fun h => vne (Subtype.ext h))
    simp [y,norm_smul,hz]
  have val : projectionGap L N = projectionGap N D :=
    (equal_rank_gap L N dim y vy x₀ hx).trans (image_gap_value N D)
  refine ⟨dim,sub,val,?_⟩
  intro L' hsub hdim y' hy'
  exact (equal_rank_gap L' N hdim y' hy' x₀ hx).le.trans
    ((gap_mono N D L' hsub x₀ hx).trans val.ge)

/-- Actual admissibility and angular optimality of the Bradley–Greif summand. -/
theorem optimal_summand (N D : Submodule ℝ H) (x₀ : N) (hx : ‖x₀‖=1)
    (hker : Disjoint N Dᗮ) (A : H →L[ℝ] H) {m : ℝ} (hm : 0<m)
    (lower : ∀ x, m*‖D.starProjection x‖^2 ≤ inner ℝ (A x) x) :
    let L := N.map D.starProjection.toLinearMap
    let T := m • L.starProjection
    T.range = L ∧ Module.finrank ℝ L = Module.finrank ℝ N ∧
    (∀ x : H, 0 ≤ inner ℝ (T x) x ∧ inner ℝ (T x) x ≤ inner ℝ (A x) x) ∧
    projectionGap L N = projectionGap N D ∧
    ∀ L' : Submodule ℝ H, L' ≤ D → Module.finrank ℝ L' = Module.finrank ℝ N →
      ∀ y : L', ‖y‖=1 → projectionGap L' N ≤ projectionGap L N := by
  let L := N.map D.starProjection.toLinearMap
  obtain ⟨hd,hLD,hopt,hall⟩ := angle_optimal_image N D x₀ hx hker
  refine ⟨?_,hd,?_,hopt,hall⟩
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact L.smul_mem m (L.orthogonalProjectionOnto x).property
    · intro hz
      refine ⟨m⁻¹ • z,?_⟩
      change m • L.starProjection (m⁻¹ • z)=z
      have he : L.starProjection z=z := Submodule.starProjection_eq_self_iff.mpr hz
      simp [map_smul,he,smul_smul,hm.ne']
  · intro x
    change 0 ≤ inner ℝ (m • L.starProjection x) x ∧ _
    simp only [smul_apply,real_inner_smul_left,proj_energy]
    refine ⟨mul_nonneg hm.le (sq_nonneg _),?_⟩
    exact (mul_le_mul_of_nonneg_left (by
      nlinarith [sq_le_sq' (show -‖D.starProjection x‖ ≤ ‖L.starProjection x‖ by
        linarith [norm_nonneg (D.starProjection x),norm_nonneg (L.starProjection x)])
        (projection_norm_mono L D hLD x)]) hm.le).trans (lower x)

section General
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- In arbitrary dimensions the two complementary lower projection gaps agree.
Neither least norm has to be attained. -/
theorem complementary_gap_identity (N U : Submodule ℝ G) [CompleteSpace N] [CompleteSpace U]
    (x₀ : N) (hx : ‖x₀‖=1) (y₀ : U) (hy : ‖y₀‖=1) :
    (projectionGap U Nᗮ)^2 = (projectionGap N Uᗮ)^2 := by
  have an (L M : Submodule ℝ G) [CompleteSpace L] [CompleteSpace M] :
      ‖L.starProjection.comp M.subtypeL‖=‖L.orthogonalProjectionOnto.comp M.subtypeL‖ := by
    apply le_antisymm
    · apply (L.starProjection.comp M.subtypeL).opNorm_le_bound (norm_nonneg (L.orthogonalProjectionOnto.comp M.subtypeL))
      intro x; exact (L.orthogonalProjectionOnto.comp M.subtypeL).le_opNorm x
    · apply (L.orthogonalProjectionOnto.comp M.subtypeL).opNorm_le_bound (norm_nonneg (L.starProjection.comp M.subtypeL))
      intro x; exact (L.starProjection.comp M.subtypeL).le_opNorm x
  have heq := ContinuousLinearMap.adjoint.norm_map (N.orthogonalProjectionOnto.comp U.subtypeL)
  rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto] at heq
  rw [low_norm_identity U Nᗮ y₀ hy,low_norm_identity N Uᗮ x₀ hx,
    Submodule.starProjection_orthogonal N,Submodule.starProjection_orthogonal U,
    sub_sub_cancel,sub_sub_cancel,an N U,an U N,heq]
end General
end Saddle
