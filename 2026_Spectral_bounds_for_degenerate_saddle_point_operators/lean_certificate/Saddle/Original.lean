import Saddle.WitnessData

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The reduced primal and multiplier spaces from Proposition 3.1. -/
@[reducible]
noncomputable def primalSpace (A : H →L[ℝ] H) (B : H →L[ℝ] V) := (A.ker ⊓ B.ker)ᗮ
@[reducible]
noncomputable def dualSpace (B : H →L[ℝ] V) := B.adjoint.kerᗮ

noncomputable def reducedA (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    primalSpace A B →L[ℝ] primalSpace A B :=
  (primalSpace A B).orthogonalProjectionOnto.comp (A.comp (primalSpace A B).subtypeL)

noncomputable def reducedB (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    primalSpace A B →L[ℝ] dualSpace B :=
  (dualSpace B).orthogonalProjectionOnto.comp (B.comp (primalSpace A B).subtypeL)

theorem original_ranges (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric) (x : H) (y : V) :
    A x ∈ primalSpace A B ∧ B x ∈ dualSpace B ∧ B.adjoint y ∈ primalSpace A B := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rw [← show inner ℝ (A z) x=inner ℝ z (A x) from ha z x]; have h : A z=0 := hz.1
    simp [h]
  · intro z hz
    rw [← B.adjoint_inner_left]; change B.adjoint z=0 at hz
    simp [hz]
  · intro z hz
    rw [B.adjoint_inner_right]; have h : B z=0 := hz.2
    simp [h]

theorem reduction_action (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (x : primalSpace A B) (y : dualSpace B) :
    (reducedA A B x : H)=A x ∧ (reducedB A B x : V)=B x ∧
    ((reducedB A B).adjoint y : H)=B.adjoint y := by
  have hf (z : primalSpace A B) : (reducedB A B z : V)=B z :=
    Submodule.starProjection_eq_self_iff.mpr (original_ranges A B ha z y).2.1
  refine ⟨Submodule.starProjection_eq_self_iff.mpr (original_ranges A B ha x y).1,hf x,?_⟩
  let rhs : primalSpace A B := ⟨B.adjoint y,(original_ranges A B ha x y).2.2⟩
  suffices h : (reducedB A B).adjoint y=rhs from congrArg Subtype.val h
  apply ext_inner_right ℝ
  intro z
  rw [(reducedB A B).adjoint_inner_left]
  change inner ℝ (y:V) (reducedB A B z : V) = inner ℝ (B.adjoint y) (z:H)
  rw [hf,B.adjoint_inner_left]

omit [CompleteSpace H] in
/-- A nonzero scalar action on the orthogonal complement can be eliminated. -/
theorem bijective_restriction (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (T : H →L[ℝ] H) (R : U →L[ℝ] U) {q : ℝ} (hq : q ≠ 0)
    (hR : ∀ z : U, (R z : H)=T z) (hZ : ∀ z ∈ Uᗮ, T z=q • z) :
    Function.Bijective T ↔ Function.Bijective R := by
  let P := U.starProjection
  have dec (x : H) : T x = (R (U.orthogonalProjectionOnto x) : H) + q • (x-P x) := by
    rw [hR,← hZ _ (Submodule.sub_starProjection_mem_orthogonal (K:=U) x)]
    change T x = T (P x) + T (x-P x)
    rw [← map_add]; congr 1; abel
  have comm (x : H) : U.orthogonalProjectionOnto (T x)=R (U.orthogonalProjectionOnto x) := by
    apply Subtype.ext
    change U.starProjection (T x)=_
    rw [dec,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr (R _).property,
      (U.starProjection_apply_eq_zero_iff).mpr (Submodule.sub_starProjection_mem_orthogonal (K:=U) x),
      smul_zero,add_zero]
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y h; exact Subtype.ext (hi ((hR x).symm.trans ((congrArg Subtype.val h).trans (hR y))))
    · intro y; obtain ⟨x,hx⟩ := hs (y:H)
      refine ⟨U.orthogonalProjectionOnto x,?_⟩
      rw [← comm,hx]; exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)
  · rintro ⟨hi,hs⟩
    constructor
    · apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      change T x=0 at hx
      have h := comm x
      rw [hx,map_zero] at h
      have hz : U.orthogonalProjectionOnto x=0 := hi (h.symm.trans (map_zero R).symm)
      have hpx : P x=0 := congrArg Subtype.val hz
      rw [dec,hz,map_zero,Submodule.coe_zero,hpx,sub_zero,zero_add] at hx
      exact (smul_eq_zero.mp hx).resolve_left hq
    · intro y
      obtain ⟨z,hz⟩ := hs (U.orthogonalProjectionOnto y)
      let w := y-P y
      refine ⟨(z:H)+q⁻¹ • w,?_⟩
      rw [map_add,map_smul,← hR,hz,hZ w (Submodule.sub_starProjection_mem_orthogonal (K:=U) y),
        smul_smul,inv_mul_cancel₀ hq,one_smul]
      change P y + (y-P y)=y
      abel

theorem nonzero_reduction (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    {s : ℝ} (hs : s ≠ 0) :
    s ∈ spectrum ℝ (block A B) ↔ s ∈ spectrum ℝ (block (reducedA A B) (reducedB A B)) := by
  apply not_iff_not.mp
  rw [spectrum_iff_pencil A B hs,spectrum_iff_pencil _ _ hs]
  apply bijective_restriction (primalSpace A B) (pencilMap A B s) (pencilMap (reducedA A B) (reducedB A B) s)
    (q:=-(s^2)) (neg_ne_zero.mpr (pow_ne_zero _ hs))
  · intro z
    have h := reduction_action A B ha z (reducedB A B z)
    change s • (reducedA A B z : H) + ((reducedB A B).adjoint (reducedB A B z) : H) - s^2 • (z:H) = _
    rw [h.1,h.2.2,h.2.1]; rfl
  · intro z hz
    change z ∈ (A.ker ⊓ B.ker)ᗮᗮ at hz
    have : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
    rw [Submodule.orthogonal_orthogonal] at hz
    have hA : A z=0 := hz.1
    have hB : B z=0 := hz.2
    change s • A z + B.adjoint (B z) - s^2 • z = _
    simp [hA,hB]

theorem surjective_lower (B : H →L[ℝ] V) (ho : Function.Surjective B) :
    ∃ b : ℝ, 0<b ∧ ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖ := by
  obtain ⟨C,hC,hpre⟩ := B.exists_preimage_norm_le ho
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro z hz
  obtain ⟨w,hw,hn⟩ := hpre (B z)
  have hk : w-z ∈ B.ker := by change B (w-z)=0; rw [map_sub,hw,sub_self]
  have hp := (B.kerᗮ.starProjection_apply_eq_zero_iff).mpr (B.ker.le_orthogonal_orthogonal hk)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hz,sub_eq_zero] at hp
  have hz' : ‖z‖ ≤ C*‖B z‖ := (hp ▸ B.kerᗮ.norm_starProjection_apply_le w).trans hn
  rw [inv_mul_eq_div,div_le_iff₀ hC,mul_comm]
  exact hz'

theorem reduced_onto (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (hc : IsClosed (B.range : Set V)) : Function.Surjective (reducedB A B) := by
  have hr : dualSpace B = B.range := by
    change B.adjoint.kerᗮ=B.range
    rw [B.adjoint.orthogonal_ker,adjoint_adjoint,hc.submodule_topologicalClosure_eq]
  intro y
  obtain ⟨z,hz⟩ := (show (y:V) ∈ B.range from hr ▸ y.property)
  let U := primalSpace A B
  have : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have hrz := Submodule.sub_starProjection_mem_orthogonal (K:=U) z
  change z-U.starProjection z ∈ (A.ker ⊓ B.ker)ᗮᗮ at hrz
  rw [Submodule.orthogonal_orthogonal] at hrz
  have hB : B (z-U.starProjection z)=0 := hrz.2
  rw [map_sub,sub_eq_zero] at hB
  exact ⟨U.orthogonalProjectionOnto z,Subtype.ext (((reduction_action A B ha _ y).2.1.trans hB.symm).trans hz)⟩

theorem original_invertibility (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hc : IsClosed (B.range : Set V)) :
    Function.Bijective (block (reducedA A B) (reducedB A B)) ↔
    ∃ c : ℝ, 0<c ∧ ∀ x ∈ primalSpace A B, B x=0 → c*‖x‖^2 ≤ inner ℝ (A x) x := by
  let U := primalSpace A B
  let R := reducedA A B
  let F := reducedB A B
  have act (x : U) := reduction_action A B ha.isSymmetric x (0:dualSpace B)
  have hp : R.IsPositive := by
    apply R.isPositive_iff.mpr
    constructor
    · intro x y
      change inner ℝ (R x : H) (y:H) = inner ℝ (x:H) (R y : H)
      rw [(act x).1,(act y).1]
      exact ha.isSymmetric _ _
    · intro x
      change 0 ≤ inner ℝ (R x : H) (x:H)
      rw [(act x).1]; exact ha.inner_nonneg_left _
  have ho := reduced_onto A B ha.isSymmetric hc
  obtain ⟨b,hb,hlo⟩ := surjective_lower F ho
  rw [reduced_invertibility R F hp ho hb hlo]
  constructor
  · rintro ⟨c,hc',hh⟩
    refine ⟨c,hc',?_⟩
    intro x hx hBx
    let z : U := ⟨x,hx⟩
    have hf : F z=0 := Subtype.ext ((act z).2.1.trans hBx)
    have hz := hh z hf
    change c*‖x‖^2 ≤ inner ℝ (R z : H) x at hz
    rwa [(act z).1] at hz
  · rintro ⟨c,hc',hh⟩
    refine ⟨c,hc',?_⟩
    intro z hz
    have hBx : B (z:H)=0 := (act z).2.1.symm.trans (congrArg Subtype.val hz)
    change c*‖(z:H)‖^2 ≤ inner ℝ (R z : H) (z:H)
    rw [(act z).1]
    exact hh z z.property hBx

theorem compatible_normal (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) (g f : H) :
    (∃! p : primalSpace A B × dualSpace B, A p.1 + B.adjoint p.2=g ∧ B (p.1:H)=B f) ↔
    g ∈ primalSpace A B := by
  constructor
  · rintro ⟨p,⟨h,_⟩,_⟩
    rw [← h]
    exact (primalSpace A B).add_mem (original_ranges A B ha p.1 p.2).1 (original_ranges A B ha p.1 p.2).2.2
  · intro hg
    let d : primalSpace A B × dualSpace B := (⟨g,hg⟩,⟨B f,(original_ranges A B ha f 0).2.1⟩)
    have eqn (p : primalSpace A B × dualSpace B) :
        block (reducedA A B) (reducedB A B) p=d ↔ A p.1+B.adjoint p.2=g ∧ B (p.1:H)=B f := by
      have h := reduction_action A B ha p.1 p.2
      change (_,_) = (_,_) ↔ _
      rw [Prod.mk.injEq,Subtype.ext_iff,Subtype.ext_iff]
      change (reducedA A B p.1 : H)+((reducedB A B).adjoint p.2 : H)=g ∧ (reducedB A B p.1 : V)=B f ↔ _
      rw [h.1,h.2.2,h.2.1]
    simpa only [← eqn] using ((Function.bijective_iff_existsUnique _).mp hi d)

theorem original_range_iff (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) (g : H) (h : V) :
    (∃ x y, A x+B.adjoint y=g ∧ B x=h) ↔ g ∈ primalSpace A B ∧ h ∈ dualSpace B := by
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    have e := original_ranges A B ha x y
    exact ⟨(primalSpace A B).add_mem e.1 e.2.2,e.2.1⟩
  · rintro ⟨hg,hh⟩
    obtain ⟨⟨x,y⟩,hp⟩ := hi.2 (⟨g,hg⟩,⟨h,hh⟩)
    have q := reduction_action A B ha x y
    refine ⟨x,y,?_,?_⟩
    · have v := congrArg (fun p : primalSpace A B × dualSpace B => (p.1:H)) hp
      change (reducedA A B x : H)+((reducedB A B).adjoint y : H)=g at v
      rwa [q.1,q.2.2] at v
    · exact q.2.1.symm.trans (congrArg (fun p : primalSpace A B × dualSpace B => (p.2:V)) hp)

theorem normal_pythagoras (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (x : primalSpace A B) (y : dualSpace B) (z : H) (w : V)
    (hp : A z+B.adjoint w=A x+B.adjoint y) (hd : B z=B x) :
    ‖z‖^2+‖w‖^2=‖(x:H)‖^2+‖(y:V)‖^2+‖z-(x:H)‖^2+‖w-(y:V)‖^2 := by
  have e : A (z-x) + B.adjoint (w-y)=0 ∧ B (z-x)=0 := by
    simp only [map_sub]
    exact ⟨by rw [sub_add_sub_comm,hp,sub_self],sub_eq_zero.mpr hd⟩
  have hh := (saddle_kernel A B ha (z-x) (w-y)).mp e
  have h1 := x.property (z-x) (show z-(x:H) ∈ A.ker ⊓ B.ker from ⟨hh.1,hh.2.1⟩)
  have h2 := y.property (w-y) hh.2.2
  rw [real_inner_comm] at h1 h2
  have n1 := norm_add_sq_real (x:H) (z-x)
  have n2 := norm_add_sq_real (y:V) (w-y)
  rw [add_sub_cancel,h1] at n1
  rw [add_sub_cancel,h2] at n2
  linarith

noncomputable def reducedAlpha (A : H →L[ℝ] H) (B : H →L[ℝ] V) :=
  sInf {v : ℝ | ∃ x ∈ primalSpace A B, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}

theorem original_alpha_iff (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hc : IsClosed (B.range : Set V)) (x₀ : primalSpace A B) (hn : B (x₀:H)=0) (hx : ‖x₀‖=1) :
    Function.Bijective (block (reducedA A B) (reducedB A B)) ↔ 0<reducedAlpha A B := by
  rw [original_invertibility A B ha hc]
  let values := {v : ℝ | ∃ x ∈ primalSpace A B, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}
  have hnon : values.Nonempty := ⟨_,x₀,x₀.property,hn,hx,rfl⟩
  have hlow : BddBelow values := ⟨0,by rintro _ ⟨x,_,_,_,rfl⟩; exact ha.inner_nonneg_left x⟩
  constructor
  · rintro ⟨c,hc',hh⟩
    apply hc'.trans_le (le_csInf hnon ?_)
    rintro _ ⟨x,hu,hB,hx',rfl⟩
    simpa only [hx',one_pow,mul_one] using hh x hu hB
  · intro hp
    refine ⟨reducedAlpha A B,hp,?_⟩
    intro x hu hB
    by_cases h : x=0
    · simp [h]
    let a := ‖x‖⁻¹
    have hnorm : ‖x‖≠0 := norm_ne_zero_iff.mpr h
    have hn' : ‖a • x‖=1 := by simp [a,norm_smul,hnorm]
    have hh := csInf_le hlow (show inner ℝ (A (a • x)) (a • x) ∈ values from
      ⟨_,(primalSpace A B).smul_mem a hu,by simp [hB],hn',rfl⟩)
    change reducedAlpha A B ≤ _ at hh
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at hh
    dsimp [a] at hh
    field_simp [hnorm] at hh
    nlinarith only [hh]

theorem trivial_kernel_invertible (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hc : IsClosed (B.range : Set V))
    (hz : ∀ x ∈ primalSpace A B, B x=0 → x=0) :
    IsUnit (block (reducedA A B) (reducedB A B)) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,original_invertibility A B ha hc]
  exact ⟨1,zero_lt_one,by intro x hu hx; simp [hz x hu hx]⟩

theorem original_bounded_inverse_iff (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hc : IsClosed (B.range : Set V)) (x₀ : primalSpace A B) (hn : B (x₀:H)=0) (hx : ‖x₀‖=1) :
    IsUnit (block (reducedA A B) (reducedB A B)) ↔ 0<reducedAlpha A B := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,original_alpha_iff A B ha hc x₀ hn hx]

end Saddle
