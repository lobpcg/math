import Saddle.Negative

namespace Saddle
open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem positive_bijective_iff_coercive (T : H →L[ℝ] H) (hT : T.IsPositive) :
    Function.Bijective T ↔ ∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2 ≤ inner ℝ (T x) x := by
  constructor
  · rintro ⟨hi,ho⟩
    let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
    let L := E.symm.toContinuousLinearMap
    have TL (q : H) : T (L q)=q := E.apply_symm_apply q
    let a := ‖L‖+1
    have ha : 0 < a := by dsimp [a]; linarith [norm_nonneg L]
    refine ⟨1/a,by positivity,?_⟩
    intro x
    have hpos := hT.inner_nonneg_left (x-(1/a) • L x)
    rw [form_sub T hT.isSymmetric,TL] at hpos
    have he : inner ℝ (T x) (L x) = ‖x‖^2 := by
      calc
        _ = inner ℝ x (T (L x)) := hT.isSymmetric x (L x)
        _ = _ := by rw [TL,real_inner_self_eq_norm_sq]
    rw [he] at hpos
    have hbound : inner ℝ x (L x) ≤ a*‖x‖^2 := by
      have := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg x)
      dsimp only [a]; nlinarith [real_inner_le_norm x (L x),sq_nonneg ‖x‖]
    have htwo := mul_le_mul_of_nonneg_left hbound (sq_nonneg (1/a))
    have hid : (1/a)^2*(a*‖x‖^2) = (1/a)*‖x‖^2 := by field_simp
    rw [hid] at htwo
    linarith
  · rintro ⟨e,he,h⟩; exact coercive_bijective T he h

theorem adjoint_range (B : H →L[ℝ] V) (hsurj : Function.Surjective B)
    {b : ℝ} (hb : 0 < b) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) :
    B.adjoint.range = B.kerᗮ := by
  have +nondep ha : AntilipschitzWith (b⁻¹).toNNReal B.adjoint := by
    apply B.adjoint.antilipschitz_of_bound
    intro y
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hb.le),inv_mul_eq_div,le_div_iff₀ hb,mul_comm]
    exact adjoint_lower_of_surjective B hsurj hb hB y
  rw [B.orthogonal_ker,ContinuousLinearMap.closed_range_of_antilipschitz ha]

theorem reduced_invertibility (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (hsurj : Function.Surjective B) {b : ℝ} (hb : 0 < b)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) :
    Function.Bijective (block A B) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x, B x=0 → c*‖x‖^2 ≤ inner ℝ (A x) x := by
  let N := B.ker
  let Q := N.orthogonalProjectionOnto
  let K : N →L[ℝ] N := Q.comp (A.comp N.subtypeL)
  have Kf (x : N) : K x = Q (A x) := rfl
  have Qinner (z : H) (w : N) : inner ℝ (Q z) w=inner ℝ z (w:H) :=
    N.inner_orthogonalProjectionOnto_eq_of_mem_right w z
  have Qeq (z : H) : Q z=0 ↔ z ∈ Nᗮ := by
    rw [← N.starProjection_apply_eq_zero_iff]; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have ran := adjoint_range B hsurj hb hB
  have Qadj (v : V) : Q (B.adjoint v)=0 := (Qeq _).mpr (ran ▸ (show B.adjoint v ∈ B.adjoint.range from ⟨v,rfl⟩))
  have KP : K.IsPositive := by
    apply (K.isPositive_iff).mpr
    constructor
    · intro x y
      change inner ℝ (K x) y = inner ℝ x (K y)
      rw [Kf,Kf,Qinner,real_inner_comm (Q _) x,Qinner]
      exact (hA.isSymmetric (x:H) (y:H)).trans (real_inner_comm _ _)
    · intro x; rw [Kf,Qinner]; exact hA.inner_nonneg_left _
  constructor
  · intro h
    have hkIn : Function.Injective K := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro n hn
      change K n = 0 at hn
      have An := (Qeq _).mp hn
      obtain ⟨v,hv⟩ := ran.symm ▸ An
      change B.adjoint v = A (n:H) at hv
      have eq : block A B (n,-v)=block A B (0,0) := by
        change (A (n:H)+B.adjoint (-v), B (n:H)) = (A 0+B.adjoint 0,B 0)
        simp [hv]
      exact Subtype.ext (congrArg Prod.fst (h.1 eq))
    have hkOut : Function.Surjective K := by
      intro q
      obtain ⟨⟨x,u⟩,hp⟩ := h.2 (q,0)
      have hx : B x=0 := congrArg Prod.snd hp
      have hf : A x+B.adjoint u=(q:H) := congrArg Prod.fst hp
      refine ⟨⟨x,hx⟩,?_⟩
      have hq := congrArg Q hf
      change Q (A x)=q
      simpa [Q,map_add,Qadj] using hq
    obtain ⟨e,he,hc⟩ := (positive_bijective_iff_coercive K KP).mp ⟨hkIn,hkOut⟩
    refine ⟨e,he,?_⟩
    intro x hx
    have hh := hc (⟨x,hx⟩ : N)
    rwa [Kf,Qinner] at hh
  · rintro ⟨c,hc,hco⟩
    have hK := coercive_bijective K hc (fun n => by rw [Kf,Qinner]; exact hco _ n.property)
    have kernel0 : ∀ x y, A x+B.adjoint y=0 → B x=0 → x=0 ∧ y=0 := by
      intro x y ha hx
      obtain ⟨hax,_,hay⟩ := (saddle_kernel A B hA x y).mp ⟨ha,hx⟩
      have cx := hco x hx
      rw [hax,inner_zero_left] at cx
      have hy := adjoint_lower_of_surjective B hsurj hb hB y
      rw [hay,norm_zero] at hy
      constructor
      · by_contra hne
        exact (not_lt_of_ge cx) (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne)))
      · by_contra hne
        exact (not_lt_of_ge hy) (mul_pos hb (norm_pos_iff.mpr hne))
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr; rintro ⟨x,y⟩ h
      change (A x+B.adjoint y,B x)=(0,0) at h
      obtain ⟨hx,hy⟩ := kernel0 x y (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact Prod.ext hx hy
    · rintro ⟨f,g⟩
      obtain ⟨z,hz⟩ := hsurj g
      obtain ⟨w,hw⟩ := hK.2 (Q (f-A z))
      have hr : Q (f-A (z+(w:H)))=0 := by
        change Q (A (w:H))=Q (f-A z) at hw
        rw [map_add,← sub_sub,map_sub,hw,sub_self]
      have hm := (Qeq _).mp hr
      obtain ⟨y,hy⟩ := ran.symm ▸ hm
      refine ⟨(z+(w:H),y),?_⟩
      change (A (z+(w:H))+B.adjoint y,B (z+(w:H)))=(f,g)
      change B.adjoint y = f-A (z+(w:H)) at hy
      have hw0 : B (w:H)=0 := w.property
      rw [hy,B.map_add,hw0,hz,add_zero]; congr 1; abel

end Saddle
