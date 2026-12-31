import Saddle.Resolvent
import Saddle.CapExample

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem adjoint_lower_of_surjective (B : H →L[ℝ] V) (honto : Function.Surjective B)
    {b : ℝ} (hb : 0 < b) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) (y : V) :
    b*‖y‖ ≤ ‖B.adjoint y‖ := by
  obtain ⟨x,hx⟩ := honto y
  let z := x-B.ker.starProjection x
  have hn : B (B.ker.starProjection x) = 0 := (B.ker.orthogonalProjectionOnto x).property
  have hz : B z=y := by simp [z,hn,hx]
  have hl := hB z (Submodule.sub_starProjection_mem_orthogonal (K:=B.ker) x)
  rw [hz] at hl
  have hcs := real_inner_le_norm (B.adjoint y) z
  rw [B.adjoint_inner_left,hz,real_inner_self_eq_norm_sq] at hcs
  by_cases hy : y=0
  · simp [hy]
  apply (le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy))
  nlinarith only [mul_le_mul_of_nonneg_left hcs hb.le,mul_le_mul_of_nonneg_left hl (norm_nonneg (B.adjoint y))]

theorem negative_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (hsurj : Function.Surjective B) {M b s : ℝ} (hM : 0 ≤ M)
    (hupper : ∀ x, inner ℝ (A x) x ≤ M*‖x‖^2)
    (hb : 0 < b) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) (hs : 0 < s)
    (hsmall : s < 2*b^2/(Real.sqrt (M^2+4*b^2)+M)) : -s ∉ spectrum ℝ (block A B) := by
  let T : H →L[ℝ] H := A + s • ContinuousLinearMap.id ℝ H
  have Tf (x : H) : T x=A x+s • x := rfl
  have Ts : T.IsSymmetric := by
    intro x y
    change inner ℝ (T x) y = inner ℝ x (T y)
    simp [Tf,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    exact hA.isSymmetric x y
  have Tlow (x : H) : s*‖x‖^2 ≤ inner ℝ (T x) x := by
    rw [Tf,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]; linarith [hA.inner_nonneg_left x]
  have Tup (x : H) : inner ℝ (T x) x ≤ (M+s)*‖x‖^2 := by
    rw [Tf,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]; linarith [hupper x]
  obtain ⟨hi,ho⟩ := coercive_bijective T hs Tlow
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
  let L := E.symm.toContinuousLinearMap
  have TL (q : H) : T (L q)=q := E.apply_symm_apply q
  have LT (q : H) : L (T q)=q := E.symm_apply_apply q
  let a := M+s
  have ha : 0 < a := by dsimp [a]; linarith
  have bound (q : H) : ‖q‖^2/a ≤ inner ℝ q (L q) := by
    have hq := Tlow (L q - (1/a) • q)
    have hpos := le_trans (mul_nonneg hs.le (sq_nonneg _)) hq
    rw [form_sub T Ts,TL,real_inner_self_eq_norm_sq] at hpos
    have hup := mul_le_mul_of_nonneg_left (Tup q) (sq_nonneg (1/a))
    change _ ≤ (1/a)^2*(a*‖q‖^2) at hup
    have id₁ : (1/a)^2*(a*‖q‖^2)=‖q‖^2/a := by field_simp
    rw [id₁] at hup
    simp only [div_eq_mul_inv] at hpos hup ⊢
    linarith
  let W : V →L[ℝ] V := (B.comp (L.comp B.adjoint)) - s • ContinuousLinearMap.id ℝ V
  have Wf (v : V) : W v = B (L (B.adjoint v))-s • v := rfl
  have hsg := (negative_endpoint hb hM).2.2 s hs hsmall
  have hgap : 0 < b^2/a-s := by
    apply sub_pos.mpr; apply (lt_div_iff₀ ha).mpr; exact hsg
  have Winv : Function.Bijective W := by
    apply coercive_bijective W hgap
    intro v
    rw [Wf,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm v (B _),← B.adjoint_inner_left]
    have hlow := adjoint_lower_of_surjective B hsurj hb hB v
    have hsq : b^2*‖v‖^2 ≤ ‖B.adjoint v‖^2 := by
      nlinarith [sq_le_sq' (show -‖B.adjoint v‖ ≤ b*‖v‖ by
        linarith [norm_nonneg (B.adjoint v),mul_nonneg hb.le (norm_nonneg v)]) hlow]
    have htot := le_trans (div_le_div_of_nonneg_right hsq ha.le) (bound (B.adjoint v))
    simp only [div_eq_mul_inv] at htot ⊢
    linarith
  have iffSolve (x : H) (y : V) (f : H) (g : V) :
      shifted A B (-s) (x,y) = (f,g) ↔ x=L (f-B.adjoint y) ∧ W y=B (L f)-g := by
    change (A x + B.adjoint y - (-s) • x, B x - (-s) • y) = (f,g) ↔ _
    rw [Prod.mk.injEq,neg_smul,neg_smul,sub_neg_eq_add,sub_neg_eq_add]
    constructor
    · rintro ⟨hf,hg⟩
      have hT : T x=f-B.adjoint y := by rw [Tf,←hf]; abel
      have hxl : x=L (f-B.adjoint y) := by rw [← hT,LT]
      refine ⟨hxl,?_⟩
      rw [Wf,←hg,hxl,map_sub,map_sub]; abel
    · rintro ⟨hxl,hw⟩
      have hT : T x=f-B.adjoint y := by rw [hxl,TL]
      rw [Tf] at hT
      constructor
      · calc
          _ = (A x+s • x) + B.adjoint y := by abel
          _ = _ := by rw [hT]; abel
      · rw [Wf] at hw
        rw [hxl,map_sub,map_sub]
        rw [← sub_eq_zero] at hw ⊢
        convert congrArg Neg.neg hw using 1 <;> abel
  have hshift : Function.Bijective (shifted A B (-s)) := by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨f,g⟩
    obtain ⟨y,hy,hu⟩ := (Function.bijective_iff_existsUnique _).mp Winv (B (L f)-g)
    refine ⟨(L (f-B.adjoint y),y),(iffSolve ..).mpr ⟨rfl,hy⟩,?_⟩
    rintro ⟨z,v⟩ hv
    obtain ⟨hz,hw⟩ := (iffSolve ..).mp hv
    have hvy := hu v hw
    cases hvy; exact Prod.ext hz rfl
  exact (spectrum_iff_pencil A B (neg_ne_zero.mpr hs.ne')).mpr ((schur_bijective A B (neg_ne_zero.mpr hs.ne')).mp hshift)
end Saddle
