import Saddle.Cut
import Saddle.Exact
import Saddle.Benchmark
namespace Saddle

theorem saturated_root {t b : ℝ} (ht : 0<t) (hb : 0<b) : root b t t = min t b := by
  obtain ⟨r,hr,hu⟩ := cubic_unique_root hb ht le_rfl
  have hm : cubic b t t (min t b)=0 := by
    rcases le_total t b with hh|hh
    · rw [min_eq_left hh]; unfold cubic; ring
    · rw [min_eq_right hh]; unfold cubic; ring
  exact (hu _ (root_spec hb ht le_rfl)).trans (hu _ ⟨⟨lt_min ht hb,le_rfl⟩,hm⟩).symm

theorem galerkin_fullnorm_cubic {M c : ℝ} (hc : 0<c) (hc1 : c<1) (hM : 1≤M) :
    root 1 M c < Real.sqrt (c/M) := by
  have hMp : 0<M := by linarith
  have hd : 0 < c/M := div_pos hc hMp
  have hq := Real.sqrt_pos_of_pos hd
  have hq2 := Real.sq_sqrt hd.le
  have hl : Real.sqrt (c/M)<1 := by
    have hlt : c/M<1 := (div_lt_one hMp).mpr (by linarith)
    nlinarith
  have hmul := (eq_div_iff hMp.ne').mp hq2
  apply lt_of_not_ge; intro h
  have hz := (root_test (b:=1) (t:=M) (c:=c) (by norm_num) hc (by linarith) hq.le
    (le_min (by linarith) hl.le)).1.mp h
  unfold cubic at hz
  nlinarith [mul_pos hq (mul_pos (sub_pos.mpr hl) (show 0 < 1+Real.sqrt (c/M) by linarith))]

theorem projector_error {e q k a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : a ≤ q+e) (hid : k^2 = 1-a^2) : 1-(min 1 (q+e))^2 ≤ k^2 := by
  rw [hid]
  have h := le_min ha1 hq
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ min 1 (q+e)+a by linarith)]

/-- Direct sum with arbitrary zero modes preserves the invertibility of a nonzero shift. -/
theorem add_zero_modes {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    (f : X → X) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (fun (p : X × Z) => (f p.1-s • p.1,-s • p.2)) ↔
      Function.Bijective (fun x => f x-s • x) := by
  have hb : Function.Bijective (fun z : Z => -s • z) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun z => (-s)⁻¹ • z,?_,?_⟩ <;> intro z <;> simp [smul_smul,hs]
  constructor
  · rintro ⟨hi,ho⟩
    constructor
    · intro x y h; exact congrArg Prod.fst (@hi (x,0) (y,0) (Prod.ext h rfl))
    · intro y; obtain ⟨p,hp⟩ := ho (y,0); exact ⟨p.1,congrArg Prod.fst hp⟩
  · rintro ⟨hi,ho⟩
    constructor
    · intro x y he; exact Prod.ext (hi (congrArg Prod.fst he)) (hb.1 (congrArg Prod.snd he))
    · rintro ⟨x,y⟩; obtain ⟨a,ha⟩ := ho x; obtain ⟨b,hb'⟩ := hb.2 y
      exact ⟨(a,b),Prod.ext ha hb'⟩
end Saddle
