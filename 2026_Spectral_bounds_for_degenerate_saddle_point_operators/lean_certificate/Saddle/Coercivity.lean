import Saddle.Operators
import Saddle.Scalar
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

namespace Saddle
open ContinuousLinearMap InnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Uniform positivity implies bijectivity for a continuous real Hilbert-space operator. -/
theorem coercive_bijective (T : H →L[ℝ] H) {e : ℝ} (he : 0 < e)
    (h : ∀ x, e*‖x‖^2 ≤ inner ℝ (T x) x) : Function.Bijective T := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hL : IsCoercive L := ⟨e,he,fun x => by simpa [L,pow_two,mul_assoc] using h x⟩
  have eq (x : H) : T x = hL.continuousLinearEquivOfBilin x := by
    apply hL.unique_continuousLinearEquivOfBilin
    intro w; rfl
  exact (funext eq) ▸ hL.continuousLinearEquivOfBilin.bijective

omit [CompleteSpace H] in
theorem form_sub (C : H →L[ℝ] H) (hc : C.IsSymmetric) (x n : H) (u : ℝ) :
    inner ℝ (C (x-u • n)) (x-u • n) = inner ℝ (C x) x - 2*u*inner ℝ (C x) n +
      u^2*inner ℝ (C n) n := by
  have hs : inner ℝ (C n) x = inner ℝ (C x) n := (hc n x).trans (real_inner_comm _ _)
  simp [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs]
  ring

omit [CompleteSpace H] in
/-- A quadratic-form proof of the inverse-chord estimate, without an operator inverse. -/
theorem weighted_form_bound (C : H →L[ℝ] H) (hc : C.IsPositive) (t d s q : ℝ)
    (ht : 0 < t) (hd : 0 < d) (hs : 0 < s)
    (hupper : ∀ x, inner ℝ (C x) x ≤ t * inner ℝ x x) (x n : H) :
    2*q*inner ℝ x n - q^2 * (inner ℝ n n/d - s*inner ℝ (C n) n/(d*(d+s*t))) ≤
      d*inner ℝ x x + s*inner ℝ (C x) x := by
  let u := q/d
  let v := q/(d+s*t)
  have hdt : 0 < d+s*t := by positivity
  have hi := hupper (x-u • n)
  rw [form_sub C hc.isSymmetric] at hi
  have hsym : inner ℝ n x = inner ℝ x n := real_inner_comm _ _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hsym] at hi
  have hj := hc.inner_nonneg_left (x-v • n)
  rw [form_sub C hc.isSymmetric] at hj
  have hh := add_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hi)) (mul_nonneg hdt.le hj)
  have hid :
      d*(t*((inner ℝ x x-u*inner ℝ x n)-(u*inner ℝ x n-u*(u*inner ℝ n n))) -
        (inner ℝ (C x) x-2*u*inner ℝ (C x) n+u^2*inner ℝ (C n) n)) +
      (d+s*t)*(inner ℝ (C x) x-2*v*inner ℝ (C x) n+v^2*inner ℝ (C n) n) =
      t*(d*inner ℝ x x+s*inner ℝ (C x) x-(2*q*inner ℝ x n-q^2*(inner ℝ n n/d-
        s*inner ℝ (C n) n/(d*(d+s*t))))) := by
    dsimp [u,v]; field_simp; ring
  rw [hid] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ht)

/-- A uniform positive lower bound for the shifted pencil from the paper's reduced form data.
The subspace is the kernel of the actual constraint map. -/
theorem positive_pencil (A C : H →L[ℝ] H) (B : H →L[ℝ] V) {t c b s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t) (hs : 0 < s) (hsr : s < root b t c)
    (hC : C.IsPositive) (hCA : ∀ x, inner ℝ (C x) x ≤ inner ℝ (A x) x)
    (hCt : ∀ x, inner ℝ (C x) x ≤ t*inner ℝ x x)
    (hN : ∀ n, B n = 0 → c*inner ℝ n n ≤ inner ℝ (C n) n)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) :
    ∃ e : ℝ, 0 < e ∧ ∀ x, e*‖x‖^2 ≤ inner ℝ (pencil A B s x) x := by
  have hp := root_spec hb hc hct
  have hsb : s < b := hsr.trans_le (hp.1.2.trans (min_le_right ..))
  have hst : s ≤ min t b := hsr.le.trans hp.1.2
  have hpoly := (root_test hb hc hct hs.le hst).2.mp hsr
  let d := b^2-s^2
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hsb) (show 0 < b+s by linarith)]
  have ht : 0 < t := hc.trans_le hct
  have hdt : 0 < d+s*t := by positivity
  let k := b^2-b^4*(1/d-s*c/(d*(d+s*t)))
  have hk : 0 < k := by
    have hmar := chord_margin b t c s
    have hpos : 0 < d*(d+s*t)-b^2*(d+s*t-s*c) := by
      change 0 < (b^2-s^2)*(b^2-s^2+s*t)-b^2*(b^2-s^2+s*t-s*c)
      rw [hmar]; exact mul_pos hs hpoly
    have hid : k*(d*(d+s*t)) = b^2*(d*(d+s*t)-b^2*(d+s*t-s*c)) := by
      dsimp [k]; field_simp
    exact pos_of_mul_pos_left (hid ▸ mul_pos (sq_pos_of_pos hb) hpos) (mul_pos hd hdt).le
  let e := k*d/(k+b^2)
  have hkq : 0 < k+b^2 := by positivity
  refine ⟨e,by dsimp [e]; positivity,?_⟩
  intro x
  let n : H := B.ker.starProjection x
  have hn : B n=0 := B.ker.orthogonalProjectionOnto x |>.property
  have ho := B.ker.starProjection_inner_eq_zero x n (show n ∈ B.ker from hn)
  change inner ℝ (x-n) n = 0 at ho
  rw [inner_sub_left] at ho
  have hop : inner ℝ x n = inner ℝ n n := sub_eq_zero.mp ho
  have hbn := hB (x-n) (Submodule.sub_starProjection_mem_orthogonal (K:=B.ker) x)
  rw [map_sub,hn,sub_zero] at hbn
  have normdiff : ‖x-n‖^2 = ‖x‖^2-‖n‖^2 := by
    rw [norm_sub_sq_real,hop,real_inner_self_eq_norm_sq]; ring
  have hb2 : b^2*(‖x‖^2-‖n‖^2) ≤ ‖B x‖^2 := by
    rw [← normdiff]; nlinarith [sq_le_sq' (show -(‖B x‖) ≤ b*‖x-n‖ by linarith [norm_nonneg (B x),mul_nonneg hb.le (norm_nonneg (x-n))]) hbn]
  have hc0 := hC.inner_nonneg_left x
  have hh := weighted_form_bound C hC t d s (b^2) ht hd hs hCt x n
  rw [hop,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  have hnc := hN n hn
  rw [real_inner_self_eq_norm_sq] at hnc
  have hco : 0 ≤ b^4*(s/(d*(d+s*t)))*(inner ℝ (C n) n-c*‖n‖^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hnc)
  have hlow : k*‖n‖^2 ≤ d*‖x‖^2+s*inner ℝ (C x) x-b^2*‖n‖^2 := by
    dsimp only [k]
    simp only [div_eq_mul_inv] at hh hco ⊢
    nlinarith only [hh,hco]
  have hraw : d*‖x‖^2-b^2*‖n‖^2 ≤ d*‖x‖^2+s*inner ℝ (C x) x-b^2*‖n‖^2 :=
    by nlinarith [mul_nonneg hs.le hc0]
  have hcow := add_le_add (mul_le_mul_of_nonneg_left hlow (sq_nonneg b))
    (mul_le_mul_of_nonneg_left hraw hk.le)
  have hfin : e*‖x‖^2 ≤ d*‖x‖^2+s*inner ℝ (C x) x-b^2*‖n‖^2 := by
    dsimp only [e]; rw [div_mul_eq_mul_div,div_le_iff₀ hkq]; linarith only [hcow]
  simp only [pencil,inner_sub_left,inner_add_left,real_inner_smul_left,adjoint_inner_left,real_inner_self_eq_norm_sq]
  dsimp only [d] at hfin
  nlinarith only [hfin,hb2,mul_le_mul_of_nonneg_left (hCA x) hs.le]

end Saddle
