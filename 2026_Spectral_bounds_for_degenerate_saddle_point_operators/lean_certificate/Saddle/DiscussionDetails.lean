import Saddle.NormalizedEdge
import Saddle.PublishedComparisons
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Saddle

theorem kernel_denominator_derivative (b a s : ℝ) :
    HasDerivAt (fun x : ℝ => b^2+x*a-x^2) (a-2*s) s := by
  convert ((hasDerivAt_const s (b^2)).add ((hasDerivAt_id s).mul_const a)).sub
    ((hasDerivAt_id s).pow 2) using 1 <;> first | rfl | norm_num

theorem reciprocal_first_derivative (b a s : ℝ) (h : b^2+s*a-s^2≠0) :
    HasDerivAt (fun x : ℝ => 1/(b^2+x*a-x^2)) ((2*s-a)/(b^2+s*a-s^2)^2) s := by
  convert (hasDerivAt_const s (1:ℝ)).div (kernel_denominator_derivative b a s) h using 1
  ring

theorem reciprocal_second_derivative (b a s : ℝ) (h : b^2+s*a-s^2≠0) :
    HasDerivAt (fun x : ℝ => (2*x-a)/(b^2+x*a-x^2)^2)
      (2*((a-2*s)^2+(b^2+s*a-s^2))/(b^2+s*a-s^2)^3) s := by
  have nq : HasDerivAt (fun x : ℝ => 2*x-a) 2 s := by
    convert ((hasDerivAt_id s).const_mul 2).sub (hasDerivAt_const s a) using 1 <;> first | rfl | norm_num
  convert nq.div ((kernel_denominator_derivative b a s).pow 2) (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply]
  set d := b^2+s*a-s^2
  change 2*((a-2*s)^2+d)/d^3 = (2*d^2-(2*s-a)*(2*d^(2-1)*(a-2*s)))/(d^2)^2
  field_simp
  ring

theorem envelope_initial_derivative {b m t k j : ℝ} (hb : 0<b) :
    HasDerivAt (envelope b m t k j) (-(m*(k^2-j^2)+t*j^2)/b^2) 0 := by
  have h0 : ∀ a : ℝ, b^2+0*a-(0:ℝ)^2≠0 := by intro a; simp [hb.ne']
  let T (v : ℝ) := fun s : ℝ => 1/(b^2+s*v-s^2)
  have base (v : ℝ) : HasDerivAt (T v) (-v/(b^2)^2) 0 := by
    simpa [T] using reciprocal_first_derivative b v 0 (h0 v)
  have hh := ((((base 0).const_mul (1-k^2)).add ((base m).const_mul (k^2-j^2))).add
    ((base t).const_mul (j^2))).const_mul (b^2)
  convert hh using 1
  · ext x; simp [T,envelope,div_eq_mul_inv]
  · field_simp; ring

theorem normalized_envelope_iff {m t j s : ℝ} (hm : 0<m) (hmt : m≤t)
    (hms : m≤s) (hs1 : s<1) :
    envelope 1 m t 1 j s ≤ 1 ↔ (s-m)*(1+s*(t-s)) ≤ j^2*(t-m) := by
  have hs := hm.trans_le hms
  have hm' := (denom_pos hs.le hs1 hm.le)
  have ht' := (denom_pos hs.le hs1 (hm.le.trans hmt))
  simp only [one_pow] at hm' ht'
  rw [envelope_identity 1 j hs.le hs1 hm.le (hm.le.trans hmt),
    SaddleReview.normalized_slope m t j s hm.le (hm.le.trans hmt) hs.le hs1]
  constructor
  · intro h
    have hfrac : ((s-m)*(1+s*(t-s))-j^2*(t-m))/((1+s*m-s^2)*(1+s*t-s^2)) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hs
    have := (div_le_iff₀ (mul_pos hm' ht')).mp hfrac
    linarith
  · intro h
    have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mul_pos hm' ht').le
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hh]

/-- Determinant and trace for the weighted sum of the two rank-one projections. -/
theorem weighted_projection_trace_det (m b k u s : ℝ) (hu : k^2+u^2=1) :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      !![s*m+b^2*u^2,b^2*u*k; b^2*u*k,b^2*k^2]
    H.trace = s*m+b^2 ∧ H.det = s*m*b^2*k^2 ∧
      (H-s^2 • 1).det = s*cubic b m (m*k^2) s := by
  dsimp only
  constructor
  · simp [Matrix.trace,Fin.sum_univ_two,Matrix.diag]
    nlinarith [congrArg (fun v => b^2*v) hu]
  constructor
  · rw [Matrix.det_fin_two]; simp; ring
  · rw [Matrix.det_fin_two]; simp [cubic]
    nlinarith only [congrArg (fun v => s^2*b^2*v) hu]
end Saddle
