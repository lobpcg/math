import Saddle.ProfileClosureExamples
import Saddle.SupCapEnvelope

namespace Saddle
open MeasureTheory Set

/-- The two printed four-place values in the uniform example have errors
    strictly smaller than half a unit in the last place. -/
theorem profile_uniform_four_places :
    |(Real.sqrt 2 - 1) - 4142/10000| < 1/20000 ∧
    |profileEdge (uniformMeasure 1) 1 - 4617/10000| < 1/20000 := by
  constructor
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hx := Real.sqrt_nonneg 2
    rw [abs_lt]
    constructor <;> nlinarith
  let s : ℝ := 9233/20000
  have hs : 0 < s := by norm_num [s]
  have hs1 : s < 1 := by norm_num [s]
  have hsum := Real.sum_le_exp_of_nonneg hs.le 7
  have hsmall : 1 + s / (1-s^2) <
      ∑ i ∈ Finset.range 7, s^i/(i.factorial : ℝ) := by
    norm_num [s,Finset.sum_range_succ,Nat.factorial]
  have hlog : Real.log (1+s/(1-s^2)) < s := by
    exact (Real.log_lt_iff_lt_exp (by norm_num [s])).mpr (hsmall.trans_le hsum)
  have hF : profileF (uniformMeasure 1) 1 s < 1 := by
    rw [profileF_uniform zero_lt_one hs hs1,one_pow,mul_one,one_div,inv_mul_lt_iff₀ hs,mul_one]
    exact hlog
  let _ := uniformMeasure_isProbability zero_lt_one
  obtain ⟨he,heb,hroot⟩ := profileEdge_uniform_interior (Λ:=1) (b:=1) zero_lt_one zero_lt_one
  have hEq := (profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp he heb).1
  rw [hroot,sub_self] at hEq
  have hzero := (mul_eq_zero.mp hEq.symm).resolve_left he.ne'
  have hlt : s < profileEdge (uniformMeasure 1) 1 := by
    by_contra! hle
    have hmono := (profileSlope_strictMono (uniformMeasure 1) uniformMeasure_supp zero_lt_one).monotoneOn
      ⟨he.le,heb⟩ ⟨hs.le,hs1⟩ hle
    rw [hzero] at hmono
    linarith [(profileF_sub_one_eq (uniformMeasure 1) uniformMeasure_supp hs hs1).1,
      mul_nonneg hs.le hmono]
  rw [abs_lt]
  have hup := uniform_unit_cap_and_root_bracket.2.2.2
  unfold s at hlt
  constructor <;> linarith

/-- One statement retains the actual cap heights and their unique optimal height. -/
theorem profile_uniform_best :
    let s := Real.sqrt 2 - 1
    let e := profileEdge (uniformMeasure 1) 1
    2*s ∈ Ioc 0 1 ∧
    (∀ t ∈ Ioc 0 1, root 1 t (t - t^2/2) ≤ s ∧ (root 1 t (t - t^2/2) = s ↔ t = 2*s)) ∧
    1 + s + s^2/2 = 3/2 ∧ 3/2 < Real.exp s ∧
    profileF (uniformMeasure 1) 1 s = Real.log (3/2)/s ∧
    Real.log (3/2)/s < 1 ∧ s < e := by
  intro s e
  have h := uniform_cap_optimum
  refine ⟨h.1,?_,?_,?_,uniform_cap_strict⟩
  · intro t ht
    rw [← uniform_cap_integral ht]
    exact h.2 t ht
  · unfold s
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · have hs : 0 < s := by
      have ht : 0 < 2*s := h.1.1
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 3/2)).mp
      (by simpa only [one_mul] using (div_lt_iff₀ hs).mp uniform_cap_strict.2.1)

end Saddle
