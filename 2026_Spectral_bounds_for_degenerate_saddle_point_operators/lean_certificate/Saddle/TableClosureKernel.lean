import Saddle.Profile

/-! The second derivative representation in the remark following
    Proposition 4.2. The proof splits at the actual argument of the
    cap and uses a primitive on each closed subinterval. -/
namespace Saddle
open MeasureTheory Set

/-- The density of the positive cap mixture in the full curve test. -/
noncomputable def tableCapDensity (b s x : ℝ) : ℝ :=
  2 * b^2 * (b^2 - s^2) * s / (b^2 - s^2 + s*x)^3

theorem table_cap_density {b s x : ℝ} (hs : 0 < s) (hsb : s < b) (hx : 0 ≤ x) :
    HasDerivAt (profilePhiDeriv b s) (-tableCapDensity b s x) x ∧
    0 < tableCapDensity b s x := by
  have hb := hs.trans hsb
  have hd : 0 < b^2 - s^2 := by nlinarith
  have hden := profile_denom_pos hs hsb hx
  constructor
  · have h₁ : HasDerivAt (fun y : ℝ => b^2-s^2+s*y) (0+s*1) x :=
      (hasDerivAt_const x (b^2-s^2)).add ((hasDerivAt_id x).const_mul s)
    have h₂ := (hasDerivAt_const x (b^2*(b^2-s^2))).div (h₁.pow 2) (pow_ne_zero 2 hden.ne')
    unfold profilePhiDeriv
    convert h₂ using 1
    unfold tableCapDensity
    simp only [Pi.pow_apply]
    field_simp
    ring
  · unfold tableCapDensity
    exact div_pos (by positivity) (pow_pos hden 3)

theorem table_curve_representation {b s M x : ℝ} (hs : 0 < s) (hsb : s < b)
    (hx : 0 ≤ x) (hM : x ≤ M) :
    profilePhi b s x = profilePhiDeriv b s M * x +
      ∫ t in (0:ℝ)..M, -deriv (profilePhiDeriv b s) t * min x t := by
  let f := fun t : ℝ => -deriv (profilePhiDeriv b s) t * min x t
  have heq (t : ℝ) (ht : 0 ≤ t) : f t = tableCapDensity b s t * min x t := by
    dsimp [f]
    rw [(table_cap_density hs hsb ht).1.deriv, neg_neg]
  have hc {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
      IntervalIntegrable f volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac]
    have hcont : ContinuousOn (fun t => tableCapDensity b s t * min x t) (Icc a c) := by
      intro t ht
      have hn := pow_ne_zero 3 (profile_denom_pos hs hsb (ha.trans ht.1)).ne'
      have hcont : ContinuousAt (tableCapDensity b s) t :=
        continuousAt_const.div
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 3) hn
      exact (hcont.mul (continuousAt_const.min continuousAt_id)).continuousWithinAt
    exact hcont.congr (fun t ht => heq t (ha.trans ht.1))
  have hL : ∀ t ∈ uIcc 0 x, HasDerivAt
      (fun t => profilePhi b s t - t * profilePhiDeriv b s t) (f t) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    rw [heq t ht.1,min_eq_right ht.2]
    have h := (profilePhi_hasDerivAt hs hsb ht.1).sub
      ((hasDerivAt_id t).mul (table_cap_density hs hsb ht.1).1)
    convert h using 1
    · rfl
    · change _ = _ - (_ + t * _)
      ring
  have hR : ∀ t ∈ uIcc x M, HasDerivAt
      (fun t => -x * profilePhiDeriv b s t) (f t) t := by
    intro t ht
    rw [uIcc_of_le hM] at ht
    rw [heq t (hx.trans ht.1),min_eq_left ht.1]
    have h := (table_cap_density hs hsb (hx.trans ht.1)).1.const_mul (-x)
    convert h using 1
    ring
  have il := hc le_rfl hx
  have ir := hc hx hM
  change _ = _ + ∫ t in (0:ℝ)..M, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hL il,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hR ir]
  have zero : profilePhi b s 0 = 0 := by simp [profilePhi]
  rw [zero]
  ring

end Saddle
