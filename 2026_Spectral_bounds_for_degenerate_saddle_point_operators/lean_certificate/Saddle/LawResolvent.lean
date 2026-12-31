import Saddle.LawComparison

namespace VectorLaw
open Saddle Set MeasureTheory ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] 

theorem inverseLow (A : H →L[ℝ] H) (ha : A.IsPositive) {d s v : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hv : 0 ≤ v) (z y : H)
    (hy : d • y + s • A y = z) (hz : inner ℝ (A z) z ≤ v * ‖z‖^2) :
    (d+s*v)⁻¹*‖z‖^2 ≤ inner ℝ y z := by
  let a := d+s*v
  have h : 0 < a := by unfold a;positivity
  let T := d • ContinuousLinearMap.id ℝ H + s • A
  have hT (u : H) : T u = d • u + s • A u := rfl
  have sy : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    rw [hT,hT,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,show inner ℝ (A x) y = inner ℝ x (A y) from ha.isSymmetric x y]
  have ht : T y = z := hy
  have bound : inner ℝ (T z) z ≤ a * ‖z‖^2 := by
    rw [hT,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left hz hs.le]
  have pos (w : H) : 0 ≤ inner ℝ (T w) w := by
    rw [hT,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_nonneg (by positivity) (mul_nonneg hs.le (ha.inner_nonneg_left _))
  have p := pos (a • y-z)
  rw [map_sub,map_smul,ht,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    sy z y,ht,real_inner_comm y z,real_inner_self_eq_norm_sq] at p
  apply (inv_mul_le_iff₀ h).mpr
  apply (mul_le_mul_iff_right₀ h).mp
  nlinarith only [p,bound]

theorem inverseHigh (A : H →L[ℝ] H) {d s u : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hu : 0 ≤ u) (z y : H)
    (hy : d • y + s • A y = z) (hz : u*‖y‖^2 ≤ inner ℝ (A y) y) :
    inner ℝ y z ≤ (d+s*u)⁻¹*‖z‖^2 := by
  have h : 0 < d+s*u := by positivity
  have he : inner ℝ y z = d*‖y‖^2 + s*inner ℝ (A y) y := by
    rw [real_inner_comm,←hy,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have w := square_bound h 1 y z
  simp only [mul_one,one_pow,one_div] at w
  nlinarith only [he,w,mul_le_mul_of_nonneg_left hz hs.le]

theorem scalarBand (μ : Measure ℝ) [IsProbabilityMeasure μ] {M d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (_hv : v ≤ M) :
    let f (w : ℝ) := (d+s*w)⁻¹
    let J (z : ℝ) := ∫ w in Icc z M, f w ∂μ
    let m (z : ℝ) := μ.real (Icc z M)
    f v * (m u - m v) ≤ J u-J v ∧ J u-J v ≤ f u * (m u-m v) := by
  intro f J m
  have dec {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f b ≤ f a :=
    one_div_le_one_div_of_le (by positivity : 0 < d+s*a)
      (add_le_add_right (mul_le_mul_of_nonneg_left hab hs.le) d) |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  have subset : Icc v M ⊆ Icc u M := Icc_subset_Icc huv.le le_rfl
  let D := Icc u M \ Icc v M
  have hi : IntegrableOn f (Icc u M) μ := by
    have c : ContinuousOn f (Icc u M) := by
      apply ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun w : ℝ => d+s*w) (Icc u M))
      intro w hw
      have : 0 ≤ w := hu.trans hw.1
      dsimp; positivity
    exact c.integrableOn_compact isCompact_Icc
  have hd' : IntegrableOn f D μ := hi.mono_set sdiff_subset
  have md : MeasurableSet D := measurableSet_Icc.diff measurableSet_Icc
  have mid : μ.real D = m u-m v := measureReal_sdiff subset measurableSet_Icc
  have val : J u-J v = ∫ w in D, f w ∂μ := (setIntegral_sdiff measurableSet_Icc hi subset).symm
  rw [val,←mid,mul_comm (f v),mul_comm (f u),←smul_eq_mul,←smul_eq_mul,←setIntegral_const,←setIntegral_const]
  constructor
  · apply setIntegral_mono_on (integrableOn_const (by finiteness)) hd' md
    intro w hw
    exact dec (hu.trans hw.1.1) (le_of_not_ge (fun h => hw.2 ⟨h,hw.1.2⟩))
  · apply setIntegral_mono_on hd' (integrableOn_const (by finiteness)) md
    intro w hw
    exact dec hu hw.1.1
end
end VectorLaw
