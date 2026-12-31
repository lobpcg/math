import Saddle.Scalar

namespace Saddle

noncomputable def slopeTerm (b a s : ℝ) := (s-a)/(b^2+s*a-s^2)
noncomputable def slope (b m t k j s : ℝ) :=
  (1-k^2)*slopeTerm b 0 s + (k^2-j^2)*slopeTerm b m s + j^2*slopeTerm b t s

theorem denom_pos {b a s : ℝ} (hs : 0 ≤ s) (hsb : s < b) (ha : 0 ≤ a) :
    0 < b^2+s*a-s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hsb) (show 0 < b+s by linarith), mul_nonneg hs ha]

theorem envelope_identity {b m t s : ℝ} (k j : ℝ) (hs : 0 ≤ s) (hsb : s < b)
    (hm : 0 ≤ m) (ht : 0 ≤ t) :
    envelope b m t k j s = 1 + s*slope b m t k j s := by
  have h0 : b^2-s^2 ≠ 0 := by simpa using (denom_pos hs hsb (a:=0) (by norm_num)).ne'
  have h1 := (denom_pos hs hsb hm).ne'
  have h2 := (denom_pos hs hsb ht).ne'
  unfold envelope slope slopeTerm
  simp only [mul_zero,add_zero,sub_zero]
  field_simp
  ring

theorem slopeTerm_strict {b a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y < b) : slopeTerm b a x < slopeTerm b a y := by
  have hdx := denom_pos hx (lt_trans hxy hy) ha
  have hdy := denom_pos (hx.trans hxy.le) hy ha
  unfold slopeTerm
  rw [div_lt_div_iff₀ hdx hdy]
  have hplus : 0 < 2*b+(y-x) := by linarith
  have hminus : 0 < 2*b-(y-x) := by linarith
  have hp : 0 < b^2+(x-a)*(y-a) := by
    nlinarith [mul_pos hplus hminus, sq_nonneg (2*a-x-y)]
  nlinarith [mul_pos (sub_pos.mpr hxy) hp]

theorem slope_strict {b m t k j x y : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1) (hx : 0 ≤ x) (hxy : x < y) (hy : y < b) :
    slope b m t k j x < slope b m t k j y := by
  have hw0 : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 1+k by linarith)]
  have hw1 : 0 ≤ k^2-j^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hjk) (show 0 ≤ k+j by linarith)]
  have p0 := sub_pos.mpr (slopeTerm_strict (a:=0) (by norm_num) hx hxy hy)
  have p1 := sub_pos.mpr (slopeTerm_strict hm hx hxy hy)
  have p2 := sub_pos.mpr (slopeTerm_strict ht hx hxy hy)
  have h0 := mul_nonneg hw0 p0.le
  have h1 := mul_nonneg hw1 p1.le
  have h2 := mul_nonneg (sq_nonneg j) p2.le
  unfold slope
  by_cases h : 0 < 1-k^2
  · nlinarith [mul_pos h p0]
  by_cases h' : 0 < k^2-j^2
  · nlinarith [mul_pos h' p1]
  have w : 0 < j^2 := by linarith
  nlinarith [mul_pos w p2]

theorem two_root_unique {b m t k j x y : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1)
    (hx : 0 < x) (hxb : x < b) (hy : 0 < y) (hyb : y < b)
    (hex : envelope b m t k j x = 1) (hey : envelope b m t k j y = 1) : x = y := by
  rw [envelope_identity k j hx.le hxb hm ht] at hex
  rw [envelope_identity k j hy.le hyb hm ht] at hey
  have xx : slope b m t k j x = 0 := by rcases mul_eq_zero.mp (show x*slope b m t k j x = 0 by linarith) with h|h <;> first | exact h | linarith
  have yy : slope b m t k j y = 0 := by rcases mul_eq_zero.mp (show y*slope b m t k j y = 0 by linarith) with h|h <;> first | exact h | linarith
  rcases lt_trichotomy x y with h|h|h
  · linarith [slope_strict hm ht hj hjk hk hx.le h hyb]
  · exact h
  · linarith [slope_strict hm ht hj hjk hk hy.le h hxb]

/-- Scalar function in the exact three-level example, with all three weights equal. -/
noncomputable def exactF (s : ℝ) :=
  (1/(1-s^2) + 1/(1+s-s^2) + 1/(1+4*s-s^2))/3

theorem exactF_is_envelope (s : ℝ) :
    exactF s = envelope 1 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) s := by
  unfold exactF envelope
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  simp only [one_pow,mul_one,one_mul]
  rw [mul_comm s (4:ℝ)]
  ring

theorem example_F_three_fifths : exactF (3/5) = 8475/9424 ∧ exactF (3/5) < 1 := by
  norm_num [exactF]

theorem example_rational_bracket :
    ∃ r : ℝ, (6824/10000 < r ∧ r < 6825/10000) ∧ exactF r = 1 ∧
      ∀ s : ℝ, 0 < s → s < 1 → exactF s = 1 → s = r := by
  let a : ℝ := 6824/10000
  let z : ℝ := 6825/10000
  have ha : 0 < a := by norm_num [a]
  have hz : z < 1 := by norm_num [z]
  have haz : a ≤ z := by norm_num [a,z]
  have d0 (s : ℝ) (hs : s ∈ Set.Icc a z) : 1-s^2 ≠ 0 := by
    have h := denom_pos (ha.le.trans hs.1) (hs.2.trans_lt hz) (a:=0) (by norm_num)
    simpa using h.ne'
  have d1 (s : ℝ) (hs : s ∈ Set.Icc a z) : 1+s-s^2 ≠ 0 := by
    simpa using (denom_pos (ha.le.trans hs.1) (hs.2.trans_lt hz) (a:=1) (by norm_num)).ne'
  have d4 (s : ℝ) (hs : s ∈ Set.Icc a z) : 1+4*s-s^2 ≠ 0 := by
    simpa [mul_comm] using (denom_pos (ha.le.trans hs.1) (hs.2.trans_lt hz) (a:=4) (by norm_num)).ne'
  have cont : ContinuousOn exactF (Set.Icc a z) := by unfold exactF; fun_prop (disch := assumption)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc haz cont (show (1:ℝ) ∈ Set.Icc (exactF a) (exactF z) by norm_num [a,z,exactF,Set.mem_Icc])
  have rr := ha.trans_le hr.1
  have rb := hr.2.trans_lt hz
  have hal : a < r := lt_of_le_of_ne hr.1 (by rintro rfl; norm_num [a,exactF] at he)
  have hzr : r < z := lt_of_le_of_ne hr.2 (by rintro rfl; norm_num [z,exactF] at he)
  refine ⟨r,⟨hal,hzr⟩,he,?_⟩
  intro s hs hsb eq
  rw [exactF_is_envelope] at eq he
  apply two_root_unique (by norm_num) (by norm_num) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by norm_num)) _ hs hsb rr rb eq he
  exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩

end Saddle
