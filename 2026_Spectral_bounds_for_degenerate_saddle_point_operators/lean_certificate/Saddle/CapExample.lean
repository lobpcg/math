import Saddle.Scalar

namespace Saddle

theorem cap_at_three_fifths (t : ℝ) :
    cubic 1 t ((1+t)/3) (3/5) = -19/375-2*t/75 := by unfold cubic; ring

theorem cap_example_bounds {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 4) :
    0 < root 1 t ((1+t)/3) ∧ root 1 t ((1+t)/3) < 577/1000 := by
  have hp := root_spec (b:=1) (t:=t) (c:=(1+t)/3) (by norm_num) (by linarith) (by linarith)
  refine ⟨hp.1.1,?_⟩
  apply lt_of_not_ge
  intro h
  have z := (root_test (b:=1) (t:=t) (c:=(1+t)/3) (s:=577/1000) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (le_min (by linarith) (by norm_num))).1.mp h
  unfold cubic at z
  linarith

theorem cap_strict_increases {t u : ℝ} (ht : 1 ≤ t) (htu : t < u) (hu : u ≤ 4) :
    root 1 t ((1+t)/3) < root 1 u ((1+u)/3) := by
  let x := root 1 t ((1+t)/3)
  have hx := cap_example_bounds ht (le_trans htu.le hu)
  have h0 : 0 < x := hx.1
  have hb : x < 577/1000 := hx.2
  have hp : cubic 1 t ((1+t)/3) x = 0 :=
    (root_spec (by norm_num) (by linarith) (by linarith)).2
  have coeff : 0 < 1/3 - x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 577/1000+x by linarith)]
  apply (root_test (b:=1) (t:=u) (c:=(1+u)/3) (s:=x) (by norm_num) (by linarith)
    (by linarith) h0.le (le_min (by linarith) (by linarith))).2.mpr
  unfold cubic at hp ⊢
  nlinarith [mul_pos (sub_pos.mpr htu) coeff]

theorem cap_is_maximum :
    IsGreatest ((fun t : ℝ => root 1 t ((1+t)/3)) '' Set.Icc 1 4) (root 1 4 (5/3)) := by
  constructor
  · exact ⟨4,⟨by norm_num,le_rfl⟩,by norm_num⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with h|h
    · convert (cap_strict_increases ht.1 h (le_refl 4)).le using 2; norm_num
    · subst t; norm_num

theorem best_cap_bracket :
    5661/10000 < root 1 4 (5/3) ∧ root 1 4 (5/3) < 5662/10000 := by
  constructor
  · apply (root_test (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.mpr
    norm_num [cubic]
  · apply lt_of_not_ge
    intro h
    have := (root_test (b:=1) (t:=4) (c:=5/3) (s:=5662/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num [cubic] at this

theorem galerkin_positive {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2/5 < root 1 1 ((1+ε)/2) := by
  apply (root_test (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)).2.mpr
  unfold cubic
  linarith

theorem negative_endpoint {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    let d := 2*b^2/(Real.sqrt (M^2+4*b^2)+M)
    0 < d ∧ d*(M+d)=b^2 ∧ ∀ s : ℝ, 0 < s → s < d → s*(M+s)<b^2 := by
  let w := Real.sqrt (M^2+4*b^2)
  have hw : 0 < w := Real.sqrt_pos_of_pos (by positivity)
  have hw2 : w^2 = M^2+4*b^2 := Real.sq_sqrt (by positivity)
  have hd : 2*b^2/(w+M) = (w-M)/2 := by
    apply (div_eq_iff (by linarith : w+M ≠ 0)).mpr
    nlinarith
  change 0 < 2*b^2/(w+M) ∧ _
  have hdpos : 0 < 2*b^2/(w+M) := by positivity
  refine ⟨hdpos,?_,?_⟩
  · change (2*b^2/(w+M))*(M+2*b^2/(w+M))=_
    rw [hd]; nlinarith
  · intro s hs hs'
    change s < 2*b^2/(w+M) at hs'
    rw [hd] at hs'
    nlinarith [mul_pos (show 0 < (w-M)/2-s by linarith) (show 0 < (w-M)/2+s+M by linarith)]

end Saddle
