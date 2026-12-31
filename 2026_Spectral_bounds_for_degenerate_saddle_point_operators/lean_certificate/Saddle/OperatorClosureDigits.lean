import Saddle.OperatorClosureCaps

/-! Exact brackets and full cap interval for the two scalings in §4.3. -/
namespace Saddle.Example014
noncomputable section
def scale : ℝ := 2 * Real.sqrt 3

theorem scale_large : 2 < scale := by
  have h : scale ^ 2 = 12 := rescaled_b_sq
  have h0 : 0 < scale := by unfold scale; positivity
  nlinarith

/-- Even caps below the first positive level are dominated by the cap at 1. -/
theorem cap_below_one {b u : ℝ} (hb : 1 ≤ b) (hu : 0 < u) (hu1 : u < 1) :
    root b u ((u+u)/3) < root b 1 (2/3) := by
  let x := root b u ((u+u)/3)
  have hb0 : 0 < b := by linarith
  obtain ⟨⟨hx,hxb⟩,hz⟩ := root_spec (b:=b) (t:=u) (c:=(u+u)/3) hb0
    (by linarith) (by linarith)
  have hxu : x ≤ (u+u)/3 := root_le_coercivity hb0 (by linarith) (by linarith)
  have hx2 : x^2 < 4/9 := by
    have ha : x < 2/3 := by linarith
    have h0 : 0 < x := hx
    nlinarith
  have hcoef : 0 < 2*b^2/3-x^2 := by nlinarith
  apply (root_test (b:=b) (t:=1) (c:=2/3) (s:=x) hb0 (by norm_num) (by norm_num)
    hx.le (le_min ((hxb.trans (min_le_left ..)).trans hu1.le) (hxb.trans (min_le_right ..)))).2.mpr
  have hzero : cubic b u ((u+u)/3) x = 0 := hz
  unfold cubic at hzero ⊢
  nlinarith only [hzero,mul_pos (sub_pos.mpr hu1) hcoef]

theorem scaled_cap_max {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 4) :
    root scale u ((1+u)/3) ≤ root scale 4 (5/3) := by
  let x := root scale u ((1+u)/3)
  have hp : 0 < scale := lt_trans (by norm_num) scale_large
  have hx : x < 4/3 := rescaled_all_caps_below_four_thirds hl hu
  have hx0 : 0 < x := (root_spec hp (by linarith) (by linarith)).1.1
  have he : cubic scale u ((1+u)/3) x = 0 := (root_spec hp (by linarith) (by linarith)).2
  have hsq : scale^2 = 12 := rescaled_b_sq
  have coeff : 0 ≤ scale ^ 2 / 3 - x ^ 2 := by nlinarith
  apply (root_test (b:=scale) (t:=4) (c:=5/3) (s:=x) hp (by norm_num) (by norm_num)
    hx0.le (le_min (by linarith) (by linarith [scale_large]))).1.mpr
  unfold cubic at he ⊢
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hu) coeff]

/-- The maximum of the actual capped roots on (0,4] for either scaling. -/
theorem all_caps_maximum {b : ℝ} (hb : b = 1 ∨ b = scale) (ha : A.IsPositive) :
    IsGreatest ((fun u => root b u (rayleighLower (hilbertCap A ha u) (B b).ker)) ''
      Set.Ioc (0:ℝ) 4) (root b 4 (5/3)) := by
  have h1 : 1 ≤ b := by rcases hb with rfl|rfl <;> linarith [scale_large]
  have hpos : 0 < b := zero_lt_one.trans_le h1
  have hupper (u : ℝ) (hl : 1 ≤ u) (hu : u ≤ 4) : root b u ((1+u)/3) ≤ root b 4 (5/3) := by
    rcases hb with rfl|rfl
    · exact cap_is_maximum.2 ⟨u,⟨hl,hu⟩,rfl⟩
    · exact scaled_cap_max hl hu
  constructor
  · refine ⟨4,⟨by norm_num,le_rfl⟩,?_⟩
    dsimp only
    rw [cap_actual hpos ha (by norm_num) le_rfl]
    norm_num
  rintro _ ⟨u,⟨hl,hu⟩,rfl⟩
  dsimp only
  rw [cap_actual hpos ha hl hu]
  rcases lt_or_ge u 1 with h|h
  · rw [min_eq_right h.le]
    apply (cap_below_one h1 hl h).le.trans
    simpa only [show (1:ℝ) + 1 = 2 by norm_num] using hupper 1 le_rfl (by norm_num)
  · rw [min_eq_left h]
    exact hupper u h hu

/-- Enclosures tight enough to decide rounding to four decimals. -/
theorem cap_best_digits :
    129059/100000 < root scale 4 (5/3) ∧ root scale 4 (5/3) < 129060/100000 := by
  have hb : 0 < scale := lt_trans (by norm_num) scale_large
  have hsq : scale^2 = 12 := rescaled_b_sq
  constructor
  · apply (root_test hb (by norm_num) (by norm_num) (by norm_num)
      (le_min (by norm_num) (by linarith [scale_large]))).2.mpr
    norm_num [cubic,hsq]
  apply lt_of_not_ge
  intro h
  have hn := (root_test (b:=scale) (t:=4) (c:=5/3) (s:=129060/100000) hb
    (by norm_num) (by norm_num) (by norm_num)
    (le_min (by norm_num) (by linarith [scale_large]))).1.mp h
  norm_num [cubic,hsq] at hn

theorem unscaled_edge_digits :
    6824/10000 < ell 1 ∧ ell 1 < 6825/10000 := by
  classical
  obtain ⟨r,hr,hf,hu⟩ := example_rational_bracket
  have h : ∃ s : ℝ, (0 < s ∧ s < 1) ∧
      envelope 1 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) s = 1 := by
    refine ⟨r,⟨by linarith [hr.1],by linarith [hr.2]⟩,?_⟩
    rwa [← exactF_is_envelope]
  have he : ell 1 = r := by
    rw [ell,edge,dite_eq_left h]
    apply hu _ h.choose_spec.1.1 h.choose_spec.1.2
    rw [exactF_is_envelope]; exact h.choose_spec.2
  rw [he]
  exact hr

theorem scaled_edge_digits :
    137337/100000 < ell scale ∧ ell scale < 137338/100000 := by
  let e := ell scale
  have he0 : 0 < e := lt_trans (by norm_num) rescaled_exact.2.2.2.2.1
  have heb : e < scale := lt_trans rescaled_exact.2.2.2.2.2.1 scale_large
  have he : slope scale 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) e = 0 := by
    have hb : 0 < scale := he0.trans heb
    have hk : 0 < Real.sqrt (2/3) := by positivity
    have hk1 : Real.sqrt (2/3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    have hj : 0 ≤ Real.sqrt (1/3) := Real.sqrt_nonneg _
    have hjk : Real.sqrt (1/3) ≤ Real.sqrt (2/3) := Real.sqrt_le_sqrt (by norm_num)
    have hf := (three_level_eigen (m:=1) (t:=4) (by norm_num) (by norm_num) hj hjk hk1 he0 heb).mp
      (edge_attained hb (by norm_num) (by norm_num) hk hk1 hj hjk).1.2
    rw [envelope_identity _ _ he0.le heb (by norm_num) (by norm_num)] at hf
    exact (mul_eq_zero.mp (add_left_cancel (hf.trans (add_zero (1:ℝ)).symm))).resolve_left he0.ne'
  have hleft : slope scale 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) (137337/100000) < 0 := by
    norm_num [slope,slopeTerm,div_pow,show scale^2 = 12 from rescaled_b_sq]
  have hright : 0 < slope scale 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) (137338/100000) := by
    norm_num [slope,slopeTerm,div_pow,show scale^2 = 12 from rescaled_b_sq]
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < scale) :
      slope scale 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) x ≤
      slope scale 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) y := by
    rcases eq_or_lt_of_le hxy with rfl|h
    · exact le_rfl
    exact (slope_strict (by norm_num) (by norm_num) (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_le_one.mpr (by norm_num)) hx h hy).le
  constructor
  · by_contra! h
    exact (hmono he0.le h (by linarith [scale_large])).not_gt (hleft.trans_eq he.symm)
  · by_contra! h
    exact (hmono (by norm_num) h heb).not_gt (he.trans_lt hright)

theorem inverse_digits :
    let F := B scale
    ∃ hi : Function.Bijective (block (reducedA A F) (reducedB A F)),
      72813/100000 < ‖hilbertPseudoInverse A F hi‖ ∧
      ‖hilbertPseudoInverse A F hi‖ < 72814/100000 := by
  intro F
  obtain ⟨hi,hn,_,_⟩ := noncap_inverse
  obtain ⟨hl,hu⟩ := scaled_edge_digits
  have he : 0 < ell scale := lt_trans (by norm_num) hl
  refine ⟨hi,?_⟩
  change ‖hilbertPseudoInverse A F hi‖ = (ell scale)⁻¹ at hn
  rw [hn]
  rw [lt_inv_comm₀ (by norm_num) he,inv_lt_comm₀ he (by norm_num)]
  constructor <;> norm_num <;> linarith

end
end Saddle.Example014
