import Saddle.Witness

namespace Saddle

noncomputable def edge (b m t k j : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, (0 < s ∧ s < b) ∧ envelope b m t k j s = 1 then h.choose else b

theorem slope_zero_negative {b m t k j : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmt : m ≤ t) (hk : 0 < k) :
    slope b m t k j 0 < 0 := by
  have hh : 0 < m*k^2+(t-m)*j^2 := by
    have h₁ := mul_pos hm (sq_pos_of_pos hk)
    have h₂ := mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg j)
    linarith
  have hid : slope b m t k j 0 = -(m*k^2+(t-m)*j^2)/b^2 := by
    simp [slope,slopeTerm,div_eq_mul_inv]; ring
  rw [hid]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) (sq_pos_of_pos hb)

theorem slope_cont {b m t k j z : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hz : z < b) :
    ContinuousOn (slope b m t k j) (Set.Icc 0 z) := by
  have term (a : ℝ) (ha : 0 ≤ a) : ContinuousOn (slopeTerm b a) (Set.Icc 0 z) := by
    unfold slopeTerm
    have hp : ContinuousOn (fun x : ℝ => x-a) (Set.Icc 0 z) := by fun_prop
    have hq : ContinuousOn (fun x : ℝ => b^2+x*a-x^2) (Set.Icc 0 z) := by fun_prop
    apply hp.div hq
    intro x hx
    exact (denom_pos hx.1 (hx.2.trans_lt hz) ha).ne'
  unfold slope
  exact (((continuousOn_const.mul (term 0 le_rfl)).add
    (continuousOn_const.mul (term m hm))).add (continuousOn_const.mul (term t ht)))

theorem crossing {b m t k j z : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hk : 0 < k)
    (hz : 0 < z) (hzb : z < b) (hF : 1 ≤ envelope b m t k j z) :
    ∃ r : ℝ, (0 < r ∧ r ≤ z) ∧ envelope b m t k j r = 1 := by
  have hneg := slope_zero_negative (j:=j) (hz.trans hzb) hm hmt hk
  have ht := hm.le.trans hmt
  rw [envelope_identity k j hz.le hzb hm.le ht] at hF
  have hpos : 0 ≤ slope b m t k j z := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ z*slope b m t k j z) hz
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hz.le (slope_cont hm.le ht hzb) ⟨hneg.le,hpos⟩
  have hp : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  refine ⟨r,⟨hp,hr.2⟩,?_⟩
  rw [envelope_identity k j hp.le (hr.2.trans_lt hzb) hm.le ht,he]; ring

theorem edge_positive {b m t k j : ℝ} (hb : 0 < b) : 0 < edge b m t k j ∧ edge b m t k j ≤ b := by
  classical
  unfold edge; split_ifs with h
  · exact ⟨h.choose_spec.1.1,h.choose_spec.1.2.le⟩
  · exact ⟨hb,le_rfl⟩

theorem below_edge {b m t k j s : ℝ} (hm : 0 < m) (hmt : m ≤ t)
    (hk : 0 < k) (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hs : 0 < s) (hse : s < edge b m t k j) (hb : 0 < b) : envelope b m t k j s < 1 := by
  have hsb := hse.trans_le (edge_positive hb).2
  by_contra! h
  obtain ⟨r,hr,he⟩ := crossing hm hmt hk hs hsb h
  have hroot : ∃ x : ℝ, (0<x ∧ x<b) ∧ envelope b m t k j x=1 := ⟨r,⟨hr.1,hr.2.trans_lt hsb⟩,he⟩
  have hsame := two_root_unique hm.le (hm.le.trans hmt) hj hjk hk1 hr.1
    (hr.2.trans_lt hsb) hroot.choose_spec.1.1 hroot.choose_spec.1.2 he hroot.choose_spec.2
  classical
  rw [edge,dite_eq_left hroot,← hsame] at hse
  linarith [hr.2]

theorem missing_root_forces_unit {b m t k j : ℝ} (hb : 0 < b) (hm : 0 < m) (hmt : m ≤ t)
    (hk : 0 < k) (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hn : ¬∃ s : ℝ, (0<s ∧ s<b) ∧ envelope b m t k j s=1) : k=1 := by
  by_contra h
  have hlt := lt_of_le_of_ne hk1 h
  let w := 1-k^2
  have hw : 0 < w := by dsimp [w]; nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1+k by linarith)]
  have hw1 : w ≤ 1 := by dsimp [w]; nlinarith [sq_nonneg k]
  let z := b*(1-w/2)
  have hz : 0 < z := mul_pos hb (by linarith)
  have hzb : z < b := by dsimp [z]; nlinarith [mul_pos hb hw]
  have hd := denom_pos hz.le hzb (a:=0) (by norm_num)
  simp only [mul_zero,add_zero] at hd
  have hone : 1 < b^2*(w/(b^2-z^2)) := by
    rw [←mul_div_assoc,lt_div_iff₀ hd]; dsimp only [z]
    nlinarith [mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hw)]
  have h1 := (weights_valid hj hjk hk1).2
  have hD1 := denom_pos hz.le hzb hm.le
  have hD2 := denom_pos hz.le hzb (hm.le.trans hmt)
  have hF : 1 ≤ envelope b m t k j z := by
    change 1 ≤ b^2*(w/(b^2-z^2)+_+_)
    have p1 := div_nonneg h1 hD1.le
    have p2 := div_nonneg (sq_nonneg j) hD2.le
    nlinarith only [hone,mul_nonneg (sq_nonneg b) p1,mul_nonneg (sq_nonneg b) p2]
  obtain ⟨r,hr,he⟩ := crossing hm hmt hk hz hzb hF
  exact hn ⟨r,⟨hr.1,hr.2.trans_lt hzb⟩,he⟩

theorem edge_attained {b m t k j : ℝ} (hb : 0 < b) (hm : 0 < m) (hmt : m ≤ t)
    (hk : 0 < k) (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k) :
    IsLeast {s : ℝ | 0 < s ∧ planeEigen (levels m t) (direction k j) b s} (edge b m t k j) := by
  have he := edge_positive (m:=m) (t:=t) (k:=k) (j:=j) hb
  constructor
  · refine ⟨he.1,?_⟩
    classical
    unfold edge; split_ifs with h
    · exact (three_level_eigen hm.le (hm.le.trans hmt) hj hjk hk1 h.choose_spec.1.1 h.choose_spec.1.2).mpr h.choose_spec.2
    · have hv := missing_root_forces_unit hb hm hmt hk hk1 hj hjk h
      subst k
      let e : Fin 3 → ℝ := ![1,0,0]
      refine ⟨e,e,?_,?_,?_,?_⟩
      · intro hzero; have hz := congrFun hzero 0; norm_num [e] at hz
      · simp [e,dot,direction,Fin.sum_univ_three]
      · intro i; fin_cases i <;> simp [levels,e]
      · intro i; fin_cases i <;> simp [e,dot,direction,Fin.sum_univ_three]
  · intro s hs
    by_contra! h
    have hz := below_edge hm hmt hk hk1 hj hjk hs.1 h hb
    have hr := (three_level_eigen hm.le (hm.le.trans hmt) hj hjk hk1 hs.1 (h.trans_le he.2)).mp hs.2
    linarith

end Saddle
