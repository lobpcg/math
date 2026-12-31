import Saddle.Edge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SaddleReview

noncomputable def q (z s : ℝ) := s^3 - (5/4)*s^2 - (3/4)*s + 1/4 + 3*z/4

theorem normalized_clearing (m t z s : ℝ) :
    (1-z)*(1+s*(t-s)) + z*(1+s*(m-s)) - (1+s*(m-s))*(1+s*(t-s))
      = s*((s-m)*(1+s*(t-s))-z*(t-m)) := by ring

theorem normalized_feasible {m t z : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t) (ht : t ≤ 1)
    (hz : 0 ≤ z) (_hz1 : z ≤ 1) :
    let s := m + (4/5 : ℝ)*z*(t-m)
    (s-m)*(1+s*(t-s)) ≤ z*(t-m) := by
  let s := m + (4/5 : ℝ)*z*(t-m)
  change (s-m)*(1+s*(t-s)) ≤ z*(t-m)
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+t by linarith)]
  have hs : s*(t-s) ≤ 1/4 := by nlinarith [sq_nonneg (t-2*s)]
  have hsm : 0 ≤ s-m := by
    dsimp [s]; nlinarith [mul_nonneg hz (sub_nonneg.mpr hmt)]
  calc
    (s-m)*(1+s*(t-s)) ≤ (s-m)*(1+1/4) := mul_le_mul_of_nonneg_left (by linarith) hsm
    _ = z*(t-m) := by dsimp [s]; ring

theorem arrowhead_determinant (a c s z : ℝ) (ha : a^2=z) (hc : c^2=1-z) :
    Matrix.det (!![s-1/4,0,-a;0,s-1,-c;-a,-c,s] : Matrix (Fin 3) (Fin 3) ℝ) = q z s := by
  rw [Matrix.det_fin_three]
  simp
  unfold q
  nlinarith [congrArg (fun v : ℝ => v*s) ha,congrArg (fun v : ℝ => v*s) hc]

theorem exact_factor (s : ℝ) : q (5/12) s = (s+3/4)*(s-1/2)*(s-3/2) := by unfold q; ring

theorem smallest_positive_root : IsLeast {s : ℝ | 0 < s ∧ q (5/12) s = 0} (1/2 : ℝ) := by
  constructor
  · change 0 < (1/2 : ℝ) ∧ q (5/12) (1/2)=0
    rw [exact_factor]; norm_num
  · intro s h; rcases h with ⟨hp,hq⟩
    rw [exact_factor] at hq
    rcases mul_eq_zero.mp hq with h|h
    · rcases mul_eq_zero.mp h with h|h <;> linarith
    · linarith

theorem coefficient_obstruction (C : ℝ) (h : 1/4 + C*(5/12)*(1-1/4) ≤ 1/2) : C ≤ 4/5 := by
  linarith

theorem bracket_signs :
    0 < q (1/2) (55061614/100000000) ∧ q (1/2) (55061615/100000000) < 0 := by
  unfold q; norm_num

theorem normalized_slope (m t z s : ℝ) (hm : 0≤m) (ht : 0≤t) (hs : 0≤s) (hs1 : s<1) :
    Saddle.slope 1 m t 1 z s =
      ((s-m)*(1+s*(t-s))-z^2*(t-m))/((1+s*m-s^2)*(1+s*t-s^2)) := by
  have hd (v : ℝ) (hv : 0≤v) : 1+s*v-s^2 ≠ 0 := by simpa using (Saddle.denom_pos hs hs1 hv).ne'
  unfold Saddle.slope Saddle.slopeTerm
  simp only [one_pow,sub_self,zero_mul,zero_add]
  field_simp [hd m hm,hd t ht]
  ring

theorem edge_root_if_below_one {m t j : ℝ} (h : Saddle.edge 1 m t 1 j < 1) :
    Saddle.envelope 1 m t 1 j (Saddle.edge 1 m t 1 j) = 1 := by
  classical
  unfold Saddle.edge at *
  split_ifs at * with e
  · exact e.choose_spec.2
  · exact False.elim (lt_irrefl _ h)

theorem normalized_lower {m t j : ℝ} (hm : 0<m) (hmt : m<t) (ht : t≤1)
    (hj : 0≤j) (hj1 : j≤1) : m+(4/5)*j^2*(t-m) ≤ Saddle.edge 1 m t 1 j := by
  let s := m+(4/5 : ℝ)*j^2*(t-m)
  change s ≤ Saddle.edge 1 m t 1 j
  have hz1 : j^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (show 0≤1+j by linarith)]
  have hs : 0 < s := by dsimp [s]; nlinarith [mul_nonneg (sq_nonneg j) (sub_nonneg.mpr hmt.le)]
  have hs1 : s < 1 := by
    dsimp [s]; nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hmt.le)]
  have h := normalized_feasible hm.le hmt.le ht (sq_nonneg j) hz1
  change (s-m)*(1+s*(t-s)) ≤ j^2*(t-m) at h
  have hsl : Saddle.slope 1 m t 1 j s ≤ 0 := by
    rw [normalized_slope _ _ _ _ hm.le (hm.trans hmt).le hs.le hs1]
    have hd (v : ℝ) (hv : 0 ≤ v) : 0 < 1+s*v-s^2 := by simpa using Saddle.denom_pos hs.le hs1 hv
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mul_pos (hd m hm.le) (hd t (hm.trans hmt).le)).le
  by_contra! small
  have he := (Saddle.edge_positive (m:=m) (t:=t) (k:=1) (j:=j) (show (0:ℝ)<1 by norm_num)).1
  have he1 := small.trans hs1
  have hroot := edge_root_if_below_one he1
  rw [Saddle.envelope_identity 1 j he.le he1 hm.le (hm.trans hmt).le] at hroot
  have hzero := (mul_eq_zero.mp (show (Saddle.edge 1 m t 1 j)*(Saddle.slope 1 m t 1 j (Saddle.edge 1 m t 1 j))=0 by linarith)).resolve_left he.ne'
  have inc := Saddle.slope_strict hm.le (hm.trans hmt).le hj hj1 (by norm_num : (1:ℝ) ≤ 1) he.le small hs1
  linarith

theorem exact_scalar_edge : Saddle.edge 1 (1/4) 1 1 (Real.sqrt (5/12)) = 1/2 := by
  classical
  let j : ℝ := Real.sqrt (5/12)
  have hj : 0 ≤ j := Real.sqrt_nonneg _
  have hj1 : j ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hq : j^2 = 5/12 := Real.sq_sqrt (by norm_num)
  have hw : Saddle.envelope 1 (1/4) 1 1 j (1/2) = 1 := by norm_num [Saddle.envelope,hq]
  have existsRoot : ∃ x : ℝ, (0<x ∧ x<1) ∧ Saddle.envelope 1 (1/4) 1 1 j x = 1 := ⟨1/2,by norm_num,hw⟩
  change Saddle.edge 1 (1/4) 1 1 j = 1/2
  unfold Saddle.edge
  rw [dite_eq_left existsRoot]
  exact Saddle.two_root_unique (by norm_num) (by norm_num) hj hj1 (by norm_num)
    existsRoot.choose_spec.1.1 existsRoot.choose_spec.1.2 (by norm_num) (by norm_num) existsRoot.choose_spec.2 hw

theorem optimal_scalar_coefficient :
    IsGreatest {C : ℝ | ∀ m t j : ℝ, 0<m → m<t → t≤1 → 0≤j → j≤1 →
      m+C*j^2*(t-m) ≤ Saddle.edge 1 m t 1 j} (4/5) := by
  constructor
  · exact fun _ _ _ hm hmt ht hj hj1 => normalized_lower hm hmt ht hj hj1
  · intro C hC
    have hj : Real.sqrt (5/12 : ℝ) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have h := hC (1/4) 1 (Real.sqrt (5/12)) (by norm_num) (by norm_num) (by norm_num) (Real.sqrt_nonneg _) hj
    rw [exact_scalar_edge,Real.sq_sqrt (by norm_num)] at h
    exact coefficient_obstruction C h

theorem cubic_strict_on_unit_interval {x y : ℝ} (hx : 0≤x) (hxy : x<y) (hy : y≤1) :
    q (1/2) y < q (1/2) x := by
  have hx1 : x≤1 := hxy.le.trans hy
  have hy0 : 0≤y := hx.trans hxy.le
  have h : y^2+y*x+x^2-(5/4)*(x+y)-3/4 < 0 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1), mul_nonneg hy0 (sub_nonneg.mpr hy),
      mul_nonneg hx (sub_nonneg.mpr hy),mul_nonneg hy0 (sub_nonneg.mpr hx1)]
  have fact : q (1/2) y - q (1/2) x = (y-x)*(y^2+y*x+x^2-(5/4)*(x+y)-3/4) := by unfold q; ring
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hxy) h]

theorem bracket_least_root :
    ∃ s : ℝ, IsLeast {x : ℝ | 0<x ∧ q (1/2) x=0} s ∧
      55061614/100000000 < s ∧ s < 55061615/100000000 := by
  let a : ℝ := 55061614/100000000
  let b : ℝ := 55061615/100000000
  have hap : 0<a := by norm_num [a]
  have hab : a≤b := by norm_num [a,b]
  have hb : b≤1 := by norm_num [b]
  have ha := bracket_signs.1
  have hn := bracket_signs.2
  change 0 < q (1/2) a at ha
  change q (1/2) b < 0 at hn
  have hc : ContinuousOn (q (1/2)) (Set.Icc a b) := by unfold q; fun_prop
  obtain ⟨s,hs,hr⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Set.Icc (q (1/2) b) (q (1/2) a) from ⟨hn.le,ha.le⟩)
  have hl := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  have hu := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
  refine ⟨s,⟨⟨hap.trans hl,hr⟩,?_⟩,hl,hu⟩
  intro x hx; rcases hx with ⟨hxpos,hx0⟩; by_contra! h
  have hh := cubic_strict_on_unit_interval hxpos.le h (hu.le.trans hb)
  linarith

end SaddleReview

#print axioms SaddleReview.q
#print axioms SaddleReview.normalized_clearing
#print axioms SaddleReview.normalized_feasible
#print axioms SaddleReview.arrowhead_determinant
#print axioms SaddleReview.exact_factor
#print axioms SaddleReview.smallest_positive_root
#print axioms SaddleReview.coefficient_obstruction
#print axioms SaddleReview.bracket_signs

#print axioms SaddleReview.normalized_slope
#print axioms SaddleReview.edge_root_if_below_one
#print axioms SaddleReview.normalized_lower
#print axioms SaddleReview.exact_scalar_edge
#print axioms SaddleReview.optimal_scalar_coefficient

#print axioms SaddleReview.cubic_strict_on_unit_interval
#print axioms SaddleReview.bracket_least_root
