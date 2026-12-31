import Saddle.Edge
import Saddle.TwoBands
import Saddle.Geometry
import Saddle.Negative

namespace Saddle

theorem envelope_below_cubic {b m t k j s : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hj : 0 ≤ j)
    (hjk : j ≤ k) (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 < b) (hs : 0 < s) :
    (s < root b t (m*k^2+(t-m)*j^2) ∨ s < root b m (m*k^2)) →
    envelope b m t k j s < 1 := by
  let c := m*k^2+(t-m)*j^2
  have ht := hm.trans_le hmt
  obtain ⟨h0,h1⟩ := weights_valid hj hjk hk1
  have hk2 := sq_pos_of_pos hk
  have hct0 : 0 < c := by dsimp [c]; nlinarith [mul_pos hm hk2,mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg j)]
  have hct : c ≤ t := by dsimp [c]; nlinarith [mul_nonneg h0 ht.le,mul_nonneg h1 (sub_nonneg.mpr hmt)]
  have hcm : m*k^2 ≤ m := by nlinarith [mul_nonneg h0 hm.le]
  intro hr
  have hsb : s < b := by
    rcases hr with h|h
    · exact h.trans_le ((root_spec hb hct0 hct).1.2.trans (min_le_right ..))
    · exact h.trans_le ((root_spec hb (mul_pos hm hk2) hcm).1.2.trans (min_le_right ..))
  let d := b^2-s^2
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hsb) (show 0 < b+s by linarith)]
  have d1 : 0 < d+s*m := by positivity
  have d2 : 0 < d+s*t := by positivity
  have rewriteF : envelope b m t k j s =
      b^2*((1-k^2)/d+(k^2-j^2)/(d+s*m)+j^2/(d+s*t)) := by
    unfold envelope d
    rw [show b^2+s*m-s^2=b^2-s^2+s*m by ring,show b^2+s*t-s^2=b^2-s^2+s*t by ring]
  rw [rewriteF]
  rcases hr with h|h
  · have hp := (root_test hb hct0 hct hs.le (h.le.trans (root_spec hb hct0 hct).1.2)).2.mp h
    have ch := mul_le_mul_of_nonneg_left (chord hd hs hm.le hmt) h1
    have bound : (1-k^2)/d+(k^2-j^2)/(d+s*m)+j^2/(d+s*t) ≤ (d+s*t-s*c)/(d*(d+s*t)) := by
      dsimp only [c]
      field_simp at ch ⊢
      nlinarith only [ch]
    have strict : b^2*((d+s*t-s*c)/(d*(d+s*t))) < 1 := by
      rw [←mul_div_assoc,div_lt_one (mul_pos hd d2)]
      have hmar := chord_margin b t c s
      change b^2*(b^2-s^2+s*t-s*c) < (b^2-s^2)*(b^2-s^2+s*t)
      nlinarith only [hmar,mul_pos hs hp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (sq_nonneg b)) strict
  · have hp := (root_test hb (mul_pos hm hk2) hcm hs.le (h.le.trans (root_spec hb (mul_pos hm hk2) hcm).1.2)).2.mp h
    have hi : j^2/(d+s*t) ≤ j^2/(d+s*m) :=
      div_le_div_of_nonneg_left (sq_nonneg j) d1 (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hmt)])
    have bound : (1-k^2)/d+(k^2-j^2)/(d+s*m)+j^2/(d+s*t) ≤
        (d+s*m-s*(m*k^2))/(d*(d+s*m)) := by
      calc
        _ ≤ (1-k^2)/d+(k^2-j^2)/(d+s*m)+j^2/(d+s*m) := by linarith
        _ = _ := by field_simp; ring
    have strict : b^2*((d+s*m-s*(m*k^2))/(d*(d+s*m))) < 1 := by
      rw [← mul_div_assoc, div_lt_one (mul_pos hd d1)]
      have hmar := chord_margin b m (m*k^2) s
      dsimp only [d]
      nlinarith only [hmar,mul_pos hs hp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (sq_nonneg b)) strict

theorem edge_dominates_cubics {b m t k j : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hj : 0 ≤ j)
    (hjk : j ≤ k) (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 < b) :
    max (root b t (m*k^2+(t-m)*j^2)) (root b m (m*k^2)) ≤ edge b m t k j := by
  have he := edge_positive (m:=m) (t:=t) (k:=k) (j:=j) hb
  have hle := (edge_attained hb hm hmt hk hk1 hj hjk).1.2
  let c := m*k^2+(t-m)*j^2
  obtain ⟨h0,h1⟩ := weights_valid hj hjk hk1
  have hm2 := mul_pos hm (sq_pos_of_pos hk)
  have hc : 0 < c := by dsimp [c]; linarith [mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg j)]
  have hct : c ≤ t := by dsimp [c]; nlinarith [mul_nonneg h0 (hm.le.trans hmt),mul_nonneg h1 (sub_nonneg.mpr hmt)]
  have hcm : m*k^2 ≤ m := by nlinarith [mul_nonneg h0 hm.le]
  have hmax : max (root b t c) (root b m (m*k^2)) ≤ b :=
    max_le ((root_spec hb hc hct).1.2.trans (min_le_right ..)) ((root_spec hb hm2 hcm).1.2.trans (min_le_right ..))
  by_contra! hh
  have hsb := hh.trans_le hmax
  have eq := (three_level_eigen hm.le (hm.le.trans hmt) hj hjk hk1 he.1 hsb).mp hle
  have lt := envelope_below_cubic hm hmt hj hjk hk hk1 hb he.1 (lt_max_iff.mp hh)
  linarith

end Saddle
