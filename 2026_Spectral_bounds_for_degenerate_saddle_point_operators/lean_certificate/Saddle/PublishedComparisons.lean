import Saddle.NormalizedEdge
import Saddle.Scalar

namespace Saddle

/-- The semidefinite specialization of the monic Gould–Simoncini polynomial. -/
def gsCubic (b M c s : ℝ) : ℝ :=
  s^3 - c*s^2 - (M^2+b^2)*s + b^2*c

theorem gs_difference (b M c s : ℝ) :
    cubic b M c s - gsCubic b M c s = s*(M^2-(M-c)*s) := by
  unfold cubic gsCubic
  ring

theorem gs_smaller_root {b M c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcM : c ≤ M) :
    ∃ s, 0 < s ∧ s < root b M c ∧ gsCubic b M c s = 0 := by
  let r := root b M c
  obtain ⟨⟨hr,hrmin⟩,hp⟩ := root_spec hb hc hcM
  have hrM : r ≤ M := hrmin.trans (min_le_left ..)
  have hdiff : 0 < M^2-(M-c)*r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcM) (sub_nonneg.mpr hrM),
      mul_pos hc (hc.trans_le hcM)]
  have hneg : gsCubic b M c r < 0 := by
    have h := gs_difference b M c r
    change cubic b M c r = 0 at hp
    linarith [mul_pos hr hdiff]
  have hpos : 0 < gsCubic b M c 0 := by
    simpa [gsCubic] using mul_pos (sq_pos_of_pos hb) hc
  have hcont : Continuous (gsCubic b M c) := by unfold gsCubic; fun_prop
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' hr.le hcont.continuousOn ⟨hneg.le, hpos.le⟩
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_, hz⟩
  · intro h; subst s; linarith
  · intro h; subst s; linarith

theorem gs_first_root_lt {b M c g : ℝ} (hb : 0 < b) (hc : 0 < c) (hcM : c ≤ M)
    (hg : IsLeast {s : ℝ | 0 < s ∧ gsCubic b M c s = 0} g) :
    g < root b M c := by
  obtain ⟨s,hs,hsr,hz⟩ := gs_smaller_root hb hc hcM
  exact (hg.2 ⟨hs,hz⟩).trans_lt hsr

/-- The angle certificate dominates the explicit weighted-projection estimate. -/
theorem root_ge_augmentation {m b k : ℝ} (hm : 0<m) (hb : 0<b)
    (hk : 0<k) (hk1 : k≤1) :
    let d := 1-Real.sqrt (1-k^2)
    min (m*d) (b*Real.sqrt d) ≤ root b m (m*k^2) := by
  let d := 1-Real.sqrt (1-k^2)
  let s := min (m*d) (b*Real.sqrt d)
  change s ≤ root b m (m*k^2)
  have hk2 : k^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0≤1+k by linarith)]
  have he := Real.sq_sqrt (sub_nonneg.mpr hk2)
  have hr0 := Real.sqrt_nonneg (1-k^2)
  have hr1 : Real.sqrt (1-k^2) ≤ 1 := by nlinarith [sq_nonneg k]
  have hd0 : 0≤d := sub_nonneg.mpr hr1
  have hd1 : d≤1 := by dsimp [d]; linarith
  have hmass : k^2=2*d-d^2 := by dsimp [d]; nlinarith
  have hsd := Real.sq_sqrt hd0
  have hsqrt : Real.sqrt d ≤ 1 := by nlinarith [Real.sqrt_nonneg d]
  have hs0 : 0 ≤ s := le_min (mul_nonneg hm.le hd0) (mul_nonneg hb.le (Real.sqrt_nonneg d))
  have hsm : s≤m*d := min_le_left .. 
  have hsb : s≤b*Real.sqrt d := min_le_right ..
  have hsM : s≤m := hsm.trans (by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hd1)])
  have hsB : s≤b := hsb.trans (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hsqrt)])
  have hs2 : s^2 ≤ b^2*d := by
    have h := mul_self_le_mul_self hs0 hsb
    nlinarith only [h, congrArg (fun v : ℝ => b^2*v) hsd]
  have hcm : m*k^2 ≤ m := by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hk2)]
  apply (root_test hb (mul_pos hm (sq_pos_of_pos hk)) hcm hs0 (le_min hsM hsB)).1.mpr
  unfold cubic
  rw [hmass]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsM) (sub_nonneg.mpr hs2),
    mul_nonneg (sq_nonneg b) (mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hsm))]

theorem rst_fraction_le {m t c j : ℝ} (ht : m≤t) (hc : 0≤c) (hcj : c≤j) :
    (m+(4/5:ℝ)*c^2*t)/(1+(4/5:ℝ)*c^2) ≤ m+(4/5:ℝ)*j^2*(t-m) := by
  have hd : 0 < 1+(4/5:ℝ)*c^2 := by positivity
  have hs : c^2 ≤ j^2 := by nlinarith [mul_self_le_mul_self hc hcj]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
    mul_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg j)) (sub_nonneg.mpr ht)]

theorem rst_fraction_lt {m t c j : ℝ} (ht : m<t) (hc : 0<c) (hcj : c≤j) :
    (m+(4/5:ℝ)*c^2*t)/(1+(4/5:ℝ)*c^2) < m+(4/5:ℝ)*j^2*(t-m) := by
  have hd : 0 < 1+(4/5:ℝ)*c^2 := by positivity
  have hs : c^2 ≤ j^2 := by nlinarith [mul_self_le_mul_self hc.le hcj]
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le),
    mul_pos (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos (hc.trans_le hcj))) (sub_pos.mpr ht)]

theorem strict_augmentation_example :
    1-Real.sqrt (1-(2/3:ℝ)) < 1/2 ∧ (1/2:ℝ) < root 1 1 (2/3) := by
  constructor
  · have he := Real.sq_sqrt (show (0:ℝ) ≤ 1-2/3 by norm_num)
    nlinarith [Real.sqrt_nonneg (1-(2/3:ℝ))]
  · apply (root_test (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2/3)
      (by norm_num : (2/3:ℝ)≤1) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤min 1 1)).2.mpr
    norm_num [cubic]

theorem normalized_example_values :
    min (1/2 : ℝ) ((1/4+(4/5)*(1/2)*1)/(1+(4/5)*(1/2)))=13/28 ∧
    (1/4:ℝ)+(4/5)*(1/2)*(1-1/4)=11/20 ∧ (13/28:ℝ)<11/20 := by norm_num

end Saddle
