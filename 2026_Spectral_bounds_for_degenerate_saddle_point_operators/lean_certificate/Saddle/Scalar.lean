import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

namespace Saddle

def cubic (b t c s : ℝ) : ℝ := s^3 - t*s^2 - b^2*s + b^2*c

theorem cubic_decreases {b t c x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hyt : y ≤ t) (hyb : y ≤ b) : cubic b t c y < cubic b t c x := by
  have hy : 0 < y := by linarith
  have factor : y^2+y*x+x^2-t*(y+x)-b^2 < 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyt) (show 0 ≤ y+x by linarith),
      mul_nonneg (sub_nonneg.mpr hyb) (show 0 ≤ b+y by linarith),
      mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith)]
  unfold cubic
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hxy) factor]

theorem cubic_unique_root {b t c : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t) :
    ∃! s, (0 < s ∧ s ≤ min t b) ∧ cubic b t c s = 0 := by
  have ht : 0 < t := lt_of_lt_of_le hc hct
  have hm : 0 < min t b := lt_min ht hb
  have hp0 : 0 < cubic b t c 0 := by simpa [cubic] using mul_pos (sq_pos_of_pos hb) hc
  have hpm : cubic b t c (min t b) ≤ 0 := by
    rcases le_total t b with h | h
    · rw [min_eq_left h]; unfold cubic; nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hct)]
    · rw [min_eq_right h]; unfold cubic; nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hct)]
  have cont : Continuous (cubic b t c) := by unfold cubic; fun_prop
  obtain ⟨r, hr, hp⟩ := intermediate_value_Icc' hm.le cont.continuousOn ⟨hpm,hp0.le⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  refine ⟨r, ⟨⟨hr0,hr.2⟩,hp⟩, ?_⟩
  rintro y ⟨⟨hy,hym⟩,hpy⟩
  rcases lt_trichotomy y r with h | h | h
  · have := cubic_decreases (c:=c) hy.le h (le_trans hr.2 (min_le_left ..)) (le_trans hr.2 (min_le_right ..))
    linarith
  · exact h
  · have := cubic_decreases (c:=c) hr0.le h (le_trans hym (min_le_left ..)) (le_trans hym (min_le_right ..))
    linarith

noncomputable def root (b t c : ℝ) : ℝ :=
  sInf {s | (0 < s ∧ s ≤ min t b) ∧ cubic b t c s = 0}

theorem root_spec {b t c : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t) :
    (0 < root b t c ∧ root b t c ≤ min t b) ∧ cubic b t c (root b t c) = 0 := by
  obtain ⟨r,hr,hu⟩ := cubic_unique_root hb hc hct
  have he : {s | (0 < s ∧ s ≤ min t b) ∧ cubic b t c s = 0} = {r} := by
    ext s
    exact ⟨fun h => hu s h, fun h => by simpa [(Set.mem_singleton_iff.mp h)] using hr⟩
  unfold root
  rw [he,csInf_singleton]
  exact hr

theorem root_test {b t c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t)
    (hs : 0 ≤ s) (hsm : s ≤ min t b) :
    (s ≤ root b t c ↔ 0 ≤ cubic b t c s) ∧ (s < root b t c ↔ 0 < cubic b t c s) := by
  obtain ⟨⟨hr,hrm⟩,hz⟩ := root_spec hb hc hct
  rcases lt_trichotomy s (root b t c) with h | h | h
  · have hp := cubic_decreases (c:=c) hs h (le_trans hrm (min_le_left ..)) (le_trans hrm (min_le_right ..))
    rw [hz] at hp
    simp [h,h.le,hp,hp.le]
  · simp [h,hz]
  · have hp := cubic_decreases (c:=c) hr.le h (le_trans hsm (min_le_left ..)) (le_trans hsm (min_le_right ..))
    rw [hz] at hp
    simp [h.not_ge,h.not_gt,hp.not_ge,hp.not_gt]

theorem cap_feasibility {b t c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t)
    (hs : 0 ≤ s) (hsm : s ≤ min t b) :
    s ≤ root b t c ↔ s-s^3/b^2 ≤ c-(s^2/b^2)*t := by
  rw [(root_test hb hc hct hs hsm).1]
  have h : 0 < b^2 := sq_pos_of_pos hb
  constructor <;> intro ha
  · apply (le_of_sub_nonneg ?_)
    apply (nonneg_of_mul_nonneg_left _ h)
    field_simp; unfold cubic at ha; linarith
  · have := mul_nonneg (sub_nonneg.mpr ha) h.le
    field_simp at this
    unfold cubic; linarith

theorem chord {d s t x : ℝ} (hd : 0 < d) (hs : 0 < s) (hx : 0 ≤ x) (hxt : x ≤ t) :
    1/(d+s*x) ≤ 1/d-s*x/(d*(d+s*t)) := by
  have ha : 0 < d+s*x := by positivity
  have hb : 0 < d+s*t := by have := le_trans hx hxt; positivity
  field_simp
  nlinarith [mul_nonneg (sq_nonneg s) (mul_nonneg hx (sub_nonneg.mpr hxt))]

theorem chord_margin (b t c s : ℝ) :
    (b^2-s^2)*(b^2-s^2+s*t)-b^2*(b^2-s^2+s*t-s*c) = s*cubic b t c s := by
  unfold cubic; ring

noncomputable def envelope (b m t k j s : ℝ) : ℝ :=
 b^2 * ((1-k^2)/(b^2-s^2) + (k^2-j^2)/(b^2+s*m-s^2) + j^2/(b^2+s*t-s^2))

theorem envelope_at_zero {b : ℝ} (hb : b ≠ 0) (m t k j : ℝ) :
    envelope b m t k j 0 = 1 := by unfold envelope; field_simp; ring

theorem tail_bound {h₀ h₁ h₂ a z k j : ℝ} (h01 : h₁ ≤ h₀) (h12 : h₂ ≤ h₁)
    (ha : k^2 ≤ a) (hz : j^2 ≤ z) :
    h₀-(h₀-h₁)*a-(h₁-h₂)*z ≤ (1-k^2)*h₀+(k^2-j^2)*h₁+j^2*h₂ := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hz)]

theorem single_threshold_from_coercivity {a t M k : ℝ} (hat : t < a) (_htM : t < M)
    (hk : 0 ≤ k) (hub : a ≤ t+(M-t)*k^2) : 0 < k := by
  by_contra! h
  have : k = 0 := le_antisymm h hk
  simp [this] at hub
  linarith

end Saddle
