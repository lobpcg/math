import Saddle.SupReviewExamples
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed lower bounds for varying data

A bounded cap height and a uniform coercivity suffice in the cap test.
For a projection test the level instead needs a lower bound, together
with a positive lower bound on its angle parameter. On the negative side
the height again needs an upper bound.
-/

namespace Saddle
open Filter
open scoped Topology

/-- Uniform positive comparison when the observed cap has bounded height
and coercivity bounded below. -/
theorem fixed_cap_bound {b₀ b a c t T : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (ha : 0 < a) (hac : a ≤ c) (hct : c ≤ t) (htT : t ≤ T) :
    0 < root b₀ T a ∧ root b₀ T a ≤ root b t c := by
  have haT := hac.trans (hct.trans htT)
  obtain ⟨⟨hr,hm⟩,hp⟩ := root_spec hb₀ ha haT
  have hra := (review_ksz_bounds hb₀ ha haT).1
  have hrb := (hm.trans (min_le_right ..)).trans hb
  refine ⟨hr,(root_test (hb₀.trans_le hb) (ha.trans_le hac) hct hr.le
    (le_min (hra.trans (hac.trans hct)) hrb)).1.mpr ?_⟩
  unfold cubic at hp ⊢
  nlinarith only [hp,
    mul_nonneg (sub_nonneg.mpr htT) (sq_nonneg (root b₀ T a)),
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hac),
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb₀.le hb 2)) (sub_nonneg.mpr hra)]

/-- A uniformly positive level and a uniformly positive angle give a
fixed bound, even if the measured level has no upper bound. -/
theorem fixed_angle_bound {b₀ b t₀ t k₀ κ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hk₀ : 0 < k₀) (hk : k₀ ≤ κ) (hκ : κ ≤ 1) :
    0 < root b₀ t₀ (t₀*k₀^2) ∧
      root b₀ t₀ (t₀*k₀^2) ≤ root b t (t*κ^2) ∧ root b t (t*κ^2) ≤ t*κ^2 := by
  have htpos := ht₀.trans_le ht
  have hkpos := hk₀.trans_le hk
  have hsq : κ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hkpos.le hκ 2
  have hsq₀ := (pow_le_pow_left₀ hk₀.le hk 2).trans hsq
  have hcle := mul_le_of_le_one_right htpos.le hsq
  have hcle₀ := mul_le_of_le_one_right ht₀.le hsq₀
  have hc₀ := mul_pos ht₀ (sq_pos_of_pos hk₀)
  have hc := mul_pos htpos (sq_pos_of_pos hkpos)
  obtain ⟨⟨hr,hm⟩,hp⟩ := root_spec hb₀ hc₀ hcle₀
  refine ⟨hr,?_,(review_ksz_bounds (hb₀.trans_le hb) hc hcle).1⟩
  have hcmp := (fixed_cap_bound hb₀ hb (mul_pos htpos (sq_pos_of_pos hk₀))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀.le hk 2) htpos.le) hcle le_rfl).2
  refine le_trans ?_ hcmp
  apply (root_test hb₀ (mul_pos htpos (sq_pos_of_pos hk₀))
    (mul_le_of_le_one_right htpos.le hsq₀) hr.le (hm.trans (min_le_min ht le_rfl))).1.mpr
  have hs := (review_ksz_bounds hb₀ hc₀ hcle₀).2
  rw [mul_div_cancel_left₀ _ ht₀.ne',Real.sqrt_sq hk₀.le] at hs
  have hs2 := pow_le_pow_left₀ hr.le hs 2
  rw [mul_pow] at hs2
  unfold cubic at hp ⊢
  nlinarith only [hp,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs2)]

/-- The radical formula equals its rationalization. In ordinary arithmetic
the joint zero case uses the value zero separately. Lean's total division
also assigns zero to its rationalized expression. -/
theorem negative_threshold_radical {b t ν : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (t^2+4*(b*ν)^2)-t)/2 =
      2*(b*ν)^2/(Real.sqrt (t^2+4*(b*ν)^2)+t) := by
  by_cases h : b*ν = 0
  · rw [h]
    simp [Real.sqrt_sq ht]
  have hw := Real.sqrt_pos_of_pos (show 0 < t^2+4*(b*ν)^2 by
    have := sq_pos_of_ne_zero h
    linarith [sq_nonneg t])
  apply (eq_div_iff (add_pos_of_pos_of_nonneg hw ht).ne').mpr
  nlinarith only [Real.sq_sqrt (show 0 ≤ t^2+4*(b*ν)^2 by positivity)]

/-- The radical formula gives a nonsingular zero lower bound at the
joint zero. The actual edge remains strictly positive. -/
theorem negative_threshold_joint_zero {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    (Real.sqrt (0^2+4*(b*0)^2)-0)/2 = 0 ∧
    0 < negThresholdEdge b 0 M 0 ∧
    negThresholdEdge b 0 M 0 = 2*b^2/(Real.sqrt (M^2+4*b^2)+M) :=
  ⟨by norm_num,(negThresholdEdge_spec hb le_rfl hM le_rfl zero_le_one).1,
    negThresholdEdge_at_zero hb le_rfl hM⟩

/-- Uniform negative magnitude from a bounded threshold and a positive
projection minimum, independently of the leading norm. -/
theorem fixed_negative_bound {b₀ b t T M n₀ ν : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (ht : 0 ≤ t) (htM : t ≤ M) (htT : t ≤ T)
    (hn₀ : 0 < n₀) (hn : n₀ ≤ ν) (hν : ν ≤ 1) :
    0 < (Real.sqrt (T^2+4*(b₀*n₀)^2)-T)/2 ∧
      (Real.sqrt (T^2+4*(b₀*n₀)^2)-T)/2 ≤ negThresholdEdge b t M ν := by
  have hT := ht.trans htT
  have hbpos := hb₀.trans_le hb
  have hνpos := hn₀.trans_le hn
  have hprod := mul_pos hb₀ hn₀
  have hcmp := mul_le_mul hb hn hn₀.le hbpos.le
  rw [negative_threshold_radical hT]
  obtain ⟨hpos,_,hlower⟩ := negative_endpoint hprod hT
  refine ⟨hpos,le_trans ?_ (negThresholdEdge_uniform_lower hbpos ht htM hνpos.le hν)⟩
  obtain ⟨hd,heq,_⟩ := negative_endpoint (mul_pos hbpos hνpos) ht
  by_contra! h
  have bad := hlower _ hd h
  refine bad.not_ge ((pow_le_pow_left₀ hprod.le hcmp 2).trans (heq.ge.trans ?_))
  exact mul_le_mul_of_nonneg_left (add_le_add htT le_rfl) hd.le

/-- The sufficient decay condition allows all three inputs to vary. -/
theorem review_ksz_decay {ι : Type*} {L : Filter ι} {b M α : ι → ℝ}
    (h : ∀ᶠ i in L, 0 < b i ∧ 0 < α i ∧ α i ≤ M i)
    (hlim : Tendsto (fun i => (b i)^2*α i/M i) L (𝓝 0)) :
    Tendsto (fun i => root (b i) (M i) (α i)) L (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt ((b i)^2*α i/M i)) L (𝓝 0) := by
    simpa using hlim.sqrt
  apply squeeze_zero' _ _ hs
  · filter_upwards [h] with i hi
    exact (root_spec hi.1 hi.2.1 hi.2.2).1.1.le
  · filter_upwards [h] with i hi
    rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hi.1.le]
    exact (review_ksz_bounds hi.1 hi.2.1 hi.2.2).2

/-- One qualifying level suffices in any strictly increasing finite list.
Its index may vary between instances. -/
theorem fixed_multilevel_bound {b₀ b t₀ k₀ : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (ht₀ : 0 < t₀) (hk₀ : 0 < k₀)
    (ht : StrictMono t) (ht0 : t 0 = 0) (h0 : κ 0 = 1) (hend : κ (k+1) = 0)
    (hanti : Antitone κ) (hnn : ∀ i, 0 ≤ κ i)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (htj : t₀ ≤ t j) (hkj : k₀ ≤ κ j) :
    0 < root b₀ t₀ (t₀*k₀^2) ∧ root b₀ t₀ (t₀*k₀^2) ≤ multiEdge b k t κ := by
  have hle (i : ℕ) : κ i ≤ 1 := (hanti (Nat.zero_le i)).trans h0.le
  have hstep (i : ℕ) : 0 ≤ t (i+1)-t i := (sub_pos.mpr (ht (Nat.lt_succ_self i))).le
  let a := ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)
  have has : ∑ i ∈ Finset.range j, (t (i+1)-t i) = t j := by
    rw [Finset.sum_range_sub,ht0,sub_zero]
  have hlo : t j * κ j^2 ≤ a := by
    rw [mul_comm,←has,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hnn j) (hanti (Finset.mem_range.mp hi)) 2) (hstep i)
  have hhi : a ≤ t j := by
    refine le_trans ?_ has.le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_left (hstep i)
    simpa using pow_le_pow_left₀ (hnn (i+1)) (hle (i+1)) 2
  have hkpos := hk₀.trans_le hkj
  have hbpos := hb₀.trans_le hb
  have hfixed := fixed_angle_bound hb₀ hb ht₀ htj hk₀ hkj (hle j)
  have hcap := fixed_cap_bound hbpos le_rfl
    (mul_pos (ht₀.trans_le htj) (sq_pos_of_pos hkpos)) hlo hhi le_rfl
  exact ⟨hfixed.1,hfixed.2.1.trans (hcap.2.trans
    (sampled_caps_dominate_cubics hbpos (hj.trans hjk) ht ht0 h0 hend hanti hnn
      (hkpos.trans_le (hanti hj)) j hj hjk))⟩

end Saddle
