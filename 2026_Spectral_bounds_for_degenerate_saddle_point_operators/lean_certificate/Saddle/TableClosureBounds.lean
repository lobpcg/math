import Saddle.SupFixedData
import Saddle.Profile

/-! The uniform estimates in Table 4. No continuity of a maximizing index in
    the contrast parameter is needed. -/
namespace Saddle
open MeasureTheory Set

/-- A qualifying level can vary across the family. Taking the maximum
    of the capped cubics retains the common comparison. -/
theorem table_cap_maximum {b₀ b a m M T : ℝ} (c : ℝ → ℝ)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (ha : 0 < a)
    (hc : ContinuousOn c (Icc m M))
    (hpos : ∀ x ∈ Icc m M, 0 < c x) (hct : ∀ x ∈ Icc m M, c x ≤ x)
    (hsome : ∃ x ∈ Icc m M, x ≤ T ∧ a ≤ c x) :
    0 < root b₀ T a ∧ ∃ t ∈ Icc m M,
      (∀ x ∈ Icc m M, root b x (c x) ≤ root b t (c t)) ∧
      root b₀ T a ≤ root b t (c t) := by
  obtain ⟨x,hx,hT,ha'⟩ := hsome
  obtain ⟨t,ht,hmax⟩ := cap_maximum_exists (hb₀.trans_le hb) (hx.1.trans hx.2) c hc hpos hct
  obtain ⟨hr,hl⟩ := fixed_cap_bound hb₀ hb ha ha' (hct x hx) hT
  exact ⟨hr,t,ht,hmax,hl.trans (hmax x hx)⟩

/-- The exact sampled endpoint inherits a lower bound from any
    controlled sample. Summing the squared slopes supplies all cap values. -/
theorem table_combined_bound {b₀ b a T : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (ha : 0 < a)
    (ht : StrictMono t) (ht0 : t 0 = 0) (h0 : κ 0 = 1) (hend : κ (k+1) = 0)
    (hanti : Antitone κ) (hnn : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1)
    (hsome : ∃ j, 1 ≤ j ∧ j ≤ k ∧ t j ≤ T ∧
      a ≤ ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) :
    0 < root b₀ T a ∧ root b₀ T a ≤ multiEdge b k t κ := by
  obtain ⟨j,hj,hjk,hT,hval⟩ := hsome
  have hi : ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i) ≤ t j := by
    have hsum : ∑ i ∈ Finset.range j, (t (i+1)-t i) = t j := by
      rw [Finset.sum_range_sub,ht0,sub_zero]
    refine le_trans ?_ hsum.le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_left (sub_nonneg.mpr (ht (Nat.lt_succ_self i)).le)
    simpa using pow_le_pow_left₀ (hnn (i+1)) ((hanti (Nat.zero_le _)).trans h0.le) 2
  obtain ⟨hr,hl⟩ := fixed_cap_bound hb₀ hb ha hval hi hT
  exact ⟨hr,hl.trans (sampled_caps_dominate_cubics (hb₀.trans_le hb) (hj.trans hjk)
    ht ht0 h0 hend hanti hnn hk1 j hj hjk)⟩

/-- Two thresholds are exactly the two-step endpoint, even when
    the scalar equation has no interior root. -/
theorem table_two_level_bound {b₀ b t₀ k₀ m t k j : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (ht₀ : 0 < t₀) (hk₀ : 0 < k₀)
    (hm : 0 < m) (hmt : m < t) (ht : t₀ ≤ t) (hj : k₀ ≤ j)
    (hjk : j ≤ k) (hk : k ≤ 1) :
    0 < root b₀ t₀ (t₀*k₀^2) ∧ root b₀ t₀ (t₀*k₀^2) ≤ edge b m t k j := by
  let u (i : ℕ) := if i = 0 then (0:ℝ) else if i = 1 then m else t + ↑(i - 2)
  let v (i : ℕ) := if i = 0 then (1:ℝ) else if i = 1 then k else if i = 2 then j else 0
  have hju := hk₀.trans_le hj
  have hku := hju.trans_le hjk
  have hu : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    rintro (_|_|i)
    · simpa [u] using hm
    · simpa [u] using hmt
    · simp [u]
  have hv : Antitone v := by
    apply antitone_nat_of_succ_le
    rintro (_|_|_|i)
    · simpa [v] using hk
    · simpa [v] using hjk
    · simpa [v] using hju.le
    · simp [v]
  have hvp (i : ℕ) : 0 ≤ v i := by
    dsimp [v]
    split_ifs <;> linarith
  have HE : multiEnvelope b 2 u v = envelope b m t k j := by
    funext s
    norm_num [multiEnvelope,envelope,Finset.sum_range_succ,multiWeight,u,v]
  have hedge : multiEdge b 2 u v = edge b m t k j := by
    classical
    exact congrArg (fun F : ℝ → ℝ =>
      if h : ∃ s, (0<s ∧ s<b) ∧ F s = 1 then h.choose else b) HE
  rw [←hedge]
  exact fixed_multilevel_bound hb₀ hb ht₀ hk₀ hu (by simp [u]) (by simp [v])
    (by simp [v]) hv hvp 2 (by decide) le_rfl (by simpa [u] using ht) (by simpa [v] using hj)

end Saddle
