import Saddle.SupCapOrder
import Saddle.SupCapSamples

/-! # The universal positive bound from finitely many cap values

The slopes used in the strict test describe the polygonal interpolant.
The operator inequality is obtained by ordering cap curves, without assuming
any pointwise ordering of the tails of the corresponding measures.
-/

namespace Saddle
open Set ContinuousLinearMap

private theorem capSum_weighted_min (d s δ : ℝ) (n m : ℕ) (t w : ℕ → ℝ) :
    capSum d s δ n (fun x => ∑ i ∈ Finset.range m, w i * min (t i) x) =
      ∑ i ∈ Finset.range m, w i * capSum d s δ n (fun x => min (t i) x) := by
  unfold capSum
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- Average the scalar grid estimate over all atoms of the interpolant.
The error remains unchanged because the weights sum to one. -/
theorem cap_sample_test {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (h0 : κ 0 = 1) (hend : κ (k+1) = 0)
    (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i) (hs : 0 < s) (hsb : s < b) :
    CapTest (t k) (b^2-s^2) s
      (fun x => ∑ i ∈ Finset.range (k+1), multiWeight κ i * min (t i) x)
      (multiEnvelope b k t κ s / b^2) := by
  have hb : 0 < b := hs.trans hsb
  have ht_nn (i : ℕ) : 0 ≤ t i := ht0.ge.trans (ht.monotone (Nat.zero_le i))
  have hsum := multiWeight_sum k h0 hend
  constructor
  · exact Finset.sum_eq_zero (fun i _ => by rw [min_eq_right (ht_nn i), mul_zero])
  intro δ hδ n hgrid
  let d := b^2-s^2
  have hd : 0 < d := by unfold d; nlinarith
  have hpoint (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      multiWeight κ i * d⁻¹ - multiWeight κ i * (d+s*t i)⁻¹ ≤
      multiWeight κ i * capSum d s δ n (fun x => min (t i) x) +
        multiWeight κ i * (s/(d*d)*δ) := by
    rw [← mul_sub, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (multiWeight_nonneg hanti hnonneg i)
    apply capSum_point hd hs hδ n (t i) (ht_nn i)
    rw [hgrid]
    exact ht.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hsum, one_mul, one_mul, ← capSum_weighted_min] at h
  have heq : multiEnvelope b k t κ s / b^2 =
      ∑ i ∈ Finset.range (k+1), multiWeight κ i * (d+s*t i)⁻¹ := by
    unfold multiEnvelope
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_eq_mul_inv, show b^2+s*t i-s^2=d+s*t i by unfold d; ring]
  rw [heq]
  exact h

/-- A strict scalar inequality characterizes the entire open interval,
including the case where the edge is the fallback value b. -/
theorem sampled_caps_strict_iff {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) (hs : 0 < s) (hsb : s < b) :
    (s < ∑ i ∈ Finset.range k, κ (i+1)^2 *
      (profilePhi b s (t (i+1)) - profilePhi b s (t i))) ↔ s < multiEdge b k t κ := by
  have ht_nn (i : ℕ) : 0 ≤ t i := ht0.ge.trans (ht.monotone (Nat.zero_le i))
  have hd : 0 < b^2 - s^2 := by nlinarith
  rw [profile_step_sum_by_parts b s k t κ ht0 hend]
  have heq := profile_multiEnvelope_sub_one hs hsb k t κ ht_nn h0 hend
  have hiff : multiEnvelope b k t κ s < 1 ↔
      s < ∑ i ∈ Finset.range (k+1), multiWeight κ i * profilePhi b s (t i) := by
    rw [← sub_neg, heq, div_lt_iff₀ hd, zero_mul, ← mul_zero s, mul_lt_mul_iff_right₀ hs, sub_neg]
  rw [← hiff]
  refine ⟨?_,multi_below_edge hb hk ht.monotone ht0
    (ht0.ge.trans_lt (ht Nat.zero_lt_one)) h0 hend hanti hnonneg hk1 hs⟩
  intro henv
  rw [multiEnvelope_identity ht_nn h0 hend hs.le hsb] at henv
  have hneg : multiSlope b k t κ s < 0 := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith
  unfold multiEdge
  split_ifs with h
  · obtain ⟨⟨hr,hrb⟩,he⟩ := h.choose_spec
    rw [multiEnvelope_identity ht_nn h0 hend hr.le hrb] at he
    have hroot : multiSlope b k t κ h.choose = 0 := by
      apply (mul_eq_zero.mp (show h.choose * multiSlope b k t κ h.choose = 0 by
        linarith)).resolve_left hr.ne'
    by_contra! hle
    rcases hle.eq_or_lt with hEq | hlt
    · exact hneg.ne (hEq ▸ hroot)
    · have hlt' := multiSlope_strict ht_nn h0 hend hanti hnonneg hr.le hlt hsb
      linarith
  · exact hsb

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Universal exclusion for every operator whose exact samples are the
specified prefix sums. No upper spectral bound on A is needed for exclusion. -/
theorem sampled_caps_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : B.ker) (hv : ‖v‖ = 1) {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hdata : ∀ j ≤ k, rayleighLower (hilbertCap A hA (t j)) B.ker =
      ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i))
    (hs : 0 < s) (hse : s < multiEdge b k t κ) : s ∉ spectrum ℝ (block A B) := by
  have hsb := hse.trans_le (multiEdge_positive hb).2
  have hM : 0 < t k := ht0.ge.trans_lt (ht (Nat.zero_lt_of_lt hk))
  have ht1 : 0 < t 1 := ht0.ge.trans_lt (ht Nat.zero_lt_one)
  have hconc := (sample_hilbert_cap_curve_shape A hA B.ker v hv (t k)).2.2.1
  refine cap_test_exclusion A B hA v hv hM hb hs hsb hB _
    (cap_sample_test ht ht0 h0 hend hanti hnonneg hs hsb) ?_ ?_
  · intro x hx
    exact cap_sample_interpolation ht ht0 _ hconc hend hdata x ⟨hx.1.le,hx.2⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hb.ne')]
    exact multi_below_edge hb hk ht.monotone ht0 ht1 h0 hend hanti hnonneg hk1 hs hse

/-- Derive the discrete slopes and the strict scalar test directly from actual
cap values. Every point below their common positive edge is excluded. -/
theorem hilbert_sampled_caps (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : B.ker) (hv : ‖v‖ = 1) {b : ℝ} {k : ℕ} {t : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hpos : 0 < rayleighLower (hilbertCap A hA (t k)) B.ker) :
    let a := fun u => rayleighLower (hilbertCap A hA u) B.ker
    ∃ κ : ℕ → ℝ, κ 0 = 1 ∧ κ (k+1) = 0 ∧ Antitone κ ∧ (∀ i, 0 ≤ κ i) ∧
      0 < κ 1 ∧
      (∀ i < k, κ (i+1)^2 = (a (t (i+1))-a (t i))/(t (i+1)-t i)) ∧
      (∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) ∧
      (∀ s : ℝ, 0 < s → s < b →
        ((s < ∑ i ∈ Finset.range k, κ (i+1)^2 *
          (profilePhi b s (t (i+1)) - profilePhi b s (t i))) ↔ s < multiEdge b k t κ)) ∧
      (∀ s : ℝ, 0 < s → s < multiEdge b k t κ → s ∉ spectrum ℝ (block A B)) := by
  intro a
  obtain ⟨ha0,hmono,hconc,hlip⟩ := sample_hilbert_cap_curve_shape A hA B.ker v hv (t k)
  obtain ⟨κ,h0,hend,hanti,hnonneg,hk1,hslopes,hdata⟩ :=
    cap_sample_slopes hk ht ht0 a ha0 hmono hconc hlip hpos
  exact ⟨κ,h0,hend,hanti,hnonneg,hk1,hslopes,hdata,
    fun _ => sampled_caps_strict_iff hb hk ht ht0 h0 hend hanti hnonneg hk1,
    fun _ => sampled_caps_exclusion A B hA v hv hb hk ht ht0 h0 hend hanti hnonneg hk1 hB hdata⟩

end Saddle
