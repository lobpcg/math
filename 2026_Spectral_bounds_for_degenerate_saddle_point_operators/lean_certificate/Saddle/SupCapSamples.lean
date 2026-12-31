import Saddle.SupCapMeasure
import Saddle.HilbertCap

/-! # Admissibility and finite interpolation of exact cap samples
The rayleigh infimum extends to zero with its natural value. For strictly
increasing sample heights the derived weights are nonnegative and their
cap curve is precisely the polygonal minorant through the given data.
-/

namespace Saddle
open Set MeasureTheory ContinuousLinearMap

section ActualCaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem sample_powerThreshold_at_zero (A : H →L[ℝ] H) (hA : A.IsPositive) :
    powerThresholdSpace A 0 = ⊤ := by
  refine top_unique (powerThreshold_maximal A hA le_rfl ⊤ (fun _ _ => trivial) ?_)
  intro x _
  rw [zero_mul]
  exact hA.inner_nonneg_left x

/-- Extend the canonical cap family to the entire nonnegative half-line,
without changing its operators. -/
noncomputable def sample_nonnegativeCuts (A : H →L[ℝ] H) (hA : A.IsPositive) :
    CapCutFamily A (Ici 0) where
  space := powerThresholdSpace A
  projection := (hilbertCuts A hA).projection
  nested := by
    intro s hs t _ hst
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl | hpos
    · rw [sample_powerThreshold_at_zero A hA]; exact le_top
    exact powerThreshold_antitone A hA hpos hst
  nonneg _ ht := ht
  invariant := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | hpos
    · rw [sample_powerThreshold_at_zero A hA]; exact fun _ _ => trivial
    exact (powerThreshold_spec A hA hpos).2.2
  high := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | hpos
    · intro x _
      rw [zero_mul]
      exact hA.inner_nonneg_left x
    exact (powerThreshold_spec A hA hpos).2.1
  low _ ht := powerThreshold_low_form A hA ht

theorem hilbertCap_at_zero (A : H →L[ℝ] H) (hA : A.IsPositive) :
    hilbertCap A hA 0 = 0 := by
  let _ := (hilbertCuts A hA).projection 0
  apply ContinuousLinearMap.ext
  intro x
  have he : x ∈ (hilbertCuts A hA).space 0 := by
    change x ∈ powerThresholdSpace A 0
    rw [sample_powerThreshold_at_zero A hA]
    exact trivial
  change A (x-((hilbertCuts A hA).space 0).starProjection x) +
    (0 : ℝ) • ((hilbertCuts A hA).space 0).starProjection x = 0
  rw [Submodule.starProjection_eq_self_iff.mpr he]
  simp

theorem hilbert_cap_form_concave (A : H →L[ℝ] H) (hA : A.IsPositive) (x : H) :
    ConcaveOn ℝ (Ici 0) (fun u => inner ℝ (hilbertCap A hA u x) x) :=
  (sample_nonnegativeCuts A hA).form_concave hA (convex_Ici _) x

theorem sample_hilbert_cap_curve_shape (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) (M : ℝ) :
    let a := fun u => rayleighLower (hilbertCap A hA u) N
    a 0 = 0 ∧ MonotoneOn a (Icc 0 M) ∧ ConcaveOn ℝ (Icc 0 M) a ∧
      LipschitzOnWith 1 a (Icc 0 M) := by
  let F := sample_nonnegativeCuts A hA
  have hsub : Icc (0 : ℝ) M ⊆ Ici 0 := fun _ hx => hx.1
  refine ⟨?_,?_,(F.profile_concave hA (convex_Ici _) N v hv).subset hsub (convex_Icc _ _),
    (F.profile_lipschitz hA N v hv).mono hsub⟩
  · change rayleighLower (hilbertCap A hA 0) N = 0
    rw [hilbertCap_at_zero]
    apply le_antisymm
    · apply (rayleigh_lower_glb _ N v hv).1
      exact ⟨v,hv,by simp⟩
    · apply (rayleigh_lower_glb _ N v hv).2
      rintro _ ⟨x,_,rfl⟩
      simp
  · intro s hs t ht hst
    apply (rayleigh_lower_glb _ N v hv).2
    rintro _ ⟨x,hx,rfl⟩
    exact ((rayleigh_lower_glb (F.cap s) N v hv).1 ⟨x,hx,rfl⟩).trans
      (sub_nonneg.mp (F.form_difference hA hs.1 ht.1 hst x).1)

end ActualCaps

/-- Exact cap samples determine admissible tail heights for a new measure.
No comparison of individual tail heights with projector infima is assumed. -/
theorem cap_sample_slopes {k : ℕ} {t : ℕ → ℝ} (hk : 1 ≤ k) (ht : StrictMono t)
    (ht0 : t 0 = 0) (a : ℝ → ℝ) (ha0 : a 0 = 0) (hmono : MonotoneOn a (Icc 0 (t k)))
    (hconc : ConcaveOn ℝ (Icc 0 (t k)) a) (hlip : LipschitzOnWith 1 a (Icc 0 (t k)))
    (hpos : 0 < a (t k)) :
    ∃ κ : ℕ → ℝ, κ 0 = 1 ∧ κ (k+1) = 0 ∧ Antitone κ ∧ (∀ i, 0 ≤ κ i) ∧
      0 < κ 1 ∧
      (∀ i < k, κ (i+1)^2 = (a (t (i+1))-a (t i))/(t (i+1)-t i)) ∧
      (∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) := by
  let q := fun i => (a (t (i+1))-a (t i))/(t (i+1)-t i)
  let κ : ℕ → ℝ := fun n => if n = 0 then 1 else if n ≤ k then Real.sqrt (q (n-1)) else 0
  have hmem {i : ℕ} (hi : i ≤ k) : t i ∈ Icc 0 (t k) :=
    ⟨ht0 ▸ ht.monotone (Nat.zero_le i), ht.monotone hi⟩
  have hq {i : ℕ} (hi : i < k) : 0 ≤ q i ∧ q i ≤ 1 := by
    have hstep := ht (Nat.lt_succ_self i)
    have h := hlip.dist_le_mul _ (hmem hi) _ (hmem hi.le)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.mpr hstep)] at h
    exact ⟨div_nonneg (sub_nonneg.mpr (hmono (hmem hi.le) (hmem hi) hstep.le))
      (sub_nonneg.mpr hstep.le), (div_le_one (sub_pos.mpr hstep)).mpr ((le_abs_self _).trans h)⟩
  have hzero : κ 0 = 1 := by simp [κ]
  have hsucc (i : ℕ) : κ (i+1) = if i < k then Real.sqrt (q i) else 0 := by
    simp [κ]
  have hnonneg : ∀ i, 0 ≤ κ i := by
    intro i
    cases i with
    | zero => rw [hzero]; exact zero_le_one
    | succ i => rw [hsucc]; split <;> positivity
  have hanti : Antitone κ := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hsucc]
    by_cases hn : n < k
    · rw [ite_eq_left hn]
      cases n with
      | zero =>
        rw [hzero]
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hq (i := 0) hk).2
      | succ i =>
        rw [hsucc, ite_eq_left (Nat.lt_of_succ_lt hn)]
        exact Real.sqrt_le_sqrt (hconc.slope_anti_adjacent
          (hmem (Nat.lt_of_succ_lt hn).le) (hmem hn)
          (ht (Nat.lt_succ_self i)) (ht (Nat.lt_succ_self (i+1))))
    · rw [ite_eq_right hn]
      exact hnonneg n
  have hsq : ∀ i < k, κ (i+1)^2 = q i := by
    intro i hi
    rw [hsucc, ite_eq_left hi, Real.sq_sqrt (hq hi).1]
  have hc : ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i) := by
    intro j
    induction j with
    | zero => simp [ht0,ha0]
    | succ j ih =>
      intro hj
      have hd := sub_ne_zero.mpr (ht (Nat.lt_succ_self j)).ne'
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj), hsq j hj]
      dsimp only [q]
      rw [div_mul_cancel₀ _ hd]
      ring
  refine ⟨κ,hzero,by simp [hsucc],hanti,hnonneg,?_,hsq,hc⟩
  by_contra! hnot
  have hz (i : ℕ) : κ (i+1) = 0 :=
    le_antisymm ((hanti (Nat.succ_le_succ (Nat.zero_le i))).trans hnot) (hnonneg _)
  rw [hc k le_rfl] at hpos
  simp [hz] at hpos

/-- The atomic witness has piecewise affine capped energy, including
every end interval where the slope may vanish. -/
theorem cap_sample_segments {k : ℕ} {t κ : ℕ → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (a : ℝ → ℝ) (hend : κ (k+1) = 0)
    (hdata : ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i))
    {j : ℕ} (hj : j ≤ k) {x : ℝ} (hl : t j ≤ x) (hr : j < k → x ≤ t (j+1)) :
    ∑ i ∈ Finset.range (k+1), multiWeight κ i * min (t i) x =
      a (t j) + κ (j+1)^2 * (x - t j) := by
  have hhead (m : ℕ) :
      (∑ i ∈ Finset.range (m+1), multiWeight κ i * t i) + κ (m+1)^2 * t m =
      ∑ i ∈ Finset.range m, κ (i+1)^2 * (t (i+1)-t i) := by
    induction m with
    | zero => simp [ht0]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m)
        (f := fun i => κ (i+1)^2 * (t (i+1)-t i)), ← ih]
      unfold multiWeight
      ring
  have hfirst :
      (∑ i ∈ Finset.range (j+1), multiWeight κ i * min (t i) x) =
      ∑ i ∈ Finset.range (j+1), multiWeight κ i * t i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [min_eq_left ((ht.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hl)]
  have htail :
      (∑ i ∈ Finset.Ico (j+1) (k+1), multiWeight κ i * min (t i) x) = κ (j+1)^2 * x := by
    rw [← multiWeight_tail_sum k (j+1) (Nat.succ_le_succ hj) hend, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_Ico.mp hi
    rw [min_eq_right ((hr (by omega)).trans (ht.monotone hi1))]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hj), hfirst, htail, hdata j hj, ← hhead j]
  ring

theorem cap_sample_nodes {k : ℕ} {t κ : ℕ → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (a : ℝ → ℝ) (hend : κ (k+1) = 0)
    (hdata : ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) :
    ∀ j ≤ k, ∑ i ∈ Finset.range (k+1), multiWeight κ i * min (t i) (t j) = a (t j) := by
  intro j hj
  rw [cap_sample_segments ht ht0 a hend hdata hj le_rfl
    (fun _ => ht.monotone (Nat.le_succ j))]
  simp

/-- Concavity places the entire cap curve of the atomic measure below the
original curve, even though only finitely many samples have been specified. -/
theorem cap_sample_interpolation {k : ℕ} {t κ : ℕ → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (a : ℝ → ℝ) (hconc : ConcaveOn ℝ (Icc 0 (t k)) a)
    (hend : κ (k+1) = 0)
    (hdata : ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) :
    ∀ x ∈ Icc 0 (t k), ∑ i ∈ Finset.range (k+1), multiWeight κ i * min (t i) x ≤ a x := by
  intro x hx
  let j := Nat.findGreatest (fun i => t i ≤ x) k
  have hj : j ≤ k := Nat.findGreatest_le _
  have hl : t j ≤ x := Nat.findGreatest_spec (P := fun i => t i ≤ x)
    (Nat.zero_le k) (ht0.le.trans hx.1)
  have hru : j < k → x < t (j+1) := by
    intro hlt
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun i => t i ≤ x)
      (Nat.lt_succ_self j) hlt)
  rw [cap_sample_segments ht ht0 a hend hdata hj hl (fun h => (hru h).le)]
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    simp
  have hjk : j < k := lt_of_le_of_ne hj (fun he => by rw [he] at h; exact not_lt.mpr hx.2 h)
  have hr := hru hjk
  have hd : a (t (j+1)) = a (t j) + κ (j+1)^2 * (t (j+1)-t j) := by
    rw [hdata (j+1) hjk, hdata j hj, Finset.sum_range_succ]
  have had := hconc.slope_anti_adjacent
    ⟨ht0 ▸ ht.monotone (Nat.zero_le j),ht.monotone hj⟩
    ⟨ht0 ▸ ht.monotone (Nat.zero_le (j+1)),ht.monotone hjk⟩ h hr
  rw [div_le_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr h),hd] at had
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (ht (Nat.lt_succ_self j)))
  linarith only [had]

end Saddle
