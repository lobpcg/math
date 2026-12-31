import Saddle.SupUnifiedWitness

/- Extension and invariance for the finite data of Proposition 4.2(ii)
   and Theorem 4.5, independent of all values outside the supplied grid. -/
namespace FiniteData
open Saddle
noncomputable section

def nodes (k : ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ k then t i else t k + ((i - k : ℕ) : ℝ)

def cuts (k : ℕ) (κ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ k+1 then κ i else 0

theorem finiteNodes {k : ℕ} {t : ℕ → ℝ} (ht : ∀ i < k, t i < t (i+1)) :
    StrictMono (nodes k t) ∧ ∀ i ≤ k, nodes k t i = t i := by
  refine ⟨strictMono_nat_of_lt_succ ?_,fun i hi => by simp [nodes,hi]⟩
  intro i
  rcases lt_trichotomy i k with h|rfl|h
  · simpa [nodes,h.le,show i+1 ≤ k by omega] using ht i h
  · simp [nodes]
  · simp only [nodes,ite_eq_right (show ¬i ≤ k by omega),ite_eq_right (show ¬i+1 ≤ k by omega)]
    exact add_lt_add_right (by exact_mod_cast (show i-k < i+1-k by omega)) _

theorem finiteCuts {k : ℕ} {κ : ℕ → ℝ} (h : ∀ i ≤ k, κ (i+1) ≤ κ i)
    (he : κ (k+1) = 0) :
    Antitone (cuts k κ) ∧ (∀ i, 0 ≤ cuts k κ i) ∧ ∀ i ≤ k+1, cuts k κ i = κ i := by
  have ha : Antitone (cuts k κ) := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i ≤ k
    · simpa [cuts,show i ≤ k+1 by omega,show i+1 ≤ k+1 by omega] using h i hi
    by_cases heq : i = k+1
    · subst i; simp [cuts,he]
    simp [cuts,show ¬ i ≤ k+1 by omega,show ¬ i+1 ≤ k+1 by omega]
  refine ⟨ha,?_,fun i hi => by simp [cuts,hi]⟩
  intro i
  by_cases hi : i ≤ k+1
  · simpa [cuts,he,hi] using ha hi
  simp [cuts,hi]

theorem finiteEdge (b : ℝ) (k : ℕ) (t κ : ℕ → ℝ) :
    multiEdge b k (nodes k t) (cuts k κ) = multiEdge b k t κ := by
  have env : multiEnvelope b k (nodes k t) (cuts k κ) = multiEnvelope b k t κ := by
    funext s
    unfold multiEnvelope
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [multiWeight,nodes,cuts,show i ≤ k by omega,show i ≤ k+1 by omega,
      show i+1 ≤ k+1 by omega]
  unfold multiEdge
  rw [env]

theorem samplesPositive {k : ℕ} {t κ a : ℕ → ℝ}
    (ht : ∀ i < k, t i < t (i+1)) (hp : 0 < κ 1)
    (ha : ∀ j ≤ k, a j = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) :
    ∀ j, 1 ≤ j → j ≤ k → 0 < a j := by
  intro j hj hjk
  rw [ha j hjk]
  apply Finset.sum_pos'
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ht i (by omega)).le)
  refine ⟨0, Finset.mem_range.mpr hj, ?_⟩
  exact mul_pos (pow_pos hp _) (sub_pos.mpr (ht 0 (by omega)))
/-- The exact slopes determine all square-root coordinates, including
    the endpoints. No value outside the measured cells is needed. -/
theorem slopeCoordinates {k : ℕ} {t κ a : ℕ → ℝ}
    (h0 : κ 0 = 1) (he : κ (k+1) = 0) (hanti : Antitone κ)
    (hn : ∀ j, 0 ≤ κ j)
    (hs : ∀ i < k, κ (i+1)^2 = (a (i+1)-a i)/(t (i+1)-t i)) :
    (∀ j, κ j = if j = 0 then 1 else if j ≤ k then
      Real.sqrt ((a j-a (j-1))/(t j-t (j-1))) else 0) ∧
    (∀ i, 0 ≤ multiWeight κ i) ∧
    ∑ i ∈ Finset.range (k+1), multiWeight κ i = 1 := by
  refine ⟨?_,multiWeight_nonneg hanti hn,multiWeight_sum k h0 he⟩
  rintro (_ | i)
  · simpa using h0
  by_cases hi : i < k
  · simp [show i+1 ≤ k by omega,← hs i hi, Real.sqrt_sq (hn _)]
  have hh : κ (i+1) = 0 := le_antisymm ((hanti (show k+1 ≤ i+1 by omega)).trans he.le) (hn _)
  simp [hh,hi]
end
end FiniteData
