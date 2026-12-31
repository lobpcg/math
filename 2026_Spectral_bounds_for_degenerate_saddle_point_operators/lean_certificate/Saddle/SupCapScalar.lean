import Saddle.Profile
import Saddle.HilbertCap

/-! Order preservation of the resolvent comparison determined by cap data.
The proof uses nonnegative divided-difference weights on a uniform grid.
It has an explicit error and takes no spectral-measure hypothesis on A. -/
namespace Saddle
open Set MeasureTheory ContinuousLinearMap
noncomputable section

def capGrid (δ : ℝ) (i : ℕ) : ℝ := i * δ
def capWeight (d s δ : ℝ) (i : ℕ) : ℝ :=
  s / ((d + s * capGrid δ i) * (d + s * capGrid δ (i + 1)))
def capSum (d s δ : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, capWeight d s δ i * (f (capGrid δ (i+1)) - f (capGrid δ i))

variable {d s δ : ℝ}
@[simp] theorem capGrid_zero (δ : ℝ) : capGrid δ 0 = 0 := by simp [capGrid]

theorem capGrid_step (δ : ℝ) (i : ℕ) : capGrid δ (i+1) = capGrid δ i + δ := by
  simp [capGrid, add_mul]

theorem capGrid_mono (hδ : 0 < δ) : Monotone (capGrid δ) :=
  monotone_nat_of_le_succ fun i => by rw [capGrid_step]; linarith

theorem capGrid_nn (hδ : 0 < δ) (i : ℕ) : 0 ≤ capGrid δ i := by
  unfold capGrid; positivity

theorem capWeight_nn (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (i : ℕ) :
    0 ≤ capWeight d s δ i := by
  have := capGrid_nn hδ i
  have := capGrid_nn hδ (i+1)
  unfold capWeight; positivity

theorem capWeight_anti (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) :
    Antitone (capWeight d s δ) := by
  intro i j hij
  have h (n : ℕ) : 0 < d + s * capGrid δ n := by have := capGrid_nn hδ n; positivity
  have hu {u v : ℕ} (huv : u ≤ v) : d+s*capGrid δ u ≤ d+s*capGrid δ v :=
    add_le_add_right (mul_le_mul_of_nonneg_left (capGrid_mono hδ huv) hs.le) _
  exact div_le_div_of_nonneg_left hs.le (mul_pos (h _) (h _))
    (mul_le_mul (hu hij) (hu (Nat.succ_le_succ hij)) (h _).le (h _).le)

theorem capWeight_upper (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (i : ℕ) :
    capWeight d s δ i ≤ s/(d*d) := by
  have h (j : ℕ) : d ≤ d+s*capGrid δ j :=
    le_add_of_nonneg_right (mul_nonneg hs.le (capGrid_nn hδ j))
  exact div_le_div_of_nonneg_left hs.le (mul_pos hd hd)
    (mul_le_mul (h _) (h _) hd.le (hd.le.trans (h _)))

theorem capWeight_drop (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (i : ℕ) :
    capWeight d s δ i * δ =
    (d + s * capGrid δ i)⁻¹ - (d + s * capGrid δ (i+1))⁻¹ := by
  have a := capGrid_nn hδ i
  unfold capWeight
  rw [capGrid_step]
  field_simp
  ring

theorem capSum_step (d s δ : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    capSum d s δ (n+1) f = capSum d s δ n f +
    capWeight d s δ n * (f (capGrid δ (n+1)) - f (capGrid δ n)) := by
  unfold capSum; rw [Finset.sum_range_succ]

/-- Discrete summation by parts. Only the values of the cap curve are ordered. -/
theorem capSum_order (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (n : ℕ)
    (f g : ℝ → ℝ) (he : f 0 = g 0) (hle : ∀ i ≤ n, f (capGrid δ i) ≤ g (capGrid δ i)) :
    capSum d s δ n f ≤ capSum d s δ n g := by
  have aux : ∀ j ≤ n, capWeight d s δ j * (g (capGrid δ j) - f (capGrid δ j)) ≤
      capSum d s δ j g - capSum d s δ j f := by
    intro j
    induction j with
    | zero => simp [he, capSum]
    | succ j ih =>
      intro hj
      have h := mul_le_mul_of_nonneg_right
        (capWeight_anti hd hs hδ (Nat.le_succ j)) (sub_nonneg.mpr (hle _ hj))
      rw [capSum_step, capSum_step]
      linarith only [h, ih (Nat.le_of_succ_le hj)]
  exact sub_nonneg.mp ((mul_nonneg (capWeight_nn hd hs hδ n)
    (sub_nonneg.mpr (hle n le_rfl))).trans (aux n le_rfl))

theorem capSum_point (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (ht : x ≤ capGrid δ n) :
    d⁻¹ - (d + s*x)⁻¹ ≤ capSum d s δ n (fun t => min x t) + s/(d*d)*δ := by
  have full (j : ℕ) (hj : capGrid δ j ≤ x) :
      capSum d s δ j (fun t => min x t) = d⁻¹ - (d+s*capGrid δ j)⁻¹ := by
    induction j with
    | zero => simp [capSum]
    | succ j ih =>
      have hu := (capGrid_mono hδ (Nat.le_succ j)).trans hj
      rw [capSum_step, ih hu, min_eq_right hj, min_eq_right hu,
        show capGrid δ (j+1)-capGrid δ j=δ by rw [capGrid_step]; ring,
        capWeight_drop hd hs hδ]
      ring
  induction n with
  | zero =>
    rw [capGrid_zero] at ht
    have hx0 := le_antisymm ht hx
    subst x; simp [capSum]; positivity
  | succ j ih =>
    rw [capSum_step]
    by_cases hj : x ≤ capGrid δ j
    · simpa [min_eq_left hj, min_eq_left ht] using (show d⁻¹-(d+s*x)⁻¹ ≤
        capSum d s δ j (fun t => min x t)+capWeight d s δ j*(x-x)+s/(d*d)*δ by
          simpa using ih hj)
    have hu := (not_le.mp hj).le
    rw [full j hu, min_eq_right hu, min_eq_left ht]
    have ha := inv_anti₀ (show 0 < d+s*x by positivity)
      (show d+s*x ≤ d+s*capGrid δ (j+1) by gcongr)
    have hb := mul_le_mul_of_nonneg_right (capWeight_upper hd hs hδ j) hδ.le
    have hc := mul_nonneg (capWeight_nn hd hs hδ j) (sub_nonneg.mpr hu)
    linarith only [ha,hb,hc,capWeight_drop hd hs hδ j]

end
end Saddle
