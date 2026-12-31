import Saddle.SpectralBridge

namespace Saddle
open ContinuousLinearMap BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Telescoping the high-band reciprocals for any finite number of nested projections. -/
theorem many_threshold_resolvent (A : H →L[ℝ] H) (ha : A.IsPositive)
    (t : ℕ → ℝ) (ht : Monotone t) (ht0 : t 0=0)
    (E : ℕ → Submodule ℝ H) [∀ i, (E i).HasOrthogonalProjection] (hE0 : E 0=⊤)
    (nest : ∀ i, E (i+1) ≤ E i)
    (inv : ∀ i z, z ∈ E i → A z ∈ E i)
    (low : ∀ i z, z ∈ E i → t i*‖z‖^2 ≤ inner ℝ (A z) z)
    {d s : ℝ} (hd : 0<d) (hs : 0≤s) :
    ∃ R : H →L[ℝ] H, (∀ n, d • R n+s • A (R n)=n) ∧ (∀ x, R (d • x+s • A x)=x) ∧
      ∀ n (k : ℕ), inner ℝ (R n) n ≤ d⁻¹*‖n‖^2 -
        ∑ i ∈ Finset.range k, ((d+s*t i)⁻¹-(d+s*t (i+1))⁻¹)*‖(E (i+1)).starProjection n‖^2 := by
  obtain ⟨R,hR,hL⟩ := shifted_positive_inverse A ha hd hs
  refine ⟨R,hR,hL,?_⟩
  intro n k
  let P := fun i => (E i).starProjection
  let h := fun i => (d+s*t i)⁻¹
  have den (i : ℕ) : 0 < d+s*t i := by
    have := ht (Nat.zero_le i)
    rw [ht0] at this
    positivity
  have comm (i : ℕ) (x : H) : P i (A x)=A (P i x) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact inv i _ ((E i).orthogonalProjectionOnto x).property
    · intro y hy
      rw [← map_sub]
      exact (ha.isSymmetric _ _).trans ((E i).starProjection_inner_eq_zero x (A y) (inv i y hy))
  have commute (i : ℕ) (x : H) : P i (R x)=R (P i x) := by
    have hh := congrArg (P i) (hR x)
    rw [map_add,map_smul,map_smul,comm] at hh
    rw [← hh,hL]
  have bound (i : ℕ) (z : H) (hz : z ∈ E i) : inner ℝ (R z) z ≤ h i*‖z‖^2 := by
    have iz := (Submodule.starProjection_eq_self_iff.mpr hz)
    have hzR : R z ∈ E i := Submodule.starProjection_eq_self_iff.mp (by
      change P i (R z)=R z
      rw [commute]; exact congrArg R iz)
    have he : inner ℝ (R z) z=d*‖R z‖^2+s*inner ℝ (A (R z)) (R z) := by
      calc
        _ = inner ℝ (d • R z+s • A (R z)) (R z) := by rw [hR,real_inner_comm]
        _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have w := square_bound (den i) 1 (R z) z
    simp only [mul_one,one_pow,one_div] at w
    dsimp [h]
    nlinarith only [he,w,mul_le_mul_of_nonneg_left (low i (R z) hzR) hs]
  let gap := fun i => h i*‖P i n‖^2 - inner ℝ (R (P i n)) (P i n)
  have step (i : ℕ) : (h i-h (i+1))*‖P (i+1) n‖^2 + gap (i+1) ≤ gap i := by
    have sel : P (i+1) (P i n) = P (i+1) n := nested_proj _ _ (nest i) n
    have split := split_inner (E (i+1)) (R (P i n)) (P i n)
    change inner ℝ (R (P i n)-P (i+1) (R (P i n))) (P i n-P (i+1) (P i n)) +
      inner ℝ (P (i+1) (R (P i n))) (P (i+1) (P i n)) = _ at split
    rw [commute,sel,←map_sub] at split
    have sq := split_inner (E (i+1)) (P i n) (P i n)
    change inner ℝ (P i n - P (i+1) (P i n)) (P i n - P (i+1) (P i n)) + inner ℝ (P (i+1) (P i n)) (P (i+1) (P i n)) = inner ℝ (P i n) (P i n) at sq
    simp only [sel,real_inner_self_eq_norm_sq] at sq
    have bd := bound i (P i n-P (i+1) n) ((E i).sub_mem ((E i).orthogonalProjectionOnto n).property
      (nest i ((E (i+1)).orthogonalProjectionOnto n).property))
    dsimp only [gap]
    nlinarith only [split,bd,congrArg (h i*·) sq]
  have total (q : ℕ) : (∑ i ∈ Finset.range q, (h i-h (i+1))*‖P (i+1) n‖^2) + gap q ≤ gap 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_range_succ]; linarith only [ih,step q]
  have rem := bound k (P k n) ((E k).orthogonalProjectionOnto n).property
  have z : P 0 n=n := Submodule.starProjection_eq_self_iff.mpr (by rw [hE0]; trivial)
  have first : h 0=d⁻¹ := by simp [h,ht0]
  have result := total k
  dsimp only [gap] at result
  rw [z,first] at result
  change inner ℝ (R n) n ≤ d⁻¹*‖n‖^2 - ∑ i ∈ Finset.range k, (h i-h (i+1))*‖P (i+1) n‖^2
  linarith only [result,rem]

/-- The successive-difference estimate with the actual spectral cutoffs and
lower bounds for the high-band masses. The index k is arbitrary. -/
theorem many_canonical_thresholds (A : H →L[ℝ] H) (ha : A.IsPositive)
    (t : ℕ → ℝ) (ht : Monotone t) (ht0 : t 0=0) (hp : ∀ i, 0<t (i+1))
    {d s : ℝ} (hd : 0<d) (hs : 0≤s) :
    letI (i : ℕ) : CompleteSpace (powerThresholdSpace A (t i)) :=
      powerThreshold_complete A ha (t i)
    ∃ R : H →L[ℝ] H, (∀ n, d • R n+s • A (R n)=n) ∧ (∀ x, R (d • x+s • A x)=x) ∧
      ∀ (n : H) (k : ℕ) (mass : ℕ → ℝ), ‖n‖=1 →
        (∀ i<k, mass i ≤ ‖(powerThresholdSpace A (t (i+1))).starProjection n‖^2) →
        inner ℝ (R n) n ≤ d⁻¹ -
          ∑ i ∈ Finset.range k, ((d+s*t i)⁻¹-(d+s*t (i+1))⁻¹)*mass i := by
  let E := fun i => powerThresholdSpace A (t i)
  let (i : ℕ) : CompleteSpace (E i) := powerThreshold_complete A ha (t i)
  have top0 : E 0=⊤ := by
    apply top_unique
    apply powerThreshold_maximal A ha (le_of_eq ht0.symm)
    · simp
    · intro z _; simpa [ht0] using ha.inner_nonneg_left z
  have nested : ∀ i, E (i+1) ≤ E i := by
    intro i; cases i with
    | zero => rw [top0]; exact le_top
    | succ i => exact powerThreshold_antitone A ha (hp i) (ht (Nat.le_succ _))
  have inv : ∀ i z, z ∈ E i → A z ∈ E i := by
    intro i; cases i with
    | zero => rw [top0]; simp
    | succ i => exact (powerThreshold_spec A ha (hp i)).2.2
  have low : ∀ i z, z ∈ E i → t i*‖z‖^2 ≤ inner ℝ (A z) z := by
    intro i; cases i with
    | zero => intro z _; simpa [ht0] using ha.inner_nonneg_left z
    | succ i => exact (powerThreshold_spec A ha (hp i)).2.1
  obtain ⟨R,hr,hl,bd⟩ := many_threshold_resolvent A ha t ht ht0 E top0 nested inv low hd hs
  refine ⟨R,hr,hl,?_⟩
  intro n k mass hn hm
  have h := bd n k
  rw [hn,one_pow,mul_one] at h
  apply h.trans
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i hi
  have ti := ht (Nat.zero_le i)
  rw [ht0] at ti
  have den : 0 < d+s*t i := by positivity
  have anti := inv_anti₀ den (add_le_add_right (mul_le_mul_of_nonneg_left (ht (Nat.le_succ i)) hs) d)
  exact mul_le_mul_of_nonneg_left (hm i (Finset.mem_range.mp hi)) (sub_nonneg.mpr anti)

end Saddle
