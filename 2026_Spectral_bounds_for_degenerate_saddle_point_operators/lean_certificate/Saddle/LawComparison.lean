import Saddle.SupProfileLink
import Saddle.SupCapOrder

/- A telescoping argument for recovering vector integrals from closed tails.
   It permits atoms at every grid point, including the two endpoints. -/
namespace VectorLaw
open Saddle Set MeasureTheory ContinuousLinearMap
noncomputable section

theorem exactIncrement {D m : ℝ → ℝ} {M L : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hm : ∀ u ∈ Icc 0 M, 0 ≤ m u)
    (hzero : m 0 = 1)
    (hd : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ M →
      |D u - D v| ≤ L * (v-u) * (m u-m v)) : D 0 = D M := by
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (L*M / |D 0 - D M|)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let δ := M/n
  have hδ : 0 < δ := div_pos hM hn'
  let g (j : ℕ) := (j:ℝ)*δ
  have hg : g n = M := by dsimp [g,δ];field_simp
  have hsum (j : ℕ) (hj : j ≤ n) :
      |D 0-D (g j)| ≤ L*δ*(m 0-m (g j)) := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      have hs : g (j+1) = g j + δ := by dsimp [g]; push_cast; ring
      have h := hd (g j) (g (j+1)) (by unfold g; positivity) (by linarith)
        (by rw [←hg];exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hδ.le)
      rw [show g (j+1)-g j = δ by linarith] at h
      exact (abs_sub_le (D 0) (D (g j)) (D (g (j+1)))).trans
        ((add_le_add (ih (by omega)) h).trans (le_of_eq (by ring)))
  have hh := hsum n le_rfl
  rw [hg,hzero] at hh
  have hlt : L*δ < |D 0-D M| := by
    rw [show L*δ = L*M/n by unfold δ; ring,div_lt_iff₀ hn',mul_comm _ (n:ℝ)]
    exact (div_lt_iff₀ hp).mp hn
  exact hlt.not_ge (hh.trans (by nlinarith [mul_nonneg (mul_pos hL hδ).le (hm M ⟨hM.le,le_rfl⟩)]))

theorem law0 (μ : Measure ℝ) [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : μ (Icc 0 M)ᶜ = 0) : μ.real (Icc 0 M) = 1 := by
  have h := Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_compl_zero hsupp)
  have k := congrArg (fun ν : Measure ℝ => ν univ) h
  simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter,measure_univ] at k
  simp [Measure.real,k]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def Tail (A : H →L[ℝ] H) (ha : A.IsPositive) (x : H) (μ : Measure ℝ) (M : ℝ) :=
  ∀ u ∈ Ioc 0 M, letI := powerThreshold_complete A ha u
                μ.real (Icc u M) = ‖(powerThresholdSpace A u).starProjection x‖ ^ 2

theorem atNode (A : H →L[ℝ] H) (ha : A.IsPositive) (x : H) (hx : ‖x‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : μ (Icc 0 M)ᶜ = 0) (htail : Tail A ha x μ M)
    {u : ℝ} (hu : u ∈ Icc 0 M) :
    letI := powerThreshold_complete A ha u
    μ.real (Icc u M) = ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    let := powerThreshold_complete A ha 0
    have he : (powerThresholdSpace A 0).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (by rw [at_zero_cut A ha];trivial)
    rw [law0 μ hsupp,he,hx,one_pow]
  exact htail _ ⟨h,hu.2⟩

theorem matchedForms {a b c d L : ℝ} (ha : c ≤ a) (hb : a ≤ d)
    (hc : c ≤ b) (hd : b ≤ d) (h : d-c ≤ L) : |a-b| ≤ L := by
  rw [abs_le]
  constructor <;> linarith
end
end VectorLaw
