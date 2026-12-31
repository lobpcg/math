import Saddle.ProfileClosureCap
import Saddle.ProfileClosureExamples

namespace Saddle
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The law agrees also beyond the chosen spectral envelope, and at zero. -/
theorem profileVectorLaw_global (A : H →L[ℝ] H) (hA : A.IsPositive)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ‖A‖ ≤ Λ) (x : H) (hx : ‖x‖ = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 Λ)ᶜ = 0 ∧
      (∀ u ≥ 0, μ.real (Icc u Λ) = profileVectorTail A hA x u) ∧
      μ.real {0} = 1 - Function.rightLim (profileVectorTail A hA x) 0 ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Icc 0 Λ)ᶜ = 0 →
        (∀ u ∈ Ioc 0 Λ, ν.real (Icc u Λ) = profileVectorTail A hA x u) → ν = μ := by
  obtain ⟨μ,hp,hs,ht⟩ := profileVectorLaw A hA hΛ hbound x hx
  have he : ∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = profileVectorTail A hA x u := ht
  refine ⟨μ,hp,hs,?_,(profile_tail_limit hΛ hs he).2,
    fun _ _ hν hν' => profile_probability_unique hν hs hν' he⟩
  intro u hu
  rcases le_or_gt u Λ with h|h
  · exact VectorLaw.atNode A hA x hx μ hs ht ⟨hu,h⟩
  unfold profileVectorTail
  rw [Icc_eq_empty_of_lt h,measureReal_empty,profileVectorTail_above A hA x
      (hbound.trans_lt h),norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Any lower profile is forced to vanish beyond the actual norm. -/
theorem profileIntegral_restrict (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) {Λ : ℝ} (hΛ : ‖A‖ ≤ Λ)
    {G : ℝ → ℝ} (hG : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ profileGamma A hA N u)
    (b s : ℝ) :
    (∀ u ∈ Ioc ‖A‖ Λ, G u = 0) ∧
    (∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) =
      ∫ u in Ioc 0 ‖A‖, profilePhiDeriv b s u * G u := by
  have he (u : ℝ) (hu : u ∈ Ioc ‖A‖ Λ) : G u = 0 := by
    have h := hG u ⟨(norm_nonneg _).trans_lt hu.1,hu.2⟩
    exact le_antisymm (h.2.trans_eq (profileGamma_above A hA N v hv hu.1)) h.1
  refine ⟨he,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right hΛ) ?_⟩
  intro x hx
  rw [he _ ⟨lt_of_not_ge (fun h => hx.2 ⟨hx.1.1,h⟩),hx.1.2⟩,mul_zero]

/-- Integrate a finite staircase directly, including the possibly empty
    terminal interval following its last node. -/
theorem profile_staircase_integral {b s Λ : ℝ} (hs : 0 < s) (hsb : s < b)
    {k : ℕ} {t κ : ℕ → ℝ} (ht : ∀ i < k, t i < t (i+1))
    (ht0 : t 0 = 0) (hk : t k ≤ Λ) {G : ℝ → ℝ}
    (hc : ∀ i < k, ∀ u ∈ Ioc (t i) (t (i+1)), G u = κ (i+1)^2)
    (hz : ∀ u ∈ Ioc (t k) Λ, G u = 0) :
    (∫ u in Ioc 0 Λ, profilePhiDeriv b s u * G u) =
      ∑ i ∈ Finset.range k, κ (i+1)^2 * (profilePhi b s (t (i+1))-profilePhi b s (t i)) := by
  let f := fun u => profilePhiDeriv b s u * G u
  have aux (n : ℕ) (hn : n ≤ k) : 0 ≤ t n ∧ IntegrableOn f (Ioc 0 (t n)) volume ∧
      (∫ u in Ioc 0 (t n), f u) =
        ∑ i ∈ Finset.range n, κ (i+1)^2 * (profilePhi b s (t (i+1))-profilePhi b s (t i)) := by
    induction n with
    | zero => simp [ht0]
    | succ j ih =>
      obtain ⟨hnn,hi,he⟩ := ih (by omega)
      have hj : j < k := by omega
      have hlt := ht j hj
      have hi' : IntervalIntegrable (profilePhiDeriv b s) volume (t j) (t (j+1)) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hlt.le]
        intro u hu
        have hd := profile_denom_pos hs hsb (hnn.trans hu.1)
        exact (continuousAt_const.div
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
          (sq_pos_of_pos hd).ne').continuousWithinAt
      have hstep : ∀ u ∈ Ioc (t j) (t (j+1)), f u = κ (j+1)^2 * profilePhiDeriv b s u := by
        intro u hu
        unfold f
        rw [hc j hj u hu,mul_comm]
      have hfi : IntegrableOn f (Ioc (t j) (t (j+1))) volume :=
        (hi'.1.const_mul (κ (j+1)^2)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => (hstep u hu).symm))
      have hu := Ioc_union_Ioc_eq_Ioc hnn hlt.le
      refine ⟨hnn.trans hlt.le,hu ▸ hi.union hfi,?_⟩
      rw [← hu,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hi hfi,he,Finset.sum_range_succ,
        setIntegral_congr_fun measurableSet_Ioc hstep,integral_const_mul,
        ← intervalIntegral.integral_of_le hlt.le]
      have hd : ∀ u ∈ uIcc (t j) (t (j+1)),
          HasDerivAt (profilePhi b s) (profilePhiDeriv b s u) u := by
        rw [uIcc_of_le hlt.le]
        exact fun _ h => profilePhi_hasDerivAt hs hsb (hnn.trans h.1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi']
  refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right hk) ?_) (aux k le_rfl).2.2
  intro x hx
  rw [hz _ ⟨lt_of_not_ge (fun h => hx.2 ⟨hx.1.1,h⟩),hx.1.2⟩,mul_zero]

end Saddle
