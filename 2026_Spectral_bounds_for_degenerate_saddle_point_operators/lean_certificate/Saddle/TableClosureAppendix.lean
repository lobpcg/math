import Saddle.SupRSTEquality

/-! Maximizing over the actual eigenbasis data in Appendix A. -/
namespace Saddle

/-- The RST maximum comparison for the measured cosines and threshold
    projections, allowing ties in the increasing eigenvalue list. The
    strictness test concerns any maximizing index of the earlier minimum. -/
theorem rst_eigenbasis_maxima {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {n q : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (μ : Fin n → ℝ) (hμ : Monotone μ)
    (N : Submodule ℝ H) (x : N) (hx : ‖x‖ = 1)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hel : ∀ i ∈ S, rstEligible n q i.val)
    {m : ℝ} (hm : 0 < m) (hr : ∀ i, m ≤ μ i ∧ μ i ≤ 1) :
    let c := fun p => projectionGap (rstSpace e (fun i => i < p)) Nᗮ
    let j := fun p => projectionGap N (rstSpace e (fun i => ¬μ i < μ p))
    let R := fun p => min (μ p / 2) ((m+(4/5)*(c p)^2*μ p)/(1+(4/5)*(c p)^2))
    let L := fun p => if m < μ p then edge 1 m (μ p) 1 (j p) else m
    S.sup' hS R ≤ S.sup' hS L ∧
      (∀ p ∈ S, S.sup' hS R = R p → m < μ p → 0 < c p → S.sup' hS R < S.sup' hS L) := by
  intro c j R L
  have hv : ∀ p ∈ S, m ≤ μ p ∧ μ p ≤ 1 ∧ 0 ≤ c p ∧ c p ≤ j p ∧ j p ≤ 1 := by
    intro p hp
    have hpos : 0 < p.val := (hel p hp).1
    let z : Fin n := ⟨0,hpos.trans p.isLt⟩
    have hz : e z ∈ rstSpace e (fun i => i < p) := by
      rw [rst_space_is_span]
      exact Submodule.subset_span ⟨z,hpos,rfl⟩
    let y : rstSpace e (fun i => i < p) := ⟨e z,hz⟩
    have hy : ‖y‖ = 1 := e.orthonormal.1 z
    exact ⟨(hr p).1,(hr p).2,(gap_properties _ _ y hy).1,
      rst_cosine_le_threshold e μ hμ p N x hx y hy,(gap_properties _ _ x hx).2.1⟩
  exact ⟨rst_maximum_bound S hS μ c j hm hv, fun p hp hmax ht hc =>
    rst_maximum_strict S hS μ c j hm hv p hp ht hc hmax⟩

/-- The clearing step in the normalized comparison preserves inequality,
    including equality at an interior solution. -/
theorem rst_clear_iff {m t j s : ℝ} (hm : 0 < m) (hms : m ≤ s)
    (hst : s ≤ t) (hs : s < 1) :
    envelope 1 m t 1 j s ≤ 1 ↔ (s-m)*(1+s*(t-s)) ≤ j^2*(t-m) := by
  have hs0 := hm.trans_le hms
  have hd1 : 0 < 1 + s*m - s^2 := by simpa using denom_pos hs0.le hs hm.le
  have hd2 : 0 < 1 + s*t - s^2 := by simpa using denom_pos hs0.le hs (hs0.le.trans hst)
  rw [envelope_identity 1 j hs0.le hs hm.le (hs0.le.trans hst),
    SaddleReview.normalized_slope m t j s hm.le (hs0.le.trans hst) hs0.le hs]
  rw [add_le_iff_nonpos_right, ← mul_zero s, mul_le_mul_iff_right₀ hs0,
    div_le_iff₀ (mul_pos hd1 hd2), zero_mul, sub_nonpos]

end Saddle
