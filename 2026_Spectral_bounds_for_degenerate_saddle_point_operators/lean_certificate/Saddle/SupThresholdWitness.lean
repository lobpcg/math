import Saddle.SupFiniteWitness

/- Additional evidence for Theorem 4.5. All levels, intrinsic gaps and the least
   positive spectral point refer to the same pair from the paper. -/
namespace ThresholdWitness
open Saddle ContinuousLinearMap BigOperators
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Reuse the proof of the private lemma in Saddle/SpectralBridge.lean, lines 480–501.
omit [CompleteSpace H] in
/-- An actual low eigenvector is orthogonal to any invariant high subspace. -/
private theorem lowEigen_orthogonal (A : H →L[ℝ] H) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] {t a : ℝ} (ha : a < t)
    (he : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hi : ∀ z ∈ E, A z ∈ E) {u : H} (hu : A u = a • u) : u ∈ Eᗮ := by
  let y := E.starProjection u
  have hy : y ∈ E := (E.orthogonalProjectionOnto u).property
  have h₀ := E.starProjection_inner_eq_zero u y hy
  have h₁ := E.starProjection_inner_eq_zero u (A y) (hi y hy)
  change inner ℝ (u-y) y=0 at h₀
  change inner ℝ (u-y) (A y)=0 at h₁
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₀
  rw [inner_sub_left,← show inner ℝ (A u) y=inner ℝ u (A y) from hA.isSymmetric u y,
    hu,real_inner_smul_left,real_inner_comm (A y) y] at h₁
  apply E.starProjection_apply_eq_zero_iff.mp
  change y=0
  by_contra hy'
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hy')
  nlinarith only [h₁,he y hy,congrArg (a*·) (sub_eq_zero.mp h₀),
    mul_pos (sub_pos.mpr ha) hp]


theorem filterEigen (A : H →L[ℝ] H) (ha : A.IsPositive)
    {t a : ℝ} (ht : 0 < t) {u : H} (hu : A u = a • u)
    [inst : (powerThresholdSpace A t).HasOrthogonalProjection] :
    (powerThresholdSpace A t).starProjection u = if t ≤ a then u else 0 := by
  split
  next h =>
    apply Submodule.starProjection_eq_self_iff.mpr
    have hsub : (ℝ ∙ u) ≤ powerThresholdSpace A t := by
      apply powerThreshold_maximal A ha ht.le
      · intro z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_smul,hu]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
      · intro z hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_smul,hu,smul_comm c a,real_inner_smul_left,real_inner_self_eq_norm_sq]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    exact hsub (Submodule.mem_span_singleton_self _)
  next h =>
    obtain ⟨_,hform,hi⟩ := powerThreshold_spec A ha ht
    exact (powerThresholdSpace A t).starProjection_apply_eq_zero_iff.mpr
      (lowEigen_orthogonal A ha _ (lt_of_not_ge h) hform hi hu)

theorem diagonalFilter {n : ℕ} (a : Fin n → ℝ) (ha : (capDiagonal a).IsPositive)
    {t : ℝ} (ht : 0 < t) :
    (powerThresholdSpace (capDiagonal a) t).starProjection =
      capDiagonal (fun i => if t ≤ a i then 1 else 0) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext
  intro x
  rw [← e.sum_repr x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul, filterEigen _ ha ht (capDiagonal_basis a i),capDiagonal_basis]
  by_cases h : t ≤ a i <;> simp [h,e]

omit [CompleteSpace H] in
theorem lineGap (v : H) (hv : ‖v‖ = 1) (G : Submodule ℝ H) [G.HasOrthogonalProjection] :
    projectionGap (ℝ ∙ v) G = ‖G.starProjection v‖ := by
  have hl : IsLeast {q : ℝ | ∃ x : ℝ ∙ v, ‖x‖ = 1 ∧
      ‖G.starProjection (x : H)‖ = q} ‖G.starProjection v‖ := by
    refine ⟨⟨⟨v,Submodule.mem_span_singleton_self v⟩,hv,rfl⟩,?_⟩
    rintro _ ⟨⟨x,hx⟩,h1,rfl⟩
    change ‖x‖ = 1 at h1
    change ‖G.starProjection v‖ ≤ ‖G.starProjection x‖
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [norm_smul,hv,mul_one] at h1
    rw [map_smul,norm_smul,h1,one_mul]
  exact hl.csInf_eq

theorem multilevel_realization {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) :
    let A := capDiagonal (multiLevels k t)
    let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
    let B := capProjection v b
    A.IsPositive ∧ ‖A‖ = t k ∧ B.ker = ℝ ∙ v ∧ ‖v‖ = 1 ∧
      Module.finrank ℝ (ℝ ∙ v)ᗮ = k ∧ Function.Surjective B ∧
      A.ker ⊓ B.ker = ⊥ ∧ constraintBlockGap B = b ∧
      (∀ j, 1 ≤ j → j ≤ k → projectionGap B.ker (powerThresholdSpace A (t j)) = κ j) ∧
      (∃ w, w ≠ 0 ∧ block A B w = multiEdge b k t κ • w) ∧
      IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (multiEdge b k t κ) := by
  intro A v B
  obtain ⟨ha,hn,hker,hv,hd,hs,_,_,he,hmin⟩ :=
    sampled_caps_attained hb hk ht ht0 h0 hend hanti hnonneg hk1
  obtain ⟨htr,hgap,_⟩ := sampled_caps_exact_gap hb hk ht ht0 h0 hend hanti hnonneg hk1
  refine ⟨ha,hn,hker,hv,hd,hs,htr,hgap,?_,he,hmin⟩
  intro j hj hjk
  have htj : 0 < t j := by rw [← ht0]; exact ht hj
  have hkerv : B.ker = ℝ ∙ v := hker
  rw [hkerv,lineGap v hv]
  have hsq : ‖(powerThresholdSpace A (t j)).starProjection v‖ ^ 2 = κ j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,capCoordinate_inner]
    unfold A
    rw [diagonalFilter (multiLevels k t) ha htj, ← (multiDirection_facts k h0 hend hanti hnonneg).2 j hjk]
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    change (capDiagonal _ v i) * (capDiagonal _ v i) = _
    rw [capDiagonal_coord]
    simp only [multiLevels,ht.le_iff_le]
    split <;> simp [v,sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg j)).mp hsq

end
end ThresholdWitness
