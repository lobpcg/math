import Saddle.DarcyWitness
import Saddle.OriginalGeometry
import Saddle.RealPolynomialBridge
import Saddle.LoadResponse

/-! Leading gap in Section 2. Work on the original real Hilbert space and
    use the support only to transfer nonzero spectral membership. -/
namespace Saddle
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Closedness is necessary for even a bounded inner generalized inverse.
    On the constraint side H and V need not agree. -/
theorem closed_of_inner_inverse {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : H →L[ℝ] V) (G : V →L[ℝ] H) (h : A ∘L G ∘L A = A) :
    IsClosed (A.range : Set V) := by
  have hr : A.range = ((A ∘L G) - 1).ker := by
    ext v
    change (∃ x, A x = v) ↔ A (G v) - v = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg (fun T : H →L[ℝ] V => T x) h
    · intro hv
      exact ⟨G v,hv⟩
  rw [hr]
  exact isClosed_ker _

/-- For a bounded positive nonzero leading block with closed range, the
    Rayleigh infimum is an actual spectral point. This proof uses no
    eigenvector or compactness assumption. It also equals the lower gain. -/
theorem leading_gap_spectral_gain (A : H →L[ℝ] H) (hA : A.IsPositive)
    (hne : A ≠ 0) (hcl : IsClosed (A.range : Set H)) :
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ A} (leadingBlockGap A) ∧
      leadingBlockGap A = constraintBlockGap A := by
  let m := leadingBlockGap A
  have hm : 0 < m := (leading_gap_pos_iff_closed A hA hne).mpr hcl
  let D := A.kerᗮ
  let T := loadCompression A D
  have hT := load_compression_positive A hA D
  have act (x : D) : (T x : H) = A x := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact (leading_range_eq_support A hA hm).le (show A (x:H) ∈ A.range from ⟨x,rfl⟩)
  have hz (x : H) (hx : x ∈ Dᗮ) : A x = 0 := by
    change x ∈ A.kerᗮᗮ at hx
    rwa [Submodule.orthogonal_orthogonal] at hx
  have cut (x : D) : m*‖x‖^2 ≤ inner ℝ (T x) x :=
    (leadingBlockGap_bound A hA _ x.property).trans_eq (load_compression_form A D x x).symm
  obtain ⟨u,hu,hu1⟩ := support_unit A hA.isSymmetric hne
  let S := T - algebraMap ℝ (D →L[ℝ] D) m
  have form (x : D) : inner ℝ (S x) x = inner ℝ (T x) x - m * ‖x‖^2 := by
    change inner ℝ (T x - m • x) x = _
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hp : S.IsPositive := by
    apply S.isPositive_iff.mpr
    refine ⟨?_,fun x => by rw [form]; exact sub_nonneg.mpr (cut x)⟩
    intro x y
    change inner ℝ (T x - m • x) y = inner ℝ x (T y - m • y)
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    exact congrArg (fun r : ℝ => r - m * inner ℝ x y) (hT.isSymmetric x y)
  have hsing : ¬IsUnit S := by
    intro hi
    obtain ⟨δ,hδ,hd⟩ := (positive_bijective_iff_coercive S hp).mp (isUnit_iff_bijective.mp hi)
    have hcontra : δ + m ≤ leadingBlockGap A := by
      apply le_csInf (show {r : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖=1 ∧ inner ℝ (A x) x=r}.Nonempty
        from ⟨_,u,hu,hu1,rfl⟩)
      rintro _ ⟨x,hx,hx1,rfl⟩
      let y : D := ⟨x,hx⟩
      have h := hd y
      rw [form,show ‖y‖ = 1 from hx1,one_pow,mul_one,mul_one] at h
      exact (le_sub_iff_add_le.mp h).trans_eq (load_compression_form A D y y)
    exact (lt_add_of_pos_left m hδ).not_ge hcontra
  refine ⟨⟨⟨hm,?_⟩,?_⟩,le_antisymm ?_ ?_⟩
  · apply (nonzero_spectrum_restriction D A T act hz hm.ne').mpr
    by_contra h
    exact hsing (by simpa only [S,neg_sub] using (spectrum.notMem_iff.mp h).neg)
  · rintro s ⟨hs,he⟩
    by_contra! h
    have hi : IsUnit (T - algebraMap ℝ (D →L[ℝ] D) s) := by
      apply isUnit_iff_bijective.mpr
      apply coercive_bijective _ (sub_pos.mpr h)
      intro x
      change (m-s)*‖x‖^2 ≤ inner ℝ (T x - s • x) x
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sub_mul]
      exact sub_le_sub (cut x) le_rfl
    refine (spectrum.notMem_iff.mpr ?_) ((nonzero_spectrum_restriction D A T act hz hs.ne').mp he)
    simpa only [neg_sub] using hi.neg
  · apply le_csInf (show {r : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖=1 ∧ ‖A x‖=r}.Nonempty
      from ⟨_,u,hu,hu1,rfl⟩)
    rintro _ ⟨x,hx,hx1,rfl⟩
    have hb := leadingBlockGap_bound A hA x hx
    have h := real_inner_le_norm (A x) x
    simpa only [hx1,one_pow,mul_one] using hb.trans h
  · by_contra! h
    apply hsing
    refine isUnit_of_selfAdj_bounded_below (fun x y => hp.isSymmetric x y)
      (sub_pos.mpr h) ?_
    intro x
    have hb : constraintBlockGap A * ‖x‖ ≤ ‖T x‖ := by
      change constraintBlockGap A * ‖(x : H)‖ ≤ ‖(T x:H)‖
      rw [act]
      exact constraintBlockGap_bound A _ x.property
    change (constraintBlockGap A - m)*‖x‖ ≤ ‖T x - m • x‖
    rw [sub_mul,← show ‖m • x‖ = m * ‖x‖ by rw [norm_smul,Real.norm_of_nonneg hm.le]]
    exact (sub_le_sub hb le_rfl).trans (norm_sub_norm_le _ _)

/-- Both identifications for the positive leading block and the optimal
    coercivity constant hold simultaneously for the original operator. -/
theorem leading_gap_identifications (A : H →L[ℝ] H) (hA : A.IsPositive)
    (hne : A ≠ 0) :
    (IsClosed (A.range : Set H) ↔
      ∃ G : H →L[ℝ] H, A ∘L G ∘L A = A ∧ G ∘L A ∘L G = G ∧
        (A ∘L G).IsSymmetric ∧ (G ∘L A).IsSymmetric) ∧
    (IsClosed (A.range : Set H) →
      0 < leadingBlockGap A ∧
      IsLeast {s : ℝ | 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (complexifiedOperator A)} (leadingBlockGap A) ∧
      IsLeast {r : ℝ | 0 < r ∧ ∀ x ∈ A.range, ‖x‖^2 ≤ r*inner ℝ (A x) x} (leadingBlockGap A)⁻¹ ∧
      ∃ G : H →L[ℝ] H, A ∘L G ∘L A = A ∧ G ∘L A ∘L G = G ∧
        (A ∘L G).IsSymmetric ∧ (G ∘L A).IsSymmetric ∧ leadingBlockGap A = ‖G‖⁻¹) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hc
    obtain ⟨G,h1,h2,h3,h4,_⟩ := constraint_penrose_gap A ((constraint_gap_pos_iff_closed A hne).mpr hc)
    exact ⟨G,h1,h2,h3,h4⟩
  · rintro ⟨G,h1,_⟩
    exact closed_of_inner_inverse A G h1
  intro hc
  have hm := (leading_gap_pos_iff_closed A hA hne).mpr hc
  obtain ⟨hs,hg⟩ := leading_gap_spectral_gain A hA hne hc
  refine ⟨hm,?_,best_rho_on_leading_range A hA hne hm,?_⟩
  · exact ⟨⟨hm,(complexified_real_shift A _).mpr hs.1.2⟩,
      fun s h => hs.2 ⟨h.1,(complexified_real_shift A _).mp h.2⟩⟩
  · rw [hg]
    exact constraint_penrose_gap A (hm.trans_eq hg)

end Saddle
