import Saddle.NormalizedMatrix
import Saddle.PublishedComparisons
import Saddle.OptimalSplitting
import Saddle.SpectralBridge

namespace Saddle

/-- The positive dimensions enumerated in RST, journal Theorem 4.1. -/
def rstEligible (n q p : ℕ) : Prop := 1 ≤ p ∧ p < min q (n-q)

theorem rst_four_two_eligible (p : ℕ) : rstEligible 4 2 p ↔ p=1 := by
  unfold rstEligible
  norm_num
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n : ℕ}

/-- Span of the selected vectors of a finite orthonormal eigenbasis, expressed by support. -/
def rstSpace (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin n → Prop) : Submodule ℝ H where
  carrier := {x | ∀ i, ¬ I i → e.repr x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem rst_space_is_span (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin n → Prop) :
    rstSpace e I = Submodule.span ℝ (e '' {i | I i}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [←e.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : I i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    · have hz := hx i hi
      simp [hz]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩ i hi
    have hji : j≠i := by rintro rfl; exact hi hj
    simp [OrthonormalBasis.repr_self,Ne.symm hji]

/-- μ is in RST's ascending order and p is the zero-based index of μ_(p+1).
With ties the low spectral subspace may be strictly smaller than the first p span. -/
theorem rst_low_contained (e : OrthonormalBasis (Fin n) ℝ H)
    (μ : Fin n → ℝ) (hμ : Monotone μ) (p : Fin n) :
    rstSpace e (fun i => μ i < μ p) ≤ rstSpace e (fun i => i<p) := by
  intro x hx i hi
  exact hx i (not_lt_of_ge (hμ (le_of_not_gt hi)))

theorem rst_strict_cut_equal (e : OrthonormalBasis (Fin n) ℝ H) (μ : Fin n → ℝ)
    (hμ : Monotone μ) (p : Fin n) (hstrict : ∀ i<p, μ i<μ p) :
    rstSpace e (fun i => μ i<μ p) = rstSpace e (fun i => i<p) := by
  refine le_antisymm (rst_low_contained e μ hμ p) ?_
  intro x hx i hi
  exact hx i (fun hip => hi (hstrict i hip))

/-- The whole kernel equals the span of (c,0,−a,0) and the fourth coordinate vector. -/
theorem rst_normalized_kernel (a c : ℝ) (hu : a^2+c^2=1) (x : Fin 4 → ℝ) :
    (normalizedB a c).mulVec x = 0 ↔
      ∃ y q : ℝ, x = ![c*y,0,-a*y,q] := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [normalizedB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h₀ h₁
    refine ⟨c*x 0-a*x 2,x 3,?_⟩
    funext i
    fin_cases i
    · change x 0 = c*(c*x 0-a*x 2)
      nlinarith only [congrArg (·*x 0) hu,congrArg (a*·) h₀]
    · exact h₁
    · change x 2 = -a*(c*x 0-a*x 2)
      nlinarith only [congrArg (·*x 2) hu,congrArg (c*·) h₀]
    · rfl
  · rintro ⟨y,q,rfl⟩
    ext i; fin_cases i <;> simp [normalizedB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; ring

/-- For the sole eligible cut in dimension four, take the true row-space projection BᵀB.
Its squared norm on each unit vector in the first coordinate span equals z. -/
theorem rst_normalized_first_cosine (a c z : ℝ) (ha : a^2=z) (hc : c^2=1-z) :
    let B := normalizedB a c
    {r : ℝ | ∃ x : Fin 4 → ℝ, x 1=0 ∧ x 2=0 ∧ x 3=0 ∧ dot x x=1 ∧
       dot ((B.transpose*B).mulVec x) ((B.transpose*B).mulVec x)=r}={z} := by
  dsimp only
  have form (x : Fin 4 → ℝ) (h₁ : x 1=0) (h₂ : x 2=0) (_h₃ : x 3=0) :
      dot (((normalizedB a c).transpose*normalizedB a c).mulVec x)
        (((normalizedB a c).transpose*normalizedB a c).mulVec x)
      = (a^2+c^2)*a^2*x 0^2 := by
    simp [normalizedB,Matrix.mul_apply,Matrix.mulVec,dot,dotProduct,
      Fin.sum_univ_succ,h₁,h₂]; ring
  ext r
  constructor
  · rintro ⟨x,h₁,h₂,h₃,hn,rfl⟩
    have unit : x 0^2=1 := by simpa [dot,Fin.sum_univ_succ,h₁,h₂,h₃,pow_two] using hn
    change _=z
    rw [form x h₁ h₂ h₃,unit,ha,hc]; ring
  · rintro (rfl : r=z)
    refine ⟨![1,0,0,0],rfl,rfl,rfl,?_,?_⟩
    · norm_num [dot,Fin.sum_univ_succ]
    · rw [form _ rfl rfl rfl,ha,hc]; norm_num

/-- Link both actual matrix angular extrema and the printed RST candidate for the sole cut. -/
theorem rst_normalized_example (a c : ℝ) (ha : a^2=1/2) (hc : c^2=1/2) :
    (∀ p : ℕ, rstEligible 4 2 p ↔ p=1) ∧
    (normalizedB a c)*(normalizedB a c).transpose=1 ∧
    IsLeast {w : ℝ | ∃ x : Fin 4 → ℝ, (normalizedB a c).mulVec x=0 ∧
      dot x x=1 ∧ x 1^2+x 2^2+x 3^2=w} (1/2) ∧
    min (1/2 : ℝ) ((1/4+(4/5)*a^2*1)/(1+(4/5)*a^2))=13/28 ∧
    (1/4:ℝ)+(4/5)*(1/2)*(1-1/4)=11/20 ∧ (13/28:ℝ)<11/20 := by
  have hc' : c^2=1-(1/2 : ℝ) := by linarith
  refine ⟨rst_four_two_eligible,normalized_rows a c (1/2) ha hc',
    normalized_high_angle a c (1/2) ha hc',?_⟩
  rw [ha]
  exact normalized_example_values

theorem rst_support_orthogonal (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin n → Prop) :
    (rstSpace e I)ᗮ = rstSpace e (fun i => ¬I i) := by
  classical
  ext x
  constructor
  · intro hx i hi
    have hI : I i := not_not.mp hi
    have hem : e i ∈ rstSpace e I := by
      rw [rst_space_is_span]; exact Submodule.subset_span ⟨i,hI,rfl⟩
    rw [e.repr_apply_apply]; exact hx _ hem
  · intro hx y hy
    rw [←e.sum_inner_mul_inner y x]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : I i
    · have h := hx i (not_not.mpr hi)
      rw [e.repr_apply_apply] at h
      simp [h]
    · have h := hy i hi
      rw [e.repr_apply_apply] at h
      rw [←real_inner_comm y (e i),h,zero_mul]

/-- The least cosine for the first p vectors is dominated by the cutoff gap.
The cut is inclusive at μ_p and times are interpreted in zero-based indices. -/
theorem rst_cosine_le_threshold [FiniteDimensional ℝ H] (e : OrthonormalBasis (Fin n) ℝ H)
    (μ : Fin n → ℝ) (hμ : Monotone μ) (p : Fin n) (N : Submodule ℝ H)
    (x₀ : N) (hx : ‖x₀‖=1) (y₀ : rstSpace e (fun i => i<p)) (hy : ‖y₀‖=1) :
    projectionGap (rstSpace e (fun i => i<p)) Nᗮ ≤
      projectionGap N (rstSpace e (fun i => ¬μ i<μ p)) := by
  let U := rstSpace e (fun i => i<p)
  let L := rstSpace e (fun i => μ i<μ p)
  have low : L≤U := rst_low_contained e μ hμ p
  have eq := complementary_gap_identity N U x₀ hx y₀ hy
  have a := (gap_properties U Nᗮ y₀ hy).1
  have b := (gap_properties N Uᗮ x₀ hx).1
  have same : projectionGap U Nᗮ = projectionGap N Uᗮ := by nlinarith
  change projectionGap U Nᗮ ≤ _
  rw [same,←rst_support_orthogonal]
  exact gap_mono N Lᗮ Uᗮ (Submodule.orthogonal_le low) x₀ hx

/-- Both entries of the published minimum and the t=m case. -/
theorem rst_candidate_bound {m t c j : ℝ} (hm : 0<m) (hmt : m≤t) (ht : t≤1)
    (hc : 0≤c) (hcj : c≤j) (hj1 : j≤1) :
    min (t/2) ((m+(4/5)*c^2*t)/(1+(4/5)*c^2)) ≤
      (if m<t then edge 1 m t 1 j else m) := by
  split_ifs with hl
  · exact (min_le_right _ _).trans ((rst_fraction_le hmt hc hcj).trans
      (SaddleReview.normalized_lower hm hl ht (hc.trans hcj) hj1))
  · have he : t=m := le_antisymm (le_of_not_gt hl) hmt
    rw [he]
    exact (min_le_left _ _).trans (by linarith)

/-- Domination after both candidate lists are maximized over the same eligible index set. -/
theorem rst_maximum_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (t c j : ι → ℝ) {m : ℝ} (hm : 0<m)
    (hv : ∀ p∈s, m≤t p ∧ t p≤1 ∧ 0≤c p ∧ c p≤j p ∧ j p≤1) :
    s.sup' hs (fun p => min (t p/2) ((m+(4/5)*(c p)^2*t p)/(1+(4/5)*(c p)^2))) ≤
      s.sup' hs (fun p => if m<t p then edge 1 m (t p) 1 (j p) else m) := by
  apply Finset.sup'_le
  intro p hp
  obtain ⟨a,b,d,f,g⟩ := hv p hp
  exact (rst_candidate_bound hm a b d f g).trans (Finset.le_sup' (fun i => if m<t i then edge 1 m (t i) 1 (j i) else m) hp)

/-- The RST row normalization gives the exact intrinsic gap of the constraint. -/
theorem rst_constraint_gap_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace H] [CompleteSpace V] (B : H →L[ℝ] V)
    (hrows : ∀ y, B (B.adjoint y)=y)
    (v : H) (hv : v∈B.kerᗮ) (hn : ‖v‖=1) :
    sInf {r : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=r}=1 := by
  have iso (x : H) (hx : x∈B.kerᗮ) : ‖B x‖=‖x‖ := by
    have mem : x-B.adjoint (B x)∈B.ker := by
      change B (x-B.adjoint (B x))=0
      rw [map_sub,hrows,sub_self]
    have ort := hx _ mem
    rw [inner_sub_left,B.adjoint_inner_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at ort
    nlinarith [norm_nonneg (B x),norm_nonneg x]
  have hset : {r : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=r}={1} := by
    ext r
    constructor
    · rintro ⟨x,hx,h1,rfl⟩
      change ‖B x‖=1
      rw [iso x hx,h1]
    · rintro (rfl : r=1)
      exact ⟨v,hv,hn,(iso v hv).trans hn⟩
  rw [hset,csInf_singleton]

/-- The leading range is the full space for a positive definite finite matrix. -/
theorem rst_positive_support_angle [FiniteDimensional ℝ H] (A : H →L[ℝ] H)
    (hinj : Function.Injective A) (N : Submodule ℝ H) (x₀ : N) (hx : ‖x₀‖=1) :
    projectionGap N A.kerᗮ=1 := by
  have hk : A.ker=⊥ := LinearMap.ker_eq_bot.mpr hinj
  have all_support : A.kerᗮ = ⊤ := by rw [hk,Submodule.bot_orthogonal_eq_top]
  have proj (x : H) : A.kerᗮ.starProjection x = x := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [all_support]; trivial
  unfold projectionGap
  have hset : {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖A.kerᗮ.starProjection (x:H)‖=v}={1} := by
    ext v
    simp only [proj,
      Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨x,h,rfl⟩; exact h
    · rintro rfl; exact ⟨x₀,hx,hx⟩
  rw [hset,csInf_singleton]

/-- The published expression for an index in actual eigenbasis coordinates is below
the two-angle endpoint, also when the threshold splits a multiple eigenvalue. -/
theorem rst_matrix_index_bound [FiniteDimensional ℝ H] (e : OrthonormalBasis (Fin n) ℝ H)
    (μ : Fin n → ℝ) (hμ : Monotone μ) (p : Fin n) (N : Submodule ℝ H)
    (x₀ : N) (hx : ‖x₀‖=1) (y₀ : rstSpace e (fun i => i<p)) (hy : ‖y₀‖=1)
    {m : ℝ} (hm : 0<m) (hmt : m≤μ p) (ht : μ p≤1) :
    let c := projectionGap (rstSpace e (fun i => i<p)) Nᗮ
    let j := projectionGap N (rstSpace e (fun i => ¬μ i<μ p))
    min (μ p/2) ((m+(4/5)*c^2*μ p)/(1+(4/5)*c^2)) ≤
      (if m<μ p then edge 1 m (μ p) 1 j else m) := by
  apply rst_candidate_bound hm hmt ht (gap_properties _ _ y₀ hy).1
    (rst_cosine_le_threshold e μ hμ p N x₀ hx y₀ hy) (gap_properties _ _ x₀ hx).2.1

/-- Mathlib sorts the eigenvalues descending. Reversing its actual eigenbasis gives
the ascending RST convention and exactly the canonical inclusive threshold space. -/
theorem rst_actual_eigenbasis_cut [FiniteDimensional ℝ H] (A : H →L[ℝ] H)
    (hA : A.IsPositive) (t : ℝ) :
    let e := hA.isSymmetric.eigenvectorBasis rfl
    let eigenvals := hA.isSymmetric.eigenvalues rfl
    let μ := fun i => eigenvals (Fin.rev i)
    Monotone μ ∧ finiteThresholdSpace A hA t =
      rstSpace (e.reindex Fin.revPerm) (fun i => ¬μ i<t) := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let eigenvals := hA.isSymmetric.eigenvalues rfl
  constructor
  · intro i j hij
    exact hA.isSymmetric.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)
  · ext x
    constructor
    · intro hx i hi
      have ht : eigenvals (Fin.rev i)<t := not_not.mp hi
      change (e.reindex Fin.revPerm).repr x i=0
      rw [OrthonormalBasis.repr_reindex]
      exact hx (Fin.rev i) ht
    · intro hx i hi
      have hu : ¬¬eigenvals (Fin.rev (Fin.rev i))<t := by simpa only [Fin.rev_rev,not_not] using hi
      have h := hx (Fin.rev i) hu
      change (e.reindex Fin.revPerm).repr x (Fin.rev i)=0 at h
      rw [OrthonormalBasis.repr_reindex] at h
      simpa [Fin.revPerm_symm,Fin.revPerm_apply] using h

end Saddle
