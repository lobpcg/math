import Saddle.MultiThreshold
import Saddle.HilbertCap
import Saddle.ProductInverse
import Saddle.Edge

/-!
# Exact extremizers for finitely many cap samples

The diagonal operator and the orthogonal projection below act in actual
Euclidean Hilbert spaces.  We relate their spectrum to the coordinate
equations in `Saddle.MultiThreshold` and compute actual cap coercivities on
the very same kernel. A zero weight does not remove a coordinate.
-/

namespace Saddle
open ContinuousLinearMap BigOperators

section FinitePair
variable {n : ℕ}

/-- A diagonal operator in the physical Euclidean coordinates. -/
noncomputable def capDiagonal (a : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  diagonalMap (EuclideanSpace.basisFun (Fin n) ℝ) a

/-- The multiplier space is exactly the perpendicular of the kernel line. -/
noncomputable def capProjection (v : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (ℝ ∙ v)ᗮ :=
  b • (ℝ ∙ v)ᗮ.orthogonalProjectionOnto

theorem capDiagonal_coord (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : capDiagonal a x i = a i * x i := by
  simpa only [EuclideanSpace.basisFun_repr, capDiagonal] using
    diagonal_map_repr (EuclideanSpace.basisFun (Fin n) ℝ) a x i

theorem capDiagonal_positive {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (capDiagonal a).IsPositive := by
  apply ((capDiagonal a).isPositive_iff).mpr
  constructor
  · intro x y
    change inner ℝ (capDiagonal a x) y = inner ℝ x (capDiagonal a y)
    rw [real_inner_comm (capDiagonal a y) x, capDiagonal, diagonal_map_form, diagonal_map_form]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x
    rw [capDiagonal, diagonal_map_form]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (mul_self_nonneg _)

theorem capDiagonal_basis (a : Fin n → ℝ) (i : Fin n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    capDiagonal a (e i) = a i • e i := by
  intro e
  apply e.repr.injective
  ext j
  rw [capDiagonal, diagonal_map_repr, map_smul, PiLp.smul_apply]
  by_cases h : i = j
  · subst j; rfl
  · simp [e, h]

theorem capDiagonal_norm {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : Fin n) (hi : ∀ j, a j ≤ a i) :
    ‖capDiagonal a‖ = a i := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply le_antisymm
  · exact diagonal_map_norm e a (ha i) (by intro j; rw [abs_of_nonneg (ha j)]; exact hi j)
  · have bound := (capDiagonal a).le_opNorm (e i)
    have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
    have hD : capDiagonal a (e i) = a i • e i := capDiagonal_basis a i
    rwa [hD,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i),h1,mul_one,mul_one] at bound

/-- Functional calculus on any eigenvector, without choosing the library's eigenbasis. -/
theorem cap_on_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (A : H →L[ℝ] H) (hA : A.IsPositive) (x : H)
    {l t : ℝ} (he : A x = l • x) (ht : 0 < t) :
    hilbertCap A hA t x = min l t • x := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let c := hA.isSymmetric.eigenvalues rfl
  rw [hilbert_cap_eq_finite A hA ht]
  apply e.repr.injective
  ext i
  have eq : e.repr (A x) i = c i * e.repr x i :=
    hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul] at eq
  change e.repr (diagonalMap e (fun j => min (c j) t) x) i = _
  rw [diagonal_map_repr,map_smul,PiLp.smul_apply,smul_eq_mul]
  by_cases h : e.repr x i = 0
  · simp [h]
  · rw [mul_right_cancel₀ h eq]

theorem capDiagonal_capped (a : Fin n → ℝ) (hA : (capDiagonal a).IsPositive)
    {t : ℝ} (ht : 0 < t) :
    hilbertCap (capDiagonal a) hA t = capDiagonal (fun i => min (a i) t) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext
  intro x
  rw [← e.sum_repr x]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,cap_on_eigenvector _ hA _ (capDiagonal_basis a i) ht,
    capDiagonal_basis]

theorem capProjection_facts (v : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : 0 < b) :
    (capProjection v b).ker = ℝ ∙ v ∧ Function.Surjective (capProjection v b) ∧
    ∀ z ∈ (capProjection v b).kerᗮ, ‖capProjection v b z‖ = b * ‖z‖ := by
  let S := ℝ ∙ v
  have hker : (capProjection v b).ker = S := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, capProjection, smul_apply,
      smul_eq_zero, hb.ne', false_or]
    change Sᗮ.orthogonalProjectionOnto x = 0 ↔ x ∈ S
    change x ∈ Sᗮ.orthogonalProjectionOnto.ker ↔ x ∈ S
    rw [Submodule.ker_orthogonalProjectionOnto, Submodule.orthogonal_orthogonal]
  refine ⟨hker, ?_, ?_⟩
  · intro y
    refine ⟨b⁻¹ • (y : EuclideanSpace ℝ (Fin n)), ?_⟩
    apply Subtype.ext
    change b • Sᗮ.starProjection (b⁻¹ • (y : EuclideanSpace ℝ (Fin n))) = _
    rw [map_smul, smul_inv_smul₀ hb.ne', Submodule.starProjection_mem_subspace_eq_self]
  · intro z hz
    rw [hker] at hz
    change ‖b • Sᗮ.orthogonalProjectionOnto z‖ = b * ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    congr 1
    change ‖Sᗮ.starProjection z‖ = ‖z‖
    rw [Sᗮ.starProjection_eq_self_iff.mpr hz]

theorem capProjection_adjoint (v : EuclideanSpace ℝ (Fin n)) (b : ℝ) (y : (ℝ ∙ v)ᗮ) :
    (capProjection v b).adjoint y = b • (y : EuclideanSpace ℝ (Fin n)) := by
  rw [capProjection, map_smulₛₗ, Submodule.adjoint_orthogonalProjectionOnto]
  simp

theorem capCoordinate_inner (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = dot x.ofLp y.ofLp := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp [dot, RCLike.inner_apply]

theorem capProjection_coord {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (capProjection v b x).val i = b * (x i - v i * dot v.ofLp x.ofLp) := by
  change (b • (ℝ ∙ v)ᗮ.starProjection x) i = _
  rw [Submodule.starProjection_orthogonal, sub_apply, id_apply,
    Submodule.starProjection_unit_singleton ℝ hv, capCoordinate_inner]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem capPlane_eigen_iff (a : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = 1) {b s : ℝ} (hs : 0 < s) :
    planeEigen a v.ofLp b s ↔
      ∃ w, w ≠ 0 ∧ block (capDiagonal a) (capProjection v b) w = s • w := by
  constructor
  · rintro ⟨x,y,hx,hy,hf,hg⟩
    let X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    let Y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hYo : Y ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,capCoordinate_inner]
      exact hy
    refine ⟨(X,⟨Y,hYo⟩), ?_, ?_⟩
    · intro hz
      exact hx (congrArg (WithLp.ofLp ∘ Prod.fst) hz)
    · apply Prod.ext
      · change capDiagonal a X + (capProjection v b).adjoint ⟨Y,hYo⟩ = s • X
        rw [capProjection_adjoint]
        ext i
        rw [PiLp.add_apply,capDiagonal_coord,PiLp.smul_apply,PiLp.smul_apply]
        exact hf i
      · change capProjection v b X = s • (⟨Y,hYo⟩ : (ℝ ∙ v)ᗮ)
        apply Subtype.ext
        ext i
        rw [capProjection_coord hv]
        exact hg i
  · rintro ⟨⟨x,y⟩,hw,heig⟩
    obtain ⟨hf,hg⟩ : capDiagonal a x + (capProjection v b).adjoint y = s • x ∧
        capProjection v b x = s • y := Prod.mk.inj heig
    rw [capProjection_adjoint] at hf
    refine ⟨x.ofLp,y.val.ofLp,?_,?_,?_,?_⟩
    · intro hx
      have hx0 : x = 0 := WithLp.ofLp_injective 2 hx
      have hy0 : y = 0 := by
        rw [hx0,map_zero] at hg
        exact (smul_eq_zero.mp hg.symm).resolve_left hs.ne'
      exact hw (by subst x; subst y; rfl)
    · rw [← capCoordinate_inner]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    · intro i
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hf
      simp only [PiLp.add_apply,capDiagonal_coord,PiLp.smul_apply,smul_eq_mul] at h
      exact h
    · intro i
      have h := congrArg (fun z : (ℝ ∙ v)ᗮ => z.val i) hg
      change (capProjection v b x).val i = _ at h
      rw [capProjection_coord hv] at h
      exact h

theorem cap_finite_spectrum_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E) (s : ℝ) :
    s ∈ spectrum ℝ T ↔ ∃ w, w ≠ 0 ∧ T w = s • w := by
  let S := algebraMap ℝ (E →L[ℝ] E) s - T
  have eq (w : E) : S w = 0 ↔ T w = s • w := by
    change s • w - T w = 0 ↔ _
    rw [sub_eq_zero,eq_comm]
  rw [spectrum.mem_iff, isUnit_iff_bijective]
  change ¬ Function.Bijective S ↔ _
  constructor
  · intro hn
    by_contra h
    have hinj : Function.Injective S := by
      intro w z heq
      apply sub_eq_zero.mp
      by_contra hnz
      exact h ⟨w-z,hnz,(eq _).mp (by rw [map_sub,heq,sub_self])⟩
    exact hn ⟨hinj,(LinearMap.injective_iff_surjective (f := S.toLinearMap)).mp hinj⟩
  · rintro ⟨w,hne,hw⟩ hbij
    exact hne (hbij.1 (((eq w).mpr hw).trans (map_zero S).symm))

theorem cap_rayleigh_line (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    rayleighLower T (ℝ ∙ v) = inner ℝ (T v) v := by
  let w : ℝ ∙ v := ⟨v,Submodule.mem_span_singleton_self v⟩
  have hw : ‖w‖ = 1 := hv
  have glb := rayleigh_lower_glb T _ w hw
  apply le_antisymm (glb.1 ⟨w,hw,rfl⟩)
  apply glb.2
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp x.property
  have hc1 : ‖c • v‖ = 1 := hc.symm ▸ (show ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 from hx)
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs] at hc1
  have hcsq : c ^ 2 = 1 := by rw [← sq_abs, hc1, one_pow]
  rw [←hc,map_smul,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,hcsq,one_mul]

end FinitePair

/-- Energy of the capped diagonal in the actual unit kernel direction.
Consecutive differences use the exact tail sums of the atomic weights. -/
theorem cap_kernel_energy {k : ℕ} {t κ : ℕ → ℝ}
    (ht : Monotone t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (j : ℕ) (hj : j ≤ k) :
    (∑ i : Fin (k + 1), min (t i.val) (t j) * (multiDirection k κ i)^2) =
      ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1) - t i) := by
  have htpos (i : ℕ) : 0 ≤ t i := ht0 ▸ ht (Nat.zero_le i)
  induction j with
  | zero =>
    rw [ht0, Finset.range_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro i _
    rw [min_eq_right (htpos i.val), zero_mul]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), ← sub_eq_iff_eq_add']
    rw [← Finset.sum_sub_distrib, ← (multiDirection_facts k h0 hend hanti hnonneg).2 (j+1) hj,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : j + 1 ≤ i.val
    · rw [ite_eq_left h, min_eq_right (ht h), min_eq_right (ht (by omega : j ≤ i.val))]
      ring
    · rw [ite_eq_right h, min_eq_left (ht (by omega : i.val ≤ j+1)),
        min_eq_left (ht (by omega : i.val ≤ j)), sub_self, zero_mul]

/-- Sharpness over actual finite-dimensional saddle operators, with exactly
`k+1` primal variables and `k` multiplier variables. The same pair realizes all
cap constraints, the leading norm, the exact constraint gap and the edge
eigenvalue, including the branch where the edge is `b`. -/
theorem sampled_caps_attained {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) :
    let A := capDiagonal (multiLevels k t)
    let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
    let B := capProjection v b
    ∃ hA : A.IsPositive, ‖A‖ = t k ∧ B.ker = ℝ ∙ v ∧ ‖v‖ = 1 ∧
      Module.finrank ℝ (ℝ ∙ v)ᗮ = k ∧ Function.Surjective B ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
      (∀ j, 1 ≤ j → j ≤ k → rayleighLower (hilbertCap A hA (t j)) B.ker =
        ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1) - t i)) ∧
      (∃ w, w ≠ 0 ∧ block A B w = multiEdge b k t κ • w) ∧
      IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (multiEdge b k t κ) := by
  intro A v B
  have hpos (j : ℕ) (hj : 1 ≤ j) : 0 < t j := by
    rw [← ht0]; exact ht (by omega)
  have ht1 := hpos 1 le_rfl
  have hdiag (i : Fin (k + 1)) : 0 ≤ multiLevels k t i := by
    rw [← ht0]; exact ht.monotone (Nat.zero_le _)
  have hA : A.IsPositive := capDiagonal_positive hdiag
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,capCoordinate_inner]
      exact (multiDirection_facts k h0 hend hanti hnonneg).1
    nlinarith [norm_nonneg v]
  obtain ⟨hker, hsurj, hgap⟩ := capProjection_facts v hb
  have least := multi_threshold_attained hb hk ht.monotone ht0 ht1 h0 hend hanti hnonneg hk1
  have heig : ∃ w, w ≠ 0 ∧ block A B w = multiEdge b k t κ • w :=
    (capPlane_eigen_iff _ v hv least.1.1).mp least.1.2
  refine ⟨hA,?_,hker,hv,?_,hsurj,hgap,?_,heig,⟨least.1.1,?_⟩,?_⟩
  · exact capDiagonal_norm hdiag (Fin.last k)
      (fun i => ht.monotone (Nat.le_of_lt_succ i.isLt))
  · have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    have hd := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0, finrank_euclideanSpace, Fintype.card_fin] at hd
    omega
  · intro j hj hjk
    have hker' : B.ker = ℝ ∙ v := hker
    rw [hker', cap_rayleigh_line v hv, capDiagonal_capped _ hA (hpos j hj)]
    rw [capDiagonal, diagonal_map_form]
    simp only [EuclideanSpace.basisFun_repr,←sq]
    exact cap_kernel_energy ht.monotone ht0 h0 hend hanti hnonneg j hjk
  · exact (cap_finite_spectrum_iff _ _).mpr heig
  · intro s hs
    obtain ⟨hspos, hsmem⟩ := hs
    apply least.2
    refine ⟨hspos,?_⟩
    exact (capPlane_eigen_iff _ v hv hspos).mpr ((cap_finite_spectrum_iff _ _).mp hsmem)

/-- Any positive spectral value is at least the cubic of a measured cap. -/
theorem measured_cubic_le_spectrum {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : B.ker) (hv : ‖v‖ = 1) {b t s : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hc : 0 < rayleighLower (hilbertCap A hA t) B.ker)
    (hs : 0 < s) (hmem : s ∈ spectrum ℝ (block A B)) :
    root b t (rayleighLower (hilbertCap A hA t) B.ker) ≤ s := by
  have hbt := (hilbertCuts A hA).bounds hA ht
  have hct : rayleighLower (hilbertCap A hA t) B.ker ≤ t := by
    have h := (hbt.2 (v : H)).2
    rw [show ‖(v : H)‖ = 1 from hv,one_pow,mul_one] at h
    exact ((rayleigh_lower_glb _ B.ker v hv).1 ⟨v,hv,rfl⟩).trans h
  by_contra! hsr
  refine positive_exclusion A (hilbertCap A hA t) B hb hc hct hs hsr hbt.1
    (fun x => (hbt.2 x).1) ?_ ?_ hB hmem
  · intro x; rw [real_inner_self_eq_norm_sq]; exact (hbt.2 x).2
  · intro x hx; rw [real_inner_self_eq_norm_sq]
    exact rayleigh_lower_bound _ B.ker v hv ⟨x,hx⟩

theorem cap_prefix_pos {t κ : ℕ → ℝ} (ht : StrictMono t)
    (hk1 : 0 < κ 1) {j : ℕ} (hj : 1 ≤ j) :
    0 < ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1) - t i) := by
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ht.monotone (Nat.le_succ _)))
  · refine ⟨0,Finset.mem_range.mpr hj,?_⟩
    exact mul_pos (sq_pos_of_pos hk1) (sub_pos.mpr (ht (Nat.zero_lt_succ _)))

/-- Joint use of the samples dominates every one of the sampled cubics.
The proof tests the individual cubic on the common attaining pair. -/
theorem sampled_caps_dominate_cubics {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    root b (t j) (∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1) - t i)) ≤
      multiEdge b k t κ := by
  let A := capDiagonal (multiLevels k t)
  let v : EuclideanSpace ℝ (Fin (k+1)) := WithLp.toLp 2 (multiDirection k κ)
  let B := capProjection v b
  obtain ⟨hA,_,hker,hv,_,_,hgap,hcaps,_,hleast⟩ :=
    sampled_caps_attained hb hk ht ht0 h0 hend hanti hnonneg hk1
  have hvB : v ∈ B.ker := by rw [show B.ker = ℝ ∙ v from hker]; exact Submodule.mem_span_singleton_self v
  have htj : 0 < t j := by rw [←ht0]; exact ht hj
  rw [←hcaps j hj hjk]
  apply measured_cubic_le_spectrum A B hA ⟨v,hvB⟩ hv hb htj
    (fun z hz => (hgap z hz).ge) _ hleast.1.1 hleast.1.2
  rw [hcaps j hj hjk]
  exact cap_prefix_pos ht hk1 hj

/-- The common primal kernel is zero. The actual infimum defining the
constraint gap is attained by a unit vector of the perpendicular kernel. -/
theorem sampled_caps_exact_gap {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) :
    let A := capDiagonal (multiLevels k t)
    let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
    let B := capProjection v b
    A.ker ⊓ B.ker = ⊥ ∧ constraintBlockGap B = b ∧
      ∃ z ∈ B.kerᗮ, ‖z‖ = 1 ∧ ‖B z‖ = b := by
  intro A v B
  obtain ⟨hA,_,hker,hv,hd,_,hgap,hcaps,_,_⟩ :=
    sampled_caps_attained hb hk ht ht0 h0 hend hanti hnonneg hk1
  have hker' : B.ker = ℝ ∙ v := hker
  have hvB : v ∈ B.ker := by rw [hker']; exact Submodule.mem_span_singleton_self v
  have hdim : 0 < Module.finrank ℝ B.kerᗮ := by rw [hker',hd]; exact hk
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  let u := ‖z‖⁻¹ • z
  have hzu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hBu : ‖B u‖ = b := by rw [hgap _ u.property,show ‖(u : EuclideanSpace ℝ (Fin (k+1)))‖ = 1 from hzu,mul_one]
  refine ⟨?_,?_,u,u.property,hzu,hBu⟩
  · have ht1 : 0 < t 1 := by rw [←ht0]; exact ht (by decide)
    have hc : 0 < rayleighLower (hilbertCap A hA (t 1)) B.ker := by
      rw [hcaps 1 le_rfl hk]
      exact cap_prefix_pos ht hk1 le_rfl
    apply eq_bot_iff.mpr
    intro x hx
    have hzero : A x = 0 := hx.1
    have hbound := rayleigh_lower_bound (hilbertCap A hA (t 1)) B.ker ⟨v,hvB⟩ hv ⟨x,hx.2⟩
    have hupper := (((hilbertCuts A hA).bounds hA ht1).2 x).1
    rw [hzero,inner_zero_left] at hupper
    change x = 0
    by_contra hx0
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx0))).not_ge (hbound.trans hupper)
  · unfold constraintBlockGap
    have hleast : IsLeast {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=q} b := by
      refine ⟨⟨u,u.property,hzu,hBu⟩,?_⟩
      rintro _ ⟨x,hx,hx1,rfl⟩
      rw [hgap x hx,hx1,mul_one]
    exact hleast.csInf_eq

noncomputable def capExampleHeights (i : ℕ) : ℝ := (i : ℝ)^2

noncomputable def capExampleAngles : ℕ → ℝ
  | 0 => 1
  | 1 => Real.sqrt (2/3)
  | 2 => Real.sqrt (1/3)
  | _ => 0

/-- The two cap samples determine the same three masses, resolvent and
positive spectral edge as the two thresholds, for every positive scaling. -/
theorem sampled_caps_014 {b : ℝ} (hb : 0 < b) :
    let A := capDiagonal (multiLevels 2 capExampleHeights)
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (multiDirection 2 capExampleAngles)
    let B := capProjection v b
    ∃ hA : A.IsPositive,
      rayleighLower (hilbertCap A hA 1) B.ker = 2/3 ∧
      rayleighLower (hilbertCap A hA 4) B.ker = 5/3 ∧
      capExampleAngles 1 = Real.sqrt ((2/3 - 0)/(1-0)) ∧
      capExampleAngles 2 = Real.sqrt ((5/3 - 2/3)/(4-1)) ∧
      (∀ i : Fin 3, v i = Real.sqrt (1/3)) ∧
      multiEnvelope b 2 capExampleHeights capExampleAngles =
        envelope b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) ∧
      multiEdge b 2 capExampleHeights capExampleAngles =
        edge b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) ∧
      IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)}
        (edge b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3))) := by
  intro A v B
  have ht : StrictMono capExampleHeights := by
    intro i j h
    exact pow_lt_pow_left₀ (Nat.cast_lt.mpr h) (Nat.cast_nonneg _) (by decide)
  have hanti : Antitone capExampleAngles := by
    apply antitone_nat_of_succ_le
    rintro (_|_|_|i)
    · exact Real.sqrt_le_iff.mpr ⟨by norm_num [capExampleAngles],by norm_num [capExampleAngles]⟩
    · exact Real.sqrt_le_sqrt (by norm_num)
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hnn : ∀ i, 0 ≤ capExampleAngles i := by
    rintro (_|_|_|i) <;> norm_num [capExampleAngles]; positivity
  obtain ⟨hA,_,_,_,_,_,_,hcaps,_,hleast⟩ :=
    sampled_caps_attained (k:=2) hb (by decide) ht (by norm_num [capExampleHeights])
      rfl rfl hanti hnn (by norm_num [capExampleAngles])
  have hc1 := hcaps 1 le_rfl (by decide)
  have hc2 := hcaps 2 (by decide) le_rfl
  norm_num [capExampleHeights, capExampleAngles,Finset.sum_range_succ,div_pow] at hc1 hc2
  have HE : multiEnvelope b 2 capExampleHeights capExampleAngles =
      envelope b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) := by
    funext s
    norm_num [multiEnvelope,envelope,Finset.sum_range_succ,multiWeight,
      capExampleHeights,capExampleAngles]
  have hEdge : multiEdge b 2 capExampleHeights capExampleAngles =
      edge b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3)) := by
    classical
    exact congrArg (fun F : ℝ → ℝ =>
      if h : ∃ s, (0<s ∧ s<b) ∧ F s = 1 then h.choose else b) HE
  refine ⟨hA,hc1,hc2,?_,?_,?_,HE,hEdge,?_⟩
  · norm_num [capExampleAngles]
  · norm_num [capExampleAngles]
  · intro i
    fin_cases i <;> norm_num [v,multiDirection,multiWeight,capExampleAngles,div_pow]
  · rw [← hEdge]; exact hleast

end Saddle
