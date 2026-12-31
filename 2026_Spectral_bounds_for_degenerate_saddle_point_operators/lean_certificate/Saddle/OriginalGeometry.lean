import Saddle.ProductInverse

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The formulas for the two original projected solves, in both directions. -/
theorem projected_normal_reconstruction (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (f g : H) (x : primalSpace A B) (u : dualSpace B) :
    (A x + B.adjoint u = g ∧ B (x:H) = B f) ↔
    ∃ w ∈ B.ker ⊓ primalSpace A B,
      (x:H) = B.kerᗮ.starProjection f + w ∧
      B.ker.starProjection (A w) = B.ker.starProjection (g - A (B.kerᗮ.starProjection f)) ∧
      B.adjoint u = B.kerᗮ.starProjection (g - A x) := by
  let P := B.kerᗮ.starProjection
  let Q := B.ker.starProjection
  have hp (v : H) : v-P v ∈ B.ker := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K:=B.kerᗮ) v
    rwa [Submodule.orthogonal_orthogonal] at h
  have pb (v : H) : B (P v)=B v := by
    have h : B (v-P v)=0 := hp v
    rw [map_sub,sub_eq_zero] at h; exact h.symm
  have pu : B.adjoint (u:V) ∈ B.kerᗮ := by
    intro z hz; rw [B.adjoint_inner_right]; change B z=0 at hz; simp [hz]
  have qu : Q (B.adjoint (u:V))=0 := B.ker.starProjection_apply_eq_zero_iff.mpr pu
  have zU : P f ∈ primalSpace A B :=
    (Submodule.orthogonal_le (show A.ker ⊓ B.ker ≤ B.ker from inf_le_right))
      (B.kerᗮ.orthogonalProjectionOnto f).property
  constructor
  · rintro ⟨hg,hf⟩
    let w := (x:H) - P f
    have hw : B w = 0 := by dsimp [w]; rw [map_sub,pb,hf,sub_self]
    have xu : (x:H) = P f+w := by dsimp [w]; abel
    refine ⟨w,⟨hw,(primalSpace A B).sub_mem x.property zU⟩,xu,?_,?_⟩
    · change Q (A w) = Q (g-A (P f))
      rw [← hg,xu,map_add]
      simp only [map_sub,map_add,qu]; abel
    · rw [← hg,add_sub_cancel_left]
      exact (Submodule.starProjection_eq_self_iff.mpr pu).symm
  · rintro ⟨w,hw,hx,hq,hu⟩
    change (x:H) = P f+w at hx
    have hn : Q (g - A x) = 0 := by
      change Q (A w) = Q (g-A (P f)) at hq
      rw [hx,map_add,← sub_sub,map_sub,← hq,sub_self]
    have hmem : g-A x ∈ B.kerᗮ := B.ker.starProjection_apply_eq_zero_iff.mp hn
    rw [Submodule.starProjection_eq_self_iff.mpr hmem] at hu
    refine ⟨by rw [hu]; abel,?_⟩
    have h0 : B w=0 := hw.1
    rw [hx,map_add,pb,h0,add_zero]

/-- For a nonzero real shift one may discard an orthogonal zero summand. -/
theorem nonzero_spectrum_restriction (U : Submodule ℝ H) [CompleteSpace U]
    (T : H →L[ℝ] H) (R : U →L[ℝ] U) (hr : ∀ x : U, (R x:H)=T x)
    (hz : ∀ x ∈ Uᗮ,T x=0) {s : ℝ} (hs : s≠0) :
    s ∈ spectrum ℝ T ↔ s ∈ spectrum ℝ R := by
  apply not_iff_not.mp
  rw [spectrum.notMem_iff,spectrum.notMem_iff,isUnit_iff_bijective,isUnit_iff_bijective]
  apply bijective_restriction U _ _ hs
  · intro x; change s • (x:H) - (R x:H) = s • (x:H) - T x; rw [hr]
  · intro x hx; change s • x - T x = s • x; rw [hz x hx,sub_zero]

/-- The leading operator and the squared constraint operator separately
preserve their nonzero spectra on removal of the common primary nullspace. -/
theorem nonzero_leading_gram_reduction (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) {s : ℝ} (hs : s≠0) :
    (s ∈ spectrum ℝ A ↔ s ∈ spectrum ℝ (reducedA A B)) ∧
    (s ∈ spectrum ℝ (B.adjoint ∘L B) ↔ s ∈ spectrum ℝ ((reducedB A B).adjoint ∘L reducedB A B)) := by
  let U := primalSpace A B
  have : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have hz (x : H) (hx : x ∈ Uᗮ) : A x=0 ∧ B x=0 := by
    change x ∈ (A.ker ⊓ B.ker)ᗮᗮ at hx
    rwa [Submodule.orthogonal_orthogonal] at hx
  refine ⟨nonzero_spectrum_restriction U A _ (fun x => (reduction_action A B ha x 0).1)
    (fun x hx => (hz x hx).1) hs, nonzero_spectrum_restriction U _ _ ?_ ?_ hs⟩
  · intro x; have h := reduction_action A B ha x (reducedB A B x)
    change ((reducedB A B).adjoint (reducedB A B x):H) = B.adjoint (B x)
    rw [h.2.2,h.2.1]
  · intro x hx; change B.adjoint (B x)=0; rw [(hz x hx).2,map_zero]

/-- Support projection preserves the positive leading quadratic form. -/
theorem support_form (A : H →L[ℝ] H) (ha : A.IsSymmetric) (x : H) :
    inner ℝ (A (A.kerᗮ.starProjection x)) (A.kerᗮ.starProjection x) = inner ℝ (A x) x := by
  let d := A.kerᗮ.starProjection x
  have hz := Submodule.sub_starProjection_mem_orthogonal (K:=A.kerᗮ) x
  rw [Submodule.orthogonal_orthogonal] at hz
  change A (x-d)=0 at hz
  rw [map_sub,sub_eq_zero] at hz
  change inner ℝ (A d) d = _
  calc _ = inner ℝ (A x) d := by rw [hz]
       _ = inner ℝ x (A d) := ha _ _
       _ = _ := by rw [← hz,real_inner_comm]

omit [CompleteSpace H] in
/-- Nonzero operators admit a unit vector on the orthogonal support. -/
theorem support_unit (A : H →L[ℝ] H) (ha : A.IsSymmetric) (hne : A≠0) :
    ∃ x : H, x ∈ A.kerᗮ ∧ ‖x‖=1 := by
  have hv : ∃ v : H, A v≠0 := by
    by_contra! h
    apply hne; ext v; exact h v
  obtain ⟨v,hv⟩ := hv
  have hD : A v ∈ A.kerᗮ := by
    intro z hz; rw [← show inner ℝ (A z) v = inner ℝ z (A v) from ha _ _]
    change A z=0 at hz; simp [hz]
  exact ⟨‖A v‖⁻¹ • A v,A.kerᗮ.smul_mem _ hD,by simp [norm_smul,norm_ne_zero_iff.mpr hv]⟩

/-- The optimal leading form constant is positive exactly for closed range. -/
theorem leading_gap_pos_iff_closed (A : H →L[ℝ] H) (ha : A.IsPositive) (hne : A≠0) :
    0<leadingBlockGap A ↔ IsClosed (A.range : Set H) := by
  constructor
  · intro h; rw [leading_range_eq_support A ha h]; exact A.ker.isClosed_orthogonal
  · intro hc
    let D := A.kerᗮ
    let R := D.orthogonalProjectionOnto ∘L A ∘L D.subtypeL
    have eqr : D=A.range := by
      change A.kerᗮ=A.range
      rw [A.orthogonal_ker,ha.isSymmetric.clm_adjoint_eq,hc.submodule_topologicalClosure_eq]
    have act (x : D) : (R x:H)=A x :=
      by
      apply Submodule.starProjection_eq_self_iff.mpr
      change A (x:H) ∈ D
      exact eqr.ge (show A (x:H) ∈ A.range from ⟨x,rfl⟩)
    have hp : R.IsPositive := by
      apply R.isPositive_iff.mpr
      constructor
      · intro x y; change inner ℝ (R x:H) (y:H)=inner ℝ (x:H) (R y:H)
        rw [act,act]; exact ha.isSymmetric _ _
      · intro x; change 0 ≤ inner ℝ (R x:H) (x:H)
        rw [act]; exact ha.inner_nonneg_left _
    have bij : Function.Bijective R := by
      constructor
      · apply (LinearMap.ker_eq_bot).mp
        apply LinearMap.ker_eq_bot'.mpr
        intro x hx
        have hzero : A (x:H)=0 := (act x).symm.trans (congrArg Subtype.val hx)
        apply Subtype.ext
        exact inner_self_eq_zero.mp (x.property x hzero)
      · intro y
        obtain ⟨x,hx⟩ := (show (y:H) ∈ A.range from eqr ▸ y.property)
        let z := D.orthogonalProjectionOnto x
        have hk := Submodule.sub_starProjection_mem_orthogonal (K:=D) x
        change x-(z:H) ∈ A.kerᗮᗮ at hk
        rw [Submodule.orthogonal_orthogonal] at hk
        change A (x-(z:H))=0 at hk
        rw [map_sub,sub_eq_zero] at hk
        exact ⟨z,Subtype.ext ((act z).trans (hk.symm.trans hx))⟩
    obtain ⟨e,he,hl⟩ := (positive_bijective_iff_coercive R hp).mp bij
    obtain ⟨x0,hm,hn⟩ := support_unit A ha.isSymmetric hne
    apply he.trans_le
    unfold leadingBlockGap
    apply le_csInf (show {v : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖=1 ∧ inner ℝ (A x) x=v}.Nonempty from ⟨_,x0,hm,hn,rfl⟩)
    rintro _ ⟨x,hD,hx,rfl⟩
    let y : D := ⟨x,hD⟩
    have h := hl y
    change e*‖x‖^2 ≤ inner ℝ (R y:H) x at h
    simpa only [act,hx,one_pow,mul_one] using h

omit [CompleteSpace H] in
/-- The least reciprocal leading coercivity constant in Knyazev's convention. -/
theorem best_rho_leading (A : H →L[ℝ] H) (ha : A.IsPositive) (hne : A≠0)
    (hm : 0<leadingBlockGap A) :
    IsLeast {r : ℝ | 0<r ∧ ∀ x ∈ A.kerᗮ, ‖x‖^2 ≤ r*inner ℝ (A x) x} (leadingBlockGap A)⁻¹ := by
  constructor
  · refine ⟨inv_pos.mpr hm,?_⟩
    intro x hx
    calc _ = (leadingBlockGap A)⁻¹ * (leadingBlockGap A*‖x‖^2) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (leadingBlockGap_bound A ha x hx) (inv_nonneg.mpr hm.le)
  · rintro r ⟨hr,h⟩
    obtain ⟨x0,hD,h0⟩ := support_unit A ha.isSymmetric hne
    have hi : r⁻¹ ≤ leadingBlockGap A := by
      unfold leadingBlockGap
      apply le_csInf (show {v : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖=1 ∧ inner ℝ (A x) x=v}.Nonempty from ⟨_,x0,hD,h0,rfl⟩)
      rintro _ ⟨x,hx,hn,rfl⟩
      have hi := h x hx; rw [hn,one_pow] at hi
      rw [inv_le_iff_one_le_mul₀ hr]; simpa [mul_comm] using hi
    simpa using (inv_le_inv₀ hm (inv_pos.mpr hr)).mpr hi


omit [CompleteSpace V] in
/-- Bounds using the actual Rayleigh infimum and the actual projection infimum,
without an attainment assumption for either endpoint. -/
theorem original_two_sided_alpha (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hne : A≠0) (hm : 0<leadingBlockGap A) (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1) :
    let k := projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ
    leadingBlockGap A*k^2 ≤ reducedAlpha A B ∧ reducedAlpha A B ≤ ‖A‖*k^2 := by
  let D := A.kerᗮ
  let N := B.ker ⊓ primalSpace A B
  let k := projectionGap N D
  let vals := {v : ℝ | ∃ x ∈ primalSpace A B, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}
  have ex : vals.Nonempty := ⟨_,x0,x0.property.2,x0.property.1,hx0,rfl⟩
  have below : BddBelow vals := ⟨0,by rintro _ ⟨x,_,_,_,rfl⟩; exact ha.inner_nonneg_left x⟩
  have kprop := gap_properties N D x0 hx0
  have low : leadingBlockGap A*k^2 ≤ reducedAlpha A B := by
    apply le_csInf ex
    rintro _ ⟨x,hU,hB,hx,rfl⟩
    let n : N := ⟨x,hB,hU⟩
    have hk := kprop.2.2 n
    change k*‖x‖ ≤ ‖D.starProjection x‖ at hk
    rw [hx,mul_one] at hk
    calc _ ≤ leadingBlockGap A*‖D.starProjection x‖^2 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kprop.1 hk 2) hm.le
         _ ≤ _ := (leadingBlockGap_bound A ha _ (D.orthogonalProjectionOnto x).property).trans_eq
           (support_form A ha.isSymmetric x)
  refine ⟨low,?_⟩
  have a0 : 0 ≤ reducedAlpha A B := (mul_nonneg hm.le (sq_nonneg k)).trans low
  have hp : 0<‖A‖ := norm_pos_iff.mpr hne
  let t := Real.sqrt (reducedAlpha A B/‖A‖)
  have t2 : t^2=reducedAlpha A B/‖A‖ := Real.sq_sqrt (div_nonneg a0 hp.le)
  have ht : t ≤ k := by
    apply le_csInf (show {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖D.starProjection (x:H)‖=v}.Nonempty from ⟨_,x0,hx0,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [t2,div_le_iff₀ hp]
    have ha' : reducedAlpha A B ≤ inner ℝ (A (x:H)) (x:H) :=
      csInf_le below ⟨x,x.property.2,x.property.1,hx,rfl⟩
    rw [← support_form A ha.isSymmetric] at ha'
    let d := D.starProjection (x:H)
    calc _ ≤ inner ℝ (A d) d := ha'
         _ ≤ ‖A d‖*‖d‖ := real_inner_le_norm _ _
         _ ≤ (‖A‖*‖d‖)*‖d‖ := mul_le_mul_of_nonneg_right (A.le_opNorm d) (norm_nonneg d)
         _ = ‖d‖^2*‖A‖ := by ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  change t^2 ≤ k^2 at hsq
  rw [t2,div_le_iff₀ hp,mul_comm] at hsq
  exact hsq

omit [CompleteSpace V] in
/-- Closure of the projected support equals the normal part of the constraint kernel. -/
theorem projected_support_dense (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    (A.kerᗮ.map B.ker.starProjection.toLinearMap).topologicalClosure = B.ker ⊓ primalSpace A B := by
  let D := A.kerᗮ
  let N := B.ker ⊓ primalSpace A B
  let Q := B.ker.starProjection
  let L := D.map Q.toLinearMap
  let C := L.topologicalClosure
  have : CompleteSpace C := L.isClosed_topologicalClosure.completeSpace_coe
  have inc : L ≤ N := by
    rintro _ ⟨d,hd,rfl⟩
    refine ⟨(B.ker.orthogonalProjectionOnto d).property,?_⟩
    intro z hz
    change inner ℝ z (B.ker.starProjection d)=0
    rw [← B.ker.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hz.2]
    exact hd z hz.1
  have sub : C ≤ N := L.topologicalClosure_minimal inc (B.isClosed_ker.inter (A.ker ⊓ B.ker).isClosed_orthogonal)
  apply le_antisymm sub
  intro x hx
  let d := x-C.starProjection x
  have hd : d ∈ N := N.sub_mem hx (sub (C.orthogonalProjectionOnto x).property)
  have ort : d ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal (K:=C) x
  have hD : d ∈ Dᗮ := by
    intro v hv
    have h0 := ort (Q v) (L.le_topologicalClosure (show Q v ∈ L from ⟨v,hv,rfl⟩))
    change inner ℝ (B.ker.starProjection v) d=0 at h0
    rwa [B.ker.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hd.1] at h0
  change d ∈ A.kerᗮᗮ at hD
  rw [Submodule.orthogonal_orthogonal] at hD
  have hzero : d=0 := inner_self_eq_zero.mp (hd.2 d ⟨hD,hd.1⟩)
  have hx' : x=C.starProjection x := sub_eq_zero.mp hzero
  exact hx' ▸ (C.orthogonalProjectionOnto x).property

/-- Friedrichs cosine defined by its reduced unit-vector supremum, including
the convention that it vanishes when either reduced subspace is zero. -/
noncomputable def friedrichsCosine (K N : Submodule ℝ H) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ x ∈ N ⊓ (K ⊓ N)ᗮ, ∃ y ∈ K ⊓ (K ⊓ N)ᗮ,
    ‖x‖=1 ∧ ‖y‖=1 ∧ |inner ℝ x y|=r})

omit [CompleteSpace H] in
theorem friedrichs_projection_norm (K N : Submodule ℝ H) [K.HasOrthogonalProjection] :
    friedrichsCosine K N = ‖K.starProjection ∘L (N ⊓ (K ⊓ N)ᗮ).subtypeL‖ := by
  let S := K ⊓ N
  let Z := N ⊓ Sᗮ
  let W := K ⊓ Sᗮ
  let L := K.starProjection ∘L Z.subtypeL
  let vals := insert (0:ℝ) {r : ℝ | ∃ x ∈ Z, ∃ y ∈ W, ‖x‖=1 ∧ ‖y‖=1 ∧ |inner ℝ x y|=r}
  have proj (x : Z) (y : H) (hy : y∈K) : inner ℝ (L x) y = inner ℝ (x:H) y := by
    change inner ℝ (K.starProjection (x:H)) y = _
    rw [K.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hy]
  have up : ∀ t ∈ vals,t ≤ ‖L‖ := by
    rintro t (rfl|⟨x,hx,y,hy,hn,hm,rfl⟩)
    · exact norm_nonneg L
    · let z : Z := ⟨x,hx⟩
      change |inner ℝ (z:H) y| ≤ ‖L‖
      rw [← proj z y hy.1]
      have bound := L.le_opNorm z
      change _ ≤ ‖L‖*‖x‖ at bound
      simpa only [hn,hm,mul_one] using (abs_real_inner_le_norm (L z) y).trans
        (mul_le_mul_of_nonneg_right bound (norm_nonneg y))
  have ne : vals.Nonempty := ⟨0,Set.mem_insert _ _⟩
  have bd : BddAbove vals := ⟨_,up⟩
  have c0 : 0 ≤ sSup vals := le_csSup bd (Set.mem_insert _ _)
  refine le_antisymm (csSup_le ne up) ?_
  apply opNorm_le_of_unit_norm c0
  intro x hx
  change ‖L x‖ ≤ sSup vals
  by_cases h : L x=0
  · simpa [h] using c0
  have hn := norm_pos_iff.mpr h
  have hw : L x ∈ W := by
    refine ⟨(K.orthogonalProjectionOnto (x:H)).property,?_⟩
    intro z hz
    change inner ℝ z (K.starProjection (x:H))=0
    rw [← K.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hz.1]
    exact x.property.2 z hz
  let y := ‖L x‖⁻¹ • L x
  have ym : y ∈ W := W.smul_mem _ hw
  have y1 : ‖y‖=1 := by simp [y,norm_smul,hn.ne']
  apply le_csSup bd (Set.mem_insert_of_mem _ ?_)
  refine ⟨(x:H),x.property,y,ym,hx,y1,?_⟩
  rw [← proj x y ym.1]
  change |inner ℝ (L x) (‖L x‖⁻¹ • L x)| = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have eqn : ‖L x‖⁻¹ * ‖L x‖^2 = ‖L x‖ := by field_simp
  rw [eqn,abs_of_nonneg hn.le]

omit [CompleteSpace V] in
/-- Pythagorean sine identity for the original Friedrichs angle. -/
theorem original_friedrichs_sine (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1) :
    (projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ)^2 = 1 - (friedrichsCosine A.ker B.ker)^2 := by
  rw [friedrichs_projection_norm,low_norm_identity _ _ x0 hx0,Submodule.starProjection_orthogonal]
  simp [primalSpace]

omit [CompleteSpace H] in
/-- A nonempty unit sphere in the closure forces a nonempty unit sphere in the subspace. -/
theorem unit_of_unit_closure (L : Submodule ℝ H) (x0 : L.topologicalClosure) (h0 : ‖x0‖=1) :
    ∃ x : L, ‖x‖=1 := by
  have ne : ∃ x : L, x≠0 := by
    by_contra! h
    have e : L=⊥ := L.eq_bot_iff.mpr (fun x hL => congrArg Subtype.val (h ⟨x,hL⟩))
    have cb : IsClosed ((⊥ : Submodule ℝ H) : Set H) := isClosed_singleton
    have e0 : L.topologicalClosure=⊥ := by rw [e,cb.submodule_topologicalClosure_eq]
    have hz : (x0:H)=0 := (show (x0:H) ∈ (⊥:Submodule ℝ H) from e0.le x0.property)
    change ‖(x0:H)‖=1 at h0
    rw [hz,norm_zero] at h0; linarith
  obtain ⟨x,hx⟩ := ne
  have hn : ‖(x:H)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hx (Subtype.ext h))
  exact ⟨‖x‖⁻¹ • x,by simp [norm_smul,hn]⟩

omit [CompleteSpace H] in
/-- Taking an infimum of projected norms over unit vectors gives the same
answer on a dense subspace and on its closure. -/
theorem projectionGap_closure (L E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (x0 : L.topologicalClosure) (h0 : ‖x0‖=1) :
    projectionGap L E = projectionGap L.topologicalClosure E := by
  obtain ⟨x,hx⟩ := unit_of_unit_closure L x0 h0
  have small := gap_properties L E x hx
  have large := gap_properties L.topologicalClosure E x0 h0
  have closed : IsClosed {z : H | projectionGap L E * ‖z‖ ≤ ‖E.starProjection z‖} :=
    isClosed_le (continuous_const.mul continuous_norm) (continuous_norm.comp E.starProjection.continuous)
  have every : (L.topologicalClosure : Set H) ⊆ {z : H | projectionGap L E*‖z‖ ≤ ‖E.starProjection z‖} :=
    closure_minimal (fun z hz => small.2.2 ⟨z,hz⟩) closed
  apply le_antisymm
  · apply le_csInf (show {v : ℝ | ∃ z : L.topologicalClosure, ‖z‖=1 ∧ ‖E.starProjection (z:H)‖=v}.Nonempty from ⟨_,x0,h0,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    have h := every z.property
    change projectionGap L E * ‖z‖ ≤ _ at h
    simpa only [hz,mul_one] using h
  · apply le_csInf (show {v : ℝ | ∃ z : L, ‖z‖=1 ∧ ‖E.starProjection (z:H)‖=v}.Nonempty from ⟨_,x,hx,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    have h := large.2.2 ⟨z,L.le_topologicalClosure z.property⟩
    change projectionGap L.topologicalClosure E * ‖z‖ ≤ _ at h
    simpa only [hz,mul_one] using h

omit [CompleteSpace V] in
theorem projected_support_gap (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1) :
    projectionGap (A.kerᗮ.map B.ker.starProjection.toLinearMap) A.kerᗮ =
    projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ := by
  let L := A.kerᗮ.map B.ker.starProjection.toLinearMap
  have h := projected_support_dense A B
  have mem : (x0:H) ∈ L.topologicalClosure := h.ge x0.property
  exact (projectionGap_closure L A.kerᗮ ⟨x0,mem⟩ hx0).trans
    (congrArg (fun N => projectionGap N A.kerᗮ) h)

/-- Positivity of the intrinsic nonzero singular-value infimum characterizes
closed constraint range for a nonzero constraint operator. -/
theorem constraint_gap_pos_iff_closed (B : H →L[ℝ] V) (hne : B≠0) :
    0<constraintBlockGap B ↔ IsClosed (B.range : Set V) := by
  constructor
  · intro hp; exact closed_range_of_constraint_gap B hp (constraintBlockGap_bound B)
  · intro hcl
    have : CompleteSpace B.range := hcl.completeSpace_coe
    have onto : Function.Surjective B.rangeRestrict := by
      rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩
    obtain ⟨b,hb,hl⟩ := surjective_lower B.rangeRestrict onto
    have ker : B.rangeRestrict.ker=B.ker := by
      ext x; change B.rangeRestrict x=0 ↔ B x=0
      exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
    rw [ker] at hl
    have ex : ∃ v : H, B v≠0 := by
      by_contra! h; apply hne; ext v; exact h v
    obtain ⟨v,hv⟩ := ex
    let u := B.kerᗮ.starProjection v
    have hu : u≠0 := by
      intro h
      have p := Submodule.sub_starProjection_mem_orthogonal (K:=B.kerᗮ) v
      rw [Submodule.orthogonal_orthogonal] at p
      change v-u ∈ B.ker at p
      rw [h,sub_zero] at p; exact hv p
    have ex0 : {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=q}.Nonempty :=
      ⟨_,‖u‖⁻¹ • u,B.kerᗮ.smul_mem _ (B.kerᗮ.orthogonalProjectionOnto v).property,
        by simp [norm_smul,norm_ne_zero_iff.mpr hu],rfl⟩
    apply hb.trans_le (le_csInf ex0 ?_)
    rintro _ ⟨x,hx,hn,rfl⟩
    have h := hl x hx; change b*‖x‖ ≤ ‖B x‖ at h; simpa [hn] using h

omit [CompleteSpace H] [CompleteSpace V] in
/-- Best reciprocal reduced-coercivity constant for the original kernel. -/
theorem best_rho_reduced (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1) (hp : 0<reducedAlpha A B) :
    IsLeast {r : ℝ | 0<r ∧ ∀ x ∈ B.ker ⊓ primalSpace A B, ‖x‖^2 ≤ r*inner ℝ (A x) x}
      (reducedAlpha A B)⁻¹ := by
  let vals := {v : ℝ | ∃ x ∈ primalSpace A B, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}
  have ex : vals.Nonempty := ⟨_,x0,x0.property.2,x0.property.1,hx0,rfl⟩
  have bd : BddBelow vals := ⟨0,by rintro _ ⟨x,_,_,_,rfl⟩; exact ha.inner_nonneg_left x⟩
  constructor
  · refine ⟨inv_pos.mpr hp,?_⟩
    intro x hx
    by_cases h : x=0
    · simp [h]
    have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr h
    let z := ‖x‖⁻¹ • x
    have hz : ‖z‖=1 := by simp [z,norm_smul,hn]
    have hxB : B x=0 := hx.1
    have low : reducedAlpha A B ≤ inner ℝ (A z) z := csInf_le bd ⟨z,
      (primalSpace A B).smul_mem _ hx.2,by simp [z,hxB],hz,rfl⟩
    simp only [z,map_smul,real_inner_smul_left,real_inner_smul_right] at low
    field_simp [hn] at low
    rw [← mul_le_mul_iff_of_pos_left hp,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    nlinarith only [low]
  · rintro r ⟨hr,h⟩
    have hi : r⁻¹ ≤ reducedAlpha A B := by
      apply le_csInf ex
      rintro _ ⟨x,hu,hb,hx,rfl⟩
      have hi := h x ⟨hb,hu⟩; rw [hx,one_pow] at hi
      rw [inv_le_iff_one_le_mul₀ hr]; simpa [mul_comm] using hi
    simpa using (inv_le_inv₀ hp (inv_pos.mpr hr)).mpr hi

/-- Closed-range data in precisely the leading space of 2007, equation (20). -/
theorem best_rho_on_leading_range (A : H →L[ℝ] H) (ha : A.IsPositive) (hne : A≠0)
    (hm : 0<leadingBlockGap A) :
    IsLeast {r : ℝ | 0<r ∧ ∀ x ∈ A.range, ‖x‖^2 ≤ r*inner ℝ (A x) x} (leadingBlockGap A)⁻¹ := by
  rw [leading_range_eq_support A ha hm]
  exact best_rho_leading A ha hne hm

omit [CompleteSpace V] in
/-- The closure of the actual projected leading range, even for a nonclosed range. -/
theorem original_projected_range_dense (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric) :
    (A.range.map B.ker.starProjection.toLinearMap).topologicalClosure = B.ker ⊓ primalSpace A B := by
  let Q := B.ker.starProjection
  let D := A.kerᗮ
  let L := A.range.map Q.toLinearMap
  let C := L.topologicalClosure
  have Dcl : D=A.range.topologicalClosure := by
    change A.kerᗮ=A.range.topologicalClosure
    rw [A.orthogonal_ker,ha.clm_adjoint_eq]
  have Rle : A.range ≤ D := A.range.le_topologicalClosure.trans Dcl.ge
  have small : L ≤ D.map Q.toLinearMap := Submodule.map_mono Rle
  have large : D.map Q.toLinearMap ≤ C := by
    have closed : IsClosed (Q ⁻¹' (C:Set H)) := L.isClosed_topologicalClosure.preimage Q.continuous
    have inc : (A.range : Set H) ⊆ Q ⁻¹' (C:Set H) :=
      fun v hv => L.le_topologicalClosure (show Q v ∈ L from ⟨v,hv,rfl⟩)
    have hcl : (A.range.topologicalClosure:Set H) ⊆ Q ⁻¹' (C:Set H) := closure_minimal inc closed
    rintro _ ⟨v,hv,rfl⟩; exact hcl (Dcl.le hv)
  rw [← projected_support_dense A B]
  exact le_antisymm (Submodule.topologicalClosure_mono small) ((D.map Q.toLinearMap).topologicalClosure_minimal large L.isClosed_topologicalClosure)

omit [CompleteSpace V] in
/-- The infimum for the best reduced stability factor is over the same
projected (possibly nonclosed) space as 2007, equation (16). -/
theorem best_rho_on_projected_range (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1) (hp : 0<reducedAlpha A B) :
    IsLeast {r : ℝ | 0<r ∧ ∀ x ∈ A.range.map B.ker.starProjection.toLinearMap,
      ‖x‖^2 ≤ r*inner ℝ (A x) x} (reducedAlpha A B)⁻¹ := by
  let L := A.range.map B.ker.starProjection.toLinearMap
  let N := B.ker ⊓ primalSpace A B
  have dens : L.topologicalClosure=N := original_projected_range_dense A B ha.isSymmetric
  have h := best_rho_reduced A B ha x0 hx0 hp
  have inc : L ≤ N := L.le_topologicalClosure.trans dens.le
  refine ⟨⟨h.1.1,fun x hx => h.1.2 x (inc hx)⟩,?_⟩
  rintro r ⟨hr,lb⟩
  apply h.2 ⟨hr,?_⟩
  have cl : IsClosed {x : H | ‖x‖^2 ≤ r*inner ℝ (A x) x} :=
    isClosed_le (continuous_norm.pow 2) (continuous_const.mul (A.continuous.inner continuous_id))
  have extd : (L.topologicalClosure:Set H) ⊆ {x : H | ‖x‖^2 ≤ r*inner ℝ (A x) x} :=
    closure_minimal lb cl
  exact fun x hx => extd (dens.ge hx)

omit [CompleteSpace V] in
/-- For positive angle the explicit 2007 stability factor is admissible. -/
theorem original_gap_reciprocal_bound (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hne : A≠0) (hm : 0<leadingBlockGap A) (x0 : ↥(B.ker ⊓ primalSpace A B)) (hx0 : ‖x0‖=1)
    (hk : 0<projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ) :
    let k := projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ
    0<reducedAlpha A B ∧ (reducedAlpha A B)⁻¹ ≤ (leadingBlockGap A)⁻¹/k^2 := by
  let k := projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ
  have low := (original_two_sided_alpha A B ha hne hm x0 hx0).1
  have hpos : 0<leadingBlockGap A*k^2 := mul_pos hm (pow_pos hk 2)
  have hp := hpos.trans_le low
  refine ⟨hp,?_⟩
  have inv := (inv_le_inv₀ hp hpos).mpr low
  simpa only [mul_inv_rev,div_eq_mul_inv,mul_comm] using inv

/-- Existence and uniqueness of the projected reconstruction with original
loads, equivalent to the exact compatibility condition. -/
theorem projected_normal_unique (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) (g f : H) :
    (∃! p : primalSpace A B × dualSpace B, ∃ w ∈ B.ker ⊓ primalSpace A B,
      (p.1:H) = B.kerᗮ.starProjection f + w ∧
      B.ker.starProjection (A w) = B.ker.starProjection (g-A (B.kerᗮ.starProjection f)) ∧
      B.adjoint p.2=B.kerᗮ.starProjection (g-A p.1)) ↔ g∈primalSpace A B := by
  simpa only [← projected_normal_reconstruction A B f g] using compatible_normal A B ha hi g f

/-- Transfer any equality of nonzero real spectra for symmetric operators
to the complex Hilbert-space convention. -/
theorem nonzero_complex_transfer {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : H →L[ℝ] H) (R : F →L[ℝ] F) (ht : T.IsSymmetric) (hr : R.IsSymmetric)
    (h : ∀ s : ℝ, s≠0 → (s∈spectrum ℝ T ↔ s∈spectrum ℝ R))
    {z : ℂ} (hz : z≠0) :
    z ∈ spectrum ℂ (complexifiedOperator T) ↔ z ∈ spectrum ℂ (complexifiedOperator R) := by
  rw [complexified_symmetric_spectrum T ht,complexified_symmetric_spectrum R hr]
  constructor <;> rintro ⟨s,hs,rfl⟩
  · exact ⟨s,(h s (fun e => hz (by simp [e]))).mp hs,rfl⟩
  · exact ⟨s,(h s (fun e => hz (by simp [e]))).mpr hs,rfl⟩

theorem nonzero_complex_leading_gram_reduction (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) {z : ℂ} (hz : z≠0) :
    (z ∈ spectrum ℂ (complexifiedOperator A) ↔ z ∈ spectrum ℂ (complexifiedOperator (reducedA A B))) ∧
    (z ∈ spectrum ℂ (complexifiedOperator (B.adjoint ∘L B)) ↔
      z ∈ spectrum ℂ (complexifiedOperator ((reducedB A B).adjoint ∘L reducedB A B))) := by
  have hR : (reducedA A B).IsSymmetric := by
    intro x y
    change inner ℝ (reducedA A B x:H) (y:H) = inner ℝ (x:H) (reducedA A B y:H)
    rw [(reduction_action A B ha x 0).1,(reduction_action A B ha y 0).1]
    exact ha _ _
  refine ⟨nonzero_complex_transfer _ _ ha hR (fun _ hs => (nonzero_leading_gram_reduction A B ha hs).1) hz,?_⟩
  apply nonzero_complex_transfer _ _ ?_ ?_ (fun _ hs => (nonzero_leading_gram_reduction A B ha hs).2) hz
  · intro x y; change inner ℝ (B.adjoint (B x)) y=inner ℝ x (B.adjoint (B y))
    rw [B.adjoint_inner_left,B.adjoint_inner_right]
  · let F := reducedB A B
    intro x y; change inner ℝ (F.adjoint (F x)) y=inner ℝ x (F.adjoint (F y))
    rw [F.adjoint_inner_left,F.adjoint_inner_right]

end Saddle
