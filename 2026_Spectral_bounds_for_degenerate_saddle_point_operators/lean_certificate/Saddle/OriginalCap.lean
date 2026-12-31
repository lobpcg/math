import Saddle.HilbertCap
import Saddle.ProductInverse
import Saddle.LoadResponse
namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] [CompleteSpace V] in
theorem original_rayleigh_lower (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    rayleighLower A (B.ker ⊓ primalSpace A B)=reducedAlpha A B := by
  unfold rayleighLower reducedAlpha
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,x.property.2,x.property.1,hx,rfl⟩
  · rintro ⟨x,hp,hb,hx,rfl⟩
    exact ⟨⟨x,hb,hp⟩,hx,rfl⟩

omit [CompleteSpace V] in
theorem original_alpha_iff_positive_threshold (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1) :
    0<reducedAlpha A B ↔ ∃ t ∈ Set.Ioc (0:ℝ) ‖A‖,
      letI := powerThreshold_complete A hA t
      0<projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t) := by
  rw [←original_rayleigh_lower]
  exact hilbert_coercivity_iff_threshold A hA _ v hv

/-- Unit-vector Rayleigh infima use exactly the same vectors before and after restriction. -/
theorem original_compression_infimum (A T : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) :
    rayleighLower (loadCompression T (primalSpace A B)) (reducedB A B).ker =
      rayleighLower T (B.ker ⊓ primalSpace A B) := by
  let U := primalSpace A B
  let F := reducedB A B
  have act (x : U) := (reduction_action A B hA.isSymmetric x 0).2.1
  unfold rayleighLower
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z : U := x.val
    have hf : F z=0 := x.property
    have hb : B (z:H)=0 := (act z).symm.trans (congrArg Subtype.val hf)
    exact ⟨⟨(z:H),hb,z.property⟩,hx,(load_compression_form T U z z).symm⟩
  · rintro ⟨x,hx,rfl⟩
    let z : U := ⟨x.val,x.property.2⟩
    have hf : F z=0 := Subtype.ext ((act z).trans x.property.1)
    exact ⟨⟨z,hf⟩,hx,load_compression_form T U z z⟩

theorem original_reduced_alpha_identity (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) :
    rayleighLower (reducedA A B) (reducedB A B).ker=reducedAlpha A B :=
  (original_compression_infimum A A B hA).trans (original_rayleigh_lower A B)

theorem original_cut_membership (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) (x : primalSpace A B) :
    x ∈ powerThresholdSpace (reducedA A B) t ↔ (x:H) ∈ powerThresholdSpace A t := by
  let U := primalSpace A B
  let R := reducedA A B
  let E := powerThresholdSpace A t
  let G := powerThresholdSpace R t
  have hR : R.IsPositive := load_compression_positive A hA U
  have act (z : U) := (reduction_action A B hA.isSymmetric z 0).1
  have hs := powerThreshold_spec A hA ht
  have hg := powerThreshold_spec R hR ht
  have hlarge : G.map U.subtype ≤ E := by
    apply powerThreshold_maximal A hA ht.le
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨R z,hg.2.2 _ hz,act z⟩
    · rintro _ ⟨z,hz,rfl⟩
      have h := hg.2.1 _ hz
      change t*‖(z:H)‖^2≤ inner ℝ (R z:H) (z:H) at h
      rwa [act] at h
  have hsmall : E.comap U.subtype ≤ G := by
    apply powerThreshold_maximal R hR ht.le
    · intro z hz
      change (R z:H) ∈ E
      rw [act]
      exact hs.2.2 _ hz
    · intro z hz
      change t*‖(z:H)‖^2≤ inner ℝ (R z:H) (z:H)
      rw [act]; exact hs.2.1 _ hz
  exact ⟨fun hx => hlarge ⟨x,hx,rfl⟩,fun hx => hsmall hx⟩

theorem original_cut_projection (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) (x : primalSpace A B) :
    letI := powerThreshold_complete A hA t
    letI := powerThreshold_complete (reducedA A B) (load_compression_positive A hA (primalSpace A B)) t
    (((powerThresholdSpace (reducedA A B) t).starProjection x : primalSpace A B) : H)=
      (powerThresholdSpace A t).starProjection (x:H) := by
  let U := primalSpace A B
  let E := powerThresholdSpace A t
  let R := reducedA A B
  let G := powerThresholdSpace R t
  let _ : CompleteSpace E := powerThreshold_complete A hA t
  let _ : CompleteSpace G := powerThreshold_complete R (load_compression_positive A hA U) t
  have hEU : E ≤ U := (powerThreshold_spec A hA ht).1.trans (Submodule.orthogonal_le inf_le_left)
  let p : U := ⟨E.starProjection (x:H),hEU (E.orthogonalProjectionOnto (x:H)).property⟩
  have eq : G.starProjection x=p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (original_cut_membership A B hA ht p).mpr (E.orthogonalProjectionOnto (x:H)).property
    · intro y hy
      exact E.starProjection_inner_eq_zero (x:H) (y:H) ((original_cut_membership A B hA ht y).mp hy)
  exact congrArg Subtype.val eq

theorem original_cap_action (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) (x : primalSpace A B) :
    (hilbertCap (reducedA A B) (load_compression_positive A hA (primalSpace A B)) t x : H)=
      hilbertCap A hA t (x:H) := by
  let U := primalSpace A B
  let R := reducedA A B
  let hR : R.IsPositive := load_compression_positive A hA U
  let E := powerThresholdSpace A t
  let G := powerThresholdSpace R t
  let _ : CompleteSpace E := powerThreshold_complete A hA t
  let _ : CompleteSpace G := powerThreshold_complete R hR t
  have hp : (G.starProjection x:H)=E.starProjection (x:H) := original_cut_projection A B hA ht x
  change (R (x-G.starProjection x):H)+t • (G.starProjection x:H)=A ((x:H)-E.starProjection (x:H))+t • E.starProjection (x:H)
  rw [(reduction_action A B hA.isSymmetric _ 0).1,Submodule.coe_sub,hp]

theorem original_cap_infimum (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) :
    rayleighLower (hilbertCap (reducedA A B) (load_compression_positive A hA (primalSpace A B)) t) (reducedB A B).ker =
      rayleighLower (hilbertCap A hA t) (B.ker ⊓ primalSpace A B) := by
  rw [←original_compression_infimum A _ B hA]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [load_compression_form]
  change inner ℝ (hilbertCap (reducedA A B) _ t x : H) (y:H)=_
  rw [original_cap_action A B hA ht]

theorem original_cut_gap (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) :
    letI := powerThreshold_complete A hA t
    letI := powerThreshold_complete (reducedA A B) (load_compression_positive A hA (primalSpace A B)) t
    projectionGap (reducedB A B).ker (powerThresholdSpace (reducedA A B) t)=
      projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t) := by
  let U := primalSpace A B
  let R := reducedA A B
  let F := reducedB A B
  let E := powerThresholdSpace A t
  let G := powerThresholdSpace R t
  let _ : CompleteSpace E := powerThreshold_complete A hA t
  let _ : CompleteSpace G := powerThreshold_complete R (load_compression_positive A hA U) t
  have act (x : U) := (reduction_action A B hA.isSymmetric x 0).2.1
  have pn (x : U) : ‖G.starProjection x‖=‖E.starProjection (x:H)‖ := congrArg norm (original_cut_projection A B hA ht x)
  unfold projectionGap
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z : U := x.val
    have hf : F z=0 := x.property
    have hb : B (z:H)=0 := (act z).symm.trans (congrArg Subtype.val hf)
    exact ⟨⟨(z:H),hb,z.property⟩,hx,(pn z).symm⟩
  · rintro ⟨x,hx,rfl⟩
    let z : U := ⟨x.val,x.property.2⟩
    have hf : F z=0 := Subtype.ext ((act z).trans x.property.1)
    exact ⟨⟨z,hf⟩,hx,pn z⟩

theorem original_reduced_norm (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) :
    ‖reducedA A B‖=‖A‖ := by
  let U := primalSpace A B
  let R := reducedA A B
  have act (x : U) : ‖R x‖=‖A (x:H)‖ := congrArg norm (reduction_action A B hA.isSymmetric x 0).1
  apply le_antisymm
  · apply R.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [act]; exact A.le_opNorm _
  · apply A.opNorm_le_bound (norm_nonneg R)
    intro x
    let p := U.orthogonalProjectionOnto x
    let _ : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
    have hz := Submodule.sub_starProjection_mem_orthogonal (K:=U) x
    change x-(p:H) ∈ (A.ker ⊓ B.ker)ᗮᗮ at hz
    rw [Submodule.orthogonal_orthogonal] at hz
    have hz' : A (x-(p:H))=0 := hz.1
    rw [map_sub,sub_eq_zero] at hz'
    rw [hz',←act]
    exact (R.le_opNorm p).trans (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) (norm_nonneg _))

theorem original_reduced_constraint_bound (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (z : primalSpace A B) (hz : z∈(reducedB A B).kerᗮ) :
    constraintBlockGap B*‖z‖≤‖reducedB A B z‖ := by
  let U := primalSpace A B
  let F := reducedB A B
  have act (x : U) := (reduction_action A B hA.isSymmetric x 0).2.1
  let _ : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have hz' : (z:H)∈B.kerᗮ := by
    intro v hv
    let w := U.orthogonalProjectionOnto v
    have diff := Submodule.sub_starProjection_mem_orthogonal (K:=U) v
    change v-U.starProjection v ∈ (A.ker ⊓ B.ker)ᗮᗮ at diff
    rw [Submodule.orthogonal_orthogonal] at diff
    have hB : B (v-U.starProjection v)=0 := diff.2
    have h0 : B v=0 := hv
    rw [map_sub,h0,zero_sub,neg_eq_zero] at hB
    have hw : F w=0 := Subtype.ext ((act w).trans hB)
    exact (U.inner_orthogonalProjectionOnto_eq_of_mem_right z v).symm.trans (hz w hw)
  have hn : ‖F z‖=‖B (z:H)‖ := congrArg norm (act z)
  rw [show ‖reducedB A B z‖=‖B (z:H)‖ from hn]
  exact constraintBlockGap_bound B _ hz'

/-- Spectral transfer using the ambient cap, the original reduced kernel, and the original b. -/
theorem original_cap_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1)
    {t c s : ℝ} (ht : 0<t) (hb : 0<constraintBlockGap B) (hc : 0<c) (hct : c≤t)
    (hcc : c≤rayleighLower (hilbertCap A hA t) (B.ker ⊓ primalSpace A B))
    (hs : 0<s) (hsr : s<root (constraintBlockGap B) t c) :
    s ∉ spectrum ℝ (block A B) := by
  let U := primalSpace A B
  let R := reducedA A B
  let hR : R.IsPositive := load_compression_positive A hA U
  let F := reducedB A B
  let C := hilbertCap R hR t
  have act (z : U) := (reduction_action A B hA.isSymmetric z 0).2.1
  let w : U := ⟨v.val,v.property.2⟩
  let u : F.ker := ⟨w,Subtype.ext ((act w).trans v.property.1)⟩
  have hu : ‖u‖=1 := hv
  have hl : c≤rayleighLower C F.ker := hcc.trans (original_cap_infimum A B hA ht).ge
  have bh := (hilbertCuts R hR).bounds hR ht
  apply ((nonzero_reduction A B hA.isSymmetric hs.ne').not).mpr
  apply positive_exclusion R C F hb hc hct hs hsr bh.1 (fun z => (bh.2 z).1) _ _
    (original_reduced_constraint_bound A B hA)
  · intro z; rw [real_inner_self_eq_norm_sq]; exact (bh.2 z).2
  · intro z hz; rw [real_inner_self_eq_norm_sq]
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖z‖)).trans (rayleigh_lower_bound C F.ker u hu ⟨z,hz⟩)

/-- The maximizing cap in the original constants and the positive spectrum of the full saddle block. -/
theorem original_cap_maximum (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1) (hm : 0<leadingBlockGap A) (hb : 0<constraintBlockGap B)
    (hk : 0<projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ) :
    let N := B.ker ⊓ primalSpace A B
    let c := fun t => rayleighLower (hilbertCap A hA t) N
    let m := leadingBlockGap A
    let b := constraintBlockGap B
    c ‖A‖=reducedAlpha A B ∧ c m=m*(projectionGap N A.kerᗮ)^2 ∧
    ∃ t ∈ Set.Icc m ‖A‖, (∀ u ∈ Set.Icc m ‖A‖, root b u (c u)≤root b t (c t)) ∧
       ∀ s, 0<s → s<root b t (c t) → s ∉ spectrum ℝ (block A B) := by
  let N := B.ker ⊓ primalSpace A B
  let m := leadingBlockGap A
  let b := constraintBlockGap B
  let F := hilbertCuts A hA
  let c := fun t => rayleighLower (F.cap t) N
  have hD := leadingBlockGap_bound A hA
  let D := A.kerᗮ
  let z := D.starProjection (v:H)
  have hkz := (gap_properties N D v hv).2.2 v
  rw [hv,mul_one] at hkz
  have hz : 0<‖z‖^2 := sq_pos_of_pos (hk.trans_le hkz)
  have q := (hD z (D.orthogonalProjectionOnto (v:H)).property).trans (form_global_upper A z)
  have hM : m≤‖A‖ := (mul_le_mul_iff_left₀ hz).mp q
  have htop : c ‖A‖=reducedAlpha A B := by
    change rayleighLower (F.cap ‖A‖) N=_
    rw [F.cap_at_norm hA (hm.trans_le hM)]
    exact original_rayleigh_lower A B
  have hbot : c m=m*(projectionGap N D)^2 := by
    change rayleighLower (hilbertCap A hA m) N=_
    rw [hilbert_cap_at_gap A hA hm hD]
    exact rayleigh_lower_projector N D v hv hm
  have hc (t : ℝ) (h : t∈Set.Icc m ‖A‖) : 0<c t ∧ c t≤t := by
    have he := hilbert_cap_profile_bounds A hA N v hv hm h.1 hD
    exact ⟨(mul_pos hm (sq_pos_of_pos hk)).trans_le he.1,he.2⟩
  have cont : ContinuousOn c (Set.Icc m ‖A‖) :=
    (F.profile_lipschitz hA N v hv).continuousOn.mono (fun _ h => hm.trans_le h.1)
  obtain ⟨t,ht,hmax⟩ := cap_maximum_exists hb hM c cont (fun t h => (hc t h).1) (fun t h => (hc t h).2)
  exact ⟨htop,hbot,t,ht,hmax,fun s hs hsr =>
    original_cap_exclusion A B hA v hv (hm.trans_le ht.1) hb (hc t ht).1 (hc t ht).2 le_rfl hs hsr⟩

/-- The two-angle capped cubic with the original (m,b), both original projection infima,
and the full original operator's spectrum. -/
theorem original_two_angle_cap (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1) {t : ℝ} (hm : 0<leadingBlockGap A)
    (hmt : leadingBlockGap A≤t) (hb : 0<constraintBlockGap B)
    (hk : 0<projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ) :
    letI := powerThreshold_complete A hA t
    let N := B.ker ⊓ primalSpace A B
    let m := leadingBlockGap A
    let c := m*(projectionGap N A.kerᗮ)^2+(t-m)*(projectionGap N (powerThresholdSpace A t))^2
    c≤rayleighLower (hilbertCap A hA t) N ∧
      ∀ s, 0<s → s<root (constraintBlockGap B) t c → s ∉ spectrum ℝ (block A B) := by
  let N := B.ker ⊓ primalSpace A B
  let _ := powerThreshold_complete A hA t
  have hD := leadingBlockGap_bound A hA
  have hl := hilbert_cap_two_angles A hA N v hv hm hmt hD
  have hu := (hilbert_cap_profile_bounds A hA N v hv hm hmt hD).2
  have hp := add_pos_of_pos_of_nonneg (mul_pos hm (sq_pos_of_pos hk))
    (mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg (projectionGap N (powerThresholdSpace A t))))
  exact ⟨hl,fun s hs hsr => original_cap_exclusion A B hA v hv (hm.trans_le hmt) hb hp (hl.trans hu) hl hs hsr⟩

omit [CompleteSpace V] in
theorem original_cap_test (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1) {s : ℝ} (hm : 0<leadingBlockGap A)
    (hs : 0<s) (hsb : s<constraintBlockGap B) (hk : 0<projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ) :
    let N := B.ker ⊓ primalSpace A B
    let c := fun t => rayleighLower (hilbertCap A hA t) N
    let m := leadingBlockGap A
    let b := constraintBlockGap B
    (∃ t ∈ Set.Icc m ‖A‖, s≤root b t (c t)) ↔
      (∃ t ∈ Set.Icc (max m s) ‖A‖, s-s^3/b^2≤c t-(s^2/b^2)*t) :=
  hilbert_cap_feasibility A hA _ v hv hm hs hsb hk (leadingBlockGap_bound A hA)

omit [CompleteSpace H] in
private theorem restriction_support_mem (U K : Submodule ℝ H) [U.HasOrthogonalProjection] (L : Submodule ℝ U)
    (hz : Uᗮ≤K) (hr : ∀ x : U, x∈L ↔ (x:H)∈K) (x : U) :
    x∈Lᗮ ↔ (x:H)∈Kᗮ := by
  constructor
  · intro hx y hy
    let w := U.orthogonalProjectionOnto y
    have hw : (w:H)∈K := by
      have h := K.sub_mem hy (hz (Submodule.sub_starProjection_mem_orthogonal (K:=U) y))
      change U.starProjection y∈K
      simpa only [sub_sub_cancel] using h
    exact (U.inner_orthogonalProjectionOnto_eq_of_mem_right x y).symm.trans (hx w ((hr w).mpr hw))
  · intro hx y hy
    exact hx (y:H) ((hr y).mp hy)

omit [CompleteSpace H] in
private theorem restriction_support_values (U K : Submodule ℝ H) [U.HasOrthogonalProjection] (L : Submodule ℝ U)
    (hz : Uᗮ≤K) (hr : ∀ x : U, x∈L ↔ (x:H)∈K) (f : H → ℝ) (g : U → ℝ) (fg : ∀ x : U, g x=f x) :
    {q | ∃ x ∈ Lᗮ, ‖x‖=1 ∧ g x=q}={q | ∃ x ∈ Kᗮ, ‖x‖=1 ∧ f x=q} := by
  ext r
  constructor
  · rintro ⟨x,hx,h1,rfl⟩
    exact ⟨(x:H),(restriction_support_mem U K L hz hr x).mp hx,h1,(fg x).symm⟩
  · rintro ⟨x,hx,h1,rfl⟩
    have hu : x∈U := by
      have h := Submodule.orthogonal_le hz hx
      rwa [Submodule.orthogonal_orthogonal] at h
    let z : U := ⟨x,hu⟩
    exact ⟨z,(restriction_support_mem U K L hz hr z).mpr hx,h1,fg z⟩

/-- Both block constants as actual unit-vector infima are invariant under joint-kernel reduction. -/
theorem original_reduced_block_constants (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) :
    leadingBlockGap (reducedA A B)=leadingBlockGap A ∧
      constraintBlockGap (reducedB A B)=constraintBlockGap B := by
  let U := primalSpace A B
  let R := reducedA A B
  let F := reducedB A B
  let _ : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have hU : Uᗮ=A.ker ⊓ B.ker := Submodule.orthogonal_orthogonal _
  have act (z : U) := reduction_action A B hA.isSymmetric z 0
  have kerA (z : U) : z∈R.ker ↔ (z:H)∈A.ker :=
    ⟨fun h => (act z).1.symm.trans (congrArg Subtype.val (show R z=0 from h)),fun h => Subtype.ext ((act z).1.trans h)⟩
  have kerB (z : U) : z∈F.ker ↔ (z:H)∈B.ker :=
    ⟨fun h => (act z).2.1.symm.trans (congrArg Subtype.val (show F z=0 from h)),fun h => Subtype.ext ((act z).2.1.trans h)⟩
  constructor
  · apply congrArg sInf
    apply restriction_support_values U A.ker R.ker (hU.le.trans inf_le_left) kerA
    intro z
    change inner ℝ (R z:H) (z:H)=inner ℝ (A (z:H)) (z:H)
    rw [(act z).1]
  · apply congrArg sInf
    apply restriction_support_values U B.ker F.ker (hU.le.trans inf_le_right) kerB
    intro z
    exact congrArg norm (act z).2.1

theorem original_openrange_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖=1) (hb : 0<constraintBlockGap B)
    {s t : ℝ} (ht : 0<t) (hs : 0<s) :
    letI := powerThreshold_complete A hA t
    let k := projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t)
    0<k → s<root (constraintBlockGap B) t (t*k^2) → s ∉ spectrum ℝ (block A B) := by
  let U := primalSpace A B
  let R := reducedA A B
  let F := reducedB A B
  let hR : R.IsPositive := load_compression_positive A hA U
  let _ := powerThreshold_complete A hA t
  let _ := powerThreshold_complete R hR t
  let k := projectionGap (B.ker ⊓ U) (powerThresholdSpace A t)
  change 0<k → s<root _ t (t*k^2) → _
  intro hk hsr
  let w : U := ⟨v.val,v.property.2⟩
  let u : F.ker := ⟨w,Subtype.ext ((reduction_action A B hA.isSymmetric w 0).2.1.trans v.property.1)⟩
  apply ((nonzero_reduction A B hA.isSymmetric hs.ne').not).mpr
  have h := hilbert_threshold_single_exclusion R F hR u hv ht hb hs (original_reduced_constraint_bound A B hA)
  change 0<projectionGap F.ker (powerThresholdSpace R t) → s<root _ t (t*(projectionGap F.ker (powerThresholdSpace R t))^2) → _ at h
  have hgap : projectionGap F.ker (powerThresholdSpace R t)=k := original_cut_gap A B hA ht
  rw [hgap] at h
  exact h hk hsr

private theorem support_eq_first_cut {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (T : W →L[ℝ] W) (hT : T.IsPositive) {m : ℝ} (hm : 0<m)
    (hb : ∀ z ∈ T.kerᗮ,m*‖z‖^2 ≤ inner ℝ (T z) z) : powerThresholdSpace T m=T.kerᗮ := by
  apply le_antisymm (powerThreshold_spec T hT hm).1
  apply powerThreshold_maximal T hT hm.le _ _ hb
  intro z _ y hy
  have h : T y=0 := hy
  exact (hT.isSymmetric y z).symm.trans (by change inner ℝ (T y) z=0; rw [h,inner_zero_left])

private theorem equal_projection_gaps {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (N D E : Submodule ℝ W) [D.HasOrthogonalProjection] [E.HasOrthogonalProjection]
      (h : D=E) : projectionGap N D=projectionGap N E := by subst E; rfl

theorem original_support_gap (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) (hm : 0<leadingBlockGap A) :
    projectionGap (reducedB A B).ker (reducedA A B).kerᗮ =
      projectionGap (B.ker ⊓ primalSpace A B) A.kerᗮ := by
  let U := primalSpace A B
  let R := reducedA A B
  let F := reducedB A B
  let hR : R.IsPositive := load_compression_positive A hA U
  let m := leadingBlockGap A
  let _ := powerThreshold_complete A hA m
  let _ := powerThreshold_complete R hR m
  have hbR : ∀ z ∈ R.kerᗮ,m*‖z‖^2 ≤ inner ℝ (R z) z := by
    intro z hz
    rw [show m=leadingBlockGap R from (original_reduced_block_constants A B hA).1.symm]
    exact leadingBlockGap_bound R hR z hz
  exact (equal_projection_gaps F.ker _ _ (support_eq_first_cut R hR hm hbR)).symm.trans
    ((original_cut_gap A B hA hm).trans
      (equal_projection_gaps _ _ _ (support_eq_first_cut A hA hm (leadingBlockGap_bound A hA))))

end Saddle
