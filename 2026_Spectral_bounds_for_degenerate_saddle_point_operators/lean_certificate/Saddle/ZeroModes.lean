import Saddle.ProductInverse
import Saddle.SpectralBridge

namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Extend a bounded map by a scalar zero direction in its domain and codomain. -/
noncomputable def zeroModeMap (T : H →L[ℝ] V) :
    WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (V × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap ∘L
    (T.prodMap (0 : ℝ →L[ℝ] ℝ)) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).toContinuousLinearMap

omit [InnerProductSpace ℝ H] in
private theorem zeroMode_norm (x : H) : ‖WithLp.toLp 2 (x,(0:ℝ))‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem zeroModeMap_apply (T : H →L[ℝ] V) (x : WithLp 2 (H × ℝ)) :
    zeroModeMap T x = WithLp.toLp 2 (T x.fst,(0:ℝ)) := rfl

theorem zeroModeMap_norm (T : H →L[ℝ] V) : ‖zeroModeMap T‖=‖T‖ := by
  apply le_antisymm
  · apply (zeroModeMap T).opNorm_le_bound (norm_nonneg _)
    intro x
    rw [zeroModeMap_apply,zeroMode_norm]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p:=2) H x) (norm_nonneg _))
  · apply T.opNorm_le_bound (norm_nonneg (zeroModeMap T))
    intro x
    have hh := (zeroModeMap T).le_opNorm (WithLp.toLp 2 (x,(0:ℝ)))
    rw [zeroModeMap_apply,zeroMode_norm,zeroMode_norm] at hh
    exact hh

private theorem zeroMode_mem_ker (T : H →L[ℝ] V) (x : WithLp 2 (H × ℝ)) :
    x ∈ (zeroModeMap T).ker ↔ x.fst ∈ T.ker := by
  change WithLp.toLp 2 (T x.fst,(0:ℝ)) = 0 ↔ T x.fst=0
  exact ⟨fun h => congrArg WithLp.fst h,fun h => by rw [h]; rfl⟩

private theorem zeroMode_orthogonal (K : Submodule ℝ H) (Z : Submodule ℝ (WithLp 2 (H × ℝ)))
    (hZ : ∀ z : WithLp 2 (H × ℝ), z∈Z ↔ z.fst∈K) (x : WithLp 2 (H × ℝ)) :
    x∈Zᗮ ↔ x.fst∈Kᗮ ∧ x.snd=0 := by
  constructor
  · intro hx
    constructor
    · intro y hy
      have h := hx (WithLp.toLp 2 (y,(0:ℝ))) ((hZ _).mpr hy)
      change inner ℝ y x.fst + inner ℝ (0:ℝ) x.snd=0 at h
      simpa using h
    · have h := hx (WithLp.toLp 2 ((0:H),(1:ℝ))) ((hZ _).mpr K.zero_mem)
      change inner ℝ (0:H) x.fst + inner ℝ (1:ℝ) x.snd=0 at h
      simpa [Real.inner_apply] using h
  · rintro ⟨hk,hz⟩ y hy
    change inner ℝ y.fst x.fst + inner ℝ y.snd x.snd=0
    rw [hz,inner_zero_right,add_zero]; exact hk _ ((hZ _).mp hy)

private theorem zeroMode_support (T : H →L[ℝ] V) (x : WithLp 2 (H × ℝ)) :
    x∈(zeroModeMap T).kerᗮ ↔ x.fst∈T.kerᗮ ∧ x.snd=0 :=
  zeroMode_orthogonal _ _ (zeroMode_mem_ker T) x

omit [InnerProductSpace ℝ H] in
private theorem zeroMode_norm_first (x : WithLp 2 (H × ℝ)) (hx : x.snd=0) : ‖x‖=‖x.fst‖ := by
  have he : x=WithLp.toLp 2 (x.fst,(0:ℝ)) := congrArg (WithLp.toLp 2) (Prod.ext rfl hx)
  calc ‖x‖ = ‖WithLp.toLp 2 (x.fst,(0:ℝ))‖ := congrArg norm he
       _ = _ := zeroMode_norm _

theorem zeroModeMap_leading_gap (A : H →L[ℝ] H) :
    leadingBlockGap (zeroModeMap A)=leadingBlockGap A := by
  unfold leadingBlockGap
  congr 1
  ext q
  constructor
  · rintro ⟨x,hx,hu,hv⟩
    obtain ⟨hk,hz⟩ := (zeroMode_support A x).mp hx
    rw [zeroMode_norm_first x hz] at hu
    refine ⟨x.fst,hk,hu,?_⟩
    change inner ℝ (A x.fst) x.fst + inner ℝ (0:ℝ) x.snd=q at hv
    simpa using hv
  · rintro ⟨x,hx,hu,hv⟩
    refine ⟨WithLp.toLp 2 (x,(0:ℝ)),(zeroMode_support A _).mpr ⟨hx,rfl⟩,
      (zeroMode_norm x).trans hu,?_⟩
    change inner ℝ (A x) x + inner ℝ (0:ℝ) 0 =q
    simpa using hv

theorem zeroModeMap_constraint_gap (B : H →L[ℝ] V) :
    constraintBlockGap (zeroModeMap B)=constraintBlockGap B := by
  unfold constraintBlockGap
  congr 1
  ext q
  constructor
  · rintro ⟨x,hx,hu,hv⟩
    obtain ⟨hk,hz⟩ := (zeroMode_support B x).mp hx
    rw [zeroMode_norm_first x hz] at hu
    rw [zeroModeMap_apply,zeroMode_norm] at hv
    exact ⟨x.fst,hk,hu,hv⟩
  · rintro ⟨x,hx,hu,hv⟩
    refine ⟨WithLp.toLp 2 (x,(0:ℝ)),(zeroMode_support B _).mpr ⟨hx,rfl⟩,
      (zeroMode_norm x).trans hu,?_⟩
    exact (zeroMode_norm (B x)).trans hv

variable [CompleteSpace H] [CompleteSpace V]

omit [CompleteSpace H] [CompleteSpace V] in
private theorem zeroMode_primal (A : H →L[ℝ] H) (B : H →L[ℝ] V) (x : WithLp 2 (H × ℝ)) :
    x ∈ primalSpace (zeroModeMap A) (zeroModeMap B) ↔ x.fst ∈ primalSpace A B ∧ x.snd=0 := by
  apply zeroMode_orthogonal
  intro z
  exact and_congr (zeroMode_mem_ker A z) (zeroMode_mem_ker B z)

omit [CompleteSpace H] [CompleteSpace V] in
private theorem zeroMode_reduced_kernel (A : H →L[ℝ] H) (B : H →L[ℝ] V) (x : WithLp 2 (H × ℝ)) :
    x ∈ primalSpace (zeroModeMap A) (zeroModeMap B) ⊓ (zeroModeMap B).ker ↔
    x.fst ∈ primalSpace A B ⊓ B.ker ∧ x.snd=0 := by
  constructor
  · rintro ⟨hx,hb⟩
    obtain ⟨hp,hz⟩ := (zeroMode_primal A B x).mp hx
    exact ⟨⟨hp,(zeroMode_mem_ker B x).mp hb⟩,hz⟩
  · rintro ⟨⟨hp,hb⟩,hz⟩
    exact ⟨(zeroMode_primal A B x).mpr ⟨hp,hz⟩,(zeroMode_mem_ker B x).mpr hb⟩

private theorem zeroMode_projection (A : H →L[ℝ] H) (x : WithLp 2 (H × ℝ)) :
    (zeroModeMap A).kerᗮ.starProjection x=WithLp.toLp 2 (A.kerᗮ.starProjection x.fst,(0:ℝ)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (zeroMode_support A _).mpr ⟨(A.kerᗮ.orthogonalProjectionOnto x.fst).property,rfl⟩
  · intro w hw
    obtain ⟨hk,hz⟩ := (zeroMode_support A w).mp hw
    change inner ℝ (x.fst-A.kerᗮ.starProjection x.fst) w.fst + inner ℝ (x.snd-0) w.snd=0
    rw [hz,inner_zero_right,add_zero]
    exact A.kerᗮ.starProjection_inner_eq_zero _ _ hk

omit [CompleteSpace V] in
theorem zeroModeMap_angle (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    projectionGap (primalSpace (zeroModeMap A) (zeroModeMap B) ⊓ (zeroModeMap B).ker) (zeroModeMap A).kerᗮ =
    projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ := by
  unfold projectionGap
  congr 1
  ext q
  constructor
  · rintro ⟨x,hu,hv⟩
    obtain ⟨hn,hz⟩ := (zeroMode_reduced_kernel A B _).mp x.property
    refine ⟨⟨x.val.fst,hn⟩,?_,?_⟩
    · exact (zeroMode_norm_first x.val hz).symm.trans hu
    · rwa [zeroMode_projection,zeroMode_norm] at hv
  · rintro ⟨x,hu,hv⟩
    let v := WithLp.toLp 2 (x.val,(0:ℝ))
    refine ⟨⟨v,(zeroMode_reduced_kernel A B _).mpr ⟨x.property,rfl⟩⟩,(zeroMode_norm x.val).trans hu,?_⟩
    rw [zeroMode_projection,zeroMode_norm]; exact hv

theorem zeroModeMap_adjoint (B : H →L[ℝ] V) :
    (zeroModeMap B).adjoint = zeroModeMap B.adjoint := by
  apply ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr ?_).symm
  intro x y
  change inner ℝ (B.adjoint x.fst) y.fst + inner ℝ (0:ℝ) y.snd =
    inner ℝ x.fst (B y.fst) + inner ℝ x.snd (0:ℝ)
  simp [B.adjoint_inner_left]

theorem zeroModeMap_null_directions (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    (∃ x : WithLp 2 (H × ℝ), x ≠ 0 ∧ x∈(zeroModeMap A).ker ⊓ (zeroModeMap B).ker) ∧
    (∃ y : WithLp 2 (V × ℝ), y ≠ 0 ∧ y∈(zeroModeMap B).adjoint.ker) := by
  constructor
  · exact ⟨WithLp.toLp 2 ((0:H),(1:ℝ)),fun h => one_ne_zero (congrArg WithLp.snd h),
      (zeroMode_mem_ker A _).mpr A.ker.zero_mem,(zeroMode_mem_ker B _).mpr B.ker.zero_mem⟩
  · rw [zeroModeMap_adjoint]
    exact ⟨WithLp.toLp 2 ((0:V),(1:ℝ)),fun h => one_ne_zero (congrArg WithLp.snd h),
      (zeroMode_mem_ker B.adjoint _).mpr B.adjoint.ker.zero_mem⟩

/-- Every nonzero shift has the same spectral status for the original and padded saddle blocks. -/
theorem zeroModeMap_block_spectrum (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    {s : ℝ} (hs : s ≠ 0) :
    s ∈ spectrum ℝ (block (zeroModeMap A) (zeroModeMap B)) ↔ s ∈ spectrum ℝ (block A B) := by
  apply not_iff_not.mp
  rw [spectrum_iff_pencil _ _ hs,spectrum_iff_pencil _ _ hs]
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).toEquiv
  let P := pencil (zeroModeMap A) (zeroModeMap B) s
  let Q := pencil A B s
  let a := -(s^2)
  have hne : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hs)
  have hmap : (e ∘ P) ∘ e.symm = Prod.map Q (fun y : ℝ => a*y) := by
    funext v
    dsimp only [Function.comp_apply,P,pencil]
    rw [zeroModeMap_adjoint]
    apply Prod.ext
    · rfl
    · change s*0+0-s^2*v.2 = -(s^2)*v.2
      ring
  change Function.Bijective P ↔ Function.Bijective Q
  rw [←Equiv.comp_bijective P e,←Equiv.bijective_comp e.symm (e ∘ P),hmap]
  constructor
  · rintro ⟨hi,ho⟩
    constructor
    · intro x y he
      exact congrArg Prod.fst (hi (show Prod.map Q (fun v : ℝ => a*v) (x,0) =
        Prod.map Q (fun v : ℝ => a*v) (y,0) from Prod.ext he rfl))
    · intro x
      obtain ⟨v,hv⟩ := ho (x,0)
      exact ⟨v.1,congrArg Prod.fst hv⟩
  · rintro ⟨hi,ho⟩
    constructor
    · intro x y he
      exact Prod.ext (hi (congrArg Prod.fst he)) (mul_left_cancel₀ hne (congrArg Prod.snd he))
    · rintro ⟨x,y⟩
      obtain ⟨v,hv⟩ := ho x
      refine ⟨(v,y/a),Prod.ext hv ?_⟩
      change a*(y/a)=y
      field_simp

omit [CompleteSpace H] in
theorem zeroModeMap_positive (A : H →L[ℝ] H) (ha : A.IsPositive) : (zeroModeMap A).IsPositive := by
  apply (zeroModeMap A).isPositive_iff.mpr
  constructor
  · intro x y
    change inner ℝ (A x.fst) y.fst + inner ℝ (0:ℝ) y.snd =
      inner ℝ x.fst (A y.fst) + inner ℝ x.snd (0:ℝ)
    simpa using ha.isSymmetric x.fst y.fst
  · intro x
    change 0 ≤ inner ℝ (A x.fst) x.fst + inner ℝ (0:ℝ) x.snd
    simpa using ha.inner_nonneg_left x.fst

private theorem inverse_norm_of_spectrum_transfer
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : (E →L[ℝ] E)ˣ) (v : (F →L[ℝ] F)ˣ) (hu : (u : E →L[ℝ] E).IsSymmetric)
    (ht : ∀ s : ℝ, s ≠ 0 → s ∈ spectrum ℝ (u : E →L[ℝ] E) → s ∈ spectrum ℝ (v : F →L[ℝ] F)) :
    ‖(↑u⁻¹ : E →L[ℝ] E)‖ ≤ ‖(↑v⁻¹ : F →L[ℝ] F)‖ := by
  let S : E →L[ℝ] E := ↑u⁻¹
  let T : E →L[ℝ] E := ↑u
  have TS (x : E) : T (S x)=x := congrArg (fun f : E →L[ℝ] E => f x) u.val_inv
  have hS : S.IsSymmetric := by
    intro x y
    change inner ℝ (S x) y = inner ℝ x (S y)
    calc
      _ = inner ℝ (S x) (T (S y)) := by rw [TS]
      _ = inner ℝ (T (S x)) (S y) := (hu _ _).symm
      _ = _ := by rw [TS]
  by_cases he : ‖S‖=0
  · change ‖S‖ ≤ _
    rw [he]; exact norm_nonneg _
  have hn := lt_of_le_of_ne (norm_nonneg S) (Ne.symm he)
  have step {s : ℝ} (hs : s≠0) (hx : s ∈ spectrum ℝ S) :
      |s| ≤ ‖(↑v⁻¹ : F →L[ℝ] F)‖ := by
    have hspec : s⁻¹ ∈ spectrum ℝ (u : E →L[ℝ] E) :=
      (spectrum.inv_mem_iff (r:=Units.mk0 s hs) (a:=u⁻¹)).mp hx
    simpa using inverse_norm_lower_from_spectral v (inv_ne_zero hs) (ht _ (inv_ne_zero hs) hspec)
  rcases signed_norm_spectral S hS hn with hp|hm
  · simpa only [abs_of_nonneg (norm_nonneg S)] using step he hp
  · simpa only [abs_neg,abs_of_nonneg (norm_nonneg S)] using step (neg_ne_zero.mpr he) hm

private theorem zeroMode_reduced_symmetric (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) : (hilbertBlock (reducedA A B) (reducedB A B)).IsSymmetric := by
  apply hilbertBlock_symmetric
  intro x y
  have hx := (reduction_action A B ha x (0:dualSpace B)).1
  have hy := (reduction_action A B ha y (0:dualSpace B)).1
  change inner ℝ (reducedA A B x:H) (y:H) = inner ℝ (x:H) (reducedA A B y:H)
  rw [hx,hy]; exact ha _ _

/-- Removing or adding independent primal and dual zero modes leaves the actual Penrose norm unchanged.
The two inverse proofs record precisely the closed-range domains of the two Penrose operators. -/
theorem zeroModeMap_pseudoInverse_norm (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
    (hz : Function.Bijective
      (block (reducedA (zeroModeMap A) (zeroModeMap B)) (reducedB (zeroModeMap A) (zeroModeMap B)))) :
    ‖hilbertPseudoInverse (zeroModeMap A) (zeroModeMap B) hz‖=‖hilbertPseudoInverse A B hi‖ := by
  let u := (reducedHilbertUnit A B hi).unit
  let v := (reducedHilbertUnit (zeroModeMap A) (zeroModeMap B) hz).unit
  have hu : (u.val).IsSymmetric := by
    dsimp only [u,IsUnit.unit_spec]; exact zeroMode_reduced_symmetric A B ha.isSymmetric
  have hv : (v.val).IsSymmetric := by
    dsimp only [v,IsUnit.unit_spec]; exact zeroMode_reduced_symmetric _ _ (zeroModeMap_positive A ha).isSymmetric
  have spec (s : ℝ) (hs : s≠0) : s∈spectrum ℝ u.val ↔ s∈spectrum ℝ v.val := by
    simp only [u,v,IsUnit.unit_spec,hilbertBlock_spectrum]
    rw [←nonzero_reduction A B ha.isSymmetric hs,←nonzero_reduction _ _ (zeroModeMap_positive A ha).isSymmetric hs]
    exact (zeroModeMap_block_spectrum A B hs).symm
  rw [pseudoInverse_norm_eq,pseudoInverse_norm_eq]
  exact le_antisymm (inverse_norm_of_spectrum_transfer v u hv (fun s hs => (spec s hs).mpr))
    (inverse_norm_of_spectrum_transfer u v hu (fun s hs => (spec s hs).mp))

/-- Existence of both inverses and equality of their norms follow from the original positive
block data, without an additional solvability hypothesis on the padded example. -/
theorem zeroModeMap_exact_inverse (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hm : 0<leadingBlockGap A) (hb : 0<constraintBlockGap B)
    (hk : 0<projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ) :
    ∃ (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
      (hz : Function.Bijective (block (reducedA (zeroModeMap A) (zeroModeMap B))
        (reducedB (zeroModeMap A) (zeroModeMap B)))),
      ‖hilbertPseudoInverse (zeroModeMap A) (zeroModeMap B) hz‖=‖hilbertPseudoInverse A B hi‖ := by
  obtain ⟨hi,_⟩ := exact_data_pseudoInverse A B ha hm hb hk
  obtain ⟨hz,_⟩ := exact_data_pseudoInverse (zeroModeMap A) (zeroModeMap B) (zeroModeMap_positive A ha)
    (by rwa [zeroModeMap_leading_gap]) (by rwa [zeroModeMap_constraint_gap]) (by rwa [zeroModeMap_angle])
  exact ⟨hi,hz,zeroModeMap_pseudoInverse_norm A B ha hi hz⟩

omit [CompleteSpace H] in
private theorem zeroMode_shift_axis (A : H →L[ℝ] H) (t : ℝ) (x : H) :
    thresholdShift (zeroModeMap A) t (WithLp.toLp 2 (x,(0:ℝ))) =
      WithLp.toLp 2 (thresholdShift A t x,(0:ℝ)) := by
  simp only [thresholdShift,zeroModeMap_norm]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · rfl
  · change (‖A‖+1)⁻¹*((‖A‖+1+t)*0-0)=0
    ring

omit [CompleteSpace H] in
private theorem zeroMode_high_axis (A : H →L[ℝ] H) (t : ℝ) (x : H) :
    WithLp.toLp 2 (x,(0:ℝ)) ∈ powerThresholdSpace (zeroModeMap A) t ↔ x ∈ powerThresholdSpace A t := by
  have iter (n : ℕ) : ((thresholdShift (zeroModeMap A) t)^n) (WithLp.toLp 2 (x,(0:ℝ))) =
      WithLp.toLp 2 (((thresholdShift A t)^n) x,(0:ℝ)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ',mul_apply_eq_comp,ih,zeroMode_shift_axis]
  change (∃ C : ℝ, ∀ n : ℕ, ‖((thresholdShift (zeroModeMap A) t)^n) (WithLp.toLp 2 (x,(0:ℝ)))‖ ≤ C)
    ↔ ∃ C : ℝ, ∀ n : ℕ, ‖((thresholdShift A t)^n) x‖ ≤ C
  simp only [iter,zeroMode_norm]

private theorem zeroMode_high (A : H →L[ℝ] H) (ha : A.IsPositive) {t : ℝ} (ht : 0<t)
    (x : WithLp 2 (H × ℝ)) : x∈powerThresholdSpace (zeroModeMap A) t ↔ x.fst∈powerThresholdSpace A t ∧ x.snd=0 := by
  have eq (h : x.snd=0) : x=WithLp.toLp 2 (x.fst,(0:ℝ)) := congrArg (WithLp.toLp 2) (Prod.ext rfl h)
  constructor
  · intro hx
    have h0 := ((zeroMode_support A x).mp ((powerThreshold_spec _ (zeroModeMap_positive A ha) ht).1 hx)).2
    exact ⟨(zeroMode_high_axis A t x.fst).mp ((eq h0) ▸ hx),h0⟩
  · rintro ⟨hx,hz⟩
    exact (eq hz).symm ▸ (zeroMode_high_axis A t x.fst).mpr hx

omit [CompleteSpace V] in
/-- The second, threshold-specific projection gap is also preserved on the enlarged reduced kernel. -/
theorem zeroModeMap_threshold_gap (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive) {t : ℝ} (ht : 0<t) :
    letI := powerThreshold_complete A ha t
    letI := powerThreshold_complete (zeroModeMap A) (zeroModeMap_positive A ha) t
    projectionGap (primalSpace (zeroModeMap A) (zeroModeMap B) ⊓ (zeroModeMap B).ker)
      (powerThresholdSpace (zeroModeMap A) t) =
    projectionGap (primalSpace A B ⊓ B.ker) (powerThresholdSpace A t) := by
  let E := powerThresholdSpace A t
  let W := powerThresholdSpace (zeroModeMap A) t
  let : CompleteSpace E := powerThreshold_complete A ha t
  let : CompleteSpace W := powerThreshold_complete _ (zeroModeMap_positive A ha) t
  have proj (x : WithLp 2 (H × ℝ)) : W.starProjection x = WithLp.toLp 2 (E.starProjection x.fst,(0:ℝ)) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (zeroMode_high A ha ht _).mpr ⟨(E.orthogonalProjectionOnto x.fst).property,rfl⟩
    · intro w hw
      obtain ⟨hk,hz⟩ := (zeroMode_high A ha ht w).mp hw
      change inner ℝ (x.fst-E.starProjection x.fst) w.fst + inner ℝ (x.snd-0) w.snd=0
      rw [hz,inner_zero_right,add_zero]
      exact E.starProjection_inner_eq_zero _ _ hk
  unfold projectionGap
  congr 1
  ext q
  constructor
  · rintro ⟨x,hu,hv⟩
    obtain ⟨hn,hz⟩ := (zeroMode_reduced_kernel A B _).mp x.property
    refine ⟨⟨x.val.fst,hn⟩,(zeroMode_norm_first x.val hz).symm.trans hu,?_⟩
    change ‖W.starProjection x.val‖=q at hv
    rwa [proj,zeroMode_norm] at hv
  · rintro ⟨x,hu,hv⟩
    let z := WithLp.toLp 2 (x.val,(0:ℝ))
    refine ⟨⟨z,(zeroMode_reduced_kernel A B _).mpr ⟨x.property,rfl⟩⟩,(zeroMode_norm x.val).trans hu,?_⟩
    change ‖W.starProjection z‖=q
    rw [proj,zeroMode_norm]; exact hv

end Saddle
