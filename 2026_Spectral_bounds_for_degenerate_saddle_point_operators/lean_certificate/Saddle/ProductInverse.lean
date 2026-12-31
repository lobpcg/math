import Saddle.Angle
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

namespace Saddle
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a symmetric operator on a real Hilbert space one of the two signed
operator norms is spectral, even when the norm is not attained on a vector. -/
theorem signed_norm_spectral (T : E →L[ℝ] E) (hT : T.IsSymmetric) (hpos : 0 < ‖T‖) :
    ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
  by_contra! h
  let n := ‖T‖
  let U := algebraMap ℝ (E →L[ℝ] E) n
  let W := (U - T) * (U + T)
  have sym (x y : E) : inner ℝ (T x) y = inner ℝ x (T y) := hT x y
  have hi : IsUnit W := by
    refine ((spectrum.notMem_iff.mp h.1).mul ?_)
    simpa only [U,n,map_neg, neg_sub, sub_neg_eq_add, add_comm] using
      (spectrum.notMem_iff.mp h.2).neg
  have form (x : E) : W x = n^2 • x - T (T x) := by
    change n • (n • x + T x) - T (n • x + T x) = _
    rw [smul_add, map_add, map_smul, smul_smul, pow_two]; abel
  have quad (x : E) : inner ℝ (W x) x = n^2*‖x‖^2-‖T x‖^2 := by
    rw [form,inner_sub_left,real_inner_smul_left,sym (T x) x,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hW : W.IsPositive := by
    apply W.isPositive_iff.mpr
    constructor
    · intro x y
      change inner ℝ (W x) y = inner ℝ x (W y)
      rw [form,form,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        sym (T x) y,← sym x (T y)]
    · intro x
      rw [quad,sub_nonneg,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) _
  obtain ⟨e,he,hl⟩ := (positive_bijective_iff_coercive W hW).mp
    (isUnit_iff_bijective.mp hi)
  let c := Real.sqrt (max 0 (n^2-e))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcs : c^2 = max 0 (n^2-e) := Real.sq_sqrt (le_max_left _ _)
  have hcn : c<n := by
    have hm : max 0 (n^2-e) < n^2 := max_lt (sq_pos_of_pos hpos) (by linarith)
    nlinarith only [hcs,hm,hc,hpos]
  have hn : n ≤ c := T.opNorm_le_bound hc (by
    intro x
    have hlx := hl x
    rw [quad] at hlx
    have hcx := mul_le_mul_of_nonneg_right (le_max_right 0 (n^2-e)) (sq_nonneg ‖x‖)
    rw [← hcs] at hcx
    have hsq : ‖T x‖^2 ≤ (c*‖x‖)^2 := by nlinarith only [hlx,hcx]
    exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg _)))
  exact (not_lt_of_ge hn) hcn

/-- An inverse on a real Hilbert space inherits symmetry and its norm is bounded
by the reciprocals of the inner endpoints of the spectrum. -/
theorem inverse_norm_of_spectral_gaps (u : (E →L[ℝ] E)ˣ)
    (hu : (u : E →L[ℝ] E).IsSymmetric) {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hp : ∀ s : ℝ, 0<s → s<r → s ∉ spectrum ℝ (u : E →L[ℝ] E))
    (hn : ∀ s : ℝ, 0<s → s<d → -s ∉ spectrum ℝ (u : E →L[ℝ] E)) :
    ‖(↑u⁻¹ : E →L[ℝ] E)‖ ≤ max r⁻¹ d⁻¹ := by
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
  by_contra! h
  change max r⁻¹ d⁻¹ < ‖S‖ at h
  have hR := lt_of_le_of_lt (le_max_left _ _) h
  have hD := lt_of_le_of_lt (le_max_right _ _) h
  have hs : 0<‖S‖ := lt_trans (inv_pos.mpr hr) hR
  have hr' : ‖S‖⁻¹<r := (inv_lt_comm₀ hs hr).mpr hR
  have hd' : ‖S‖⁻¹<d := (inv_lt_comm₀ hs hd).mpr hD
  rcases signed_norm_spectral S hS hs with hsp|hsn
  · apply hp _ (inv_pos.mpr hs) hr'
    exact (spectrum.inv_mem_iff (r:=Units.mk0 ‖S‖ hs.ne') (a:=u⁻¹)).mp hsp
  · apply hn _ (inv_pos.mpr hs) hd'
    simpa only [Units.val_inv_eq_inv_val,Units.val_mk0, inv_neg,inv_inv] using
      (spectrum.inv_mem_iff (r:=Units.mk0 (-‖S‖) (neg_ne_zero.mpr hs.ne')) (a:=u⁻¹)).mp hsn


variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The original block, now acting in the Hilbert two-norm on the product. -/
noncomputable def hilbertBlock (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    WithLp 2 (H × V) →L[ℝ] WithLp 2 (H × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H V).symm.conjContinuousAlgEquiv (block A B)

theorem hilbertBlock_spectrum (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    spectrum ℝ (hilbertBlock A B) = spectrum ℝ (block A B) :=
  AlgEquiv.spectrum_eq _ _

theorem hilbertBlock_symmetric (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric) :
    (hilbertBlock A B).IsSymmetric := by
  intro x y
  change inner ℝ (A x.fst + B.adjoint x.snd) y.fst + inner ℝ (B x.fst) y.snd =
    inner ℝ x.fst (A y.fst + B.adjoint y.snd) + inner ℝ x.snd (B y.fst)
  rw [inner_add_left,inner_add_right,B.adjoint_inner_left,B.adjoint_inner_right,
    show inner ℝ (A x.fst) y.fst = inner ℝ x.fst (A y.fst) from ha _ _]
  abel

/-- Coordinatewise inclusion of the two reduced spaces in the original norm. -/
noncomputable def restorePair (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (H × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H V).symm.toContinuousLinearMap ∘L
    ((primalSpace A B).subtypeL.prodMap (dualSpace B).subtypeL) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

/-- Orthogonally project both right-hand-side components. -/
noncomputable def restrictPair (A : H →L[ℝ] H) (B : H →L[ℝ] V) :
    WithLp 2 (H × V) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((primalSpace A B).orthogonalProjectionOnto.prodMap (dualSpace B).orthogonalProjectionOnto) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ H V).toContinuousLinearMap

theorem restorePair_norm (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (z : WithLp 2 (primalSpace A B × dualSpace B)) : ‖restorePair A B z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem restrictPair_contracts (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (z : WithLp 2 (H × V)) : ‖restrictPair A B z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((primalSpace A B).norm_orthogonalProjectionOnto_apply_le z.fst) _)
    (pow_le_pow_left₀ (norm_nonneg _) ((dualSpace B).norm_orthogonalProjectionOnto_apply_le z.snd) _)

theorem restrict_restore (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (z : WithLp 2 (primalSpace A B × dualSpace B)) :
    restrictPair A B (restorePair A B z) = z := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr z.fst.property)
  · exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr z.snd.property)

theorem reducedHilbertUnit (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) :
    IsUnit (hilbertBlock (reducedA A B) (reducedB A B)) :=
  (isUnit_iff_bijective.mpr hi).map
    (WithLp.prodContinuousLinearEquiv 2 ℝ (primalSpace A B) (dualSpace B)).symm.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom

/-- Orthogonal extension of the reduced inverse by zero. -/
noncomputable def hilbertPseudoInverse (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) :
    WithLp 2 (H × V) →L[ℝ] WithLp 2 (H × V) :=
  restorePair A B ∘L (↑(reducedHilbertUnit A B hi).unit⁻¹ :
    WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B)) ∘L restrictPair A B

theorem pseudoInverse_norm_eq (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) :
    ‖hilbertPseudoInverse A B hi‖ = ‖(↑(reducedHilbertUnit A B hi).unit⁻¹ :
      WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B))‖ := by
  let S := (↑(reducedHilbertUnit A B hi).unit⁻¹ :
      WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B))
  have formula (x) : ‖hilbertPseudoInverse A B hi x‖ = ‖S (restrictPair A B x)‖ :=
    restorePair_norm A B _
  apply le_antisymm
  · refine (hilbertPseudoInverse A B hi).opNorm_le_bound (norm_nonneg S) fun x => ?_
    rw [formula]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (restrictPair_contracts A B x) (norm_nonneg _))
  · refine S.opNorm_le_bound (norm_nonneg (hilbertPseudoInverse A B hi)) fun x => ?_
    have h := (hilbertPseudoInverse A B hi).le_opNorm (restorePair A B x)
    rwa [formula,restrict_restore,restorePair_norm] at h

theorem hilbertBlock_reduction (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (z : WithLp 2 (H × V)) :
    hilbertBlock A B z =
      restorePair A B (hilbertBlock (reducedA A B) (reducedB A B) (restrictPair A B z)) := by
  let U := primalSpace A B
  let D := dualSpace B
  have : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have hp := Submodule.sub_starProjection_mem_orthogonal (K:=U) z.fst
  change z.fst-U.starProjection z.fst ∈ (A.ker ⊓ B.ker)ᗮᗮ at hp
  rw [Submodule.orthogonal_orthogonal] at hp
  have hq := Submodule.sub_starProjection_mem_orthogonal (K:=D) z.snd
  change z.snd-D.starProjection z.snd ∈ B.adjoint.kerᗮᗮ at hq
  rw [Submodule.orthogonal_orthogonal] at hq
  have hA : A z.fst = A (U.starProjection z.fst) := by
    have h : A (z.fst-U.starProjection z.fst)=0 := hp.1
    rwa [map_sub,sub_eq_zero] at h
  have hB : B z.fst = B (U.starProjection z.fst) := by
    have h : B (z.fst-U.starProjection z.fst)=0 := hp.2
    rwa [map_sub,sub_eq_zero] at h
  have hBt : B.adjoint z.snd = B.adjoint (D.starProjection z.snd) := by
    change B.adjoint (z.snd-D.starProjection z.snd)=0 at hq
    rwa [map_sub,sub_eq_zero] at hq
  let x := U.orthogonalProjectionOnto z.fst
  let y := D.orthogonalProjectionOnto z.snd
  have h := reduction_action A B ha x y
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change A z.fst+B.adjoint z.snd=(reducedA A B x : H)+((reducedB A B).adjoint y : H)
    rw [h.1,h.2.2]; exact congrArg₂ (·+·) hA hBt
  · change B z.fst=(reducedB A B x : V)
    exact hB.trans h.2.1.symm

/-- Multiplication in either order gives the same orthogonal projection. -/
theorem pseudoInverse_projection_identities (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
    (z : WithLp 2 (H × V)) :
    hilbertBlock A B (hilbertPseudoInverse A B hi z) = restorePair A B (restrictPair A B z) ∧
    hilbertPseudoInverse A B hi (hilbertBlock A B z) = restorePair A B (restrictPair A B z) := by
  let u := (reducedHilbertUnit A B hi).unit
  let R := hilbertBlock (reducedA A B) (reducedB A B)
  let S := (↑u⁻¹ : WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B))
  have hu : (u : WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B)) = R :=
    (reducedHilbertUnit A B hi).unit_spec
  have RS (x) : R (S x)=x := by rw [← hu]; exact congrArg (fun f : _ →L[ℝ] _ => f x) u.val_inv
  have SR (x) : S (R x)=x := by rw [← hu]; exact congrArg (fun f : _ →L[ℝ] _ => f x) u.inv_val
  constructor
  · rw [hilbertBlock_reduction A B ha]
    change restorePair A B (R (restrictPair A B (restorePair A B (S (restrictPair A B z))))) = _
    rw [restrict_restore,RS]
  · rw [hilbertBlock_reduction A B ha z]
    change restorePair A B (S (restrictPair A B (restorePair A B (R (restrictPair A B z))))) = _
    rw [restrict_restore,SR]

/-- The inverse estimate for a possibly singular saddle block on the original
Hilbert product, deduced from the two reduced spectral exclusions. -/
theorem pseudoInverse_bound_from_gaps (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
    {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hp : ∀ s : ℝ, 0<s → s<r → s ∉ spectrum ℝ (block (reducedA A B) (reducedB A B)))
    (hn : ∀ s : ℝ, 0<s → s<d → -s ∉ spectrum ℝ (block (reducedA A B) (reducedB A B))) :
    ‖hilbertPseudoInverse A B hi‖ ≤ max r⁻¹ d⁻¹ := by
  rw [pseudoInverse_norm_eq]
  apply inverse_norm_of_spectral_gaps _ _ hr hd
  · intro s hs ht
    rw [IsUnit.unit_spec, hilbertBlock_spectrum]
    exact hp _ hs ht
  · intro s hs ht
    rw [IsUnit.unit_spec, hilbertBlock_spectrum]
    exact hn _ hs ht
  · rw [IsUnit.unit_spec]
    apply hilbertBlock_symmetric
    intro x y
    have hx := (reduction_action A B ha x (0:dualSpace B)).1
    have hy := (reduction_action A B ha y (0:dualSpace B)).1
    change inner ℝ (reducedA A B x:H) (y:H) = inner ℝ (x:H) (reducedA A B y:H)
    rw [hx,hy]; exact ha _ _


/-- The full one-angle pseudoinverse estimate from original-space form bounds.
The constants may be the optimal data or certified lower bounds. -/
theorem one_angle_pseudoInverse (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hc : IsClosed (B.range : Set V)) {m b k : ℝ}
    (hm : 0<m) (hb : 0<b) (hk : 0<k) (hk1 : k≤1)
    (hmA : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hbB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hkN : ∀ x ∈ primalSpace A B, B x=0 → k*‖x‖ ≤ ‖A.kerᗮ.starProjection x‖) :
    ∃ hi : Function.Bijective (block (reducedA A B) (reducedB A B)),
      ‖hilbertPseudoInverse A B hi‖ ≤ max (root b m (m*k^2))⁻¹
        (2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖))⁻¹ ∧
      ∀ s : ℝ, -(2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖)) < s →
        s < root b m (m*k^2) → s ≠ 0 → s ∉ spectrum ℝ (hilbertBlock A B) := by
  let U := primalSpace A B
  let D := A.kerᗮ
  let R := reducedA A B
  let F := reducedB A B
  let C : U →L[ℝ] U := m • (U.orthogonalProjectionOnto ∘L D.starProjection ∘L U.subtypeL)
  have sym (x y : H) : inner ℝ (A x) y = inner ℝ x (A y) := ha.isSymmetric x y
  have act (x : U) := reduction_action A B ha.isSymmetric x (0:dualSpace B)
  have Ri (x y : U) : inner ℝ (R x) y = inner ℝ (A (x:H)) (y:H) := by
    change inner ℝ (R x:H) (y:H) = _
    rw [(act x).1]
  have Rpos : R.IsPositive := by
    apply R.isPositive_iff.mpr
    constructor
    · intro x y
      change inner ℝ (R x:H) (y:H) = inner ℝ (x:H) (R y:H)
      rw [(act x).1,(act y).1]; exact sym _ _
    · intro x; rw [Ri]; exact ha.inner_nonneg_left _
  have Qform (x y : U) : inner ℝ (C x) y = m*inner ℝ (D.starProjection (x:H)) (y:H) := by
    change inner ℝ (m • U.orthogonalProjectionOnto _) y = _
    rw [real_inner_smul_left,U.inner_orthogonalProjectionOnto_eq_of_mem_right]; rfl
  have Qquad (x : U) : inner ℝ (C x) x = m*‖D.starProjection (x:H)‖^2 := by
    rw [Qform,proj_energy]
  have Cpos : C.IsPositive := by
    apply C.isPositive_iff.mpr
    constructor
    · intro x y; change inner ℝ (C x) y=inner ℝ x (C y)
      calc
        _ = m*inner ℝ (D.starProjection (x:H)) (y:H) := Qform _ _
        _ = m*inner ℝ (D.starProjection (y:H)) (x:H) := congrArg (m*·)
          ((D.inner_starProjection_left_eq_right _ _).trans (real_inner_comm _ _))
        _ = inner ℝ (C y) x := (Qform _ _).symm
        _ = _ := real_inner_comm _ _
    · intro x; rw [Qquad]; positivity
  have Ccmp (x : U) : inner ℝ (C x) x ≤ inner ℝ (R x) x := by
    let y := D.starProjection (x:H)
    have hy : y ∈ D := (D.orthogonalProjectionOnto (x:H)).property
    have hz := Submodule.sub_starProjection_mem_orthogonal (K:=D) (x:H)
    change (x:H)-y ∈ A.kerᗮᗮ at hz
    rw [Submodule.orthogonal_orthogonal] at hz
    have hxy : A (x:H)=A y := by
      change A ((x:H)-y)=0 at hz
      rwa [map_sub,sub_eq_zero] at hz
    rw [Qquad,Ri]
    change m*‖y‖^2 ≤ _
    calc
      _ ≤ inner ℝ (A y) y := hmA _ hy
      _ = inner ℝ (A (x:H)) (x:H) := by
        calc
          _ = inner ℝ (A (x:H)) y := by rw [hxy]
          _ = inner ℝ (x:H) (A y) := sym _ _
          _ = _ := by rw [← hxy,real_inner_comm]
  have Cmax (x : U) : inner ℝ (C x) x ≤ m*inner ℝ x x := by
    rw [Qquad,real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D.norm_starProjection_apply_le (x:H)) _) hm.le
  have Cker (x : U) (hx : F x=0) : m*k^2*inner ℝ x x ≤ inner ℝ (C x) x := by
    have he : B (x:H)=0 := (act x).2.1.symm.trans (congrArg Subtype.val hx)
    have h := pow_le_pow_left₀ (mul_nonneg hk.le (norm_nonneg (x:H))) (hkN x x.property he) 2
    rw [mul_pow] at h
    rw [Qquad,real_inner_self_eq_norm_sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h hm.le
  have hclosed : CompleteSpace ↥(A.ker ⊓ B.ker) := (A.isClosed_ker.inter B.isClosed_ker).completeSpace_coe
  have BF (z : U) (hz : z ∈ F.kerᗮ) : b*‖z‖≤‖F z‖ := by
    have hz' : (z:H) ∈ B.kerᗮ := by
      intro v hv
      let w := U.orthogonalProjectionOnto v
      have hdiff := Submodule.sub_starProjection_mem_orthogonal (K:=U) v
      change v-U.starProjection v ∈ (A.ker ⊓ B.ker)ᗮᗮ at hdiff
      rw [Submodule.orthogonal_orthogonal] at hdiff
      have hB : B (v-U.starProjection v)=0 := hdiff.2
      have h0 : B v=0 := hv
      rw [map_sub,h0,zero_sub,neg_eq_zero] at hB
      have hw : F w=0 := Subtype.ext ((act w).2.1.trans hB)
      have hzw := hz w hw
      exact (U.inner_orthogonalProjectionOnto_eq_of_mem_right z v).symm.trans hzw
    have hn := congrArg norm (act z).2.1
    change ‖F z‖ = ‖B (z:H)‖ at hn
    rw [hn]; exact hbB z hz'
  have onto := reduced_onto A B ha.isSymmetric hc
  have hmc : 0<m*k^2 := mul_pos hm (sq_pos_of_pos hk)
  have hcm : m*k^2≤m := by
    nlinarith only [mul_nonneg hm.le (mul_nonneg (sub_nonneg.mpr hk1) (by linarith : 0≤1+k))]
  have hi : Function.Bijective (block R F) := (reduced_invertibility R F Rpos onto hb BF).mpr
    ⟨_,hmc,fun x hx => by simpa only [real_inner_self_eq_norm_sq] using (Cker x hx).trans (Ccmp x)⟩
  let d := 2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖)
  let r := root b m (m*k^2)
  have pos (s : ℝ) (hs : 0<s) (ht : s<r) : s ∉ spectrum ℝ (block R F) :=
    positive_exclusion R C F hb hmc hcm hs ht Cpos Ccmp Cmax Cker BF
  have neg (s : ℝ) (hs : 0<s) (ht : s<d) : -s ∉ spectrum ℝ (block R F) := by
    apply negative_exclusion R F Rpos onto (norm_nonneg A) _ hb BF hs ht
    intro x
    rw [Ri]
    calc
      inner ℝ (A (x:H)) (x:H) ≤ ‖A (x:H)‖*‖(x:H)‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖*‖(x:H)‖)*‖(x:H)‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖*‖x‖^2 := by change _=‖A‖*‖(x:H)‖^2; ring
  refine ⟨hi,pseudoInverse_bound_from_gaps A B ha.isSymmetric hi (root_spec hb hmc hcm).1.1
    (negative_endpoint hb (norm_nonneg A)).1 pos neg,?_⟩
  intro s hsd hsr hnz
  rw [hilbertBlock_spectrum, nonzero_reduction A B ha.isSymmetric hnz]
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · have h₁ : 0 < -s := neg_pos.mpr hneg
    have h₂ : -s < d := neg_lt.mp hsd
    simpa only [neg_neg] using neg (-s) h₁ h₂
  · exact pos s hpos hsr

/-- The two original block constants defined by unit-vector infima in (3.3). -/
noncomputable def leadingBlockGap (A : H →L[ℝ] H) : ℝ :=
  sInf {q : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖=1 ∧ inner ℝ (A x) x=q}

noncomputable def constraintBlockGap (B : H →L[ℝ] V) : ℝ :=
  sInf {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=q}

omit [CompleteSpace H] in
theorem leadingBlockGap_bound (A : H →L[ℝ] H) (ha : A.IsPositive) (x : H) (hx : x ∈ A.kerᗮ) :
    leadingBlockGap A * ‖x‖^2 ≤ inner ℝ (A x) x := by
  by_cases hz : x=0
  · simp [hz]
  let z := ‖x‖⁻¹ • x
  have hn : 0<‖x‖ := norm_pos_iff.mpr hz
  have hzu : ‖z‖=1 := by simp [z,norm_smul,hn.ne']
  let S := {q : ℝ | ∃ v ∈ A.kerᗮ, ‖v‖=1 ∧ inner ℝ (A v) v=q}
  have bd : BddBelow S := ⟨0,by rintro _ ⟨v,_,_,rfl⟩; exact ha.inner_nonneg_left _⟩
  have h := csInf_le bd (show inner ℝ (A z) z ∈ S from ⟨z,A.kerᗮ.smul_mem _ hx,hzu,rfl⟩)
  change leadingBlockGap A ≤ inner ℝ (A (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) at h
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at h
  field_simp [hn.ne'] at h
  nlinarith only [h]

omit [CompleteSpace H] [CompleteSpace V] in
theorem constraintBlockGap_bound (B : H →L[ℝ] V) (x : H) (hx : x ∈ B.kerᗮ) :
    constraintBlockGap B * ‖x‖ ≤ ‖B x‖ := by
  by_cases hz : x=0
  · simp [hz]
  let z := ‖x‖⁻¹ • x
  have hn : 0<‖x‖ := norm_pos_iff.mpr hz
  have hzu : ‖z‖=1 := by simp [z,norm_smul,hn.ne']
  let S := {q : ℝ | ∃ v ∈ B.kerᗮ, ‖v‖=1 ∧ ‖B v‖=q}
  have bd : BddBelow S := ⟨0,by rintro _ ⟨v,_,_,rfl⟩; exact norm_nonneg _⟩
  have h := csInf_le bd (show ‖B z‖ ∈ S from ⟨z,B.kerᗮ.smul_mem _ hx,hzu,rfl⟩)
  change constraintBlockGap B ≤ ‖B (‖x‖⁻¹ • x)‖ at h
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_eq_div] at h
  exact (le_div_iff₀ hn).mp h

omit [CompleteSpace V] in
theorem closed_range_of_constraint_gap (B : H →L[ℝ] V) {b : ℝ} (hb : 0<b)
    (hh : ∀ z ∈ B.kerᗮ, b*‖z‖≤‖B z‖) : IsClosed (B.range : Set V) := by
  let P := B.kerᗮ
  let F := B.comp P.subtypeL
  have hanti : AntilipschitzWith (b⁻¹).toNNReal F := by
    apply F.antilipschitz_of_bound
    intro z
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hb.le),inv_mul_eq_div,le_div_iff₀ hb,mul_comm]
    exact hh _ z.property
  have hr : F.range=B.range := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩; exact ⟨(z:H),rfl⟩
    · rintro _ ⟨z,rfl⟩
      refine ⟨P.orthogonalProjectionOnto z,?_⟩
      have h := Submodule.sub_starProjection_mem_orthogonal (K:=P) z
      change z-P.starProjection z ∈ B.kerᗮᗮ at h
      rw [Submodule.orthogonal_orthogonal] at h
      change B (z-P.starProjection z)=0 at h
      rw [map_sub,sub_eq_zero] at h
      exact h.symm
  rw [← hr]
  exact hanti.isClosed_range F.uniformContinuous

/-- Quantitative part of Theorem 4.2, with the three exact infima and no
assumption that a minimizing vector exists. -/
theorem exact_data_pseudoInverse (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hm : 0<leadingBlockGap A) (hb : 0<constraintBlockGap B)
    (hk : 0<projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ) :
    let m := leadingBlockGap A
    let b := constraintBlockGap B
    let k := projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ
    ∃ hi : Function.Bijective (block (reducedA A B) (reducedB A B)),
      ‖hilbertPseudoInverse A B hi‖ ≤ max (root b m (m*k^2))⁻¹
        (2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖))⁻¹ ∧
      ∀ s : ℝ, -(2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖)) < s →
        s < root b m (m*k^2) → s ≠ 0 → s ∉ spectrum ℝ (hilbertBlock A B) := by
  let N := primalSpace A B ⊓ B.ker
  let D := A.kerᗮ
  have hu : ∃ x : N, ‖x‖=1 := by
    by_contra! h
    have he : {q : ℝ | ∃ z : N, ‖z‖=1 ∧ ‖D.starProjection (z:H)‖=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨z,hz,_⟩
      exact h z hz
    change 0 < projectionGap N D at hk
    rw [projectionGap,he,Real.sInf_empty] at hk
    exact lt_irrefl _ hk
  obtain ⟨x,hx⟩ := hu
  have ka := gap_properties N D x hx
  apply one_angle_pseudoInverse A B ha
    (closed_range_of_constraint_gap B hb (constraintBlockGap_bound B))
    hm hb hk ka.2.1 (leadingBlockGap_bound A ha) (constraintBlockGap_bound B)
  intro z hz hB
  exact ka.2.2 ⟨z,hz,hB⟩


/-- Penrose's four equations characterize the orthogonal extension used here. -/
theorem hilbertPseudoInverse_penrose (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) (hi : Function.Bijective (block (reducedA A B) (reducedB A B))) :
    let T := hilbertBlock A B
    let G := hilbertPseudoInverse A B hi
    T ∘L G ∘L T = T ∧ G ∘L T ∘L G = G ∧ (T ∘L G).IsSymmetric ∧ (G ∘L T).IsSymmetric := by
  let T := hilbertBlock A B
  let G := hilbertPseudoInverse A B hi
  let P := restorePair A B ∘L restrictPair A B
  have ht (x) : T (G x) = P x := (pseudoInverse_projection_identities A B ha hi x).1
  have hg (x) : G (T x) = P x := (pseudoInverse_projection_identities A B ha hi x).2
  have hs : P.IsSymmetric := by
    intro x y
    change inner ℝ ((primalSpace A B).starProjection x.fst) y.fst +
      inner ℝ ((dualSpace B).starProjection x.snd) y.snd =
      inner ℝ x.fst ((primalSpace A B).starProjection y.fst) +
      inner ℝ x.snd ((dualSpace B).starProjection y.snd)
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.inner_starProjection_left_eq_right]
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext; intro x
    change T (G (T x)) = T x
    rw [ht,hilbertBlock_reduction A B ha x]
    exact congrArg (restorePair A B) (restrict_restore A B _)
  · apply ContinuousLinearMap.ext; intro x
    change G (T (G x)) = G x
    rw [hg]
    exact congrArg (restorePair A B) (restrict_restore A B _)
  · intro x y
    change inner ℝ (T (G x)) y = inner ℝ x (T (G y))
    rw [ht,ht]; exact hs x y
  · intro x y
    change inner ℝ (G (T x)) y = inner ℝ x (G (T y))
    rw [hg,hg]; exact hs x y

/-- The same estimate in the original load convention (g,Bf), for every normal
solution whose primal and multiplier components lie in the reduced spaces. -/
theorem mixed_load_norm_bound (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsSymmetric)
    (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
    {C : ℝ} (hc : ‖hilbertPseudoInverse A B hi‖ ≤ C) (g f : H)
    (x : primalSpace A B) (y : dualSpace B)
    (eq₁ : A (x:H) + B.adjoint (y:V) = g) (eq₂ : B (x:H) = B f) :
    Real.sqrt (‖(x:H)‖^2+‖(y:V)‖^2) ≤ C * Real.sqrt (‖g‖^2+‖B f‖^2) := by
  let z := WithLp.toLp 2 (x,y)
  let w := WithLp.toLp 2 (g,B f)
  have he : hilbertBlock A B (restorePair A B z) = w := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext eq₁ eq₂
  have h := (pseudoInverse_projection_identities A B ha hi (restorePair A B z)).2
  rw [he,restrict_restore] at h
  have hl := (hilbertPseudoInverse A B hi).le_opNorm w
  rw [h,restorePair_norm] at hl
  have hz : Real.sqrt (‖(x:H)‖^2+‖(y:V)‖^2)=‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z),WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hw : Real.sqrt (‖g‖^2+‖B f‖^2)=‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w),WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [hz,hw]
  exact hl.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))


/-- A spectral value of an invertible map supplies a reciprocal lower bound on its inverse norm. -/
theorem inverse_norm_lower_from_spectral (u : (E →L[ℝ] E)ˣ) {s : ℝ} (hs : s ≠ 0)
    (hx : s ∈ spectrum ℝ (u : E →L[ℝ] E)) : |s⁻¹| ≤ ‖(↑u⁻¹ : E →L[ℝ] E)‖ := by
  have h : s⁻¹ ∈ spectrum ℝ (↑u⁻¹ : E →L[ℝ] E) :=
    (spectrum.inv_mem_iff (r:=Units.mk0 s hs) (a:=u)).mp hx
  rcases subsingleton_or_nontrivial E with hE|hE
  · simp at h
  · exact spectrum.norm_le_norm_of_mem h

/-- Equality follows if the same reduced operator attains both spectral edges.
Spectral endpoints need not be eigenvalues in this direction. -/
theorem pseudoInverse_equality_at_edges (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) (hi : Function.Bijective (block (reducedA A B) (reducedB A B)))
    {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hp : ∀ s : ℝ, 0<s → s<r → s ∉ spectrum ℝ (block (reducedA A B) (reducedB A B)))
    (hn : ∀ s : ℝ, 0<s → s<d → -s ∉ spectrum ℝ (block (reducedA A B) (reducedB A B)))
    (erp : r ∈ spectrum ℝ (block (reducedA A B) (reducedB A B)))
    (ern : -d ∈ spectrum ℝ (block (reducedA A B) (reducedB A B))) :
    ‖hilbertPseudoInverse A B hi‖ = max r⁻¹ d⁻¹ := by
  apply le_antisymm (pseudoInverse_bound_from_gaps A B ha hi hr hd hp hn)
  rw [pseudoInverse_norm_eq]
  let u := (reducedHilbertUnit A B hi).unit
  have mem {s : ℝ} (hh : s ∈ spectrum ℝ (block (reducedA A B) (reducedB A B))) :
      s ∈ spectrum ℝ (↑u : WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B)) := by
    rw [show (↑u : WithLp 2 (primalSpace A B × dualSpace B) →L[ℝ] WithLp 2 (primalSpace A B × dualSpace B))
      = hilbertBlock (reducedA A B) (reducedB A B) from (reducedHilbertUnit A B hi).unit_spec,
      hilbertBlock_spectrum]
    exact hh
  apply max_le
  · simpa only [abs_of_pos (inv_pos.mpr hr)] using inverse_norm_lower_from_spectral u hr.ne' (mem erp)
  · simpa only [inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hd)] using
      inverse_norm_lower_from_spectral u (neg_ne_zero.mpr hd.ne') (mem ern)

end Saddle

namespace Saddle

/-- Canonical complex Hilbert space of pairs of real vectors, retaining the
two-norm (not the maximum norm). The first component denotes the real part. -/
def HilbertComplexification (E : Type*) := WithLp 2 (E × E)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance complexificationGroup : NormedAddCommGroup (HilbertComplexification E) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (E × E)))
instance complexificationComplete [CompleteSpace E] : CompleteSpace (HilbertComplexification E) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (E × E)))

def complexPair (x y : E) : HilbertComplexification E := WithLp.toLp 2 (x,y)
def realCoordinate (x : HilbertComplexification E) : E := (WithLp.ofLp x).1
def imaginaryCoordinate (x : HilbertComplexification E) : E := (WithLp.ofLp x).2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem complexCoordinates_ext (x y : HilbertComplexification E)
    (hr : realCoordinate x=realCoordinate y) (hi : imaginaryCoordinate x=imaginaryCoordinate y) : x=y :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext hr hi)

omit [InnerProductSpace ℝ E] in
theorem complexCoordinates_add (x y : HilbertComplexification E) :
    realCoordinate (x+y) = realCoordinate x+realCoordinate y ∧
    imaginaryCoordinate (x+y) = imaginaryCoordinate x+imaginaryCoordinate y := ⟨rfl,rfl⟩

def complexMultiply (a : ℂ) (x : HilbertComplexification E) : HilbertComplexification E :=
  complexPair (a.re • realCoordinate x - a.im • imaginaryCoordinate x)
    (a.im • realCoordinate x + a.re • imaginaryCoordinate x)

theorem complexCoordinates_mul (a : ℂ) (x : HilbertComplexification E) :
    realCoordinate (complexMultiply a x) = a.re • realCoordinate x-a.im • imaginaryCoordinate x ∧
    imaginaryCoordinate (complexMultiply a x) = a.im • realCoordinate x+a.re • imaginaryCoordinate x := ⟨rfl,rfl⟩

instance complexificationModule : Module ℂ (HilbertComplexification E) where
  smul := complexMultiply
  one_smul x := by
    change complexMultiply 1 x=x
    apply complexCoordinates_ext <;> simp [(complexCoordinates_mul ..).1,(complexCoordinates_mul ..).2]
  mul_smul a b x := by
    change complexMultiply (a*b) x=complexMultiply a (complexMultiply b x)
    apply complexCoordinates_ext <;>
      simp only [(complexCoordinates_mul ..).1,(complexCoordinates_mul ..).2,Complex.mul_re,Complex.mul_im] <;> module
  smul_zero a := by
    apply complexCoordinates_ext
    · change a.re • (0:E)-a.im • 0=0; simp
    · change a.im • (0:E)+a.re • 0=0; simp
  smul_add a x y := by
    change complexMultiply a (x+y)=complexMultiply a x+complexMultiply a y
    apply complexCoordinates_ext <;>
      simp only [(complexCoordinates_mul ..).1,(complexCoordinates_mul ..).2,
        (complexCoordinates_add ..).1,(complexCoordinates_add ..).2] <;> module
  zero_smul x := by
    apply complexCoordinates_ext
    · change (0:ℝ) • realCoordinate x - (0:ℝ) • imaginaryCoordinate x=0; simp
    · change (0:ℝ) • realCoordinate x + (0:ℝ) • imaginaryCoordinate x=0; simp
  add_smul a b x := by
    change complexMultiply (a+b) x=complexMultiply a x+complexMultiply b x
    apply complexCoordinates_ext <;>
      simp only [(complexCoordinates_mul ..).1,(complexCoordinates_mul ..).2,
        (complexCoordinates_add ..).1,(complexCoordinates_add ..).2,Complex.add_re,Complex.add_im] <;> module

omit [InnerProductSpace ℝ E] in
theorem complexification_norm_sq (x : HilbertComplexification E) :
    ‖x‖^2 = ‖realCoordinate x‖^2+‖imaginaryCoordinate x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

instance complexificationNormedSpace : NormedSpace ℂ (HilbertComplexification E) where
  norm_smul_le a x := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [complexification_norm_sq,mul_pow,complexification_norm_sq]
    change ‖a.re • realCoordinate x - a.im • imaginaryCoordinate x‖^2 +
      ‖a.im • realCoordinate x + a.re • imaginaryCoordinate x‖^2 ≤ _
    rw [norm_sub_sq_real,norm_add_sq_real,Complex.sq_norm,Complex.normSq_apply]
    simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring_nf; rfl

def complexificationInner (x y : HilbertComplexification E) : ℂ :=
  ⟨inner ℝ (realCoordinate x) (realCoordinate y) + inner ℝ (imaginaryCoordinate x) (imaginaryCoordinate y),
   inner ℝ (realCoordinate x) (imaginaryCoordinate y) - inner ℝ (imaginaryCoordinate x) (realCoordinate y)⟩

instance complexificationHilbert : InnerProductSpace ℂ (HilbertComplexification E) where
  inner := complexificationInner
  norm_sq_eq_re_inner x := by
    rw [complexification_norm_sq]; simp [complexificationInner]
  conj_inner_symm x y := by
    apply Complex.ext <;> dsimp [complexificationInner]
    · rw [real_inner_comm (realCoordinate x),real_inner_comm (imaginaryCoordinate x)]
    · rw [real_inner_comm (realCoordinate x),real_inner_comm (imaginaryCoordinate x)]; ring
  add_left x y z := by
    apply Complex.ext <;>
      simp only [complexificationInner,Complex.add_re,Complex.add_im,
        (complexCoordinates_add ..).1,(complexCoordinates_add ..).2,inner_add_left] <;> ring
  smul_left x y a := by
    change complexificationInner (complexMultiply a x) y = (star a)*complexificationInner x y
    apply Complex.ext <;>
      simp only [complexificationInner,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,
        Complex.conj_im,(complexCoordinates_mul ..).1,(complexCoordinates_mul ..).2,
        inner_sub_left, inner_add_left,real_inner_smul_left] <;> ring

/-- Canonical bounded complex-linear extension of a bounded real operator. -/
def complexifiedOperator (T : E →L[ℝ] E) :
    HilbertComplexification E →L[ℂ] HilbertComplexification E :=
  LinearMap.mkContinuous
    { toFun := fun x => complexPair (T (realCoordinate x)) (T (imaginaryCoordinate x))
      map_add' := fun x y => by
        apply complexCoordinates_ext
        · change T (realCoordinate (x+y)) = realCoordinate (_+_)
          rw [(complexCoordinates_add ..).1,(complexCoordinates_add ..).1,map_add]; rfl
        · change T (imaginaryCoordinate (x+y)) = imaginaryCoordinate (_+_)
          rw [(complexCoordinates_add ..).2,(complexCoordinates_add ..).2,map_add]; rfl
      map_smul' := fun a x => by
        apply complexCoordinates_ext
        · change T (a.re • realCoordinate x-a.im • imaginaryCoordinate x) =
            a.re • T (realCoordinate x)-a.im • T (imaginaryCoordinate x)
          simp
        · change T (a.im • realCoordinate x+a.re • imaginaryCoordinate x) =
            a.im • T (realCoordinate x)+a.re • T (imaginaryCoordinate x)
          simp }
    ‖T‖ (fun x => by
      apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [complexification_norm_sq,mul_pow,complexification_norm_sq,mul_add,←mul_pow,←mul_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2))

theorem complexifiedOperator_norm (T : E →L[ℝ] E) : ‖complexifiedOperator T‖ = ‖T‖ := by
  apply le_antisymm
  · apply LinearMap.mkContinuous_norm_le _ (norm_nonneg _)
  · refine T.opNorm_le_bound (norm_nonneg (complexifiedOperator T)) fun x => ?_
    have isom (y : E) : ‖complexPair y 0‖=‖y‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [complexification_norm_sq]; change ‖y‖^2+‖(0:E)‖^2=‖y‖^2; simp
    have h := (complexifiedOperator T).le_opNorm (complexPair x 0)
    change ‖complexPair (T x) (T 0)‖ ≤ _ at h
    rwa [map_zero,isom,isom] at h

theorem complexified_real_shift (T : E →L[ℝ] E) [CompleteSpace E] (s : ℝ) :
    (s:ℂ) ∈ spectrum ℂ (complexifiedOperator T) ↔ s ∈ spectrum ℝ T := by
  apply not_iff_not.mp
  rw [spectrum.notMem_iff,spectrum.notMem_iff,ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  let f := fun x : E => s • x - T x
  have hf : (fun x : HilbertComplexification E =>
      ((algebraMap ℂ _ (s:ℂ) - complexifiedOperator T) : _ →L[ℂ] _) x) =
      fun x => complexPair (f (realCoordinate x)) (f (imaginaryCoordinate x)) := by
    funext x; apply complexCoordinates_ext
    · change s • realCoordinate x-(0:ℝ) • imaginaryCoordinate x-T (realCoordinate x)=s • realCoordinate x-T (realCoordinate x)
      simp
    · change (0:ℝ) • realCoordinate x+s • imaginaryCoordinate x-T (imaginaryCoordinate x)=s • imaginaryCoordinate x-T (imaginaryCoordinate x)
      simp
  change Function.Bijective (fun x : HilbertComplexification E => _) ↔ Function.Bijective f
  rw [hf]
  let e : HilbertComplexification E ≃ E × E := WithLp.equiv 2 _
  let g := fun z : E × E => (f z.1,f z.2)
  change Function.Bijective (e.symm ∘ (g ∘ e)) ↔ Function.Bijective f
  rw [Equiv.comp_bijective,e.bijective_comp]
  exact complex_parts_bijective f

theorem complexifiedOperator_symmetric (T : E →L[ℝ] E) (hT : T.IsSymmetric) :
    (complexifiedOperator T).IsSymmetric := by
  intro x y
  apply Complex.ext
  · change inner ℝ (T _) _ + inner ℝ (T _) _ = inner ℝ _ (T _) + inner ℝ _ (T _)
    exact congrArg₂ (·+·) (hT _ _) (hT _ _)
  · change inner ℝ (T _) _ - inner ℝ (T _) _ = inner ℝ _ (T _) - inner ℝ _ (T _)
    exact congrArg₂ (·-·) (hT _ _) (hT _ _)

theorem complexified_symmetric_spectrum (T : E →L[ℝ] E) [CompleteSpace E] (hT : T.IsSymmetric) :
    spectrum ℂ (complexifiedOperator T) = Complex.ofReal '' spectrum ℝ T := by
  ext z
  constructor
  · intro hz
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (complexifiedOperator_symmetric T hT)
    have he := hs.mem_spectrum_eq_re hz
    refine ⟨z.re,(complexified_real_shift T z.re).mp ?_,he.symm⟩
    rwa [← he]
  · rintro ⟨s,hs,rfl⟩
    exact (complexified_real_shift T s).mpr hs

/-- The complex spectrum convention in §3 specializes to the same spectral
points as the original real saddle block; no nonreal spectrum is discarded. -/
theorem complexified_block_spectrum {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsSymmetric) :
    spectrum ℂ (complexifiedOperator (hilbertBlock A B)) = Complex.ofReal '' spectrum ℝ (block A B) := by
  rw [complexified_symmetric_spectrum _ (hilbertBlock_symmetric A B ha),hilbertBlock_spectrum]


end
end Saddle


namespace Saddle

/-- At positive original leading gap the spectral support and the actual
leading range agree, so the projection used in the angular infimum is D. -/
theorem leading_range_eq_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (ha : A.IsPositive)
    (hm : 0<leadingBlockGap A) : A.range = A.kerᗮ := by
  have lower (z : H) (hz : z ∈ A.kerᗮ) : leadingBlockGap A * ‖z‖ ≤ ‖A z‖ := by
    by_cases h : z=0
    · simp [h]
    apply (le_of_mul_le_mul_right _ (norm_pos_iff.mpr h))
    calc
      leadingBlockGap A * ‖z‖ * ‖z‖ = leadingBlockGap A * ‖z‖^2 := by ring
      _ ≤ inner ℝ (A z) z := leadingBlockGap_bound A ha z hz
      _ ≤ ‖A z‖*‖z‖ := real_inner_le_norm _ _
  have hc := closed_range_of_constraint_gap A hm lower
  rw [A.orthogonal_ker,ha.isSymmetric.clm_adjoint_eq,hc.submodule_topologicalClosure_eq]

/-- Two-sided spectral exclusion in the complexification convention and the
Moore–Penrose bound in the original Hilbert product norm from the exact data. -/
theorem exact_data_complex_enclosure {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (hm : 0<leadingBlockGap A) (hb : 0<constraintBlockGap B)
    (hk : 0<projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ) :
    let m := leadingBlockGap A
    let b := constraintBlockGap B
    let k := projectionGap (primalSpace A B ⊓ B.ker) A.kerᗮ
    let d := 2*b^2/(Real.sqrt (‖A‖^2+4*b^2)+‖A‖)
    let r := root b m (m*k^2)
    ∃ hi : Function.Bijective (block (reducedA A B) (reducedB A B)),
      ‖hilbertPseudoInverse A B hi‖ ≤ max r⁻¹ d⁻¹ ∧
      ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
        z.im=0 ∧ (-d<z.re → z.re<r → z=0) := by
  obtain ⟨hi,hn,hg⟩ := exact_data_pseudoInverse A B ha hm hb hk
  refine ⟨hi,hn,?_⟩
  intro z hz
  rw [complexified_symmetric_spectrum _ (hilbertBlock_symmetric A B ha.isSymmetric)] at hz
  obtain ⟨s,hs,rfl⟩ := hz
  refine ⟨Complex.ofReal_im _,?_⟩
  intro hd hr
  by_contra! he
  exact hg s hd hr (fun h => he (by simp [h])) hs
end Saddle
