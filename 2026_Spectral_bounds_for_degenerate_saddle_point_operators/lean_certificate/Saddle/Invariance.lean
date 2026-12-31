import Saddle.Resolvent

namespace Saddle
open BigOperators ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Hilbert-space subspace invariance and Krylov closure (Section 4.7, Knyazev 1992 Theorem 3.2)
For `A = A_D + ω • D^⊥` where `D` is a closed subspace containing `range A_D`:
1. `Q (D^⊥ (Q d)) = - Q (D^⊥ (P d)) = Q (D (P d))` for all `d ∈ D`.
2. `N_D = closure (Q D)` is invariant under `Q ∘ A` and contains `-Q (A p)` for `p ∈ P = ker(B)^⊥`.
3. `S_D^⊥ = ker(B)^⊥ ⊔ N_D`, where `S_D = ker(B) ⊓ D^⊥`.
4. On `N_D`, the compressed operator `Q ∘ A` satisfies `ω`-uniform spectral bounds `α_D I ≤ Q A ≤ M I`
   for every `0 ≤ ω ≤ M`.
5. The full block saddle operator `block A B` leaves `U_D = S_D^⊥ × ker(B^*)^⊥` invariant, acts as
   `ω • id` on `S_D × {0}`, and keeps every Krylov iterate from `U_D` (in particular `(0, B f)`)
   inside `U_D`, orthogonal to `S_D × {0}`. -/

/-- Orthogonal projection `Q = P_{ker(B)}` onto the constraint kernel `N = ker(B)`. -/
noncomputable def k92Q (B : H →L[ℝ] V) : H →L[ℝ] H :=
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  B.ker.starProjection

/-- Orthogonal projection `P = P_{ker(B)^⊥}` onto `P = ker(B)^⊥`. -/
noncomputable def k92P (B : H →L[ℝ] V) : H →L[ℝ] H :=
  B.kerᗮ.starProjection

/-- Closed reduced primal subspace `N_D = closure (Q D)`. -/
noncomputable def k92ReducedSubspace (B : H →L[ℝ] V) (D : Submodule ℝ H) : Submodule ℝ H :=
  (D.map (k92Q B).toLinearMap).topologicalClosure

/-- Common kernel complement `S_D = ker(B) ⊓ D^⊥`. -/
noncomputable def k92CommonKernel (B : H →L[ℝ] V) (D : Submodule ℝ H) : Submodule ℝ H :=
  B.ker ⊓ Dᗮ

/-- Full-block invariant subspace `U_D = S_D^⊥ × ker(B^*)^⊥ = (P ⊕ closure (Q D)) × V_0`. -/
noncomputable def k92BlockInvariant [CompleteSpace V] (B : H →L[ℝ] V) (D : Submodule ℝ H) :
    Submodule ℝ (H × V) :=
  (k92CommonKernel B D)ᗮ.prod B.adjoint.kerᗮ

omit [CompleteSpace H] in
private theorem starProjection_inner_comm {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    (x y : H) : inner ℝ (K.starProjection x) y = inner ℝ x (K.starProjection y) := by
  have h1 := K.starProjection_inner_eq_zero x (K.starProjection y) (K.orthogonalProjectionOnto y).property
  have h2 := K.starProjection_inner_eq_zero y (K.starProjection x) (K.orthogonalProjectionOnto x).property
  rw [inner_sub_left] at h1 h2
  rw [real_inner_comm (K.starProjection x) y, real_inner_comm (K.starProjection x) (K.starProjection y)] at h2
  linarith

omit [CompleteSpace H] in
private theorem starProjection_add_orthogonal {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    (x : H) : Kᗮ.starProjection x + K.starProjection x = x := by
  have h1 : x - K.starProjection x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have h2 : Kᗮ.starProjection x = x - K.starProjection x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero h1
    intro y hy
    have hsub : x - (x - K.starProjection x) = K.starProjection x := by abel
    rw [hsub]
    exact hy (K.starProjection x) (K.orthogonalProjectionOnto x).property
  rw [h2]; abel

omit [CompleteSpace H] in
private theorem starProjection_comp_orthogonal {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    [Kᗮ.HasOrthogonalProjection] (x : H) : K.starProjection (Kᗮ.starProjection x) = 0 :=
  K.starProjection_apply_eq_zero_iff.mpr (Kᗮ.orthogonalProjectionOnto x).property

/-- Core orthoprojector identity of Knyazev (1992, p. 89):
`Q D^⊥ Q d = -Q D^⊥ P d = Q D P d` for every `d ∈ D`. -/
theorem k92_projector_identity (B : H →L[ℝ] V) (D : Submodule ℝ H) [D.HasOrthogonalProjection]
    {d : H} (hd : d ∈ D) :
    let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
    k92Q B (Dperp (k92Q B d)) = -(k92Q B (Dperp (k92P B d))) ∧
    k92Q B (Dperp (k92Q B d)) = k92Q B (D.starProjection (k92P B d)) := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  intro Dperp
  have hDd : D.starProjection d = d := D.starProjection_eq_self_iff.mpr hd
  have hDperpd : Dperp d = 0 := by change d - D.starProjection d = 0; rw [hDd, sub_self]
  have hQd : k92Q B d = d - k92P B d :=
    eq_sub_of_add_eq' (starProjection_add_orthogonal (K := B.ker) d)
  have hQP : k92Q B (k92P B d) = 0 := starProjection_comp_orthogonal (K := B.ker) d
  have h1 : k92Q B (Dperp (k92Q B d)) = -(k92Q B (Dperp (k92P B d))) := by
    rw [hQd, map_sub, hDperpd, zero_sub, map_neg]
  have h2 : k92Q B (Dperp (k92Q B d)) = k92Q B (D.starProjection (k92P B d)) := by
    rw [h1]
    change -(k92Q B (k92P B d - D.starProjection (k92P B d))) = k92Q B (D.starProjection (k92P B d))
    rw [map_sub, hQP, zero_sub, neg_neg]
  exact ⟨h1, h2⟩

theorem k92_Dperp_P_eq (B : H →L[ℝ] V) (D : Submodule ℝ H) [D.HasOrthogonalProjection]
    {x : H} (hx : x ∈ B.kerᗮ) :
    let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
    k92Q B (Dperp x) = -(k92Q B (D.starProjection x)) := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  intro Dperp
  have hQx : k92Q B x = 0 := B.ker.starProjection_apply_eq_zero_iff.mpr hx
  change k92Q B (x - D.starProjection x) = -(k92Q B (D.starProjection x))
  rw [map_sub, hQx, zero_sub]

theorem k92_ND_le_ker (B : H →L[ℝ] V) (D : Submodule ℝ H) :
    k92ReducedSubspace B D ≤ B.ker := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  unfold k92ReducedSubspace
  refine Submodule.topologicalClosure_minimal _ ?_ B.isClosed_ker
  rintro _ ⟨d, _, rfl⟩
  exact (B.ker.orthogonalProjectionOnto d).property

theorem k92_commonKernel_eq_inf_ND_orth (B : H →L[ℝ] V) (D : Submodule ℝ H) :
    k92CommonKernel B D = B.ker ⊓ (k92ReducedSubspace B D)ᗮ := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  ext z
  simp only [k92CommonKernel, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hzker, hzD⟩
    refine ⟨hzker, ?_⟩
    have hcl : IsClosed {w : H | inner ℝ w z = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (D.map (k92Q B).toLinearMap : Set H) ⊆ {w : H | inner ℝ w z = 0} := by
      rintro _ ⟨d, hd, rfl⟩
      change inner ℝ (B.ker.starProjection d) z = 0
      rw [starProjection_inner_comm d z, B.ker.starProjection_eq_self_iff.mpr hzker]
      exact hzD d hd
    intro w hw
    exact closure_minimal hsub hcl hw
  · rintro ⟨hzker, hzN⟩
    refine ⟨hzker, fun d hd => ?_⟩
    have hQd : k92Q B d ∈ k92ReducedSubspace B D :=
      Submodule.le_topologicalClosure _ ⟨d, hd, rfl⟩
    have h0 := hzN (k92Q B d) hQd
    change inner ℝ (B.ker.starProjection d) z = 0 at h0
    rw [starProjection_inner_comm d z, B.ker.starProjection_eq_self_iff.mpr hzker] at h0
    exact h0

/-- Exact orthogonal decomposition `S_D^⊥ = ker(B)^⊥ ⊔ closure (Q D)`. -/
theorem k92_UH_eq_sup (B : H →L[ℝ] V) (D : Submodule ℝ H) :
    (k92CommonKernel B D)ᗮ = B.kerᗮ ⊔ k92ReducedSubspace B D := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  have : CompleteSpace (k92ReducedSubspace B D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let ND := k92ReducedSubspace B D
  apply le_antisymm
  · intro x hx
    let r : H := k92Q B x - ND.starProjection (k92Q B x)
    have hPx : k92P B x ∈ (k92CommonKernel B D)ᗮ :=
      Submodule.orthogonal_le inf_le_left (B.kerᗮ.orthogonalProjectionOnto x).property
    have hNDle : ND ≤ (k92CommonKernel B D)ᗮ := by
      rw [k92_commonKernel_eq_inf_ND_orth]
      exact (Submodule.le_orthogonal_orthogonal ND).trans (Submodule.orthogonal_le inf_le_right)
    have hQx_orth : k92Q B x ∈ (k92CommonKernel B D)ᗮ := by
      have heq : k92Q B x = x - k92P B x :=
        eq_sub_of_add_eq' (starProjection_add_orthogonal (K := B.ker) x)
      rw [heq]; exact Submodule.sub_mem _ hx hPx
    have hr_orth : r ∈ (k92CommonKernel B D)ᗮ :=
      Submodule.sub_mem _ hQx_orth (hNDle (ND.orthogonalProjectionOnto (k92Q B x)).property)
    have hr_ker : r ∈ B.ker :=
      Submodule.sub_mem _ (B.ker.orthogonalProjectionOnto x).property
        (k92_ND_le_ker B D (ND.orthogonalProjectionOnto (k92Q B x)).property)
    have hr_NDorth : r ∈ NDᗮ := Submodule.sub_starProjection_mem_orthogonal (K := ND) (k92Q B x)
    have hr_SD : r ∈ k92CommonKernel B D := by
      rw [k92_commonKernel_eq_inf_ND_orth]; exact ⟨hr_ker, hr_NDorth⟩
    have hr0 : r = 0 := inner_self_eq_zero.mp (hr_orth r hr_SD)
    have hQx_ND : k92Q B x ∈ ND := by
      have heq : k92Q B x = ND.starProjection (k92Q B x) := sub_eq_zero.mp hr0
      rw [heq]; exact (ND.orthogonalProjectionOnto (k92Q B x)).property
    have hx_split : x = k92P B x + k92Q B x :=
      (starProjection_add_orthogonal (K := B.ker) x).symm
    rw [hx_split]
    exact Submodule.add_mem_sup (B.kerᗮ.orthogonalProjectionOnto x).property hQx_ND
  · refine sup_le (Submodule.orthogonal_le inf_le_left) ?_
    rw [k92_commonKernel_eq_inf_ND_orth]
    exact (Submodule.le_orthogonal_orthogonal ND).trans (Submodule.orthogonal_le inf_le_right)

/-- Compressed invariance (Knyazev 1992, Theorem 3.2): for `A = A_D + ω D^⊥` with `range A_D ⊆ D`,
`Q (A x) ∈ closure (Q D)` for every `x ∈ S_D^⊥ = ker(B)^⊥ ⊔ closure (Q D)`. -/
theorem k92_compressed_invariant (A_D : H →L[ℝ] H) (B : H →L[ℝ] V) (D : Submodule ℝ H)
    [D.HasOrthogonalProjection] (hAD : ∀ x, A_D x ∈ D) (ω : ℝ)
    {x : H} (hx : x ∈ (k92CommonKernel B D)ᗮ) :
    let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
    k92Q B ((A_D + ω • Dperp) x) ∈ k92ReducedSubspace B D := by
  intro Dperp
  rw [k92_UH_eq_sup] at hx
  obtain ⟨xP, hxP, xN, hxN, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : k92Q B (A_D (xP + xN)) ∈ k92ReducedSubspace B D :=
    Submodule.le_topologicalClosure _ ⟨A_D (xP + xN), hAD _, rfl⟩
  have h2 : k92Q B (Dperp xP) ∈ k92ReducedSubspace B D := by
    rw [k92_Dperp_P_eq B D hxP]
    exact Submodule.neg_mem _ (Submodule.le_topologicalClosure _
      ⟨D.starProjection xP, (D.orthogonalProjectionOnto xP).property, rfl⟩)
  have h3 : k92Q B (Dperp xN) ∈ k92ReducedSubspace B D := by
    let f : H →L[ℝ] H := (k92Q B).comp Dperp
    have hcl : IsClosed (f ⁻¹' (k92ReducedSubspace B D : Set H)) :=
      (Submodule.isClosed_topologicalClosure _).preimage f.continuous
    have hsub : (D.map (k92Q B).toLinearMap : Set H) ⊆ f ⁻¹' (k92ReducedSubspace B D : Set H) := by
      rintro _ ⟨d, hd, rfl⟩
      change k92Q B (Dperp (k92Q B d)) ∈ k92ReducedSubspace B D
      rw [(k92_projector_identity B D hd).2]
      exact Submodule.le_topologicalClosure _
        ⟨D.starProjection (k92P B d), (D.orthogonalProjectionOnto _).property, rfl⟩
    exact closure_minimal hsub hcl hxN
  have h23 : k92Q B (Dperp (xP + xN)) ∈ k92ReducedSubspace B D := by
    rw [map_add, map_add]
    exact Submodule.add_mem _ h2 h3
  change k92Q B (A_D (xP + xN) + ω • Dperp (xP + xN)) ∈ k92ReducedSubspace B D
  rw [map_add, map_smul]
  exact Submodule.add_mem _ h1 (Submodule.smul_mem _ ω h23)

/-- Immediate consequences of compressed invariance: `N_D` is invariant under `Q ∘ A`
and contains `-Q (A p)` for every `p ∈ P = ker(B)^⊥`. -/
theorem k92_ND_invariant_and_rhs (A_D : H →L[ℝ] H) (B : H →L[ℝ] V) (D : Submodule ℝ H)
    [D.HasOrthogonalProjection] (hAD : ∀ x, A_D x ∈ D) (ω : ℝ) :
    let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
    (∀ v ∈ k92ReducedSubspace B D, k92Q B (A v) ∈ k92ReducedSubspace B D) ∧
    (∀ p ∈ B.kerᗮ, -(k92Q B (A p)) ∈ k92ReducedSubspace B D) := by
  intro A
  constructor
  · intro v hv
    have hvU : v ∈ (k92CommonKernel B D)ᗮ := by
      rw [k92_UH_eq_sup]; exact Submodule.mem_sup_right hv
    exact k92_compressed_invariant A_D B D hAD ω hvU
  · intro p hp
    have hpU : p ∈ (k92CommonKernel B D)ᗮ := by
      rw [k92_UH_eq_sup]; exact Submodule.mem_sup_left hp
    exact Submodule.neg_mem _ (k92_compressed_invariant A_D B D hAD ω hpU)

omit [CompleteSpace H] in
private theorem symm_range_le_annihilates_orth {A_D : H →L[ℝ] H} {D : Submodule ℝ H}
    (hSym : A_D.IsSymmetric) (hAD : ∀ x, A_D x ∈ D) {z : H} (hz : z ∈ Dᗮ) :
    A_D z = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [show inner ℝ (A_D z) w = inner ℝ z (A_D w) from hSym z w, inner_zero_left, real_inner_comm]
  exact hz (A_D w) (hAD w)

/-- Uniform `ω`-independent compressed spectral bounds on `N_D` (Knyazev 1992, Theorem 3.2):
for `0 ≤ ω ≤ M`, `α_D ‖v‖^2 ≤ ⟪Q A v, v⟫ ≤ M ‖v‖^2` for all `v ∈ N_D`. -/
theorem k92_compressed_uniform_bounds (A_D : H →L[ℝ] H) (B : H →L[ℝ] V) (D : Submodule ℝ H)
    [D.HasOrthogonalProjection] (hSym : A_D.IsSymmetric) (hAD : ∀ x, A_D x ∈ D)
    {α_D M ω : ℝ} (hω0 : 0 ≤ ω) (hωM : ω ≤ M)
    (hupper : ∀ x, inner ℝ (A_D x) x ≤ M * ‖x‖ ^ 2)
    (hcoerc : ∀ v ∈ k92ReducedSubspace B D, α_D * ‖v‖ ^ 2 ≤ inner ℝ (A_D v) v)
    {v : H} (hv : v ∈ k92ReducedSubspace B D) :
    let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
    α_D * ‖v‖ ^ 2 ≤ inner ℝ (k92Q B (A v)) v ∧ inner ℝ (k92Q B (A v)) v ≤ M * ‖v‖ ^ 2 := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  intro A
  let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
  have hvker : v ∈ B.ker := k92_ND_le_ker B D hv
  have hQv : k92Q B v = v := B.ker.starProjection_eq_self_iff.mpr hvker
  have hQinner : inner ℝ (k92Q B (A v)) v = inner ℝ (A v) v := by
    change inner ℝ (B.ker.starProjection (A v)) v = inner ℝ (A v) v
    rw [starProjection_inner_comm (A v) v, B.ker.starProjection_eq_self_iff.mpr hvker]
  have h0 : inner ℝ (D.starProjection v) (Dperp v) = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal (K := D) v) _
      (D.orthogonalProjectionOnto v).property
  have h0' : inner ℝ (Dperp v) (D.starProjection v) = 0 := by
    rw [real_inner_comm]; exact h0
  have hsplit : v = D.starProjection v + Dperp v := by
    change v = D.starProjection v + (v - D.starProjection v); abel
  have hDperp_inner : inner ℝ (Dperp v) v = ‖Dperp v‖ ^ 2 := by
    conv_lhs => rhs; rw [hsplit]
    rw [inner_add_right, h0', zero_add, real_inner_self_eq_norm_sq]
  have hAv_eq : inner ℝ (A v) v = inner ℝ (A_D v) v + ω * ‖Dperp v‖ ^ 2 := by
    change inner ℝ (A_D v + ω • Dperp v) v = _
    rw [inner_add_left, real_inner_smul_left, hDperp_inner]
  have hAD_proj : inner ℝ (A_D v) v = inner ℝ (A_D (D.starProjection v)) (D.starProjection v) := by
    have hDv : A_D (Dperp v) = 0 :=
      symm_range_le_annihilates_orth hSym hAD (Submodule.sub_starProjection_mem_orthogonal v)
    have hADv : A_D v = A_D (D.starProjection v) := by
      conv_lhs => rw [hsplit]
      rw [map_add, hDv, add_zero]
    rw [hADv]
    conv_lhs => rhs; rw [hsplit]
    rw [inner_add_right]
    have hAD0 : inner ℝ (A_D (D.starProjection v)) (Dperp v) = 0 :=
      (Submodule.sub_starProjection_mem_orthogonal (K := D) v) _ (hAD _)
    rw [hAD0, add_zero]
  have hpyth : ‖D.starProjection v‖ ^ 2 + ‖Dperp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := v)]
    conv_rhs => rw [hsplit]
    rw [inner_add_left, inner_add_right, inner_add_right, h0, h0',
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hQinner, hAv_eq]
  constructor
  · have hnon : 0 ≤ ω * ‖Dperp v‖ ^ 2 := mul_nonneg hω0 (sq_nonneg _)
    linarith [hcoerc v hv]
  · have hupD := hupper (D.starProjection v)
    have hupP : ω * ‖Dperp v‖ ^ 2 ≤ M * ‖Dperp v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hωM (sq_nonneg _)
    nlinarith [hAD_proj, hupD, hupP, hpyth]

/-- Full-block invariance lift (Section 4.7): `U_D = S_D^⊥ × ker(B^*)^⊥` is invariant under
`block (A_D + ω D^⊥) B`, while on the orthogonal complement `S_D × {0}` the block operator
acts as exact scalar multiplication `ω • (z, 0)`. -/
theorem k92_block_invariant_and_complement [CompleteSpace V] (A_D : H →L[ℝ] H) (B : H →L[ℝ] V)
    (D : Submodule ℝ H) [D.HasOrthogonalProjection] (hSym : A_D.IsSymmetric)
    (hAD : ∀ x, A_D x ∈ D) (ω : ℝ) :
    let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
    (∀ u ∈ k92BlockInvariant B D, block A B u ∈ k92BlockInvariant B D) ∧
    (∀ z ∈ k92CommonKernel B D, block A B (z, (0 : V)) = ω • (z, (0 : V))) := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  intro A
  constructor
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    constructor
    · change A x + B.adjoint y ∈ (k92CommonKernel B D)ᗮ
      have hBy : B.adjoint y ∈ (k92CommonKernel B D)ᗮ := by
        rw [k92_UH_eq_sup]
        apply Submodule.mem_sup_left
        intro w hw
        change inner ℝ w (B.adjoint y) = 0
        have hBw : B w = 0 := hw
        rw [real_inner_comm, B.adjoint_inner_left, hBw, inner_zero_right]
      have hAx : A x ∈ (k92CommonKernel B D)ᗮ := by
        have hsplit : A x = k92P B (A x) + k92Q B (A x) :=
          (starProjection_add_orthogonal (K := B.ker) (A x)).symm
        rw [hsplit, k92_UH_eq_sup]
        exact Submodule.add_mem_sup (B.kerᗮ.orthogonalProjectionOnto (A x)).property
          (k92_compressed_invariant A_D B D hAD ω hx)
      exact Submodule.add_mem _ hAx hBy
    · change B x ∈ B.adjoint.kerᗮ
      intro w hw
      have hBw : B.adjoint w = 0 := hw
      rw [← B.adjoint_inner_left, hBw, inner_zero_left]
  · intro z ⟨hzker, hzD⟩
    have hADz : A_D z = 0 := symm_range_le_annihilates_orth hSym hAD hzD
    have hDz : D.starProjection z = 0 := D.starProjection_apply_eq_zero_iff.mpr hzD
    have hBz : B z = 0 := hzker
    apply Prod.ext
    · change A z + B.adjoint 0 = ω • z
      simp [A, hADz, hDz]
    · change B z = ω • (0 : V)
      simp [hBz]

/-- Exact Krylov invariance in `U_D` (Section 4.7): for any load `r0 ∈ U_D` (in particular
the pure-constraint load `(0, B f)` for `g = 0`), every power `K^n r0` and every finite Krylov
linear combination remains in `U_D` and has primal component orthogonal to `S_D`. -/
theorem k92_krylov_invariant [CompleteSpace V] (A_D : H →L[ℝ] H) (B : H →L[ℝ] V)
    (D : Submodule ℝ H) [D.HasOrthogonalProjection] (hSym : A_D.IsSymmetric)
    (hAD : ∀ x, A_D x ∈ D) (ω : ℝ) :
    let K := block (A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)) B
    (∀ f : H, ((0 : H), B f) ∈ k92BlockInvariant B D) ∧
    (∀ (r0 : H × V), r0 ∈ k92BlockInvariant B D →
      ∀ (m : ℕ) (c : ℕ → ℝ),
        (∑ j ∈ Finset.range m, c j • (K ^ j) r0) ∈ k92BlockInvariant B D) := by
  intro K
  have hinv := (k92_block_invariant_and_complement A_D B D hSym hAD ω).1
  have hpow : ∀ (n : ℕ) {u : H × V}, u ∈ k92BlockInvariant B D →
      (K ^ n) u ∈ k92BlockInvariant B D := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      have heq : (K ^ (n + 1)) u = K ((K ^ n) u) := by
        rw [pow_succ']; rfl
      rw [heq]
      exact hinv _ (ih hu)
  constructor
  · intro f
    refine ⟨Submodule.zero_mem _, ?_⟩
    intro w hw
    have hBw : B.adjoint w = 0 := hw
    rw [← B.adjoint_inner_left, hBw, inner_zero_left]
  · intro r0 hr0 m c
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ (c j) (hpow j hr0))

/-- Exact projected Richardson error contraction on `N_D` (Knyazev 1992, Theorem 3.2, eq. (3.2)):
for `0 < α_D ≤ M`, `0 ≤ ω ≤ M`, and step size `τ = 1 / M`, every error vector `e ∈ N_D`
contracts by `1 - α_D / M`, independent of `ω`. -/
theorem k92_richardson_contraction (A_D : H →L[ℝ] H) (B : H →L[ℝ] V) (D : Submodule ℝ H)
    [D.HasOrthogonalProjection] (hSym : A_D.IsSymmetric) (hAD : ∀ x, A_D x ∈ D)
    {α_D M ω : ℝ} (hα : 0 < α_D) (hαM : α_D ≤ M) (hω0 : 0 ≤ ω) (hωM : ω ≤ M)
    (hupper : ∀ x, inner ℝ (A_D x) x ≤ M * ‖x‖ ^ 2)
    (hcoerc : ∀ v ∈ k92ReducedSubspace B D, α_D * ‖v‖ ^ 2 ≤ inner ℝ (A_D v) v)
    {e : H} (he : e ∈ k92ReducedSubspace B D) :
    let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
    ‖e - (1 / M) • k92Q B (A e)‖ ≤ (1 - α_D / M) * ‖e‖ := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  intro A
  have hMpos : 0 < M := lt_of_lt_of_le hα hαM
  let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
  let S : H →L[ℝ] H := M • ContinuousLinearMap.id ℝ H - (k92Q B).comp A
  have hS_mem : ∀ u ∈ k92ReducedSubspace B D, S u ∈ k92ReducedSubspace B D := by
    intro u hu
    have hQA := (k92_ND_invariant_and_rhs A_D B D hAD ω).1 u hu
    exact Submodule.sub_mem _ (Submodule.smul_mem _ M hu) hQA
  have hA_sym : A.IsSymmetric := by
    intro x y
    change inner ℝ (A_D x + ω • (x - D.starProjection x)) y =
      inner ℝ x (A_D y + ω • (y - D.starProjection y))
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right,
      show inner ℝ (A_D x) y = inner ℝ x (A_D y) from hSym x y,
      starProjection_inner_comm x y]
  have hS_sym : ∀ u ∈ k92ReducedSubspace B D, ∀ v ∈ k92ReducedSubspace B D,
      inner ℝ (S u) v = inner ℝ u (S v) := by
    intro u hu v hv
    have huker : u ∈ B.ker := k92_ND_le_ker B D hu
    have hvker : v ∈ B.ker := k92_ND_le_ker B D hv
    change inner ℝ (M • u - k92Q B (A u)) v = inner ℝ u (M • v - k92Q B (A v))
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have h1 : inner ℝ (k92Q B (A u)) v = inner ℝ (A u) v := by
      change inner ℝ (B.ker.starProjection (A u)) v = inner ℝ (A u) v
      rw [starProjection_inner_comm (A u) v, B.ker.starProjection_eq_self_iff.mpr hvker]
    have h2 : inner ℝ u (k92Q B (A v)) = inner ℝ u (A v) := by
      change inner ℝ u (B.ker.starProjection (A v)) = inner ℝ u (A v)
      rw [← starProjection_inner_comm u (A v), B.ker.starProjection_eq_self_iff.mpr huker]
    rw [h1, h2, show inner ℝ (A u) v = inner ℝ u (A v) from hA_sym u v]
  have hS_bounds : ∀ u ∈ k92ReducedSubspace B D,
      0 ≤ inner ℝ (S u) u ∧ inner ℝ (S u) u ≤ (M - α_D) * ‖u‖ ^ 2 := by
    intro u hu
    have hbnd := k92_compressed_uniform_bounds A_D B D hSym hAD hω0 hωM hupper hcoerc hu
    have hSu : inner ℝ (S u) u = M * ‖u‖ ^ 2 - inner ℝ (k92Q B (A u)) u := by
      change inner ℝ (M • u - k92Q B (A u)) u = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hSu]
    constructor <;> nlinarith [hbnd.1, hbnd.2]
  have hSe_mem : S e ∈ k92ReducedSubspace B D := hS_mem e he
  have hSe_norm_sq : ‖S e‖ ^ 2 ≤ (M - α_D) ^ 2 * ‖e‖ ^ 2 := by
    by_cases hEq : M - α_D = 0
    · have h0 : ∀ u ∈ k92ReducedSubspace B D, inner ℝ (S u) u = 0 := fun u hu => by
        have hb := hS_bounds u hu
        rw [hEq, zero_mul] at hb
        linarith
      have hnon : 0 ≤ inner ℝ (S (e - S e)) (e - S e) :=
        (hS_bounds _ (Submodule.sub_mem _ he hSe_mem)).1
      have hexp : inner ℝ (S (e - S e)) (e - S e) =
          inner ℝ (S e) e - 2 * ‖S e‖ ^ 2 + inner ℝ (S (S e)) (S e) := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
          hS_sym (S e) hSe_mem e he, real_inner_comm (S e) (S e), real_inner_self_eq_norm_sq]
        ring
      rw [hexp, h0 e he, h0 (S e) hSe_mem] at hnon
      rw [hEq]; nlinarith [sq_nonneg ‖S e‖]
    · have hcpos : 0 < M - α_D := lt_of_le_of_ne (sub_nonneg.mpr hαM) (Ne.symm hEq)
      let c := M - α_D
      let y := S e
      have hy : y ∈ k92ReducedSubspace B D := hSe_mem
      have hcomb : e - (1 / c) • y ∈ k92ReducedSubspace B D :=
        Submodule.sub_mem _ he (Submodule.smul_mem _ (1 / c) hy)
      have hnon : 0 ≤ inner ℝ (S (e - (1 / c) • y)) (e - (1 / c) • y) := (hS_bounds _ hcomb).1
      have hcne : c ≠ 0 := hcpos.ne'
      have hexp : inner ℝ (S (e - (1 / c) • y)) (e - (1 / c) • y) =
          inner ℝ (S e) e - (2 / c) * ‖y‖ ^ 2 + (1 / c ^ 2) * inner ℝ (S y) y := by
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hS_sym y hy e he]
        have hsy : inner ℝ y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
        rw [show inner ℝ y (S e) = ‖y‖ ^ 2 from hsy]
        ring
      have hSy_up : inner ℝ (S y) y ≤ c * ‖y‖ ^ 2 := (hS_bounds y hy).2
      have hSe_up : inner ℝ (S e) e ≤ c * ‖e‖ ^ 2 := (hS_bounds e he).2
      have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
      have hmul : (1 / c ^ 2) * inner ℝ (S y) y ≤ (1 / c) * ‖y‖ ^ 2 := by
        have h1 : (1 / c ^ 2) * inner ℝ (S y) y ≤ (1 / c ^ 2) * (c * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hSy_up (le_of_lt (one_div_pos.mpr hc2pos))
        have h2 : (1 / c ^ 2) * (c * ‖y‖ ^ 2) = (1 / c) * ‖y‖ ^ 2 := by
          field_simp [hcne]
        linarith
      have h21 : 2 / c * ‖y‖ ^ 2 = 2 * (1 / c * ‖y‖ ^ 2) := by ring
      have hkey : (1 / c) * ‖y‖ ^ 2 ≤ inner ℝ (S e) e := by linarith
      have hstep : ‖y‖ ^ 2 ≤ c * inner ℝ (S e) e := by
        have h1 := mul_le_mul_of_nonneg_left hkey hcpos.le
        have h2 : c * ((1 / c) * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by field_simp [hcne]
        linarith
      nlinarith [hSe_up, hcpos]
  have hEqVec : e - (1 / M) • k92Q B (A e) = (1 / M) • S e := by
    change e - (1 / M) • k92Q B (A e) = (1 / M) • (M • e - k92Q B (A e))
    rw [smul_sub, smul_smul, one_div_mul_cancel hMpos.ne', one_smul]
  rw [hEqVec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hMpos)]
  have hSe_norm : ‖S e‖ ≤ (M - α_D) * ‖e‖ := by
    have h1 : ‖S e‖ ^ 2 ≤ ((M - α_D) * ‖e‖) ^ 2 := by nlinarith
    have hnon : 0 ≤ (M - α_D) * ‖e‖ := mul_nonneg (sub_nonneg.mpr hαM) (norm_nonneg e)
    nlinarith [sq_nonneg (‖S e‖ - (M - α_D) * ‖e‖), norm_nonneg (S e)]
  have hmul : 1 / M * ‖S e‖ ≤ 1 / M * ((M - α_D) * ‖e‖) :=
    mul_le_mul_of_nonneg_left hSe_norm (one_div_pos.mpr hMpos).le
  have hrat : 1 / M * ((M - α_D) * ‖e‖) = (1 - α_D / M) * ‖e‖ := by
    field_simp [hMpos.ne']
  linarith

/-- Restricted leading operator `A|_{S_D^⊥}` on the invariant primal subspace `S_D^⊥`. -/
noncomputable def k92RestrictA (A_D : H →L[ℝ] H) (B : H →L[ℝ] V) (D : Submodule ℝ H)
    [D.HasOrthogonalProjection] (hAD : ∀ x, A_D x ∈ D) (ω : ℝ) :
    (k92CommonKernel B D)ᗮ →L[ℝ] (k92CommonKernel B D)ᗮ :=
  let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
  have hinv : ∀ x ∈ (k92CommonKernel B D)ᗮ, A x ∈ (k92CommonKernel B D)ᗮ := by
    intro x hx
    have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
    have hsplit : A x = k92P B (A x) + k92Q B (A x) :=
      (starProjection_add_orthogonal (K := B.ker) (A x)).symm
    rw [hsplit, k92_UH_eq_sup]
    exact Submodule.add_mem_sup (B.kerᗮ.orthogonalProjectionOnto (A x)).property
      (k92_compressed_invariant A_D B D hAD ω hx)
  ContinuousLinearMap.codRestrict (A.comp (k92CommonKernel B D)ᗮ.subtypeL)
    (k92CommonKernel B D)ᗮ (fun x => hinv x.1 x.2)

/-- Restricted constraint operator `B|_{S_D^⊥} : S_D^⊥ → V_0 = ker(B^*)^⊥`. -/
noncomputable def k92RestrictB [CompleteSpace V] (B : H →L[ℝ] V) (D : Submodule ℝ H) :
    (k92CommonKernel B D)ᗮ →L[ℝ] B.adjoint.kerᗮ :=
  ContinuousLinearMap.codRestrict (B.comp (k92CommonKernel B D)ᗮ.subtypeL)
    B.adjoint.kerᗮ (fun x w hw => by
      have hBw : B.adjoint w = 0 := hw
      change inner ℝ w (B x.1) = 0
      rw [← B.adjoint_inner_left, hBw, inner_zero_left])

/-- The block operator of `k92RestrictA` and `k92RestrictB` agrees pointwise with `block A B`
on the invariant subspace `U_D = S_D^⊥ × ker(B^*)^⊥`. -/
theorem k92_restrict_block_eq [CompleteSpace V] (A_D : H →L[ℝ] H) (B : H →L[ℝ] V)
    (D : Submodule ℝ H) [D.HasOrthogonalProjection] (hAD : ∀ x, A_D x ∈ D) (ω : ℝ)
    (x : (k92CommonKernel B D)ᗮ) (y : B.adjoint.kerᗮ) :
    let A := A_D + ω • (ContinuousLinearMap.id ℝ H - D.starProjection)
    ((block (k92RestrictA A_D B D hAD ω) (k92RestrictB B D) (x, y)).1 : H) =
      (block A B (x.1, y.1)).1 ∧
    ((block (k92RestrictA A_D B D hAD ω) (k92RestrictB B D) (x, y)).2 : V) =
      (block A B (x.1, y.1)).2 := by
  intro A
  have hBy_mem : B.adjoint y.1 ∈ (k92CommonKernel B D)ᗮ := by
    rw [k92_UH_eq_sup]
    apply Submodule.mem_sup_left
    intro w hw
    have hBw : B w = 0 := hw
    rw [real_inner_comm, B.adjoint_inner_left, hBw, inner_zero_right]
  have hadj : ((k92RestrictB B D).adjoint y : H) = B.adjoint y.1 := by
    have hsub : (k92RestrictB B D).adjoint y = ⟨B.adjoint y.1, hBy_mem⟩ := by
      apply ext_inner_right ℝ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ (y : V) (B (u : H)) = inner ℝ (B.adjoint y.1) (u : H)
      rw [B.adjoint_inner_left]
    exact congrArg Subtype.val hsub
  constructor
  · change ((k92RestrictA A_D B D hAD ω x : H) + ((k92RestrictB B D).adjoint y : H)) =
      A x.1 + B.adjoint y.1
    rw [hadj]; rfl
  · rfl

/-- Explicit `ω`-independent Lemma 3.1 positive spectral exclusion on `K|_{U_D}` (Section 4.7):
applying Lemma 3.1 (`positive_exclusion`) with `C = A_D|_{S_D^⊥}` excludes `(0, r(M, α_D))`
from the spectrum of `K|_{U_D}` for every `ω ≥ 0` (in particular with `M = ‖A_D‖`). -/
theorem k92_block_restricted_positive_exclusion [CompleteSpace V] (A_D : H →L[ℝ] H)
    (B : H →L[ℝ] V) (D : Submodule ℝ H) [D.HasOrthogonalProjection]
    (hAD_pos : A_D.IsPositive) (hAD : ∀ x, A_D x ∈ D)
    {b α_D M ω s : ℝ} (hb : 0 < b) (hα : 0 < α_D) (hαM : α_D ≤ M) (hω : 0 ≤ ω)
    (hupper : ∀ x, inner ℝ (A_D x) x ≤ M * ‖x‖ ^ 2)
    (hcoerc : ∀ v ∈ k92ReducedSubspace B D, α_D * ‖v‖ ^ 2 ≤ inner ℝ (A_D v) v)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hs : 0 < s) (hsr : s < root b M α_D) :
    s ∉ spectrum ℝ (block (k92RestrictA A_D B D hAD ω) (k92RestrictB B D)) := by
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let A_sub := k92RestrictA A_D B D hAD ω
  let C_sub := k92RestrictA A_D B D hAD 0
  let B_sub := k92RestrictB B D
  have hC_pos : C_sub.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      change inner ℝ (A_D x.1 + (0 : ℝ) • _) y.1 = inner ℝ x.1 (A_D y.1 + (0 : ℝ) • _)
      rw [zero_smul, add_zero, zero_smul, add_zero]
      exact hAD_pos.1 x.1 y.1
    · intro x
      change 0 ≤ inner ℝ (A_D x.1 + (0 : ℝ) • _) x.1
      rw [zero_smul, add_zero]
      exact hAD_pos.2 x.1
  have hCA : ∀ x : (k92CommonKernel B D)ᗮ, inner ℝ (C_sub x) x ≤ inner ℝ (A_sub x) x := by
    intro x
    let Dperp := ContinuousLinearMap.id ℝ H - D.starProjection
    have h0 : inner ℝ (Dperp x.1) (D.starProjection x.1) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.sub_starProjection_mem_orthogonal (K := D) x.1) _
        (D.orthogonalProjectionOnto x.1).property
    have hsplit : x.1 = D.starProjection x.1 + Dperp x.1 := by
      change x.1 = D.starProjection x.1 + (x.1 - D.starProjection x.1); abel
    have hDperp_nonneg : 0 ≤ inner ℝ (Dperp x.1) x.1 := by
      conv_rhs => rhs; rw [hsplit]
      rw [inner_add_right, h0, zero_add, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    change inner ℝ (A_D x.1 + (0 : ℝ) • Dperp x.1) x.1 ≤
      inner ℝ (A_D x.1 + ω • Dperp x.1) x.1
    rw [zero_smul, add_zero, inner_add_left, real_inner_smul_left]
    linarith [mul_nonneg hω hDperp_nonneg]
  have hCt : ∀ x : (k92CommonKernel B D)ᗮ, inner ℝ (C_sub x) x ≤ M * inner ℝ x x := by
    intro x
    change inner ℝ (A_D x.1 + (0 : ℝ) • _) x.1 ≤ M * inner ℝ x.1 x.1
    rw [zero_smul, add_zero, real_inner_self_eq_norm_sq]
    exact hupper x.1
  have hN : ∀ n : (k92CommonKernel B D)ᗮ, B_sub n = 0 →
      α_D * inner ℝ n n ≤ inner ℝ (C_sub n) n := by
    intro n hn
    have hn_ker : n.1 ∈ B.ker := congrArg Subtype.val hn
    have hn_sup : n.1 ∈ B.kerᗮ ⊔ k92ReducedSubspace B D := by
      rw [← k92_UH_eq_sup]; exact n.2
    obtain ⟨xP, hxP, xN, hxN, heq⟩ := Submodule.mem_sup.mp hn_sup
    have hxP_ker : xP ∈ B.ker := by
      have : xP = n.1 - xN := by rw [← heq]; abel
      rw [this]
      exact Submodule.sub_mem _ hn_ker (k92_ND_le_ker B D hxN)
    have hxP0 : xP = 0 := inner_self_eq_zero.mp (hxP xP hxP_ker)
    have hn_ND : n.1 ∈ k92ReducedSubspace B D := by
      rw [← heq, hxP0, zero_add]; exact hxN
    change α_D * inner ℝ n.1 n.1 ≤ inner ℝ (A_D n.1 + (0 : ℝ) • _) n.1
    rw [zero_smul, add_zero, real_inner_self_eq_norm_sq]
    exact hcoerc n.1 hn_ND
  have hB_sub : ∀ z ∈ B_sub.kerᗮ, b * ‖z‖ ≤ ‖B_sub z‖ := by
    intro z hz
    have hz_ker_orth : z.1 ∈ B.kerᗮ := by
      intro w hw
      let SD := k92CommonKernel B D
      have hSD_closed : IsClosed (SD : Set H) :=
        B.isClosed_ker.inter (Submodule.isClosed_orthogonal D)
      have : CompleteSpace SD := hSD_closed.completeSpace_coe
      let wS : H := SD.starProjection w
      let wU : H := w - wS
      have hwS_SD : wS ∈ SD := (SD.orthogonalProjectionOnto w).property
      have hwU_orth : wU ∈ SDᗮ := Submodule.sub_starProjection_mem_orthogonal w
      have hwU_ker : B wU = 0 := by
        have hwS_ker : B wS = 0 := hwS_SD.1
        have hw_ker : B w = 0 := hw
        change B (w - wS) = 0
        rw [map_sub, hw_ker, hwS_ker, sub_self]
      have hwU_Bker : (⟨wU, hwU_orth⟩ : SDᗮ) ∈ B_sub.ker := Subtype.ext hwU_ker
      have h1 : inner ℝ wS z.1 = 0 := z.2 wS hwS_SD
      have h2 : inner ℝ wU z.1 = 0 := hz ⟨wU, hwU_orth⟩ hwU_Bker
      have hw_split : w = wS + wU := by change w = wS + (w - wS); abel
      rw [hw_split, inner_add_left, h1, h2, add_zero]
    exact hB z.1 hz_ker_orth
  exact positive_exclusion A_sub C_sub B_sub hb hα hαM hs hsr hC_pos hCA hCt hN hB_sub

end Saddle
