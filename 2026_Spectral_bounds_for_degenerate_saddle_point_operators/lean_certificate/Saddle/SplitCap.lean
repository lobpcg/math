import Saddle.CapOperators
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace Saddle
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The cap is A on the low summand and scalar multiplication by t on the high summand. -/
noncomputable def splitCap (A : H →L[ℝ] H) (E : Submodule ℝ H) [E.HasOrthogonalProjection] (t : ℝ) :
    H →L[ℝ] H := A.comp (ContinuousLinearMap.id ℝ H-E.starProjection)+t • E.starProjection

private theorem cap_proj_comm (A : H →L[ℝ] H) (hA : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] (hI : ∀ z ∈ E, A z ∈ E) (x : H) :
    E.starProjection (A x)=A (E.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hI _ (E.orthogonalProjectionOnto x).property
  · intro y hy
    rw [←map_sub]
    exact (hA.isSymmetric _ _).trans (E.starProjection_inner_eq_zero x (A y) (hI y hy))

private theorem cap_projs_comm (E F : Submodule ℝ H) [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (h : E≤F ∨ F≤E) (x : H) : E.starProjection (F.starProjection x)=F.starProjection (E.starProjection x) := by
  rcases h with h|h
  · rw [nested_proj F E h]
    exact (Submodule.starProjection_eq_self_iff.mpr (h (E.orthogonalProjectionOnto x).property)).symm
  · rw [nested_proj E F h]
    exact Submodule.starProjection_eq_self_iff.mpr (h (F.orthogonalProjectionOnto x).property)

private theorem split_cap_comm (A : H →L[ℝ] H) (hA : A.IsPositive) (E F : Submodule ℝ H)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection] (hI : ∀ z ∈ E, A z ∈ E)
    (h : E≤F ∨ F≤E) (t : ℝ) (x : H) :
    E.starProjection (splitCap A F t x)=splitCap A F t (E.starProjection x) := by
  simp only [splitCap,add_apply,comp_apply,sub_apply,id_apply,smul_apply,map_add, map_smul,
    cap_proj_comm A hA E hI,map_sub,cap_projs_comm E F h]

private theorem reducing_form (T : H →L[ℝ] H) (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (h : ∀ x, E.starProjection (T x)=T (E.starProjection x)) (x y : H) :
    inner ℝ (T x) y=inner ℝ (T (x-E.starProjection x)) (y-E.starProjection y)+
      inner ℝ (T (E.starProjection x)) (E.starProjection y) := by
  simpa only [h,map_sub] using (split_inner E (T x) y).symm

theorem split_cap_form (A : H →L[ℝ] H) (hA : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] (hI : ∀ z ∈ E, A z ∈ E) (t : ℝ) (x y : H) :
    inner ℝ (splitCap A E t x) y=inner ℝ (A (x-E.starProjection x)) (y-E.starProjection y)+
      t*inner ℝ (E.starProjection x) (E.starProjection y) := by
  let p := E.starProjection
  have hz : inner ℝ (A (x-p x)) (p y)=0 := (hA.isSymmetric _ _).trans
    (E.starProjection_inner_eq_zero x _ (hI _ (E.orthogonalProjectionOnto y).property))
  have hz' := E.starProjection_inner_eq_zero y (p x) (E.orthogonalProjectionOnto x).property
  rw [real_inner_comm] at hz'
  change inner ℝ (A (x-p x)+t • p x) y=_
  simp only [inner_add_left,real_inner_smul_left,inner_sub_right]
  change inner ℝ (p x) (y-p y)=0 at hz'
  rw [inner_sub_right,sub_eq_zero] at hz'
  change _=inner ℝ (A (x-p x)) y-inner ℝ (A (x-p x)) (p y) +t*inner ℝ (p x) (p y)
  rw [hz',hz,sub_zero]

/-- Positivity and both cap upper bounds follow exactly from the reducing high/low cut. -/
theorem split_cap_bounds (A : H →L[ℝ] H) (hA : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] {t : ℝ} (ht : 0≤t) (hI : ∀ z ∈ E, A z ∈ E)
    (hhi : ∀ z ∈ E, t*‖z‖^2≤ inner ℝ (A z) z)
    (hlo : ∀ z ∈ Eᗮ, inner ℝ (A z) z≤t*‖z‖^2) :
    (splitCap A E t).IsPositive ∧ ∀ x,
      inner ℝ (splitCap A E t x) x≤ inner ℝ (A x) x ∧ inner ℝ (splitCap A E t x) x≤t*‖x‖^2 := by
  refine ⟨?_,?_⟩
  · apply ((splitCap A E t).isPositive_iff).mpr
    constructor
    · intro x y
      change inner ℝ (splitCap A E t x) y=inner ℝ x (splitCap A E t y)
      rw [real_inner_comm (splitCap A E t y) x,split_cap_form A hA E hI,split_cap_form A hA E hI]
      rw [real_inner_comm (E.starProjection x) (E.starProjection y), real_inner_comm (x-E.starProjection x) (A (y-E.starProjection y))]
      exact congrArg (· + _) (hA.isSymmetric _ _)
    · intro x
      rw [split_cap_form A hA E hI,real_inner_self_eq_norm_sq]
      exact add_nonneg (hA.inner_nonneg_left _) (mul_nonneg ht (sq_nonneg _))
  · intro x
    rw [split_cap_form A hA E hI,real_inner_self_eq_norm_sq]
    have h := split_inner E x x
    simp only [real_inner_self_eq_norm_sq] at h
    constructor
    · exact (add_le_add le_rfl (hhi _ (E.orthogonalProjectionOnto x).property)).trans
        (reducing_form A E (cap_proj_comm A hA E hI) x x).ge
    · have hs := hlo _ (Submodule.sub_starProjection_mem_orthogonal (K:=E) x)
      linarith only [hs,congrArg (t*·) h]

/-- Comparison with every common form minorant that commutes with the cut. -/
theorem split_cap_greatest (A T : H →L[ℝ] H) (hA : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] (hI : ∀ z ∈ E, A z ∈ E) (t : ℝ)
    (hT : ∀ x, E.starProjection (T x)=T (E.starProjection x))
    (ha : ∀ x, inner ℝ (T x) x≤ inner ℝ (A x) x)
    (ht : ∀ x, inner ℝ (T x) x≤t*‖x‖^2) (x : H) :
    inner ℝ (T x) x≤ inner ℝ (splitCap A E t x) x := by
  rw [reducing_form T E hT,split_cap_form A hA E hI,real_inner_self_eq_norm_sq]
  exact add_le_add (ha _) (ht _)


/-- A nested family of reducing real Hilbert subspaces separating the two spectral bands. -/
structure CapCutFamily (A : H →L[ℝ] H) (J : Set ℝ) where
  space : ℝ → Submodule ℝ H
  projection : ∀ t, (space t).HasOrthogonalProjection
  nested : ∀ s ∈ J, ∀ t ∈ J, s≤t → space t≤space s
  nonneg : ∀ t ∈ J, 0≤t
  invariant : ∀ t ∈ J, ∀ z ∈ space t, A z∈space t
  high : ∀ t ∈ J, ∀ z ∈ space t, t*‖z‖^2 ≤ inner ℝ (A z) z
  low : ∀ t ∈ J, ∀ z ∈ (space t)ᗮ, inner ℝ (A z) z ≤ t*‖z‖^2

namespace CapCutFamily
variable {A : H →L[ℝ] H} {J : Set ℝ} (F : CapCutFamily A J)

noncomputable def cap (t : ℝ) : H →L[ℝ] H :=
  let _ := F.projection t
  splitCap A (F.space t) t

theorem bounds (hA : A.IsPositive) {t : ℝ} (ht : t ∈ J) : (F.cap t).IsPositive ∧
    ∀ x, inner ℝ (F.cap t x) x ≤ inner ℝ (A x) x ∧ inner ℝ (F.cap t x) x ≤ t*‖x‖^2 := by
  let _ := F.projection t
  exact split_cap_bounds A hA (F.space t) (F.nonneg _ ht) (F.invariant _ ht) (F.high _ ht) (F.low _ ht)

private theorem commute (hA : A.IsPositive) {s t : ℝ} (hs : s∈J) (ht : t∈J) (x : H) :
    let _ := F.projection s
    (F.space s).starProjection (F.cap t x)=F.cap t ((F.space s).starProjection x) := by
  let _ := F.projection s
  let _ := F.projection t
  have h : F.space s ≤ F.space t ∨ F.space t ≤ F.space s :=
    (le_total t s).imp (F.nested t ht s hs) (F.nested s hs t ht)
  exact split_cap_comm A hA _ _ (F.invariant _ hs) h t x

theorem form_concave (hA : A.IsPositive) (hJ : Convex ℝ J) (x : H) :
    ConcaveOn ℝ J (fun t => inner ℝ (F.cap t x) x) := by
  refine ⟨hJ,?_⟩
  intro s hs t ht a b ha hb hab
  let u := a*s+b*t
  have hu : u ∈ J := hJ hs ht ha hb hab
  let T := a • F.cap s+b • F.cap t
  let _ := F.projection u
  have form (v : H) : inner ℝ (T v) v=a*inner ℝ (F.cap s v) v+b*inner ℝ (F.cap t v) v := by
    simp only [T,add_apply,smul_apply,inner_add_left,real_inner_smul_left]
  have hc := split_cap_greatest A T hA (F.space u) (F.invariant _ hu) u
  have h := hc (fun z => by simp only [T,add_apply,smul_apply,map_add,map_smul,F.commute hA hu hs,F.commute hA hu ht])
    (fun z => by
      rw [form]
      calc
        _ ≤ a*inner ℝ (A z) z+b*inner ℝ (A z) z :=
          add_le_add (mul_le_mul_of_nonneg_left ((F.bounds hA hs).2 z).1 ha)
            (mul_le_mul_of_nonneg_left ((F.bounds hA ht).2 z).1 hb)
        _ = _ := by rw [←add_mul,hab,one_mul])
    (fun z => by
      rw [form]
      calc
        _ ≤ a*(s*‖z‖^2)+b*(t*‖z‖^2) :=
          add_le_add (mul_le_mul_of_nonneg_left ((F.bounds hA hs).2 z).2 ha)
            (mul_le_mul_of_nonneg_left ((F.bounds hA ht).2 z).2 hb)
        _ = _ := by dsimp [u]; ring) x
  rw [form] at h
  exact h

theorem form_difference (hA : A.IsPositive) {s t : ℝ} (hs : s∈J) (ht : t∈J) (hst : s≤t) (x : H) :
    0 ≤ inner ℝ (F.cap t x) x-inner ℝ (F.cap s x) x ∧
    inner ℝ (F.cap t x) x-inner ℝ (F.cap s x) x ≤ (t-s)*‖x‖^2 := by
  let _ := F.projection s
  let _ := F.projection t
  have mono := split_cap_greatest A (F.cap s) hA (F.space t) (F.invariant _ ht) t (F.commute hA ht hs)
    (fun z => ((F.bounds hA hs).2 z).1) (fun z => ((F.bounds hA hs).2 z).2.trans
      (mul_le_mul_of_nonneg_right hst (sq_nonneg _))) x
  let T := F.cap t-(t-s) • ContinuousLinearMap.id ℝ H
  have form (z : H) : inner ℝ (T z) z=inner ℝ (F.cap t z) z-(t-s)*‖z‖^2 := by
    simp only [T,sub_apply,smul_apply,id_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have off := split_cap_greatest A T hA (F.space s) (F.invariant _ hs) s
    (fun z => by simp only [T,sub_apply,smul_apply,id_apply,map_sub,map_smul,F.commute hA hs ht])
    (fun z => by rw [form]; linarith only [((F.bounds hA ht).2 z).1,mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg ‖z‖)])
    (fun z => by rw [form]; linarith only [((F.bounds hA ht).2 z).2]) x
  rw [form] at off
  exact ⟨sub_nonneg.mpr mono,by change _ ≤ inner ℝ (F.cap s x) x at off; linarith⟩

theorem op_lipschitz (hA : A.IsPositive) : LipschitzOnWith 1 F.cap J := by
  have bound (s t : ℝ) (hs : s∈J) (ht : t∈J) (hst : s≤t) : ‖F.cap t-F.cap s‖≤t-s := by
    let T := F.cap t-F.cap s
    have hSym : T.IsSymmetric := (F.bounds hA ht).1.isSymmetric.sub (F.bounds hA hs).1.isSymmetric
    rw [show F.cap t-F.cap s=T from rfl,T.norm_eq_iSup_rayleighQuotient hSym]
    apply ciSup_le
    intro x
    by_cases hx : x=0
    · simp only [hx,rayleighQuotient_apply_zero,abs_zero]; exact sub_nonneg.mpr hst
    have hsx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h := F.form_difference hA hs ht hst x
    simp only [rayleighQuotient,reApplyInnerSelf_apply,T,sub_apply,inner_sub_left,RCLike.re_to_real,
      abs_div,abs_of_nonneg h.1,abs_of_pos hsx,div_le_iff₀ hsx]
    exact h.2
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs]
  rcases le_total s t with h|h
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound s t hs ht h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound t s ht hs h

end CapCutFamily

/-- The actual infimum over the unit sphere of the indicated real subspace. -/
noncomputable def rayleighLower (T : H →L[ℝ] H) (N : Submodule ℝ H) : ℝ :=
  sInf {r : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (T (x:H)) (x:H)=r}

theorem rayleigh_lower_glb (T : H →L[ℝ] H) (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) :
    IsGLB {r : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (T (x:H)) (x:H)=r} (rayleighLower T N) := by
  unfold rayleighLower
  apply isGLB_csInf
  · exact ⟨_,v,hv,rfl⟩
  refine ⟨-‖T‖,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have h := real_inner_le_norm (-T (x:H)) (x:H)
  have h' := T.le_opNorm (x:H)
  have hn : ‖(x:H)‖=1 := hx
  rw [inner_neg_left,norm_neg,hn,mul_one] at h
  rw [hn,mul_one] at h'
  linarith

theorem form_global_upper (T : H →L[ℝ] H) (z : H) : inner ℝ (T z) z ≤ ‖T‖*‖z‖^2 := by
  calc
    _ ≤ ‖T z‖*‖z‖ := real_inner_le_norm _ _
    _ ≤ (‖T‖*‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right (T.le_opNorm z) (norm_nonneg _)
    _ = _ := by ring

theorem rayleigh_lower_lipschitz (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) :
    LipschitzWith 1 (fun T : H →L[ℝ] H => rayleighLower T N) := by
  have step (S T : H →L[ℝ] H) : rayleighLower S N-‖S-T‖≤rayleighLower T N := by
    apply (rayleigh_lower_glb T N v hv).2
    rintro _ ⟨x,hx,rfl⟩
    have hl := (rayleigh_lower_glb S N v hv).1 ⟨x,hx,rfl⟩
    have hf := form_global_upper (S-T) (x:H)
    have hn : ‖(x:H)‖=1 := hx
    rw [sub_apply,inner_sub_left,hn,one_pow,mul_one] at hf
    linarith
  apply LipschitzWith.of_dist_le_mul; intro S T
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs]
  apply abs_sub_le_iff.mpr
  have h := step T S
  rw [norm_sub_rev] at h
  constructor <;> linarith [step S T]

namespace CapCutFamily
variable {A : H →L[ℝ] H} {J : Set ℝ} (F : CapCutFamily A J)

theorem profile_lipschitz (hA : A.IsPositive) (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) :
    LipschitzOnWith 1 (fun t => rayleighLower (F.cap t) N) J := by
  simpa only [one_mul,Function.comp_def] using (rayleigh_lower_lipschitz N v hv).comp_lipschitzOnWith (F.op_lipschitz hA)

theorem profile_concave (hA : A.IsPositive) (hJ : Convex ℝ J)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) : ConcaveOn ℝ J (fun t => rayleighLower (F.cap t) N) := by
  refine ⟨hJ,?_⟩
  intro s hs t ht a b ha hb hab
  apply (rayleigh_lower_glb _ N v hv).2
  rintro _ ⟨x,hx,rfl⟩
  have h₁ := (rayleigh_lower_glb (F.cap s) N v hv).1 ⟨x,hx,rfl⟩
  have h₂ := (rayleigh_lower_glb (F.cap t) N v hv).1 ⟨x,hx,rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans
    ((F.form_concave hA hJ (x:H)).2 hs ht ha hb hab)


theorem upper_via_projection (hA : A.IsPositive) {t : ℝ} (ht : t∈J) (x : H) :
    letI := F.projection t
    inner ℝ (A x) x ≤ t*‖x‖^2+‖A‖*‖(F.space t).starProjection x‖^2 := by
  let _ := F.projection t
  let E := F.space t
  have he := split_inner E x x
  simp only [real_inner_self_eq_norm_sq] at he
  have h := reducing_form A E (cap_proj_comm A hA E (F.invariant _ ht)) x x
  have hl := F.low t ht _ (Submodule.sub_starProjection_mem_orthogonal (K:=E) x)
  have hh := form_global_upper A (E.starProjection x)
  have hn := mul_le_mul_of_nonneg_left
    (show ‖x-E.starProjection x‖^2 ≤ ‖x‖^2 by linarith only [he,sq_nonneg ‖E.starProjection x‖]) (F.nonneg _ ht)
  exact h.le.trans ((add_le_add hl hh).trans (add_le_add hn le_rfl))

theorem lower_via_projection (hA : A.IsPositive) {t : ℝ} (ht : t∈J) (x : H) :
    letI := F.projection t
    t*‖(F.space t).starProjection x‖^2 ≤ inner ℝ (A x) x := by
  let _ := F.projection t
  let E := F.space t
  have h := reducing_form A E (cap_proj_comm A hA E (F.invariant _ ht)) x x
  exact ((F.high _ ht _ (E.orthogonalProjectionOnto x).property).trans
    (le_add_of_nonneg_left (hA.inner_nonneg_left _))).trans h.ge

/-- Positive compression iff one positive threshold sees every unit vector uniformly. -/
theorem coercivity_iff_threshold (G : CapCutFamily A (Set.Ioi 0)) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) :
    0<rayleighLower A N ↔ ∃ t ∈ Set.Ioc (0:ℝ) ‖A‖,
      letI := G.projection t
      0<projectionGap N (G.space t) := by
  let α := rayleighLower A N
  have glb := rayleigh_lower_glb A N v hv
  constructor
  · intro hα
    have hM := form_global_upper A (v:H)
    rw [show ‖(v:H)‖=1 from hv,one_pow,mul_one] at hM
    have hM' := (glb.1 ⟨v,hv,rfl⟩).trans hM
    let t := α/2
    have ht : 0<t := half_pos hα
    let _ := G.projection t
    refine ⟨t,⟨ht,(half_le_self hα.le).trans hM'⟩,?_⟩
    let k := t/(‖A‖+1)
    have hd : 0<‖A‖+1 := by positivity
    have hk : 0<k := div_pos ht hd
    apply hk.trans_le
    apply le_csInf (show {r : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖(G.space t).starProjection (x:H)‖=r}.Nonempty from
      ⟨_,v,hv,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    apply (div_le_iff₀ hd).mpr
    have hb := G.upper_via_projection hA ht (x:H)
    have hx' : ‖(x:H)‖=1 := hx
    rw [hx',one_pow,mul_one] at hb
    let p := ‖(G.space t).starProjection (x:H)‖
    have hp0 : 0≤p := norm_nonneg _
    have hp1 : p≤1 := ((G.space t).norm_starProjection_apply_le _).trans hx'.le
    have hq := mul_nonneg (norm_nonneg A) (mul_nonneg hp0 (sub_nonneg.mpr hp1))
    have hl := glb.1 ⟨x,hx,rfl⟩
    change α ≤ _ at hl
    change _ ≤ t+‖A‖*p^2 at hb
    change t ≤ p*(‖A‖+1)
    dsimp only [t] at hb ⊢
    linarith only [hl,hb,hq,hp0]
  · rintro ⟨t,ht,hk⟩
    let _ := G.projection t
    let k := projectionGap N (G.space t)
    refine (mul_pos ht.1 (sq_pos_of_pos hk)).trans_le (glb.2 ?_)
    rintro _ ⟨x,hx,rfl⟩
    have bound := (gap_properties N (G.space t) v hv).2.2 x
    rw [hx,mul_one] at bound
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le bound 2) ht.1.le).trans
      (G.lower_via_projection hA ht.1 _)


theorem cap_at_norm (hA : A.IsPositive) (hM : ‖A‖∈J) : F.cap ‖A‖=A := by
  let _ := F.projection ‖A‖
  have h := split_cap_greatest A A hA (F.space ‖A‖) (F.invariant _ hM) ‖A‖
    (cap_proj_comm A hA _ (F.invariant _ hM)) (fun _ => le_rfl) (form_global_upper A)
  let T := F.cap ‖A‖-A
  have hs : T.IsSymmetric := (F.bounds hA hM).1.isSymmetric.sub hA.isSymmetric
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  change ‖T‖ ≤ 0
  rw [T.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro x
  have he := le_antisymm (((F.bounds hA hM).2 x).1) (h x)
  simp only [rayleighQuotient,T,reApplyInnerSelf_apply,sub_apply,inner_sub_left,he,sub_self,
    RCLike.re_to_real,zero_div,abs_zero,le_rfl]

theorem strong_upper_via_projection (hA : A.IsPositive) {t : ℝ} (ht : t∈J) (x : H) :
    letI := F.projection t
    inner ℝ (A x) x ≤ t*‖x‖^2+(‖A‖-t)*‖(F.space t).starProjection x‖^2 := by
  let _ := F.projection t
  let E := F.space t
  have he := split_inner E x x
  simp only [real_inner_self_eq_norm_sq] at he
  have h := reducing_form A E (cap_proj_comm A hA E (F.invariant _ ht)) x x
  have hl := F.low t ht _ (Submodule.sub_starProjection_mem_orthogonal (K:=E) x)
  have hh := form_global_upper A (E.starProjection x)
  change _ ≤ t*‖x‖^2+(‖A‖-t)*‖E.starProjection x‖^2
  change inner ℝ (A (x-E.starProjection x)) (x-E.starProjection x) ≤ _ at hl
  linarith only [h,hl,hh,congrArg (t*·) he]

end CapCutFamily

theorem rayleigh_lower_projector (N E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (v : N) (hv : ‖v‖=1) {m : ℝ} (hm : 0<m) :
    rayleighLower (m • E.starProjection) N =m*(projectionGap N E)^2 := by
  let k := projectionGap N E
  let c := rayleighLower (m • E.starProjection) N
  have glb := rayleigh_lower_glb (m • E.starProjection) N v hv
  have hk := gap_properties N E v hv
  have hlow : m*k^2 ≤ c := by
    apply glb.2
    rintro _ ⟨x,hx,rfl⟩
    have h := hk.2.2 x
    rw [hx,mul_one] at h
    rw [smul_apply,real_inner_smul_left,proj_energy]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.1 h 2) hm.le
  have hc : 0≤c := (mul_nonneg hm.le (sq_nonneg _)).trans hlow
  let d := Real.sqrt (c/m)
  have hd : 0≤d := Real.sqrt_nonneg _
  have hd2 : d^2=c/m := Real.sq_sqrt (div_nonneg hc hm.le)
  have hdle : d ≤ k := by
    apply le_csInf (show {r : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖E.starProjection (x:H)‖=r}.Nonempty from ⟨_,v,hv,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    have h := glb.1 ⟨x,hx,rfl⟩
    rw [smul_apply,real_inner_smul_left,proj_energy] at h
    exact le_of_sq_le_sq (hd2.le.trans ((div_le_iff₀ hm).mpr (by simpa only [mul_comm] using h))) (norm_nonneg _)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdle 2) hm.le
  rw [hd2,show m*(c/m)=c by field_simp] at hq
  exact le_antisymm hq hlow


theorem rayleigh_lower_bound (T : H →L[ℝ] H) (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) (x : N) :
    rayleighLower T N*‖x‖^2 ≤ inner ℝ (T (x:H)) (x:H) := by
  by_cases hx : x=0
  · simp [hx]
  have hp : 0<‖x‖ := norm_pos_iff.mpr hx
  let z := ‖x‖⁻¹ • x
  have hn : ‖(x:H)‖≠0 := hp.ne'
  have hz : ‖z‖=1 := by simp [z,norm_smul,hn]
  have hl := (rayleigh_lower_glb T N v hv).1 ⟨z,hz,rfl⟩
  have he : x=‖x‖ • z := by simp [z,smul_smul,hn]
  refine (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)).trans_eq ?_
  conv_rhs => rw [he]
  simp only [SetLike.val_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

end Saddle
