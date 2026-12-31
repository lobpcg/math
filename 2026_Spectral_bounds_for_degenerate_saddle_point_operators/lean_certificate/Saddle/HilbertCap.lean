import Saddle.SplitCap
import Saddle.SpectralBridge
import Saddle.CapMaximum

namespace Saddle
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical closed upper spectral cuts of a positive operator on a real Hilbert space. -/
noncomputable def hilbertCuts (A : H →L[ℝ] H) (hA : A.IsPositive) : CapCutFamily A (Set.Ioi 0) where
  space := powerThresholdSpace A
  projection t := by
    let _ := powerThreshold_complete A hA t
    infer_instance
  nested s hs _t _ hst := powerThreshold_antitone A hA hs hst
  nonneg _ ht := ht.le
  invariant _ ht := (powerThreshold_spec A hA ht).2.2
  high _ ht := (powerThreshold_spec A hA ht).2.1
  low _ ht := powerThreshold_low_form A hA ht.le

/-- The cap min(A,tI) for positive t. -/
noncomputable abbrev hilbertCap (A : H →L[ℝ] H) (hA : A.IsPositive) := (hilbertCuts A hA).cap

theorem hilbert_cap_at_gap (A : H →L[ℝ] H) (hA : A.IsPositive) {m : ℝ} (hm : 0<m)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z) :
    hilbertCap A hA m=m • A.kerᗮ.starProjection := by
  let D := A.kerᗮ
  let _ := (hilbertCuts A hA).projection m
  have hI : ∀ z ∈ D, A z∈D := by
    intro z _ w hw
    have eq : A w=0 := hw
    calc
      inner ℝ w (A z) = inner ℝ (A w) z := (hA.isSymmetric _ _).symm
      _ = 0 := by rw [eq,inner_zero_left]
  have hE : (hilbertCuts A hA).space m=D := le_antisymm
    (powerThreshold_spec A hA hm).1 (powerThreshold_maximal A hA hm.le D hI hD)
  have hp (E : Submodule ℝ H) [E.HasOrthogonalProjection] (he : E=D) :
      E.starProjection=D.starProjection := by subst E; rfl
  ext x
  have hker := Submodule.sub_starProjection_mem_orthogonal (K:=D) x
  change x-D.starProjection x ∈ A.kerᗮᗮ at hker
  rw [Submodule.orthogonal_orthogonal] at hker
  change A (x-((hilbertCuts A hA).space m).starProjection x)+m • ((hilbertCuts A hA).space m).starProjection x=_
  rw [hp _ hE,show A (x-D.starProjection x)=0 from hker,zero_add]
  rfl

theorem hilbert_cap_profile_bounds (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) {m t : ℝ} (hm : 0<m) (hmt : m≤t)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z) :
    m*(projectionGap N A.kerᗮ)^2 ≤ rayleighLower (hilbertCap A hA t) N ∧
      rayleighLower (hilbertCap A hA t) N ≤ t := by
  let F := hilbertCuts A hA
  have hlow : rayleighLower (F.cap m) N=m*(projectionGap N A.kerᗮ)^2 := by
    rw [show F.cap m=m • A.kerᗮ.starProjection from hilbert_cap_at_gap A hA hm hD]
    exact rayleigh_lower_projector N A.kerᗮ v hv hm
  have ht : 0<t := hm.trans_le hmt
  constructor
  · apply (rayleigh_lower_glb _ N v hv).2
    rintro _ ⟨x,hx,rfl⟩
    rw [←hlow]
    exact ((rayleigh_lower_glb (F.cap m) N v hv).1 ⟨x,hx,rfl⟩).trans
      (sub_nonneg.mp (F.form_difference hA hm ht hmt (x:H)).1)
  · have h := ((F.bounds hA ht).2 (v:H)).2
    rw [show ‖(v:H)‖=1 from hv,one_pow,mul_one] at h
    exact ((rayleigh_lower_glb _ N v hv).1 ⟨v,hv,rfl⟩).trans h

/-- A concrete maximizer and the spectral clearance it certifies on arbitrary real Hilbert spaces. -/
theorem hilbert_cap_maximum_exclusion
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) (v : B.ker) (hv : ‖v‖=1)
    {m b : ℝ} (hm : 0<m) (hM : m≤‖A‖) (hb : 0<b) (hk : 0<projectionGap B.ker A.kerᗮ)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) :
    let c := fun t => rayleighLower (hilbertCap A hA t) B.ker
    ∃ t ∈ Set.Icc m ‖A‖, (∀ u ∈ Set.Icc m ‖A‖, root b u (c u) ≤ root b t (c t)) ∧
      ∀ s, 0<s → s<root b t (c t) → s ∉ spectrum ℝ (block A B) := by
  let F := hilbertCuts A hA
  let c := fun t => rayleighLower (F.cap t) B.ker
  have hc (t : ℝ) (h : t ∈ Set.Icc m ‖A‖) : 0<c t ∧ c t≤t := by
    have hu := hilbert_cap_profile_bounds A hA B.ker v hv hm h.1 hD
    exact ⟨(mul_pos hm (sq_pos_of_pos hk)).trans_le hu.1,hu.2⟩
  have cont : ContinuousOn c (Set.Icc m ‖A‖) :=
    (F.profile_lipschitz hA B.ker v hv).continuousOn.mono (fun _ h => hm.trans_le h.1)
  obtain ⟨t,ht,hmax⟩ := cap_maximum_exists hb hM c cont (fun t h => (hc t h).1) (fun t h => (hc t h).2)
  refine ⟨t,ht,hmax,?_⟩
  intro s hs hsr
  have bt := F.bounds hA (hm.trans_le ht.1)
  apply positive_exclusion A (F.cap t) B hb (hc t ht).1 (hc t ht).2 hs hsr bt.1 (fun x => (bt.2 x).1) _ _ hB
  · intro x; rw [real_inner_self_eq_norm_sq]; exact (bt.2 x).2
  · intro n hn; rw [real_inner_self_eq_norm_sq]
    exact rayleigh_lower_bound (F.cap t) B.ker v hv ⟨n,hn⟩

/-- The cutoff detects strictly positive reduced coercivity with no closed-range premise on A. -/
theorem hilbert_coercivity_iff_threshold (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) :
    0<rayleighLower A N ↔ ∃ t ∈ Set.Ioc (0:ℝ) ‖A‖,
      letI := powerThreshold_complete A hA t
      0<projectionGap N (powerThresholdSpace A t) := (hilbertCuts A hA).coercivity_iff_threshold hA N v hv


/-- The two-angle bound for the actual cap, including zero high-band angle. -/
theorem hilbert_cap_two_angles (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) {m t : ℝ} (hm : 0<m) (hmt : m≤t)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z) :
    letI := powerThreshold_complete A hA t
    m*(projectionGap N A.kerᗮ)^2+(t-m)*(projectionGap N (powerThresholdSpace A t))^2
       ≤ rayleighLower (hilbertCap A hA t) N := by
  let E := powerThresholdSpace A t
  let D := A.kerᗮ
  let _ : CompleteSpace E := powerThreshold_complete A hA t
  have ht := hm.trans_le hmt
  have hes := powerThreshold_spec A hA ht
  have hlow (x : H) : m*‖D.starProjection x‖^2 ≤ inner ℝ (A x) x := by
    have h := (((hilbertCuts A hA).bounds hA hm).2 x).1
    change inner ℝ (hilbertCap A hA m x) x ≤ _ at h
    rwa [hilbert_cap_at_gap A hA hm hD,smul_apply,real_inner_smul_left,proj_energy] at h
  apply (rayleigh_lower_glb _ N v hv).2
  rintro _ ⟨x,hx,rfl⟩
  have hu := hlow ((x:H)-E.starProjection (x:H))
  have he : D.starProjection (E.starProjection (x:H))=E.starProjection (x:H) :=
    Submodule.starProjection_eq_self_iff.mpr (hes.1 (E.orthogonalProjectionOnto (x:H)).property)
  rw [map_sub,he] at hu
  have hsplit := split_inner E (D.starProjection (x:H)) (D.starProjection (x:H))
  rw [nested_proj D E hes.1] at hsplit
  simp only [real_inner_self_eq_norm_sq] at hsplit
  have form := split_cap_form A hA E hes.2.2 t (x:H) (x:H)
  rw [real_inner_self_eq_norm_sq] at form
  have hbound (S : Submodule ℝ H) [S.HasOrthogonalProjection] : (projectionGap N S)^2≤‖S.starProjection (x:H)‖^2 := by
    have h := gap_properties N S v hv
    have h' := h.2.2 x
    rw [hx,mul_one] at h'
    exact pow_le_pow_left₀ h.1 h' 2
  have hk := mul_le_mul_of_nonneg_left (hbound D) hm.le
  have hj := mul_le_mul_of_nonneg_left (hbound E) (sub_nonneg.mpr hmt)
  change m*(projectionGap N D)^2+(t-m)*(projectionGap N E)^2 ≤ inner ℝ (splitCap A E t (x:H)) (x:H)
  linarith only [form,hu,hk,hj,congrArg (m*·) hsplit]

/-- Sharp coercivity inequalities at one threshold, valid even when ran A is nonclosed. -/
theorem hilbert_threshold_coercivity_bounds (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) {t : ℝ} (ht : 0<t) (htM : t≤‖A‖) :
    letI := powerThreshold_complete A hA t
    let k := projectionGap N (powerThresholdSpace A t)
    t*k^2 ≤ rayleighLower A N ∧ rayleighLower A N ≤ t+(‖A‖-t)*k^2 := by
  let F := hilbertCuts A hA
  let E := F.space t
  let _ := F.projection t
  let k := projectionGap N E
  let α := rayleighLower A N
  have glb := rayleigh_lower_glb A N v hv
  constructor
  · apply glb.2
    rintro _ ⟨x,hx,rfl⟩
    have h := gap_properties N E v hv
    have hx' := h.2.2 x
    rw [hx,mul_one] at hx'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 hx' 2) ht.le).trans
      (F.lower_via_projection hA ht _)
  · rcases lt_or_eq_of_le htM with h|h
    · let d := ‖A‖-t
      have hd : 0<d := sub_pos.mpr h
      have hl : α-t ≤ rayleighLower (d • E.starProjection) N := by
        apply (rayleigh_lower_glb _ N v hv).2
        rintro _ ⟨x,hx,rfl⟩
        have hsup := F.strong_upper_via_projection hA ht (x:H)
        rw [show ‖(x:H)‖=1 from hx,one_pow,mul_one] at hsup
        rw [smul_apply,real_inner_smul_left,proj_energy]
        have hbot := glb.1 ⟨x,hx,rfl⟩
        change _ ≤ t+d*‖E.starProjection (x:H)‖^2 at hsup
        change α ≤ _ at hbot
        linarith
      rw [rayleigh_lower_projector N E v hv hd] at hl
      change α≤t+d*k^2
      change α-t≤d*k^2 at hl
      linarith
    · have hh := (glb.1 ⟨v,hv,rfl⟩).trans (form_global_upper A (v:H))
      rw [show ‖(v:H)‖=1 from hv,one_pow,mul_one] at hh
      simpa only [h,sub_self,zero_mul,add_zero] using hh

theorem hilbert_cap_feasibility (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) {m b s : ℝ} (hm : 0<m) (hs : 0<s) (hsb : s<b)
    (hk : 0<projectionGap N A.kerᗮ) (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z) :
    let c := fun t => rayleighLower (hilbertCap A hA t) N
    (∃ t ∈ Set.Icc m ‖A‖, s≤root b t (c t)) ↔
    (∃ t ∈ Set.Icc (max m s) ‖A‖, s-s^3/b^2≤c t-(s^2/b^2)*t) := by
  let c := fun t => rayleighLower (hilbertCap A hA t) N
  have hb := hs.trans hsb
  have hc (t : ℝ) (h : m≤t) : 0<c t ∧ c t≤t := by
    have q := hilbert_cap_profile_bounds A hA N v hv hm h hD
    exact ⟨(mul_pos hm (sq_pos_of_pos hk)).trans_le q.1,q.2⟩
  constructor
  · rintro ⟨t,ht,h⟩
    have q := hc t ht.1
    have hst := h.trans ((root_spec hb q.1 q.2).1.2.trans (min_le_left ..))
    exact ⟨t,⟨max_le ht.1 hst,ht.2⟩,(cap_feasibility hb q.1 q.2 hs.le (le_min hst hsb.le)).mp h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨hmt,hst⟩ := max_le_iff.mp ht.1
    have q := hc t hmt
    exact ⟨t,⟨hmt,ht.2⟩,(cap_feasibility hb q.1 q.2 hs.le (le_min hst hsb.le)).mpr h⟩

theorem hilbert_cap_test_concave (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖=1) (d : ℝ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => rayleighLower (hilbertCap A hA t) N-d*t) := by
  have h := (hilbertCuts A hA).profile_concave hA (convex_Ioi _) N v hv
  refine ⟨convex_Ioi _,?_⟩
  intro s hs t ht a b ha hb hab
  have q := h.2 hs ht ha hb hab
  simp only [smul_eq_mul] at q ⊢
  linarith only [q]


theorem hilbert_threshold_single_exclusion
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) (v : B.ker) (hv : ‖v‖=1)
    {t b s : ℝ} (ht : 0<t) (hb : 0<b) (hs : 0<s) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) :
    letI := powerThreshold_complete A hA t
    let k := projectionGap B.ker (powerThresholdSpace A t)
    0<k → s<root b t (t*k^2) → s ∉ spectrum ℝ (block A B) := by
  let F := hilbertCuts A hA
  let E := F.space t
  let _ := F.projection t
  let k := projectionGap B.ker E
  change 0<k → s<root b t (t*k^2) → s ∉ spectrum ℝ (block A B)
  intro hk hsr
  have hk' := gap_properties B.ker E v hv
  have hk1 := pow_le_pow_left₀ hk'.1 hk'.2.1 2
  rw [one_pow] at hk1
  have hct : t*k^2 ≤ t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 ht.le
  let C := t • E.starProjection
  have hf (x : H) : inner ℝ (C x) x=t*‖E.starProjection x‖^2 := by
    rw [show C x=t • E.starProjection x from rfl,real_inner_smul_left,proj_energy]
  have hC : C.IsPositive := by
    apply (C.isPositive_iff).mpr
    constructor
    · intro x y
      change inner ℝ (t • E.starProjection x) y=inner ℝ x (t • E.starProjection y)
      rw [real_inner_smul_left,real_inner_smul_right,E.inner_starProjection_left_eq_right]
    · intro x; rw [hf]; exact mul_nonneg ht.le (sq_nonneg _)
  apply positive_exclusion A C B hb (mul_pos ht (sq_pos_of_pos hk)) hct hs hsr hC _ _ _ hB
  · intro x; rw [hf]; exact F.lower_via_projection hA ht x
  · intro x; rw [hf,real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (E.norm_starProjection_apply_le x) 2) ht.le
  · intro x hx
    have h := rayleigh_lower_bound C B.ker v hv ⟨x,hx⟩
    rw [show rayleighLower C B.ker=t*k^2 from rayleigh_lower_projector B.ker E v hv ht] at h
    rwa [real_inner_self_eq_norm_sq]

theorem hilbert_cap_eq_finite [FiniteDimensional ℝ H] (A : H →L[ℝ] H) (hA : A.IsPositive)
    {t : ℝ} (ht : 0<t) : hilbertCap A hA t=finiteCap A hA t := by
  classical
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  let E := (hilbertCuts A hA).space t
  let _ := (hilbertCuts A hA).projection t
  have hsub (F G : Submodule ℝ H) [F.HasOrthogonalProjection] [G.HasOrthogonalProjection] (h : F=G) :
      F.starProjection=G.starProjection := by subst F; rfl
  have he := hsub E (finiteThresholdSpace A hA t) (powerThreshold_eq_finite A hA ht)
  have hp (x : H) (i) : e.repr (E.starProjection x) i=(if t≤l i then e.repr x i else 0) := by
    rw [he,←finiteThreshold_projection A hA t]
    exact coordinateCut_repr .. 
  have hdiag (z : H) (i) : e.repr (A z) i=l i*e.repr z i := hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl z i
  ext x
  apply e.repr.injective
  ext i
  change e.repr (A (x-E.starProjection x)+t • E.starProjection x) i = e.repr (diagonalMap e _ x) i
  rw [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,hdiag]
  rw [map_sub,PiLp.sub_apply,hp,diagonal_map_repr]
  change l i*(e.repr x i-_) + t*_=min (l i) t*e.repr x i
  rcases le_total t (l i) with h|h
  · simp [h]
  · rcases eq_or_lt_of_le h with h'|h'
    · simp [h']
    · simp [h,h'.not_ge]

end Saddle
