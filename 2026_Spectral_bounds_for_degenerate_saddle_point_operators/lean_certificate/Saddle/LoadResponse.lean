import Saddle.Angle

namespace Saddle

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator on the reduced constraint kernel in (8.2). Here H is the reduced primal space. -/
noncomputable def loadCompression (A : H →L[ℝ] H) (N : Submodule ℝ H) [N.HasOrthogonalProjection] :
    N →L[ℝ] N := N.orthogonalProjectionOnto.comp (A.comp N.subtypeL)

theorem load_compression_form (A : H →L[ℝ] H) (N : Submodule ℝ H) [N.HasOrthogonalProjection]
    (x y : N) : inner ℝ (loadCompression A N x) y = inner ℝ (A (x:H)) (y:H) :=
  N.inner_orthogonalProjectionOnto_eq_of_mem_right y _

theorem load_compression_positive (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) [N.HasOrthogonalProjection] : (loadCompression A N).IsPositive := by
  apply ((loadCompression A N).isPositive_iff).mpr
  refine ⟨?_,fun x => (load_compression_form A N x x) ▸ hA.inner_nonneg_left _⟩
  intro x y
  change inner ℝ (loadCompression A N x) y = inner ℝ x (loadCompression A N y)
  rw [load_compression_form,real_inner_comm (loadCompression A N y) x,load_compression_form]
  exact (hA.isSymmetric (x:H) (y:H)).trans (real_inner_comm _ _)

theorem load_coercive_norm (T : H →L[ℝ] H) {c : ℝ} (hc : 0<c)
    (h : ∀ x, c*‖x‖^2 ≤ inner ℝ (T x) x) (x : H) : ‖x‖ ≤ ‖T x‖/c := by
  by_cases hx : x=0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hh := (h x).trans (real_inner_le_norm (T x) x)
  apply (le_div_iff₀ hc).mpr
  have : (‖x‖*c)*‖x‖ ≤ ‖T x‖*‖x‖ := by nlinarith only [hh]
  exact (le_of_mul_le_mul_right this hp)

variable [CompleteSpace H] [CompleteSpace V]

/-- Subtraction of the full equations for two solutions with the same constraint data. -/
theorem load_difference (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (x₁ x₂ g₁ g₂ : H) (u₁ u₂ : V)
    (h₁ : A x₁+B.adjoint u₁=g₁) (h₂ : A x₂+B.adjoint u₂=g₂) (hb : B x₁=B x₂) :
    ∃ v : B.ker, (v:H)=x₁-x₂ ∧
      loadCompression A B.ker v=B.ker.orthogonalProjectionOnto (g₁-g₂) := by
  let v : B.ker := ⟨x₁-x₂,by change B (x₁-x₂)=0; rw [map_sub,hb,sub_self]⟩
  refine ⟨v,rfl,?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [load_compression_form,B.ker.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hy : B (y:H)=0 := y.property
  change inner ℝ (A (x₁-x₂)) (y:H)=_
  rw [←h₁,←h₂,map_sub,inner_sub_left,inner_sub_left,inner_add_left,inner_add_left,
    B.adjoint_inner_left,B.adjoint_inner_left,hy]
  simp

omit [CompleteSpace H] in
/-- Orthogonal projection of loads preserves the operator norm of a map defined on N. -/
theorem load_proj_norm (N : Submodule ℝ H) [N.HasOrthogonalProjection] (R : N →L[ℝ] N) :
    ‖R.comp N.orthogonalProjectionOnto‖=‖R‖ := by
  apply le_antisymm
  · apply (R.comp N.orthogonalProjectionOnto).opNorm_le_bound (norm_nonneg R)
    intro g
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (N.norm_orthogonalProjectionOnto_apply_le g) (norm_nonneg R))
  · apply R.opNorm_le_bound (norm_nonneg (R.comp N.orthogonalProjectionOnto))
    intro x
    have h := (R.comp N.orthogonalProjectionOnto).le_opNorm (x:H)
    simpa using h

/-- The exact load coefficient, including infinite-dimensional compressions with unattained infimum. -/
theorem load_exact_norm (T : H →L[ℝ] H) (hT : T.IsPositive)
    (hbij : Function.Bijective T) (v : H) (hv : ‖v‖=1) {α : ℝ} (hα : 0<α)
    (hglb : IsGLB {a : ℝ | ∃ x : H, ‖x‖=1 ∧ inner ℝ (T x) x=a} α) :
    let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
    ‖S.symm.toContinuousLinearMap‖=1/α := by
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
  let L := S.symm.toContinuousLinearMap
  change ‖L‖=1/α
  have hTL (y : H) : T (L y)=y := S.apply_symm_apply y
  have hL : 0<‖L‖ := by
    apply lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
    intro h
    have e := norm_eq_zero.mp h
    have hh := hTL v
    rw [e] at hh
    have vz : v=0 := by simpa using hh.symm
    simp [vz] at hv
  have hco (x : H) : α*‖x‖^2 ≤ inner ℝ (T x) x := by
    by_cases hx : x=0
    · simp [hx]
    have hpos := norm_pos_iff.mpr hx
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖=1 := by simp [y,norm_smul,hpos.ne']
    have hg := hglb.1 (show inner ℝ (T y) y ∈ {a : ℝ | ∃ z : H, ‖z‖=1 ∧ inner ℝ (T z) z=a} from
      ⟨y,hy,rfl⟩)
    simp only [y,map_smul,real_inner_smul_left,real_inner_smul_right] at hg
    field_simp [hpos.ne'] at hg
    nlinarith only [hg]
  apply le_antisymm
  · apply L.opNorm_le_bound (by positivity)
    intro y
    have h := load_coercive_norm T hα hco (L y)
    rw [hTL] at h
    simpa [div_eq_mul_inv,mul_comm] using h
  · have hlo : 1/‖L‖ ≤ α := by
      apply hglb.2
      rintro _ ⟨x,hx,rfl⟩
      have hh := hT.inner_nonneg_left (x - (1/‖L‖) • L x)
      rw [form_sub T hT.isSymmetric,hTL] at hh
      have hcross : inner ℝ (T x) (L x) = 1 := by
        calc
          _ = inner ℝ x (T (L x)) := hT.isSymmetric x (L x)
          _ = _ := by rw [hTL,real_inner_self_eq_norm_sq,hx]; norm_num
      rw [hcross] at hh
      have hp : inner ℝ x (L x) ≤ ‖L‖ := by
        calc
          _ ≤ ‖x‖*‖L x‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖*(‖L‖*‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _)
          _ = _ := by rw [hx]; ring
      have hh' := mul_le_mul_of_nonneg_left hp (sq_nonneg (1/‖L‖))
      have hid : (1/‖L‖)^2*‖L‖=1/‖L‖ := by field_simp
      rw [hid] at hh'
      linarith only [hh,hh']
    exact (div_le_iff₀ hα).mpr (by have h := (div_le_iff₀ hL).mp hlo; linarith)

omit [CompleteSpace H] in
/-- The actual response operator for an admissible load in the reduced primal space. -/
theorem load_compressed_inverse_norm (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) [CompleteSpace N] (v : N) (hv : ‖v‖=1)
    {c : ℝ} (hc : 0<c) (ha : ∀ x : N, c*‖x‖^2 ≤ inner ℝ (A (x:H)) (x:H)) :
    ∃ L : N →L[ℝ] N, (∀ y, loadCompression A N (L y)=y) ∧
      ‖L.comp N.orthogonalProjectionOnto‖ =
        1/sInf {a : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (A (x:H)) (x:H)=a} := by
  let T := loadCompression A N
  have hco (x : N) : c*‖x‖^2 ≤ inner ℝ (T x) x := by
    change _ ≤ inner ℝ (loadCompression A N x) x
    rw [load_compression_form]; exact ha x
  have hb := coercive_bijective T hc hco
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  let vals := {a : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (A (x:H)) (x:H)=a}
  have ne : vals.Nonempty := ⟨_,v,hv,rfl⟩
  have lower : c ∈ lowerBounds vals := by
    rintro _ ⟨x,hx,rfl⟩; have h := ha x; simpa [hx] using h
  have eqv : {a : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (T x) x=a}=vals := by
    ext a; simp only [Set.mem_ofPred_eq,vals,T,load_compression_form]
  have hh := load_exact_norm T (load_compression_positive A hA N) hb v hv
    (lt_of_lt_of_le hc (le_csInf ne lower)) (eqv.symm ▸ isGLB_csInf ne ⟨c,lower⟩)
  exact ⟨S.symm.toContinuousLinearMap,S.apply_symm_apply,
    (load_proj_norm N S.symm.toContinuousLinearMap).trans hh⟩

omit [CompleteSpace V] in
/-- The two projection infima give a coercivity and response bound on the actual reduced kernel. -/
theorem load_two_threshold (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hed : E≤A.kerᗮ)
    (x₀ : B.ker) (hx₀ : ‖x₀‖=1) {m t : ℝ} (hm : 0<m) (hmt : m≤t)
    (hk : 0<projectionGap B.ker A.kerᗮ)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E) :
    let c := m*(projectionGap B.ker A.kerᗮ)^2+(t-m)*(projectionGap B.ker E)^2
    0<c ∧ (∀ x : B.ker, c*‖x‖^2 ≤ inner ℝ (loadCompression A B.ker x) x) ∧
      Function.Bijective (loadCompression A B.ker) ∧
    ∀ (v : B.ker) (g : H), loadCompression A B.ker v=B.ker.orthogonalProjectionOnto g →
      ‖v‖ ≤ ‖B.ker.orthogonalProjectionOnto g‖/c := by
  let k := projectionGap B.ker A.kerᗮ
  let j := projectionGap B.ker E
  let c := m*k^2+(t-m)*j^2
  have hc : 0<c := add_pos_of_pos_of_nonneg (mul_pos hm (sq_pos_of_pos hk))
    (mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg _))
  have hco (x : B.ker) : c*‖x‖^2 ≤ inner ℝ (loadCompression A B.ker x) x := by
    rw [load_compression_form]
    have h₁ := gap_properties B.ker A.kerᗮ x₀ hx₀
    have h₂ := gap_properties B.ker E x₀ hx₀
    have sqbound {a w : ℝ} (ha : 0≤a) (h : a*‖x‖≤w) : a^2*‖x‖^2 ≤ w^2 := by
      rw [←mul_pow]; exact pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) h 2
    have h3 := invariant_band_energy A hA E hed hD hE hI (x:H)
    have h4 := mul_le_mul_of_nonneg_left (sqbound h₁.1 (h₁.2.2 x)) hm.le
    have h5 := mul_le_mul_of_nonneg_left (sqbound h₂.1 (h₂.2.2 x)) (sub_nonneg.mpr hmt)
    dsimp only [c,k,j]
    nlinarith only [h3,h4,h5]
  refine ⟨hc,hco,coercive_bijective _ hc hco,?_⟩
  intro v g h
  exact h ▸ load_coercive_norm _ hc hco v

/-- The direction in the five-dimensional extremizer is a unit load and its projected response
is the load divided by c. This gives equality for all admissible angular data. -/
theorem load_witness_attains {m t k j : ℝ} (hm : 0<m) (hmt : m≤t) (hk : 0<k)
    (hj : 0≤j) (hjk : j≤k) (hk1 : k≤1) :
    let v := direction k j
    let a := levels m t
    let c := m*k^2+(t-m)*j^2
    let x := fun i => v i/c
    dot v v=1 ∧ (∀ i, normalComponent v x i=0) ∧
      (∀ i, v i * dot v (fun h => a h*x h) = v i) ∧ dot x x=(1/c)^2 := by
  let v := direction k j
  let c := m*k^2+(t-m)*j^2
  have hc : 0<c := add_pos_of_pos_of_nonneg (mul_pos hm (sq_pos_of_pos hk))
    (mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg _))
  obtain ⟨hv,htail,hlast⟩ := direction_facts hj hjk hk1
  change dot v v=1 at hv
  change v 1^2+v 2^2=k^2 at htail
  change v 2^2=j^2 at hlast
  have hA : dot v (fun i => levels m t i*v i)=c := by
    simp [dot,Fin.sum_univ_three,levels,c]
    linear_combination m*htail+(t-m)*hlast
  have scale (f : Fin 3 → ℝ) : dot v (fun i => f i/c)=dot v f/c := by
    unfold dot; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  change dot v v=1 ∧ (∀ i, normalComponent v (fun h => v h/c) i=0) ∧
    (∀ i, v i * dot v (fun h => levels m t h*(v h/c))=v i) ∧
    dot (fun h => v h/c) (fun h => v h/c)=(1/c)^2
  refine ⟨hv,?_,?_,?_⟩
  · intro i; simp [normalComponent,scale,hv]; ring
  · intro i
    have he : (fun h => levels m t h*(v h/c))=(fun h => (levels m t h*v h)/c) := by
      funext h; ring
    rw [he,scale,hA,div_self hc.ne',mul_one]
  · calc
      _ = dot v v/(c*c) := by
        unfold dot; rw [Finset.sum_div]; apply Finset.sum_congr rfl
        intro i _; exact div_mul_div_comm (v i) c (v i) c
      _ = _ := by rw [hv,div_pow,one_pow,pow_two]

/-- The unnumbered primary-solution estimate in §8.1 for the actual normal equations,
with c any certified lower coercivity constant of the reduced kernel compression. -/
theorem load_primary_estimate (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (x f g : H) (u : V) (hx : A x+B.adjoint u=g) (hb : B x=B f)
    {c : ℝ} (hc : 0<c)
    (hco : ∀ v : B.ker, c*‖v‖^2 ≤ inner ℝ (loadCompression A B.ker v) v) :
    ‖x‖^2 ≤ ‖f‖^2+‖g-A (B.kerᗮ.starProjection f)‖^2/c^2 := by
  let P := B.kerᗮ.starProjection
  have sum := B.ker.starProjection_add_starProjection_orthogonal f
  have hker : B (B.ker.starProjection f)=0 := (B.ker.orthogonalProjectionOnto f).property
  have BF : B x=B (P f) := by
    have hh := congrArg B sum
    rw [B.map_add,hker,zero_add] at hh
    exact hb.trans hh.symm
  obtain ⟨v,hv,he⟩ := load_difference A B x (P f) g (A (P f)) u 0 hx (by simp) BF
  have ha := load_coercive_norm _ hc hco v
  rw [he] at ha
  have hp := B.ker.norm_orthogonalProjectionOnto_apply_le (g-A (P f))
  have hh := ha.trans (div_le_div_of_nonneg_right hp hc.le)
  have hs := pow_le_pow_left₀ (norm_nonneg v) hh 2
  rw [div_pow] at hs
  have ho : inner ℝ (v:H) (P f)=0 := (B.kerᗮ.orthogonalProjectionOnto f).property (v:H) v.property
  have decom : (v:H)+P f=x := by rw [hv,sub_add_cancel]
  rw [←decom,norm_add_sq_real,ho,mul_zero,add_zero]
  have ht := pow_le_pow_left₀ (norm_nonneg (P f)) (B.kerᗮ.norm_starProjection_apply_le f) 2
  change ‖(v:H)‖^2 ≤ _ at hs
  linarith only [ht,hs]

/-- Full saddle realization of the sharp load response. The multiplier belongs to v-perp,
the primal load is the same unit v as the angle witness, and the constraint load is zero. -/
theorem load_full_witness {m t b k j : ℝ} (hm : 0<m) (hmt : m≤t) (hb : 0<b)
    (hk : 0<k) (hj : 0≤j) (hjk : j≤k) (hk1 : k≤1) :
    let v := direction k j
    let a := levels m t
    let c := m*k^2+(t-m)*j^2
    ∃ x u : Fin 3 → ℝ,
      dot v v=1 ∧ dot v u=0 ∧
      (∀ i, a i*x i+b*u i=v i ∧ b*normalComponent v x i=0) ∧
      (∀ i, x i=v i/c) ∧ dot x x=(1/c)^2 := by
  let v := direction k j
  let a := levels m t
  let c := m*k^2+(t-m)*j^2
  let x := fun i => v i/c
  let u := fun i => (v i-a i*x i)/b
  obtain ⟨hv,hker,hproj,hn⟩ := load_witness_attains hm hmt hk hj hjk hk1
  change dot v v=1 at hv
  change ∀ i, v i*dot v (fun h => a h*x h)=v i at hproj
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! h
    simp [dot,h] at hv
  have hi' : v i*dot v (fun h => a h*x h)=v i*1 := by rw [mul_one]; exact hproj i
  have he := mul_left_cancel₀ hi hi'
  refine ⟨x,u,hv,?_,?_,fun _ => rfl,hn⟩
  · calc
      dot v u = (dot v v-dot v (fun h => a h*x h))/b := by
        unfold dot u; rw [←Finset.sum_sub_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hv,he,sub_self,zero_div]
  · intro i
    exact ⟨by unfold u; field_simp; ring,by rw [hker i,mul_zero]⟩

omit [CompleteSpace V] in
/-- The two nested angular coefficients in (8.1), including the upper bound on the norm
of the full projected load map and strict improvement when the high mass is positive. -/
theorem load_threshold_inverse_bounds (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hed : E≤A.kerᗮ)
    (v : B.ker) (hv : ‖v‖=1) {m t : ℝ} (hm : 0<m) (hmt : m<t)
    (hk : 0<projectionGap B.ker A.kerᗮ)
    (hD : ∀ x ∈ A.kerᗮ, m*‖x‖^2 ≤ inner ℝ (A x) x)
    (hE : ∀ x ∈ E, t*‖x‖^2 ≤ inner ℝ (A x) x)
    (hI : ∀ x ∈ E, A x ∈ E) :
    let k := projectionGap B.ker A.kerᗮ
    let j := projectionGap B.ker E
    let c := m*k^2+(t-m)*j^2
    let α := sInf {r : ℝ | ∃ x : B.ker, ‖x‖=1 ∧ inner ℝ (A (x:H)) (x:H)=r}
    1/α ≤ 1/c ∧ 1/c ≤ 1/(m*k^2) ∧ (0<j → 1/c < 1/(m*k^2)) := by
  let k := projectionGap B.ker A.kerᗮ
  let j := projectionGap B.ker E
  let c := m*k^2+(t-m)*j^2
  let vals := {r : ℝ | ∃ x : B.ker, ‖x‖=1 ∧ inner ℝ (A (x:H)) (x:H)=r}
  obtain ⟨hc,hco,_,_⟩ := load_two_threshold A B hA E hed v hv hm hmt.le hk hD hE hI
  have hα : c≤sInf vals := by
    apply le_csInf (show vals.Nonempty from ⟨_,v,hv,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    have hh := hco x
    rw [load_compression_form,hx,one_pow,mul_one] at hh
    exact hh
  have hbase : 0<m*k^2 := mul_pos hm (sq_pos_of_pos hk)
  have hmore : 0≤(t-m)*j^2 := mul_nonneg (sub_nonneg.mpr hmt.le) (sq_nonneg _)
  refine ⟨one_div_le_one_div_of_le hc hα,one_div_le_one_div_of_le hbase (le_add_of_nonneg_right hmore),?_⟩
  intro hj
  exact one_div_lt_one_div_of_lt hbase (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hmt) (sq_pos_of_pos hj)))

end Saddle
