import Saddle.NegativeThreshold
import Saddle.OriginalGeometry
import Saddle.OriginalCap
import Saddle.DarcyWitness

/- Separate review of the data in Theorem 5.1 of the December 13 manuscript. -/
namespace DualReview
open Saddle ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem complementPositive (A : H →L[ℝ] H) (hA : A.IsPositive)
    {M : ℝ} (hu : ∀ z, inner ℝ (A z) z ≤ M * ‖z‖ ^ 2) :
    (M • ContinuousLinearMap.id ℝ H - A).IsPositive := by
  constructor
  · intro x y
    change inner ℝ (M • x - A x) y = inner ℝ x (M • y - A y)
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    exact congrArg (_ - ·) (hA.isSymmetric x y)
  · intro x
    change 0 ≤ inner ℝ (M • x - A x) x
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hu x)

theorem lowTop (A : H →L[ℝ] H) (hA : A.IsPositive)
    {M : ℝ} (hu : ∀ z, inner ℝ (A z) z ≤ M * ‖z‖ ^ 2) :
    lowCutoffSpace A M M = ⊤ := by
  have hc := complementPositive A hA hu
  unfold lowCutoffSpace
  rw [sub_self]
  refine top_unique (powerThreshold_maximal _ hc le_rfl ⊤ (fun _ _ => trivial) ?_)
  intro x _
  rw [zero_mul]
  exact hc.inner_nonneg_left x

/-- At the inclusive top cut on the reduced space, every unit vector of
a nonzero input subspace projects with norm one. -/
theorem topGap (A : H →L[ℝ] H) (hA : A.IsPositive)
    {M : ℝ} (hu : ∀ z, inner ℝ (A z) z ≤ M * ‖z‖ ^ 2)
    (P : Submodule ℝ H) (x : P) (hx : ‖x‖ = 1) :
    ∃ h : (lowCutoffSpace A M M).HasOrthogonalProjection,
      @projectionGap H _ _ P (lowCutoffSpace A M M) h = 1 := by
  rw [lowTop A hA hu]
  refine ⟨inferInstance, ?_⟩
  have hleast : IsLeast {v : ℝ | ∃ z : P, ‖z‖ = 1 ∧
      ‖(⊤ : Submodule ℝ H).starProjection (z:H)‖ = v} 1 := by
    have hh (z : P) : (⊤ : Submodule ℝ H).starProjection (z:H) = z :=
      Submodule.starProjection_eq_self_iff.mpr trivial
    refine ⟨⟨x,hx,by rw [hh]; exact hx⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hh]
    exact hz.ge
  exact hleast.csInf_eq

abbrev E := EuclideanSpace ℝ (Fin 2)
def lead (t M : ℝ) : E →L[ℝ] E :=
  (EuclideanSpace.proj (0:Fin 2)).smulRight (EuclideanSpace.single 0 t) +
  (EuclideanSpace.proj (1:Fin 2)).smulRight (EuclideanSpace.single 1 M)

def dir (ν : ℝ) : E := !₂[ν, Real.sqrt (1-ν^2)]
def row (b ν : ℝ) : E →L[ℝ] ℝ := b • innerSL ℝ (dir ν)
def cut (t M b ν : ℝ) :=
  lowCutoffSpace (lead t M) M t ⊓ ((lead t M).ker ⊓ (row b ν).ker)ᗮ

theorem coords (x : E) (t M : ℝ) :
    lead t M x 0 = t*x 0 ∧ lead t M x 1 = M*x 1 := by
  simp [lead, EuclideanSpace.single, mul_comm]

theorem inn (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem diagFacts {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    (lead t M).IsPositive ∧ (∀ x, inner ℝ (lead t M x) x ≤ M*‖x‖^2) ∧ ‖lead t M‖ = M := by
  have hM := ht.trans htM
  refine ⟨⟨?_,?_⟩,?_,le_antisymm ?_ ?_⟩
  · intro x y
    change inner ℝ (lead t M x) y = inner ℝ x (lead t M y)
    rw [inn,inn,(coords x t M).1,(coords x t M).2,(coords y t M).1,(coords y t M).2]
    ring
  · intro x
    change 0 ≤ inner ℝ (lead t M x) x
    rw [inn,(coords x t M).1,(coords x t M).2]
    nlinarith only [mul_nonneg ht (sq_nonneg (x 0)),mul_nonneg hM (sq_nonneg (x 1))]
  · intro x
    rw [inn,(coords x t M).1,(coords x t M).2,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    nlinarith only [mul_le_mul_of_nonneg_right htM (sq_nonneg (x 0))]
  · apply (lead t M).opNorm_le_bound hM
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,
        Fin.sum_univ_two,(coords x t M).1,(coords x t M).2]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htM 2) (sq_nonneg (x 0))]
  · let e : E := EuclideanSpace.single 1 (1:ℝ)
    have he : ‖e‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
    have h : lead t M e = M • e := by
      ext i
      fin_cases i <;> simp [lead,e,EuclideanSpace.single]
    have hd := (lead t M).le_opNorm e
    rwa [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hM,he,mul_one,mul_one] at hd

theorem lineFacts {b ν : ℝ} (hb : 0 < b) (hn : 0 ≤ ν) (ho : ν ≤ 1) :
    ‖dir ν‖ = 1 ∧ dir ν ∈ (row b ν).kerᗮ ∧
    (∀ x ∈ (row b ν).kerᗮ, ∃ c : ℝ, x = c • dir ν) ∧
    constraintBlockGap (row b ν) = b := by
  let v := dir ν
  let B := row b ν
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ν^2 + Real.sqrt (1-ν^2) ^ 2 = 1
      rw [Real.sq_sqrt (by nlinarith)]
      ring
    nlinarith [norm_nonneg v]
  have act (x : E) : B x = b * inner ℝ v x := rfl
  have hvb : B v = b := by rw [act, real_inner_self_eq_norm_sq,hv]; ring
  have hP : v ∈ B.kerᗮ := by
    apply (B.ker.mem_orthogonal _).mpr
    intro x hx
    rw [real_inner_comm]
    exact (mul_eq_zero.mp (show b * inner ℝ v x = 0 from hx)).resolve_left hb.ne'
  have hline (x) (hx : x ∈ B.kerᗮ) : ∃ c : ℝ, x = c • v := by
    let c := inner ℝ v x
    have hk : x - c • v ∈ B.ker := by
      change B (x - c • v) = 0
      rw [map_sub,map_smul,hvb,act,smul_eq_mul]
      dsimp [c]; ring
    have hp := B.kerᗮ.sub_mem hx (B.kerᗮ.smul_mem c hP)
    have hz := (B.ker.mem_orthogonal _).mp hp _ hk
    rw [real_inner_self_eq_norm_sq] at hz
    exact ⟨c,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))⟩
  refine ⟨hv,hP,hline,?_⟩
  have hl : IsLeast {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖ = 1 ∧ ‖B x‖ = q} b := by
    refine ⟨⟨v,hP,hv,by rw [hvb,Real.norm_eq_abs,abs_of_pos hb]⟩,?_⟩
    rintro _ ⟨x,hx,h1,rfl⟩
    obtain ⟨c,rfl⟩ := hline x hx
    rw [norm_smul,hv,mul_one] at h1
    rw [map_smul,norm_smul,h1,hvb,Real.norm_eq_abs,abs_of_pos hb,one_mul]
  exact hl.csInf_eq

theorem directionProjection {b t M ν : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M)
    (hn : 0 ≤ ν) (ho : ν ≤ 1) (hadm : t = M → ν = 1) :
    ‖(cut t M b ν).starProjection (dir ν)‖ = ν := by
  obtain ⟨ha,hu,_⟩ := diagFacts ht htM
  obtain ⟨hv,hP,_⟩ := lineFacts hb hn ho
  have hred : dir ν ∈ ((lead t M).ker ⊓ (row b ν).ker)ᗮ :=
    Submodule.orthogonal_le (show (lead t M).ker ⊓ (row b ν).ker ≤ (row b ν).ker from inf_le_right) hP
  rcases htM.eq_or_lt with heq | hlt
  · have hmem : dir ν ∈ cut t M b ν := by
      refine ⟨?_,hred⟩
      change dir ν ∈ lowCutoffSpace (lead t M) M t
      subst t; rw [lowTop _ ha hu]; trivial
    rw [Submodule.starProjection_eq_self_iff.mpr hmem,hv]
    exact (hadm heq).symm
  let e : E := EuclideanSpace.single 0 ν
  have e0 : e 0 = ν := by simp [e,EuclideanSpace.single]
  have e1 : e 1 = 0 := by simp [e,EuclideanSpace.single]
  have h0 (x : E) (hx : x ∈ lowCutoffSpace (lead t M) M t) : x 1 = 0 := by
    have hh := (lowCutoff_spec _ ha hu hlt).2.1 x hx
    rw [inn,(coords x t M).1,(coords x t M).2,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at hh
    by_contra h
    nlinarith only [hh,mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero h)]
  have hlow : e ∈ lowCutoffSpace (lead t M) M t := by
    let F := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).ker
    have hf : e ∈ F := e1
    refine powerThreshold_maximal _ (complementPositive _ ha hu) (sub_nonneg.mpr htM) F ?_ ?_ hf
    · intro x hx
      change x 1 = 0 at hx
      change M*x 1 - (lead t M x) 1 = 0
      rw [(coords x t M).2,sub_self]
    · intro x hx
      change x 1 = 0 at hx
      change (M-t)*‖x‖^2 ≤ inner ℝ (M • x - lead t M x) x
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inn,
        (coords x t M).1,(coords x t M).2,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,hx]
      exact le_of_eq (by ring)
  have he : e ∈ cut t M b ν := by
    refine ⟨hlow,?_⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro x ⟨hax,hbx⟩
    change lead t M x = 0 at hax
    have hx : x 1 = 0 := by
      have hh : M * x 1 = 0 := (coords x t M).2.symm.trans (by rw [hax]; rfl)
      exact (mul_eq_zero.mp hh).resolve_left (ht.trans_lt hlt).ne'
    have ho' := (Submodule.mem_orthogonal _ _).mp hP x hbx
    rw [inn,hx,zero_mul,add_zero] at ho'
    rw [inn,e0,e1,mul_zero,add_zero]
    exact ho'
  have hh : (cut t M b ν).starProjection (dir ν) = e := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero he
    intro w hw
    rw [inner_sub_left,inn,inn,h0 w hw.1,mul_zero,mul_zero,e0]
    change ν * w 0 + 0 - (ν * w 0 + 0) = 0
    ring
  rw [hh]
  simp [e,EuclideanSpace.single,PiLp.norm_single,abs_of_nonneg hn]

theorem exactGap {b t M ν : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M)
    (hn : 0 ≤ ν) (ho : ν ≤ 1) (hadm : t = M → ν = 1) :
    projectionGap (row b ν).kerᗮ (cut t M b ν) = ν := by
  obtain ⟨hv,hP,hline,_⟩ := lineFacts hb hn ho
  have hh := directionProjection hb ht htM hn ho hadm
  have hl : IsLeast {q : ℝ | ∃ x : (row b ν).kerᗮ, ‖x‖ = 1 ∧
        ‖(cut t M b ν).starProjection (x:E)‖ = q} ν := by
    refine ⟨⟨⟨dir ν,hP⟩,hv,hh⟩,?_⟩
    rintro _ ⟨⟨x,hx⟩,h1,rfl⟩
    change ‖x‖ = 1 at h1
    change ν ≤ ‖(cut t M b ν).starProjection x‖
    obtain ⟨c,rfl⟩ := hline x hx
    rw [norm_smul,hv,mul_one] at h1
    rw [map_smul,norm_smul,h1,hh,one_mul]
  exact hl.csInf_eq

/-- The low space used to measure the datum is the largest invariant subspace
of the reduced primal space with the required upper form bound. -/
theorem reducedLow {t M : ℝ} (b ν : ℝ) (ht : 0 ≤ t) (htM : t ≤ M) :
    IsGreatest {F : Submodule ℝ E | F ≤ primalSpace (lead t M) (row b ν) ∧
      (∀ x ∈ F, lead t M x ∈ F) ∧ (∀ x ∈ F, inner ℝ (lead t M x) x ≤ t*‖x‖^2)}
      (cut t M b ν) := by
  obtain ⟨ha,hu,_⟩ := diagFacts ht htM
  have htop (heq : t = M) : lowCutoffSpace (lead t M) M t = ⊤ := by
    subst t; exact lowTop _ ha hu
  refine ⟨⟨inf_le_right,?_,?_⟩,?_⟩
  · rintro x ⟨hx,_⟩
    constructor
    · rcases htM.eq_or_lt with h|h
      · rw [htop h]; trivial
      exact (lowCutoff_spec _ ha hu h).2.2 x hx
    · apply (Submodule.mem_orthogonal _ _).mpr
      rintro z ⟨hz,_⟩
      have h : inner ℝ z (lead t M x) = inner ℝ (lead t M z) x := (ha.isSymmetric z x).symm
      rw [h,show lead t M z = 0 from hz,inner_zero_left]
  · rintro x ⟨hx,_⟩
    rcases htM.eq_or_lt with h|h
    · subst t; exact hu x
    exact (lowCutoff_spec _ ha hu h).2.1 x hx
  · rintro F ⟨hred,hi,hf⟩
    refine le_inf (powerThreshold_maximal _ (complementPositive _ ha hu)
      (sub_nonneg.mpr htM) F ?_ ?_) hred
    · intro x hx
      exact F.sub_mem (F.smul_mem M hx) (hi x hx)
    · intro x hx
      change (M-t)*‖x‖^2 ≤ inner ℝ (M • x - lead t M x) x
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      linarith only [hf x hx]

def vec (u : E × ℝ) : Fin 3 → ℝ := ![u.1 0,u.1 1,u.2]

theorem matrixAction (b t M ν : ℝ) (u : E × ℝ) :
    vec (block (lead t M) (row b ν) u) = (negWitnessMatrix b t M ν).mulVec (vec u) := by
  rcases u with ⟨x,y⟩
  have hB (w : E) : row b ν w = b * inner ℝ (dir ν) w := rfl
  have hadj : (row b ν).adjoint y = (b*y) • dir ν := by
    apply ext_inner_right ℝ
    intro w
    rw [adjoint_inner_left,real_inner_smul_left,hB, Real.inner_apply]
    ring
  change vec (lead t M x + (row b ν).adjoint y, row b ν x) = _
  rw [hadj,hB,inn]
  ext i
  fin_cases i <;> simp [vec, negWitnessMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, (coords x t M).1, (coords x t M).2, dir] <;> ring

/-- One and the same matrix, including zero, coincident and extreme cut data. -/
theorem witness {b t M ν : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M)
    (hn : 0 ≤ ν) (ho : ν ≤ 1) (hadm : t = M → ν = 1) :
    (lead t M).IsPositive ∧ ‖lead t M‖ = M ∧
    constraintBlockGap (row b ν) = b ∧
    projectionGap (row b ν).kerᗮ (cut t M b ν) = ν ∧
    (∀ u, vec (block (lead t M) (row b ν) u) =
        (negWitnessMatrix b t M ν).mulVec (vec u)) ∧
    IsGreatest {lam : ℝ | lam < 0 ∧ lam ∈ spectrum ℝ (negWitnessMatrix b t M ν)}
      (-negThresholdEdge b t M ν) :=
  ⟨(diagFacts ht htM).1,(diagFacts ht htM).2.2,(lineFacts hb hn ho).2.2.2,
    exactGap hb ht htM hn ho hadm, matrixAction b t M ν,negWitness_attains hb ht htM hn ho⟩


theorem vecBijective : Function.Bijective vec := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun z => (!₂[z 0,z 1],z 2),?_,?_⟩
  · rintro ⟨x,y⟩
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  · intro z
    funext i
    fin_cases i <;> rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Exclusion using the original data, even when the original B is not onto.
The gap is measured on the constraint-kernel complement in the reduced
space, with the exact low projection of the compressed operator. -/
theorem originalDual (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (hb : 0 < constraintBlockGap B) {t : ℝ} (ht : 0 ≤ t) (htM : t ≤ ‖A‖) :
    let R := reducedA A B
    let F := reducedB A B
    let G := lowCutoffSpace R ‖A‖ t
    ∃ _inst : G.HasOrthogonalProjection,
      let ν := projectionGap F.kerᗮ G
      let b := constraintBlockGap B
      let d := negThresholdEdge b t ‖A‖ ν
      0 ≤ ν ∧ ν ≤ 1 ∧ (t = ‖A‖ → ν = 1) ∧
      (∃ W : V →L[ℝ] H, B ∘L W ∘L B = B ∧ W ∘L B ∘L W = W ∧
        (B ∘L W).IsSymmetric ∧ (W ∘L B).IsSymmetric ∧ b = ‖W‖⁻¹) ∧
      0 < d ∧ d = negThresholdFn b t ‖A‖ ν d ∧
      (Real.sqrt (t ^ 2 + 4 * b ^ 2 * ν ^ 2) - t) / 2 ≤ d ∧
      (ν = 0 → d = 2*b^2/(Real.sqrt (‖A‖^2+4*b^2) + ‖A‖)) ∧
      ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
        z.im = 0 ∧ (z.re < 0 → z.re ≤ -d) := by
  intro R F G
  have hR : R.IsPositive := load_compression_positive A ha (primalSpace A B)
  have hu (x) : inner ℝ (R x) x ≤ ‖A‖*‖x‖^2 := by
    rw [← original_reduced_norm A B ha, sq, ← mul_assoc]
    exact (real_inner_le_norm (R x) x).trans (mul_le_mul_of_nonneg_right (R.le_opNorm x) (norm_nonneg x))
  have hT (he : t = ‖A‖) : G = ⊤ := by
    unfold G
    rw [he,lowTop _ hR hu]
  let : CompleteSpace G := powerThreshold_complete _ (complementPositive R hR hu) _
  refine ⟨inferInstance,?_⟩
  intro ν b d
  have hv : ∃ x : F.kerᗮ, ‖x‖ = 1 := by
    by_contra h
    have empty : {q : ℝ | ∃ x ∈ F.kerᗮ, ‖x‖=1 ∧ ‖F x‖=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x,hx,hn,_⟩
      exact h ⟨⟨x,hx⟩,hn⟩
    have hf : 0 < constraintBlockGap F := (original_reduced_block_constants A B ha).2.symm ▸ hb
    unfold constraintBlockGap at hf
    rw [empty, Real.sInf_empty] at hf
    exact lt_irrefl _ hf
  obtain ⟨x,hx⟩ := hv
  obtain ⟨hn,ho,hnu⟩ := gap_properties F.kerᗮ G x hx
  have hadm (he : t = ‖A‖) : ν = 1 := by
    have hl : IsLeast {q : ℝ | ∃ z : F.kerᗮ, ‖z‖ = 1 ∧
        ‖G.starProjection z.val‖ = q} 1 := by
      have hp (z : F.kerᗮ) : G.starProjection z.val = z.val :=
        Submodule.starProjection_eq_self_iff.mpr (by rw [hT he]; trivial)
      refine ⟨⟨x,hx,by rw [hp]; exact hx⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rw [hp]; exact hz.ge
    exact hl.csInf_eq
  have hi : ∀ z ∈ G, R z ∈ G := by
    rcases htM.eq_or_lt with h|h
    · rw [hT h]; exact fun _ _ => trivial
    exact (lowCutoff_spec R hR hu h).2.2
  have hlo : ∀ z ∈ G, inner ℝ (R z) z ≤ t*‖z‖^2 := by
    rcases htM.eq_or_lt with h|h
    · intro z _; rw [h]; exact hu z
    exact (lowCutoff_spec R hR hu h).2.1
  have hspec := negThresholdEdge_spec hb ht htM hn ho
  refine ⟨hn,ho,hadm,constraint_penrose_gap B hb,hspec.1,hspec.2.1,
    negThresholdEdge_sqrt_lower hb ht htM hn ho,?_,?_⟩
  · intro h
    unfold d
    rw [h]
    exact negThresholdEdge_at_zero hb ht htM
  · intro z hz
    rw [complexified_block_spectrum A B ha.isSymmetric] at hz
    obtain ⟨s,hs,rfl⟩ := hz
    refine ⟨rfl,?_⟩
    change s < 0 → s ≤ -d
    intro hs0
    by_contra! hh
    have hr := (nonzero_reduction A B ha.isSymmetric hs0.ne).mp hs
    have surj := reduced_onto A B ha.isSymmetric
      (closed_range_of_constraint_gap B hb (constraintBlockGap_bound B))
    have hneg := negative_threshold_exclusion R F hR surj G ht htM hb hn ho hu hi hlo
      (original_reduced_constraint_bound A B ha) (fun w hw => hnu ⟨w,hw⟩)
      (neg_pos.mpr hs0) (show -s < d by linarith only [hh])
    rw [neg_neg] at hneg
    exact hneg hr

end
end DualReview
