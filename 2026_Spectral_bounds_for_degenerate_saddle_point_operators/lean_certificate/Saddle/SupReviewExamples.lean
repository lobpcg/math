import Saddle.SupFiniteWitness
import Saddle.PublishedComparisons
import Saddle.Benchmark
import Saddle.NegativeThreshold

/-!
# Exact estimates and counterexamples used in the review

The numerical examples describe real arithmetic. They concern the bracket
and the stopping condition, independently of any floating-point implementation.
-/

namespace Saddle
open ContinuousLinearMap

/-- Explicit upper bounds on the positive cubic root. -/
theorem review_ksz_bounds {b t c : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t) :
    root b t c ≤ c ∧ root b t c ≤ b * Real.sqrt (c/t) := by
  obtain ⟨⟨hr,hm⟩,hp⟩ := root_spec hb hc hct
  have ht := hc.trans_le hct
  have hrb := hm.trans (min_le_right ..)
  have hrt := hm.trans (min_le_left ..)
  unfold cubic at hp
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
    nlinarith only [hp, mul_nonneg (sq_nonneg (root b t c)) (sub_nonneg.mpr hrt)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ ht]
    nlinarith only [hp, mul_nonneg hr.le (sub_nonneg.mpr
      (pow_le_pow_left₀ hr.le hrb 2))]

/-- The first positive Gould–Simoncini root exists and has an explicit upper bound. -/
theorem review_gs_bound {b M c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcM : c ≤ M) :
    ∃ g, IsLeast {s : ℝ | 0 < s ∧ gsCubic b M c s = 0} g ∧
      g < root b M c ∧ M^2 * g = (b^2-g^2)*(c-g) ∧ g ≤ b^2*c/M^2 := by
  obtain ⟨s,hs,_,hz⟩ := gs_smaller_root hb hc hcM
  let S := {r : ℝ | 0 ≤ r ∧ gsCubic b M c r = 0}
  have hclosed : IsClosed S :=
    isClosed_le continuous_const continuous_id |>.inter
      (isClosed_eq (show Continuous (gsCubic b M c) by unfold gsCubic; fun_prop) continuous_const)
  have hmem : sInf S ∈ S := hclosed.csInf_mem ⟨s,hs.le,hz⟩ ⟨0,fun _ h => h.1⟩
  let g := sInf S
  obtain ⟨hg0,hg⟩ : 0 ≤ g ∧ gsCubic b M c g = 0 := hmem
  have hpos : 0 < g := by
    apply lt_of_le_of_ne hg0
    intro he
    rw [← he] at hg
    exact (mul_pos (sq_pos_of_pos hb) hc).ne' (by simpa [gsCubic] using hg)
  have hleast : IsLeast {r : ℝ | 0 < r ∧ gsCubic b M c r = 0} g :=
    ⟨⟨hpos,hg⟩,fun _ h => csInf_le (s:=S) ⟨0,fun _ hr => hr.1⟩ ⟨h.1.le,h.2⟩⟩
  have hlt := gs_first_root_lt hb hc hcM hleast
  have hgc := hlt.trans_le (review_ksz_bounds hb hc hcM).1
  have heq : M^2 * g = (b^2-g^2)*(c-g) := by unfold gsCubic at hg; linarith
  refine ⟨g,hleast,hlt,heq,?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos (hc.trans_le hcM)), mul_comm, heq]
  exact mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ hg0)
    (sub_nonneg.mpr hgc.le) (sq_nonneg _)

/-- Elementary two-sided bounds on the classical negative magnitude. -/
theorem review_negative_bounds {b M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    b^2/(M+b) ≤ 2*b^2/(Real.sqrt (M^2+4*b^2)+M) ∧
    2*b^2/(Real.sqrt (M^2+4*b^2)+M) ≤ b^2/M := by
  have hl : M ≤ Real.sqrt (M^2+4*b^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hu : Real.sqrt (M^2+4*b^2) ≤ M+2*b :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_pos hM hb]⟩
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b)]

/-- The entire proposed search interval starting at 10⁻¹⁵ misses this root. -/
theorem review_tiny_root :
    let f := negThresholdFn (1/10^9) 1 2 (1/2)
    let d := negThresholdEdge (1/10^9) 1 2 (1/2)
    0 < d ∧ d = f d ∧ d ≤ 1/1600000000000000000 ∧ d < 1/10^15 ∧
    ∀ s : ℝ, 1/10^15 ≤ s → f s < s := by
  intro f d
  have hbound (s : ℝ) (hs : 0 ≤ s) : f s ≤ 1/1600000000000000000 := by
    have h : f s ≤ f 0 := by
      unfold f negThresholdFn
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply add_le_add <;> apply div_le_div_of_nonneg_left <;> norm_num <;> linarith
    exact h.trans (by norm_num [f,negThresholdFn])
  obtain ⟨h,hf,_⟩ := negThresholdEdge_spec (b:=1/10^9) (t:=1) (M:=2) (ν:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : d ≤ 1/1600000000000000000 := hf.trans_le (hbound d h.le)
  have ht : (1:ℝ)/1600000000000000000 < 1/10^15 := by norm_num
  exact ⟨h,hf,hd,hd.trans_lt ht,fun s hs =>
    (hbound s (le_trans (by norm_num) hs)).trans_lt (ht.trans_le hs)⟩

section Benchmark
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The minimum norm over unit inputs is zero whenever there are fewer
output coordinates. This includes a zero-dimensional output space. -/
theorem review_projection_dimension [FiniteDimensional ℝ V] (T : H →L[ℝ] V)
    (hd : Module.finrank ℝ V < Module.finrank ℝ H) :
    (∃ x, ‖x‖ = 1 ∧ T x = 0) ∧ IsLeast {s : ℝ | ∃ x, ‖x‖ = 1 ∧ ‖T x‖ = s} 0 := by
  have hker : T.ker ≠ ⊥ := fun h => hd.not_ge
    (LinearMap.finrank_le_finrank_of_injective (f:=T.toLinearMap) (LinearMap.ker_eq_bot.mp h))
  obtain ⟨z,hz,hz0⟩ := T.ker.ne_bot_iff.mp hker
  have hT : T z = 0 := hz
  let x := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hTx : T x = 0 := by simp [x,hT]
  refine ⟨⟨x,hx,hTx⟩,⟨x,hx,by rw [hTx,norm_zero]⟩,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact norm_nonneg _

variable [CompleteSpace H] [CompleteSpace V]

/-- The operator used in the benchmark search when the trial shift is positive. -/
noncomputable def reviewShift (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) :=
  A + s⁻¹ • B.adjoint.comp B - s • ContinuousLinearMap.id ℝ H

theorem review_shift_form (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) (x : H) :
    inner ℝ (reviewShift A B s x) x =
      inner ℝ (A x) x + s⁻¹ * ‖B x‖^2 - s * ‖x‖^2 := by
  simp [reviewShift,inner_sub_left,inner_add_left,real_inner_smul_left,
    adjoint_inner_left]

/-- A unit vector in the kernel gives a nonpositive test at the upper
bracket and bounds every feasible shift. -/
theorem review_benchmark_bracket (A : H →L[ℝ] H) (B : H →L[ℝ] V) {x : H}
    (hx : ‖x‖ = 1) (hxB : B x = 0) :
    inner ℝ (reviewShift A B ‖A‖ x) x ≤ 0 ∧ bound A B ≤ ‖A‖ := by
  have ha : inner ℝ (A x) x ≤ ‖A‖ := by
    have h := (real_inner_le_norm (A x) x).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x))
    simpa only [hx,mul_one] using h
  constructor
  · simpa [review_shift_form,hx,hxB,sub_nonpos] using ha
  · refine csSup_le ⟨0,le_rfl,fun z => by simp [energy]⟩ ?_
    rintro s ⟨hs,he⟩
    by_contra! h
    have hs0 := (norm_nonneg A).trans_lt h
    have he' := he x
    simp only [energy,hxB,hx,norm_zero,sq,zero_mul,mul_one,add_zero] at he'
    nlinarith only [he',mul_lt_mul_of_pos_left (ha.trans_lt h) hs0]

end Benchmark

local notation "ReviewPlane" => EuclideanSpace ℝ (Fin 2)

/-- The true benchmark is 2, whereas stopping at the constraint gap with
a nonnegative smallest eigenvalue returns 1. -/
theorem review_benchmark_counterexample :
    let A : ReviewPlane →L[ℝ] ReviewPlane := (2:ℝ) • ContinuousLinearMap.id ℝ ReviewPlane
    let B : ReviewPlane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let b := constraintBlockGap B
    let h : ℝ → ℝ := fun s => 2 - s
    A.IsPositive ∧ Function.Surjective B ∧ (∃ x, ‖x‖ = 1 ∧ B x = 0) ∧
    (∀ x, B.adjoint (B x) = EuclideanSpace.single 1 (x 1)) ∧ b = 1 ∧
    (∀ s : ℝ, 0 < s → IsLeast (spectrum ℝ (reviewShift A B s)) (h s)) ∧
    bound A B = 2 ∧ 0 < h b ∧ (if 0 ≤ h b then b else bound A B) = 1 := by
  intro A B b h
  let e (i : Fin 2) : ReviewPlane := EuclideanSpace.single i (1:ℝ)
  have he (i) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  have he0 : B (e 0) = 0 := by change (e 0) 1 = 0; simp [e,EuclideanSpace.single]
  have hA (x : ReviewPlane) : A x = (2:ℝ) • x := rfl
  have hB (x : ReviewPlane) : B x = x 1 := rfl
  have hgap : b = 1 := by
    have hleast : IsLeast {s : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖ = 1 ∧ ‖B x‖ = s} 1 := by
      refine ⟨⟨e 1,?_,he 1,?_⟩,?_⟩
      · apply (B.ker.mem_orthogonal _).mpr
        intro x hx
        have hzero : x 1 = 0 := hx
        simp [e,EuclideanSpace.inner_single_right,hzero]
      · simp [hB,e,EuclideanSpace.single]
      · rintro _ ⟨x,hx,hx1,rfl⟩
        have hh := (B.ker.mem_orthogonal _).mp hx (e 0) he0
        have hz : x 0 = 0 := by simpa [e,EuclideanSpace.inner_single_left] using hh
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [hB,Real.norm_eq_abs,sq_abs,←hx1,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,hz]
        simp
    exact hleast.csInf_eq
  have hb : bound A B = 2 := by
    have hfeas (x : ReviewPlane) : 0 ≤ energy A B 2 x := by
      rw [energy,hA,real_inner_smul_left,real_inner_self_eq_norm_sq]
      nlinarith only [sq_nonneg (B x)]
    have hg := benchmark_max A B (he 0) (show (0:ℝ) < 2 by norm_num) hfeas
    have he' := hg.1.2 (e 0)
    rw [energy,hA,real_inner_smul_left,real_inner_self_eq_norm_sq,he,he0,norm_zero] at he'
    have hle : 2 ≤ bound A B := hg.2 ⟨by norm_num,hfeas⟩
    exact le_antisymm (by nlinarith) hle
  refine ⟨?_,?_,⟨e 0,he 0,he0⟩,?_,hgap,?_,hb,?_,?_⟩
  · apply A.isPositive_iff.mpr
    constructor
    · intro x y
      change inner ℝ (A x) y = inner ℝ x (A y)
      rw [hA,hA,real_inner_smul_left,real_inner_smul_right]
    · intro x
      rw [hA,real_inner_smul_left,real_inner_self_eq_norm_sq]
      positivity
  · intro y
    exact ⟨EuclideanSpace.single 1 y,by simp [hB,EuclideanSpace.single]⟩
  · intro x
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left,Real.inner_apply,hB,hB,EuclideanSpace.inner_single_left]
    simp
  · intro s hs
    constructor
    · apply (cap_finite_spectrum_iff _ _).mpr
      refine ⟨e 0,norm_ne_zero_iff.mp (by rw [he]; norm_num),?_⟩
      simp [reviewShift,hA,he0,h,sub_smul]
    · intro r hr
      obtain ⟨w,hw,hw'⟩ := (cap_finite_spectrum_iff _ _).mp hr
      have hf := review_shift_form A B s w
      rw [hw',hA,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hf
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
      dsimp [h]
      rw [hf,sub_mul]
      exact sub_le_sub (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg _))) le_rfl
  · norm_num [h,hgap]
  · norm_num [h,hgap]

/-- A thin row has one positive singular value, although a unit input
attains output zero. The one-dimensional left Gram operator is the identity. -/
theorem review_projection_row :
    let T : ReviewPlane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    (∀ y, T (T.adjoint y) = y) ∧
    (∃ x, ‖x‖ = 1 ∧ T x = 0) ∧ IsLeast {s : ℝ | ∃ x, ‖x‖ = 1 ∧ ‖T x‖ = s} 0 := by
  intro T
  refine ⟨?_,review_projection_dimension T (by simp)⟩
  intro y
  have heq : T.adjoint y = EuclideanSpace.single 0 y := by
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left,Real.inner_apply,EuclideanSpace.inner_single_left]
    simp [T]
  rw [heq]
  change (EuclideanSpace.single (0:Fin 2) y) 0 = y
  simp [EuclideanSpace.single]

noncomputable def movingLevels (M : ℝ) (i : ℕ) := (i : ℝ) * M

noncomputable def movingAngles (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => Real.sqrt (1/M)
  | _ => 0

noncomputable def movingLeading (M : ℝ) : ReviewPlane →L[ℝ] ReviewPlane :=
  capDiagonal (multiLevels 1 (movingLevels M))

noncomputable def movingVector (M : ℝ) : ReviewPlane :=
  WithLp.toLp 2 (multiDirection 1 (movingAngles M))

/-- A diagonal pair with a single admissible cap under the leading-gap rule. -/
theorem review_moving_leading {M : ℝ} (hM : 1 ≤ M) :
    let A := movingLeading M
    (∀ x, A x 0 = 0 ∧ A x 1 = M * x 1) ∧ leadingBlockGap A = M := by
  intro A
  have hpos : 0 < M := zero_lt_one.trans_le hM
  let e (i : Fin 2) : ReviewPlane := EuclideanSpace.single i (1:ℝ)
  have he (i) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  have hA (x : ReviewPlane) : A x 0 = 0 ∧ A x 1 = M * x 1 := by
    simp [A,movingLeading,capDiagonal_coord,multiLevels,movingLevels]
  have ha0 : A (e 0) = 0 := by
    ext i
    fin_cases i
    · exact (hA _).1
    · change A (e 0) 1 = 0
      rw [(hA _).2]
      simp [e,EuclideanSpace.single]
  have hh (x : ReviewPlane) (hx : x ∈ A.kerᗮ) (hx1 : ‖x‖ = 1) :
      inner ℝ (A x) x = M := by
    have h := (A.ker.mem_orthogonal _).mp hx (e 0) ha0
    have hz : x 0 = 0 := by simpa [e,EuclideanSpace.inner_single_left] using h
    have heq : A x = M • x := by
      ext i
      fin_cases i
      · change A x 0 = M * x 0
        rw [(hA x).1, hz, mul_zero]
      · exact (hA x).2
    rw [heq,real_inner_smul_left,real_inner_self_eq_norm_sq,hx1,one_pow,mul_one]
  have h1 : e 1 ∈ A.kerᗮ := by
    apply (A.ker.mem_orthogonal _).mpr
    intro x hx
    have heq : A x = 0 := hx
    have hz : x 1 = 0 := (mul_eq_zero.mp ((hA x).2.symm.trans
      (show A x 1 = 0 by rw [heq]; rfl))).resolve_left hpos.ne'
    simp [e,EuclideanSpace.inner_single_right,hz]
  have hl : IsLeast {s : ℝ | ∃ x ∈ A.kerᗮ, ‖x‖ = 1 ∧ inner ℝ (A x) x = s} M := by
    refine ⟨⟨e 1,h1,he 1,hh _ h1 (he 1)⟩,?_⟩
    rintro _ ⟨x,hx,hx1,rfl⟩
    exact (hh x hx hx1).ge
  exact ⟨hA,hl.csInf_eq⟩

/-- A cap that moves with contrast can have coercivity one even when the
maximum over all cap certificates tends to zero. The multiplier space is
the one-dimensional orthogonal complement of the displayed kernel vector. -/
theorem review_moving_cap {M : ℝ} (hM : 1 ≤ M) :
    let A := movingLeading M
    let v := movingVector M
    let B := capProjection v 1
    ∃ hA : A.IsPositive,
      ‖A‖ = M ∧ leadingBlockGap A = M ∧ A.ker ⊓ B.ker = ⊥ ∧
      B.ker = ℝ ∙ v ∧ ‖v‖ = 1 ∧
      v 0 = Real.sqrt (1 - 1/M) ∧ v 1 = 1/Real.sqrt M ∧
      Module.finrank ℝ (ℝ ∙ v)ᗮ = 1 ∧ Function.Surjective B ∧
      constraintBlockGap B = 1 ∧
      rayleighLower (hilbertCap A hA M) B.ker = 1 ∧
      ∀ u : ℝ, 0 < u → u ≤ M →
        let c := rayleighLower (hilbertCap A hA u) B.ker
        c = u/M ∧ 0 < root 1 u c ∧ root 1 u c ≤ 1/Real.sqrt M := by
  intro A v B
  have hpos := zero_lt_one.trans_le hM
  have h01 : 0 < 1/M := by positivity
  have hsqrt := Real.sq_sqrt h01.le
  have ht : StrictMono (movingLevels M) := by
    intro i j h
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hpos
  have hanti : Antitone (movingAngles M) := by
    apply antitone_nat_of_succ_le
    rintro (_|_|i)
    · change Real.sqrt (1/M) ≤ 1
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one,by simpa using (div_le_self (show (0:ℝ) ≤ 1 by norm_num) hM)⟩
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hnn : ∀ i, 0 ≤ movingAngles M i := by
    rintro (_|_|i) <;> norm_num [movingAngles]
  have hk1 : 0 < movingAngles M 1 := Real.sqrt_pos.mpr h01
  have ht0 : movingLevels M 0 = 0 := by simp [movingLevels]
  obtain ⟨hA,hnorm,hker,hv,hdim,hsurj,_,_,_,_⟩ :=
    sampled_caps_attained (k:=1) (b:=1) zero_lt_one le_rfl ht ht0 rfl rfl hanti hnn hk1
  obtain ⟨hcommon,hb,_⟩ :=
    sampled_caps_exact_gap (k:=1) (b:=1) zero_lt_one le_rfl ht ht0 rfl rfl hanti hnn hk1
  have hv1 : v 1 = Real.sqrt (1/M) := by
    norm_num [v,movingVector,multiDirection,multiWeight,movingAngles,hsqrt]
  have hcap (u : ℝ) (hu : 0 < u) (huM : u ≤ M) :
      rayleighLower (hilbertCap A hA u) B.ker = u/M := by
    have he : B.ker = ℝ ∙ v := hker
    rw [he,cap_rayleigh_line v hv]
    change inner ℝ (hilbertCap (capDiagonal (multiLevels 1 (movingLevels M))) hA u v) v = _
    rw [capDiagonal_capped _ hA hu, capDiagonal, diagonal_map_form, Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_repr, multiLevels, movingLevels]
    norm_num [min_eq_left hu.le,min_eq_right huM,hv1,←sq,Real.sq_sqrt hpos.le]
    ring
  refine ⟨hA,?_,(review_moving_leading hM).2,hcommon,hker,hv,?_,?_,hdim,hsurj,hb,?_,?_⟩
  · simpa only [movingLevels,Nat.cast_one,one_mul] using! hnorm
  · norm_num [v,movingVector,multiDirection,multiWeight,movingAngles,Real.sq_sqrt hpos.le]
  · rw [hv1,Real.sqrt_div zero_le_one,Real.sqrt_one]
  · rw [hcap M hpos le_rfl,div_self hpos.ne']
  · intro u hu huM c
    have hc : c = u/M := hcap u hu huM
    have hcp : 0 < c := hc.symm ▸ div_pos hu hpos
    have hcu : c ≤ u := hc.trans_le (div_le_self hu.le hM)
    refine ⟨hc,(root_spec zero_lt_one hcp hcu).1.1,?_⟩
    have hratio : c/u = 1/M := by rw [hc]; field_simp
    have h := (review_ksz_bounds zero_lt_one hcp hcu).2
    rw [hratio,Real.sqrt_div zero_le_one,Real.sqrt_one,one_mul] at h
    exact h

/-- No uniform cap-root bound follows from a positive coercivity at a
moving cap, even for unit constraint gap in this two-dimensional family. -/
theorem review_moving_cap_small {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧
      let A := movingLeading M
      let B := capProjection (movingVector M) 1
      ∃ hA : A.IsPositive, constraintBlockGap B = 1 ∧
        rayleighLower (hilbertCap A hA M) B.ker = 1 ∧
        ∀ u : ℝ, 0 < u → u ≤ M →
          root 1 u (rayleighLower (hilbertCap A hA u) B.ker) < ε := by
  let M := 1 + (ε⁻¹)^2
  have hM : 1 ≤ M := le_add_of_nonneg_right (sq_nonneg _)
  have hlt : ε⁻¹ < Real.sqrt M := Real.lt_sqrt_of_sq_lt
    (by dsimp [M]; linarith)
  have hs : 1/Real.sqrt M < ε := by
    rw [one_div,inv_lt_comm₀ (by positivity) hε]
    exact hlt
  obtain ⟨hA,_,_,_,_,_,_,_,_,_,hb,hcap,hu⟩ := review_moving_cap hM
  exact ⟨M,hM,hA,hb,hcap,fun u h h' => (hu u h h').2.2.trans_lt hs⟩

end Saddle
