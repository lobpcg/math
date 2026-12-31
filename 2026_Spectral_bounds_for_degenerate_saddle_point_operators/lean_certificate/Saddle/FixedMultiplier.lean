import Saddle.ProductInverse
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

namespace Saddle
open ContinuousLinearMap Function

variable {E F H V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Square root near the identity in the real Hilbert operator algebra,
constructed by a contraction on a closed operator ball. -/
theorem square_root_near_identity (R : E →L[ℝ] E) (hs : IsSelfAdjoint R) (hr : ‖R‖<1) :
    ∃ S : E →L[ℝ] E, IsSelfAdjoint S ∧ IsUnit S ∧ S*S=1-R := by
  let q : ℝ := (1+‖R‖)/2
  have hq : 0 ≤ q := by dsimp [q];linarith [norm_nonneg R]
  have hq1 : q < 1 := by dsimp [q];linarith
  let K : NNReal := ⟨q,hq⟩
  let T := Metric.closedBall (0 : E →L[ℝ] E) q
  have hx (x : T) : ‖(x : E →L[ℝ] E)‖ ≤ q := by
    have hh : dist (x:E →L[ℝ] E) 0 ≤ q := x.property
    rwa [dist_zero_right] at hh
  let f (x : E →L[ℝ] E) := (1/2 : ℝ) • (R+x*x)
  have maps (x : T) : f x ∈ T := by
    change dist _ 0 ≤ q
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have hxx : ‖(x : E →L[ℝ] E)‖*‖(x : E →L[ℝ] E)‖ ≤ q*q :=
      mul_le_mul (hx x) (hx x) (norm_nonneg _) hq
    have hqdef : 2*q=1+‖R‖ := by dsimp [q];ring
    nlinarith only [hxx,norm_mul_le (x : E →L[ℝ] E) x,norm_add_le R ((x:E →L[ℝ] E)*x),
      mul_nonneg hq (sub_nonneg.mpr hq1.le),hqdef,hq1]
  let g (x : T) : T := ⟨f x,maps x⟩
  have hc : ContractingWith K g := by
    refine ⟨hq1,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (f x) (f y) ≤ q*dist (x:E →L[ℝ] E) y
    rw [dist_eq_norm,dist_eq_norm]
    have diff : f x-f y=(1/2 : ℝ) • (((x:E →L[ℝ] E)-y)*x+(y:E →L[ℝ] E)*(x-y)) := by
      unfold f; rw [← smul_sub]; congr 1; noncomm_ring
    rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have h1 := norm_mul_le ((x:E →L[ℝ] E)-y) (x:E →L[ℝ] E)
    have h2 := norm_mul_le (y:E →L[ℝ] E) ((x:E →L[ℝ] E)-y)
    nlinarith only [h1,h2,norm_add_le (((x:E →L[ℝ] E)-y)*x) ((y:E →L[ℝ] E)*(x-y)),
      mul_le_mul_of_nonneg_left (hx x) (norm_nonneg ((x:E →L[ℝ] E)-y)),
      mul_le_mul_of_nonneg_right (hx y) (norm_nonneg ((x:E →L[ℝ] E)-y))]
  let : Nonempty T := ⟨⟨0,Metric.mem_closedBall_self hq⟩⟩
  let : CompleteSpace T := Metric.isClosed_closedBall.completeSpace_coe
  let X := hc.fixedPoint g
  have hfix : f (X : E →L[ℝ] E)=X := congrArg Subtype.val hc.fixedPoint_isFixedPt
  let Y : T := ⟨star (X:E →L[ℝ] E),by
    change dist (star (X:E →L[ℝ] E)) 0 ≤ q
    rw [dist_zero_right]; exact ((ContinuousLinearMap.adjoint.norm_map (X:E →L[ℝ] E)).le).trans (hx X)⟩
  have hY : IsFixedPt g Y := by
    apply Subtype.ext
    change f (star (X:E →L[ℝ] E))=star (X:E →L[ℝ] E)
    calc
      _ = star (f (X:E →L[ℝ] E)) := by simp [f,hs.star_eq]
      _ = _ := congrArg star hfix
  have hself : IsSelfAdjoint (X:E →L[ℝ] E) := congrArg Subtype.val (hc.fixedPoint_unique' hY hc.fixedPoint_isFixedPt)
  refine ⟨1-(X:E →L[ℝ] E),IsSelfAdjoint.sub (IsSelfAdjoint.one _) hself,IsUnit.one_sub_of_norm_lt_one ((hx X).trans_lt hq1),?_⟩
  have h2 : (2:ℝ) • (X : E →L[ℝ] E) = R+(X:E →L[ℝ] E)*X := by
    calc
      _ = (2:ℝ) • ((1/2:ℝ) • (R+(X:E →L[ℝ] E)*X)) := congrArg ((2:ℝ) • ·) hfix.symm
      _ = _ := by rw [smul_smul];norm_num
  rw [show (2:ℝ) • (X:E →L[ℝ] E)=(X:E →L[ℝ] E)+X by simpa using two_smul ℝ (X:E →L[ℝ] E)] at h2
  calc
    _ = 1 - ((X:E →L[ℝ] E)+X) + (X:E →L[ℝ] E)*X := by noncomm_ring
    _ = _ := by rw [h2]; abel

/-- Every bounded below surjection between real Hilbert spaces yields an onto
linear isometry, without assuming an identification of its two spaces. -/
theorem real_polar_isometry (T : E →L[ℝ] F) (onto : Function.Surjective T) {b : ℝ}
    (hb : 0<b) (hl : ∀ x, b*‖x‖ ≤ ‖T x‖) : Nonempty (E ≃ₗᵢ[ℝ] F) := by
  let d := 1+‖T‖+b
  have hd : 0<d := by dsimp [d];linarith [norm_nonneg T]
  let U := d⁻¹ • T
  let u := b/d
  have hu : 0<u := div_pos hb hd
  have hu1 : u<1 := (div_lt_one hd).mpr (by dsimp [d];linarith [norm_nonneg T])
  have unorm : ‖U‖≤1 := by
    change ‖d⁻¹ • T‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul]
    exact (div_le_one hd).mpr (by dsimp [d];linarith)
  have lower (x : E) : u*‖x‖≤‖U x‖ := by
    change b/d*‖x‖ ≤ ‖d⁻¹ • T x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    calc
      b/d*‖x‖ = d⁻¹*(b*‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl x) (inv_pos.mpr hd).le
  have Uonto : Function.Surjective U := by
    intro y
    obtain ⟨x,hx⟩ := onto (d • y)
    refine ⟨x,?_⟩
    change d⁻¹ • T x = y
    rw [hx,inv_smul_smul₀ hd.ne']
  let G := U.adjoint.comp U
  let R : E →L[ℝ] E := 1-G
  have hs : IsSelfAdjoint R := by
    refine IsSelfAdjoint.sub (IsSelfAdjoint.one _) ?_
    change (U.adjoint.comp U).adjoint = U.adjoint.comp U
    simp
  have hnn : 0≤1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1.le) (show 0≤1+u by linarith)]
  have hr : ‖R‖<1 := by
    refine lt_of_le_of_lt (R.opNorm_le_bound (Real.sqrt_nonneg (1-u^2)) (fun x => ?_)) ?_
    · have cg : ‖G x‖ ≤ ‖U x‖ := by
        calc
          _ ≤ ‖U.adjoint‖*‖U x‖ := U.adjoint.le_opNorm _
          _ ≤ 1*‖U x‖ := mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map U).le.trans unorm) (norm_nonneg _)
          _ = _ := one_mul _
      have ein : inner ℝ x (G x)=‖U x‖^2 := (U.adjoint_inner_right x (U x)).trans (real_inner_self_eq_norm_sq _)
      have ein2 : ‖R x‖^2=‖x‖^2-2*‖U x‖^2+‖G x‖^2 := by
        change ‖x-G x‖^2 = _
        rw [norm_sub_sq_real,ein]
      have cb := sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _)) cg
      have lb := sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (mul_nonneg hu.le (norm_nonneg x))) (lower x)
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt hnn]
      nlinarith only [cb,lb,ein2]
    · rw [Real.sqrt_lt' zero_lt_one]
      nlinarith [sq_pos_of_pos hu]
  obtain ⟨S,hsa,hunit,hSquare⟩ := square_root_near_identity R hs hr
  have hSS : S*S=G := by simpa [R] using hSquare
  have hbi := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let e := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hbi.1) (LinearMap.range_eq_top.mpr hbi.2)
  let J := U.comp e.symm.toContinuousLinearMap
  have Jnorm (x : E) : ‖J x‖=‖x‖ := by
    let y := e.symm x
    have hSy : S y=x := e.apply_symm_apply x
    have hG : G y = S (S y) := (congrArg (fun f : E →L[ℝ] E => f y) hSS).symm
    have e1 : inner ℝ (G y) y = ‖U y‖^2 := (U.adjoint_inner_left y (U y)).trans (real_inner_self_eq_norm_sq _)
    have e2 : inner ℝ (G y) y = ‖x‖^2 := by
      calc
        _ = inner ℝ (S (S y)) y := by rw [hG]
        _ = inner ℝ (S y) (S y) := hsa.isSymmetric (S y) y
        _ = _ := by rw [hSy,real_inner_self_eq_norm_sq]
    change ‖U y‖ = ‖x‖
    nlinarith [norm_nonneg x,norm_nonneg (U y)]
  let Ji : E →ₗᵢ[ℝ] F := { J.toLinearMap with norm_map' := Jnorm }
  exact ⟨LinearIsometryEquiv.ofSurjective Ji (Uonto.comp e.symm.surjective)⟩

/-- Actual isometry from the kernel complement to the prescribed multiplier
space. Surjectivity of B yields surjectivity of its restriction. -/
theorem constraint_polar_isometry (B : H →L[ℝ] V) (onto : Function.Surjective B)
    {b : ℝ} (hb : 0<b) (hl : ∀ x ∈ B.kerᗮ, b*‖x‖ ≤ ‖B x‖) :
    Nonempty (B.kerᗮ ≃ₗᵢ[ℝ] V) := by
  let T := B.comp B.kerᗮ.subtypeL
  have ho : Function.Surjective T := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    refine ⟨B.kerᗮ.orthogonalProjectionOnto x,?_⟩
    have h := Submodule.sub_starProjection_mem_orthogonal (K:=B.kerᗮ) x
    rw [Submodule.orthogonal_orthogonal] at h
    change B (x-B.kerᗮ.starProjection x)=0 at h
    change B (B.kerᗮ.starProjection x)=B x
    exact (sub_eq_zero.mp (by simpa using h)).symm
  exact real_polar_isometry T ho hb fun z => hl z z.property

/-- Extremal constraint with the original multiplier codomain, sharp gap b,
and the same constraint kernel and leading operator. -/
theorem fixed_multiplier_benchmark [Nontrivial V] (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (onto : Function.Surjective B) {b c M : ℝ} (hb : 0<b) (hc : 0<c)
    (hct : c≤M) (hM : ∀ x, inner ℝ (A x) x ≤ M*inner ℝ x x)
    (hN : ∀ n, B n=0 → c*inner ℝ n n ≤ inner ℝ (A n) n)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) {x₀ : H} (hx : ‖x₀‖=1) :
    let L := bound A (flatten B b)
    IsGreatest {s : ℝ | 0<s ∧ ∀ x, 0≤s*inner ℝ (A x) x + b^2*‖B.kerᗮ.starProjection x‖^2-s^2*‖x‖^2} L ∧
      (∀ s : ℝ, 0<s → s<L → s ∉ spectrum ℝ (block A B)) ∧
      ∃ F : H →L[ℝ] V, F.ker=B.ker ∧ Function.Surjective F ∧
        F.adjoint.comp F=b^2 • B.kerᗮ.starProjection ∧
        IsLeast {r : ℝ | ∃ x ∈ F.kerᗮ, ‖x‖=1 ∧ ‖F x‖=r} b ∧
        L ∈ spectrum ℝ (block A F) := by
  classical
  let L := bound A (flatten B b)
  obtain ⟨great,hmem,hex⟩ := flat_benchmark A B ha hb hc hct hM hN hB hx
  obtain ⟨J⟩ := constraint_polar_isometry B onto hb hB
  let F := J.toContinuousLinearEquiv.toContinuousLinearMap.comp (flatten B b)
  have Fn (x : H) : ‖F x‖= b*‖B.kerᗮ.starProjection x‖ :=
    (J.norm_map (flatten B b x)).trans (flat_norm B hb.le x)
  have Fk : F.ker=B.ker := by
    ext x
    change J (flatten B b x)=0 ↔ _
    rw [map_eq_zero_iff J J.injective]
    exact SetLike.ext_iff.mp (flat_kernel B hb) x
  have Fo : Function.Surjective F := by
    intro y
    let z := b⁻¹ • J.symm y
    refine ⟨(z:H),?_⟩
    change J (b • B.kerᗮ.orthogonalProjectionOnto (z:H))=y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    dsimp [z];rw [smul_inv_smul₀ hb.ne',J.apply_symm_apply]
  have Fgram : F.adjoint.comp F=b^2 • B.kerᗮ.starProjection := by
    ext x
    apply ext_inner_left ℝ
    intro y
    change inner ℝ y (F.adjoint (F x))=inner ℝ y (b^2 • B.kerᗮ.starProjection x)
    rw [F.adjoint_inner_right]
    change inner ℝ (J (flatten B b y)) (J (flatten B b x))=_
    rw [J.inner_map_map]
    change inner ℝ (b • B.kerᗮ.orthogonalProjectionOnto y) (b • B.kerᗮ.orthogonalProjectionOnto x)=_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
    have orth := B.kerᗮ.starProjection_inner_eq_zero y _ (B.kerᗮ.orthogonalProjectionOnto x).property
    rw [inner_sub_left,sub_eq_zero] at orth
    change b*(b*inner ℝ (B.kerᗮ.starProjection y) (B.kerᗮ.starProjection x))=_
    change inner ℝ y (B.kerᗮ.starProjection x) = inner ℝ (B.kerᗮ.starProjection y) (B.kerᗮ.starProjection x) at orth
    rw [←orth];ring
  have Fgap : IsLeast {r : ℝ | ∃ x ∈ F.kerᗮ, ‖x‖=1 ∧ ‖F x‖=r} b := by
    obtain ⟨y,hy⟩ := exists_norm_eq V (show (0:ℝ)≤1 by norm_num)
    let z := J.symm y
    have hzn : ‖(z:H)‖=1 := (J.symm.norm_map y).trans hy
    rw [Fk]
    constructor
    · refine ⟨(z:H),z.property,hzn,?_⟩
      rw [Fn,Submodule.starProjection_eq_self_iff.mpr z.property,hzn,mul_one]
    · rintro r ⟨x,hx',hn,rfl⟩
      rw [Fn,Submodule.starProjection_eq_self_iff.mpr hx',hn,mul_one]
  have energies (s : ℝ) (x : H) : energy A F s x=energy A (flatten B b) s x := by
    unfold energy;rw [Fn,flat_norm B hb.le]
  have eqb : bound A F=L := by
    unfold L bound
    simp only [energies]
  have fmax : ∀ x, 0≤energy A F L x := fun x => by
    rw [energies];simpa [energy,flat_norm B hb.le,mul_pow] using great.1.2 x
  have atL := (benchmark_spectral A F F ha hx great.1.1 fmax (fun _ => le_rfl)).1
  rw [eqb] at atL
  exact ⟨great,hex,F,Fk,Fo,Fgram,Fgap,atL⟩
/-- Literal unit-kernel Rayleigh infimum on the already reduced primal space. -/
noncomputable def kernelFormInf (A : H →L[ℝ] H) (B : H →L[ℝ] V) : ℝ :=
  sInf {v : ℝ | ∃ x : H, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}

/-- Theorem 6.1 in the Hilbert direct sum, with the original codomain retained.
The two hypotheses on positive constants use exactly the unit-vector infima.
Dense range expresses removal of the redundant multiplier space. -/
theorem fixed_multiplier_exact_data (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (dense : DenseRange B) (hb : 0<constraintBlockGap B)
    (hc : 0<kernelFormInf A B) :
    let b := constraintBlockGap B
    let L := bound A (flatten B b)
    IsGreatest {s : ℝ | 0<s ∧ ∀ x, 0≤s*inner ℝ (A x) x + b^2*‖B.kerᗮ.starProjection x‖^2-s^2*‖x‖^2} L ∧
      (∀ s : ℝ, 0<s → s<L → s ∉ spectrum ℝ (hilbertBlock A B)) ∧
      ∃ F : H →L[ℝ] V, F.ker=B.ker ∧ Function.Surjective F ∧
        F.adjoint.comp F=b^2 • B.kerᗮ.starProjection ∧ constraintBlockGap F=b ∧
        L ∈ spectrum ℝ (hilbertBlock A F) := by
  let S := {v : ℝ | ∃ x : H, B x=0 ∧ ‖x‖=1 ∧ inner ℝ (A x) x=v}
  have hn : S.Nonempty := by
    by_contra h
    have h0 := Set.not_nonempty_iff_eq_empty.mp h
    change 0<sInf S at hc
    rw [h0,Real.sInf_empty] at hc
    exact lt_irrefl _ hc
  obtain ⟨_,x₀,hxB,hx,rfl⟩ := hn
  have hF (x : H) : inner ℝ (A x) x ≤ ‖A‖*inner ℝ x x := by
    rw [real_inner_self_eq_norm_sq]
    calc
      _ ≤ ‖A x‖*‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have bd : BddBelow S := ⟨0,by rintro _ ⟨x,_,_,rfl⟩; exact ha.inner_nonneg_left _⟩
  have normed (x : H) (hnx : B x=0) (hux : ‖x‖=1) : kernelFormInf A B ≤ inner ℝ (A x) x :=
    csInf_le bd ⟨x,hnx,hux,rfl⟩
  have hu : kernelFormInf A B ≤ ‖A‖ := by
    have ub := hF x₀
    rw [real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at ub
    exact (normed _ hxB hx).trans ub
  have hN (x : H) (hBx : B x=0) : kernelFormInf A B * inner ℝ x x ≤ inner ℝ (A x) x := by
    by_cases hz : x=0
    · simp [hz]
    have hnx := norm_ne_zero_iff.mpr hz
    have hh := normed (‖x‖⁻¹ • x) (by simp [hBx]) (by simp [norm_smul,hnx])
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at hh
    field_simp [hnx] at hh
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [hh]
  have hr : IsClosed (Set.range B) := closed_range_of_constraint_gap B hb (constraintBlockGap_bound B)
  have onto : Function.Surjective B := by
    have h := dense.closure_range
    rw [hr.closure_eq] at h
    exact Set.range_eq_univ.mp h
  let D := {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=q}
  have nd : D.Nonempty := by
    by_contra h
    change 0<sInf D at hb
    rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sInf_empty] at hb
    exact lt_irrefl _ hb
  obtain ⟨_,z,hz,hzn,rfl⟩ := nd
  have hbz := constraintBlockGap_bound B z hz
  rw [hzn,mul_one] at hbz
  let : Nontrivial V := nontrivial_of_ne (B z) 0 (norm_pos_iff.mp (hb.trans_le hbz))
  obtain ⟨g,no,F,kerF,surF,gram,gap,mem⟩ :=
    fixed_multiplier_benchmark A B ha onto hb hc hu hF hN (constraintBlockGap_bound B) hx
  refine ⟨g,?_,F,kerF,surF,gram,gap.csInf_eq,?_⟩
  · simpa only [hilbertBlock_spectrum] using no
  · simpa only [hilbertBlock_spectrum] using mem

end Saddle
