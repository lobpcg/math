import Saddle.NonclosedTail
import Saddle.SpectralBridge
import Saddle.WitnessCorollaries

namespace Saddle
open ContinuousLinearMap

abbrev TailDual := WithLp 2 (ℝ × TailSpace)
abbrev TailPrimal := WithLp 2 (ℝ × TailDual)

def tailPoint (a c : ℝ) (z : TailSpace) : TailPrimal := WithLp.toLp 2 (a, WithLp.toLp 2 (c,z))

theorem tailPoint_ext {x y : TailPrimal} (ha : x.fst=y.fst) (hc : x.snd.fst=y.snd.fst)
    (hz : x.snd.snd=y.snd.snd) : x=y := by
  exact WithLp.ofLp_injective 2 (Prod.ext ha (WithLp.ofLp_injective 2 (Prod.ext hc hz)))

theorem tailPoint_norm (x : TailPrimal) : ‖x‖^2=x.fst^2+x.snd.fst^2+‖x.snd.snd‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs,sq_abs,add_assoc]

noncomputable def tailAssemble (f : TailPrimal →L[ℝ] ℝ) (g : TailPrimal →L[ℝ] ℝ)
    (u : TailPrimal →L[ℝ] TailSpace) : TailPrimal →L[ℝ] TailPrimal :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ TailDual).symm.toContinuousLinearMap ∘L
    f.prod ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ TailSpace).symm.toContinuousLinearMap ∘L g.prod u)

noncomputable def extendedLeading (t : ℝ) (ht : 0<t) : TailPrimal →L[ℝ] TailPrimal :=
  tailAssemble (t • WithLp.fstL 2 ℝ ℝ TailDual) 0
    (tailDiagonal t ht ∘L WithLp.sndL 2 ℝ ℝ TailSpace ∘L WithLp.sndL 2 ℝ ℝ TailDual)

noncomputable def extendedConstraint (b k : ℝ) : TailPrimal →L[ℝ] TailDual :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ TailSpace).symm.toContinuousLinearMap ∘L
    ((b*Real.sqrt (1-k^2)) • WithLp.fstL 2 ℝ ℝ TailDual
      + (b*k) • (WithLp.fstL 2 ℝ ℝ TailSpace ∘L WithLp.sndL 2 ℝ ℝ TailDual)).prod
    (b • (WithLp.sndL 2 ℝ ℝ TailSpace ∘L WithLp.sndL 2 ℝ ℝ TailDual))

theorem extendedLeading_positive (t : ℝ) (ht : 0<t) : (extendedLeading t ht).IsPositive := by
  apply (extendedLeading t ht).isPositive_iff.mpr
  constructor
  · intro x y
    change y.fst*(t*x.fst)+(y.snd.fst*0+inner ℝ (tailDiagonal t ht x.snd.snd) y.snd.snd) =
      (t*y.fst)*x.fst+(0*x.snd.fst+inner ℝ x.snd.snd (tailDiagonal t ht y.snd.snd))
    rw [show inner ℝ (tailDiagonal t ht x.snd.snd) y.snd.snd = inner ℝ x.snd.snd (tailDiagonal t ht y.snd.snd) from (tailDiagonal_positive t ht).isSymmetric _ _]
    ring
  · intro x
    change 0 ≤ x.fst*(t*x.fst)+(x.snd.fst*0+inner ℝ (tailDiagonal t ht x.snd.snd) x.snd.snd)
    nlinarith only [(tailDiagonal_positive t ht).inner_nonneg_left x.snd.snd,mul_nonneg ht.le (sq_nonneg x.fst)]

theorem extendedLeading_range_not_closed (t : ℝ) (ht : 0<t) :
    ¬ IsClosed (Set.range (extendedLeading t ht)) := by
  intro hc
  have hc' : Continuous (tailPoint 0 0) := by
    exact (WithLp.prod_continuous_toLp 2 ℝ TailDual).comp (continuous_const.prodMk
      ((WithLp.prod_continuous_toLp 2 ℝ TailSpace).comp (continuous_const.prodMk continuous_id)))
  apply tailDiagonal_range_not_closed t ht
  convert hc.preimage hc' using 1
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨tailPoint 0 0 v,tailPoint_ext ?_ rfl rfl⟩
    change t*0=0; ring
  · rintro ⟨x,hx⟩; exact ⟨x.snd.snd,congrArg (fun w : TailPrimal => w.snd.snd) hx⟩

theorem extendedConstraint_kernel {b k : ℝ} (hb : 0<b) (x : TailPrimal) :
    extendedConstraint b k x=0 ↔ Real.sqrt (1-k^2)*x.fst + k*x.snd.fst=0 ∧ x.snd.snd=0 := by
  constructor
  · intro h
    have a := congrArg WithLp.fst h
    have z := congrArg WithLp.snd h
    change b*Real.sqrt (1-k^2)*x.fst+b*k*x.snd.fst=0 at a
    change b • x.snd.snd=0 at z
    exact ⟨(mul_eq_zero.mp (show b*(Real.sqrt (1-k^2)*x.fst+k*x.snd.fst)=0 by linarith only [a])).resolve_left hb.ne',
      (smul_eq_zero.mp z).resolve_left hb.ne'⟩
  · rintro ⟨a,z⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change b*Real.sqrt (1-k^2)*x.fst+b*k*x.snd.fst=0
      linarith only [congrArg (b*·) a]
    · change b • x.snd.snd=0; simp [z]

theorem extended_leading_common_kernel {b k t : ℝ} (hb : 0<b) (hk : 0<k) (ht : 0<t) :
    (extendedLeading t ht).ker ⊓ (extendedConstraint b k).ker = ⊥ := by
  apply ((extendedLeading t ht).ker ⊓ (extendedConstraint b k).ker).eq_bot_iff.mpr
  intro x hx
  have hA : extendedLeading t ht x=0 := hx.1
  have h0 := congrArg WithLp.fst hA
  change t*x.fst=0 at h0
  have a := (mul_eq_zero.mp h0).resolve_left ht.ne'
  obtain ⟨c,z⟩ := (extendedConstraint_kernel hb x).mp hx.2
  rw [a,mul_zero,zero_add] at c
  exact tailPoint_ext a ((mul_eq_zero.mp c).resolve_left hk.ne') z

theorem tail_unit_relation {k : ℝ} (hk : 0<k) (hk1 : k≤1) :
    (Real.sqrt (1-k^2))^2+k^2=1 := by
  rw [Real.sq_sqrt]; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0≤1+k by linarith)]

theorem extendedConstraint_support_norm {b k : ℝ} (hb : 0<b) (hk : 0<k) (hk1 : k≤1)
    (x : TailPrimal) (hx : x∈(extendedConstraint b k).kerᗮ) : ‖extendedConstraint b k x‖=b*‖x‖ := by
  let h := Real.sqrt (1-k^2)
  let n := tailPoint k (-h) 0
  have nker : extendedConstraint b k n=0 := (extendedConstraint_kernel hb n).mpr ⟨by change h*k+k*(-h)=0; ring,rfl⟩
  have ort := hx n nker
  change x.fst*k+(x.snd.fst*(-h)+inner ℝ (0:TailSpace) x.snd.snd)=0 at ort
  rw [inner_zero_left,add_zero] at ort
  have split : (h*x.fst+k*x.snd.fst)^2=x.fst^2+x.snd.fst^2 := by
    have rel : h^2+k^2=1 := tail_unit_relation hk hk1
    nlinarith only [congrArg (·^2) ort,congrArg (·*(x.fst^2+x.snd.fst^2)) rel]
  have sq : ‖extendedConstraint b k x‖^2=(b*‖x‖)^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (extendedConstraint b k x),mul_pow,tailPoint_norm]
    change ‖b*h*x.fst+b*k*x.snd.fst‖^2+‖b • x.snd.snd‖^2=_
    rw [norm_smul,Real.norm_eq_abs b,abs_of_pos hb,Real.norm_eq_abs,sq_abs]
    nlinarith only [congrArg (b^2*·) split]
  nlinarith only [sq,norm_nonneg (extendedConstraint b k x),mul_nonneg hb.le (norm_nonneg x)]

theorem extended_kernel_form {b k : ℝ} (hb : 0<b) (hk : 0<k) (hk1 : k≤1)
    (x : TailPrimal) (hx : extendedConstraint b k x=0) : x.fst^2=k^2*‖x‖^2 := by
  let h := Real.sqrt (1-k^2)
  obtain ⟨ha,hz⟩ := (extendedConstraint_kernel hb x).mp hx
  change h*x.fst+k*x.snd.fst=0 at ha
  have eq : h*x.fst= -(k*x.snd.fst) := by linarith
  have rel : h^2+k^2=1 := tail_unit_relation hk hk1
  rw [tailPoint_norm,hz,norm_zero]
  nlinarith only [congrArg (·^2) eq,congrArg (·*x.fst^2) rel]

theorem extended_gap_exact {b k : ℝ} (hb : 0<b) (hk : 0<k) (hk1 : k≤1) :
    constraintBlockGap (extendedConstraint b k)=b := by
  let B := extendedConstraint b k
  let h := Real.sqrt (1-k^2)
  let w := tailPoint h k 0
  have normw : ‖w‖=1 := by
    have hnorm := tailPoint_norm w
    change ‖w‖^2=h^2+k^2+‖(0:TailSpace)‖^2 at hnorm
    rw [norm_zero,tail_unit_relation hk hk1] at hnorm
    nlinarith [norm_nonneg w]
  have mem : w∈B.kerᗮ := by
    intro x hx
    have h0 := ((extendedConstraint_kernel hb x).mp hx).1
    change h*x.fst+(k*x.snd.fst+inner ℝ x.snd.snd (0:TailSpace))=0
    rw [inner_zero_right,add_zero]; exact h0
  let vals := {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖=1 ∧ ‖B x‖=q}
  have unit : ‖B w‖=b := by rw [extendedConstraint_support_norm hb hk hk1 w mem,normw,mul_one]
  have ex : b ∈ vals := ⟨w,mem,normw,unit⟩
  have low (q : ℝ) (hq : q∈vals) : b ≤ q := by
    obtain ⟨x,hx,hn,rfl⟩ := hq
    change b ≤ ‖extendedConstraint b k x‖
    rw [extendedConstraint_support_norm hb hk hk1 x hx,hn,mul_one]
  exact le_antisymm (csInf_le ⟨b,low⟩ ex) (le_csInf ⟨b,ex⟩ low)

/-- The finite high direction is in the actual inclusive cutoff, and the finite zero
direction is orthogonal to it. On the entire constraint kernel this determines the projection. -/
theorem extended_cut_kernel {b k t : ℝ} (hb : 0<b) (ht : 0<t) (x : TailPrimal)
    (hx : extendedConstraint b k x=0) :
    let A := extendedLeading t ht
    let E := powerThresholdSpace A t
    let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
    E.starProjection x=tailPoint x.fst 0 0 := by
  let A := extendedLeading t ht
  let E := powerThresholdSpace A t
  let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
  let u := tailPoint x.fst 0 0
  let v := tailPoint 0 x.snd.fst 0
  have au : A u=t • u := tailPoint_ext rfl (by change 0=t*0; ring)
    (by change tailDiagonal t ht 0=t • (0:TailSpace); simp)
  have umem : u∈E := by
    let L := (A-t • ContinuousLinearMap.id ℝ TailPrimal).ker
    have eig (y : TailPrimal) (hy : y∈L) : A y=t • y := sub_eq_zero.mp hy
    apply powerThreshold_maximal A (extendedLeading_positive t ht) ht.le L ?_ ?_ (sub_eq_zero.mpr au)
    · intro y hy; rw [eig y hy]; exact L.smul_mem _ hy
    · intro y hy; rw [eig y hy,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have azero : A v=0 := tailPoint_ext (by change t*0=0; ring) rfl (map_zero (tailDiagonal t ht))
  have vorth : v∈Eᗮ := Submodule.orthogonal_le (powerThreshold_spec A (extendedLeading_positive t ht) ht).1
    (A.ker.le_orthogonal_orthogonal azero)
  have dec : x=u+v := tailPoint_ext (by change x.fst=x.fst+0; ring) (by change x.snd.fst=0+x.snd.fst; ring)
    (by change x.snd.snd=0+0; simp [(extendedConstraint_kernel hb x).mp hx |>.2])
  change E.starProjection x=u
  rw [dec,map_add,Submodule.starProjection_eq_self_iff.mpr umem,E.starProjection_apply_eq_zero_iff.mpr vorth,add_zero]

theorem extended_cut_gap {b k t : ℝ} (hb : 0<b) (ht : 0<t) (hk : 0<k) (hk1 : k≤1) :
    let A := extendedLeading t ht
    let E := powerThresholdSpace A t
    let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
    projectionGap (extendedConstraint b k).ker E=k := by
  let A := extendedLeading t ht
  let B := extendedConstraint b k
  let E := powerThresholdSpace A t
  let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
  let h := Real.sqrt (1-k^2)
  let n := tailPoint k (-h) 0
  have kn : B n=0 := (extendedConstraint_kernel hb n).mpr ⟨by change h*k+k*(-h)=0; ring,rfl⟩
  have nn : ‖n‖=1 := by
    have eq := tailPoint_norm n
    change ‖n‖^2=k^2+(-h)^2+‖(0:TailSpace)‖^2 at eq
    rw [norm_zero] at eq
    have rel : h^2+k^2=1 := tail_unit_relation hk hk1
    nlinarith only [eq,rel,norm_nonneg n]
  have eqn (x : B.ker) (hn : ‖x‖=1) : ‖E.starProjection (x:TailPrimal)‖=k := by
    have pr := extended_cut_kernel hb ht (x:TailPrimal) x.property
    change E.starProjection (x:TailPrimal)=_ at pr
    rw [pr]
    have f := extended_kernel_form hb hk hk1 (x:TailPrimal) x.property
    change ‖(x:TailPrimal)‖=1 at hn; rw [hn,one_pow,mul_one] at f
    have zn := tailPoint_norm (tailPoint (x:TailPrimal).fst 0 0)
    change ‖tailPoint (x:TailPrimal).fst 0 0‖^2=(x:TailPrimal).fst^2+0^2+‖(0:TailSpace)‖^2 at zn
    rw [norm_zero] at zn
    nlinarith only [f,zn,hk,norm_nonneg (tailPoint (x:TailPrimal).fst 0 0)]
  let vals := {q : ℝ | ∃ x : B.ker, ‖x‖=1 ∧ ‖E.starProjection (x:TailPrimal)‖=q}
  have ex : k ∈ vals := ⟨⟨n,kn⟩,nn,eqn ⟨n,kn⟩ nn⟩
  have low : ∀ q∈vals,k≤q := by rintro _ ⟨x,hx,rfl⟩; exact (eqn x hx).ge
  exact le_antisymm (csInf_le ⟨k,low⟩ ex) (le_csInf ⟨k,ex⟩ low)

theorem extendedConstraint_onto {b k : ℝ} (hb : 0<b) (hk : 0<k) (hk1 : k≤1) :
    Function.Surjective (extendedConstraint b k) := by
  let h := Real.sqrt (1-k^2)
  intro y
  refine ⟨tailPoint (h*(y.fst/b)) (k*(y.fst/b)) (b⁻¹ • y.snd),WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · change b*h*(h*(y.fst/b))+b*k*(k*(y.fst/b))=y.fst
    have rel : h^2+k^2=1 := tail_unit_relation hk hk1
    field_simp; nlinarith only [congrArg (y.fst*·) rel]
  · change b • b⁻¹ • y.snd=y.snd
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

theorem extendedLeading_norm {t : ℝ} (ht : 0<t) : ‖extendedLeading t ht‖=t := by
  let A := extendedLeading t ht
  have bd : ‖tailDiagonal t ht‖ ≤ t := lp.norm_mapCLM_le _ _ _ _
  have upper : ‖A‖ ≤ t := by
    apply A.opNorm_le_bound ht.le
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg ht.le (norm_nonneg x))
    rw [tailPoint_norm,mul_pow,tailPoint_norm]
    change (t*x.fst)^2+0^2+‖tailDiagonal t ht x.snd.snd‖^2 ≤ _
    have h := ((tailDiagonal t ht).le_opNorm x.snd.snd).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,mul_nonneg (sq_nonneg t) (sq_nonneg x.snd.fst)]
  let u := tailPoint 1 0 0
  have hu : ‖u‖=1 := by
    have e := tailPoint_norm u
    change ‖u‖^2=1^2+0^2+‖(0:TailSpace)‖^2 at e
    rw [norm_zero] at e; nlinarith [norm_nonneg u]
  have act : A u=t • u := tailPoint_ext rfl (by change 0=t*0; ring)
    (by change tailDiagonal t ht 0=t • (0:TailSpace); simp)
  have lo := A.le_opNorm u
  rw [act,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one,mul_one] at lo
  exact le_antisymm upper lo

theorem extended_block_no_lower {t b k s : ℝ} (ht : 0<t) (hb : 0<b) (hk : 0<k) (hk1 : k≤1)
    (hs : 0<s) (hsr : s<root b t (t*k^2)) :
    s ∉ spectrum ℝ (block (extendedLeading t ht) (extendedConstraint b k)) := by
  let A := extendedLeading t ht
  let B := extendedConstraint b k
  have cpos := mul_pos ht (sq_pos_of_pos hk)
  have ct : t*k^2≤t := by
    have rel := tail_unit_relation hk hk1
    nlinarith only [congrArg (t*·) rel,mul_nonneg ht.le (sq_nonneg (Real.sqrt (1-k^2)))]
  apply positive_exclusion A A B hb cpos ct hs hsr (extendedLeading_positive t ht) (fun _ => le_rfl) ?_ ?_ ?_
  · intro x
    rw [real_inner_self_eq_norm_sq]
    have v := (real_inner_le_norm (A x) x).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))
    change ‖A‖*‖x‖*‖x‖ ≥ inner ℝ (A x) x at v
    rw [show ‖A‖=t from extendedLeading_norm ht] at v
    nlinarith only [v]
  · intro x hx
    have hz := ((extendedConstraint_kernel hb x).mp hx).2
    have f := extended_kernel_form hb hk hk1 x hx
    rw [real_inner_self_eq_norm_sq]
    change t*k^2*‖x‖^2 ≤ x.fst*(t*x.fst)+(x.snd.fst*0+inner ℝ (tailDiagonal t ht x.snd.snd) x.snd.snd)
    rw [hz,map_zero,inner_zero_left]
    nlinarith only [congrArg (t*·) f]
  · intro z hz; exact (extendedConstraint_support_norm hb hk hk1 z hz).ge

/-- Action of the true Hilbert-space adjoint on a finite multiplier coordinate. -/
theorem extendedConstraint_adjoint_finite (b k u : ℝ) :
    (extendedConstraint b k).adjoint (WithLp.toLp 2 (u,(0:TailSpace))) =
    tailPoint (b*Real.sqrt (1-k^2)*u) (b*k*u) 0 := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left]
  change (b*Real.sqrt (1-k^2)*x.fst+b*k*x.snd.fst)*u+inner ℝ (0:TailSpace) (b • x.snd.snd) =
    x.fst*(b*Real.sqrt (1-k^2)*u)+(x.snd.fst*(b*k*u)+inner ℝ (0:TailSpace) x.snd.snd)
  rw [inner_zero_left,inner_zero_left]; ring

/-- The three-dimensional extremizing matrix is a genuine invariant part
of the infinite saddle block, with its finite eigenvector extended by zero. -/
theorem extended_block_attainment {t b k : ℝ} (ht : 0<t) (hb : 0<b) (hk : 0<k) (hk1 : k≤1) :
    IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ (block (extendedLeading t ht) (extendedConstraint b k))}
      (root b t (t*k^2)) := by
  let r := root b t (t*k^2)
  let h := Real.sqrt (1-k^2)
  let A := extendedLeading t ht
  let B := extendedConstraint b k
  have ct : t*k^2≤t := by
    have rel := tail_unit_relation hk hk1
    nlinarith only [congrArg (t*·) rel,mul_nonneg ht.le (sq_nonneg (Real.sqrt (1-k^2)))]
  obtain ⟨⟨hr,_⟩,cubic0⟩ := root_spec hb (mul_pos ht (sq_pos_of_pos hk)) ct
  have spec : r ∈ spectrum ℝ (penaltyWitness t b k) := (penalty_witness_spectrum hk.le hk1 t b r).mpr cubic0
  obtain ⟨v,hv,eqs⟩ := (matrix_spectrum_eigenvector _ _).mp spec
  have eq0 := congrFun eqs 0
  have eq1 := congrFun eqs 1
  have eq2 := congrFun eqs 2
  simp [penaltyWitness,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at eq0 eq1 eq2
  let x := tailPoint (v 0) (v 1) 0
  let y : TailDual := WithLp.toLp 2 (v 2,0)
  have action : block A B (x,y)=r • (x,y) := by
    apply Prod.ext
    · change A x+B.adjoint y=r • x
      rw [extendedConstraint_adjoint_finite]
      apply tailPoint_ext
      · exact eq0
      · change 0+b*k*v 2=r*v 1; simpa using eq1
      · change tailDiagonal t ht 0+0=r • (0:TailSpace); simp
    · change B x=r • y
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · exact eq2
      · change b • (0:TailSpace)=r • (0:TailSpace); simp
  have nz : (x,y)≠0 := by
    intro he
    apply hv
    funext i
    have e0 := congrArg (fun p : TailPrimal × TailDual => p.1.fst) he
    have e1 := congrArg (fun p : TailPrimal × TailDual => p.1.snd.fst) he
    have e2 := congrArg (fun p : TailPrimal × TailDual => p.2.fst) he
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  refine ⟨⟨hr,?_⟩,?_⟩
  · by_contra he
    have inj := (ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.notMem_iff.mp he)).1
    apply nz (inj ?_)
    rw [map_zero]; change r • (x,y)-block A B (x,y)=0
    rw [action,sub_self]
  · rintro s ⟨hs,hsp⟩
    exact le_of_not_gt (fun hsr => extended_block_no_lower ht hb hk hk1 hs hsr hsp)

/-- Corollary 4.3 on one infinite-dimensional saddle operator, with the actual
two Hilbert-product spaces, positive nonclosed leading block, prescribed data,
canonical inclusive spectral cutoff, and an attained least positive endpoint. -/
theorem nonclosed_exact_threshold_witness {t b k : ℝ} (ht : 0<t) (hb : 0<b)
    (hk : 0<k) (hk1 : k≤1) :
    let A := extendedLeading t ht
    let B := extendedConstraint b k
    let E := powerThresholdSpace A t
    let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
    A.IsPositive ∧ ¬ IsClosed (A.range : Set TailPrimal) ∧ ‖A‖=t ∧
    Function.Surjective B ∧ constraintBlockGap B=b ∧ primalSpace A B=⊤ ∧
    (∃ x ∈ B.ker ⊓ primalSpace A B, ‖x‖=1) ∧
    projectionGap (B.ker ⊓ primalSpace A B) E=k ∧
    IsLeast {s : ℝ | 0<s ∧ (s:ℂ)∈spectrum ℂ (complexifiedOperator (hilbertBlock A B))}
      (root b t (t*k^2)) := by
  let A := extendedLeading t ht
  let B := extendedConstraint b k
  let E := powerThresholdSpace A t
  let : CompleteSpace E := powerThreshold_complete A (extendedLeading_positive t ht) t
  have U : primalSpace A B=⊤ := by
    unfold primalSpace
    rw [extended_leading_common_kernel hb hk ht,Submodule.bot_orthogonal_eq_top]
  refine ⟨extendedLeading_positive t ht,extendedLeading_range_not_closed t ht,extendedLeading_norm ht,
    extendedConstraint_onto hb hk hk1,extended_gap_exact hb hk hk1,U,?_,?_,?_⟩
  · let h := Real.sqrt (1-k^2)
    let n := tailPoint k (-h) 0
    have kn : B n=0 := (extendedConstraint_kernel hb n).mpr ⟨by change h*k+k*(-h)=0; ring,rfl⟩
    have eq := tailPoint_norm n
    change ‖n‖^2=k^2+(-h)^2+‖(0:TailSpace)‖^2 at eq
    rw [norm_zero] at eq
    have rel : h^2+k^2=1 := tail_unit_relation hk hk1
    rw [U,inf_top_eq]
    exact ⟨n,kn,by nlinarith only [eq,rel,norm_nonneg n]⟩
  · rw [U,inf_top_eq]; exact extended_cut_gap hb ht hk hk1
  · have sp (s : ℝ) : (s:ℂ)∈spectrum ℂ (complexifiedOperator (hilbertBlock A B)) ↔
        s ∈ spectrum ℝ (block A B) := by rw [complexified_real_shift,hilbertBlock_spectrum]
    have eq : {s : ℝ | 0<s ∧ (s:ℂ)∈spectrum ℂ (complexifiedOperator (hilbertBlock A B))} =
        {s : ℝ | 0<s ∧ s∈spectrum ℝ (block A B)} := by
      ext s; exact and_congr_right (fun _ => sp s)
    exact eq.symm ▸ extended_block_attainment ht hb hk hk1

end Saddle
