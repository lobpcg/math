import Saddle.GalerkinCompression

open Set MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Saddle.ContinuousGalerkin

open Saddle.ContinuousMultiplier Saddle.GalerkinFamily Saddle.GalerkinCompression.Mesh

abbrev State := Fin 8 → RealH

/-- Representatives are only used in statements invariant under almost-everywhere equality. -/
def evaluate (p : State) (x : ℝ) : Full :=
  (⟨p 0 x,p 1 x,p 2 x,p 3 x,p 4 x⟩,⟨p 5 x,p 6 x,p 7 x⟩)

def scalar (J x : ℝ) := 1+(J-1)*x

private theorem lower_ae {J : ℝ} (hJ : 1 ≤ J) : ∀ᵐ x ∂μ, 1 ≤ scalar J x := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=(1:ℝ)))] with x hx
  unfold scalar
  linarith [mul_nonneg (sub_nonneg.mpr hJ) hx.1.le]

private theorem inv_mem {J : ℝ} (hJ : 1 ≤ J) : MemLp (fun x => (scalar J x)⁻¹) ⊤ μ := by
  apply memLp_top_of_bound (by unfold scalar; fun_prop) 1
  filter_upwards [lower_ae hJ] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hx

private theorem eval_entries (u : State) (x : ℝ) (j : Fin 8) : entries (evaluate u x) j = u j x := by
  fin_cases j <;> rfl

private theorem ext_evaluate {p q : State} (h : evaluate p =ᵐ[μ] evaluate q) : p=q := by
  funext j
  apply Lp.ext
  filter_upwards [h] with x hx
  rw [← eval_entries p x j,←eval_entries q x j,hx]

private theorem normal_mem {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) (p : State) (j : Fin 8) :
    MemLp (fun x => entries (normalSolve ε (scalar J x) (evaluate p x)) j) 2 μ := by
  have hp (i : Fin 8) := Lp.memLp (p i)
  have hadd {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      MemLp (fun x => f x + g x) 2 μ := hf.add hg
  have hsub {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      MemLp (fun x => f x - g x) 2 μ := hf.sub hg
  have hdiv : MemLp (fun x => p 3 x * (scalar J x)⁻¹) 2 μ := (hp 3).fun_mul (inv_mem hJ)
  have hb := (hadd (hadd (hp 1) (hp 2)) ((hp 6).mul_const k⁻¹)).mul_const (1+ε)⁻¹
  have hc := (hsub (hadd (hp 1) (hp 2)) (((hp 6).const_mul ε).mul_const k⁻¹)).mul_const (1+ε)⁻¹
  have hg := (hsub hc (hp 2)).mul_const k⁻¹
  fin_cases j <;> simp only [entries,normalSolve,evaluate,div_eq_mul_inv]
  exacts [hp 5,hb,hc,hdiv,MemLp.zero,hp 0,hg,MemLp.zero]

def normal {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) (p : State) : State := fun j =>
  (normal_mem hJ ε p j).toLp _

theorem normal_ae {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) (p : State) :
    evaluate (normal hJ ε p) =ᵐ[μ] fun x => normalSolve ε (scalar J x) (evaluate p x) := by
  have h : ∀ᵐ x ∂μ, ∀ j, normal hJ ε p j x = entries (normalSolve ε (scalar J x) (evaluate p x)) j :=
    Filter.eventually_all.mpr (fun j => (normal_mem hJ ε p j).coeFn_toLp)
  filter_upwards [h] with x hx
  simp [evaluate,hx,entries]

theorem operator_ae (J ε : ℝ) (p : State) :
    evaluate (fullOperator J ε p) =ᵐ[μ] fun x => operator ε (scalar J x) (evaluate p x) := by
  filter_upwards [Lp.coeFn_smul ε (p 1),Lp.coeFn_smul k (p 6),
    Lp.coeFn_add (ε • p 1) (k • p 6),Lp.coeFn_sub (p 2) (k • p 6),
    Lp.coeFn_sub (p 1) (p 2),Lp.coeFn_smul k (p 1-p 2),Lp.coeFn_zero ℝ 2 μ,
    realTJ_ae J (p 3)] with x h1 h2 h3 h4 h5 h6 h7 h8
  dsimp [evaluate,fullOperator,operator,constraint,scalar]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1 h2 h3 h4 h5 h6 h7
  rw [h1,h2] at h3
  rw [h2] at h4
  rw [h5] at h6
  simp only [Prod.mk.injEq,Primal.mk.injEq,Dual.mk.injEq,true_and]
  exact ⟨⟨h3,h4,h8,h7⟩,h6,h7⟩

def pairing (p q : State) : ℝ := ∫ x, dotFull (evaluate p x) (evaluate q x) ∂μ

private theorem fiber_inner (p q : State) (x : ℝ) :
    dotFull (evaluate p x) (evaluate q x) = ∑ j, inner ℝ (p j x) (q j x) := by
  simp [dotFull,GalerkinFamily.dot,dotD,evaluate,Fin.sum_univ_succ]
  ring

private theorem pairing_integrable (p q : State) :
    Integrable (fun x => dotFull (evaluate p x) (evaluate q x)) μ := by
  simp_rw [fiber_inner]
  exact integrable_finsetSum _ (fun j _ => L2.integrable_inner (𝕜:=ℝ) _ _)

theorem pairing_eq (p q : State) : pairing p q = ∑ j, inner ℝ (p j) (q j) := by
  simp only [pairing,fiber_inner,L2.inner_def]
  exact integral_finsetSum _ (fun j _ => L2.integrable_inner (𝕜:=ℝ) (p j) (q j))

theorem pairing_self (p : State) : pairing p p = ∑ j, ‖p j‖^2 := by
  simp [pairing_eq]

theorem continuous_penrose {J ε : ℝ} (hJ : 1 ≤ J) (he : 0 ≤ ε) (p q : State) :
    let A := fullOperator J ε
    let N := normal hJ ε
    A (N (A p)) = A p ∧ N (A (N p)) = N p ∧
      pairing (A (N p)) q = pairing p (A (N q)) ∧ pairing (N (A p)) q = pairing p (N (A q)) := by
  dsimp only
  have ha u := operator_ae J ε u
  have hn u := normal_ae hJ ε u
  constructor
  · apply ext_evaluate
    filter_upwards [ha (normal hJ ε (fullOperator J ε p)),hn (fullOperator J ε p),ha p,
      lower_ae hJ] with x h1 h2 h3 h4
    rw [h1,h2,h3,apply_normalSolve he h4,operator_reduced]
  refine ⟨?_,?_,?_⟩
  · apply ext_evaluate
    filter_upwards [hn (fullOperator J ε (normal hJ ε p)),ha (normal hJ ε p),hn p,
      lower_ae hJ] with x h1 h2 h3 h4
    rw [h1,h2,h3,normalSolve_apply he h4,normalSolve_reduced]
  · apply integral_congr_ae
    filter_upwards [ha (normal hJ ε p),hn p,ha (normal hJ ε q),hn q,lower_ae hJ] with x h1 h2 h3 h4 hx
    rw [h1,h2,h3,h4,apply_normalSolve he hx,apply_normalSolve he hx,reduce_symmetric]
  · apply integral_congr_ae
    filter_upwards [hn (fullOperator J ε p),ha p,hn (fullOperator J ε q),ha q,lower_ae hJ] with x h1 h2 h3 h4 hx
    rw [h1,h2,h3,h4,normalSolve_apply he hx,normalSolve_apply he hx,reduce_symmetric]

theorem continuous_inverse_bound {J ε : ℝ} (hJ : 1 ≤ J) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (p : State) :
    Real.sqrt (∑ j, ‖normal hJ ε p j‖^2) ≤ (5/2:ℝ)*Real.sqrt (∑ j, ‖p j‖^2) := by
  let u := normal hJ ε p
  have hh : (fun x => 4*dotFull (evaluate u x) (evaluate u x)) ≤ᵐ[μ]
      (fun x => 25*dotFull (evaluate p x) (evaluate p x)) := by
    filter_upwards [normal_ae hJ ε p,lower_ae hJ] with x hx ht
    change 4*dotFull (evaluate (normal hJ ε p) x) _ ≤ _
    rw [hx]
    exact cell_normal_bound he0 he1 ht _
  have hb := integral_mono_ae ((pairing_integrable u u).const_mul 4) ((pairing_integrable p p).const_mul 25) hh
  rw [integral_const_mul,integral_const_mul] at hb
  change 4*pairing u u ≤ 25*pairing p p at hb
  rw [pairing_self,pairing_self] at hb
  have h := Real.sqrt_le_sqrt (show (∑ j, ‖u j‖^2) ≤ (5/2:ℝ)^2*(∑ j, ‖p j‖^2) by linarith)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : 0 ≤ (5/2:ℝ))] at h


/-- The exact norm of the response to a projected primal load at fixed constraint data. -/
def gain (ε : ℝ) := 2/(1+ε)

def projected (g : Primal) := v (k*(g.b+g.c)) g.d

theorem projection_pairing (g : Primal) (z w : ℝ) :
    GalerkinFamily.dot (projected g) (v z w) = GalerkinFamily.dot g (v z w) := by
  simp only [projected,GalerkinFamily.dot,v]
  linear_combination 2*k*z*(g.b+g.c)*k_sq

theorem fixed_constraint_response {ε t : ℝ} (he : 0 ≤ ε) (g : Primal) :
    (normalSolve ε t (g,⟨0,0,0⟩)).1 = v (gain ε * (k*(g.b+g.c))) (g.d/t) := by
  simp [normalSolve,v,gain,Primal.mk.injEq]
  have hden : 1+ε ≠ 0 := by linarith
  field_simp
  linear_combination -2*(g.b+g.c)*k_sq

theorem projected_reduced (z w : ℝ) : projected (v z w)=v z w := by
  have h : k*(k*z+k*z)=z := by linear_combination 2*z*k_sq
  simp only [projected,v,h]

theorem reduced_response {ε t : ℝ} (he : 0 ≤ ε) (z w : ℝ) :
    (normalSolve ε t (v z w,⟨0,0,0⟩)).1=v (gain ε*z) (w/t) := by
  rw [fixed_constraint_response he]
  have h : k*(k*z+k*z)=z := by linear_combination 2*z*k_sq
  simp [v,h]

theorem gains {ε : ℝ} (hp : 0 < ε) (h1 : ε ≤ 1) :
    1 ≤ gain ε ∧ gain ε < 2 ∧ gain ε ≤ 1/ε := by
  have hd : 0 < 1+ε := by linarith
  unfold gain
  rw [le_div_iff₀ hd,div_lt_iff₀ hd,div_le_div_iff₀ hd hp]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem reduced_load_bound {ι : Type*} [Fintype ι] (l t z w : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (ht : ∀ i, 1 ≤ t i) {ε : ℝ} (hp : 0 < ε) (h1 : ε ≤ 1) :
    Real.sqrt (mass l (fun i => (normalSolve ε (t i) (v (z i) (w i),⟨0,0,0⟩)).1)) ≤
      gain ε * Real.sqrt (mass l (fun i => v (z i) (w i))) := by
  have hg := (gains hp h1).1
  have hb : mass l (fun i => (normalSolve ε (t i) (v (z i) (w i),⟨0,0,0⟩)).1) ≤
      (gain ε)^2 * mass l (fun i => v (z i) (w i)) := by
    simp only [mass,reduced_response hp.le,coordinates_isometric,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hdiv : (t i)⁻¹ ≤ gain ε := (inv_le_one_of_one_le₀ (ht i)).trans hg
    have hn : 0 ≤ (t i)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (ht i))
    have hh : ((t i)⁻¹)^2 ≤ gain ε^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hdiv) (add_nonneg hn (zero_le_one.trans hg))]
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (w i))
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hl i)
    rw [div_eq_mul_inv]
    nlinarith
  have hh := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (zero_le_one.trans hg)] at hh

theorem reduced_load_sharp {ι : Type*} [Fintype ι] (l t : ι → ℝ) (hn : ∑ i, l i = 1)
    {ε : ℝ} (hp : 0 < ε) (h1 : ε ≤ 1) :
    mass l (fun _ => v 1 0) = 1 ∧
    Real.sqrt (mass l (fun i => (normalSolve ε (t i) (v 1 0,⟨0,0,0⟩)).1)) = gain ε := by
  simp [mass,reduced_response hp.le,coordinates_isometric,←Finset.sum_mul,hn,
    Real.sqrt_sq (zero_le_one.trans (gains hp h1).1)]

/-- A constant is admissible for every reduced primal perturbation if and only if it is
    at least the exact sensitivity. The constant perturbation is an equality case. -/
theorem finite_exact_load_coefficient {ι : Type*} [Fintype ι] (l t : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hn : ∑ i, l i = 1) (ht : ∀ i, 1 ≤ t i)
    {ε : ℝ} (hp : 0 < ε) (h1 : ε ≤ 1) (C : ℝ) :
    (∀ z w : ι → ℝ,
      Real.sqrt (mass l (fun i => (normalSolve ε (t i) (v (z i) (w i),⟨0,0,0⟩)).1)) ≤
        C * Real.sqrt (mass l (fun i => v (z i) (w i)))) ↔ gain ε ≤ C := by
  constructor
  · intro h
    obtain ⟨hm,hu⟩ := reduced_load_sharp l t hn hp h1
    simpa [hm,hu] using h (fun _ => 1) (fun _ => 0)
  · intro h z w
    exact (reduced_load_bound l t z w hl ht hp h1).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))


private def fiberSolve (ε t : ℝ) (a : Fin 8 → ℝ) := entries (normalSolve ε t
  (⟨a 0,a 1,a 2,a 3,a 4⟩,⟨a 5,a 6,a 7⟩))

private theorem fiber_add (ε t : ℝ) (a b : Fin 8 → ℝ) :
    fiberSolve ε t (a+b) = fiberSolve ε t a + fiberSolve ε t b := by
  funext j
  fin_cases j <;> simp [fiberSolve,normalSolve,entries,div_eq_mul_inv] <;> ring

private theorem fiber_smul (ε t c : ℝ) (a : Fin 8 → ℝ) :
    fiberSolve ε t (c • a) = c • fiberSolve ε t a := by
  funext j
  fin_cases j <;> simp [fiberSolve,normalSolve,entries,div_eq_mul_inv] <;> ring

private theorem normal_coord {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) (u : State) (j : Fin 8) :
    ∀ᵐ x ∂μ, normal hJ ε u j x = fiberSolve ε (scalar J x) (fun i => u i x) j :=
  (normal_mem hJ ε u j).coeFn_toLp

private theorem normal_add {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) (p q : State) :
    normal hJ ε (p+q) = normal hJ ε p + normal hJ ε q := by
  funext j
  apply Lp.ext
  have h : ∀ᵐ x ∂μ, ∀ i, (p+q) i x = p i x + q i x := Filter.eventually_all.mpr
    (fun i => Lp.coeFn_add (p i) (q i))
  filter_upwards [normal_coord hJ ε (p+q) j,normal_coord hJ ε p j,normal_coord hJ ε q j,h,
    Lp.coeFn_add (normal hJ ε p j) (normal hJ ε q j)] with x h1 h2 h3 h4 h5
  change _ = (normal hJ ε p j + normal hJ ε q j : RealH) x
  rw [h5,Pi.add_apply,h1,h2,h3]
  exact congrFun ((congrArg (fiberSolve ε (scalar J x)) (funext h4)).trans
    (fiber_add ε (scalar J x) (fun i => p i x) (fun i => q i x))) j

private theorem normal_smul {J : ℝ} (hJ : 1 ≤ J) (ε c : ℝ) (p : State) :
    normal hJ ε (c • p) = c • normal hJ ε p := by
  funext j
  apply Lp.ext
  have h : ∀ᵐ x ∂μ, ∀ i, (c • p) i x = c * p i x := Filter.eventually_all.mpr
    (fun i => Lp.coeFn_smul c (p i))
  filter_upwards [normal_coord hJ ε (c • p) j,normal_coord hJ ε p j,h,
    Lp.coeFn_smul c (normal hJ ε p j)] with x h1 h2 h3 h4
  change _ = (c • normal hJ ε p j : RealH) x
  rw [h4,Pi.smul_apply,h1,h2]
  exact congrFun ((congrArg (fiberSolve ε (scalar J x)) (funext h3)).trans
    (fiber_smul ε (scalar J x) c (fun i => p i x))) j

abbrev HilbertState := PiLp 2 (fun _ : Fin 8 => RealH)

def normalLinear {J : ℝ} (hJ : 1 ≤ J) (ε : ℝ) : HilbertState →ₗ[ℝ] HilbertState where
  toFun p := WithLp.toLp 2 (normal hJ ε (WithLp.ofLp p))
  map_add' x y := congrArg (WithLp.toLp 2) (normal_add hJ ε (WithLp.ofLp x) (WithLp.ofLp y))
  map_smul' c x := congrArg (WithLp.toLp 2) (normal_smul hJ ε c (WithLp.ofLp x))

def continuousNormal {J ε : ℝ} (hJ : 1 ≤ J) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    HilbertState →L[ℝ] HilbertState :=
  (normalLinear hJ ε).mkContinuous (5/2:ℝ) (by
    intro p
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    exact continuous_inverse_bound hJ he0 he1 (WithLp.ofLp p))

theorem continuous_opNorm {J ε : ℝ} (hJ : 1 ≤ J) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    ‖continuousNormal hJ he0 he1‖ ≤ 5/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  exact continuous_inverse_bound hJ he0 he1 (WithLp.ofLp p)


/-- The squared Hilbert norm of a primary array synthesized in the actual real $L^2$ spaces. -/
def primalSq {ι : Type*} [Fintype ι] (m : Saddle.GalerkinCompression.Mesh ι) (g : ι → Primal) :=
  ∑ j, ‖m.fullStep (fun i => (g i,⟨0,0,0⟩)) j‖^2

theorem primalSq_eq {ι : Type*} [Fintype ι] (m : Saddle.GalerkinCompression.Mesh ι) (g : ι → Primal) :
    primalSq m g=mass m.length g := by
  simp [primalSq,m.norm_fullStep_sq,fullMass,mass,dotFull,dotD]

theorem partition_exact_load_response (node : ℕ → ℝ) (n : ℕ) (ha : node 0=0) (hb : node n=1)
    (hm : Monotone node) (hs : ∀ i : Fin n, node i.val<node (i.val+1))
    {J ε : ℝ} (hJ : 1 ≤ J) (hp : 0 < ε) (h1 : ε ≤ 1) (C : ℝ) :
    let m := ofNodes node n ha hb hm hs
    let t := fun i => avg J (m.left i) (m.right i)
    (∀ z w : Fin n → ℝ,
      Real.sqrt (primalSq m (fun i => (normalSolve ε (t i) (v (z i) (w i),⟨0,0,0⟩)).1)) ≤
        C * Real.sqrt (primalSq m (fun i => v (z i) (w i)))) ↔ gain ε ≤ C := by
  let m := ofNodes node n ha hb hm hs
  dsimp only
  simp only [primalSq_eq]
  apply finite_exact_load_coefficient
  · intro i; exact sub_nonneg.mpr (m.ordered i).le
  · exact (mesh_moments node n J ha hb).1
  · intro i; exact (average_bounds hJ (m.left_nonneg i) (m.ordered i).le (m.right_le_one i)).1
  · exact hp
  · exact h1

end Saddle.ContinuousGalerkin
