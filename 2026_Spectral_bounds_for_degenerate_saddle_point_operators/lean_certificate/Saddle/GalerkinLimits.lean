import Saddle.ContinuousGalerkin

open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
noncomputable section
namespace Saddle.GalerkinLimits
open Saddle.GalerkinFamily Saddle.GalerkinCompression.Mesh Saddle.ContinuousGalerkin Saddle.ContinuousMultiplier

abbrev Primary := Fin 5 → RealH

def leadingMap (J ε : ℝ) (u : Primary) : Primary := ![0,ε • u 1,u 2,realTJ J (u 3),0]
def constraintMap (u : Primary) : Fin 3 → RealH := ![u 0,k • (u 1-u 2),0]

def commonKernel (J ε : ℝ) : Submodule ℝ Primary where
  carrier := {u | leadingMap J ε u = 0 ∧ constraintMap u = 0}
  zero_mem' := by constructor <;> funext i <;> fin_cases i <;> simp [leadingMap,constraintMap]
  add_mem' := by
    rintro u v ⟨hua,hub⟩ ⟨hva,hvb⟩
    constructor
    · calc
        leadingMap J ε (u+v) = leadingMap J ε u + leadingMap J ε v := by
          funext i; fin_cases i <;> simp [leadingMap,smul_add]
        _ = 0 := by rw [hua,hva,zero_add]
    · calc
        constraintMap (u+v) = constraintMap u + constraintMap v := by
          funext i; fin_cases i <;> simp [constraintMap,smul_sub,smul_add] ; abel
        _ = 0 := by rw [hub,hvb,zero_add]
  smul_mem' := by
    rintro c u ⟨ha,hb⟩
    constructor
    · calc
        leadingMap J ε (c • u) = c • leadingMap J ε u := by
          funext i; fin_cases i <;> simp [leadingMap,smul_comm c ε]
        _ = 0 := by rw [ha,smul_zero]
    · calc
        constraintMap (c • u) = c • constraintMap u := by
          funext i; fin_cases i <;> simp [constraintMap,smul_sub,smul_comm c k]
        _ = 0 := by rw [hb,smul_zero]

private theorem realTJ_injective {J : ℝ} (hJ : 1 < J) : Function.Injective (realTJ J) := by
  apply (LinearMap.ker_eq_bot.mp ·)
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change realTJ J u = 0 at hu
  have hc := complexify_realTJ J u
  rw [hu,map_zero] at hc
  have he : TJ J (complexify u) = (0:ℂ) • complexify u := by simpa using hc.symm
  have hz := no_eigenvectors hJ 0 (complexify u) he
  have hh := complexify_inner u u
  rw [hz,inner_zero_left] at hh
  exact inner_self_eq_zero.mp (Complex.ofReal_eq_zero.mp hh.symm)

theorem commonKernel_coords {J ε : ℝ} (hJ : 1 < J) (he : 0 < ε) (u : Primary) :
    u ∈ commonKernel J ε ↔ u 0=0 ∧ u 1=0 ∧ u 2=0 ∧ u 3=0 := by
  change (leadingMap J ε u=0 ∧ constraintMap u=0) ↔ _
  constructor
  · rintro ⟨ha,hb⟩
    have h0 := congrFun hb 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    change ε • u 1 = 0 at h1
    change realTJ J (u 3) = 0 at h3
    exact ⟨h0,(smul_eq_zero.mp h1).resolve_left he.ne',h2,
      realTJ_injective hJ (h3.trans (map_zero _).symm)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    constructor <;> funext i <;> fin_cases i <;> simp [leadingMap,constraintMap,h0,h1,h2,h3]

private def nullEmbedding (J ε : ℝ) : RealH →ₗ[ℝ] commonKernel J ε where
  toFun w := ⟨![0,0,0,0,w],by
    constructor <;> funext i <;> fin_cases i <;> simp [leadingMap,constraintMap]⟩
  map_add' u v := by apply Subtype.ext; funext i; fin_cases i <;> simp
  map_smul' c u := by apply Subtype.ext; funext i; fin_cases i <;> simp

private theorem nullEmbedding_injective (J ε : ℝ) : Function.Injective (nullEmbedding J ε) := by
  intro w v h
  exact congrArg (fun u : commonKernel J ε => u.val 4) h

private def uniformMesh (n : ℕ) : Saddle.GalerkinCompression.Mesh (Fin (n+1)) :=
  ofNodes (fun i => (i:ℝ)/(n+1)) (n+1) (by simp) (by push_cast; field_simp)
    (fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))
    (fun i => div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i.val) (by positivity))

theorem commonKernel_infinite (J ε : ℝ) : ¬FiniteDimensional ℝ (commonKernel J ε) := by
  intro hf
  let n := Module.finrank ℝ (commonKernel J ε)
  have h := LinearMap.finrank_le_finrank_of_injective
    (f:=(nullEmbedding J ε).comp (uniformMesh n).realSynthesis)
    ((nullEmbedding_injective J ε).comp (uniformMesh n).real_synthesis_injective)
  simp [n] at h

def saddleMap (J ε : ℝ) : State →ₗ[ℝ] State where
  toFun := fullOperator J ε
  map_add' u v := by
    funext i; fin_cases i <;> simp [fullOperator,smul_sub,smul_add] <;> abel
  map_smul' c u := by
    funext i; fin_cases i <;> simp [fullOperator,smul_sub,smul_add,smul_comm c k,smul_comm c ε]

private def saddleNullEmbedding (J ε : ℝ) : RealH →ₗ[ℝ] (saddleMap J ε).ker where
  toFun w := ⟨![0,0,0,0,w,0,0,0],by
    change fullOperator J ε _ = 0
    funext i; fin_cases i <;> simp [fullOperator]⟩
  map_add' u v := by apply Subtype.ext; funext i; fin_cases i <;> simp
  map_smul' c u := by apply Subtype.ext; funext i; fin_cases i <;> simp

theorem saddleKernel_infinite (J ε : ℝ) : ¬FiniteDimensional ℝ (saddleMap J ε).ker := by
  intro hf
  let n := Module.finrank ℝ (saddleMap J ε).ker
  have hi : Function.Injective (saddleNullEmbedding J ε) := fun _ _ e =>
    congrArg (fun u : (saddleMap J ε).ker => u.val 4) e
  have h := LinearMap.finrank_le_finrank_of_injective
    (f:=(saddleNullEmbedding J ε).comp (uniformMesh n).realSynthesis)
    (hi.comp (uniformMesh n).real_synthesis_injective)
  simp [n] at h


/-- For arbitrary varying partitions, the estimates vanish uniformly without a diameter restriction. -/
theorem two_direct_limits (J M : ℕ → ℝ) (hJ : ∀ n, 2 ≤ J n)
    (hinf : Tendsto J atTop atTop) (hM : ∀ n, (J n+1)/2 ≤ M n) :
    Tendsto (fun n => Saddle.root 1 (M n) ((1+1/J n)/2)) atTop (𝓝 0) ∧
      Tendsto (fun n => Saddle.root 1 (1/J n) (1/J n)) atTop (𝓝 0) := by
  have hj n : 0 < J n := by linarith [hJ n]
  have hε n : 0 < 1/J n := one_div_pos.mpr (hj n)
  have hε1 n : 1/J n < 1 := (div_lt_one (hj n)).mpr (by linarith [hJ n])
  have hc n : 0 < (1+1/J n)/2 := by linarith [hε n]
  have hc1 n : (1+1/J n)/2 < 1 := by linarith [hε1 n]
  have hm n : 1 ≤ M n := by linarith [hJ n,hM n]
  have invlim : Tendsto (fun n => 1/J n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hinf
  constructor
  · apply squeeze_zero (fun n => (Saddle.root_spec (by norm_num : 0 < (1:ℝ)) (hc n)
      ((hc1 n).le.trans (hm n))).1.1.le) (g:=fun n => Real.sqrt (2*(1/J n)))
    · intro n
      apply (Saddle.galerkin_fullnorm_cubic (hc n) (hc1 n) (hm n)).le.trans
      apply Real.sqrt_le_sqrt
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (zero_lt_one.trans_le (hm n)) (hj n)]
      have h := mul_le_mul_of_nonneg_right (hc1 n).le (hj n).le
      linarith [hM n]
    · simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul invlim).sqrt
  · apply invlim.congr'
    filter_upwards with n
    rw [Saddle.saturated_root (hε n) (by norm_num),min_eq_left (hε1 n).le]

theorem arbitrary_partition_limits (J M : ℕ → ℝ) (cells : ℕ → ℕ) (node : ℕ → ℕ → ℝ)
    (hJ : ∀ n, 2 ≤ J n) (hinf : Tendsto J atTop atTop)
    (ha : ∀ n, node n 0=0) (hb : ∀ n, node n (cells n)=1) (hm : ∀ n, Monotone (node n))
    (hM : ∀ n (i : Fin (cells n)), avg (J n) (node n i.val) (node n (i.val+1)) ≤ M n) :
    Tendsto (fun n => Saddle.root 1 (M n) ((1+1/J n)/2)) atTop (𝓝 0) ∧
      Tendsto (fun n => Saddle.root 1 (1/J n) (1/J n)) atTop (𝓝 0) :=
  two_direct_limits J M hJ hinf (fun n =>
    mesh_spectral_upper_bound (node n) (cells n) (J n) (M n) (ha n) (hb n) (hm n) (hM n))

def cellMax (J : ℝ) (node : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (n+1)))
    (fun i : Fin (n+1) => avg J (node i.val) (node (i.val+1)))

theorem exact_cellmax_limits (J : ℕ → ℝ) (count : ℕ → ℕ) (node : ℕ → ℕ → ℝ)
    (hJ : ∀ n, 2 ≤ J n) (hinf : Tendsto J atTop atTop)
    (ha : ∀ n, node n 0=0) (hb : ∀ n, node n (count n+1)=1) (hm : ∀ n, Monotone (node n)) :
    Tendsto (fun n => Saddle.root 1 (cellMax (J n) (node n) (count n)) ((1+1/J n)/2)) atTop (𝓝 0) ∧
      Tendsto (fun n => Saddle.root 1 (1/J n) (1/J n)) atTop (𝓝 0) := by
  apply arbitrary_partition_limits J _ (fun n => count n+1) node hJ hinf ha hb hm
  intro n i
  exact Finset.le_sup' (fun j : Fin (count n+1) => avg (J n) (node n j.val) (node n (j.val+1))) (Finset.mem_univ i)


def direction (z w : RealH) : Primary := ![0,k • z,k • z,w,0]
def high (u : Primary) : Primary := ![0,0,u 2,u 3,0]
def cap (ε : ℝ) (u : Primary) : Primary := ![0,ε • u 1,u 2,u 3,0]
def pair (u v : Primary) : ℝ := ∑ i, inner ℝ (u i) (v i)
def sqNorm (u : Primary) : ℝ := ∑ i, ‖u i‖^2

def reduced (J ε : ℝ) (u : Primary) : Prop :=
  constraintMap u=0 ∧ ∀ y ∈ commonKernel J ε, pair u y = 0

private theorem perpendicular_iff {J ε : ℝ} (hJ : 1 < J) (he : 0 < ε) (u : Primary) :
    (∀ y ∈ commonKernel J ε, pair u y=0) ↔ u 4=0 := by
  constructor
  · intro h
    let y := (nullEmbedding J ε (u 4)).val
    have hy : y ∈ commonKernel J ε := (nullEmbedding J ε (u 4)).property
    have hz := h y hy
    simpa [pair,Fin.sum_univ_succ,y,nullEmbedding] using hz
  · intro hu y hy
    obtain ⟨h0,h1,h2,h3⟩ := (commonKernel_coords hJ he y).mp hy
    simp [pair,Fin.sum_univ_succ,hu,h0,h1,h2,h3]

theorem reduced_param {J ε : ℝ} (hJ : 1 < J) (he : 0 < ε) (u : Primary) :
    reduced J ε u ↔ ∃ z w, u=direction z w := by
  rw [reduced,perpendicular_iff hJ he]
  constructor
  · rintro ⟨hc,h4⟩
    have h0 : u 0=0 := congrFun hc 0
    have hk : k • (u 1-u 2)=0 := congrFun hc 1
    have h12 := sub_eq_zero.mp ((smul_eq_zero.mp hk).resolve_left k_pos.ne')
    refine ⟨k⁻¹ • u 1,u 3,?_⟩
    funext i
    fin_cases i <;> simp [direction,h0,h12,h4,smul_smul,k_pos.ne']
  · rintro ⟨z,w,rfl⟩
    constructor
    · funext i; fin_cases i <;> simp [direction,constraintMap]
    · rfl

theorem direction_norm (z w : RealH) : sqNorm (direction z w)=‖z‖^2+‖w‖^2 := by
  simp [sqNorm,direction,Fin.sum_univ_succ,norm_smul,abs_of_pos k_pos]
  linear_combination 2*‖z‖^2*k_sq

theorem direction_high (z w : RealH) : sqNorm (high (direction z w))=‖z‖^2/2+‖w‖^2 := by
  simp [sqNorm,direction,high,Fin.sum_univ_succ,norm_smul,abs_of_pos k_pos]
  linear_combination ‖z‖^2*k_sq

theorem direction_cap (ε : ℝ) (z w : RealH) :
    pair (cap ε (direction z w)) (direction z w)=(1+ε)/2*‖z‖^2+‖w‖^2 := by
  simp [pair,cap,direction,Fin.sum_univ_succ,real_inner_smul_left,real_inner_smul_right,norm_smul,abs_of_pos k_pos]
  linear_combination (1+ε)*‖z‖^2*k_sq

theorem direction_energy (J ε : ℝ) (z w : RealH) :
    pair (leadingMap J ε (direction z w)) (direction z w) =
      (1+ε)/2*‖z‖^2+inner ℝ (realTJ J w) w := by
  simp [pair,leadingMap,direction,Fin.sum_univ_succ,real_inner_smul_left,real_inner_smul_right,norm_smul,abs_of_pos k_pos]
  linear_combination (1+ε)*‖z‖^2*k_sq

theorem multiplier_lower {J : ℝ} (hJ : 1 ≤ J) (w : RealH) :
    ‖w‖^2 ≤ inner ℝ (realTJ J w) w := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) w w) (L2.integrable_inner (𝕜:=ℝ) (realTJ J w) w)
  filter_upwards [realTJ_ae J w,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=(1:ℝ)))] with x h hx
  simp only [h,Real.inner_apply]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hJ) hx.1.le) (sq_nonneg (w x))]

private def singleMesh : Saddle.GalerkinCompression.Mesh Unit where
  left _ := 0
  right _ := 1
  left_nonneg _ := le_rfl
  ordered _ := zero_lt_one
  right_le_one _ := le_rfl
  disjoint _ _ h := False.elim (h (Subsingleton.elim _ _))

def unitDirection : Primary := direction (singleMesh.realSynthesis (fun _ => 1)) 0

private theorem one_cell_unit : ‖singleMesh.realSynthesis (fun _ => 1)‖^2=1 := by
  simp [real_weighted_norm_sq,Saddle.GalerkinCompression.Mesh.length,singleMesh]

theorem common_extremizer {J ε : ℝ} (hJ : 1<J) (he : 0<ε) :
    reduced J ε unitDirection ∧ sqNorm unitDirection = 1 ∧ sqNorm (high unitDirection)=1/2 ∧
    pair (leadingMap J ε unitDirection) unitDirection=(1+ε)/2 ∧ pair (cap ε unitDirection) unitDirection=(1+ε)/2 := by
  refine ⟨(reduced_param hJ he _).mpr ⟨_,_,rfl⟩,?_⟩
  simp [unitDirection,direction_norm,direction_high,direction_energy,direction_cap,one_cell_unit]

/-- The unit-sphere infima for the original and capped forms and the squared high-band angle
    are all attained, including in the infinite-dimensional model. -/
theorem continuous_constants {J ε : ℝ} (hJ : 1<J) (he : 0<ε) (hε : ε<1) :
    let vals := fun (f : Primary → ℝ) => {r : ℝ | ∃ u, reduced J ε u ∧ sqNorm u=1 ∧ f u=r}
    IsLeast (vals fun u => sqNorm (high u)) (1/2) ∧
    IsLeast (vals fun u => pair (leadingMap J ε u) u) ((1+ε)/2) ∧
    IsLeast (vals fun u => pair (cap ε u) u) ((1+ε)/2) := by
  obtain ⟨hr,hu,ha,ho,hc⟩ := common_extremizer hJ he
  dsimp only
  refine ⟨⟨⟨unitDirection,hr,hu,ha⟩,?_⟩,⟨⟨unitDirection,hr,hu,ho⟩,?_⟩,
    ⟨⟨unitDirection,hr,hu,hc⟩,?_⟩⟩
  all_goals rintro _ ⟨u,hn,hnorm,rfl⟩
  all_goals obtain ⟨z,w,rfl⟩ := (reduced_param hJ he u).mp hn
  all_goals rw [direction_norm] at hnorm
  · rw [direction_high]; linarith [sq_nonneg ‖w‖]
  · rw [direction_energy]
    nlinarith [multiplier_lower hJ.le w,mul_nonneg (sub_nonneg.mpr hε.le) (sq_nonneg ‖w‖),
      congrArg (fun a : ℝ => ε*a) hnorm]
  · rw [direction_cap]
    nlinarith [mul_nonneg (sub_nonneg.mpr hε.le) (sq_nonneg ‖w‖),congrArg (fun a : ℝ => ε*a) hnorm]


def compressed {ι : Type*} [Fintype ι] (m : Saddle.GalerkinCompression.Mesh ι) (J : ℝ) :
    m.realSynthesis.range →L[ℝ] m.realSynthesis.range :=
  m.realSynthesis.range.orthogonalProjectionOnto.comp ((realTJ J).comp m.realSynthesis.range.subtypeL)

theorem average_le_compressed_norm {ι : Type*} [Fintype ι] (m : Saddle.GalerkinCompression.Mesh ι)
    (J : ℝ) (i : ι) : avg J (m.left i) (m.right i) ≤ ‖compressed m J‖ := by
  classical
  let a : ι → ℝ := Pi.single i 1
  let v : m.realSynthesis.range := ⟨m.realSynthesis a,a,rfl⟩
  have hv : v≠0 := by
    intro he
    have h : m.realSynthesis a=m.realSynthesis 0 := by
      rw [map_zero]; exact congrArg Subtype.val he
    have h0 := congrFun (m.real_synthesis_injective h) i
    simp [a] at h0
  let t := avg J (m.left i) (m.right i)
  have hTv : compressed m J v=t • v := by
    apply Subtype.ext
    change m.realSynthesis.range.starProjection (realTJ J (m.realSynthesis a))=t • m.realSynthesis a
    rw [m.real_projection_cell_averages,←map_smul]
    congr 1
    funext j
    by_cases e : j=i <;> simp [a,t,e]
  have hh := (compressed m J).le_opNorm v
  rw [hTv,norm_smul,Real.norm_eq_abs] at hh
  exact (le_abs_self t).trans ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hh)

theorem compressed_partition_limits (J : ℕ → ℝ) (cells : ℕ → ℕ) (node : ℕ → ℕ → ℝ)
    (hJ : ∀ n, 2 ≤ J n) (hinf : Tendsto J atTop atTop)
    (ha : ∀ n, node n 0=0) (hb : ∀ n, node n (cells n)=1) (hm : ∀ n, Monotone (node n))
    (hs : ∀ n (i : Fin (cells n)), node n i.val < node n (i.val+1)) :
    let mesh := fun n => ofNodes (node n) (cells n) (ha n) (hb n) (hm n) (hs n)
    Tendsto (fun n => Saddle.root 1 ‖compressed (mesh n) (J n)‖ ((1+1/J n)/2)) atTop (𝓝 0) ∧
      Tendsto (fun n => Saddle.root 1 (1/J n) (1/J n)) atTop (𝓝 0) := by
  apply arbitrary_partition_limits J _ cells node hJ hinf ha hb hm
  intro n i
  exact average_le_compressed_norm _ _ i

def toFiber (u : Primary) (x : ℝ) : Primal := ⟨u 0 x,u 1 x,u 2 x,u 3 x,u 4 x⟩
def rangeProjection (u : Primary) : Primary := ![0,u 1,u 2,u 3,0]

/-- In the continuous direct-integral diagonalization, the inclusive threshold and the
    continuous cap apply their scalar functions to the five multiplication symbols. -/
theorem functional_calculus_ae {J ε : ℝ} (hJ : 1≤J) (h0 : 0<ε) (h1 : ε<1) (u : Primary) :
    ∀ᵐ x ∂μ,
      toFiber (high u) x = diagFun (fun a => if 1≤a then 1 else 0) ε (scalar J x) (toFiber u x) ∧
      toFiber (cap ε u) x = diagFun (fun a => min a 1) ε (scalar J x) (toFiber u x) ∧
      toFiber (rangeProjection u) x = diagFun (fun a => if 0<a then 1 else 0) ε (scalar J x) (toFiber u x) ∧
      toFiber (leadingMap J ε u) x = leading ε (scalar J x) (toFiber u x) := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=(1:ℝ))),
    Lp.coeFn_zero ℝ 2 μ,Lp.coeFn_smul ε (u 1),realTJ_ae J (u 3)] with x hx hz he ht
  have htx : 1≤scalar J x := by unfold scalar; linarith [mul_nonneg (sub_nonneg.mpr hJ) hx.1.le]
  have hpos := zero_lt_one.trans_le htx
  simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at hz he
  rw [high_one _ h1 htx,cap_one _ h1.le htx]
  simp only [toFiber,high,cap,rangeProjection,leadingMap,leading,GalerkinFamily.high,diagFun]
  change (⟨(0:RealH) x,(0:RealH) x,u 2 x,u 3 x,(0:RealH) x⟩ : Primal) = _ ∧ _
  change (realTJ J (u 3)) x = scalar J x * u 3 x at ht
  simp [he,ht,h0,hpos]
  exact hz


theorem rangeProjection_reduced {J ε : ℝ} (hJ : 1<J) (he : 0<ε) (u : Primary) (hu : reduced J ε u) :
    rangeProjection u=u := by
  obtain ⟨z,w,rfl⟩ := (reduced_param hJ he _).mp hu
  rfl

theorem positive_angle_exact {J ε : ℝ} (hJ : 1<J) (he : 0<ε) :
    IsLeast {r : ℝ | ∃ u, reduced J ε u ∧ sqNorm u=1 ∧ sqNorm (rangeProjection u)=r} 1 := by
  obtain ⟨hr,hs,-⟩ := common_extremizer hJ he
  refine ⟨⟨unitDirection,hr,hs,by rwa [rangeProjection_reduced hJ he _ hr]⟩,?_⟩
  rintro a ⟨u,hu,hs,rfl⟩
  rw [rangeProjection_reduced hJ he _ hu,hs]

def adjConstraint (y : Fin 3 → RealH) : Primary := ![y 0,k • y 1,-k • y 1,0,0]
def dualPair (y z : Fin 3 → RealH) : ℝ := ∑ i, inner ℝ (y i) (z i)
def dualSq (y : Fin 3 → RealH) : ℝ := ∑ i, ‖y i‖^2

theorem constraint_adjoint (u : Primary) (y : Fin 3 → RealH) :
    dualPair (constraintMap u) y = pair u (adjConstraint y) := by
  simp [dualPair,pair,constraintMap,adjConstraint,Fin.sum_univ_succ,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left]
  ring

theorem dualRange (y : Fin 3 → RealH) : (∃ u, constraintMap u=y) ↔ y 2=0 := by
  constructor
  · rintro ⟨u,rfl⟩; rfl
  · intro hy
    refine ⟨![y 0,k⁻¹ • y 1,0,0,0],?_⟩
    funext i
    fin_cases i <;> simp [constraintMap,hy,smul_smul,k_pos.ne']

theorem infsup_exact : IsLeast {r : ℝ | ∃ y, (∃ u, constraintMap u=y) ∧ dualSq y=1 ∧ sqNorm (adjConstraint y)=r} 1 := by
  have hiso (y : Fin 3 → RealH) (hy : y 2=0) : sqNorm (adjConstraint y)=dualSq y := by
    simp [adjConstraint,sqNorm,dualSq,Fin.sum_univ_succ,norm_smul,hy,abs_of_pos k_pos]
    linear_combination 2*‖y 1‖^2*k_sq
  let y : Fin 3 → RealH := ![singleMesh.realSynthesis (fun _ => 1),0,0]
  have hy : y 2=0 := rfl
  have hs : dualSq y=1 := by simp [y,dualSq,Fin.sum_univ_succ,one_cell_unit]
  refine ⟨⟨y,(dualRange y).mpr hy,hs,(hiso y hy).trans hs⟩,?_⟩
  rintro r ⟨u,hu,hn,rfl⟩
  rw [hiso _ ((dualRange _).mp hu),hn]

theorem leading_gap_exact {J ε : ℝ} (hJ : 1≤J) (he : 0<ε) (h1 : ε≤1) :
    IsLeast {r : ℝ | ∃ u : Primary, (∃ v, leadingMap J ε v=u) ∧ sqNorm u=1 ∧ pair (leadingMap J ε u) u=r} ε := by
  let z := singleMesh.realSynthesis (fun _ => 1)
  let u : Primary := ![0,z,0,0,0]
  have hz : ‖z‖^2=1 := one_cell_unit
  have hnorm : sqNorm u=1 := by simp [sqNorm,u,Fin.sum_univ_succ,hz]
  have hval : pair (leadingMap J ε u) u=ε := by
    simp [pair,leadingMap,u,Fin.sum_univ_succ,real_inner_smul_left,hz]
  have hr : leadingMap J ε ![0,ε⁻¹ • z,0,0,0]=u := by
    funext i; fin_cases i <;> simp [leadingMap,u,smul_smul,he.ne']
  refine ⟨⟨u,⟨_,hr⟩,hnorm,hval⟩,?_⟩
  rintro r ⟨w,⟨v,hv⟩,hn,rfl⟩
  have h0 : w 0=0 := (congrFun hv 0).symm
  have h4 : w 4=0 := (congrFun hv 4).symm
  simp [sqNorm,Fin.sum_univ_succ,h0,h4] at hn
  simp [pair,leadingMap,Fin.sum_univ_succ,real_inner_smul_left]
  nlinarith [multiplier_lower hJ (w 3),congrArg (fun a : ℝ => ε*a) hn,
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ‖w 2‖),mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ‖w 3‖)]

end Saddle.GalerkinLimits
