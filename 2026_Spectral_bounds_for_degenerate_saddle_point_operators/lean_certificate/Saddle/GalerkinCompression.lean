import Saddle.ContinuousMultiplier
import Saddle.GalerkinFamily

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Saddle.GalerkinCompression

open Saddle.ContinuousMultiplier Saddle.GalerkinFamily

/-- Open cell interiors suffice for Lebesgue equivalence classes. -/
structure Mesh (ι : Type*) where
  left : ι → ℝ
  right : ι → ℝ
  left_nonneg : ∀ i, 0 ≤ left i
  ordered : ∀ i, left i < right i
  right_le_one : ∀ i, right i ≤ 1
  disjoint : Pairwise fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))

namespace Mesh

variable {ι : Type*} (m : Mesh ι)

abbrev region (i : ι) := Ioo (m.left i) (m.right i)
def length (i : ι) := m.right i - m.left i

private theorem subset_domain (i : ι) : m.region i ⊆ Ioo (0:ℝ) 1 :=
  fun _ hx => ⟨(m.left_nonneg i).trans_lt hx.1,hx.2.trans_le (m.right_le_one i)⟩

private theorem finite_cell (i : ι) : μ (m.region i) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (Measure.restrict_apply_le _ _)
  rw [region,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

def cell (i : ι) : H := indicatorConstLp 2 measurableSet_Ioo (m.finite_cell i) (1:ℂ)

private theorem real_measure (i : ι) : μ.real (m.region i) = m.length i := by
  rw [measureReal_def, μ,Measure.restrict_apply (show MeasurableSet (m.region i) from measurableSet_Ioo),
    inter_eq_left.mpr (m.subset_domain i),region,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (m.ordered i).le)]
  rfl

theorem cell_gram [DecidableEq ι] (i j : ι) :
    inner ℂ (m.cell i) (m.cell j) = if i=j then (m.length i : ℂ) else 0 := by
  rw [cell,cell,L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,inter_self]
    exact congrArg Complex.ofReal (m.real_measure i)
  · simp [hij,disjoint_iff_inter_eq_empty.mp (m.disjoint hij)]

theorem coefficient_moment (J : ℝ) (i : ι) :
    ∫ x in m.region i, coefficient J x ∂μ =
      (↑(m.length i * avg J (m.left i) (m.right i)) : ℂ) := by
  rw [Measure.restrict_restrict_of_subset (m.subset_domain i),region,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (m.ordered i).le]
  unfold coefficient
  rw [intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun x : ℝ => (J-1)*x) from continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  simp [length,avg]
  ring

theorem cell_moment [DecidableEq ι] (J : ℝ) (i j : ι) :
    inner ℂ (m.cell i) (TJ J (m.cell j)) =
      if i=j then (↑(m.length i * avg J (m.left i) (m.right i)) : ℂ) else 0 := by
  rw [cell,L2.inner_indicatorConstLp_one (𝕜:=ℂ) measurableSet_Ioo (m.finite_cell i)]
  have hcell := indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioo)
    (hμs:=m.finite_cell j) (c:=(1:ℂ))
  change (m.cell j) =ᵐ[μ] _ at hcell
  have hop := op_ae (coefficient J) (coefficient_continuous J) (m.cell j)
  change (TJ J (m.cell j)) =ᵐ[μ] _ at hop
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,← m.coefficient_moment]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [hop,hcell] with x hx hc
    intro hxi
    rw [hx,hc,indicator_of_mem hxi,mul_one]
  · rw [ite_eq_right hij]
    calc
      _ = ∫ _ in m.region i, (0:ℂ) ∂μ := by
        apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [hop,hcell] with x hx hc
        intro hxi
        have hxj : x ∉ m.region j := fun h => Set.disjoint_left.mp (m.disjoint hij) hxi h
        rw [hx,hc,indicator_of_notMem hxj,mul_zero]
      _ = 0 := by simp

variable [Fintype ι]

/-- The column map realizing cell-value arrays as genuine square-integrable functions. -/
def synthesis : (ι → ℂ) →ₗ[ℂ] H where
  toFun a := ∑ i, a i • m.cell i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_smul]

theorem weighted_inner (a b : ι → ℂ) :
    inner ℂ (m.synthesis a) (m.synthesis b) =
      ∑ i, star (a i) * b i * (m.length i : ℂ) := by
  classical
  change inner ℂ (∑ i, a i • m.cell i) (∑ j, b j • m.cell j) = _
  simp [sum_inner,inner_sum,inner_smul_left,inner_smul_right,m.cell_gram,
    mul_left_comm,mul_comm]

theorem compressed_inner (J : ℝ) (a b : ι → ℂ) :
    inner ℂ (m.synthesis a) (TJ J (m.synthesis b)) =
      inner ℂ (m.synthesis a) (m.synthesis fun i => (avg J (m.left i) (m.right i) : ℂ) * b i) := by
  classical
  rw [m.weighted_inner]
  change inner ℂ (∑ i, a i • m.cell i) (TJ J (∑ i, b i • m.cell i)) = _
  simp [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,m.cell_moment,
    mul_assoc,mul_left_comm,mul_comm]

/-- Orthogonal compression to the actual finite-dimensional piecewise-constant subspace. -/
theorem projection_cell_averages (J : ℝ) (b : ι → ℂ) :
    m.synthesis.range.starProjection (TJ J (m.synthesis b)) =
      m.synthesis (fun i => (avg J (m.left i) (m.right i) : ℂ) * b i) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K:=m.synthesis.range) ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  rw [inner_eq_zero_symm,inner_sub_right,m.compressed_inner,sub_self]


theorem extract_cell (a : ι → ℂ) (i : ι) :
    inner ℂ (m.cell i) (m.synthesis a) = a i * (m.length i : ℂ) := by
  classical
  change inner ℂ (m.cell i) (∑ j, a j • m.cell j) = _
  simp [inner_sum,inner_smul_right,m.cell_gram,mul_ite]

theorem synthesis_injective : Function.Injective m.synthesis := by
  intro a b h
  funext i
  have hi := congrArg (inner ℂ (m.cell i)) h
  rw [m.extract_cell,m.extract_cell] at hi
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (m.ordered i)).ne') hi

theorem weighted_norm_sq (a : ι → ℂ) :
    ‖m.synthesis a‖^2 = ∑ i, m.length i * ‖a i‖^2 := by
  have hw := m.weighted_inner a a
  rw [inner_self_eq_norm_sq_to_K] at hw
  apply Complex.ofReal_injective
  push_cast
  convert hw using 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = (starRingEnd ℂ) (a i) * a i * _
  rw [mul_comm ((starRingEnd ℂ) _),Complex.mul_conj,←Complex.sq_norm]
  push_cast
  ring

theorem synthesis_ae (a : ι → ℂ) :
    m.synthesis a =ᵐ[μ] fun x => ∑ i, (m.region i).indicator (fun _ => a i) x := by
  classical
  have hs : ∀ᵐ x ∂μ, ∀ i, ((a i • m.cell i : H) x) =
      (m.region i).indicator (fun _ => a i) x := by
    refine Filter.eventually_all.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (a i) (m.cell i),
      indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioo)
        (hμs:=m.finite_cell i) (c:=(1:ℂ))] with x h hx
    change m.cell i x = _ at hx
    rw [h,Pi.smul_apply,hx]
    by_cases hi : x ∈ m.region i <;> simp [hi]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => a i • m.cell i),hs] with x hx h
  change (∑ i, a i • m.cell i : H) x = _
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem eigenvalues_cell_averages (J : ℝ) (s : ℂ) :
    (∃ u ∈ m.synthesis.range, u ≠ 0 ∧ m.synthesis.range.starProjection (TJ J u) = s • u) ↔
      ∃ i, (avg J (m.left i) (m.right i) : ℂ) = s := by
  classical
  constructor
  · rintro ⟨_,⟨a,rfl⟩,hn,ha⟩
    have hna : a ≠ 0 := fun h => hn (by rw [h,map_zero])
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact hna (funext h)
    rw [m.projection_cell_averages,← map_smul] at ha
    exact ⟨i,mul_right_cancel₀ hi (congrFun (m.synthesis_injective ha) i)⟩
  · rintro ⟨i,rfl⟩
    let a : ι → ℂ := Pi.single i 1
    refine ⟨m.synthesis a,⟨a,rfl⟩,?_,?_⟩
    · intro h
      have ha := m.synthesis_injective (show m.synthesis a=m.synthesis 0 by simpa using h)
      simpa [a] using congrFun ha i
    · rw [m.projection_cell_averages,← map_smul]
      congr 1
      funext j
      by_cases e : j=i <;> simp [a,e]

/-- The mesh assumptions follow from the ordered nodes of an ordinary interval partition. -/
def ofNodes (node : ℕ → ℝ) (n : ℕ) (ha : node 0=0) (hb : node n=1)
    (hm : Monotone node) (hs : ∀ i : Fin n, node i.val < node (i.val+1)) : Mesh (Fin n) where
  left i := node i.val
  right i := node (i.val+1)
  left_nonneg i := ha ▸ hm (Nat.zero_le i.val)
  ordered := hs
  right_le_one i := hb ▸ hm i.isLt
  disjoint i j hij := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · have hle : i.val + 1 ≤ j.val := h
      exact (not_lt_of_ge ((hm hle).trans hy.1.le)) hx.2
    · have hle : j.val + 1 ≤ i.val := h
      exact (not_lt_of_ge ((hm hle).trans hx.1.le)) hy.2


abbrev RealH := Lp ℝ 2 μ

/-- Pointwise real-to-complex inclusion of the manuscript's scalar Hilbert space. -/
def complexify : RealH →L[ℝ] H := Complex.ofRealCLM.compLpL 2 μ

private theorem complexify_ae (u : RealH) : complexify u =ᵐ[μ] fun x => (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

theorem complexify_inner (u v : RealH) :
    inner ℂ (complexify u) (complexify v) = (inner ℝ u v : ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [complexify_ae u,complexify_ae v] with x hu hv
  simp [hu,hv,RCLike.inner_apply]

/-- Real multiplication, obtained by restriction of the complexified operator. -/
def realTJ (J : ℝ) : RealH →L[ℝ] RealH :=
  (Complex.reCLM.compLpL 2 μ).comp (((TJ J).restrictScalars ℝ).comp complexify)

theorem realTJ_ae (J : ℝ) (u : RealH) :
    realTJ J u =ᵐ[μ] fun x => (1+(J-1)*x)*u x := by
  have h := Complex.reCLM.coeFn_compLpL (TJ J (complexify u))
  have ht := op_ae (coefficient J) (coefficient_continuous J) (complexify u)
  change (TJ J (complexify u)) =ᵐ[μ] _ at ht
  change (realTJ J u) =ᵐ[μ] _ at h
  filter_upwards [h,ht,complexify_ae u] with x hr hm hu
  simp [hr,hm,hu,coefficient]

theorem complexify_realTJ (J : ℝ) (u : RealH) :
    complexify (realTJ J u) = TJ J (complexify u) := by
  apply Lp.ext
  have ht := op_ae (coefficient J) (coefficient_continuous J) (complexify u)
  change (TJ J (complexify u)) =ᵐ[μ] _ at ht
  filter_upwards [complexify_ae (realTJ J u),realTJ_ae J u,ht,complexify_ae u] with x h h' h'' hu
  simp [h,h',h'',hu,coefficient]

def realCell (i : ι) : RealH := indicatorConstLp 2 measurableSet_Ioo (m.finite_cell i) (1:ℝ)

omit [Fintype ι] in
theorem complexify_realCell (i : ι) : complexify (m.realCell i) = m.cell i := by
  apply Lp.ext
  have hr := indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioo) (hμs:=m.finite_cell i) (c:=(1:ℝ))
  have hc := indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioo) (hμs:=m.finite_cell i) (c:=(1:ℂ))
  change (m.realCell i) =ᵐ[μ] _ at hr
  change (m.cell i) =ᵐ[μ] _ at hc
  filter_upwards [complexify_ae (m.realCell i),hr,hc] with x h h' h''
  by_cases hx : x ∈ m.region i <;> simp [h,h',h'',hx]

def realSynthesis : (ι → ℝ) →ₗ[ℝ] RealH where
  toFun a := ∑ i, a i • m.realCell i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_smul]

theorem complexify_realSynthesis (a : ι → ℝ) :
    complexify (m.realSynthesis a) = m.synthesis (fun i => (a i : ℂ)) := by
  change complexify (∑ i, a i • m.realCell i) = ∑ i, (a i : ℂ) • m.cell i
  simp [m.complexify_realCell, RCLike.real_smul_eq_coe_smul (K:=ℂ)]

theorem real_weighted_inner (a b : ι → ℝ) :
    inner ℝ (m.realSynthesis a) (m.realSynthesis b) = ∑ i, a i * b i * m.length i := by
  apply Complex.ofReal_injective
  rw [← complexify_inner,m.complexify_realSynthesis,m.complexify_realSynthesis,m.weighted_inner]
  simp

theorem real_projection_cell_averages (J : ℝ) (b : ι → ℝ) :
    m.realSynthesis.range.starProjection (realTJ J (m.realSynthesis b)) =
      m.realSynthesis (fun i => avg J (m.left i) (m.right i) * b i) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K:=m.realSynthesis.range) ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  rw [inner_eq_zero_symm,inner_sub_right,sub_eq_zero]
  apply Complex.ofReal_injective
  simp only [← complexify_inner,complexify_realTJ,m.complexify_realSynthesis,
    m.compressed_inner,Complex.ofReal_mul]


theorem real_weighted_norm_sq (a : ι → ℝ) :
    ‖m.realSynthesis a‖^2 = ∑ i, m.length i * (a i)^2 := by
  have h := m.real_weighted_inner a a
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem real_synthesis_injective : Function.Injective m.realSynthesis := by
  intro a b h
  have hc := congrArg complexify h
  rw [m.complexify_realSynthesis,m.complexify_realSynthesis] at hc
  funext i
  exact Complex.ofReal_injective (congrFun (m.synthesis_injective hc) i)

/-- The Hilbert product in the manuscript has its five primal entries followed by three dual entries. -/
def entries (p : Full) : Fin 8 → ℝ :=
  ![p.1.a,p.1.b,p.1.c,p.1.d,p.1.e,p.2.f,p.2.g,p.2.h]

def fullStep (p : ι → Full) (j : Fin 8) : RealH :=
  m.realSynthesis (fun i => entries (p i) j)

/-- The eight-component saddle map prior to orthogonal Galerkin projection. -/
def fullOperator (J ε : ℝ) (x : Fin 8 → RealH) : Fin 8 → RealH :=
  ![x 5, ε • x 1 + k • x 6, x 2 - k • x 6, realTJ J (x 3), 0,
    x 0, k • (x 1 - x 2), 0]

private theorem project_step (a : ι → ℝ) :
    m.realSynthesis.range.starProjection (m.realSynthesis a) = m.realSynthesis a :=
  Submodule.starProjection_eq_self_iff.mpr ⟨a,rfl⟩

private theorem synth_add (a b : ι → ℝ) : m.realSynthesis (fun i => a i + b i) =
    m.realSynthesis a + m.realSynthesis b := m.realSynthesis.map_add a b

private theorem synth_sub (a b : ι → ℝ) : m.realSynthesis (fun i => a i - b i) =
    m.realSynthesis a - m.realSynthesis b := m.realSynthesis.map_sub a b

private theorem synth_mul (c : ℝ) (a : ι → ℝ) : m.realSynthesis (fun i => c * a i) =
    c • m.realSynthesis a := m.realSynthesis.map_smul c a

private theorem synth_zero : m.realSynthesis (fun _ => 0) = 0 := m.realSynthesis.map_zero

theorem projection_full_operator (J ε : ℝ) (p : ι → Full) :
    (fun j => m.realSynthesis.range.starProjection (fullOperator J ε (m.fullStep p) j)) =
      m.fullStep (fun i => operator ε (avg J (m.left i) (m.right i)) (p i)) := by
  funext j
  fin_cases j <;>
    simp [fullOperator,fullStep,entries,operator,constraint,m.project_step,
      m.real_projection_cell_averages,m.synth_add,m.synth_sub,m.synth_mul,m.synth_zero]

theorem norm_fullStep_sq (p : ι → Full) :
    ∑ j, ‖m.fullStep p j‖^2 = fullMass m.length p := by
  simp only [fullStep,m.real_weighted_norm_sq,fullMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  simp [entries,Fin.sum_univ_succ,dotFull,GalerkinFamily.dot,dotD]
  ring

/-- The finite normal-solution bound in the original product of Lebesgue Hilbert spaces. -/
theorem finite_full_inverse_bound {J ε : ℝ} (hJ : 1 ≤ J) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (p : ι → Full) :
    Real.sqrt (∑ j, ‖m.fullStep (fun i => normalSolve ε (avg J (m.left i) (m.right i)) (p i)) j‖^2) ≤
      (5/2:ℝ) * Real.sqrt (∑ j, ‖m.fullStep p j‖^2) := by
  rw [m.norm_fullStep_sq,m.norm_fullStep_sq]
  exact norm5over2 _ _ _ (fun i => sub_nonneg.mpr (m.ordered i).le)
    (fun i => (average_bounds hJ (m.left_nonneg i) (m.ordered i).le (m.right_le_one i)).1) he0 he1

end Mesh

end Saddle.GalerkinCompression
