import Saddle.OperatorClosureExample
import Saddle.EndpointLimits

/-! §4.3, the rational non-cap comparison acts on precisely the same
    Hilbert spaces as the true endpoint and the measured caps. -/
namespace Saddle.Example014
open ContinuousLinearMap
noncomputable section

def rationalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,0,0; 0,1/2,3/4; 0,3/4,11/4]
def C : H →L[ℝ] H := matCLM rationalMatrix

theorem noncap_form (x : H) :
    inner ℝ (C x) x = (1/2)*x 1^2 + (3/2)*x 1*x 2 + (11/4)*x 2^2 := by
  rw [C, matCLM_inner]
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,rationalMatrix]
  ring

theorem noncap_bounds :
    C.IsPositive ∧ (∀ x, inner ℝ (C x) x ≤ inner ℝ (A x) x) ∧
    (∀ x, inner ℝ (C x) x ≤ 3*inner ℝ x x) ∧ inner ℝ (C v) v = 19/12 := by
  obtain ⟨hforms,hval,_⟩ := sec43_noncap_matrix_witness
  refine ⟨?_,?_,?_,?_⟩
  · apply C.isPositive_iff.mpr
    refine ⟨matCLM_isSymmetric (M:=rationalMatrix) ?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro x
    rw [noncap_form]
    exact (hforms (x 0,x 1,x 2)).1
  · intro x
    obtain ⟨_,_,hcoord,_⟩ := measurements (b:=1) one_pos
    obtain ⟨h0,h1,h2⟩ := hcoord x
    rw [noncap_form,capCoordinate_inner,dot,Fin.sum_univ_three,h0,h1,h2]
    apply le_trans (hforms (x 0,x 1,x 2)).2.1
    dsimp only
    exact le_of_eq (by ring)
  · intro x
    rw [noncap_form,capCoordinate_inner,dot,Fin.sum_univ_three,←sq,←sq,←sq]
    exact (hforms (x 0,x 1,x 2)).2.2
  · obtain ⟨_,_,_,hw,_⟩ := measurements (b:=1) one_pos
    rw [noncap_form,hw,hw]
    exact hval

/-- The non-cap comparison is applied with its actual kernel coercivity.
    The spectral point used to bound its cubic belongs to this same block. -/
theorem noncap_comparison {b : ℝ} (hb : 0 < b) (ha : A.IsPositive) :
    rayleighLower C (B b).ker = 19/12 ∧
    rayleighLower (hilbertCap A ha 3) (B b).ker = 4/3 ∧
    ¬(hilbertCap A ha 3 - C).IsPositive ∧
    root b 3 (19/12) ≤ ell b := by
  obtain ⟨_,_,_,_,hv,hk,_,_,_,_,_,he⟩ := measurements hb
  obtain ⟨hC,hCA,h3,hc⟩ := noncap_bounds
  have hco : rayleighLower C (B b).ker = 19/12 := by rw [hk,cap_rayleigh_line v hv,hc]
  have hcap : rayleighLower (hilbertCap A ha 3) (B b).ker = 4/3 := by
    rw [cap_actual hb ha (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hco,hcap,?_,?_⟩
  · intro hh
    rw [hk,cap_rayleigh_line v hv] at hcap
    have h := hh.inner_nonneg_left v
    rw [sub_apply,inner_sub_left,hc,hcap] at h
    norm_num at h
  by_contra! h
  refine positive_exclusion A C (B b) hb (by norm_num) (by norm_num) he.1.1 h hC hCA h3 ?_ ?_ he.1.2
  · intro n hn
    have hvB : v ∈ (B b).ker := by rw [hk]; exact Submodule.mem_span_singleton_self v
    rw [real_inner_self_eq_norm_sq,← hco]
    exact rayleigh_lower_bound C (B b).ker ⟨v,hvB⟩ hv ⟨n,hn⟩
  · exact fun z hz => ((capProjection_facts v hb).2.2 z hz).ge

/-- One matrix and one direction give the strict separations for every
    admissible cap, in both scalings of the constraint. -/
theorem noncap_all_caps (ha : A.IsPositive) :
    let b := 2 * Real.sqrt 3
    (3:ℝ)/5 < root 1 3 (19/12) ∧ root 1 3 (19/12) ≤ ell 1 ∧
    (4:ℝ)/3 < root b 3 (19/12) ∧ root b 3 (19/12) ≤ ell b ∧
    ∀ u : ℝ, 1 ≤ u → u ≤ 4 →
      root 1 u (rayleighLower (hilbertCap A ha u) (B 1).ker) < 3/5 ∧
      root b u (rayleighLower (hilbertCap A ha u) (B b).ker) < 4/3 ∧
      3/4 < (root b u (rayleighLower (hilbertCap A ha u) (B b).ker))⁻¹ := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨_,_,_,_,h1,_,h2⟩ := sec43_noncap_matrix_witness
  refine ⟨h1,(noncap_comparison one_pos ha).2.2.2,h2,(noncap_comparison hb ha).2.2.2,?_⟩
  intro u hu hu4
  rw [cap_actual one_pos ha (by linarith) hu4,cap_actual hb ha (by linarith) hu4,min_eq_left hu]
  exact ⟨(cap_example_bounds hu hu4).2.trans (by norm_num),
    rescaled_all_caps_below_four_thirds hu hu4,rescaled_pseudoinverse_strict_separation.2.2 _ hu hu4⟩

/-- The §4.3 non-cap root certifies a strict inverse norm bound for
    the very same constrained Hilbert-space problem. -/
theorem noncap_inverse :
    let b := 2 * Real.sqrt 3
    let F := B b
    let r := root b 3 (19/12)
    ∃ hi : Function.Bijective (block (reducedA A F) (reducedB A F)),
      ‖hilbertPseudoInverse A F hi‖ = (ell b)⁻¹ ∧
      ‖hilbertPseudoInverse A F hi‖ ≤ r⁻¹ ∧ r⁻¹ < 3/4 := by
  intro b F r
  obtain ⟨ha,_,_,_,_,_,_,_,hi,_,_,_,_,hn,_⟩ := rescaled_exact
  obtain ⟨_,_,hr,hre,_⟩ := noncap_all_caps ha
  have hp : 0 < r := lt_trans (by norm_num) hr
  refine ⟨hi,hn,?_,?_⟩
  · rw [hn]
    exact inv_anti₀ hp hre
  · rw [inv_lt_comm₀ hp (by norm_num)]
    norm_num
    exact hr

end
end Saddle.Example014
