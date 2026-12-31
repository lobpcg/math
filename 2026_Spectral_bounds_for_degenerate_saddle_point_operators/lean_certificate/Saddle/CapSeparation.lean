import Saddle.SupThresholdWitness
import Saddle.SupDualReview

/- Proposition 4.2, following example. Both measurements and the
    endpoint are made on the same diagonal pair. -/
namespace CapSeparation
open Saddle DualReview ContinuousLinearMap ThresholdWitness

noncomputable section
def axis : E := EuclideanSpace.single 0 1

theorem rowValue (x : E) : row 2 0 x = 2 * x 1 := by
  change 2 * inner ℝ (dir 0) x = _
  rw [inn]
  change 2 * ((0:ℝ)*x 0 + Real.sqrt (1-0^2)*x 1) = _
  norm_num

theorem line : (row 2 0).ker = ℝ ∙ axis := by
  ext x
  change row 2 0 x = 0 ↔ x ∈ ℝ ∙ axis
  rw [rowValue,Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hz : x 1 = 0 := by linarith
    refine ⟨x 0,?_⟩
    ext i
    fin_cases i <;> simp [axis,EuclideanSpace.single,hz]
  rintro ⟨c,rfl⟩
  simp [axis, EuclideanSpace.single]

theorem unit : ‖axis‖ = 1 := by simp [axis,EuclideanSpace.single,PiLp.norm_single]

theorem axisEigen : lead 1 2 axis = (1:ℝ) • axis := by
  ext i
  fin_cases i <;> simp [lead,axis,EuclideanSpace.single]

theorem cap (ha : (lead 1 2).IsPositive) (t : ℝ) (ht : 0 < t) :
    rayleighLower (hilbertCap (lead 1 2) ha t) (row 2 0).ker = min 1 t := by
  rw [line,cap_rayleigh_line axis unit,cap_on_eigenvector _ ha axis axisEigen ht,
      real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]

theorem projection (ha : (lead 1 2).IsPositive) (t : ℝ) (ht : 0 < t) :
    letI := powerThreshold_complete _ ha t
    projectionGap (row 2 0).ker (powerThresholdSpace (lead 1 2) t) =
      if t ≤ 1 then 1 else 0 := by
  let := powerThreshold_complete _ ha t
  rw [line,lineGap axis unit,filterEigen _ ha ht axisEigen]
  split <;> simp [unit]

theorem eigen : ∃ w, w ≠ 0 ∧ block (lead 1 2) (row 2 0) w = (1:ℝ) • w := by
  have hn : axis ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  have hk : row 2 0 axis = 0 := by change axis ∈ (row 2 0).ker; rw [line];exact Submodule.mem_span_singleton_self _
  refine ⟨(axis,0),fun h => hn (congrArg Prod.fst h),?_⟩
  change (lead 1 2 axis + (row 2 0).adjoint 0,row 2 0 axis) = _
  rw [axisEigen,map_zero,add_zero,hk,one_smul,one_smul]

theorem roots : cubic 2 2 1 1 = -1 ∧ root 2 2 1 < 1 ∧ root 2 1 1 = 1 := by
  have test (t : ℝ) (ht : 1 ≤ t) :=
    (root_test (b:=2) (t:=t) (c:=1) (s:=1) (by norm_num) (by norm_num) ht
      (by norm_num) (le_min ht (by norm_num))).1
  refine ⟨by norm_num [cubic],lt_of_not_ge (fun h => ?_),le_antisymm ?_ ?_⟩
  · have := (test 2 (by norm_num)).mp h
    norm_num [cubic] at this
  · exact (root_spec (b:=2) (t:=1) (c:=1) (by norm_num) (by norm_num) le_rfl).1.2.trans (min_le_left _ _)
  · exact (test 1 le_rfl).mpr (by norm_num [cubic])

theorem realization :
    let A := lead 1 2
    let B := row 2 0
    ∃ ha : A.IsPositive, ‖A‖ = 2 ∧ constraintBlockGap B = 2 ∧
    A.ker ⊓ B.ker = ⊥ ∧ B.ker = ℝ ∙ axis ∧
    (letI := powerThreshold_complete _ ha 2
     letI := powerThreshold_complete _ ha 1
     let a := rayleighLower (hilbertCap A ha 2) B.ker
     a = 1 ∧ a/2 = 1/2 ∧ projectionGap B.ker (powerThresholdSpace A 2) = 0 ∧
     (projectionGap B.ker (powerThresholdSpace A 2))^2 < a/2 ∧
     projectionGap B.ker (powerThresholdSpace A 1) = 1 ∧
     cubic 2 2 a 1 = -1 ∧ root 2 2 a < 1 ∧ root 2 1 1 = 1) ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} 1 := by
  intro A B
  obtain ⟨ha,_,hn⟩ := diagFacts (t:=1) (M:=2) (by norm_num) (by norm_num)
  have hg : constraintBlockGap B = 2 :=
    (lineFacts (b:=2) (ν:=0) (by norm_num) le_rfl (by norm_num)).2.2.2
  refine ⟨ha,hn,hg,?_,line,?_,⟨⟨by norm_num,(cap_finite_spectrum_iff _ _).mpr eigen⟩,?_⟩⟩
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx,_⟩ := hx
    change lead 1 2 x = 0 at hx
    have h := coords x 1 2
    rw [hx] at h
    change x = 0
    ext i
    fin_cases i
    · simpa using h.1.symm
    · simpa using h.2.symm
  · have hp := projection ha 2 (by norm_num)
    have hp' := projection ha 1 (by norm_num)
    have hc := cap ha 2 (by norm_num)
    norm_num at hp hp' hc
    dsimp only [A,B]
    rw [hc,hp,hp']
    norm_num [roots.1,roots.2.1,roots.2.2]
  rintro s ⟨hs,hm⟩
  have hv : axis ∈ B.ker := line.symm ▸ Submodule.mem_span_singleton_self axis
  have hc : rayleighLower (hilbertCap A ha 1) B.ker = 1 := by simpa using cap ha 1 (by norm_num)
  have low (z : E) (hz : z ∈ B.kerᗮ) : 2 * ‖z‖ ≤ ‖B z‖ := hg ▸ constraintBlockGap_bound B z hz
  have h := measured_cubic_le_spectrum A B ha ⟨axis,hv⟩ unit (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1) low (by rw [hc];norm_num) hs hm
  rwa [hc,roots.2.2] at h
end
end CapSeparation
