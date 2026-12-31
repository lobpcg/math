import Saddle.SupDualReview
import Saddle.SupFiniteWitness
import Saddle.SupOriginalTransfer
import Saddle.JointWitness

namespace DualPlus
open Saddle DualReview ContinuousLinearMap

theorem positiveRadical {b t ν : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hn : 0 < ν) :
    0 < (Real.sqrt (t^2 + 4*b^2*ν^2) - t) / 2 := by
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  rw [Real.lt_sqrt ht]
  exact lt_add_of_pos_right _ (by positivity)

theorem scaleVec (s : ℝ) (u : E × ℝ) : vec (s • u) = s • vec u := by
  funext i
  fin_cases i <;> rfl

theorem zeroVec : vec 0 = 0 := by
  funext i
  fin_cases i <;> rfl

theorem blockSpectrum (b t M ν s : ℝ) :
    s ∈ spectrum ℝ (block (lead t M) (row b ν)) ↔
      s ∈ spectrum ℝ (negWitnessMatrix b t M ν) := by
  rw [cap_finite_spectrum_iff, matrix_spectrum_eigenvector]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨vec w,fun h => hw (vecBijective.1 (h.trans zeroVec.symm)),?_⟩
    rw [← matrixAction,he,scaleVec]
  · rintro ⟨v,hv,he⟩
    obtain ⟨w,rfl⟩ := vecBijective.2 v
    exact ⟨w,fun h => hv (by rw [h,zeroVec]),vecBijective.1
      (by rw [matrixAction,he,scaleVec])⟩

theorem realize {b t M ν : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M)
    (hn : 0 ≤ ν) (ho : ν ≤ 1) (hadm : t = M → ν = 1) :
    let A := lead t M
    let B := row b ν
    let G := cut t M b ν
    let d := negThresholdEdge b t M ν
    A.IsPositive ∧ ‖A‖ = M ∧ constraintBlockGap B = b ∧
    IsLeast {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖ = 1 ∧ ‖B x‖ = q} b ∧
    (∃ W : ℝ →L[ℝ] E, B ∘L W ∘L B = B ∧ W ∘L B ∘L W = W ∧
       (B ∘L W).IsSymmetric ∧ (W ∘L B).IsSymmetric ∧ b = ‖W‖⁻¹) ∧
    IsGreatest {F : Submodule ℝ E | F ≤ primalSpace A B ∧
      (∀ x ∈ F, A x ∈ F) ∧ (∀ x ∈ F, inner ℝ (A x) x ≤ t*‖x‖^2)} G ∧
    projectionGap B.kerᗮ G = ν ∧
    (0 < ν → 0 < (Real.sqrt (t^2 + 4*b^2*ν^2) - t) / 2) ∧
    (Real.sqrt (t^2 + 4*b^2*ν^2) - t) / 2 ≤ d ∧
    0 < d ∧ d = negThresholdFn b t M ν d ∧
    IsGreatest {s : ℝ | s < 0 ∧ s ∈ spectrum ℝ (negWitnessMatrix b t M ν)} (-d) ∧
    IsGreatest {s : ℝ | s < 0 ∧ s ∈ spectrum ℝ (block A B)} (-d) ∧
    (∃ w, w ≠ 0 ∧ block A B w = (-d) • w) ∧
    ((-d : ℝ) : ℂ) ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (z.re < 0 → z.re ≤ -d) := by
  intro A B G d
  obtain ⟨ha,hnorm,hgap,hfrac,_,hm⟩ := witness hb ht htM hn ho hadm
  have hleast : IsLeast {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖ = 1 ∧ ‖B x‖ = q} b := by
    obtain ⟨hv,hP,_,_⟩ := lineFacts hb hn ho
    refine ⟨⟨dir ν,hP,hv,?_⟩,?_⟩
    · change ‖b * inner ℝ (dir ν) (dir ν)‖ = b
      rw [real_inner_self_eq_norm_sq,hv,one_pow,mul_one,Real.norm_eq_abs,abs_of_pos hb]
    · rintro _ ⟨x,hx,h1,rfl⟩
      have aux := constraintBlockGap_bound B x hx
      rw [h1,mul_one] at aux
      exact hgap.symm.le.trans aux
  have hp := constraint_penrose_gap B (hb.trans_eq hgap.symm)
  change constraintBlockGap B = b at hgap
  rw [hgap] at hp
  have hs := negThresholdEdge_spec hb ht htM hn ho
  have hg : IsGreatest {s : ℝ | s < 0 ∧ s ∈ spectrum ℝ (block A B)} (-d) :=
    ⟨⟨hm.1.1,(blockSpectrum ..).mpr hm.1.2⟩,fun _ h => hm.2 ⟨h.1,(blockSpectrum ..).mp h.2⟩⟩
  obtain ⟨w,hw,he⟩ := (cap_finite_spectrum_iff _ _).mp hg.1.2
  refine ⟨ha,hnorm,hgap,hleast,hp,reducedLow b ν ht htM,hfrac,positiveRadical hb ht,
    negThresholdEdge_sqrt_lower hb ht htM hn ho,hs.1,hs.2.1,hm,hg,⟨w,hw,he⟩,
    eigen_complex_mem A B hw he,?_⟩
  intro z hz
  rw [complexified_block_spectrum A B ha.isSymmetric] at hz
  obtain ⟨s,hsm,rfl⟩ := hz
  exact ⟨rfl,fun h => hg.2 ⟨h,hsm⟩⟩

end DualPlus
