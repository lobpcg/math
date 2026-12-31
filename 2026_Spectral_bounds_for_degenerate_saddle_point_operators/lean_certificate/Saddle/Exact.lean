import Saddle.Witness
import Saddle.CapExample

namespace Saddle

noncomputable def uniformDir : Fin 3 → ℝ := fun _ => (Real.sqrt 3)⁻¹

theorem uniform_direction_square (i : Fin 3) : uniformDir i^2 = 1/3 := by
  simp [uniformDir,inv_pow,Real.sq_sqrt,one_div]

theorem exact_operator_eigen {s : ℝ} (hs : 0 < s) (hb : s < 1) :
    planeEigen (levels 1 4) uniformDir 1 s ↔ exactF s = 1 := by
  rw [projected_eigen_iff (v:=uniformDir) (a:=levels 1 4)
    (by intro i; fin_cases i <;> norm_num [levels])
    (by simp [dot,←sq,uniform_direction_square]) hs hb]
  simp [Fin.sum_univ_three,uniform_direction_square,levels,exactF]
  rw [mul_comm s (4:ℝ)]
  simp only [div_eq_mul_inv]; ring_nf

theorem exact_example_least :
    ∃ r : ℝ, IsLeast {s : ℝ | 0 < s ∧ planeEigen (levels 1 4) uniformDir 1 s} r ∧
      6824/10000 < r ∧ r < 6825/10000 ∧
      (∀ t : ℝ, t ∈ Set.Icc 1 4 → root 1 t ((1+t)/3) < r) := by
  obtain ⟨r,⟨ha,hz⟩,he,hu⟩ := example_rational_bracket
  have hr : 0 < r := by linarith
  have hb : r < 1 := by linarith
  refine ⟨r,⟨⟨hr,(exact_operator_eigen hr hb).mpr he⟩,?_⟩,ha,hz,?_⟩
  · intro s hs
    rcases hs with ⟨hp,hw⟩
    by_cases hs1 : s < 1
    · exact (hu s hp hs1 ((exact_operator_eigen hp hs1).mp hw)).symm.le
    · linarith
  · intro t ht
    have := cap_is_maximum.2 (show root 1 t ((1+t)/3) ∈ (fun u : ℝ => root 1 u ((1+u)/3)) '' Set.Icc 1 4 from ⟨t,ht,rfl⟩)
    linarith [best_cap_bracket.2]

end Saddle
