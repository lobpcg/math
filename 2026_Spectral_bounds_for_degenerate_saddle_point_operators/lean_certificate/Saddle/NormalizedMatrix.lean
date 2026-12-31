import Saddle.NormalizedEdge
import Saddle.Angle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Saddle

/-- The four primal coordinates, in the order used in §8.3. -/
noncomputable def normalizedA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1/4,1,1,1]

/-- The rows are (a,0,c,0) and (0,1,0), with a²=z and c²=1-z. -/
noncomputable def normalizedB (a c : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![a,0,c,0;0,1,0,0]

noncomputable def normalizedSaddle (a c : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks normalizedA (normalizedB a c).transpose (normalizedB a c) 0

theorem normalized_rows (a c z : ℝ) (ha : a^2=z) (hc : c^2=1-z) :
    normalizedB a c * (normalizedB a c).transpose=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,normalizedB,Fin.sum_univ_succ]; nlinarith

/-- Reordering to (x₁,x₃,u₁) and (x₂,u₂,x₄). -/
def normalizedReindex : (Fin 4 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 3) where
  toFun := fun
    | .inl i => ![Sum.inl 0,Sum.inr 0,Sum.inl 1,Sum.inr 2] i
    | .inr i => ![Sum.inl 2,Sum.inr 1] i
  invFun := fun
    | .inl i => ![Sum.inl 0,Sum.inl 2,Sum.inr 0] i
    | .inr i => ![Sum.inl 1,Sum.inr 1,Sum.inl 3] i
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i|i) <;> fin_cases i <;> rfl

theorem normalized_block_shift (a c s : ℝ) :
    Matrix.reindex normalizedReindex normalizedReindex
      (s • (1 : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ)-normalizedSaddle a c) =
    Matrix.fromBlocks (!![s-1/4,0,-a;0,s-1,-c;-a,-c,s] : Matrix (Fin 3) (Fin 3) ℝ)
       0 0 (!![s-1,-1,0;-1,s,0;0,0,s-1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply,normalizedReindex,normalizedSaddle,normalizedA,normalizedB,
      Matrix.fromBlocks,Matrix.one_apply,Matrix.diagonal,Matrix.submatrix,Matrix.transpose_apply]

theorem normalized_full_spectrum (a c z s : ℝ) (ha : a^2=z) (hc : c^2=1-z) :
    s ∈ spectrum ℝ (normalizedSaddle a c) ↔
      SaddleReview.q z s * ((s^2-s-1)*(s-1))=0 := by
  have small : Matrix.det (!![s-1,-1,0;-1,s,0;0,0,s-1] : Matrix (Fin 3) (Fin 3) ℝ) =
      (s^2-s-1)*(s-1) := by rw [Matrix.det_fin_three]; simp; ring
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Algebra.algebraMap_eq_smul_one,
    ←Matrix.det_reindex_self normalizedReindex,normalized_block_shift,Matrix.det_fromBlocks_zero₂₁,
    SaddleReview.arrowhead_determinant a c s z ha hc,small]
  simp only [isUnit_iff_ne_zero,not_ne_iff]

/-- For the actual six-dimensional saddle matrix, 1/2 is the least positive spectral value. -/
theorem normalized_full_sharp (a c : ℝ) (ha : a^2=5/12) (hc : c^2=1-5/12) :
    IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ (normalizedSaddle a c)} (1/2) := by
  constructor
  · change 0 < (1/2 : ℝ) ∧ _; constructor
    · norm_num
    · rw [normalized_full_spectrum a c (5/12) _ ha hc,SaddleReview.exact_factor]; norm_num
  · rintro s ⟨hs,h⟩
    rw [normalized_full_spectrum a c (5/12) _ ha hc] at h
    rcases mul_eq_zero.mp h with h|h
    · exact SaddleReview.smallest_positive_root.2 ⟨hs,h⟩
    rcases mul_eq_zero.mp h with h|h
    · by_contra! hh
      nlinarith [mul_pos hs (show 0<1-s by linarith)]
    · linarith

/-- Exact unit-kernel minimum of the high-subspace squared norm of the actual two-row B. -/
theorem normalized_high_angle (a c z : ℝ) (ha : a^2=z) (hc : c^2=1-z) :
    IsLeast {w : ℝ | ∃ x : Fin 4 → ℝ, (normalizedB a c).mulVec x=0 ∧
      dot x x=1 ∧ x 1^2+x 2^2+x 3^2=w} z := by
  have unit : a^2+c^2=1 := by linarith
  constructor
  · refine ⟨![c,0,-a,0],?_,?_,?_⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,normalizedB]; ring
    · simp [dot,Fin.sum_univ_succ]; nlinarith
    · simp [ha]
  · rintro w ⟨x,hB,hn,rfl⟩
    have h₀ := congrFun hB 0
    have h₁ := congrFun hB 1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,normalizedB] at h₀ h₁
    have hn' : x 0^2+x 2^2+x 3^2=1 := by
      simp [dot,Fin.sum_univ_succ,h₁] at hn; nlinarith only [hn]
    have h2 : a^2*x 0^2 = c^2*x 2^2 := by
      have h : a*x 0 = -(c*x 2) := by linarith
      have hh := congrArg (fun r : ℝ => r^2) h
      nlinarith only [hh]
    have hh : z*(1-x 3^2)=x 2^2 := by
      calc
        _ = a^2*(x 0^2+x 2^2) := by rw [ha]; nlinarith only [congrArg (z*·) hn']
        _ = (c^2+a^2)*x 2^2 := by nlinarith only [h2]
        _ = _ := by rw [add_comm,unit,one_mul]
    have pos := mul_nonneg (sq_nonneg c) (sq_nonneg (x 3))
    rw [hc] at pos
    rw [h₁]
    nlinarith only [hh,pos]

/-- The Rayleigh range of this positive diagonal leading block has endpoints 1/4 and 1. -/
theorem normalized_leading_extrema :
    let values := {r : ℝ | ∃ x : Fin 4 → ℝ, dot x x=1 ∧ dot (normalizedA.mulVec x) x=r}
    IsLeast values (1/4) ∧ IsGreatest values 1 := by
  let values := {r : ℝ | ∃ x : Fin 4 → ℝ, dot x x=1 ∧ dot (normalizedA.mulVec x) x=r}
  have forms (x : Fin 4 → ℝ) :
      dot x x=x 0^2+x 1^2+x 2^2+x 3^2 ∧
      dot (normalizedA.mulVec x) x=x 0^2/4+x 1^2+x 2^2+x 3^2 := by
    constructor <;> simp [dot,normalizedA,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  have e₁ : (1/4 : ℝ) ∈ values := by
    refine ⟨![1,0,0,0],?_,?_⟩
    · rw [(forms _).1]; norm_num
    · rw [(forms _).2]; norm_num
  have e₂ : (1 : ℝ) ∈ values := by
    refine ⟨![0,1,0,0],?_,?_⟩
    · rw [(forms _).1]; norm_num
    · rw [(forms _).2]; norm_num
  refine ⟨⟨e₁,?_⟩,⟨e₂,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [(forms x).1] at hx
    rw [(forms x).2]
    nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  · rintro _ ⟨x,hx,rfl⟩
    rw [(forms x).1] at hx
    rw [(forms x).2]
    nlinarith [sq_nonneg (x 0)]

/-- Applying any purported universal affine bound to the actual normalized saddle family
forces its coefficient to be at most 4/5. -/
theorem normalized_matrix_obstruction (C : ℝ)
    (h : ∀ (a c z s : ℝ), a^2=z → c^2=1-z → 0<z → z<1 → 0<s →
      s ∈ spectrum ℝ (normalizedSaddle a c) → 1/4+C*z*(1-1/4)≤s) : C≤4/5 := by
  let a := Real.sqrt (5/12)
  let c := Real.sqrt (1-5/12)
  have ha : a^2=5/12 := Real.sq_sqrt (by norm_num)
  have hc : c^2=1-5/12 := Real.sq_sqrt (by norm_num)
  exact SaddleReview.coefficient_obstruction C (h a c _ _ ha hc (by norm_num) (by norm_num)
    (by norm_num) (normalized_full_sharp a c ha hc).1.2)
/-- The strict comparison example in (8.3) with its actual, isolated positive spectral edge. -/
theorem normalized_full_bracket (a c : ℝ) (ha : a^2=1/2) (hc : c^2=1-1/2) :
    ∃ r : ℝ, (55061614/100000000<r ∧ r<55061615/100000000) ∧
      IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ (normalizedSaddle a c)} r := by
  obtain ⟨r,hroot,hlo,hhi⟩ := SaddleReview.bracket_least_root
  have hr1 : r<1 := hhi.trans (by norm_num)
  refine ⟨r,⟨hlo,hhi⟩,⟨hroot.1.1,?_⟩,?_⟩
  · rw [normalized_full_spectrum a c (1/2) r ha hc]
    exact mul_eq_zero.mpr (.inl hroot.1.2)
  · rintro s ⟨hs,h⟩
    rw [normalized_full_spectrum a c (1/2) s ha hc] at h
    rcases mul_eq_zero.mp h with h|h
    · exact hroot.2 ⟨hs,h⟩
    · by_contra! hh
      have hs1 := hh.trans hr1
      rcases mul_eq_zero.mp h with h|h
      · nlinarith [mul_pos hs (sub_pos.mpr hs1)]
      · linarith

end Saddle
