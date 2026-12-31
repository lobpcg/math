import Saddle.Envelope
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Saddle
open BigOperators

/-- Coordinate dot product on real Euclidean n-space. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- Nonzero eigenpair for A = diag(a), B = b P_{v⊥} with multiplier in v⊥.
For s≠0, a nonzero eigenpair necessarily has a nonzero primal vector. -/
def planeEigen {n : ℕ} (a v : Fin n → ℝ) (b s : ℝ) : Prop :=
  ∃ x y : Fin n → ℝ, x ≠ 0 ∧ dot v y = 0 ∧
    (∀ i, a i*x i + b*y i = s*x i) ∧
    ∀ i, b*(x i-v i*dot v x) = s*y i

theorem projected_eigen_iff {n : ℕ} {a v : Fin n → ℝ} {b s : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hn : dot v v = 1) (hs : 0 < s) (hsb : s < b) :
    planeEigen a v b s ↔ b^2*(∑ i, v i^2/(b^2+s*a i-s^2)) = 1 := by
  let d (i : Fin n) := b^2+s*a i-s^2
  have hd (i : Fin n) : 0 < d i := denom_pos hs.le hsb (ha i)
  have hb : 0 < b := hs.trans hsb
  constructor
  · rintro ⟨x,y,hx,_,hf,hg⟩
    have he (i : Fin n) : d i*x i = b^2*v i*dot v x := by
      dsimp [d]
      linear_combination s*(hf i) + b*(hg i)
    have hz : dot v x ≠ 0 := by
      intro h
      apply hx
      funext i
      simpa [h,(hd i).ne'] using he i
    have xi (i : Fin n) : x i = (b^2*dot v x)*(v i/d i) := by
      field_simp [ne_of_gt (hd i)]
      nlinarith [he i]
    have eq : dot v x = (dot v x)*(b^2*(∑ i, v i^2/d i)) := by
      conv_lhs => unfold dot
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [xi i]
      ring
    change b^2*(∑ i, v i^2/d i) = 1
    exact (mul_left_cancel₀ hz) (by linarith [eq] : dot v x*(b^2*∑ i, v i^2/d i) = dot v x*1)
  · intro h
    let x (i : Fin n) := b^2*v i/d i
    have hvx : dot v x = 1 := by
      change ∑ i, v i*(b^2*v i/d i) = 1
      rw [← h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [d]; ring
    let y (i : Fin n) := b*(x i-v i)/s
    have hperp : dot v y = 0 := by
      calc
        dot v y = (b/s)*(dot v x-dot v v) := by
          unfold dot; rw [← Finset.sum_sub_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; dsimp [y]; ring
        _ = 0 := by rw [hvx,hn]; ring
    refine ⟨x,y,?_,hperp,?_,?_⟩
    · intro hx
      simp [hx,dot] at hvx
    · intro i
      have denomx : d i*x i=b^2*v i := by
        dsimp only [x]; field_simp [(hd i).ne']
      have sy : s*y i=b*(x i-v i) := by dsimp only [y]; field_simp
      change (b^2+s*a i-s^2)*x i=b^2*v i at denomx
      apply mul_left_cancel₀ hs.ne'
      linear_combination denomx + b*sy
    · intro i; rw [hvx,mul_one]; dsimp [y]; field_simp

def levels (m t : ℝ) : Fin 3 → ℝ := ![0,m,t]
noncomputable def direction (k j : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1-k^2),Real.sqrt (k^2-j^2),j]

theorem weights_valid {k j : ℝ} (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1) :
    0 ≤ 1-k^2 ∧ 0 ≤ k^2-j^2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 1+k by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hjk) (show 0 ≤ k+j by linarith)]

theorem direction_facts {k j : ℝ} (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1) :
    dot (direction k j) (direction k j) = 1 ∧
    direction k j 1 ^ 2 + direction k j 2 ^ 2 = k^2 ∧ direction k j 2 ^ 2 = j^2 := by
  obtain ⟨h0,h1⟩ := weights_valid hj hjk hk
  simp [dot,direction,Fin.sum_univ_three,←sq,Real.sq_sqrt h0,Real.sq_sqrt h1]

theorem three_level_eigen {b m t k j s : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1) (hs : 0 < s) (hsb : s < b) :
    planeEigen (levels m t) (direction k j) b s ↔ envelope b m t k j s = 1 := by
  obtain ⟨h0,h1⟩ := weights_valid hj hjk hk
  rw [projected_eigen_iff (v:=direction k j) (a:=levels m t) (by
    intro i; fin_cases i <;> simp [levels,hm,ht]) (direction_facts hj hjk hk).1 hs hsb]
  simp [direction,levels,Fin.sum_univ_three,envelope,Real.sq_sqrt h0,Real.sq_sqrt h1]

theorem one_angle_determinant {b m k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (s : ℝ) :
    let h := Real.sqrt (1-k^2)
    Matrix.det (!![s-m,0,-b*h; 0,s,-b*k; -b*h,-b*k,s] : Matrix (Fin 3) (Fin 3) ℝ)
      = cubic b m (m*k^2) s := by
  have ha : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) (show 0 ≤ 1+k by linarith)]
  dsimp
  simp [Matrix.det_fin_three,cubic]
  nlinarith [Real.sq_sqrt ha, show (Real.sqrt (1-k^2))^2*(b^2*s)=(1-k^2)*(b^2*s) by rw [Real.sq_sqrt ha]]

end Saddle
