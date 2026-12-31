import Saddle.Flatten

namespace Saddle
open BigOperators

def normalComponent {n : ℕ} (v x : Fin n → ℝ) (i : Fin n) := x i - v i*dot v x

theorem component_orthogonal {n : ℕ} {v : Fin n → ℝ} (hn : dot v v=1) (x : Fin n → ℝ) :
    dot v (normalComponent v x)=0 := by
  have id' : dot v (normalComponent v x) = dot v x - dot v v*dot v x := by
    unfold dot normalComponent; rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp only [dot]; ring
  rw [id',hn]; ring

theorem kernel_unit_multiple {n : ℕ} {v x : Fin n → ℝ} (hv : dot v v=1) (hx : dot x x=1)
    (hk : ∀ i, normalComponent v x i=0) :
    ∃ z : ℝ, z^2=1 ∧ ∀ i, x i=v i*z := by
  let z := dot v x
  have h (i : Fin n) : x i=v i*z := sub_eq_zero.mp (hk i)
  refine ⟨z,?_,h⟩
  have hr : dot x x=dot v v*z^2 := by
    unfold dot; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; rw [h i]; ring
  rw [hx,hv,one_mul] at hr; exact hr.symm

theorem witness_unit_tails {k j : ℝ} (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1)
    {x : Fin 3 → ℝ} (hx : dot x x=1) (hker : ∀ i, normalComponent (direction k j) x i=0) :
    x 1^2 + x 2^2 = k^2 ∧ x 2^2=j^2 := by
  have hf := direction_facts hj hjk hk
  obtain ⟨z,hz,hh⟩ := kernel_unit_multiple hf.1 hx hker
  rw [hh 1,hh 2,mul_pow,mul_pow,hz,mul_one,mul_one]
  exact hf.2

theorem direction_attains {k j : ℝ} (hj : 0 ≤ j) (hjk : j ≤ k) (hk : k ≤ 1) (i : Fin 3) :
    normalComponent (direction k j) (direction k j) i = 0 := by
  simp [normalComponent,(direction_facts hj hjk hk).1]

def capEnergy {n : ℕ} (a x : Fin n → ℝ) (t : ℝ) := ∑ i, min (a i) t * x i^2

theorem exact_cap_coercivity {t : ℝ} (hl : 1 ≤ t) (hu : t ≤ 4) :
    IsLeast {c : ℝ | ∃ x : Fin 3 → ℝ, dot x x=1 ∧ (∀ i, normalComponent uniformDir x i=0) ∧
      capEnergy (levels 1 4) x t=c} ((1+t)/3) := by
  have hv : dot uniformDir uniformDir=1 := by simp [dot,←sq,uniform_direction_square]
  have hbase : capEnergy (levels 1 4) uniformDir t=(1+t)/3 := by
    simp [capEnergy,Fin.sum_univ_three,levels,uniform_direction_square,
      min_eq_left (show 0 ≤ t by linarith),min_eq_left hl,min_eq_right hu]; ring
  constructor
  · exact ⟨uniformDir,hv,fun i => by simp [normalComponent,hv],hbase⟩
  · rintro c ⟨x,hx,hk,hc⟩
    obtain ⟨z,hz,hh⟩ := kernel_unit_multiple hv hx hk
    have hsq (i : Fin 3) : x i^2=uniformDir i^2 := by rw [hh i,mul_pow,hz,mul_one]
    have hxc : capEnergy (levels 1 4) x t=capEnergy (levels 1 4) uniformDir t := by
      unfold capEnergy; simp only [hsq]
    linarith

end Saddle
