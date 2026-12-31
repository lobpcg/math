import Saddle.NegativeThreshold
import Saddle.CapOperators
import Saddle.SplitCap
import Saddle.Benchmark
import Saddle.Original
import Saddle.LoadResponse
import Saddle.ProductInverse
import Saddle.OriginalCap
import Saddle.OriginalGeometry

namespace Saddle
open BigOperators ContinuousLinearMap Asymptotics Filter

/-! ### 1. Exact 2D RT0-P0 mixed Darcy assembly on a uniform N x N square mesh
Cell resistance `eta : DarcyCell N -> R`, homogeneous normal flux `sigma . n = 0` on the boundary.
The RT0 flux mass and stiffness matrices are assembled cell by cell from the exact element
bilinear form `(h^2/6) * (w_L^2 + w_R^2 + (w_L + w_R)^2 + w_B^2 + w_T^2 + (w_B + w_T)^2)`. -/

abbrev DarcyCell (N : ℕ) := Fin N × Fin N
abbrev DarcyXEdge (N : ℕ) := Fin (N - 1) × Fin N
abbrev DarcyYEdge (N : ℕ) := Fin N × Fin (N - 1)
abbrev DarcyFlux (N : ℕ) := DarcyXEdge N ⊕ DarcyYEdge N

/-- Indicator of the left vertical interior edge of cell `c`. -/
def darcyDeltaL {N : ℕ} (c : DarcyCell N) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl (i, j) => if i.1 + 1 = c.1.1 ∧ j = c.2 then 1 else 0
  | Sum.inr _ => 0

/-- Indicator of the right vertical interior edge of cell `c`. -/
def darcyDeltaR {N : ℕ} (c : DarcyCell N) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl (i, j) => if i.1 = c.1.1 ∧ j = c.2 then 1 else 0
  | Sum.inr _ => 0

/-- Indicator of the bottom horizontal interior edge of cell `c`. -/
def darcyDeltaB {N : ℕ} (c : DarcyCell N) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl _ => 0
  | Sum.inr (i, j) => if i = c.1 ∧ j.1 + 1 = c.2.1 then 1 else 0

/-- Indicator of the top horizontal interior edge of cell `c`. -/
def darcyDeltaT {N : ℕ} (c : DarcyCell N) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl _ => 0
  | Sum.inr (i, j) => if i = c.1 ∧ j.1 = c.2.1 then 1 else 0

/-- Left vertical edge flux value of cell `c` (0 on the left domain boundary). -/
def darcyCellLeft {N : ℕ} (w : DarcyFlux N → ℝ) (c : DarcyCell N) : ℝ :=
  if h : 0 < c.1.1 then w (Sum.inl (⟨c.1.1 - 1, by omega⟩, c.2)) else 0

/-- Right vertical edge flux value of cell `c` (0 on the right domain boundary). -/
def darcyCellRight {N : ℕ} (w : DarcyFlux N → ℝ) (c : DarcyCell N) : ℝ :=
  if h : c.1.1 < N - 1 then w (Sum.inl (⟨c.1.1, h⟩, c.2)) else 0

/-- Bottom horizontal edge flux value of cell `c` (0 on the bottom domain boundary). -/
def darcyCellBot {N : ℕ} (w : DarcyFlux N → ℝ) (c : DarcyCell N) : ℝ :=
  if h : 0 < c.2.1 then w (Sum.inr (c.1, ⟨c.2.1 - 1, by omega⟩)) else 0

/-- Top horizontal edge flux value of cell `c` (0 on the top domain boundary). -/
def darcyCellTop {N : ℕ} (w : DarcyFlux N → ℝ) (c : DarcyCell N) : ℝ :=
  if h : c.2.1 < N - 1 then w (Sum.inr (c.1, ⟨c.2.1, h⟩)) else 0

private theorem sum_darcyDeltaL {N : ℕ} (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    ∑ e : DarcyFlux N, darcyDeltaL c e * w e = darcyCellLeft w c := by
  rw [Fintype.sum_sum_type]
  have h2 : ∑ e : DarcyYEdge N, darcyDeltaL c (Sum.inr e) * w (Sum.inr e) = 0 := by
    simp [darcyDeltaL]
  rw [h2, add_zero]
  unfold darcyCellLeft
  split_ifs with hc
  · let e0 : DarcyXEdge N := (⟨c.1.1 - 1, by omega⟩, c.2)
    rw [Finset.sum_eq_single e0]
    · have h1 : c.1.1 - 1 + 1 = c.1.1 := by omega
      simp [darcyDeltaL, e0, h1]
    · intro b _ hne
      simp only [darcyDeltaL]
      split_ifs with hcond
      · exfalso; apply hne
        exact Prod.ext (Fin.ext (by dsimp [e0]; omega)) hcond.2
      · ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    simp only [darcyDeltaL]
    split_ifs with hcond
    · omega
    · ring

private theorem sum_darcyDeltaR {N : ℕ} (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    ∑ e : DarcyFlux N, darcyDeltaR c e * w e = darcyCellRight w c := by
  rw [Fintype.sum_sum_type]
  have h2 : ∑ e : DarcyYEdge N, darcyDeltaR c (Sum.inr e) * w (Sum.inr e) = 0 := by
    simp [darcyDeltaR]
  rw [h2, add_zero]
  unfold darcyCellRight
  split_ifs with hc
  · let e0 : DarcyXEdge N := (⟨c.1.1, hc⟩, c.2)
    rw [Finset.sum_eq_single e0]
    · simp [darcyDeltaR, e0]
    · intro b _ hne
      simp only [darcyDeltaR]
      split_ifs with hcond
      · exfalso; apply hne
        exact Prod.ext (Fin.ext hcond.1) hcond.2
      · ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    simp only [darcyDeltaR]
    split_ifs with hcond
    · have := b.1.2; omega
    · ring

private theorem sum_darcyDeltaB {N : ℕ} (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    ∑ e : DarcyFlux N, darcyDeltaB c e * w e = darcyCellBot w c := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : DarcyXEdge N, darcyDeltaB c (Sum.inl e) * w (Sum.inl e) = 0 := by
    simp [darcyDeltaB]
  rw [h1, zero_add]
  unfold darcyCellBot
  split_ifs with hc
  · let e0 : DarcyYEdge N := (c.1, ⟨c.2.1 - 1, by omega⟩)
    rw [Finset.sum_eq_single e0]
    · have h1 : c.2.1 - 1 + 1 = c.2.1 := by omega
      simp [darcyDeltaB, e0, h1]
    · intro b _ hne
      simp only [darcyDeltaB]
      split_ifs with hcond
      · exfalso; apply hne
        exact Prod.ext hcond.1 (Fin.ext (by dsimp [e0]; omega))
      · ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    simp only [darcyDeltaB]
    split_ifs with hcond
    · omega
    · ring

private theorem sum_darcyDeltaT {N : ℕ} (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    ∑ e : DarcyFlux N, darcyDeltaT c e * w e = darcyCellTop w c := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ e : DarcyXEdge N, darcyDeltaT c (Sum.inl e) * w (Sum.inl e) = 0 := by
    simp [darcyDeltaT]
  rw [h1, zero_add]
  unfold darcyCellTop
  split_ifs with hc
  · let e0 : DarcyYEdge N := (c.1, ⟨c.2.1, hc⟩)
    rw [Finset.sum_eq_single e0]
    · simp [darcyDeltaT, e0]
    · intro b _ hne
      simp only [darcyDeltaT]
      split_ifs with hcond
      · exfalso; apply hne
        exact Prod.ext hcond.1 (Fin.ext hcond.2)
      · ring
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro b _
    simp only [darcyDeltaT]
    split_ifs with hcond
    · have := b.2.2; omega
    · ring

/-- Exact RT0 element mass matrix on cell `c` of a uniform square mesh of size `h`. -/
noncomputable def darcyCellMass (N : ℕ) (h : ℝ) (c : DarcyCell N) :
    Matrix (DarcyFlux N) (DarcyFlux N) ℝ :=
  fun e₁ e₂ =>
    (h ^ 2 / 6) *
      (darcyDeltaL c e₁ * darcyDeltaL c e₂ +
       darcyDeltaR c e₁ * darcyDeltaR c e₂ +
       (darcyDeltaL c e₁ + darcyDeltaR c e₁) * (darcyDeltaL c e₂ + darcyDeltaR c e₂) +
       darcyDeltaB c e₁ * darcyDeltaB c e₂ +
       darcyDeltaT c e₁ * darcyDeltaT c e₂ +
       (darcyDeltaB c e₁ + darcyDeltaT c e₁) * (darcyDeltaB c e₂ + darcyDeltaT c e₂))

/-- Assembled RT0 weighted flux matrix `A_fem` for piecewise constant cell resistance `eta`. -/
noncomputable def darcyStiff (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) :
    Matrix (DarcyFlux N) (DarcyFlux N) ℝ :=
  ∑ c : DarcyCell N, eta c • darcyCellMass N h c

/-- Assembled RT0 flux mass matrix `M_sigma` (`eta = 1`). -/
noncomputable def darcyMass (N : ℕ) (h : ℝ) : Matrix (DarcyFlux N) (DarcyFlux N) ℝ :=
  darcyStiff N h (fun _ => 1)

/-- Assembled RT0-P0 divergence coupling matrix `B_fem`. -/
def darcyDiv (N : ℕ) (h : ℝ) : Matrix (DarcyCell N) (DarcyFlux N) ℝ :=
  fun c e => h * (darcyDeltaL c e - darcyDeltaR c e + darcyDeltaB c e - darcyDeltaT c e)

theorem darcyCellMass_mulVec (N : ℕ) (h : ℝ) (c : DarcyCell N) (w : DarcyFlux N → ℝ)
    (e : DarcyFlux N) :
    (darcyCellMass N h c).mulVec w e =
      (h ^ 2 / 6) *
        (darcyDeltaL c e * (2 * darcyCellLeft w c + darcyCellRight w c) +
         darcyDeltaR c e * (darcyCellLeft w c + 2 * darcyCellRight w c) +
         darcyDeltaB c e * (2 * darcyCellBot w c + darcyCellTop w c) +
         darcyDeltaT c e * (darcyCellBot w c + 2 * darcyCellTop w c)) := by
  simp only [Matrix.mulVec, dotProduct, darcyCellMass]
  have hrew : ∀ x : DarcyFlux N,
      (h ^ 2 / 6) *
        (darcyDeltaL c e * darcyDeltaL c x +
         darcyDeltaR c e * darcyDeltaR c x +
         (darcyDeltaL c e + darcyDeltaR c e) * (darcyDeltaL c x + darcyDeltaR c x) +
         darcyDeltaB c e * darcyDeltaB c x +
         darcyDeltaT c e * darcyDeltaT c x +
         (darcyDeltaB c e + darcyDeltaT c e) * (darcyDeltaB c x + darcyDeltaT c x)) * w x =
      (h ^ 2 / 6) *
        ((2 * darcyDeltaL c e + darcyDeltaR c e) * (darcyDeltaL c x * w x) +
         (darcyDeltaL c e + 2 * darcyDeltaR c e) * (darcyDeltaR c x * w x) +
         (2 * darcyDeltaB c e + darcyDeltaT c e) * (darcyDeltaB c x * w x) +
         (darcyDeltaB c e + 2 * darcyDeltaT c e) * (darcyDeltaT c x * w x)) := by
    intro x; ring
  simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_darcyDeltaL, sum_darcyDeltaR, sum_darcyDeltaB, sum_darcyDeltaT]
  ring

theorem darcyCellMass_quad (N : ℕ) (h : ℝ) (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    dotProduct w ((darcyCellMass N h c).mulVec w) =
      (h ^ 2 / 6) *
        (darcyCellLeft w c ^ 2 + darcyCellRight w c ^ 2 +
          (darcyCellLeft w c + darcyCellRight w c) ^ 2 +
         darcyCellBot w c ^ 2 + darcyCellTop w c ^ 2 +
          (darcyCellBot w c + darcyCellTop w c) ^ 2) := by
  simp only [dotProduct, darcyCellMass_mulVec]
  have hrew : ∀ e : DarcyFlux N,
      w e *
        ((h ^ 2 / 6) *
          (darcyDeltaL c e * (2 * darcyCellLeft w c + darcyCellRight w c) +
           darcyDeltaR c e * (darcyCellLeft w c + 2 * darcyCellRight w c) +
           darcyDeltaB c e * (2 * darcyCellBot w c + darcyCellTop w c) +
           darcyDeltaT c e * (darcyCellBot w c + 2 * darcyCellTop w c))) =
      (h ^ 2 / 6) *
        ((2 * darcyCellLeft w c + darcyCellRight w c) * (darcyDeltaL c e * w e) +
         (darcyCellLeft w c + 2 * darcyCellRight w c) * (darcyDeltaR c e * w e) +
         (2 * darcyCellBot w c + darcyCellTop w c) * (darcyDeltaB c e * w e) +
         (darcyCellBot w c + 2 * darcyCellTop w c) * (darcyDeltaT c e * w e)) := by
    intro e; ring
  simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_darcyDeltaL, sum_darcyDeltaR, sum_darcyDeltaB, sum_darcyDeltaT]
  ring

theorem darcyCellMass_transpose (N : ℕ) (h : ℝ) (c : DarcyCell N) :
    (darcyCellMass N h c).transpose = darcyCellMass N h c := by
  ext e₁ e₂
  simp only [Matrix.transpose_apply, darcyCellMass]
  ring

theorem darcyStiff_transpose (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) :
    (darcyStiff N h eta).transpose = darcyStiff N h eta := by
  unfold darcyStiff
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.transpose_smul, darcyCellMass_transpose]

theorem darcyStiff_mulVec (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) (w : DarcyFlux N → ℝ) :
    (darcyStiff N h eta).mulVec w = ∑ c : DarcyCell N, eta c • (darcyCellMass N h c).mulVec w := by
  ext e
  simp only [darcyStiff, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ x : DarcyFlux N,
      (∑ c : DarcyCell N, eta c • darcyCellMass N h c) e x * w x =
      ∑ c : DarcyCell N, eta c * (darcyCellMass N h c e x * w x) := by
    intro x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum]

theorem darcyStiff_quad (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) (w : DarcyFlux N → ℝ) :
    dotProduct w ((darcyStiff N h eta).mulVec w) =
      ∑ c : DarcyCell N, eta c * dotProduct w ((darcyCellMass N h c).mulVec w) := by
  rw [darcyStiff_mulVec]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ e : DarcyFlux N, w e * ∑ c : DarcyCell N, eta c * (darcyCellMass N h c).mulVec w e
      = ∑ e : DarcyFlux N, ∑ c : DarcyCell N, eta c * (w e * (darcyCellMass N h c).mulVec w e) := by
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    _ = ∑ c : DarcyCell N, ∑ e : DarcyFlux N, eta c * (w e * (darcyCellMass N h c).mulVec w e) :=
          Finset.sum_comm
    _ = ∑ c : DarcyCell N, eta c * ∑ e : DarcyFlux N, w e * (darcyCellMass N h c).mulVec w e := by
          apply Finset.sum_congr rfl; intro c _; rw [← Finset.mul_sum]

theorem darcyCellMass_quad_nonneg (N : ℕ) (h : ℝ) (c : DarcyCell N) (w : DarcyFlux N → ℝ) :
    0 ≤ dotProduct w ((darcyCellMass N h c).mulVec w) := by
  rw [darcyCellMass_quad]
  positivity

theorem darcyStiff_quad_nonneg (N : ℕ) (h : ℝ) {eta : DarcyCell N → ℝ}
    (heta : ∀ c, 0 ≤ eta c) (w : DarcyFlux N → ℝ) :
    0 ≤ dotProduct w ((darcyStiff N h eta).mulVec w) := by
  rw [darcyStiff_quad]
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (heta c) (darcyCellMass_quad_nonneg N h c w))

theorem darcyMass_quad_pos (N : ℕ) {h : ℝ} (hh : h ≠ 0) {w : DarcyFlux N → ℝ} (hw : w ≠ 0) :
    0 < dotProduct w ((darcyMass N h).mulVec w) := by
  have hex : ∃ e : DarcyFlux N, w e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨e, he⟩ := hex
  have hhpos : 0 < h ^ 2 / 6 := by positivity
  have hcell : ∃ c : DarcyCell N, 0 < dotProduct w ((darcyCellMass N h c).mulVec w) := by
    cases e with
    | inl p =>
      let c : DarcyCell N := (⟨p.1.1, by omega⟩, p.2)
      refine ⟨c, ?_⟩
      rw [darcyCellMass_quad]
      have hr : darcyCellRight w c = w (Sum.inl p) := by
        unfold darcyCellRight
        exact dite_eq_left p.1.2
      rw [hr]
      have hsq : 0 < w (Sum.inl p) ^ 2 := sq_pos_of_ne_zero he
      have hrest : 0 ≤ darcyCellLeft w c ^ 2 + (darcyCellLeft w c + w (Sum.inl p)) ^ 2 +
          darcyCellBot w c ^ 2 + darcyCellTop w c ^ 2 +
          (darcyCellBot w c + darcyCellTop w c) ^ 2 := by positivity
      nlinarith
    | inr p =>
      let c : DarcyCell N := (p.1, ⟨p.2.1, by omega⟩)
      refine ⟨c, ?_⟩
      rw [darcyCellMass_quad]
      have ht : darcyCellTop w c = w (Sum.inr p) := by
        unfold darcyCellTop
        exact dite_eq_left p.2.2
      rw [ht]
      have hsq : 0 < w (Sum.inr p) ^ 2 := sq_pos_of_ne_zero he
      have hrest : 0 ≤ darcyCellLeft w c ^ 2 + darcyCellRight w c ^ 2 +
          (darcyCellLeft w c + darcyCellRight w c) ^ 2 + darcyCellBot w c ^ 2 +
          (darcyCellBot w c + w (Sum.inr p)) ^ 2 := by positivity
      nlinarith
  obtain ⟨c0, hc0⟩ := hcell
  unfold darcyMass
  rw [darcyStiff_quad]
  simp only [one_mul]
  have hterm : dotProduct w ((darcyCellMass N h c0).mulVec w) ≤
      ∑ c : DarcyCell N, dotProduct w ((darcyCellMass N h c).mulVec w) :=
    Finset.single_le_sum (fun c _ => darcyCellMass_quad_nonneg N h c w) (Finset.mem_univ c0)
  linarith

/-- Explicit 1D three-point mass stencil `(h^2/6)(w_prev + 4 w_cur + w_next)` on x-edges. -/
theorem darcyMass_mulVec_x (N : ℕ) (h : ℝ) (w : DarcyFlux N → ℝ) (i : Fin (N - 1)) (j : Fin N) :
    (darcyMass N h).mulVec w (Sum.inl (i, j)) =
      (h ^ 2 / 6) *
        ((if h1 : 0 < i.1 then w (Sum.inl (⟨i.1 - 1, by omega⟩, j)) else 0) +
         4 * w (Sum.inl (i, j)) +
         (if h2 : i.1 + 1 < N - 1 then w (Sum.inl (⟨i.1 + 1, h2⟩, j)) else 0)) := by
  unfold darcyMass
  rw [darcyStiff_mulVec, Finset.sum_apply]
  simp only [Pi.smul_apply, one_smul, darcyCellMass_mulVec]
  let cL : DarcyCell N := (⟨i.1, by omega⟩, j)
  let cR : DarcyCell N := (⟨i.1 + 1, by omega⟩, j)
  have hne : cL ≠ cR := by
    intro hEq; have := congrArg (fun c : DarcyCell N => c.1.1) hEq; dsimp [cL, cR] at this; omega
  have hsub : ({cL, cR} : Finset (DarcyCell N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hLL : darcyDeltaL cL (Sum.inl (i, j)) = 0 := by simp [darcyDeltaL, cL]
    have hLR : darcyDeltaR cL (Sum.inl (i, j)) = 1 := by simp [darcyDeltaR, cL]
    have hRL : darcyDeltaL cR (Sum.inl (i, j)) = 1 := by simp [darcyDeltaL, cR]
    have hRR : darcyDeltaR cR (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaR, cR]
      rw [ite_eq_right (fun h => by omega)]
    have hL_right : darcyCellRight w cL = w (Sum.inl (i, j)) := by
      unfold darcyCellRight; exact dite_eq_left i.2
    have hR_left : darcyCellLeft w cR = w (Sum.inl (i, j)) := by
      unfold darcyCellLeft
      exact dite_eq_left (by dsimp [cR]; omega : 0 < cR.1.1)
    have hL_left : darcyCellLeft w cL =
        if h1 : 0 < i.1 then w (Sum.inl (⟨i.1 - 1, by omega⟩, j)) else 0 := rfl
    have hR_right : darcyCellRight w cR =
        if h2 : i.1 + 1 < N - 1 then w (Sum.inl (⟨i.1 + 1, h2⟩, j)) else 0 := rfl
    simp only [darcyDeltaB, darcyDeltaT, hLL, hLR, hRL, hRR, hL_right, hR_left, hL_left, hR_right]
    ring
  · intro c _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hL0 : darcyDeltaL c (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaL]; split_ifs with hcond
      · exfalso; apply hnot.2; exact Prod.ext (Fin.ext (by dsimp [cR]; omega)) hcond.2.symm
      · rfl
    have hR0 : darcyDeltaR c (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaR]; split_ifs with hcond
      · exfalso; apply hnot.1; exact Prod.ext (Fin.ext (by dsimp [cL]; omega)) hcond.2.symm
      · rfl
    simp [darcyDeltaB, darcyDeltaT, hL0, hR0]

/-- Explicit 1D three-point mass stencil `(h^2/6)(w_prev + 4 w_cur + w_next)` on y-edges. -/
theorem darcyMass_mulVec_y (N : ℕ) (h : ℝ) (w : DarcyFlux N → ℝ) (i : Fin N) (j : Fin (N - 1)) :
    (darcyMass N h).mulVec w (Sum.inr (i, j)) =
      (h ^ 2 / 6) *
        ((if h1 : 0 < j.1 then w (Sum.inr (i, ⟨j.1 - 1, by omega⟩)) else 0) +
         4 * w (Sum.inr (i, j)) +
         (if h2 : j.1 + 1 < N - 1 then w (Sum.inr (i, ⟨j.1 + 1, h2⟩)) else 0)) := by
  unfold darcyMass
  rw [darcyStiff_mulVec, Finset.sum_apply]
  simp only [Pi.smul_apply, one_smul, darcyCellMass_mulVec]
  let cB : DarcyCell N := (i, ⟨j.1, by omega⟩)
  let cT : DarcyCell N := (i, ⟨j.1 + 1, by omega⟩)
  have hne : cB ≠ cT := by
    intro hEq; have := congrArg (fun c : DarcyCell N => c.2.1) hEq; dsimp [cB, cT] at this; omega
  have hsub : ({cB, cT} : Finset (DarcyCell N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hBB : darcyDeltaB cB (Sum.inr (i, j)) = 0 := by simp [darcyDeltaB, cB]
    have hBT : darcyDeltaT cB (Sum.inr (i, j)) = 1 := by simp [darcyDeltaT, cB]
    have hTB : darcyDeltaB cT (Sum.inr (i, j)) = 1 := by simp [darcyDeltaB, cT]
    have hTT : darcyDeltaT cT (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaT, cT]
      rw [ite_eq_right (fun h => by omega)]
    have hB_top : darcyCellTop w cB = w (Sum.inr (i, j)) := by
      unfold darcyCellTop; exact dite_eq_left j.2
    have hT_bot : darcyCellBot w cT = w (Sum.inr (i, j)) := by
      unfold darcyCellBot
      exact dite_eq_left (by dsimp [cT]; omega : 0 < cT.2.1)
    have hB_bot : darcyCellBot w cB =
        if h1 : 0 < j.1 then w (Sum.inr (i, ⟨j.1 - 1, by omega⟩)) else 0 := rfl
    have hT_top : darcyCellTop w cT =
        if h2 : j.1 + 1 < N - 1 then w (Sum.inr (i, ⟨j.1 + 1, h2⟩)) else 0 := rfl
    simp only [darcyDeltaL, darcyDeltaR, hBB, hBT, hTB, hTT, hB_top, hT_bot, hB_bot, hT_top]
    ring
  · intro c _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hB0 : darcyDeltaB c (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaB]; split_ifs with hcond
      · exfalso; apply hnot.2; exact Prod.ext hcond.1.symm (Fin.ext (by dsimp [cT]; omega))
      · rfl
    have hT0 : darcyDeltaT c (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaT]; split_ifs with hcond
      · exfalso; apply hnot.1; exact Prod.ext hcond.1.symm (Fin.ext (by dsimp [cB]; omega))
      · rfl
    simp [darcyDeltaL, darcyDeltaR, hB0, hT0]

theorem darcyDiv_mulVec (N : ℕ) (h : ℝ) (w : DarcyFlux N → ℝ) (c : DarcyCell N) :
    (darcyDiv N h).mulVec w c =
      h * (darcyCellLeft w c - darcyCellRight w c + darcyCellBot w c - darcyCellTop w c) := by
  simp only [Matrix.mulVec, dotProduct, darcyDiv]
  have hrew : ∀ e : DarcyFlux N,
      h * (darcyDeltaL c e - darcyDeltaR c e + darcyDeltaB c e - darcyDeltaT c e) * w e =
      h * (darcyDeltaL c e * w e - darcyDeltaR c e * w e +
           darcyDeltaB c e * w e - darcyDeltaT c e * w e) := by
    intro e; ring
  simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_darcyDeltaL, sum_darcyDeltaR, sum_darcyDeltaB, sum_darcyDeltaT]

theorem darcyDiv_transpose_mulVec_x (N : ℕ) (h : ℝ) (u : DarcyCell N → ℝ)
    (i : Fin (N - 1)) (j : Fin N) :
    (darcyDiv N h).transpose.mulVec u (Sum.inl (i, j)) =
      h * (u (⟨i.1 + 1, by omega⟩, j) - u (⟨i.1, by omega⟩, j)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, darcyDiv]
  let cL : DarcyCell N := (⟨i.1, by omega⟩, j)
  let cR : DarcyCell N := (⟨i.1 + 1, by omega⟩, j)
  have hne : cL ≠ cR := by
    intro hEq; have := congrArg (fun c : DarcyCell N => c.1.1) hEq; dsimp [cL, cR] at this; omega
  have hsub : ({cL, cR} : Finset (DarcyCell N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hLL : darcyDeltaL cL (Sum.inl (i, j)) = 0 := by simp [darcyDeltaL, cL]
    have hLR : darcyDeltaR cL (Sum.inl (i, j)) = 1 := by simp [darcyDeltaR, cL]
    have hRL : darcyDeltaL cR (Sum.inl (i, j)) = 1 := by simp [darcyDeltaL, cR]
    have hRR : darcyDeltaR cR (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaR, cR]
      rw [ite_eq_right (fun h => by omega)]
    simp only [darcyDeltaB, darcyDeltaT, hLL, hLR, hRL, hRR]
    ring
  · intro c _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hL0 : darcyDeltaL c (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaL]; split_ifs with hcond
      · exfalso; apply hnot.2; exact Prod.ext (Fin.ext (by dsimp [cR]; omega)) hcond.2.symm
      · rfl
    have hR0 : darcyDeltaR c (Sum.inl (i, j)) = 0 := by
      simp only [darcyDeltaR]; split_ifs with hcond
      · exfalso; apply hnot.1; exact Prod.ext (Fin.ext (by dsimp [cL]; omega)) hcond.2.symm
      · rfl
    simp [darcyDeltaB, darcyDeltaT, hL0, hR0]

theorem darcyDiv_transpose_mulVec_y (N : ℕ) (h : ℝ) (u : DarcyCell N → ℝ)
    (i : Fin N) (j : Fin (N - 1)) :
    (darcyDiv N h).transpose.mulVec u (Sum.inr (i, j)) =
      h * (u (i, ⟨j.1 + 1, by omega⟩) - u (i, ⟨j.1, by omega⟩)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, darcyDiv]
  let cB : DarcyCell N := (i, ⟨j.1, by omega⟩)
  let cT : DarcyCell N := (i, ⟨j.1 + 1, by omega⟩)
  have hne : cB ≠ cT := by
    intro hEq; have := congrArg (fun c : DarcyCell N => c.2.1) hEq; dsimp [cB, cT] at this; omega
  have hsub : ({cB, cT} : Finset (DarcyCell N)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hBB : darcyDeltaB cB (Sum.inr (i, j)) = 0 := by simp [darcyDeltaB, cB]
    have hBT : darcyDeltaT cB (Sum.inr (i, j)) = 1 := by simp [darcyDeltaT, cB]
    have hTB : darcyDeltaB cT (Sum.inr (i, j)) = 1 := by simp [darcyDeltaB, cT]
    have hTT : darcyDeltaT cT (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaT, cT]
      rw [ite_eq_right (fun h => by omega)]
    simp only [darcyDeltaL, darcyDeltaR, hBB, hBT, hTB, hTT]
    ring
  · intro c _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hB0 : darcyDeltaB c (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaB]; split_ifs with hcond
      · exfalso; apply hnot.2; exact Prod.ext hcond.1.symm (Fin.ext (by dsimp [cT]; omega))
      · rfl
    have hT0 : darcyDeltaT c (Sum.inr (i, j)) = 0 := by
      simp only [darcyDeltaT]; split_ifs with hcond
      · exfalso; apply hnot.1; exact Prod.ext hcond.1.symm (Fin.ext (by dsimp [cB]; omega))
      · rfl
    simp [darcyDeltaL, darcyDeltaR, hB0, hT0]

/-! ### 2. Exact (1, 5, 5, 1) stiff-inclusion witness on any 4 x 4 stiff block -/

/-- One-dimensional discrete profile `(1, 5, 5, 1)` on four consecutive cells starting at `i0`. -/
def darcyP1D (i0 k : ℕ) : ℝ :=
  if k = i0 then 1
  else if k = i0 + 1 then 5
  else if k = i0 + 2 then 5
  else if k = i0 + 3 then 1
  else 0

/-- One-dimensional interior flux weights `(+6/h, 0, -6/h)` on `[i0, i0+2]`. -/
noncomputable def darcyW1D (h : ℝ) (i0 k : ℕ) : ℝ :=
  if k = i0 then 6 / h
  else if k = i0 + 2 then -(6 / h)
  else 0

/-- Pressure witness `u = p p^T` supported on the 4 x 4 block `[i0, i0+3] x [j0, j0+3]`. -/
def darcyPressure (N i0 j0 : ℕ) (c : DarcyCell N) : ℝ :=
  darcyP1D i0 c.1.1 * darcyP1D j0 c.2.1

/-- Interior flux witness `w` supported on the 16 interior edges adjacent to the boundary
of `[i0, i0+3] x [j0, j0+3]`, with 1D weights `(+6/h, 0, -6/h)`. -/
noncomputable def darcyFlux (N : ℕ) (h : ℝ) (i0 j0 : ℕ) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl (i, j) => darcyW1D h i0 i.1 * darcyP1D j0 j.1
  | Sum.inr (i, j) => darcyP1D i0 i.1 * darcyW1D h j0 j.1

private theorem darcy_stencil_1d {N i0 : ℕ} {h : ℝ} (hh : h ≠ 0) (hi : i0 + 4 ≤ N)
    (i : Fin (N - 1)) :
    (h ^ 2 / 6) *
      ((if 0 < i.1 then darcyW1D h i0 (i.1 - 1) else 0) +
       4 * darcyW1D h i0 i.1 +
       (if i.1 + 1 < N - 1 then darcyW1D h i0 (i.1 + 1) else 0)) =
    h * (darcyP1D i0 (i.1 + 1) - darcyP1D i0 i.1) := by
  have hi2 := i.2
  unfold darcyW1D darcyP1D
  split_ifs <;> first | omega | (field_simp [hh]; ring)

theorem darcyFlux_ne_zero {N i0 j0 : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hi : i0 + 4 ≤ N) (hj : j0 + 4 ≤ N) :
    darcyFlux N h i0 j0 ≠ 0 := by
  intro hzero
  have hev := congrFun hzero (Sum.inl (⟨i0, by omega⟩, ⟨j0, by omega⟩))
  simp only [darcyFlux, darcyW1D, darcyP1D, Pi.zero_apply, ↓reduceIte, mul_one] at hev
  exact div_ne_zero (by norm_num) hh hev

/-- Exact finite-element mass identity `M_sigma w = B_fem^T u` on every interior edge. -/
theorem darcy_mass_eq_Bt_u {N i0 j0 : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hi : i0 + 4 ≤ N) (hj : j0 + 4 ≤ N) :
    (darcyMass N h).mulVec (darcyFlux N h i0 j0) =
      (darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0) := by
  ext e
  cases e with
  | inl p =>
    rcases p with ⟨i, j⟩
    rw [darcyMass_mulVec_x, darcyDiv_transpose_mulVec_x]
    have hfac :
        (if h1 : 0 < i.1 then darcyFlux N h i0 j0 (Sum.inl (⟨i.1 - 1, by omega⟩, j)) else 0) +
          4 * darcyFlux N h i0 j0 (Sum.inl (i, j)) +
          (if h2 : i.1 + 1 < N - 1 then darcyFlux N h i0 j0 (Sum.inl (⟨i.1 + 1, h2⟩, j)) else 0) =
        ((if 0 < i.1 then darcyW1D h i0 (i.1 - 1) else 0) +
          4 * darcyW1D h i0 i.1 +
          (if i.1 + 1 < N - 1 then darcyW1D h i0 (i.1 + 1) else 0)) * darcyP1D j0 j.1 := by
      simp only [darcyFlux]
      split_ifs <;> ring
    rw [hfac, ← mul_assoc, darcy_stencil_1d hh hi i]
    simp only [darcyPressure]
    ring
  | inr p =>
    rcases p with ⟨i, j⟩
    rw [darcyMass_mulVec_y, darcyDiv_transpose_mulVec_y]
    have hfac :
        (if h1 : 0 < j.1 then darcyFlux N h i0 j0 (Sum.inr (i, ⟨j.1 - 1, by omega⟩)) else 0) +
          4 * darcyFlux N h i0 j0 (Sum.inr (i, j)) +
          (if h2 : j.1 + 1 < N - 1 then darcyFlux N h i0 j0 (Sum.inr (i, ⟨j.1 + 1, h2⟩)) else 0) =
        ((if 0 < j.1 then darcyW1D h j0 (j.1 - 1) else 0) +
          4 * darcyW1D h j0 j.1 +
          (if j.1 + 1 < N - 1 then darcyW1D h j0 (j.1 + 1) else 0)) * darcyP1D i0 i.1 := by
      simp only [darcyFlux]
      split_ifs <;> ring
    rw [hfac, ← mul_assoc, darcy_stencil_1d hh hj j]
    simp only [darcyPressure]
    ring

/-- If a flux vector vanishes on all four edges of every cell where `eta c ≠ J`,
then `A_fem w = J • (M_sigma w)`. -/
theorem darcyStiff_eq_smul_mass_of_support {N : ℕ} {h J : ℝ} {eta : DarcyCell N → ℝ}
    {w : DarcyFlux N → ℝ}
    (hsupp : ∀ c : DarcyCell N, eta c ≠ J →
      darcyCellLeft w c = 0 ∧ darcyCellRight w c = 0 ∧
      darcyCellBot w c = 0 ∧ darcyCellTop w c = 0) :
    (darcyStiff N h eta).mulVec w = J • (darcyMass N h).mulVec w := by
  unfold darcyMass
  rw [darcyStiff_mulVec, darcyStiff_mulVec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : eta c = J
  · rw [hc, one_smul]
  · obtain ⟨hL, hR, hB, hT⟩ := hsupp c hc
    have hzero : (darcyCellMass N h c).mulVec w = 0 := by
      ext e
      rw [darcyCellMass_mulVec, hL, hR, hB, hT]
      simp
    rw [hzero, smul_zero, smul_zero, smul_zero]

/-- Exact finite-element generalized eigenvalue identity `A_fem w = J • (M_sigma w)`
whenever `eta = J` on the 4 x 4 block `[i0, i0+3] x [j0, j0+3]`. -/
theorem darcy_stiff_eq_J_mass {N i0 j0 : ℕ} {h J : ℝ} {eta : DarcyCell N → ℝ}
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + 4 → j0 ≤ c.2.1 → c.2.1 < j0 + 4 → eta c = J) :
    (darcyStiff N h eta).mulVec (darcyFlux N h i0 j0) =
      J • (darcyMass N h).mulVec (darcyFlux N h i0 j0) := by
  apply darcyStiff_eq_smul_mass_of_support
  intro c hne
  have hout : ¬ (i0 ≤ c.1.1 ∧ c.1.1 < i0 + 4 ∧ j0 ≤ c.2.1 ∧ c.2.1 < j0 + 4) := by
    rintro ⟨h1, h2, h3, h4⟩; exact hne (heta c h1 h2 h3 h4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold darcyCellLeft
    split_ifs with hpos
    · dsimp only [darcyFlux, darcyW1D, darcyP1D]
      split_ifs <;> first | (exfalso; apply hout; omega) | ring
    · rfl
  · unfold darcyCellRight
    split_ifs with hlt
    · dsimp only [darcyFlux, darcyW1D, darcyP1D]
      split_ifs <;> first | (exfalso; apply hout; omega) | ring
    · rfl
  · unfold darcyCellBot
    split_ifs with hpos
    · dsimp only [darcyFlux, darcyW1D, darcyP1D]
      split_ifs <;> first | (exfalso; apply hout; omega) | ring
    · rfl
  · unfold darcyCellTop
    split_ifs with hlt
    · dsimp only [darcyFlux, darcyW1D, darcyP1D]
      split_ifs <;> first | (exfalso; apply hout; omega) | ring
    · rfl

/-! ### 3. Discrete L2-orthonormalized Hilbert-space operators A_h, B_h via M_sigma^{-1/2} -/

/-- Continuous linear map on `EuclideanSpace` induced by a finite real matrix. -/
noncomputable def matCLM {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (M.mulVec (WithLp.ofLp x))
      map_add' := fun x y => by ext i; exact congrFun (Matrix.mulVec_add M _ _) i
      map_smul' := fun c x => by ext i; exact congrFun (Matrix.mulVec_smul M c _) i }

theorem matCLM_inner {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    inner ℝ (matCLM M x) y = dotProduct (WithLp.ofLp y) (M.mulVec (WithLp.ofLp x)) := by
  simp only [matCLM, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rfl

theorem matCLM_adjoint {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) : (matCLM M).adjoint = matCLM M.transpose := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (matCLM M x) y, matCLM_inner,
    matCLM_inner, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact dotProduct_comm _ _

theorem matCLM_isSymmetric {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hsym : M.transpose = M) : (matCLM M).IsSymmetric := by
  intro x y
  change inner ℝ (matCLM M x) y = inner ℝ x (matCLM M y)
  rw [matCLM_inner, real_inner_comm (matCLM M y) x, matCLM_inner,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  exact dotProduct_comm _ _

theorem matCLM_isPositive {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hsym : M.transpose = M) (hpos : ∀ v, 0 ≤ dotProduct v (M.mulVec v)) :
    (matCLM M).IsPositive := by
  refine ⟨matCLM_isSymmetric hsym, fun x => ?_⟩
  change 0 ≤ inner ℝ (matCLM M x) x
  rw [matCLM_inner]
  exact hpos (WithLp.ofLp x)

/-- Spectral square root `M^{1/2}` of a positive symmetric operator on a finite-dimensional real Hilbert space. -/
noncomputable def posSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (M : H →L[ℝ] H) (hM : M.IsPositive) : H →L[ℝ] H :=
  diagonalMap (hM.isSymmetric.eigenvectorBasis rfl)
    (fun i => Real.sqrt (hM.isSymmetric.eigenvalues rfl i))

/-- Spectral inverse square root `M^{-1/2}` of a positive symmetric operator on a finite-dimensional real Hilbert space. -/
noncomputable def posInvSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (M : H →L[ℝ] H) (hM : M.IsPositive) : H →L[ℝ] H :=
  diagonalMap (hM.isSymmetric.eigenvectorBasis rfl)
    (fun i => (Real.sqrt (hM.isSymmetric.eigenvalues rfl i))⁻¹)

private theorem diagonalMap_isSymmetric {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (e : OrthonormalBasis ι ℝ H) (f : ι → ℝ) :
    (diagonalMap e f).IsSymmetric := by
  intro x y
  change inner ℝ (diagonalMap e f x) y = inner ℝ x (diagonalMap e f y)
  rw [diagonal_map_form, real_inner_comm (diagonalMap e f y) x, diagonal_map_form]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pos_eigenvalues_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} (hM : M.IsPositive)
    (hstrict : ∀ x ≠ 0, 0 < inner ℝ (M x) x) (i : Fin (Module.finrank ℝ H)) :
    0 < hM.isSymmetric.eigenvalues rfl i := by
  let e := hM.isSymmetric.eigenvectorBasis rfl
  have he1 : ‖e i‖ = 1 := e.orthonormal.1 i
  have hne : e i ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; norm_num at he1
  have hpos := hstrict (e i) hne
  have heig : M (e i) = hM.isSymmetric.eigenvalues rfl i • e i :=
    hM.isSymmetric.apply_eigenvectorBasis rfl i
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, he1, one_pow, mul_one] at hpos
  exact hpos

theorem posSqrt_isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (M : H →L[ℝ] H) (hM : M.IsPositive) :
    (posSqrt M hM).IsSymmetric :=
  diagonalMap_isSymmetric _ _

theorem posInvSqrt_isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (M : H →L[ℝ] H) (hM : M.IsPositive) :
    (posInvSqrt M hM).IsSymmetric :=
  diagonalMap_isSymmetric _ _

theorem posSqrt_comp_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (M : H →L[ℝ] H) (hM : M.IsPositive) :
    (posSqrt M hM).comp (posSqrt M hM) = M := by
  let e := hM.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.ext
  intro x
  apply e.repr.injective
  ext i
  rw [comp_apply, posSqrt, diagonal_map_repr, diagonal_map_repr, ← mul_assoc,
    Real.mul_self_sqrt (finite_cap_eigen_bounds M hM i).1]
  exact (hM.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i).symm

theorem posInvSqrt_comp_posSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} (hM : M.IsPositive)
    (hstrict : ∀ x ≠ 0, 0 < inner ℝ (M x) x) :
    (posInvSqrt M hM).comp (posSqrt M hM) = ContinuousLinearMap.id ℝ H := by
  let e := hM.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.ext
  intro x
  apply e.repr.injective
  ext i
  have hpos := Real.sqrt_pos.mpr (pos_eigenvalues_pos hM hstrict i)
  rw [comp_apply, posInvSqrt, posSqrt, diagonal_map_repr, diagonal_map_repr,
    ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, id_apply]

theorem posSqrt_comp_posInvSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} (hM : M.IsPositive)
    (hstrict : ∀ x ≠ 0, 0 < inner ℝ (M x) x) :
    (posSqrt M hM).comp (posInvSqrt M hM) = ContinuousLinearMap.id ℝ H := by
  let e := hM.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.ext
  intro x
  apply e.repr.injective
  ext i
  have hpos := Real.sqrt_pos.mpr (pos_eigenvalues_pos hM hstrict i)
  rw [comp_apply, posSqrt, posInvSqrt, diagonal_map_repr, diagonal_map_repr,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, id_apply]

noncomputable def darcyMassCLM (N : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (DarcyFlux N) →L[ℝ] EuclideanSpace ℝ (DarcyFlux N) :=
  matCLM (darcyMass N h)

noncomputable def darcyStiffCLM (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) :
    EuclideanSpace ℝ (DarcyFlux N) →L[ℝ] EuclideanSpace ℝ (DarcyFlux N) :=
  matCLM (darcyStiff N h eta)

noncomputable def darcyDivCLM (N : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (DarcyFlux N) →L[ℝ] EuclideanSpace ℝ (DarcyCell N) :=
  matCLM (darcyDiv N h)

theorem darcyMassCLM_isPositive (N : ℕ) (h : ℝ) : (darcyMassCLM N h).IsPositive :=
  matCLM_isPositive (darcyStiff_transpose N h _) (darcyStiff_quad_nonneg N h (fun _ => zero_le_one))

theorem darcyMassCLM_strict_pos (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ∀ x : EuclideanSpace ℝ (DarcyFlux N), x ≠ 0 → 0 < inner ℝ (darcyMassCLM N h x) x := by
  intro x hx
  rw [darcyMassCLM, matCLM_inner]
  have hof : WithLp.ofLp x ≠ 0 := by
    intro h0; apply hx; ext e; exact congrFun h0 e
  exact darcyMass_quad_pos N hh hof

/-- Discrete L2-orthonormalized leading Darcy operator `A_h = M_sigma^{-1/2} A_fem M_sigma^{-1/2}`. -/
noncomputable def darcyAh (N : ℕ) (h : ℝ) (eta : DarcyCell N → ℝ) :
    EuclideanSpace ℝ (DarcyFlux N) →L[ℝ] EuclideanSpace ℝ (DarcyFlux N) :=
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  Sinv.comp ((darcyStiffCLM N h eta).comp Sinv)

/-- Discrete L2-orthonormalized divergence operator `B_h = h^{-1} B_fem M_sigma^{-1/2}`. -/
noncomputable def darcyBh (N : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (DarcyFlux N) →L[ℝ] EuclideanSpace ℝ (DarcyCell N) :=
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  h⁻¹ • ((darcyDivCLM N h).comp Sinv)

theorem darcyAh_isPositive (N : ℕ) (h : ℝ) {eta : DarcyCell N → ℝ} (heta : ∀ c, 0 ≤ eta c) :
    (darcyAh N h eta).IsPositive := by
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hSsym : ∀ a b, inner ℝ (Sinv a) b = inner ℝ a (Sinv b) :=
    posInvSqrt_isSymmetric _ _
  have hApos : (darcyStiffCLM N h eta).IsPositive :=
    matCLM_isPositive (darcyStiff_transpose N h eta) (darcyStiff_quad_nonneg N h heta)
  have hAsym : ∀ a b, inner ℝ (darcyStiffCLM N h eta a) b = inner ℝ a (darcyStiffCLM N h eta b) :=
    hApos.isSymmetric
  refine ⟨?_, ?_⟩
  · intro x y
    change inner ℝ (Sinv (darcyStiffCLM N h eta (Sinv x))) y =
      inner ℝ x (Sinv (darcyStiffCLM N h eta (Sinv y)))
    rw [hSsym, hAsym, ← hSsym]
  · intro x
    change 0 ≤ inner ℝ (Sinv (darcyStiffCLM N h eta (Sinv x))) x
    rw [hSsym]
    exact hApos.inner_nonneg_left (Sinv x)

/-! ### 4. General Hilbert-space eigenvector obstruction for Theorem 4.7 (nu_t = 0) -/

/-- Any eigenvector `A z = J • z` with `t < J` is annihilated by the orthogonal projection
onto every closed `A`-invariant subspace `F` satisfying `⟪A x, x⟫ <= t ‖x‖^2`. -/
theorem eigenvector_kills_low_projection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hAsym : A.IsSymmetric)
    (F : Submodule ℝ H) [F.HasOrthogonalProjection]
    (hFinv : ∀ x ∈ F, A x ∈ F)
    {t J : ℝ} (hFlow : ∀ x ∈ F, inner ℝ (A x) x ≤ t * ‖x‖ ^ 2)
    (htJ : t < J) {z : H} (hz : A z = J • z) :
    F.starProjection z = 0 := by
  let PF := F.starProjection
  have hcomm : PF (A z) = A (PF z) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hFinv _ (F.orthogonalProjectionOnto z).property
    · intro y hy
      rw [← map_sub]
      exact (hAsym _ _).trans (F.starProjection_inner_eq_zero z (A y) (hFinv y hy))
  set y : H := PF z
  have hyF : y ∈ F := (F.orthogonalProjectionOnto z).property
  have hAy : A y = J • y := by
    calc A y = PF (A z) := hcomm.symm
      _ = PF (J • z) := by rw [hz]
      _ = J • y := map_smul PF J z
  have hlow := hFlow y hyF
  rw [hAy, real_inner_smul_left, real_inner_self_eq_norm_sq] at hlow
  have hsq : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- A single nonzero eigenvector `z ∈ B.kerᗮ` of `A` with eigenvalue `J > t` forces `ν = 0`
for every admissible lower bound `ν` in Theorem 4.7 (`negative_threshold_exclusion`). -/
theorem eigenvector_in_range_forces_nu_zero {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hAsym : A.IsSymmetric)
    (F : Submodule ℝ H) [F.HasOrthogonalProjection]
    (hFinv : ∀ x ∈ F, A x ∈ F)
    {t J ν : ℝ} (hFlow : ∀ x ∈ F, inner ℝ (A x) x ≤ t * ‖x‖ ^ 2)
    (htJ : t < J) (hν0 : 0 ≤ ν)
    {z : H} (hz0 : z ≠ 0) (hzP : z ∈ B.kerᗮ) (hAz : A z = J • z)
    (hnu : ∀ x ∈ B.kerᗮ, ν * ‖x‖ ≤ ‖F.starProjection x‖) :
    ν = 0 := by
  have hproj : F.starProjection z = 0 :=
    eigenvector_kills_low_projection A hAsym F hFinv hFlow htJ hAz
  have hle := hnu z hzP
  rw [hproj, norm_zero] at hle
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  nlinarith

/-! ### 5. End-to-end Darcy stiff-inclusion obstruction for A_h, B_h -/

private theorem adjoint_eq_self_of_isSymmetric {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (hT : T.IsSymmetric) : T.adjoint = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (hT x y).symm

private theorem darcyBh_adjoint_eq (N : ℕ) (h : ℝ) :
    (darcyBh N h).adjoint =
      h⁻¹ • ((posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)).comp
        (darcyDivCLM N h).adjoint) := by
  have hSinvAdj := adjoint_eq_self_of_isSymmetric
    (posInvSqrt_isSymmetric (darcyMassCLM N h) (darcyMassCLM_isPositive N h))
  unfold darcyBh
  rw [map_smul, ContinuousLinearMap.adjoint_comp, hSinvAdj]

/-- The discrete L2-orthonormalized vector `z = B_h^* u = h^{-1} M_sigma^{1/2} w` lies in
`P \ {0}` and satisfies the exact eigenvalue equation `A_h z = J • z`. -/
theorem darcy_orthonormalized_eigen {N i0 j0 : ℕ} {h J : ℝ} {eta : DarcyCell N → ℝ}
    (hh : h ≠ 0) (hi : i0 + 4 ≤ N) (hj : j0 + 4 ≤ N)
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + 4 → j0 ≤ c.2.1 → c.2.1 < j0 + 4 → eta c = J) :
    let uVec : EuclideanSpace ℝ (DarcyCell N) := WithLp.toLp 2 (darcyPressure N i0 j0)
    let wVec : EuclideanSpace ℝ (DarcyFlux N) := WithLp.toLp 2 (darcyFlux N h i0 j0)
    let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
    let z := (darcyBh N h).adjoint uVec
    z = h⁻¹ • S wVec ∧ z ≠ 0 ∧ z ∈ (darcyBh N h).kerᗮ ∧ darcyAh N h eta z = J • z := by
  intro uVec wVec S z
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hstrict := darcyMassCLM_strict_pos N hh
  have hSS : S.comp S = darcyMassCLM N h := posSqrt_comp_self _ _
  have hSinvS : Sinv.comp S = ContinuousLinearMap.id ℝ _ := posInvSqrt_comp_posSqrt _ hstrict
  have hSS_app : ∀ v, darcyMassCLM N h v = S (S v) := fun v =>
    congrArg (fun f : _ →L[ℝ] _ => f v) hSS.symm
  have hSinvS_app : ∀ v, Sinv (S v) = v := fun v =>
    congrArg (fun f : _ →L[ℝ] _ => f v) hSinvS
  have hMw : darcyMassCLM N h wVec = (darcyDivCLM N h).adjoint uVec := by
    rw [darcyDivCLM, matCLM_adjoint, darcyMassCLM]
    ext e
    exact congrFun (darcy_mass_eq_Bt_u hh hi hj) e
  have hAw : darcyStiffCLM N h eta wVec = J • darcyMassCLM N h wVec := by
    ext e
    exact congrFun (darcy_stiff_eq_J_mass heta) e
  have hz_eq : z = h⁻¹ • S wVec := by
    dsimp [z]
    rw [darcyBh_adjoint_eq, smul_apply, comp_apply, ← hMw, hSS_app]
    exact congrArg (h⁻¹ • ·) (hSinvS_app (S wVec))
  have hz_ne : z ≠ 0 := by
    rw [hz_eq]
    intro h0
    have hSw : S wVec = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hh)
    have hw0 : wVec = 0 := by
      have := hSinvS_app wVec
      rw [hSw, map_zero] at this
      exact this.symm
    apply darcyFlux_ne_zero hh hi hj
    ext e
    exact congrFun (congrArg WithLp.ofLp hw0) e
  have hzP : z ∈ (darcyBh N h).kerᗮ := by
    intro x hx
    change inner ℝ x ((darcyBh N h).adjoint uVec) = 0
    have hBx : darcyBh N h x = 0 := hx
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, hBx, inner_zero_right]
  have hAz : darcyAh N h eta z = J • z := by
    rw [hz_eq]
    change Sinv (darcyStiffCLM N h eta (Sinv (h⁻¹ • S wVec))) = J • (h⁻¹ • S wVec)
    rw [map_smul, hSinvS_app wVec, map_smul, hAw, map_smul, map_smul, hSS_app wVec,
      hSinvS_app (S wVec), smul_comm]
  exact ⟨hz_eq, hz_ne, hzP, hAz⟩

/-- For any mesh with a 4 x 4 stiff block `eta = J` and any cutoff `t < J`, the canonical
low spectral projection `G_t` of `A_h` annihilates `z = B_h^* u`, forcing `ν = 0` and
reducing Theorem 4.7's negative bound `d_-(t, ν)` to the classical Rusten-Winther bound `d_-`. -/
theorem darcy_stiff_obstruction_lowCutoff {N i0 j0 : ℕ} {h J t M b ν : ℝ}
    {eta : DarcyCell N → ℝ}
    (hh : h ≠ 0) (hi : i0 + 4 ≤ N) (hj : j0 + 4 ≤ N)
    (heta_nonneg : ∀ c, 0 ≤ eta c)
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + 4 → j0 ≤ c.2.1 → c.2.1 < j0 + 4 → eta c = J)
    (hupper : ∀ x, inner ℝ (darcyAh N h eta x) x ≤ M * ‖x‖ ^ 2)
    (hb : 0 < b) (ht0 : 0 ≤ t) (htJ : t < J) (htM : t < M) (hν0 : 0 ≤ ν)
    (hnu : ∀ x ∈ (darcyBh N h).kerᗮ,
      ν * ‖x‖ ≤ ‖have : CompleteSpace (lowCutoffSpace (darcyAh N h eta) M t) :=
        (lowCutoff_spec (darcyAh N h eta) (darcyAh_isPositive N h heta_nonneg) hupper htM).1
        (lowCutoffSpace (darcyAh N h eta) M t).starProjection x‖) :
    ν = 0 ∧ negThresholdEdge b t M ν = 2 * b ^ 2 / (Real.sqrt (M ^ 2 + 4 * b ^ 2) + M) := by
  have hApos := darcyAh_isPositive N h heta_nonneg
  have hlow := lowCutoff_spec (darcyAh N h eta) hApos hupper htM
  have : CompleteSpace (lowCutoffSpace (darcyAh N h eta) M t) := hlow.1
  obtain ⟨_, hz0, hzP, hAz⟩ := darcy_orthonormalized_eigen hh hi hj heta
  have hν_eq : ν = 0 :=
    eigenvector_in_range_forces_nu_zero (darcyAh N h eta) (darcyBh N h) hApos.isSymmetric
      (lowCutoffSpace (darcyAh N h eta) M t) hlow.2.2 hlow.2.1 htJ hν0 hz0 hzP hAz hnu
  refine ⟨hν_eq, ?_⟩
  rw [hν_eq]
  exact negThresholdEdge_at_zero hb ht0 htM.le

/-! ### 6. Section 6 three-zone midpoint resistance and N = 8, 12, 16 instantiations -/

/-- Exact Section 6 three-zone resistance evaluated at each cell midpoint `((i+1/2)/N, (j+1/2)/N)`. -/
noncomputable def darcyEta (N : ℕ) (ε J : ℝ) (c : DarcyCell N) : ℝ :=
  let xc : ℝ := ((c.1.1 : ℝ) + 1 / 2) / (N : ℝ)
  let yc : ℝ := ((c.2.1 : ℝ) + 1 / 2) / (N : ℝ)
  if (1 / 4 ≤ xc ∧ xc ≤ 1 / 2) ∧ (1 / 4 ≤ yc ∧ yc ≤ 1 / 2) then ε
  else if (5 / 8 ≤ xc ∧ xc ≤ 7 / 8) ∧ (5 / 8 ≤ yc ∧ yc ≤ 7 / 8) then J
  else 1

theorem darcyEta_nonneg {N : ℕ} {ε J : ℝ} (hε : 0 ≤ ε) (hJ : 0 ≤ J) (c : DarcyCell N) :
    0 ≤ darcyEta N ε J c := by
  unfold darcyEta
  dsimp only
  split_ifs <;> linarith

theorem darcyEta_N12_stiff (ε J : ℝ) (c : DarcyCell 12)
    (h1 : 7 ≤ c.1.1) (h2 : c.1.1 < 11) (h3 : 7 ≤ c.2.1) (h4 : c.2.1 < 11) :
    darcyEta 12 ε J c = J := by
  have hx1 : (7 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 10 := by exact_mod_cast (show c.1.1 ≤ 10 by omega)
  have hy1 : (7 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 10 := by exact_mod_cast (show c.2.1 ≤ 10 by omega)
  unfold darcyEta
  dsimp only
  split_ifs with h0 hst
  · exfalso; norm_num at h0; linarith
  · rfl
  · exfalso; apply hst; constructor <;> constructor <;> norm_num <;> linarith

theorem darcyEta_N16_stiff (ε J : ℝ) (c : DarcyCell 16)
    (h1 : 10 ≤ c.1.1) (h2 : c.1.1 < 14) (h3 : 10 ≤ c.2.1) (h4 : c.2.1 < 14) :
    darcyEta 16 ε J c = J := by
  have hx1 : (10 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 13 := by exact_mod_cast (show c.1.1 ≤ 13 by omega)
  have hy1 : (10 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 13 := by exact_mod_cast (show c.2.1 ≤ 13 by omega)
  unfold darcyEta
  dsimp only
  split_ifs with h0 hst
  · exfalso; norm_num at h0; linarith
  · rfl
  · exfalso; apply hst; constructor <;> constructor <;> norm_num <;> linarith

/-- Section 6 concrete N = 12 stiff-inclusion obstruction (Table 4): for every `ε ≥ 0`, `J ≥ 0`,
and cutoff `t < J` (in particular `t = 1.05` for `J ≥ 100`), `ν_t = 0` identically. -/
theorem darcy_N12_stiff_obstruction {ε J t M b ν : ℝ}
    (hε : 0 ≤ ε) (hJ : 0 ≤ J)
    (hupper : ∀ x, inner ℝ (darcyAh 12 (1 / 12) (darcyEta 12 ε J) x) x ≤ M * ‖x‖ ^ 2)
    (hb : 0 < b) (ht0 : 0 ≤ t) (htJ : t < J) (htM : t < M) (hν0 : 0 ≤ ν)
    (hnu : ∀ x ∈ (darcyBh 12 (1 / 12)).kerᗮ,
      ν * ‖x‖ ≤ ‖have : CompleteSpace (lowCutoffSpace (darcyAh 12 (1 / 12) (darcyEta 12 ε J)) M t) :=
        (lowCutoff_spec (darcyAh 12 (1 / 12) (darcyEta 12 ε J))
          (darcyAh_isPositive 12 (1 / 12) (darcyEta_nonneg hε hJ)) hupper htM).1
        (lowCutoffSpace (darcyAh 12 (1 / 12) (darcyEta 12 ε J)) M t).starProjection x‖) :
    ν = 0 ∧ negThresholdEdge b t M ν = 2 * b ^ 2 / (Real.sqrt (M ^ 2 + 4 * b ^ 2) + M) :=
  darcy_stiff_obstruction_lowCutoff (i0 := 7) (j0 := 7) (by norm_num) (by omega) (by omega)
    (darcyEta_nonneg hε hJ) (darcyEta_N12_stiff ε J) hupper hb ht0 htJ htM hν0 hnu

/-- Section 6 concrete N = 16 stiff-inclusion obstruction: `ν_t = 0` for every cutoff `t < J`. -/
theorem darcy_N16_stiff_obstruction {ε J t M b ν : ℝ}
    (hε : 0 ≤ ε) (hJ : 0 ≤ J)
    (hupper : ∀ x, inner ℝ (darcyAh 16 (1 / 16) (darcyEta 16 ε J) x) x ≤ M * ‖x‖ ^ 2)
    (hb : 0 < b) (ht0 : 0 ≤ t) (htJ : t < J) (htM : t < M) (hν0 : 0 ≤ ν)
    (hnu : ∀ x ∈ (darcyBh 16 (1 / 16)).kerᗮ,
      ν * ‖x‖ ≤ ‖have : CompleteSpace (lowCutoffSpace (darcyAh 16 (1 / 16) (darcyEta 16 ε J)) M t) :=
        (lowCutoff_spec (darcyAh 16 (1 / 16) (darcyEta 16 ε J))
          (darcyAh_isPositive 16 (1 / 16) (darcyEta_nonneg hε hJ)) hupper htM).1
        (lowCutoffSpace (darcyAh 16 (1 / 16) (darcyEta 16 ε J)) M t).starProjection x‖) :
    ν = 0 ∧ negThresholdEdge b t M ν = 2 * b ^ 2 / (Real.sqrt (M ^ 2 + 4 * b ^ 2) + M) :=
  darcy_stiff_obstruction_lowCutoff (i0 := 10) (j0 := 10) (by norm_num) (by omega) (by omega)
    (darcyEta_nonneg hε hJ) (darcyEta_N16_stiff ε J) hupper hb ht0 htJ htM hν0 hnu

/-! ### 7. Exact multiplier kernel (constant pressure) and singular circulation loops in S -/

/-- Under homogeneous normal flux `sigma . n = 0`, constant pressure lies in `N(B_h^*)`. -/
theorem darcy_const_pressure_in_ker_Bt {N : ℕ} (hN : 0 < N) (h : ℝ) :
    let uConst : EuclideanSpace ℝ (DarcyCell N) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    uConst ≠ 0 ∧ (darcyBh N h).adjoint uConst = 0 := by
  intro uConst
  constructor
  · intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) (⟨0, hN⟩, ⟨0, hN⟩)
    norm_num [uConst] at h1
  · have hBt0 : (darcyDivCLM N h).adjoint uConst = 0 := by
      rw [darcyDivCLM, matCLM_adjoint]
      ext e
      cases e with
      | inl p =>
        rcases p with ⟨i, j⟩
        simpa [uConst, matCLM] using darcyDiv_transpose_mulVec_x N h (fun _ => (1 : ℝ)) i j
      | inr p =>
        rcases p with ⟨i, j⟩
        simpa [uConst, matCLM] using darcyDiv_transpose_mulVec_y N h (fun _ => (1 : ℝ)) i j
    rw [darcyBh_adjoint_eq, smul_apply, comp_apply, hBt0, map_zero, smul_zero]

/-- Elementary discrete divergence-free circulation loop around interior vertex `(i0 + 1, j0 + 1)`
supported strictly inside the 2 x 2 cell patch `[i0, i0+1] x [j0, j0+1]`. -/
def darcyLoop (N i0 j0 : ℕ) (e : DarcyFlux N) : ℝ :=
  match e with
  | Sum.inl (i, j) =>
    if i.1 = i0 ∧ j.1 = j0 then 1
    else if i.1 = i0 ∧ j.1 = j0 + 1 then -1
    else 0
  | Sum.inr (i, j) =>
    if i.1 = i0 ∧ j.1 = j0 then -1
    else if i.1 = i0 + 1 ∧ j.1 = j0 then 1
    else 0

theorem darcyLoop_div_zero {N i0 j0 : ℕ} (h : ℝ) (hi : i0 + 2 ≤ N) (hj : j0 + 2 ≤ N) :
    (darcyDiv N h).mulVec (darcyLoop N i0 j0) = 0 := by
  ext c
  rw [darcyDiv_mulVec, Pi.zero_apply]
  have hc1 := c.1.2
  have hc2 := c.2.2
  have hL : darcyCellLeft (darcyLoop N i0 j0) c =
      if c.1.1 = i0 + 1 ∧ c.2.1 = j0 then 1
      else if c.1.1 = i0 + 1 ∧ c.2.1 = j0 + 1 then -1
      else 0 := by
    unfold darcyCellLeft
    by_cases hpos : 0 < c.1.1
    · rw [dite_eq_left hpos]; dsimp only [darcyLoop]; split_ifs <;> first | omega | rfl
    · rw [dite_eq_right hpos]; split_ifs <;> first | omega | rfl
  have hR : darcyCellRight (darcyLoop N i0 j0) c =
      if c.1.1 = i0 ∧ c.2.1 = j0 then 1
      else if c.1.1 = i0 ∧ c.2.1 = j0 + 1 then -1
      else 0 := by
    unfold darcyCellRight
    by_cases hlt : c.1.1 < N - 1
    · rw [dite_eq_left hlt]; rfl
    · rw [dite_eq_right hlt]; split_ifs <;> first | omega | rfl
  have hB : darcyCellBot (darcyLoop N i0 j0) c =
      if c.1.1 = i0 ∧ c.2.1 = j0 + 1 then -1
      else if c.1.1 = i0 + 1 ∧ c.2.1 = j0 + 1 then 1
      else 0 := by
    unfold darcyCellBot
    by_cases hpos : 0 < c.2.1
    · rw [dite_eq_left hpos]; dsimp only [darcyLoop]; split_ifs <;> first | omega | rfl
    · rw [dite_eq_right hpos]; split_ifs <;> first | omega | rfl
  have hT : darcyCellTop (darcyLoop N i0 j0) c =
      if c.1.1 = i0 ∧ c.2.1 = j0 then -1
      else if c.1.1 = i0 + 1 ∧ c.2.1 = j0 then 1
      else 0 := by
    unfold darcyCellTop
    by_cases hlt : c.2.1 < N - 1
    · rw [dite_eq_left hlt]; rfl
    · rw [dite_eq_right hlt]; split_ifs <;> first | omega | rfl
  rw [hL, hR, hB, hT]
  split_ifs <;> first | omega | ring

theorem darcyLoop_stiff_zero {N i0 j0 : ℕ} {h : ℝ} {eta : DarcyCell N → ℝ}
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + 2 → j0 ≤ c.2.1 → c.2.1 < j0 + 2 → eta c = 0) :
    (darcyStiff N h eta).mulVec (darcyLoop N i0 j0) = 0 := by
  have heq := darcyStiff_eq_smul_mass_of_support (h := h) (J := 0) (eta := eta) (w := darcyLoop N i0 j0) ?_
  · simpa using heq
  · intro c hne
    have hout : ¬ (i0 ≤ c.1.1 ∧ c.1.1 < i0 + 2 ∧ j0 ≤ c.2.1 ∧ c.2.1 < j0 + 2) := by
      rintro ⟨h1, h2, h3, h4⟩; exact hne (heta c h1 h2 h3 h4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold darcyCellLeft
      split_ifs with hpos
      · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
      · rfl
    · unfold darcyCellRight
      split_ifs with hlt
      · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
      · rfl
    · unfold darcyCellBot
      split_ifs with hpos
      · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
      · rfl
    · unfold darcyCellTop
      split_ifs with hlt
      · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
      · rfl

/-- On any `k x k` zero-resistance block `[i0, i0+k-1] x [j0, j0+k-1]`, the `(k - 1)^2`
interior circulation loops are linearly independent and map into the common primal kernel
`S = N(A_h) ∩ N(B_h)`. -/
theorem darcy_common_kernel_loops {N i0 j0 k : ℕ} {h : ℝ} {eta : DarcyCell N → ℝ}
    (hh : h ≠ 0) (hi : i0 + k ≤ N) (hj : j0 + k ≤ N)
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + k → j0 ≤ c.2.1 → c.2.1 < j0 + k → eta c = 0) :
    let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
    let loops : Fin (k - 1) × Fin (k - 1) → EuclideanSpace ℝ (DarcyFlux N) :=
      fun p => S (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)))
    LinearIndependent ℝ loops ∧
      ∀ p, darcyAh N h eta (loops p) = 0 ∧ darcyBh N h (loops p) = 0 := by
  intro S loops
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hstrict := darcyMassCLM_strict_pos N hh
  have hSinvS : Sinv.comp S = ContinuousLinearMap.id ℝ _ := posInvSqrt_comp_posSqrt _ hstrict
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ p : Fin (k - 1) × Fin (k - 1),
        g p • darcyLoop N (i0 + p.1.1) (j0 + p.2.1) = 0 := by
      have hS0 := congrArg Sinv hg
      rw [map_zero, map_sum] at hS0
      have hsimp : ∑ p : Fin (k - 1) × Fin (k - 1), Sinv (g p • loops p) =
          ∑ p : Fin (k - 1) × Fin (k - 1),
            g p • WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [map_smul]
        congr 1
        have := congrArg (fun f : _ →L[ℝ] _ => f (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)))) hSinvS
        simpa [loops] using this
      rw [hsimp] at hS0
      ext e
      have hev := congrFun (congrArg WithLp.ofLp hS0) e
      simpa using hev
    have hrec : ∀ b : ℕ, (hb : b < k - 1) → ∀ a : Fin (k - 1), g (a, ⟨b, hb⟩) = 0 := by
      intro b
      induction b with
      | zero =>
        intro hb a
        have ha := a.2
        have hev := congrFun hg0 (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0, by omega⟩))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
        rw [Finset.sum_eq_single (a, ⟨0, hb⟩)] at hev
        · simp [darcyLoop] at hev
          exact hev
        · intro p _ hne
          dsimp only [darcyLoop]
          split_ifs with h1 h2
          · exfalso; apply hne
            exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          · omega
          · ring
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      | succ b ih =>
        intro hb a
        have ha := a.2
        have hb0 : b < k - 1 := by omega
        have hev := congrFun hg0 (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + (b + 1), by omega⟩))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
        let p0 : Fin (k - 1) × Fin (k - 1) := (a, ⟨b, hb0⟩)
        let p1 : Fin (k - 1) × Fin (k - 1) := (a, ⟨b + 1, hb⟩)
        have hpne : p0 ≠ p1 := by
          intro hEq; have := congrArg (fun p : Fin (k - 1) × Fin (k - 1) => p.2.1) hEq
          dsimp [p0, p1] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset _))] at hev
        · rw [Finset.sum_pair hpne] at hev
          have h0val : darcyLoop N (i0 + p0.1.1) (j0 + p0.2.1)
              (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + (b + 1), by omega⟩)) = -1 := by
            dsimp only [darcyLoop, p0]
            split_ifs <;> first | omega | rfl
          have h1val : darcyLoop N (i0 + p1.1.1) (j0 + p1.2.1)
              (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + (b + 1), by omega⟩)) = 1 := by
            simp [darcyLoop, p1]
          rw [h0val, h1val, ih hb0 a] at hev
          linarith
        · intro p _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only [darcyLoop]
          split_ifs with h1 h2
          · exfalso; apply hnot.2
            exact Prod.ext (Fin.ext (by dsimp [p1]; omega)) (Fin.ext (by dsimp [p1]; omega))
          · exfalso; apply hnot.1
            exact Prod.ext (Fin.ext (by dsimp [p0]; omega)) (Fin.ext (by dsimp [p0]; omega))
          · ring
    intro p
    exact hrec p.2.1 p.2.2 p.1
  · intro p
    have hp1 := p.1.2
    have hp2 := p.2.2
    have h2 : Sinv (loops p) = WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)) := by
      have := congrArg (fun f : _ →L[ℝ] _ => f (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)))) hSinvS
      simpa [loops] using this
    constructor
    · change Sinv (darcyStiffCLM N h eta (Sinv (loops p))) = 0
      rw [h2]
      have hst : darcyStiffCLM N h eta (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1))) = 0 := by
        ext e
        exact congrFun (darcyLoop_stiff_zero (fun c h1 h2 h3 h4 =>
          heta c (by omega) (by omega) (by omega) (by omega))) e
      rw [hst, map_zero]
    · change h⁻¹ • (darcyDivCLM N h (Sinv (loops p))) = 0
      rw [h2]
      have hdv : darcyDivCLM N h (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1))) = 0 := by
        ext c
        exact congrFun (darcyLoop_div_zero h (by omega) (by omega)) c
      rw [hdv, smul_zero]

theorem darcyEta_N8_zero (J : ℝ) (c : DarcyCell 8)
    (h1 : 2 ≤ c.1.1) (h2 : c.1.1 < 4) (h3 : 2 ≤ c.2.1) (h4 : c.2.1 < 4) :
    darcyEta 8 0 J c = 0 := by
  have hx1 : (2 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 3 := by exact_mod_cast (show c.1.1 ≤ 3 by omega)
  have hy1 : (2 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 3 := by exact_mod_cast (show c.2.1 ≤ 3 by omega)
  unfold darcyEta; dsimp only
  split_ifs with h0 <;> first | rfl | (exfalso; apply h0; constructor <;> constructor <;> norm_num <;> linarith)

theorem darcyEta_N12_zero (J : ℝ) (c : DarcyCell 12)
    (h1 : 3 ≤ c.1.1) (h2 : c.1.1 < 6) (h3 : 3 ≤ c.2.1) (h4 : c.2.1 < 6) :
    darcyEta 12 0 J c = 0 := by
  have hx1 : (3 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 5 := by exact_mod_cast (show c.1.1 ≤ 5 by omega)
  have hy1 : (3 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 5 := by exact_mod_cast (show c.2.1 ≤ 5 by omega)
  unfold darcyEta; dsimp only
  split_ifs with h0 <;> first | rfl | (exfalso; apply h0; constructor <;> constructor <;> norm_num <;> linarith)

theorem darcyEta_N16_zero (J : ℝ) (c : DarcyCell 16)
    (h1 : 4 ≤ c.1.1) (h2 : c.1.1 < 8) (h3 : 4 ≤ c.2.1) (h4 : c.2.1 < 8) :
    darcyEta 16 0 J c = 0 := by
  have hx1 : (4 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 7 := by exact_mod_cast (show c.1.1 ≤ 7 by omega)
  have hy1 : (4 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 7 := by exact_mod_cast (show c.2.1 ≤ 7 by omega)
  unfold darcyEta; dsimp only
  split_ifs with h0 <;> first | rfl | (exfalso; apply h0; constructor <;> constructor <;> norm_num <;> linarith)

/-- Concrete Section 6 common primal kernel counts `(N/4 - 1)^2` (1, 4, and 9 linearly
independent circulation loops in `S = N(A_h) ∩ N(B_h)` on N = 8, 12, 16 at `ε = 0`). -/
theorem darcy_N8_one_kernel_loop (J : ℝ) :
    let S := posSqrt (darcyMassCLM 8 (1 / 8)) (darcyMassCLM_isPositive 8 (1 / 8))
    let loops : Fin 1 × Fin 1 → EuclideanSpace ℝ (DarcyFlux 8) :=
      fun p => S (WithLp.toLp 2 (darcyLoop 8 (2 + p.1.1) (2 + p.2.1)))
    LinearIndependent ℝ loops ∧
      ∀ p, darcyAh 8 (1 / 8) (darcyEta 8 0 J) (loops p) = 0 ∧
           darcyBh 8 (1 / 8) (loops p) = 0 :=
  darcy_common_kernel_loops (k := 2) (by norm_num) (by omega) (by omega) (darcyEta_N8_zero J)

theorem darcy_N12_four_kernel_loops (J : ℝ) :
    let S := posSqrt (darcyMassCLM 12 (1 / 12)) (darcyMassCLM_isPositive 12 (1 / 12))
    let loops : Fin 2 × Fin 2 → EuclideanSpace ℝ (DarcyFlux 12) :=
      fun p => S (WithLp.toLp 2 (darcyLoop 12 (3 + p.1.1) (3 + p.2.1)))
    LinearIndependent ℝ loops ∧
      ∀ p, darcyAh 12 (1 / 12) (darcyEta 12 0 J) (loops p) = 0 ∧
           darcyBh 12 (1 / 12) (loops p) = 0 :=
  darcy_common_kernel_loops (k := 3) (by norm_num) (by omega) (by omega) (darcyEta_N12_zero J)

theorem darcy_N16_nine_kernel_loops (J : ℝ) :
    let S := posSqrt (darcyMassCLM 16 (1 / 16)) (darcyMassCLM_isPositive 16 (1 / 16))
    let loops : Fin 3 × Fin 3 → EuclideanSpace ℝ (DarcyFlux 16) :=
      fun p => S (WithLp.toLp 2 (darcyLoop 16 (4 + p.1.1) (4 + p.2.1)))
    LinearIndependent ℝ loops ∧
      ∀ p, darcyAh 16 (1 / 16) (darcyEta 16 0 J) (loops p) = 0 ∧
           darcyBh 16 (1 / 16) (loops p) = 0 :=
  darcy_common_kernel_loops (k := 4) (by norm_num) (by omega) (by omega) (darcyEta_N16_zero J)

/-- Perturbed inclusion resistance `eta = ω` on a `2 x 2` patch gives `A_fem loop = ω • M_sigma loop`. -/
theorem darcyLoop_stiff_eq_smul_mass {N i0 j0 : ℕ} {h ω : ℝ} {eta : DarcyCell N → ℝ}
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + 2 → j0 ≤ c.2.1 → c.2.1 < j0 + 2 → eta c = ω) :
    (darcyStiff N h eta).mulVec (darcyLoop N i0 j0) =
      ω • (darcyMass N h).mulVec (darcyLoop N i0 j0) := by
  apply darcyStiff_eq_smul_mass_of_support (h := h) (J := ω) (eta := eta) (w := darcyLoop N i0 j0)
  intro c hne
  have hout : ¬ (i0 ≤ c.1.1 ∧ c.1.1 < i0 + 2 ∧ j0 ≤ c.2.1 ∧ c.2.1 < j0 + 2) := by
    rintro ⟨h1, h2, h3, h4⟩; exact hne (heta c h1 h2 h3 h4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold darcyCellLeft
    split_ifs with hpos
    · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
    · rfl
  · unfold darcyCellRight
    split_ifs with hlt
    · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
    · rfl
  · unfold darcyCellBot
    split_ifs with hpos
    · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
    · rfl
  · unfold darcyCellTop
    split_ifs with hlt
    · dsimp only [darcyLoop]; split_ifs <;> first | (exfalso; apply hout; omega) | rfl
    · rfl

/-- On any `k x k` perturbed inclusion where `eta = ω`, every interior circulation loop `y`
satisfies `A_h y = ω • y`, `B_h y = 0`, and `block A_h B_h (y, 0) = ω • (y, 0)` (Section 6 / 4.7). -/
theorem darcy_eps_circulation_eigen {N i0 j0 k : ℕ} {h ω : ℝ} {eta : DarcyCell N → ℝ}
    (hh : h ≠ 0) (hi : i0 + k ≤ N) (hj : j0 + k ≤ N)
    (heta : ∀ c : DarcyCell N,
      i0 ≤ c.1.1 → c.1.1 < i0 + k → j0 ≤ c.2.1 → c.2.1 < j0 + k → eta c = ω) :
    let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
    let loops : Fin (k - 1) × Fin (k - 1) → EuclideanSpace ℝ (DarcyFlux N) :=
      fun p => S (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)))
    ∀ p, darcyAh N h eta (loops p) = ω • loops p ∧
         darcyBh N h (loops p) = 0 ∧
         block (darcyAh N h eta) (darcyBh N h) (loops p, (0 : EuclideanSpace ℝ (DarcyCell N))) =
           ω • (loops p, (0 : EuclideanSpace ℝ (DarcyCell N))) := by
  intro S loops p
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hstrict := darcyMassCLM_strict_pos N hh
  have hSS : S.comp S = darcyMassCLM N h := posSqrt_comp_self _ _
  have hSinvS : Sinv.comp S = ContinuousLinearMap.id ℝ _ := posInvSqrt_comp_posSqrt _ hstrict
  have hSS_app : ∀ v, darcyMassCLM N h v = S (S v) := fun v =>
    congrArg (fun f : _ →L[ℝ] _ => f v) hSS.symm
  have hSinvS_app : ∀ v, Sinv (S v) = v := fun v =>
    congrArg (fun f : _ →L[ℝ] _ => f v) hSinvS
  have hp1 := p.1.2
  have hp2 := p.2.2
  let wVec : EuclideanSpace ℝ (DarcyFlux N) :=
    WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1))
  have hA : darcyAh N h eta (loops p) = ω • loops p := by
    change Sinv (darcyStiffCLM N h eta (Sinv (S wVec))) = ω • S wVec
    rw [hSinvS_app wVec]
    have hAw : darcyStiffCLM N h eta wVec = ω • darcyMassCLM N h wVec := by
      ext e
      exact congrFun (darcyLoop_stiff_eq_smul_mass (fun c h1 h2 h3 h4 =>
        heta c (by omega) (by omega) (by omega) (by omega))) e
    rw [hAw, map_smul, hSS_app wVec, hSinvS_app (S wVec)]
  have hB : darcyBh N h (loops p) = 0 := by
    change h⁻¹ • (darcyDivCLM N h (Sinv (S wVec))) = 0
    rw [hSinvS_app wVec]
    have hdv : darcyDivCLM N h wVec = 0 := by
      ext c
      exact congrFun (darcyLoop_div_zero h (by omega) (by omega)) c
    rw [hdv, smul_zero]
  refine ⟨hA, hB, ?_⟩
  apply Prod.ext
  · change darcyAh N h eta (loops p) + (darcyBh N h).adjoint 0 = ω • loops p
    rw [hA, map_zero, add_zero]
  · change darcyBh N h (loops p) = ω • (0 : EuclideanSpace ℝ (DarcyCell N))
    rw [hB, smul_zero]

theorem darcyEta_N12_eps (ε J : ℝ) (c : DarcyCell 12)
    (h1 : 3 ≤ c.1.1) (h2 : c.1.1 < 6) (h3 : 3 ≤ c.2.1) (h4 : c.2.1 < 6) :
    darcyEta 12 ε J c = ε := by
  have hx1 : (3 : ℝ) ≤ (c.1.1 : ℝ) := by exact_mod_cast h1
  have hx2 : (c.1.1 : ℝ) ≤ 5 := by exact_mod_cast (show c.1.1 ≤ 5 by omega)
  have hy1 : (3 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast h3
  have hy2 : (c.2.1 : ℝ) ≤ 5 := by exact_mod_cast (show c.2.1 ≤ 5 by omega)
  unfold darcyEta; dsimp only
  split_ifs with h0 <;> first | rfl | (exfalso; apply h0; constructor <;> constructor <;> norm_num <;> linarith)

/-- Concrete Section 6 perturbed-Darcy instantiation (`N = 12`, `ε = ω`): all four interior
circulation loops on `Ω_0` are exact `ω`-eigenvectors of `block A_h B_h`. -/
theorem darcy_N12_eps_circulation_eigen (ω J : ℝ) :
    let S := posSqrt (darcyMassCLM 12 (1 / 12)) (darcyMassCLM_isPositive 12 (1 / 12))
    let loops : Fin 2 × Fin 2 → EuclideanSpace ℝ (DarcyFlux 12) :=
      fun p => S (WithLp.toLp 2 (darcyLoop 12 (3 + p.1.1) (3 + p.2.1)))
    ∀ p, darcyAh 12 (1 / 12) (darcyEta 12 ω J) (loops p) = ω • loops p ∧
         darcyBh 12 (1 / 12) (loops p) = 0 ∧
         block (darcyAh 12 (1 / 12) (darcyEta 12 ω J)) (darcyBh 12 (1 / 12))
           (loops p, (0 : EuclideanSpace ℝ (DarcyCell 12))) =
           ω • (loops p, (0 : EuclideanSpace ℝ (DarcyCell 12))) :=
  darcy_eps_circulation_eigen (k := 3) (by norm_num) (by omega) (by omega) (darcyEta_N12_eps ω J)

/-! ### 8. Exact kernel dimensions: `dim N(B_h^*) = 1` and `dim S = (k - 1)^2` -/

/-- Under homogeneous normal flux on any connected `N x N` grid (`N ≥ 1`), the multiplier kernel
`N(B_h^*)` is EXACTLY the one-dimensional span of the constant pressure vector. -/
theorem darcy_ker_Bt_eq_span_const {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : h ≠ 0) :
    let uConst : EuclideanSpace ℝ (DarcyCell N) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (darcyBh N h).adjoint.ker = ℝ ∙ uConst ∧
    Module.finrank ℝ (darcyBh N h).adjoint.ker = 1 := by
  intro uConst
  have hconst := darcy_const_pressure_in_ker_Bt hN h
  have hker_eq : (darcyBh N h).adjoint.ker = ℝ ∙ uConst := by
    apply le_antisymm
    · intro u hu
      have hBt_u : (darcyBh N h).adjoint u = 0 := hu
      rw [darcyBh_adjoint_eq, smul_apply, comp_apply] at hBt_u
      have hSinv0 : posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
          ((darcyDivCLM N h).adjoint u) = 0 :=
        (smul_eq_zero.mp hBt_u).resolve_left (inv_ne_zero hh)
      have hDiv0 : (darcyDivCLM N h).adjoint u = 0 := by
        have hcomp := posSqrt_comp_posInvSqrt (darcyMassCLM_isPositive N h)
          (darcyMassCLM_strict_pos N hh)
        have h1 := congrArg (fun f : _ →L[ℝ] _ => f ((darcyDivCLM N h).adjoint u)) hcomp
        simp only [comp_apply, id_apply] at h1
        rw [hSinv0, map_zero] at h1
        exact h1.symm
      have hstep_x : ∀ (i : ℕ) (hi : i + 1 < N) (j : Fin N),
          WithLp.ofLp u (⟨i + 1, hi⟩, j) = WithLp.ofLp u (⟨i, by omega⟩, j) := by
        intro i hi j
        have hev := congrFun (congrArg WithLp.ofLp hDiv0) (Sum.inl (⟨i, by omega⟩, j))
        rw [darcyDivCLM, matCLM_adjoint] at hev
        change (darcyDiv N h).transpose.mulVec (WithLp.ofLp u) (Sum.inl (⟨i, by omega⟩, j)) = 0 at hev
        rw [darcyDiv_transpose_mulVec_x] at hev
        have hdiff : WithLp.ofLp u (⟨i + 1, hi⟩, j) - WithLp.ofLp u (⟨i, by omega⟩, j) = 0 :=
          (mul_eq_zero.mp hev).resolve_left hh
        linarith
      have hstep_y : ∀ (i : Fin N) (j : ℕ) (hj : j + 1 < N),
          WithLp.ofLp u (i, ⟨j + 1, hj⟩) = WithLp.ofLp u (i, ⟨j, by omega⟩) := by
        intro i j hj
        have hev := congrFun (congrArg WithLp.ofLp hDiv0) (Sum.inr (i, ⟨j, by omega⟩))
        rw [darcyDivCLM, matCLM_adjoint] at hev
        change (darcyDiv N h).transpose.mulVec (WithLp.ofLp u) (Sum.inr (i, ⟨j, by omega⟩)) = 0 at hev
        rw [darcyDiv_transpose_mulVec_y] at hev
        have hdiff : WithLp.ofLp u (i, ⟨j + 1, hj⟩) - WithLp.ofLp u (i, ⟨j, by omega⟩) = 0 :=
          (mul_eq_zero.mp hev).resolve_left hh
        linarith
      have hx0 : ∀ (i : ℕ) (hi : i < N) (j : Fin N),
          WithLp.ofLp u (⟨i, hi⟩, j) = WithLp.ofLp u (⟨0, hN⟩, j) := by
        intro i
        induction i with
        | zero => intro _ _; rfl
        | succ i ih =>
          intro hi j
          exact (hstep_x i hi j).trans (ih (by omega) j)
      have hy0 : ∀ (j : ℕ) (hj : j < N),
          WithLp.ofLp u (⟨0, hN⟩, ⟨j, hj⟩) = WithLp.ofLp u (⟨0, hN⟩, ⟨0, hN⟩) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          exact (hstep_y ⟨0, hN⟩ j hj).trans (ih (by omega))
      rw [Submodule.mem_span_singleton]
      refine ⟨WithLp.ofLp u (⟨0, hN⟩, ⟨0, hN⟩), ?_⟩
      ext c
      change WithLp.ofLp u (⟨0, hN⟩, ⟨0, hN⟩) * 1 = WithLp.ofLp u c
      rw [mul_one, (hx0 c.1.1 c.1.2 c.2).trans (hy0 c.2.1 c.2.2)]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hconst.2
  refine ⟨hker_eq, ?_⟩
  rw [hker_eq]
  exact finrank_span_singleton hconst.1

/-- On any `N x N` mesh where `eta c = 0` on the `k x k` block `[i0, i0+k) x [j0, j0+k)` and
`eta c > 0` everywhere outside that block (`k ≥ 2`), the common primal kernel
`S = N(A_h) ∩ N(B_h)` is EXACTLY the span of the `(k - 1)^2` interior circulation loops,
hence has exact dimension `(k - 1)^2`. -/
theorem darcy_common_kernel_exact_dim {N i0 j0 k : ℕ} {h : ℝ} {eta : DarcyCell N → ℝ}
    (hh : h ≠ 0) (hk : 2 ≤ k) (hi : i0 + k ≤ N) (hj : j0 + k ≤ N)
    (heta_nn : ∀ c, 0 ≤ eta c)
    (heta_zero_iff : ∀ c : DarcyCell N,
      eta c = 0 ↔ i0 ≤ c.1.1 ∧ c.1.1 < i0 + k ∧ j0 ≤ c.2.1 ∧ c.2.1 < j0 + k) :
    let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
    let loops : Fin (k - 1) × Fin (k - 1) → EuclideanSpace ℝ (DarcyFlux N) :=
      fun p => S (WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)))
    (darcyAh N h eta).ker ⊓ (darcyBh N h).ker = Submodule.span ℝ (Set.range loops) ∧
    Module.finrank ℝ ((darcyAh N h eta).ker ⊓ (darcyBh N h).ker : Submodule ℝ _) = (k - 1) ^ 2 := by
  intro S loops
  let Sinv := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hstrict := darcyMassCLM_strict_pos N hh
  have hS_Sinv : S.comp Sinv = ContinuousLinearMap.id ℝ _ := posSqrt_comp_posInvSqrt _ hstrict
  have hS_Sinv_app : ∀ v, S (Sinv v) = v := fun v => congrArg (fun f : _ →L[ℝ] _ => f v) hS_Sinv
  have hloops := darcy_common_kernel_loops hh hi hj
    (fun c h1 h2 h3 h4 => (heta_zero_iff c).mpr ⟨h1, h2, h3, h4⟩)
  have hspan_eq : (darcyAh N h eta).ker ⊓ (darcyBh N h).ker = Submodule.span ℝ (Set.range loops) := by
    apply le_antisymm
    · intro z ⟨hzA, hzB⟩
      let wVec : EuclideanSpace ℝ (DarcyFlux N) := Sinv z
      let w : DarcyFlux N → ℝ := WithLp.ofLp wVec
      -- 1. Zero energy forces zero cell edges on every cell outside the k x k block
      have hquad0 : ∑ c : DarcyCell N, eta c * dotProduct w ((darcyCellMass N h c).mulVec w) = 0 := by
        rw [← darcyStiff_quad N h eta w]
        have h1 : inner ℝ (darcyAh N h eta z) z = 0 := by
          have : darcyAh N h eta z = 0 := hzA
          rw [this, inner_zero_left]
        change inner ℝ (Sinv (darcyStiffCLM N h eta wVec)) z = 0 at h1
        rw [show inner ℝ (Sinv (darcyStiffCLM N h eta wVec)) z =
            inner ℝ (darcyStiffCLM N h eta wVec) (Sinv z) from
          posInvSqrt_isSymmetric _ _ _ _] at h1
        change inner ℝ (darcyStiffCLM N h eta wVec) wVec = 0 at h1
        rw [darcyStiffCLM, matCLM_inner] at h1
        exact h1
      have hcell_zero : ∀ c : DarcyCell N,
          ¬(i0 ≤ c.1.1 ∧ c.1.1 < i0 + k ∧ j0 ≤ c.2.1 ∧ c.2.1 < j0 + k) →
          darcyCellLeft w c = 0 ∧ darcyCellRight w c = 0 ∧
          darcyCellBot w c = 0 ∧ darcyCellTop w c = 0 := by
        intro c hout
        have heta_pos : 0 < eta c :=
          lt_of_le_of_ne (heta_nn c) (Ne.symm (mt (heta_zero_iff c).mp hout))
        have hterm0 : eta c * dotProduct w ((darcyCellMass N h c).mulVec w) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ =>
            mul_nonneg (heta_nn c') (darcyCellMass_quad_nonneg N h c' w))).mp hquad0 c (Finset.mem_univ c)
        have hq0 : dotProduct w ((darcyCellMass N h c).mulVec w) = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left heta_pos.ne'
        rw [darcyCellMass_quad] at hq0
        have hhpos : h ^ 2 / 6 ≠ 0 := by positivity
        have hsum0 : darcyCellLeft w c ^ 2 + darcyCellRight w c ^ 2 +
            (darcyCellLeft w c + darcyCellRight w c) ^ 2 +
            darcyCellBot w c ^ 2 + darcyCellTop w c ^ 2 +
            (darcyCellBot w c + darcyCellTop w c) ^ 2 = 0 :=
          (mul_eq_zero.mp hq0).resolve_left hhpos
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (darcyCellLeft w c),
          sq_nonneg (darcyCellRight w c), sq_nonneg (darcyCellLeft w c + darcyCellRight w c),
          sq_nonneg (darcyCellBot w c), sq_nonneg (darcyCellTop w c),
          sq_nonneg (darcyCellBot w c + darcyCellTop w c)]
      have hx_out : ∀ (i : Fin (N - 1)) (j : Fin N),
          ¬(i0 ≤ i.1 ∧ i.1 + 1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k) →
          w (Sum.inl (i, j)) = 0 := by
        intro i j hout
        by_cases hL : i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k
        · have hR : ¬(i0 ≤ i.1 + 1 ∧ i.1 + 1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k) := by omega
          have h0 := (hcell_zero (⟨i.1 + 1, by omega⟩, j) hR).1
          unfold darcyCellLeft at h0
          rw [dite_eq_left (Nat.succ_pos i.1)] at h0
          simpa using h0
        · have h0 := (hcell_zero (⟨i.1, by omega⟩, j) hL).2.1
          unfold darcyCellRight at h0
          rw [dite_eq_left i.2] at h0
          exact h0
      have hy_out : ∀ (i : Fin N) (j : Fin (N - 1)),
          ¬(i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 + 1 < j0 + k) →
          w (Sum.inr (i, j)) = 0 := by
        intro i j hout
        by_cases hB : i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k
        · have hT : ¬(i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 + 1 ∧ j.1 + 1 < j0 + k) := by omega
          have h0 := (hcell_zero (i, ⟨j.1 + 1, by omega⟩) hT).2.2.1
          unfold darcyCellBot at h0
          rw [dite_eq_left (Nat.succ_pos j.1)] at h0
          simpa using h0
        · have h0 := (hcell_zero (i, ⟨j.1, by omega⟩) hB).2.2.2
          unfold darcyCellTop at h0
          rw [dite_eq_left j.2] at h0
          exact h0
      -- 2. Divergence-free condition on w
      have hdiv_w : (darcyDiv N h).mulVec w = 0 := by
        have hBz : h⁻¹ • darcyDivCLM N h wVec = 0 := hzB
        have hdv : darcyDivCLM N h wVec = 0 := (smul_eq_zero.mp hBz).resolve_left (inv_ne_zero hh)
        ext c
        exact congrFun (congrArg WithLp.ofLp hdv) c
      -- 3. Explicit loop coefficients g (a, b) = ∑_{r=0}^b w_x(i0 + a, j0 + r)
      let g : Fin (k - 1) × Fin (k - 1) → ℝ := fun p =>
        ∑ r ∈ Finset.range (p.2.1 + 1),
          if hr : j0 + r < N then w (Sum.inl (⟨i0 + p.1.1, by omega⟩, ⟨j0 + r, hr⟩)) else 0
      let w' : DarcyFlux N → ℝ :=
        w - ∑ p : Fin (k - 1) × Fin (k - 1), g p • darcyLoop N (i0 + p.1.1) (j0 + p.2.1)
      have hdiv_w' : (darcyDiv N h).mulVec w' = 0 := by
        dsimp only [w']
        rw [Matrix.mulVec_sub, hdiv_w, zero_sub, neg_eq_zero, Matrix.mulVec_sum]
        apply Finset.sum_eq_zero
        intro p _
        rw [Matrix.mulVec_smul, darcyLoop_div_zero h (by omega) (by omega), smul_zero]
      -- w' also vanishes outside the interior edges of the k x k block
      have hx'_out : ∀ (i : Fin (N - 1)) (j : Fin N),
          ¬(i0 ≤ i.1 ∧ i.1 + 1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k) →
          w' (Sum.inl (i, j)) = 0 := by
        intro i j hout
        simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hx_out i j hout, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro p _
        dsimp only [darcyLoop]
        split_ifs <;> first | (exfalso; apply hout; omega) | ring
      have hy'_out : ∀ (i : Fin N) (j : Fin (N - 1)),
          ¬(i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 + 1 < j0 + k) →
          w' (Sum.inr (i, j)) = 0 := by
        intro i j hout
        simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hy_out i j hout, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro p _
        dsimp only [darcyLoop]
        split_ifs <;> first | (exfalso; apply hout; omega) | ring
      -- 4. w' vanishes on all interior x-edges in rows j0 .. j0 + k - 2
      have hx'_low : ∀ (a : Fin (k - 1)) (b : Fin (k - 1)),
          w' (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) = 0 := by
        intro a b
        simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have ha := a.2
        have hb := b.2
        rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
        · have hsum : ∑ p : Fin (k - 1) × Fin (k - 1),
              g p * darcyLoop N (i0 + p.1.1) (j0 + p.2.1)
                (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) = g (a, b) := by
            rw [Finset.sum_eq_single (a, b)]
            · simp [darcyLoop]
            · intro p _ hne
              dsimp only [darcyLoop]
              split_ifs with h1 h2
              · exfalso; apply hne
                exact Prod.ext (Fin.ext (by dsimp only at h1 ⊢; omega))
                  (Fin.ext (by dsimp only at h1 ⊢; omega))
              · omega
              · ring
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [hsum]
          have hg0 : g (a, b) = w (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) := by
            dsimp only [g]
            conv_lhs => rw [hb0, Finset.sum_range_one, dite_eq_left (by omega)]
            congr 1; exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
          rw [hg0, sub_self]
        · let b' : ℕ := b.1 - 1
          have hb_eq : b.1 = b' + 1 := by omega
          let p0 : Fin (k - 1) × Fin (k - 1) := (a, ⟨b', by omega⟩)
          let p1 : Fin (k - 1) × Fin (k - 1) := (a, b)
          have hpne : p0 ≠ p1 := by
            intro hEq; have := congrArg (fun p : Fin (k - 1) × Fin (k - 1) => p.2.1) hEq
            dsimp [p0, p1] at this; omega
          have hsum : ∑ p : Fin (k - 1) × Fin (k - 1),
              g p * darcyLoop N (i0 + p.1.1) (j0 + p.2.1)
                (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) = g p1 - g p0 := by
            rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset _))]
            · rw [Finset.sum_pair hpne]
              have hv0 : darcyLoop N (i0 + p0.1.1) (j0 + p0.2.1)
                  (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) = -1 := by
                dsimp only [darcyLoop, p0]; split_ifs <;> first | omega | rfl
              have hv1 : darcyLoop N (i0 + p1.1.1) (j0 + p1.2.1)
                  (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) = 1 := by
                simp [darcyLoop, p1]
              rw [hv0, hv1]; ring
            · intro p _ hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              dsimp only [darcyLoop]
              split_ifs with h1 h2
              · exfalso; apply hnot.2
                exact Prod.ext (Fin.ext (by dsimp [p1]; omega)) (Fin.ext (by dsimp [p1]; omega))
              · exfalso; apply hnot.1
                exact Prod.ext (Fin.ext (by dsimp [p0]; omega)) (Fin.ext (by dsimp [p0]; omega))
              · ring
          rw [hsum]
          have hgdiff : g p1 - g p0 = w (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) := by
            dsimp only [g, p1, p0]
            conv_lhs => rw [hb_eq, Finset.sum_range_succ, dite_eq_left (by omega)]
            have hterm : w (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + (b' + 1), by omega⟩)) =
                w (Sum.inl (⟨i0 + a.1, by omega⟩, ⟨j0 + b.1, by omega⟩)) := by
              congr 1; exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
            rw [hterm]; ring
          rw [hgdiff, sub_self]
      -- Helper: cell divergence equation `left - right + bot - top = 0` for `w'`
      have hdiv_cell : ∀ c : DarcyCell N,
          darcyCellLeft w' c - darcyCellRight w' c + darcyCellBot w' c - darcyCellTop w' c = 0 := by
        intro c
        have h0 := congrFun hdiv_w' c
        rw [darcyDiv_mulVec, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left hh
      have hfl : ∀ {i₁ i₂ : Fin (N - 1)} {j₁ j₂ : Fin N},
          i₁.1 = i₂.1 → j₁.1 = j₂.1 → w' (Sum.inl (i₁, j₁)) = w' (Sum.inl (i₂, j₂)) :=
        fun h1 h2 => by rw [Fin.ext h1, Fin.ext h2]
      have hfr : ∀ {i₁ i₂ : Fin N} {j₁ j₂ : Fin (N - 1)},
          i₁.1 = i₂.1 → j₁.1 = j₂.1 → w' (Sum.inr (i₁, j₁)) = w' (Sum.inr (i₂, j₂)) :=
        fun h1 h2 => by rw [Fin.ext h1, Fin.ext h2]
      -- 5. Induction upward on b < k - 1 kills all interior y-edges of w'
      have hy'_in : ∀ (b : ℕ) (hb : b < k - 1) (a : ℕ) (ha : a < k),
          w' (Sum.inr (⟨i0 + a, by omega⟩, ⟨j0 + b, by omega⟩)) = 0 := by
        intro b
        induction b with
        | zero =>
          intro hb a ha
          have hc := hdiv_cell (⟨i0 + a, by omega⟩, ⟨j0, by omega⟩)
          have hL : darcyCellLeft w' (⟨i0 + a, by omega⟩, ⟨j0, by omega⟩) = 0 := by
            unfold darcyCellLeft; split_ifs with hp
            · by_cases ha0 : a = 0
              · exact hx'_out _ _ (by simp only at hp ⊢; omega)
              · exact (hfl (by simp; omega) (by simp)).trans
                  (hx'_low ⟨a - 1, by omega⟩ ⟨0, by omega⟩)
            · rfl
          have hR : darcyCellRight w' (⟨i0 + a, by omega⟩, ⟨j0, by omega⟩) = 0 := by
            unfold darcyCellRight; split_ifs with hlt
            · by_cases hae : a = k - 1
              · exact hx'_out _ _ (by simp only at hlt ⊢; omega)
              · exact (hfl (by simp) (by simp)).trans
                  (hx'_low ⟨a, by omega⟩ ⟨0, by omega⟩)
            · rfl
          have hB : darcyCellBot w' (⟨i0 + a, by omega⟩, ⟨j0, by omega⟩) = 0 := by
            unfold darcyCellBot; split_ifs with hp
            · exact hy'_out _ _ (by simp only at hp ⊢; omega)
            · rfl
          have hT : darcyCellTop w' (⟨i0 + a, by omega⟩, ⟨j0, by omega⟩) =
              w' (Sum.inr (⟨i0 + a, by omega⟩, ⟨j0 + 0, by omega⟩)) := by
            unfold darcyCellTop; rw [dite_eq_left (by dsimp only; omega)]
            exact hfr (by simp) (by simp)
          rw [hL, hR, hB, hT] at hc; linarith
        | succ b ih =>
          intro hb a ha
          have hc := hdiv_cell (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩)
          have hL : darcyCellLeft w' (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩) = 0 := by
            unfold darcyCellLeft; split_ifs with hp
            · by_cases ha0 : a = 0
              · exact hx'_out _ _ (by simp only at hp ⊢; omega)
              · exact (hfl (by simp; omega) (by simp)).trans
                  (hx'_low ⟨a - 1, by omega⟩ ⟨b + 1, by omega⟩)
            · rfl
          have hR : darcyCellRight w' (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩) = 0 := by
            unfold darcyCellRight; split_ifs with hlt
            · by_cases hae : a = k - 1
              · exact hx'_out _ _ (by simp only at hlt ⊢; omega)
              · exact (hfl (by simp) (by simp)).trans
                  (hx'_low ⟨a, by omega⟩ ⟨b + 1, by omega⟩)
            · rfl
          have hB : darcyCellBot w' (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩) = 0 := by
            unfold darcyCellBot; rw [dite_eq_left (by dsimp only; omega)]
            exact (hfr (by simp) (by simp)).trans (ih (by omega) a ha)
          have hT : darcyCellTop w' (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩) =
              w' (Sum.inr (⟨i0 + a, by omega⟩, ⟨j0 + (b + 1), by omega⟩)) := by
            unfold darcyCellTop; rw [dite_eq_left (by dsimp only; omega)]
          rw [hL, hR, hB, hT] at hc; linarith
      have hy'_all : ∀ (i : Fin N) (j : Fin (N - 1)), w' (Sum.inr (i, j)) = 0 := by
        intro i j
        by_cases hin : i0 ≤ i.1 ∧ i.1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 + 1 < j0 + k
        · exact (hfr (by simp; omega) (by simp; omega)).trans
            (hy'_in (j.1 - j0) (by omega) (i.1 - i0) (by omega))
        · exact hy'_out i j hin
      -- 6. Induction rightward on a < k - 1 kills the top row j0 + k - 1 of x-edges
      have hx'_top : ∀ (a : ℕ) (ha : a < k - 1),
          w' (Sum.inl (⟨i0 + a, by omega⟩, ⟨j0 + (k - 1), by omega⟩)) = 0 := by
        intro a
        induction a with
        | zero =>
          intro ha
          have hc := hdiv_cell (⟨i0, by omega⟩, ⟨j0 + (k - 1), by omega⟩)
          have hL : darcyCellLeft w' (⟨i0, by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellLeft; split_ifs with hp
            · exact hx'_out _ _ (by simp only at hp ⊢; omega)
            · rfl
          have hB : darcyCellBot w' (⟨i0, by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellBot; split_ifs with hp; · exact hy'_all _ _
            · rfl
          have hT : darcyCellTop w' (⟨i0, by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellTop; split_ifs with hlt; · exact hy'_all _ _
            · rfl
          have hR : darcyCellRight w' (⟨i0, by omega⟩, ⟨j0 + (k - 1), by omega⟩) =
              w' (Sum.inl (⟨i0 + 0, by omega⟩, ⟨j0 + (k - 1), by omega⟩)) := by
            unfold darcyCellRight; rw [dite_eq_left (by dsimp only; omega)]
            exact hfl (by simp) (by simp)
          rw [hL, hR, hB, hT] at hc; linarith
        | succ a ih =>
          intro ha
          have hc := hdiv_cell (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩)
          have hL : darcyCellLeft w' (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellLeft; rw [dite_eq_left (by dsimp only; omega)]
            exact (hfl (by simp) (by simp)).trans (ih (by omega))
          have hB : darcyCellBot w' (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellBot; split_ifs with hp; · exact hy'_all _ _
            · rfl
          have hT : darcyCellTop w' (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩) = 0 := by
            unfold darcyCellTop; split_ifs with hlt; · exact hy'_all _ _
            · rfl
          have hR : darcyCellRight w' (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩) =
              w' (Sum.inl (⟨i0 + (a + 1), by omega⟩, ⟨j0 + (k - 1), by omega⟩)) := by
            unfold darcyCellRight; rw [dite_eq_left (by dsimp only; omega)]
          rw [hL, hR, hB, hT] at hc; linarith
      have hw'_zero : w' = 0 := by
        ext e
        cases e with
        | inl p =>
          rcases p with ⟨i, j⟩
          by_cases hin : i0 ≤ i.1 ∧ i.1 + 1 < i0 + k ∧ j0 ≤ j.1 ∧ j.1 < j0 + k
          · by_cases htop : j.1 = j0 + (k - 1)
            · exact (hfl (by simp; omega) (by simp; omega)).trans
                (hx'_top (i.1 - i0) (by omega))
            · exact (hfl (by simp; omega) (by simp; omega)).trans
                (hx'_low ⟨i.1 - i0, by omega⟩ ⟨j.1 - j0, by omega⟩)
          · exact hx'_out i j hin
        | inr p => exact hy'_all p.1 p.2
      -- 7. Conclude z = S wVec = ∑ p, g p • loops p ∈ span(range loops)
      have hz_eq : z = ∑ p : Fin (k - 1) × Fin (k - 1), g p • loops p := by
        have hw_eq : wVec = ∑ p : Fin (k - 1) × Fin (k - 1),
            g p • WithLp.toLp 2 (darcyLoop N (i0 + p.1.1) (j0 + p.2.1)) := by
          ext e
          have h0 : w' e = 0 := congrFun hw'_zero e
          simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            sub_eq_zero] at h0
          simpa [w] using h0
        have hSz := congrArg S hw_eq
        rw [hS_Sinv_app z, map_sum] at hSz
        rw [hSz]
        apply Finset.sum_congr rfl; intro p _
        rw [map_smul]
      rw [hz_eq]
      exact Submodule.sum_mem _ (fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨(hloops.2 p).1, (hloops.2 p).2⟩
  refine ⟨hspan_eq, ?_⟩
  rw [hspan_eq, finrank_span_eq_card hloops.1]
  simp [Fintype.card_prod, Fintype.card_fin, sq]

private theorem darcyEta_zero_iff_concrete {N k i0 : ℕ} {J : ℝ} (hJ : 0 < J)
    (hN : N = 4 * k) (hi0 : i0 = k) (hk : 0 < k) (c : DarcyCell N) :
    darcyEta N 0 J c = 0 ↔ i0 ≤ c.1.1 ∧ c.1.1 < i0 + k ∧ i0 ≤ c.2.1 ∧ c.2.1 < i0 + k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by subst hN; positivity
  unfold darcyEta
  dsimp only
  have hcond : ((1 / 4 ≤ ((c.1.1 : ℝ) + 1 / 2) / (N : ℝ) ∧ ((c.1.1 : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 / 2) ∧
      (1 / 4 ≤ ((c.2.1 : ℝ) + 1 / 2) / (N : ℝ) ∧ ((c.2.1 : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 / 2)) ↔
      (i0 ≤ c.1.1 ∧ c.1.1 < i0 + k ∧ i0 ≤ c.2.1 ∧ c.2.1 < i0 + k) := by
    have h1d : ∀ m : ℕ, (1 / 4 ≤ ((m : ℝ) + 1 / 2) / (N : ℝ) ∧ ((m : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 / 2) ↔
        (i0 ≤ m ∧ m < i0 + k) := by
      intro m
      rw [le_div_iff₀ hNpos, div_le_iff₀ hNpos, hN, hi0]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (k : ℝ) ≤ (m : ℝ) + 1 / 2 := by push_cast at h1; linarith
        have h2' : (m : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by push_cast at h2; linarith
        have hm1 : k ≤ m := by
          by_contra hlt; push Not at hlt
          have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          linarith
        have hm2 : m < k + k := by
          by_contra hge; push Not at hge
          have : 2 * (k : ℝ) ≤ (m : ℝ) := by
            have : k + k ≤ m := hge
            have hcast : ((k + k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
            push_cast at hcast; linarith
          linarith
        exact ⟨hm1, hm2⟩
      · rintro ⟨h1, h2⟩
        have h1' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
        have h2' : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by
          have : m + 1 ≤ k + k := h2
          have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast; linarith
        push_cast; constructor <;> linarith
    rw [h1d c.1.1, h1d c.2.1]; tauto
  split_ifs with h0 hst
  · exact ⟨fun _ => hcond.mp h0, fun _ => rfl⟩
  · exact ⟨fun hJ0 => absurd hJ0 hJ.ne', fun h => absurd (hcond.mpr h) h0⟩
  · exact ⟨fun h10 => absurd h10 one_ne_zero, fun h => absurd (hcond.mpr h) h0⟩

/-- Concrete Section 6 exact common-kernel dimensions: `dim S = 1, 4, 9` and `dim N(B_h^*) = 1`
for `N = 8, 12, 16`, `ε = 0`, and EVERY `J > 0`. -/
theorem darcy_concrete_exact_dims {J : ℝ} (hJ : 0 < J) :
    Module.finrank ℝ ((darcyAh 8 (1 / 8) (darcyEta 8 0 J)).ker ⊓ (darcyBh 8 (1 / 8)).ker : Submodule ℝ _) = 1 ∧
    Module.finrank ℝ (darcyBh 8 (1 / 8)).adjoint.ker = 1 ∧
    Module.finrank ℝ ((darcyAh 12 (1 / 12) (darcyEta 12 0 J)).ker ⊓ (darcyBh 12 (1 / 12)).ker : Submodule ℝ _) = 4 ∧
    Module.finrank ℝ (darcyBh 12 (1 / 12)).adjoint.ker = 1 ∧
    Module.finrank ℝ ((darcyAh 16 (1 / 16) (darcyEta 16 0 J)).ker ⊓ (darcyBh 16 (1 / 16)).ker : Submodule ℝ _) = 9 ∧
    Module.finrank ℝ (darcyBh 16 (1 / 16)).adjoint.ker = 1 := by
  have h8 := (darcy_common_kernel_exact_dim (N := 8) (i0 := 2) (j0 := 2) (k := 2) (h := 1 / 8)
    (by norm_num) (by omega) (by omega) (by omega) (darcyEta_nonneg le_rfl hJ.le)
    (darcyEta_zero_iff_concrete hJ rfl rfl (by omega))).2
  have h12 := (darcy_common_kernel_exact_dim (N := 12) (i0 := 3) (j0 := 3) (k := 3) (h := 1 / 12)
    (by norm_num) (by omega) (by omega) (by omega) (darcyEta_nonneg le_rfl hJ.le)
    (darcyEta_zero_iff_concrete hJ rfl rfl (by omega))).2
  have h16 := (darcy_common_kernel_exact_dim (N := 16) (i0 := 4) (j0 := 4) (k := 4) (h := 1 / 16)
    (by norm_num) (by omega) (by omega) (by omega) (darcyEta_nonneg le_rfl hJ.le)
    (darcyEta_zero_iff_concrete hJ rfl rfl (by omega))).2
  exact ⟨by simpa using h8, (darcy_ker_Bt_eq_span_const (by omega) (by norm_num)).2,
    by simpa using h12, (darcy_ker_Bt_eq_span_const (by omega) (by norm_num)).2,
    by simpa using h16, (darcy_ker_Bt_eq_span_const (by omega) (by norm_num)).2⟩

/-! ### 9. Fixed-mesh `O(J^{-1})` negative-edge upper bound and exact constants `C_12`, `C_16` -/

private theorem sum_darcyP1D {N i0 : ℕ} (hi : i0 + 4 ≤ N) :
    ∑ i : Fin N, darcyP1D i0 i.1 = 12 := by
  let a0 : Fin N := ⟨i0, by omega⟩
  let a1 : Fin N := ⟨i0 + 1, by omega⟩
  let a2 : Fin N := ⟨i0 + 2, by omega⟩
  let a3 : Fin N := ⟨i0 + 3, by omega⟩
  let S : Finset (Fin N) := {a0, a1, a2, a3}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h03 : a0 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a0, a3] at this; omega
    have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have h13 : a1 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a1, a3] at this; omega
    have h23 : a2 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a2, a3] at this; omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
      h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
    have v0 : darcyP1D i0 a0.1 = 1 := by simp [darcyP1D, a0]
    have v1 : darcyP1D i0 a1.1 = 5 := by dsimp [darcyP1D, a1]; split_ifs <;> first | omega | rfl
    have v2 : darcyP1D i0 a2.1 = 5 := by dsimp [darcyP1D, a2]; split_ifs <;> first | omega | rfl
    have v3 : darcyP1D i0 a3.1 = 1 := by dsimp [darcyP1D, a3]; split_ifs <;> first | omega | rfl
    rw [v0, v1, v2, v3]; norm_num
  · intro i _ hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    unfold darcyP1D
    split_ifs with h0 h1 h2 h3
    · exfalso; exact hnot.1 (Fin.ext (by dsimp [a0]; omega))
    · exfalso; exact hnot.2.1 (Fin.ext (by dsimp [a1]; omega))
    · exfalso; exact hnot.2.2.1 (Fin.ext (by dsimp [a2]; omega))
    · exfalso; exact hnot.2.2.2 (Fin.ext (by dsimp [a3]; omega))
    · rfl

private theorem sum_darcyP1D_sq {N i0 : ℕ} (hi : i0 + 4 ≤ N) :
    ∑ i : Fin N, darcyP1D i0 i.1 ^ 2 = 52 := by
  let a0 : Fin N := ⟨i0, by omega⟩
  let a1 : Fin N := ⟨i0 + 1, by omega⟩
  let a2 : Fin N := ⟨i0 + 2, by omega⟩
  let a3 : Fin N := ⟨i0 + 3, by omega⟩
  let S : Finset (Fin N) := {a0, a1, a2, a3}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h03 : a0 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a0, a3] at this; omega
    have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have h13 : a1 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a1, a3] at this; omega
    have h23 : a2 ≠ a3 := by intro h; have := congrArg Fin.val h; dsimp [a2, a3] at this; omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
      h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
    have v0 : darcyP1D i0 a0.1 = 1 := by simp [darcyP1D, a0]
    have v1 : darcyP1D i0 a1.1 = 5 := by dsimp [darcyP1D, a1]; split_ifs <;> first | omega | rfl
    have v2 : darcyP1D i0 a2.1 = 5 := by dsimp [darcyP1D, a2]; split_ifs <;> first | omega | rfl
    have v3 : darcyP1D i0 a3.1 = 1 := by dsimp [darcyP1D, a3]; split_ifs <;> first | omega | rfl
    rw [v0, v1, v2, v3]; norm_num
  · intro i _ hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h0 : darcyP1D i0 i.1 = 0 := by
      unfold darcyP1D
      split_ifs with h0' h1' h2' h3'
      · exfalso; exact hnot.1 (Fin.ext (by dsimp [a0]; omega))
      · exfalso; exact hnot.2.1 (Fin.ext (by dsimp [a1]; omega))
      · exfalso; exact hnot.2.2.1 (Fin.ext (by dsimp [a2]; omega))
      · exfalso; exact hnot.2.2.2 (Fin.ext (by dsimp [a3]; omega))
      · rfl
    rw [h0]; norm_num

private theorem sum_darcyW1D_jump {N i0 : ℕ} {h : ℝ} (hh : h ≠ 0) (hi : i0 + 4 ≤ N) :
    ∑ i : Fin (N - 1), darcyW1D h i0 i.1 * (h * (darcyP1D i0 (i.1 + 1) - darcyP1D i0 i.1)) = 48 := by
  let a0 : Fin (N - 1) := ⟨i0, by omega⟩
  let a2 : Fin (N - 1) := ⟨i0 + 2, by omega⟩
  have hne : a0 ≠ a2 := by intro h'; have := congrArg Fin.val h'; dsimp [a0, a2] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({a0, a2} : Finset _))]
  · rw [Finset.sum_pair hne]
    have w0 : darcyW1D h i0 a0.1 = 6 / h := by simp [darcyW1D, a0]
    have w2 : darcyW1D h i0 a2.1 = -(6 / h) := by dsimp [darcyW1D, a2]; split_ifs <;> first | omega | rfl
    have p0 : darcyP1D i0 a0.1 = 1 := by simp [darcyP1D, a0]
    have p1 : darcyP1D i0 (a0.1 + 1) = 5 := by dsimp [darcyP1D, a0]; split_ifs <;> first | omega | rfl
    have p2 : darcyP1D i0 a2.1 = 5 := by dsimp [darcyP1D, a2]; split_ifs <;> first | omega | rfl
    have p3 : darcyP1D i0 (a2.1 + 1) = 1 := by dsimp [darcyP1D, a2]; split_ifs <;> first | omega | rfl
    rw [w0, w2, p0, p1, p2, p3]
    field_simp [hh]; ring
  · intro i _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hw0 : darcyW1D h i0 i.1 = 0 := by
      unfold darcyW1D
      split_ifs with h0' h2'
      · exfalso; exact hnot.1 (Fin.ext (by dsimp [a0]; omega))
      · exfalso; exact hnot.2 (Fin.ext (by dsimp [a2]; omega))
      · rfl
    rw [hw0, zero_mul]

/-- Exact norm and Rayleigh-quotient constants of the `(1, 5, 5, 1)` stiff-inclusion witness
on any `N x N` mesh (`h = 1 / N`, `i0 + 4 ≤ N`, `j0 + 4 ≤ N`):
`‖z‖² = 4992 N²`, `‖y‖² = 2704 - 20736 / N²`, with `y ∈ N(B_h^*)ᗮ` and `B_h^* y = z`. -/
theorem darcy_stiff_witness_norms {N i0 j0 : ℕ} (hi : i0 + 4 ≤ N) (hj : j0 + 4 ≤ N) :
    let h : ℝ := 1 / (N : ℝ)
    let uConst : EuclideanSpace ℝ (DarcyCell N) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let uVec : EuclideanSpace ℝ (DarcyCell N) := WithLp.toLp 2 (darcyPressure N i0 j0)
    let yVec : EuclideanSpace ℝ (DarcyCell N) := uVec - (144 / (N : ℝ) ^ 2) • uConst
    let z : EuclideanSpace ℝ (DarcyFlux N) := (darcyBh N h).adjoint yVec
    yVec ∈ (darcyBh N h).adjoint.kerᗮ ∧
    z = (darcyBh N h).adjoint uVec ∧
    ‖yVec‖ ^ 2 = 2704 - 20736 / (N : ℝ) ^ 2 ∧
    ‖z‖ ^ 2 = (N : ℝ) ^ 2 * 4992 := by
  intro h uConst uVec yVec z
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hh : h ≠ 0 := by dsimp [h]; positivity
  have hsum_u : ∑ c : DarcyCell N, darcyPressure N i0 j0 c = 144 := by
    rw [Fintype.sum_prod_type]
    simp only [darcyPressure, ← Finset.mul_sum, sum_darcyP1D hj, ← Finset.sum_mul, sum_darcyP1D hi]
    norm_num
  have hsum_u2 : ∑ c : DarcyCell N, darcyPressure N i0 j0 c ^ 2 = 2704 := by
    rw [Fintype.sum_prod_type]
    simp only [darcyPressure, mul_pow, ← Finset.mul_sum, sum_darcyP1D_sq hj, ← Finset.sum_mul,
      sum_darcyP1D_sq hi]
    norm_num
  have hinner_u_c : inner ℝ uVec uConst = 144 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, uConst, uVec]
    simpa [one_mul] using hsum_u
  have hnorm_c : ‖uConst‖ ^ 2 = (N : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, uConst, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
  have hnorm_u : ‖uVec‖ ^ 2 = 2704 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, uVec]
    simpa only [sq] using hsum_u2
  have hy_orth : yVec ∈ (darcyBh N h).adjoint.kerᗮ := by
    rw [(darcy_ker_Bt_eq_span_const hN hh).1]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right]
    change c * (inner ℝ uConst uVec - 144 / (N : ℝ) ^ 2 * inner ℝ uConst uConst) = 0
    rw [real_inner_comm uVec uConst, hinner_u_c, real_inner_self_eq_norm_sq, hnorm_c]
    field_simp [hNr.ne']; ring
  have hz_eq : z = (darcyBh N h).adjoint uVec := by
    dsimp only [z, yVec]
    rw [map_sub, map_smul, (darcy_const_pressure_in_ker_Bt hN h).2, smul_zero, sub_zero]
  have hy_norm : ‖yVec‖ ^ 2 = 2704 - 20736 / (N : ℝ) ^ 2 := by
    dsimp only [yVec]
    rw [norm_sub_sq_real, hnorm_u, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_c,
      real_inner_smul_right, hinner_u_c]
    field_simp [hNr.ne']; ring
  have hz_norm : ‖z‖ ^ 2 = (N : ℝ) ^ 2 * 4992 := by
    rw [hz_eq]
    let wVec : EuclideanSpace ℝ (DarcyFlux N) := WithLp.toLp 2 (darcyFlux N h i0 j0)
    let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
    have hzS : (darcyBh N h).adjoint uVec = h⁻¹ • S wVec :=
      (darcy_orthonormalized_eigen hh hi hj (eta := fun _ => 1) (fun _ _ _ _ _ => rfl)).1
    rw [hzS, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      show inner ℝ (S wVec) (S wVec) = inner ℝ wVec (S (S wVec)) from posSqrt_isSymmetric _ _ _ _,
      ← comp_apply, posSqrt_comp_self, real_inner_comm, darcyMassCLM, matCLM_inner,
      darcy_mass_eq_Bt_u hh hi hj]
    have hdot : dotProduct (darcyFlux N h i0 j0)
        ((darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0)) = 4992 := by
      unfold dotProduct
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hx_sum : ∑ i : Fin (N - 1), ∑ j : Fin N,
          darcyFlux N h i0 j0 (Sum.inl (i, j)) *
            (darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0) (Sum.inl (i, j)) = 2496 := by
        have hrew : ∀ (i : Fin (N - 1)) (j : Fin N),
            darcyFlux N h i0 j0 (Sum.inl (i, j)) *
              (darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0) (Sum.inl (i, j)) =
            (darcyW1D h i0 i.1 * (h * (darcyP1D i0 (i.1 + 1) - darcyP1D i0 i.1))) *
              darcyP1D j0 j.1 ^ 2 := by
          intro i j
          rw [darcyDiv_transpose_mulVec_x]
          simp only [darcyFlux, darcyPressure]; ring
        simp_rw [hrew, ← Finset.mul_sum, sum_darcyP1D_sq hj, ← Finset.sum_mul,
          sum_darcyW1D_jump hh hi]
        norm_num
      have hy_sum : ∑ i : Fin N, ∑ j : Fin (N - 1),
          darcyFlux N h i0 j0 (Sum.inr (i, j)) *
            (darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0) (Sum.inr (i, j)) = 2496 := by
        have hrew : ∀ (i : Fin N) (j : Fin (N - 1)),
            darcyFlux N h i0 j0 (Sum.inr (i, j)) *
              (darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0) (Sum.inr (i, j)) =
            darcyP1D i0 i.1 ^ 2 *
              (darcyW1D h j0 j.1 * (h * (darcyP1D j0 (j.1 + 1) - darcyP1D j0 j.1))) := by
          intro i j
          rw [darcyDiv_transpose_mulVec_y]
          simp only [darcyFlux, darcyPressure]; ring
        simp_rw [hrew, ← Finset.mul_sum, sum_darcyW1D_jump hh hj, ← Finset.sum_mul,
          sum_darcyP1D_sq hi]
        norm_num
      rw [hx_sum, hy_sum]; norm_num
    change (h⁻¹) ^ 2 * dotProduct (darcyFlux N h i0 j0)
      ((darcyDiv N h).transpose.mulVec (darcyPressure N i0 j0)) = (N : ℝ) ^ 2 * 4992
    rw [hdot]; dsimp only [h]; field_simp [hNr.ne']
  exact ⟨hy_orth, hz_eq, hy_norm, hz_norm⟩

private theorem shifted_pos_inv_exists {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hA : A.IsPositive) {J s : ℝ} (hJ : 0 < J) (hs : 0 < s)
    (hupper : ∀ x, inner ℝ (A x) x ≤ J * ‖x‖ ^ 2) :
    ∃ L : H →L[ℝ] H,
      (∀ x, (A + s • ContinuousLinearMap.id ℝ H) (L x) = x) ∧
      (∀ x, L ((A + s • ContinuousLinearMap.id ℝ H) x) = x) ∧
      L.IsSymmetric ∧ ‖L‖ ≤ s⁻¹ ∧
      (∀ x, ‖x‖ ^ 2 / (J + s) ≤ inner ℝ x (L x)) := by
  let T : H →L[ℝ] H := A + s • ContinuousLinearMap.id ℝ H
  have hTs : T.IsSymmetric := fun x y => by
    change inner ℝ (A x + s • x) y = inner ℝ x (A y + s • y)
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ (A x) y = inner ℝ x (A y) from hA.isSymmetric x y]
  have hTlow : ∀ x, s * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := fun x => by
    change s * ‖x‖ ^ 2 ≤ inner ℝ (A x + s • x) x
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hA.inner_nonneg_left x]
  have hTup : ∀ x, inner ℝ (T x) x ≤ (J + s) * ‖x‖ ^ 2 := fun x => by
    change inner ℝ (A x + s • x) x ≤ (J + s) * ‖x‖ ^ 2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hupper x]
  obtain ⟨hi, ho⟩ := coercive_bijective T hs hTlow
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
  let L : H →L[ℝ] H := E.symm.toContinuousLinearMap
  have hTL : ∀ x, T (L x) = x := E.apply_symm_apply
  have hLT : ∀ x, L (T x) = x := E.symm_apply_apply
  have hLs : L.IsSymmetric := fun x y => by
    calc inner ℝ (L x) y = inner ℝ (L x) (T (L y)) := by rw [hTL y]
      _ = inner ℝ (T (L x)) (L y) := (hTs (L x) (L y)).symm
      _ = inner ℝ x (L y) := by rw [hTL x]
  have hLnorm : ‖L‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound L (inv_nonneg.mpr hs.le) (fun x => ?_)
    have h1 := hTlow (L x)
    rw [hTL x] at h1
    have hcs : inner ℝ x (L x) ≤ ‖x‖ * ‖L x‖ := real_inner_le_norm x (L x)
    by_cases hLx : ‖L x‖ = 0
    · rw [hLx]; positivity
    · have hpos : 0 < ‖L x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLx)
      have h2 : s * ‖L x‖ ≤ ‖x‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith
  have hLlow : ∀ x, ‖x‖ ^ 2 / (J + s) ≤ inner ℝ x (L x) := fun x => by
    have ha : 0 < J + s := by linarith
    have hpos := (mul_nonneg hs.le (sq_nonneg _)).trans (hTlow (L x - (1 / (J + s)) • x))
    rw [form_sub T hTs, hTL, real_inner_self_eq_norm_sq] at hpos
    have hup := mul_le_mul_of_nonneg_left (hTup x) (sq_nonneg (1 / (J + s)))
    have hid : (1 / (J + s)) ^ 2 * ((J + s) * ‖x‖ ^ 2) = ‖x‖ ^ 2 / (J + s) := by field_simp [ha.ne']
    rw [hid] at hup
    simp only [div_eq_mul_inv] at hpos hup ⊢
    linarith
  exact ⟨L, hTL, hLT, hLs, hLnorm, hLlow⟩

private theorem sym_fin_zero_eigenvector {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (Hδ : W →L[ℝ] W) (hHδ_sym : Hδ.IsSymmetric)
    (u₀ : W) (hu₀_norm : ‖u₀‖ = 1)
    (hφ_δ : rayleighLower Hδ (⊤ : Submodule ℝ W) = 0) :
    ∃ v₀ : W, v₀ ≠ 0 ∧ Hδ v₀ = 0 := by
  let e := hHδ_sym.eigenvectorBasis rfl
  let ev := hHδ_sym.eigenvalues rfl
  have hdim_pos : 0 < Module.finrank ℝ W := by
    have hne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨u₀, hne⟩
  have hev_nn : ∀ i : Fin (Module.finrank ℝ W), 0 ≤ ev i := by
    intro i
    have hei1 : ‖e i‖ = 1 := e.orthonormal.1 i
    have hglb := (rayleigh_lower_glb Hδ (⊤ : Submodule ℝ W) ⟨u₀, trivial⟩ hu₀_norm).1
      ⟨⟨e i, trivial⟩, hei1, rfl⟩
    have heig_v : Hδ (e i) = ev i • e i := hHδ_sym.apply_eigenvectorBasis rfl i
    have heig : inner ℝ (Hδ (e i)) (e i) = ev i := by
      rw [heig_v, real_inner_smul_left, real_inner_self_eq_norm_sq, hei1, one_pow, mul_one]
    linarith
  have hex_zero : ∃ i : Fin (Module.finrank ℝ W), ev i = 0 := by
    by_contra hno
    push Not at hno
    have hpos_all : ∀ i : Fin (Module.finrank ℝ W), 0 < ev i := fun i =>
      lt_of_le_of_ne (hev_nn i) (Ne.symm (hno i))
    have hne_u : (Finset.univ : Finset (Fin (Module.finrank ℝ W))).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hdim_pos)
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ ev hne_u
    have hmin_pos : 0 < ev i_min := hpos_all i_min
    have hlb : ev i_min ≤ rayleighLower Hδ (⊤ : Submodule ℝ W) := by
      apply (rayleigh_lower_glb Hδ (⊤ : Submodule ℝ W) ⟨u₀, trivial⟩ hu₀_norm).2
      rintro _ ⟨v, hv, rfl⟩
      have hdecomp : inner ℝ (Hδ v.1) v.1 = ∑ i, ev i * (e.repr v.1 i) ^ 2 := by
        have h1 : ∀ i, e.repr (Hδ v.1) i = ev i * e.repr v.1 i :=
          hHδ_sym.eigenvectorBasis_apply_self_apply rfl v.1
        have h2 : Hδ v.1 = ∑ i, (ev i * e.repr v.1 i) • e i := by
          rw [← e.sum_repr (Hδ v.1)]
          apply Finset.sum_congr rfl; intro i _; rw [h1 i]
        have h3 : v.1 = ∑ i, (e.repr v.1 i) • e i := (e.sum_repr v.1).symm
        calc inner ℝ (Hδ v.1) v.1
            = inner ℝ (∑ i, (ev i * e.repr v.1 i) • e i) (∑ j, (e.repr v.1 j) • e j) :=
              congrArg₂ (inner ℝ) h2 h3
          _ = ∑ i, inner ℝ ((ev i * e.repr v.1 i) • e i) (∑ j, (e.repr v.1 j) • e j) := sum_inner ..
          _ = ∑ i, ev i * (e.repr v.1 i) ^ 2 := by
              apply Finset.sum_congr rfl; intro i _
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
                  e.orthonormal.1 i, one_pow, mul_one]; ring
              · intro j _ hji
                rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hji.symm,
                  mul_zero, mul_zero]
              · intro hmem; exact (hmem (Finset.mem_univ i)).elim
      have hnorm_v : ∑ i, (e.repr v.1 i) ^ 2 = 1 := by
        have h1 : ‖e.repr v.1‖ ^ 2 = ‖v.1‖ ^ 2 := by rw [e.repr.norm_map v.1]
        rw [EuclideanSpace.norm_sq_eq] at h1
        have h2 : ‖v.1‖ = 1 := hv
        rw [h2, one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [hdecomp]
      calc ev i_min = ev i_min * ∑ i, (e.repr v.1 i) ^ 2 := by rw [hnorm_v, mul_one]
        _ = ∑ i, ev i_min * (e.repr v.1 i) ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ i, ev i * (e.repr v.1 i) ^ 2 := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hi_min i (Finset.mem_univ i)) (sq_nonneg _))
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_zero
  refine ⟨e i₀, ?_, ?_⟩
  · intro h0; have h1 : ‖e i₀‖ = 1 := e.orthonormal.1 i₀; rw [h0, norm_zero] at h1; norm_num at h1
  · have heig0 : Hδ (e i₀) = ev i₀ • e i₀ := hHδ_sym.apply_eigenvectorBasis rfl i₀
    rw [heig0, hi₀, zero_smul]

private theorem schur_rayleigh_continuousOn {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (V₀ : Submodule ℝ V)
    (u₀ : V₀) (hu₀_norm : ‖u₀‖ = 1)
    {s₁ s₂ : ℝ} (hs₁_pos : 0 < s₁)
    (L : {r : ℝ // 0 < r} → (H →L[ℝ] H))
    (hTL : ∀ s x, (A + s.1 • ContinuousLinearMap.id ℝ H) (L s x) = x)
    (hLT : ∀ s x, L s ((A + s.1 • ContinuousLinearMap.id ℝ H) x) = x)
    (hLnorm : ∀ s, ‖L s‖ ≤ s.1⁻¹) :
    ContinuousOn (fun r : ℝ =>
      if hr : 0 < r then
        rayleighLower
          (V₀.orthogonalProjectionOnto.comp (B.comp ((L ⟨r, hr⟩).comp (B.adjoint.comp V₀.subtypeL))) -
            r • ContinuousLinearMap.id ℝ V₀)
          (⊤ : Submodule ℝ V₀)
      else 0) (Set.Icc s₁ s₂) := by
  let ι : V₀ →L[ℝ] V := V₀.subtypeL
  let P0 : V →L[ℝ] V₀ := V₀.orthogonalProjectionOnto
  let Hschur : {r : ℝ // 0 < r} → (V₀ →L[ℝ] V₀) := fun s =>
    P0.comp (B.comp ((L s).comp (B.adjoint.comp ι))) - s.1 • ContinuousLinearMap.id ℝ V₀
  rw [Metric.continuousOn_iff]
  intro r₁ hr₁ ε hε
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hs₁_pos hr₁.1
  let Mlip : ℝ := ‖B‖ ^ 2 / s₁ ^ 2 + 1
  have hMlip : 0 < Mlip := by dsimp [Mlip]; positivity
  refine ⟨ε / Mlip, div_pos hε hMlip, fun r₂ hr₂ hdist => ?_⟩
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hs₁_pos hr₂.1
  rw [dite_eq_left hr₁_pos, dite_eq_left hr₂_pos]
  let p₁ : {r : ℝ // 0 < r} := ⟨r₁, hr₁_pos⟩
  let p₂ : {r : ℝ // 0 < r} := ⟨r₂, hr₂_pos⟩
  have hlip := rayleigh_lower_lipschitz (⊤ : Submodule ℝ V₀) ⟨u₀, trivial⟩ hu₀_norm
  have h1 := hlip.dist_le_mul (Hschur p₂) (Hschur p₁)
  simp only [NNReal.coe_one, one_mul] at h1
  have hres_id : L p₂ - L p₁ = (r₁ - r₂) • (L p₁).comp (L p₂) := by
    ext x
    have h1' : (A + r₁ • ContinuousLinearMap.id ℝ H) (L p₂ x - L p₁ x) =
        (r₁ - r₂) • L p₂ x := by
      rw [map_sub, hTL p₁ x]
      have h2' : A (L p₂ x) + r₂ • L p₂ x = x := hTL p₂ x
      have h3' : A (L p₂ x) + r₁ • L p₂ x - (A (L p₂ x) + r₂ • L p₂ x) = (r₁ - r₂) • L p₂ x := by
        rw [sub_smul]; abel
      change A (L p₂ x) + r₁ • L p₂ x - x = (r₁ - r₂) • L p₂ x
      rw [← h3', h2']
    have h2' := congrArg (L p₁) h1'
    rw [hLT p₁, ContinuousLinearMap.map_smul] at h2'
    exact h2'
  have hLdiff_norm : ‖L p₂ - L p₁‖ ≤ |r₂ - r₁| / s₁ ^ 2 := by
    rw [hres_id, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hcomp : ‖(L p₁).comp (L p₂)‖ ≤ s₁⁻¹ * s₁⁻¹ :=
      ((L p₁).opNorm_comp_le (L p₂)).trans
        (mul_le_mul ((hLnorm p₁).trans (inv_anti₀ hs₁_pos hr₁.1))
          ((hLnorm p₂).trans (inv_anti₀ hs₁_pos hr₂.1))
          (ContinuousLinearMap.opNorm_nonneg _) (inv_nonneg.mpr hs₁_pos.le))
    have hsq : s₁⁻¹ * s₁⁻¹ = (s₁ ^ 2)⁻¹ := by ring
    rw [hsq] at hcomp
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
  have hHdiff : dist (Hschur p₂) (Hschur p₁) ≤ Mlip * |r₂ - r₁| := by
    rw [dist_eq_norm (Hschur p₂) (Hschur p₁)]
    have hdecomp : Hschur p₂ - Hschur p₁ =
        P0.comp (B.comp ((L p₂ - L p₁).comp (B.adjoint.comp ι))) -
          (r₂ - r₁) • ContinuousLinearMap.id ℝ V₀ := by
      apply ContinuousLinearMap.ext; intro v; dsimp only [Hschur, p₁, p₂]
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, map_sub, sub_smul]
      abel
    rw [hdecomp]
    have hP0_le : ‖P0‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound P0 zero_le_one
        (fun v => (V₀.norm_starProjection_apply_le v).trans_eq (one_mul _).symm)
    have hι_le : ‖ι‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound ι zero_le_one (fun v => (one_mul ‖v‖).ge)
    have hBadj_eq : ‖B.adjoint‖ = ‖B‖ :=
      ContinuousLinearMap.adjoint.isometry.norm_map_of_map_zero (map_zero _) B
    have hterm1 : ‖P0.comp (B.comp ((L p₂ - L p₁).comp (B.adjoint.comp ι)))‖ ≤
        ‖B‖ ^ 2 * (|r₂ - r₁| / s₁ ^ 2) := by
      calc
        ‖P0.comp (B.comp ((L p₂ - L p₁).comp (B.adjoint.comp ι)))‖
          ≤ ‖P0‖ * ‖B.comp ((L p₂ - L p₁).comp (B.adjoint.comp ι))‖ := P0.opNorm_comp_le _
        _ ≤ 1 * (‖B‖ * ‖(L p₂ - L p₁).comp (B.adjoint.comp ι)‖) :=
            mul_le_mul hP0_le (B.opNorm_comp_le _) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ ≤ ‖B‖ * (‖L p₂ - L p₁‖ * ‖B.adjoint.comp ι‖) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left ((L p₂ - L p₁).opNorm_comp_le _) (norm_nonneg B)
        _ ≤ ‖B‖ * ((|r₂ - r₁| / s₁ ^ 2) * (‖B.adjoint‖ * ‖ι‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hLdiff_norm (B.adjoint.opNorm_comp_le ι)
                (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
              (norm_nonneg B)
        _ ≤ ‖B‖ * ((|r₂ - r₁| / s₁ ^ 2) * (‖B‖ * 1)) := by
            rw [hBadj_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hι_le (norm_nonneg B)) (by positivity))
              (norm_nonneg B)
        _ = ‖B‖ ^ 2 * (|r₂ - r₁| / s₁ ^ 2) := by ring
    have hterm2 : ‖(r₂ - r₁) • ContinuousLinearMap.id ℝ V₀‖ ≤ |r₂ - r₁| :=
      ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) (fun v => by
        change ‖(r₂ - r₁) • v‖ ≤ |r₂ - r₁| * ‖v‖
        rw [norm_smul, Real.norm_eq_abs])
    have htri := norm_sub_le (P0.comp (B.comp ((L p₂ - L p₁).comp (B.adjoint.comp ι))))
      ((r₂ - r₁) • ContinuousLinearMap.id ℝ V₀)
    dsimp only [Mlip]
    have halg : ‖B‖ ^ 2 * (|r₂ - r₁| / s₁ ^ 2) + |r₂ - r₁| =
        (‖B‖ ^ 2 / s₁ ^ 2 + 1) * |r₂ - r₁| := by ring
    linarith
  have hdist' : |r₂ - r₁| < ε / Mlip := by rwa [Real.dist_eq] at hdist
  have hmul : Mlip * |r₂ - r₁| < ε := by
    have := mul_lt_mul_of_pos_left hdist' hMlip
    rwa [mul_div_cancel₀ _ hMlip.ne'] at this
  linarith [h1.trans hHdiff]

/-- General finite-dimensional negative Schur upper bound from an eigen-witness `A z₀ = J z₀`
with `z₀ = B^* y₀ ≠ 0`, `y₀ ∈ N(B^*)ᗮ`, `C = ‖z₀‖² / ‖y₀‖²`: there exists an explicit nonzero
eigenvector `(x, v)` of `block A B` at a negative eigenvalue `-δ` satisfying
`2 b² / (J + √(J² + 4 b²)) ≤ δ ≤ 2 C / (J + √(J² + 4 C)) ≤ C / J`. -/
theorem neg_edge_upper_of_eigen_witness {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {b J : ℝ} (hb : 0 < b) (hJ : 0 < J)
    (hupper : ∀ x : H, inner ℝ (A x) x ≤ J * ‖x‖ ^ 2)
    (hB_adj : ∀ y ∈ B.adjoint.kerᗮ, b * ‖y‖ ≤ ‖B.adjoint y‖)
    {y₀ : V} (hy₀_mem : y₀ ∈ B.adjoint.kerᗮ) (hy₀_ne : y₀ ≠ 0)
    (hAz₀ : A (B.adjoint y₀) = J • B.adjoint y₀) :
    let C : ℝ := ‖B.adjoint y₀‖ ^ 2 / ‖y₀‖ ^ 2
    ∃ (δ : ℝ) (w : H × V),
      2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) ≤ δ ∧
      δ ≤ 2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ∧
      2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ≤ C / J ∧
      w ≠ 0 ∧ block A B w = (-δ) • w := by
  intro C
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  have hb_le_C : b ^ 2 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ (sq_pos_of_pos hy₀_pos)]
    have h1 := hB_adj y₀ hy₀_mem
    nlinarith [norm_nonneg (B.adjoint y₀), mul_nonneg hb.le hy₀_pos.le]
  have hC_pos : 0 < C := lt_of_lt_of_le (sq_pos_of_pos hb) hb_le_C
  let s₁ : ℝ := 2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2))
  let s₂ : ℝ := 2 * C / (J + Real.sqrt (J ^ 2 + 4 * C))
  have hs₁_spec := negative_endpoint (b := b) (M := J) hb hJ.le
  have hs₂_spec := negative_endpoint (b := Real.sqrt C) (M := J) (Real.sqrt_pos.mpr hC_pos) hJ.le
  have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC_pos.le
  have hs₁_pos : 0 < s₁ := by
    have h1 : J + Real.sqrt (J ^ 2 + 4 * b ^ 2) = Real.sqrt (J ^ 2 + 4 * b ^ 2) + J := add_comm _ _
    dsimp only [s₁]; rw [h1]; exact hs₁_spec.1
  have hs₁_eq : s₁ * (J + s₁) = b ^ 2 := by
    have h1 : J + Real.sqrt (J ^ 2 + 4 * b ^ 2) = Real.sqrt (J ^ 2 + 4 * b ^ 2) + J := add_comm _ _
    have h2 := hs₁_spec.2.1
    dsimp only [s₁]; rw [h1]; linarith
  have hs₂_pos : 0 < s₂ := by
    have h1 : J + Real.sqrt (J ^ 2 + 4 * C) = Real.sqrt (J ^ 2 + 4 * C) + J := add_comm _ _
    have h2 := hs₂_spec.1
    rw [hsqC] at h2
    dsimp only [s₂]; rw [h1]; exact h2
  have hs₂_eq : s₂ * (J + s₂) = C := by
    have h1 : J + Real.sqrt (J ^ 2 + 4 * C) = Real.sqrt (J ^ 2 + 4 * C) + J := add_comm _ _
    have h2 := hs₂_spec.2.1
    rw [hsqC] at h2
    dsimp only [s₂]; rw [h1]; linarith
  have hs₁_le_s₂ : s₁ ≤ s₂ := by
    by_contra hgt; push Not at hgt
    nlinarith [hs₁_pos, hs₂_pos, hs₁_eq, hs₂_eq, hb_le_C]
  have hs₂_le_CJ : s₂ ≤ C / J := by
    rw [le_div_iff₀ hJ]
    nlinarith [hs₂_pos, hs₂_eq]
  -- Define L_s = (A + s I)⁻¹ for s > 0 and reduced Schur operator H_s on V₀ = B.adjoint.kerᗮ
  let V₀ : Submodule ℝ V := B.adjoint.kerᗮ
  let u₀ : V₀ := ⟨‖y₀‖⁻¹ • y₀, V₀.smul_mem _ hy₀_mem⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖‖y₀‖⁻¹ • y₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀_pos), inv_mul_cancel₀ hy₀_pos.ne']
  choose L hTL hLT hLs hLnorm hLlow using fun s : {r : ℝ // 0 < r} =>
    shifted_pos_inv_exists A hA hJ s.2 hupper
  -- Reduced Schur operator H_s on V₀ for s > 0
  let ι : V₀ →L[ℝ] V := V₀.subtypeL
  let P0 : V →L[ℝ] V₀ := V₀.orthogonalProjectionOnto
  let Hschur : {r : ℝ // 0 < r} → (V₀ →L[ℝ] V₀) := fun s =>
    P0.comp (B.comp ((L s).comp (B.adjoint.comp ι))) - s.1 • ContinuousLinearMap.id ℝ V₀
  have hH_inner : ∀ (s : {r : ℝ // 0 < r}) (u v : V₀),
      inner ℝ (Hschur s u) v = inner ℝ (L s (B.adjoint u.1)) (B.adjoint v.1) - s.1 * inner ℝ u.1 v.1 := by
    intro s u v
    change inner ℝ (P0 (B (L s (B.adjoint u.1))) - s.1 • u) v = _
    rw [inner_sub_left, real_inner_smul_left]
    congr 1
    change inner ℝ (V₀.starProjection (B (L s (B.adjoint u.1)))) v.1 = _
    have horth := V₀.starProjection_inner_eq_zero (B (L s (B.adjoint u.1))) v.1 v.2
    rw [inner_sub_left] at horth
    have heq : inner ℝ (V₀.starProjection (B (L s (B.adjoint u.1)))) v.1 =
        inner ℝ (B (L s (B.adjoint u.1))) v.1 := by linarith
    rw [heq, ← B.adjoint_inner_right]
  have hH_sym : ∀ s : {r : ℝ // 0 < r}, (Hschur s).IsSymmetric := fun s u v => by
    change inner ℝ (Hschur s u) v = inner ℝ u (Hschur s v)
    rw [hH_inner s u v, real_inner_comm (Hschur s v) u, hH_inner s v u,
      real_inner_comm (B.adjoint u.1) (L s (B.adjoint v.1)),
      show inner ℝ (B.adjoint u.1) (L s (B.adjoint v.1)) =
          inner ℝ (L s (B.adjoint u.1)) (B.adjoint v.1) from (hLs s _ _).symm,
      real_inner_comm u.1 v.1]
  -- Scalar minimum Rayleigh quotient φ(s) = rayleighLower (Hschur s) ⊤ on [s₁, s₂]
  let φ : ℝ → ℝ := fun r =>
    if hr : 0 < r then rayleighLower (Hschur ⟨r, hr⟩) (⊤ : Submodule ℝ V₀) else 0
  have hφ_cont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    schur_rayleigh_continuousOn A B V₀ u₀ hu₀_norm hs₁_pos L hTL hLT hLnorm
  -- Sign at s₁: φ(s₁) ≥ 0
  have hφ_s₁ : 0 ≤ φ s₁ := by
    dsimp only [φ]; rw [dite_eq_left hs₁_pos]
    apply (rayleigh_lower_glb (Hschur ⟨s₁, hs₁_pos⟩) (⊤ : Submodule ℝ V₀) ⟨u₀, trivial⟩ hu₀_norm).2
    rintro _ ⟨v, hv, rfl⟩
    rw [hH_inner ⟨s₁, hs₁_pos⟩ v.1 v.1, real_inner_self_eq_norm_sq,
      show ‖v.1.1‖ = 1 from hv, one_pow, mul_one]
    have hlow := hLlow ⟨s₁, hs₁_pos⟩ (B.adjoint v.1.1)
    have hB_v : b ^ 2 ≤ ‖B.adjoint v.1.1‖ ^ 2 := by
      have h1 := hB_adj v.1.1 v.1.2
      rw [show ‖v.1.1‖ = 1 from hv, mul_one] at h1
      nlinarith [norm_nonneg (B.adjoint v.1.1)]
    have hdiv : b ^ 2 / (J + s₁) ≤ ‖B.adjoint v.1.1‖ ^ 2 / (J + s₁) :=
      div_le_div_of_nonneg_right hB_v (by linarith)
    have hs₁_div : s₁ = b ^ 2 / (J + s₁) := (eq_div_iff (by linarith : J + s₁ ≠ 0)).mpr hs₁_eq
    rw [real_inner_comm] at hlow
    linarith
  -- Sign at s₂: φ(s₂) ≤ 0 (evaluated at u₀ = y₀ / ‖y₀‖)
  have hφ_s₂ : φ s₂ ≤ 0 := by
    dsimp only [φ]; rw [dite_eq_left hs₂_pos]
    have hglb := (rayleigh_lower_glb (Hschur ⟨s₂, hs₂_pos⟩) (⊤ : Submodule ℝ V₀) ⟨u₀, trivial⟩ hu₀_norm).1
      ⟨⟨u₀, trivial⟩, hu₀_norm, rfl⟩
    have heval : inner ℝ (Hschur ⟨s₂, hs₂_pos⟩ u₀) u₀ = 0 := by
      rw [hH_inner ⟨s₂, hs₂_pos⟩ u₀ u₀, real_inner_self_eq_norm_sq,
        show ‖u₀.1‖ = 1 from hu₀_norm, one_pow, mul_one]
      have hTz₀ : (A + s₂ • ContinuousLinearMap.id ℝ H) (B.adjoint u₀.1) = (J + s₂) • B.adjoint u₀.1 := by
        have hAu : A (B.adjoint u₀.1) = J • B.adjoint u₀.1 := by
          change A (B.adjoint (‖y₀‖⁻¹ • y₀)) = J • B.adjoint (‖y₀‖⁻¹ • y₀)
          rw [map_smul, map_smul, hAz₀, smul_comm]
        change A (B.adjoint u₀.1) + s₂ • B.adjoint u₀.1 = (J + s₂) • B.adjoint u₀.1
        rw [hAu, add_smul]
      have hLz₀ : L ⟨s₂, hs₂_pos⟩ (B.adjoint u₀.1) = (J + s₂)⁻¹ • B.adjoint u₀.1 := by
        have h1 : B.adjoint u₀.1 = (J + s₂) • L ⟨s₂, hs₂_pos⟩ (B.adjoint u₀.1) := by
          have h0 : L ⟨s₂, hs₂_pos⟩ ((A + s₂ • ContinuousLinearMap.id ℝ H) (B.adjoint u₀.1)) =
              L ⟨s₂, hs₂_pos⟩ ((J + s₂) • B.adjoint u₀.1) :=
            congrArg (L ⟨s₂, hs₂_pos⟩) hTz₀
          rw [hLT ⟨s₂, hs₂_pos⟩] at h0
          exact h0.trans ((L ⟨s₂, hs₂_pos⟩).map_smul (J + s₂) (B.adjoint u₀.1))
        have hne : J + s₂ ≠ 0 := by linarith
        have h2 := congrArg ((J + s₂)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
        exact h2.symm
      rw [hLz₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hnorm_Bu : ‖B.adjoint u₀.1‖ ^ 2 = C := by
        change ‖B.adjoint (‖y₀‖⁻¹ • y₀)‖ ^ 2 = ‖B.adjoint y₀‖ ^ 2 / ‖y₀‖ ^ 2
        rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀_pos)]
        ring
      rw [hnorm_Bu]
      have hne : J + s₂ ≠ 0 := by linarith
      field_simp [hne]; linarith [hs₂_eq]
    linarith [hglb, heval]
  -- Apply IVT on [s₁, s₂] to locate δ with φ(δ) = 0
  obtain ⟨δ, hδ_mem, hφ_δ⟩ := intermediate_value_Icc' hs₁_le_s₂ hφ_cont ⟨hφ_s₂, hφ_s₁⟩
  have hδ_pos : 0 < δ := lt_of_lt_of_le hs₁_pos hδ_mem.1
  dsimp only [φ] at hφ_δ
  rw [dite_eq_left hδ_pos] at hφ_δ
  -- Finite-dimensional symmetric H_δ has an orthonormal eigenbasis with min eigenvalue = φ(δ) = 0
  let pδ : {r : ℝ // 0 < r} := ⟨δ, hδ_pos⟩
  let Hδ : V₀ →L[ℝ] V₀ := Hschur pδ
  obtain ⟨v₀, hv₀_ne_sub, hHδ_v₀⟩ := sym_fin_zero_eigenvector Hδ (hH_sym pδ) u₀ hu₀_norm hφ_δ
  have hv₀_ne : (v₀ : V) ≠ 0 := fun h0 => hv₀_ne_sub (Subtype.ext h0)
  -- Lift Hδ v₀ = 0 from V₀ to B (L pδ (B^* v₀)) = δ • v₀ in all of V
  have hBLB : B (L pδ (B.adjoint v₀.1)) = δ • v₀.1 := by
    apply sub_eq_zero.mp
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    let w1 : V := V₀.starProjection w
    let w2 : V := w - w1
    have hw1 : w1 ∈ V₀ := (V₀.orthogonalProjectionOnto w).property
    have hw2 : w2 ∈ B.adjoint.ker := by
      have h1 : w2 ∈ V₀ᗮ := Submodule.sub_starProjection_mem_orthogonal w
      dsimp only [V₀] at h1
      rwa [Submodule.orthogonal_orthogonal] at h1
    have hsplit : w = w1 + w2 := by dsimp only [w2]; abel
    rw [hsplit, inner_add_right]
    have hpart1 : inner ℝ (B (L pδ (B.adjoint v₀.1)) - δ • v₀.1) w1 = 0 := by
      have h1 := hH_inner pδ v₀ ⟨w1, hw1⟩
      rw [hHδ_v₀, inner_zero_left] at h1
      rw [inner_sub_left, real_inner_smul_left, ← B.adjoint_inner_right]
      linarith
    have hpart2 : inner ℝ (B (L pδ (B.adjoint v₀.1)) - δ • v₀.1) w2 = 0 := by
      rw [inner_sub_left, real_inner_smul_left, ← B.adjoint_inner_right]
      have hBw2 : B.adjoint w2 = 0 := hw2
      have hv0w2 : inner ℝ v₀.1 w2 = 0 := (real_inner_comm _ _).trans (v₀.2 w2 hw2)
      rw [hBw2, inner_zero_right, hv0w2, mul_zero, sub_zero]
    rw [hpart1, hpart2, add_zero]
  -- Explicit nonzero block eigenvector w = (-L pδ (B^* v₀), v₀) at eigenvalue -δ
  let x₀ : H := -(L pδ (B.adjoint v₀.1))
  refine ⟨δ, (x₀, v₀.1), hδ_mem.1, hδ_mem.2, hs₂_le_CJ, ?_, ?_⟩
  · intro h0; exact hv₀_ne (congrArg Prod.snd h0)
  · apply Prod.ext
    · change A x₀ + B.adjoint v₀.1 = (-δ) • x₀
      have hTL0 := hTL pδ (B.adjoint v₀.1)
      change A (L pδ (B.adjoint v₀.1)) + δ • L pδ (B.adjoint v₀.1) = B.adjoint v₀.1 at hTL0
      calc A x₀ + B.adjoint v₀.1
          = -A (L pδ (B.adjoint v₀.1)) + (A (L pδ (B.adjoint v₀.1)) + δ • L pδ (B.adjoint v₀.1)) := by
            dsimp only [x₀]; rw [map_neg, hTL0]
        _ = δ • L pδ (B.adjoint v₀.1) := by abel
        _ = (-δ) • x₀ := by dsimp only [x₀]; rw [neg_smul, smul_neg, neg_neg]
    · change B x₀ = (-δ) • v₀.1
      dsimp only [x₀]
      rw [map_neg, hBLB, neg_smul]

/-- Concrete fixed-mesh Darcy `O(J^{-1})` negative-edge upper bound for `N = 12` (`C_12 = 1404 / 5`)
and `N = 16` (`C_16 = 1277952 / 2623`): for every `J ≥ 1`, there exists an explicit negative
eigenvalue `-δ` of `K_h` satisfying `2 b² / (J + √(J² + 4 b²)) ≤ δ ≤ C_N / J`. -/
theorem darcy_N12_neg_edge_decay {J b : ℝ} (hJ : 1 ≤ J) (hb : 0 < b)
    (hupper : ∀ x, inner ℝ (darcyAh 12 (1 / 12) (darcyEta 12 0 J) x) x ≤ J * ‖x‖ ^ 2)
    (hB_adj : ∀ y ∈ (darcyBh 12 (1 / 12)).adjoint.kerᗮ, b * ‖y‖ ≤ ‖(darcyBh 12 (1 / 12)).adjoint y‖) :
    ∃ (δ : ℝ) (w : EuclideanSpace ℝ (DarcyFlux 12) × EuclideanSpace ℝ (DarcyCell 12)),
      2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) ≤ δ ∧
      δ ≤ (1404 / 5 : ℝ) / J ∧
      w ≠ 0 ∧ block (darcyAh 12 (1 / 12) (darcyEta 12 0 J)) (darcyBh 12 (1 / 12)) w = (-δ) • w := by
  have hJ0 : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hnorms := darcy_stiff_witness_norms (N := 12) (i0 := 7) (j0 := 7) (by omega) (by omega)
  let uConst : EuclideanSpace ℝ (DarcyCell 12) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let uVec : EuclideanSpace ℝ (DarcyCell 12) := WithLp.toLp 2 (darcyPressure 12 7 7)
  let yVec : EuclideanSpace ℝ (DarcyCell 12) := uVec - (144 / (12 : ℝ) ^ 2) • uConst
  have hy_mem : yVec ∈ (darcyBh 12 (1 / 12)).adjoint.kerᗮ := hnorms.1
  have hy_norm : ‖yVec‖ ^ 2 = 2560 := by
    have h1 : ‖yVec‖ ^ 2 = 2704 - 20736 / (12 : ℝ) ^ 2 := by simpa [yVec, uVec, uConst] using hnorms.2.2.1
    linarith [show (2704 : ℝ) - 20736 / (12 : ℝ) ^ 2 = 2560 by norm_num]
  have hy_ne : yVec ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hz_norm : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 = 718848 := by
    have h1 : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 = (12 : ℝ) ^ 2 * 4992 := by
      simpa [yVec, uVec, uConst] using hnorms.2.2.2
    linarith [show (12 : ℝ) ^ 2 * 4992 = 718848 by norm_num]
  have hAz : darcyAh 12 (1 / 12) (darcyEta 12 0 J) ((darcyBh 12 (1 / 12)).adjoint yVec) =
      J • (darcyBh 12 (1 / 12)).adjoint yVec := by
    have heq : (darcyBh 12 (1 / 12)).adjoint yVec = (darcyBh 12 (1 / 12)).adjoint uVec := hnorms.2.1
    rw [heq]
    exact (darcy_orthonormalized_eigen (N := 12) (i0 := 7) (j0 := 7) (by norm_num) (by omega)
      (by omega) (darcyEta_N12_stiff 0 J)).2.2.2
  obtain ⟨δ, w, hlo, hhi1, hhi2, hw_ne, hblock⟩ :=
    neg_edge_upper_of_eigen_witness (darcyAh 12 (1 / 12) (darcyEta 12 0 J)) (darcyBh 12 (1 / 12))
      (darcyAh_isPositive 12 (1 / 12) (darcyEta_nonneg le_rfl hJ0.le)) hb hJ0 hupper hB_adj
      hy_mem hy_ne hAz
  have hC : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 / ‖yVec‖ ^ 2 = 1404 / 5 := by
    rw [hz_norm, hy_norm]; norm_num
  rw [hC] at hhi1 hhi2
  exact ⟨δ, w, hlo, hhi1.trans hhi2, hw_ne, hblock⟩

theorem darcy_N16_neg_edge_decay {J b : ℝ} (hJ : 1 ≤ J) (hb : 0 < b)
    (hupper : ∀ x, inner ℝ (darcyAh 16 (1 / 16) (darcyEta 16 0 J) x) x ≤ J * ‖x‖ ^ 2)
    (hB_adj : ∀ y ∈ (darcyBh 16 (1 / 16)).adjoint.kerᗮ, b * ‖y‖ ≤ ‖(darcyBh 16 (1 / 16)).adjoint y‖) :
    ∃ (δ : ℝ) (w : EuclideanSpace ℝ (DarcyFlux 16) × EuclideanSpace ℝ (DarcyCell 16)),
      2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) ≤ δ ∧
      δ ≤ (1277952 / 2623 : ℝ) / J ∧
      w ≠ 0 ∧ block (darcyAh 16 (1 / 16) (darcyEta 16 0 J)) (darcyBh 16 (1 / 16)) w = (-δ) • w := by
  have hJ0 : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hnorms := darcy_stiff_witness_norms (N := 16) (i0 := 10) (j0 := 10) (by omega) (by omega)
  let uConst : EuclideanSpace ℝ (DarcyCell 16) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let uVec : EuclideanSpace ℝ (DarcyCell 16) := WithLp.toLp 2 (darcyPressure 16 10 10)
  let yVec : EuclideanSpace ℝ (DarcyCell 16) := uVec - (144 / (16 : ℝ) ^ 2) • uConst
  have hy_mem : yVec ∈ (darcyBh 16 (1 / 16)).adjoint.kerᗮ := hnorms.1
  have hy_norm : ‖yVec‖ ^ 2 = 2623 := by
    have h1 : ‖yVec‖ ^ 2 = 2704 - 20736 / (16 : ℝ) ^ 2 := by simpa [yVec, uVec, uConst] using hnorms.2.2.1
    linarith [show (2704 : ℝ) - 20736 / (16 : ℝ) ^ 2 = 2623 by norm_num]
  have hy_ne : yVec ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hz_norm : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 = 1277952 := by
    have h1 : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 = (16 : ℝ) ^ 2 * 4992 := by
      simpa [yVec, uVec, uConst] using hnorms.2.2.2
    linarith [show (16 : ℝ) ^ 2 * 4992 = 1277952 by norm_num]
  have hAz : darcyAh 16 (1 / 16) (darcyEta 16 0 J) ((darcyBh 16 (1 / 16)).adjoint yVec) =
      J • (darcyBh 16 (1 / 16)).adjoint yVec := by
    have heq : (darcyBh 16 (1 / 16)).adjoint yVec = (darcyBh 16 (1 / 16)).adjoint uVec := hnorms.2.1
    rw [heq]
    exact (darcy_orthonormalized_eigen (N := 16) (i0 := 10) (j0 := 10) (by norm_num) (by omega)
      (by omega) (darcyEta_N16_stiff 0 J)).2.2.2
  obtain ⟨δ, w, hlo, hhi1, hhi2, hw_ne, hblock⟩ :=
    neg_edge_upper_of_eigen_witness (darcyAh 16 (1 / 16) (darcyEta 16 0 J)) (darcyBh 16 (1 / 16))
      (darcyAh_isPositive 16 (1 / 16) (darcyEta_nonneg le_rfl hJ0.le)) hb hJ0 hupper hB_adj
      hy_mem hy_ne hAz
  have hC : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 / ‖yVec‖ ^ 2 = 1277952 / 2623 := by
    rw [hz_norm, hy_norm]
  rw [hC] at hhi1 hhi2
  exact ⟨δ, w, hlo, hhi1.trans hhi2, hw_ne, hblock⟩

/-- Inverse-norm crossover algebra: once `J > C / δ_+`, the negative edge `δ_- ∈ [d_-(J, b), C/J]`
satisfies `δ_- < δ_+`, so `1 / min(δ_+, δ_-) = 1 / δ_- ∈ [J / C, (J + √(J² + 4 b²)) / (2 b²)]`. -/
theorem darcy_crossover_inverse_bound {J b C δ_pos δ_neg : ℝ}
    (hJ : 0 < J) (hb : 0 < b) (_hC : 0 < C) (hdp : 0 < δ_pos)
    (hlo : 2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) ≤ δ_neg)
    (hhi : δ_neg ≤ C / J) (hcross : C / δ_pos < J) :
    δ_neg < δ_pos ∧
    J / C ≤ (min δ_pos δ_neg)⁻¹ ∧
    (min δ_pos δ_neg)⁻¹ ≤ (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) / (2 * b ^ 2) := by
  have hdn_pos : 0 < δ_neg := lt_of_lt_of_le (by positivity) hlo
  have hCJ_lt : C / J < δ_pos := by
    rw [div_lt_iff₀ hJ]
    have h1 := (div_lt_iff₀ hdp).mp hcross
    linarith
  have hlt : δ_neg < δ_pos := lt_of_le_of_lt hhi hCJ_lt
  rw [min_eq_right hlt.le]
  refine ⟨hlt, ?_, ?_⟩
  · have h1 := inv_anti₀ hdn_pos hhi
    rwa [inv_div] at h1
  · have h1 := inv_anti₀ (by positivity : 0 < 2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2))) hlo
    rwa [inv_div] at h1

/-! ### 8. Unconditional Darcy positive-edge monotonicity, quadratic-form negative witness,
four-identity block Moore–Penrose norm, and linear inverse-norm growth (Proposition 6.1) -/

/-- Cellwise weighted order is preserved in mass-orthonormal Darcy coordinates. -/
theorem darcy_form_comparison {N : ℕ} (h : ℝ) {η θ : DarcyCell N → ℝ} {a : ℝ}
    (hc : ∀ c, η c ≤ a * θ c) (x : EuclideanSpace ℝ (DarcyFlux N)) :
    inner ℝ (darcyAh N h η x) x ≤ a * inner ℝ (darcyAh N h θ x) x := by
  let T := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have ht : ∀ y z, inner ℝ (T y) z = inner ℝ y (T z) := posInvSqrt_isSymmetric _ _
  change inner ℝ (T (darcyStiffCLM N h η (T x))) x ≤
    a * inner ℝ (T (darcyStiffCLM N h θ (T x))) x
  rw [ht, ht, darcyStiffCLM, darcyStiffCLM, matCLM_inner, matCLM_inner,
    darcyStiff_quad, darcyStiff_quad, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc c) (darcyCellMass_quad_nonneg N h c _)

/-- Unit cell weights give the identity in mass-orthonormal coordinates. -/
theorem darcy_uniform_identity {N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (DarcyFlux N)) :
    darcyAh N h (fun _ => 1) x = x := by
  let S := posSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  let T := posInvSqrt (darcyMassCLM N h) (darcyMassCLM_isPositive N h)
  have hS : S.comp S = darcyMassCLM N h := posSqrt_comp_self _ _
  have hST : S.comp T = ContinuousLinearMap.id ℝ _ :=
    posSqrt_comp_posInvSqrt _ (darcyMassCLM_strict_pos N hh)
  have hTS : T.comp S = ContinuousLinearMap.id ℝ _ :=
    posInvSqrt_comp_posSqrt _ (darcyMassCLM_strict_pos N hh)
  have hSTx : S (T x) = x := congrArg (fun f : _ →L[ℝ] _ => f x) hST
  have hTSx : T (S x) = x := congrArg (fun f : _ →L[ℝ] _ => f x) hTS
  change T (darcyMassCLM N h (T x)) = x
  rw [← hS, comp_apply, hSTx, hTSx]

/-- For the three-zone Darcy coefficient (`ε = 0`, `J ≥ 1`), `A_h(1) ≤ A_h(J) ≤ J A_h(1)` and
`A_h(J) ≤ J I`. -/
theorem darcy_form_sandwich {N : ℕ} {h J : ℝ} (hh : h ≠ 0) (hJ : 1 ≤ J)
    (x : EuclideanSpace ℝ (DarcyFlux N)) :
    inner ℝ (darcyAh N h (darcyEta N 0 1) x) x ≤ inner ℝ (darcyAh N h (darcyEta N 0 J) x) x ∧
    inner ℝ (darcyAh N h (darcyEta N 0 J) x) x ≤ J * inner ℝ (darcyAh N h (darcyEta N 0 1) x) x ∧
    inner ℝ (darcyAh N h (darcyEta N 0 J) x) x ≤ J * ‖x‖ ^ 2 := by
  have hc (c : DarcyCell N) :
      darcyEta N 0 1 c ≤ 1 * darcyEta N 0 J c ∧
      darcyEta N 0 J c ≤ J * darcyEta N 0 1 c ∧
      darcyEta N 0 J c ≤ J * 1 := by
    unfold darcyEta
    dsimp only
    split_ifs <;> constructor <;> first | linarith | constructor <;> linarith
  refine ⟨?_, darcy_form_comparison h (fun c => (hc c).2.1) x, ?_⟩
  · simpa only [one_mul] using darcy_form_comparison h (fun c => (hc c).1) x
  · have e := darcy_form_comparison h (θ := fun _ => 1) (fun c => (hc c).2.2) x
    rw [darcy_uniform_identity hh, real_inner_self_eq_norm_sq] at e
    exact e

/-- The stiffness kernel is independent of `J ≥ 1`. -/
theorem darcy_ker_fixed {N : ℕ} {h J : ℝ} (hh : h ≠ 0) (hJ : 1 ≤ J) :
    (darcyAh N h (darcyEta N 0 J)).ker = (darcyAh N h (darcyEta N 0 1)).ker := by
  have hA := darcyAh_isPositive N h (darcyEta_nonneg (N := N) (le_refl 0) (zero_le_one.trans hJ))
  have hB := darcyAh_isPositive N h (darcyEta_nonneg (N := N) (le_refl 0) zero_le_one)
  ext x
  obtain ⟨hlo, hup, _⟩ := darcy_form_sandwich hh hJ x
  constructor
  · intro hx
    have he := (zero_energy_iff _ hA x).mpr hx
    exact (zero_energy_iff _ hB x).mp (le_antisymm (hlo.trans he.le) (hB.inner_nonneg_left x))
  · intro hx
    have he := (zero_energy_iff _ hB x).mpr hx
    rw [he, mul_zero] at hup
    exact (zero_energy_iff _ hA x).mp (le_antisymm hup (hA.inner_nonneg_left x))

section DarcySpectralMonotonicity

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem positive_feasible_shift (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (hk : ∀ x, A x = 0 → B x = 0 → x = 0) :
    ∃ s > 0, ∀ x, 0 ≤ energy A B s x := by
  let T := A + B.adjoint.comp B
  have hform (x : H) : inner ℝ (T x) x = inner ℝ (A x) x + ‖B x‖ ^ 2 := by
    simp only [T, add_apply, comp_apply, inner_add_left, adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hT : T.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      change inner ℝ (T x) y = inner ℝ x (T y)
      simp only [T, add_apply, comp_apply, inner_add_left, inner_add_right,
        adjoint_inner_left, adjoint_inner_right]
      rw [show inner ℝ (A x) y = inner ℝ x (A y) from ha.isSymmetric x y]
    · intro x
      change 0 ≤ inner ℝ (T x) x
      rw [hform]
      exact add_nonneg (ha.inner_nonneg_left x) (sq_nonneg _)
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change T x = 0 at hx
    have hq := hform x
    rw [hx, inner_zero_left] at hq
    apply hk
    · apply (zero_energy_iff A ha x).mp
      linarith [sq_nonneg ‖B x‖, ha.inner_nonneg_left x]
    · apply norm_eq_zero.mp
      nlinarith [ha.inner_nonneg_left x]
  have hsur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hinj
  obtain ⟨δ, hδ, hc⟩ := (positive_bijective_iff_coercive T hT).mp ⟨hinj, hsur⟩
  let s := min 1 δ
  have hs : 0 < s := lt_min zero_lt_one hδ
  refine ⟨s, hs, ?_⟩
  intro x
  have hl := hc x
  rw [hform] at hl
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hsδ : s ≤ δ := min_le_right _ _
  unfold energy
  nlinarith only [mul_le_mul_of_nonneg_left hl hs.le,
    mul_le_mul_of_nonneg_right hs₁ (sq_nonneg ‖B x‖),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsδ hs.le) (sq_nonneg ‖x‖)]

private theorem reduced_pencil_energy (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (s : ℝ) (x : primalSpace A B) :
    energy (reducedA A B) (reducedB A B) s x = energy A B s (x : H) := by
  obtain ⟨hAx, hBx, _⟩ := reduction_action A B ha.isSymmetric x 0
  change s * inner ℝ ((reducedA A B x) : H) (x : H) + ‖((reducedB A B x) : V)‖ ^ 2 -
    s ^ 2 * ‖(x : H)‖ ^ 2 = _
  rw [hAx, hBx]
  rfl

private theorem primal_unit_of_nonzero (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (hB : B ≠ 0) : ∃ v : primalSpace A B, ‖v‖ = 1 := by
  have hne : ∃ y, B.adjoint y ≠ 0 := by
    by_contra! he
    apply hB
    have hadj : B.adjoint = 0 := ContinuousLinearMap.ext he
    rw [← adjoint_adjoint B, hadj, map_zero]
  obtain ⟨y, hy⟩ := hne
  let w : primalSpace A B := ⟨B.adjoint y, (original_ranges A B ha.isSymmetric 0 y).2.2⟩
  have hw : w ≠ 0 := fun he => hy (congrArg Subtype.val he)
  exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw⟩

/-- Variational characterization of the least positive spectral value on the reduced primal space. -/
theorem positive_edge_variational (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (ha : A.IsPositive) (hB : B ≠ 0) :
    ∃ p > 0, IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} p ∧
      IsGreatest {s : ℝ | 0 < s ∧ ∀ x ∈ primalSpace A B, 0 ≤ energy A B s x} p := by
  let C := reducedA A B
  let D := reducedB A B
  have hc : C.IsPositive := load_compression_positive A ha (primalSpace A B)
  have hker (x : primalSpace A B) (hx : C x = 0) (hy : D x = 0) : x = 0 := by
    have hact := reduction_action A B ha.isSymmetric x 0
    have hax : A (x : H) = 0 := hact.1.symm.trans (congrArg Subtype.val hx)
    have hbx : B (x : H) = 0 := hact.2.1.symm.trans (congrArg Subtype.val hy)
    have hz : inner ℝ (x : H) (x : H) = 0 := x.property x ⟨hax, hbx⟩
    exact Subtype.ext (inner_self_eq_zero.mp hz)
  obtain ⟨s₀, hs₀, he⟩ := positive_feasible_shift C D hc hker
  obtain ⟨v, hv⟩ := primal_unit_of_nonzero A B ha hB
  have hm := benchmark_max C D hv hs₀ he
  obtain ⟨hmem, hex⟩ := benchmark_spectral C D D hc hv hs₀ he (fun _ => le_rfl)
  have hp : 0 < bound C D := hm.1.1
  refine ⟨bound C D, hp, ⟨⟨hp, (nonzero_reduction A B ha.isSymmetric hp.ne').mpr hmem⟩, ?_⟩,
    ⟨⟨hp, ?_⟩, ?_⟩⟩
  · rintro s ⟨hs, hspec⟩
    exact le_of_not_gt fun hlt =>
      hex s hs hlt ((nonzero_reduction A B ha.isSymmetric hs.ne').mp hspec)
  · intro x hx
    exact (reduced_pencil_energy A B ha _ ⟨x, hx⟩) ▸ hm.1.2 ⟨x, hx⟩
  · rintro s ⟨hs, hen⟩
    apply hm.2
    refine ⟨hs, ?_⟩
    intro x
    exact (reduced_pencil_energy A B ha s x).symm ▸ hen x x.property

/-- Increasing the leading form with a fixed kernel cannot lower the least positive spectral value. -/
theorem positive_edge_mono (A₁ A₂ : H →L[ℝ] H) (B : H →L[ℝ] V)
    (h₁ : A₁.IsPositive) (h₂ : A₂.IsPositive) (hker : A₂.ker = A₁.ker)
    (hmono : ∀ x, inner ℝ (A₁ x) x ≤ inner ℝ (A₂ x) x) (hB : B ≠ 0) :
    ∃ p > 0, IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A₁ B)} p ∧
      ∀ s > 0, s ∈ spectrum ℝ (block A₂ B) → p ≤ s := by
  obtain ⟨p, hp, hl₁, hg₁⟩ := positive_edge_variational A₁ B h₁ hB
  obtain ⟨q, _, hl₂, hg₂⟩ := positive_edge_variational A₂ B h₂ hB
  have hpq : p ≤ q := by
    apply hg₂.2
    refine ⟨hp, ?_⟩
    intro x hx
    have hx₁ : x ∈ primalSpace A₁ B := by simpa only [primalSpace, hker] using hx
    apply (hg₁.1.2 x hx₁).trans
    unfold energy
    linarith only [mul_le_mul_of_nonneg_left (hmono x) hp.le]
  exact ⟨p, hp, hl₁, fun _ hs hspec => hpq.trans (hl₂.2 ⟨hs, hspec⟩)⟩

/-- Finite-dimensional positive saddle blocks are automatically bijective on the reduced product. -/
theorem reduced_finite_bijective (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive) :
    Function.Bijective (block (reducedA A B) (reducedB A B)) := by
  let C := reducedA A B
  let D := reducedB A B
  have hc : C.IsPositive := load_compression_positive A ha (primalSpace A B)
  have hi : Function.Injective (block C D) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, y⟩ hxy
    change (C x + D.adjoint y, D x) = (0, 0) at hxy
    obtain ⟨hcx, hdx, hdy⟩ := (saddle_kernel C D hc x y).mp (Prod.mk.inj hxy)
    have hact := reduction_action A B ha.isSymmetric x y
    have hax : A (x : H) = 0 := hact.1.symm.trans (congrArg Subtype.val hcx)
    have hbx : B (x : H) = 0 := hact.2.1.symm.trans (congrArg Subtype.val hdx)
    have hby : B.adjoint (y : V) = 0 := hact.2.2.symm.trans (congrArg Subtype.val hdy)
    have hx : inner ℝ (x : H) (x : H) = 0 := x.property x ⟨hax, hbx⟩
    have hy : inner ℝ (y : V) (y : V) = 0 := y.property y hby
    exact Prod.ext (Subtype.ext (inner_self_eq_zero.mp hx))
      (Subtype.ext (inner_self_eq_zero.mp hy))
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (block C D).toLinearMap)).mp hi⟩

/-- Quadratic-form polynomial test: a nonzero image `T x ≠ 0` with `‖T x‖² + t ⟨T x, x⟩ ≤ 0`
forces a negative spectral value of `T` in `[-t, 0)`. -/
theorem negative_edge_polynomial_test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) (hT : T.IsSymmetric) {t : ℝ} (ht : 0 ≤ t)
    (x : E) (hne : T x ≠ 0)
    (hq : inner ℝ (T x) (T x) + t * inner ℝ (T x) x ≤ 0) :
    ∃ s : ℝ, 0 < s ∧ -s ∈ spectrum ℝ T ∧ s ≤ t := by
  let e := hT.eigenvectorBasis rfl
  let lam := hT.eigenvalues rfl
  let c := fun i => e.repr x i
  have hc (i) : e.repr (T x) i = lam i * c i :=
    hT.eigenvectorBasis_apply_self_apply rfl x i
  have hsum :
      ∑ i, (lam i * (lam i + t)) * (c i) ^ 2 =
        inner ℝ (T x) (T x) + t * inner ℝ (T x) x := by
    rw [← e.sum_inner_mul_inner (T x) (T x), ← e.sum_inner_mul_inner (T x) x,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (e i) (T x), ← e.repr_apply_apply, ← e.repr_apply_apply, hc]
    dsimp [c]
    ring
  obtain ⟨j, hj⟩ : ∃ i, lam i * c i ≠ 0 := by
    by_contra! hz
    apply hne
    apply e.repr.injective
    ext i
    simp only [hc, hz, map_zero, PiLp.zero_apply]
  by_contra! he
  have hp (i) (hi : lam i ≠ 0) : 0 < lam i * (lam i + t) := by
    have hs : lam i ∈ spectrum ℝ T := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact (hT.hasEigenvalue_eigenvalues rfl i).mem_spectrum
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · have hl := he (-lam i) (neg_pos.mpr hneg) (by simpa only [neg_neg] using hs)
      exact mul_pos_of_neg_of_neg hneg (by linarith)
    · exact mul_pos hpos (by linarith)
  have hpos : 0 < ∑ i, (lam i * (lam i + t)) * (c i) ^ 2 := by
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : lam i = 0
      · simp [hi]
      exact mul_nonneg (hp i hi).le (sq_nonneg _)
    · exact ⟨j, Finset.mem_univ _, mul_pos (hp j (left_ne_zero_of_mul hj))
        (sq_pos_of_ne_zero (right_ne_zero_of_mul hj))⟩
  exact (not_lt_of_ge hq) (hsum ▸ hpos)

/-- Compatibility lift: every multiplier right-hand side `y ∈ ker(B*)ᗮ` lies in `range(K)`. -/
theorem negative_edge_lift (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (y : V) (hy : y ∈ B.adjoint.kerᗮ) :
    ∃ (x : H) (p : V), A x + B.adjoint p = 0 ∧ B x = y := by
  let T := hilbertBlock A B
  have hT : T.IsSymmetric := hilbertBlock_symmetric A B hA.isSymmetric
  let r : WithLp 2 (H × V) := WithLp.toLp 2 (0, y)
  have hr : r ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : T w = 0 := hw
    have hker := (saddle_kernel A B hA w.fst w.snd).mp
      ⟨congrArg (fun q : WithLp 2 (H × V) => q.fst) hw',
       congrArg (fun q : WithLp 2 (H × V) => q.snd) hw'⟩
    change inner ℝ w.fst (0 : H) + inner ℝ w.snd y = 0
    rw [inner_zero_right, zero_add]
    exact (Submodule.mem_orthogonal _ _).mp hy _ hker.2.2
  rw [T.orthogonal_ker, hT.clm_adjoint_eq,
      (Submodule.isClosed_of_finiteDimensional T.range).submodule_topologicalClosure_eq] at hr
  obtain ⟨w, hw⟩ := hr
  exact ⟨w.fst, w.snd, congrArg (fun q : WithLp 2 (H × V) => q.fst) hw,
    congrArg (fun q : WithLp 2 (H × V) => q.snd) hw⟩

/-- Elementary quadratic-form negative-eigenvalue witness on the original singular saddle block:
for `z = B* y` with `A z = J z` and `‖z‖² = C ‖y‖²`, some `-s ∈ spec(K)` obeys `s (J + s) ≤ C`. -/
theorem negative_edge_witness (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) {J C : ℝ} (hJ : 1 ≤ J) (hC : 0 < C)
    (y : V) (hy : y ∈ B.adjoint.kerᗮ) (hy0 : y ≠ 0)
    (hz : A (B.adjoint y) = J • B.adjoint y)
    (hZ : ‖B.adjoint y‖ ^ 2 = C * ‖y‖ ^ 2) :
    ∃ s : ℝ, 0 < s ∧ -s ∈ spectrum ℝ (block A B) ∧ s * (J + s) ≤ C := by
  obtain ⟨x, p, hxp, hxy⟩ := negative_edge_lift A B hA y hy
  let z := B.adjoint y
  have hzx : inner ℝ z x = ‖y‖ ^ 2 := by
    rw [show z = B.adjoint y from rfl, adjoint_inner_left, hxy, real_inner_self_eq_norm_sq]
  have hzz : inner ℝ z z = C * ‖y‖ ^ 2 := (real_inner_self_eq_norm_sq _).trans hZ
  have hpy : inner ℝ y p = -inner ℝ (A x) x := by
    have h := congrArg (fun w => inner ℝ w x) hxp
    simp only [inner_add_left, adjoint_inner_left, hxy, inner_zero_left] at h
    rw [real_inner_comm]
    linarith
  have hbound : J * ‖y‖ ^ 2 ≤ C * inner ℝ (A x) x := by
    have h := hA.inner_nonneg_left (C • x - z)
    have haz : A z = J • z := hz
    have hax : inner ℝ (A x) z = J * ‖y‖ ^ 2 := by
      rw [show inner ℝ (A x) z = inner ℝ x (A z) from hA.isSymmetric _ _,
          haz, real_inner_smul_right, real_inner_comm z, hzx]
    simp only [map_sub, map_smul, haz, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hax, hzx, hzz] at h
    apply le_of_mul_le_mul_left _ hC
    linarith
  let t := (Real.sqrt (J ^ 2 + 4 * C) - J) / 2
  have ht : 0 < t := by
    have : J < Real.sqrt (J ^ 2 + 4 * C) := Real.lt_sqrt_of_sq_lt (by linarith)
    dsimp [t]
    linarith
  have htC : t * (J + t) = C := by
    dsimp [t]
    nlinarith only [Real.sq_sqrt (show 0 ≤ J ^ 2 + 4 * C by positivity)]
  let u : WithLp 2 (H × V) := WithLp.toLp 2 (C • x, C • p - t • y)
  let T := hilbertBlock A B
  have hfst : (T u).fst = -(t • z) := by
    change A (C • x) + B.adjoint (C • p - t • y) = _
    rw [map_smul, map_sub, map_smul, map_smul, ← add_sub_assoc, ← smul_add, hxp,
        smul_zero, zero_sub]
  have hsnd : (T u).snd = C • y := by
    change B (C • x) = _
    rw [map_smul, hxy]
  have hne : T u ≠ 0 := by
    intro h
    have hny : C • y = 0 := hsnd.symm.trans (congrArg (fun q => q.snd) h)
    exact (smul_ne_zero hC.ne' hy0) hny
  have hq : inner ℝ (T u) (T u) + t * inner ℝ (T u) u ≤ 0 := by
    change inner ℝ (T u).fst (T u).fst + inner ℝ (T u).snd (T u).snd +
      t * (inner ℝ (T u).fst (C • x) + inner ℝ (T u).snd (C • p - t • y)) ≤ 0
    rw [hfst, hsnd]
    simp only [inner_neg_left, inner_neg_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hzx, hzz, hpy, real_inner_self_eq_norm_sq y]
    linarith only [mul_le_mul_of_nonneg_left hbound (mul_pos ht hC).le,
      congrArg (fun a : ℝ => a * C * ‖y‖ ^ 2) htC]
  obtain ⟨s, hs, hmem, hst⟩ := negative_edge_polynomial_test T
    (hilbertBlock_symmetric A B hA.isSymmetric) ht.le u hne hq
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← hilbertBlock_spectrum]
    exact hmem
  · rw [← htC]
    exact mul_le_mul hst (by linarith) (by linarith) ht.le

/-- Lower bound on the nearest negative spectral magnitude using the intrinsic `constraintBlockGap B`. -/
theorem darcy_negative_lower (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) (hB : B ≠ 0)
    {J : ℝ} (hJ : 1 ≤ J) (hupper : ∀ x, inner ℝ (A x) x ≤ J * ‖x‖ ^ 2) :
    0 < constraintBlockGap B ∧ ∀ s : ℝ, 0 < s → -s ∈ spectrum ℝ (block A B) →
      2 * constraintBlockGap B ^ 2 / (Real.sqrt (J ^ 2 + 4 * constraintBlockGap B ^ 2) + J) ≤ s := by
  have hc : IsClosed (B.range : Set V) := B.range.isClosed_of_finiteDimensional
  have hb := (constraint_gap_pos_iff_closed B hB).mpr hc
  refine ⟨hb, ?_⟩
  intro s hs hspec
  have hred := (nonzero_reduction A B hA.isSymmetric (neg_ne_zero.mpr hs.ne')).mp hspec
  have hR : (reducedA A B).IsPositive := load_compression_positive A hA (primalSpace A B)
  have hbound (x : primalSpace A B) : inner ℝ (reducedA A B x) x ≤ J * ‖x‖ ^ 2 := by
    change inner ℝ (reducedA A B x : H) (x : H) ≤ _
    rw [(reduction_action A B hA.isSymmetric x 0).1]
    exact hupper x
  by_contra! hsmall
  exact negative_exclusion (reducedA A B) (reducedB A B) hR
    (reduced_onto A B hA.isSymmetric hc) (zero_le_one.trans hJ) hbound hb
    (original_reduced_constraint_bound A B hA) hs hsmall hred

/-- Bundled Proposition 6.1(ii) certificate on a single finite-dimensional operator family:
intrinsic constraint gap `b`, least positive edges `0 < p₁ ≤ p_J`, least negative magnitude `d_J`,
four-identity block Moore–Penrose inverse `G`, exact norm `‖G‖ = max(p_J⁻¹, d_J⁻¹)`, and crossover
bound for `J > C / p₁`. -/
def DarcyEndpointBounds (A₁ A : H →L[ℝ] H) (B : H →L[ℝ] V) (J C : ℝ) : Prop :=
  let b := constraintBlockGap B
  let T := hilbertBlock A B
  0 < b ∧
  ∃ (p₁ p d : ℝ) (hi : Function.Bijective (block (reducedA A B) (reducedB A B))),
    let G := hilbertPseudoInverse A B hi
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A₁ B)} p₁ ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} p ∧
    IsLeast {s : ℝ | 0 < s ∧ -s ∈ spectrum ℝ (block A B)} d ∧
    0 < p₁ ∧ p₁ ≤ p ∧ 0 < d ∧
    2 * b ^ 2 / (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) ≤ d ∧
    d ≤ 2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ∧
    2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ≤ C / J ∧
    (T ∘L G ∘L T = T ∧ G ∘L T ∘L G = G ∧ (T ∘L G).IsSymmetric ∧ (G ∘L T).IsSymmetric) ∧
    ‖G‖ = max p⁻¹ d⁻¹ ∧
    (C / p₁ < J → d < p ∧ ‖G‖ = d⁻¹ ∧ J / C ≤ ‖G‖ ∧
      ‖G‖ ≤ (J + Real.sqrt (J ^ 2 + 4 * b ^ 2)) / (2 * b ^ 2))

theorem darcy_endpoint_criterion (A₁ A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (h₁ : A₁.IsPositive) (hA : A.IsPositive) (hker : A.ker = A₁.ker)
    (hmono : ∀ x, inner ℝ (A₁ x) x ≤ inner ℝ (A x) x)
    {J C : ℝ} (hJ : 1 ≤ J) (hC : 0 < C) (hupper : ∀ x, inner ℝ (A x) x ≤ J * ‖x‖ ^ 2)
    (y : V) (hy : y ∈ B.adjoint.kerᗮ) (hy0 : y ≠ 0)
    (hz : A (B.adjoint y) = J • B.adjoint y)
    (hZ : ‖B.adjoint y‖ ^ 2 / ‖y‖ ^ 2 = C) :
    DarcyEndpointBounds A₁ A B J C := by
  have hB : B ≠ 0 := by
    intro he
    rw [he, map_zero, zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hZ
    exact hC.ne hZ
  have hZn := (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0))).mp hZ
  obtain ⟨s, hs, hmem, hC'⟩ := negative_edge_witness A B hA hJ hC y hy hy0 hz hZn
  have hsp : (spectrum ℝ (block A B)).Finite := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact Module.End.finite_spectrum _
  have hfin : {r : ℝ | 0 < r ∧ -r ∈ spectrum ℝ (block A B)}.Finite :=
    (hsp.preimage neg_injective.injOn).subset (fun _ h => h.2)
  obtain ⟨d, hld⟩ := hfin.isCompact.exists_isLeast ⟨s, hs, hmem⟩
  have hds : d ≤ s := hld.2 ⟨hs, hmem⟩
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hrat : d ≤ 2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ∧
      2 * C / (J + Real.sqrt (J ^ 2 + 4 * C)) ≤ C / J := by
    let r := Real.sqrt (J ^ 2 + 4 * C)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hrs : r ^ 2 = J ^ 2 + 4 * C := Real.sq_sqrt (by positivity)
    have hJr : J ≤ r := le_of_sq_le_sq (by linarith) hr
    have hden : 0 < J + r := by linarith
    have hds' : d * (J + d) ≤ C :=
      (mul_le_mul hds (by linarith) (by linarith [hld.1.1]) hs.le).trans hC'
    have hdr : 2 * d + J ≤ r := le_of_sq_le_sq (by linarith) hr
    constructor
    · apply (le_div_iff₀ hden).mpr
      linarith only [mul_le_mul_of_nonneg_right hdr hden.le, hrs]
    · apply (div_le_div_iff₀ hden hJ0).mpr
      linarith only [mul_le_mul_of_nonneg_left hJr hC.le]
  obtain ⟨hb, hlo⟩ := darcy_negative_lower A B hA hB hJ hupper
  have hd : 0 < d := hld.1.1
  have hdlo : 2 * constraintBlockGap B ^ 2 /
      (J + Real.sqrt (J ^ 2 + 4 * constraintBlockGap B ^ 2)) ≤ d := by
    simpa only [add_comm J] using hlo d hd hld.1.2
  obtain ⟨p₁, hp₁, hl₁, hmono'⟩ := positive_edge_mono A₁ A B h₁ hA hker hmono hB
  obtain ⟨p, hp, hl, _⟩ := positive_edge_variational A B hA hB
  have hpp := hmono' p hp hl.1.2
  have hi := reduced_finite_bijective A B hA
  have hnorm : ‖hilbertPseudoInverse A B hi‖ = max p⁻¹ d⁻¹ := by
    refine pseudoInverse_equality_at_edges A B hA.isSymmetric hi hp hd ?_ ?_
      ((nonzero_reduction A B hA.isSymmetric hp.ne').mp hl.1.2)
      ((nonzero_reduction A B hA.isSymmetric (neg_ne_zero.mpr hd.ne')).mp hld.1.2)
    · intro r hr hlt hrmem
      exact (not_le_of_gt hlt) (hl.2 ⟨hr, (nonzero_reduction A B hA.isSymmetric hr.ne').mpr hrmem⟩)
    · intro r hr hlt hrmem
      exact (not_le_of_gt hlt)
        (hld.2 ⟨hr, (nonzero_reduction A B hA.isSymmetric (neg_ne_zero.mpr hr.ne')).mpr hrmem⟩)
  refine ⟨hb, p₁, p, d, hi, hl₁, hl, hld, hp₁, hpp, hd, hdlo, hrat.1, hrat.2,
    hilbertPseudoInverse_penrose A B hA.isSymmetric hi, hnorm, ?_⟩
  intro hcross
  have hdp : d < p :=
    ((hrat.1.trans hrat.2).trans_lt ((div_lt_iff₀ hJ0).mpr (by linarith [(div_lt_iff₀ hp₁).mp hcross]))).trans_le hpp
  have hm : max p⁻¹ d⁻¹ = d⁻¹ := max_eq_right ((inv_le_inv₀ (hd.trans hdp) hd).mpr hdp.le)
  rw [hnorm, hm]
  refine ⟨hdp, rfl, ?_, ?_⟩
  · rw [← inv_div]
    exact (inv_le_inv₀ (div_pos hC hJ0) hd).mpr (hrat.1.trans hrat.2)
  · rw [← inv_div]
    exact (inv_le_inv₀ hd (by positivity)).mpr hdlo

/-- Linear growth certificate for the fixed-mesh Darcy Moore–Penrose inverse norm as `J → ∞`. -/
def DarcyInverseGrowth (A : ℝ → H →L[ℝ] H) (B : H →L[ℝ] V) (C : ℝ) : Prop :=
  let b := constraintBlockGap B
  0 < b ∧ ∃ (p₁ : ℝ)
      (hi : ∀ J : Set.Ici (1 : ℝ),
        Function.Bijective (block (reducedA (A J) B) (reducedB (A J) B))),
    let n := fun J : Set.Ici (1 : ℝ) => ‖hilbertPseudoInverse (A J) B (hi J)‖
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block (A 1) B)} p₁ ∧
    (∀ J : Set.Ici (1 : ℝ), (J : ℝ) / C ≤ n J) ∧
    (∀ J : Set.Ici (1 : ℝ), C / p₁ < (J : ℝ) →
      (∃ d : ℝ, IsLeast {s : ℝ | 0 < s ∧ -s ∈ spectrum ℝ (block (A J) B)} d ∧
        d < p₁ ∧ n J = d⁻¹) ∧ n J ≤ (1 + b) / b ^ 2 * (J : ℝ)) ∧
    (n =Θ[atTop] fun J => (J : ℝ)) ∧ Tendsto n atTop atTop

theorem darcy_growth_of_endpoints (A : ℝ → H →L[ℝ] H) (B : H →L[ℝ] V)
    {C : ℝ} (hC : 0 < C)
    (he : ∀ J : ℝ, 1 ≤ J → DarcyEndpointBounds (A 1) (A J) B J C) :
    DarcyInverseGrowth A B C := by
  let b := constraintBlockGap B
  obtain ⟨hb, p₁, _, _, _, h₁, _⟩ := he 1 (le_refl _)
  have hi (J : Set.Ici (1 : ℝ)) :
      Function.Bijective (block (reducedA (A J) B) (reducedB (A J) B)) := by
    obtain ⟨_, _, _, _, hj, _⟩ := he J J.2
    exact hj
  let n := fun J : Set.Ici (1 : ℝ) => ‖hilbertPseudoInverse (A J) B (hi J)‖
  have hlo (J : Set.Ici (1 : ℝ)) : (J : ℝ) / C ≤ n J := by
    obtain ⟨_, _, p, d, hj, _, _, _, _, _, hd, _, hu, hv, _, hn, _⟩ := he J J.2
    change (J : ℝ) / C ≤ ‖hilbertPseudoInverse (A J) B hj‖
    rw [hn, ← inv_div]
    exact le_max_of_le_right ((inv_le_inv₀
      (div_pos hC (zero_lt_one.trans_le J.2)) hd).mpr (hu.trans hv))
  have hup (J : Set.Ici (1 : ℝ)) (hJ : C / p₁ < (J : ℝ)) :
      (∃ d : ℝ, IsLeast {s : ℝ | 0 < s ∧ -s ∈ spectrum ℝ (block (A J) B)} d ∧
        d < p₁ ∧ n J = d⁻¹) ∧ n J ≤ (1 + b) / b ^ 2 * (J : ℝ) := by
    obtain ⟨_, p₀, p, d, hj, h₀, _, hd, hp, _, _, _, hu, hv, _, _, hc⟩ := he J J.2
    obtain rfl := h₁.unique h₀
    obtain ⟨_, hn, _, hu'⟩ := hc hJ
    have hpos : 0 < (J : ℝ) := zero_lt_one.trans_le J.2
    have hdlt : d < p₁ := (hu.trans hv).trans_lt
      ((div_lt_iff₀ hpos).mpr (by linarith only [(div_lt_iff₀ hp).mp hJ]))
    refine ⟨⟨d, hd, hdlt, hn⟩, hu'.trans ?_⟩
    have hbp : 0 < b := hb
    have hr : Real.sqrt ((J : ℝ) ^ 2 + 4 * b ^ 2) ≤ (J : ℝ) + 2 * b := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_pos hpos hbp]
    change ((J : ℝ) + Real.sqrt ((J : ℝ) ^ 2 + 4 * b ^ 2)) / (2 * b ^ 2) ≤ _
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * (1 + b) * (J : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left J.2 hbp.le]
      _ = _ := by field_simp
  refine ⟨hb, p₁, hi, h₁, hlo, hup, ?_, ?_⟩
  · have ht : Tendsto (fun J : Set.Ici (1 : ℝ) => (J : ℝ)) atTop atTop :=
      tendsto_Ici_atTop.mp tendsto_id
    constructor
    · apply IsBigO.of_bound ((1 + b) / b ^ 2)
      filter_upwards [ht.eventually (eventually_gt_atTop (C / p₁))] with J hJ
      change ‖n J‖ ≤ _ * ‖(J : ℝ)‖
      rw [Real.norm_of_nonneg (show 0 ≤ n J from norm_nonneg (hilbertPseudoInverse (A J) B (hi J))),
        Real.norm_of_nonneg (zero_le_one.trans J.2)]
      exact (hup J hJ).2
    · apply IsBigO.of_bound C
      apply Eventually.of_forall
      intro J
      change ‖(J : ℝ)‖ ≤ C * ‖n J‖
      rw [Real.norm_of_nonneg (show 0 ≤ n J from norm_nonneg (hilbertPseudoInverse (A J) B (hi J))),
        Real.norm_of_nonneg (zero_le_one.trans J.2), mul_comm]
      exact (div_le_iff₀ hC).mp (hlo J)
  · exact tendsto_atTop_mono' atTop (Eventually.of_forall hlo)
      (Tendsto.atTop_div_const hC (tendsto_Ici_atTop.mp tendsto_id))

end DarcySpectralMonotonicity

/-- Unconditional `N = 12` Darcy endpoint, monotonicity, four-identity Penrose norm, and crossover
certificate requiring only `J ≥ 1`. -/
theorem darcy_endpoint_12 (J : ℝ) (hJ : 1 ≤ J) :
    DarcyEndpointBounds (darcyAh 12 (1 / 12) (darcyEta 12 0 1))
      (darcyAh 12 (1 / 12) (darcyEta 12 0 J)) (darcyBh 12 (1 / 12)) J (1404 / 5) := by
  have hnorms := darcy_stiff_witness_norms (N := 12) (i0 := 7) (j0 := 7) (by omega) (by omega)
  let uConst : EuclideanSpace ℝ (DarcyCell 12) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let uVec : EuclideanSpace ℝ (DarcyCell 12) := WithLp.toLp 2 (darcyPressure 12 7 7)
  let yVec : EuclideanSpace ℝ (DarcyCell 12) := uVec - (144 / (12 : ℝ) ^ 2) • uConst
  have hy_norm : ‖yVec‖ ^ 2 = 2560 := by
    have h1 : ‖yVec‖ ^ 2 = 2704 - 20736 / (12 : ℝ) ^ 2 := by simpa [yVec, uVec, uConst] using hnorms.2.2.1
    linarith [show (2704 : ℝ) - 20736 / (12 : ℝ) ^ 2 = 2560 by norm_num]
  have hy_ne : yVec ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hz_norm : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 = 718848 := by
    have h1 : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 = (12 : ℝ) ^ 2 * 4992 := by
      simpa [yVec, uVec, uConst] using hnorms.2.2.2
    linarith [show (12 : ℝ) ^ 2 * 4992 = 718848 by norm_num]
  have hAz : darcyAh 12 (1 / 12) (darcyEta 12 0 J) ((darcyBh 12 (1 / 12)).adjoint yVec) =
      J • (darcyBh 12 (1 / 12)).adjoint yVec := by
    rw [show (darcyBh 12 (1 / 12)).adjoint yVec = (darcyBh 12 (1 / 12)).adjoint uVec from hnorms.2.1]
    exact (darcy_orthonormalized_eigen (N := 12) (i0 := 7) (j0 := 7) (by norm_num) (by omega)
      (by omega) (darcyEta_N12_stiff 0 J)).2.2.2
  have hC : ‖(darcyBh 12 (1 / 12)).adjoint yVec‖ ^ 2 / ‖yVec‖ ^ 2 = 1404 / 5 := by
    rw [hz_norm, hy_norm]; norm_num
  exact darcy_endpoint_criterion _ _ _
    (darcyAh_isPositive 12 (1 / 12) (darcyEta_nonneg le_rfl zero_le_one))
    (darcyAh_isPositive 12 (1 / 12) (darcyEta_nonneg le_rfl (zero_le_one.trans hJ)))
    (darcy_ker_fixed (by norm_num) hJ)
    (fun x => (darcy_form_sandwich (by norm_num) hJ x).1)
    hJ (by norm_num)
    (fun x => (darcy_form_sandwich (by norm_num) hJ x).2.2)
    yVec hnorms.1 hy_ne hAz hC

/-- Unconditional `N = 16` Darcy endpoint, monotonicity, four-identity Penrose norm, and crossover
certificate requiring only `J ≥ 1`. -/
theorem darcy_endpoint_16 (J : ℝ) (hJ : 1 ≤ J) :
    DarcyEndpointBounds (darcyAh 16 (1 / 16) (darcyEta 16 0 1))
      (darcyAh 16 (1 / 16) (darcyEta 16 0 J)) (darcyBh 16 (1 / 16)) J (1277952 / 2623) := by
  have hnorms := darcy_stiff_witness_norms (N := 16) (i0 := 10) (j0 := 10) (by omega) (by omega)
  let uConst : EuclideanSpace ℝ (DarcyCell 16) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let uVec : EuclideanSpace ℝ (DarcyCell 16) := WithLp.toLp 2 (darcyPressure 16 10 10)
  let yVec : EuclideanSpace ℝ (DarcyCell 16) := uVec - (144 / (16 : ℝ) ^ 2) • uConst
  have hy_norm : ‖yVec‖ ^ 2 = 2623 := by
    have h1 : ‖yVec‖ ^ 2 = 2704 - 20736 / (16 : ℝ) ^ 2 := by simpa [yVec, uVec, uConst] using hnorms.2.2.1
    linarith [show (2704 : ℝ) - 20736 / (16 : ℝ) ^ 2 = 2623 by norm_num]
  have hy_ne : yVec ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hz_norm : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 = 1277952 := by
    have h1 : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 = (16 : ℝ) ^ 2 * 4992 := by
      simpa [yVec, uVec, uConst] using hnorms.2.2.2
    linarith [show (16 : ℝ) ^ 2 * 4992 = 1277952 by norm_num]
  have hAz : darcyAh 16 (1 / 16) (darcyEta 16 0 J) ((darcyBh 16 (1 / 16)).adjoint yVec) =
      J • (darcyBh 16 (1 / 16)).adjoint yVec := by
    rw [show (darcyBh 16 (1 / 16)).adjoint yVec = (darcyBh 16 (1 / 16)).adjoint uVec from hnorms.2.1]
    exact (darcy_orthonormalized_eigen (N := 16) (i0 := 10) (j0 := 10) (by norm_num) (by omega)
      (by omega) (darcyEta_N16_stiff 0 J)).2.2.2
  have hC : ‖(darcyBh 16 (1 / 16)).adjoint yVec‖ ^ 2 / ‖yVec‖ ^ 2 = 1277952 / 2623 := by
    rw [hz_norm, hy_norm]
  exact darcy_endpoint_criterion _ _ _
    (darcyAh_isPositive 16 (1 / 16) (darcyEta_nonneg le_rfl zero_le_one))
    (darcyAh_isPositive 16 (1 / 16) (darcyEta_nonneg le_rfl (zero_le_one.trans hJ)))
    (darcy_ker_fixed (by norm_num) hJ)
    (fun x => (darcy_form_sandwich (by norm_num) hJ x).1)
    hJ (by norm_num)
    (fun x => (darcy_form_sandwich (by norm_num) hJ x).2.2)
    yVec hnorms.1 hy_ne hAz hC

theorem darcy_growth_12 :
    DarcyInverseGrowth (fun J => darcyAh 12 (1 / 12) (darcyEta 12 0 J))
      (darcyBh 12 (1 / 12)) (1404 / 5) :=
  darcy_growth_of_endpoints _ _ (by norm_num) darcy_endpoint_12

theorem darcy_growth_16 :
    DarcyInverseGrowth (fun J => darcyAh 16 (1 / 16) (darcyEta 16 0 J))
      (darcyBh 16 (1 / 16)) (1277952 / 2623) :=
  darcy_growth_of_endpoints _ _ (by norm_num) darcy_endpoint_16

/-- Identifies a positive `constraintBlockGap B` with the reciprocal norm of the unique
Moore–Penrose pseudoinverse satisfying all four Penrose identities. -/
theorem constraint_penrose_gap {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : H →L[ℝ] V) (hb : 0 < constraintBlockGap B) :
    ∃ G : V →L[ℝ] H, B ∘L G ∘L B = B ∧ G ∘L B ∘L G = G ∧
      (B ∘L G).IsSymmetric ∧ (G ∘L B).IsSymmetric ∧ constraintBlockGap B = ‖G‖⁻¹ := by
  have hcl := closed_range_of_constraint_gap B hb (constraintBlockGap_bound B)
  have : CompleteSpace B.range := hcl.completeSpace_coe
  let P := B.kerᗮ
  let F : P →L[ℝ] B.range := B.rangeRestrict.comp P.subtypeL
  have hinj : F.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : B x.val = 0 := congrArg Subtype.val hx
    have hle := constraintBlockGap_bound B x.val x.property
    rw [hz, norm_zero] at hle
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle hb) (norm_nonneg _)))
  have hproj (x : H) : B (P.starProjection x) = B x := by
    have ht := Submodule.sub_starProjection_mem_orthogonal (K := B.kerᗮ) x
    rw [Submodule.orthogonal_orthogonal] at ht
    change B (x - P.starProjection x) = 0 at ht
    rw [map_sub, sub_eq_zero] at ht
    exact ht.symm
  have hsurj : F.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_, x, rfl⟩
    exact ⟨P.orthogonalProjectionOnto x, Subtype.ext (hproj x)⟩
  let E := ContinuousLinearEquiv.ofBijective F hinj hsurj
  let G := P.subtypeL ∘L E.symm.toContinuousLinearMap ∘L B.range.orthogonalProjectionOnto
  have hmem (y : V) : G y ∈ P := (E.symm (B.range.orthogonalProjectionOnto y)).property
  have hBG (y : V) : B (G y) = B.range.starProjection y :=
    congrArg Subtype.val (E.apply_symm_apply (B.range.orthogonalProjectionOnto y))
  have hGB (x : H) : G (B x) = P.starProjection x := by
    have hx : B.range.starProjection (B x) = B x :=
      Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
    have he : E ⟨G (B x), hmem _⟩ = E (P.orthogonalProjectionOnto x) :=
      Subtype.ext (((hBG (B x)).trans hx).trans (hproj x).symm)
    exact congrArg Subtype.val (E.injective he)
  have hBGB : B ∘L G ∘L B = B := ContinuousLinearMap.ext
    (fun x => (congrArg B (hGB x)).trans (hproj x))
  refine ⟨G, hBGB, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.ext
      (fun y => (hGB (G y)).trans (Submodule.starProjection_eq_self_iff.mpr (hmem y)))
  · intro x y
    change inner ℝ (B (G x)) y = inner ℝ x (B (G y))
    rw [hBG, hBG, Submodule.inner_starProjection_left_eq_right]
  · intro x y
    change inner ℝ (G (B x)) y = inner ℝ x (G (B y))
    rw [hGB, hGB, Submodule.inner_starProjection_left_eq_right]
  · have hne : {q : ℝ | ∃ x ∈ B.kerᗮ, ‖x‖ = 1 ∧ ‖B x‖ = q}.Nonempty := by
      by_contra he
      rw [constraintBlockGap, Set.not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hb
      exact lt_irrefl _ hb
    have hn : 0 < ‖G‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      obtain ⟨_, x, hx, hu, _⟩ := hne
      have hg := hGB x
      rw [hzero, zero_apply, Submodule.starProjection_eq_self_iff.mpr hx] at hg
      rw [← hg, norm_zero] at hu
      exact zero_ne_one hu
    apply le_antisymm
    · apply (le_inv_comm₀ hb hn).mpr
      apply G.opNorm_le_bound (inv_pos.mpr hb).le
      intro y
      rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
      exact (constraintBlockGap_bound B _ (hmem y)).trans
        ((congrArg norm (hBG y)).le.trans (B.range.norm_starProjection_apply_le y))
    · apply le_csInf hne
      rintro _ ⟨x, hx, hu, rfl⟩
      have h := G.le_opNorm (B x)
      rw [hGB, Submodule.starProjection_eq_self_iff.mpr hx, hu] at h
      rw [← one_div, div_le_iff₀ hn, mul_comm]
      exact h

end Saddle
