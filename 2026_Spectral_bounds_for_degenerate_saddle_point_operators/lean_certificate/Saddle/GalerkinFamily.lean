import Saddle.Applications
import Mathlib.Tactic.LinearCombination

namespace Saddle.GalerkinFamily

noncomputable def k : ℝ := (Real.sqrt 2)⁻¹

theorem k_pos : 0 < k := inv_pos.mpr (Real.sqrt_pos_of_pos (by norm_num))

theorem k_sq : k^2 = 1/2 := by
  simp [k, inv_pow, Real.sq_sqrt, one_div]

/-- Five primal and three multiplier coordinates on one partition element. -/
structure Primal where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ


structure Dual where
  f : ℝ
  g : ℝ
  h : ℝ


noncomputable def leading (ε t : ℝ) (x : Primal) : Primal :=
  ⟨0, ε*x.b, x.c, t*x.d, 0⟩

noncomputable def constraint (x : Primal) : Dual :=
  ⟨x.a, k*(x.b-x.c), 0⟩

noncomputable def transpose (y : Dual) : Primal :=
  ⟨y.f, k*y.g, -k*y.g, 0, 0⟩

def dot (x y : Primal) : ℝ := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d+x.e*y.e

def dotD (x y : Dual) : ℝ := x.f*y.f+x.g*y.g+x.h*y.h

theorem adjoint_pair (x : Primal) (y : Dual) :
    dotD (constraint x) y = dot x (transpose y) := by
  simp only [dotD, constraint, dot, transpose]
  ring

theorem orthonormal_rows (y : Dual) :
    constraint (transpose y) = ⟨y.f, y.g, 0⟩ := by
  have h : k*(k*y.g - -k*y.g) = y.g := by
    linear_combination 2*y.g*k_sq
  exact congrArg (fun z => Dual.mk y.f z 0) h

theorem constraint_kernel (x : Primal) :
    constraint x = ⟨0,0,0⟩ ↔ x.a=0 ∧ x.b=x.c := by
  simp [constraint, Dual.mk.injEq, k_pos.ne', sub_eq_zero]

theorem common_kernel {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : Primal) :
    (leading ε t x = ⟨0,0,0,0,0⟩ ∧ constraint x = ⟨0,0,0⟩) ↔
    (x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0) := by
  simp only [leading, Primal.mk.injEq, true_and, and_true, constraint_kernel,
    mul_eq_zero, hε.ne', ht.ne', false_or]
  constructor
  · rintro ⟨⟨hb,hc,hd⟩,ha,_⟩; exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨ha,hb,hc,hd⟩; exact ⟨⟨hb,hc,hd⟩,ha,hb.trans hc.symm⟩

/-- Coordinates on the reduced constraint kernel. The second and third
    components are equal; the fifth, belonging to the common kernel, is zero. -/
noncomputable def v (z w : ℝ) : Primal := ⟨0,k*z,k*z,w,0⟩

theorem reduced_kernel_param (x : Primal) :
    (constraint x = ⟨0,0,0⟩ ∧ x.e=0) ↔ ∃ z w, x=v z w := by
  rw [constraint_kernel]
  constructor
  · rintro ⟨⟨ha,hbc⟩,he⟩
    refine ⟨x.b/k,x.d,?_⟩
    have h : k*(x.b/k)=x.b := by field_simp [k_pos.ne']
    cases x
    simp_all [v]
  · rintro ⟨z,w,rfl⟩
    simp [v]

noncomputable def high (x : Primal) : Primal := ⟨0,0,x.c,x.d,0⟩

theorem coordinates_isometric (z w : ℝ) :
    dot (v z w) (v z w) = z^2+w^2 := by
  simp only [dot, v]
  linear_combination 2*z^2*k_sq

theorem high_mass (z w : ℝ) :
    dot (high (v z w)) (high (v z w)) = z^2/2+w^2 := by
  simp only [dot, v, high]
  linear_combination z^2*k_sq

theorem leading_energy (ε t z w : ℝ) :
    dot (leading ε t (v z w)) (v z w) = (1+ε)/2*z^2+t*w^2 := by
  simp only [dot, leading, v]
  linear_combination (1+ε)*z^2*k_sq

open Finset

/-- Element-weighted forms use the original L² measure of each cell. -/
noncomputable def mass {ι : Type*} [Fintype ι] (weight : ι → ℝ) (x : ι → Primal) : ℝ :=
  ∑ i, weight i * dot (x i) (x i)

noncomputable def energy {ι : Type*} [Fintype ι] (weight t : ι → ℝ) (ε : ℝ)
    (x : ι → Primal) : ℝ :=
  ∑ i, weight i * dot (leading ε (t i) (x i)) (x i)

/-- The two simultaneous inequalities and the same equality direction w=0
    identify both best constants on every finite partition. -/
theorem form_constants {ι : Type*} [Fintype ι] (weight t z w : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) {ε : ℝ} (he : ε ≤ 1) (ht : ∀ i, 1 ≤ t i) :
    let x := fun i => v (z i) (w i)
    ((1+ε)/2)*mass weight x ≤ energy weight t ε x ∧
    (1/2)*mass weight x ≤ mass weight (fun i => high (x i)) := by
  change _ ∧ _
  simp only [mass, energy, coordinates_isometric, high_mass, leading_energy, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    calc
      _ = weight i * ((1+ε)/2*(z i)^2 + ((1+ε)/2)*(w i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (show (0:ℝ) ≤ t i-(1+ε)/2 by linarith [ht i]) (sq_nonneg (w i))]) (hw i)
  · apply Finset.sum_le_sum
    intro i _
    calc
      _ = weight i * ((z i)^2/2 + (1/2)*(w i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w i)]) (hw i)

theorem constant_direction {ι : Type*} [Fintype ι] (weight t : ι → ℝ)
    (hn : ∑ i, weight i = 1) (ε : ℝ) :
    let x : ι → Primal := fun _ => v 1 0
    mass weight x = 1 ∧ energy weight t ε x = (1+ε)/2 ∧
    mass weight (fun i => high (x i)) = 1/2 := by
  simp [mass, energy, coordinates_isometric, high_mass, leading_energy,
    ← Finset.sum_mul, hn, div_eq_mul_inv]

/-- Exact cell average of a linear coefficient and its element length. -/
noncomputable def avg (J l r : ℝ) : ℝ := 1+(J-1)*(l+r)/2

theorem average_bounds {J l r : ℝ} (hJ : 1 ≤ J) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : 1 ≤ avg J l r ∧ avg J l r ≤ J := by
  unfold avg
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ l+r by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ 2-(l+r) by linarith)]

theorem midpoint_integral (J l r : ℝ) :
    (r-l)*avg J l r = (r+(J-1)*r^2/2) - (l+(J-1)*l^2/2) := by unfold avg; ring

/-- The three-dimensional coupled part of the true saddle block, in addition to
    a paired direction with eigenvalues ±1 and the scalar coefficient t. -/
noncomputable def coupled (ε s : ℝ) : ℝ :=
  s^3-(1+ε)*s^2+(ε-1)*s+(1+ε)/2

theorem coupled_positive {ε s : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hs0 : -(2/5:ℝ) ≤ s) (hs1 : s ≤ 2/5) : 0 < coupled ε s := by
  have hsq : s^2 ≤ 4/25 := by nlinarith [mul_nonneg (show 0 ≤ 2/5+s by linarith) (show 0 ≤ 2/5-s by linarith)]
  have hp0 : 0 < coupled 0 s := by
    unfold coupled
    nlinarith [mul_nonneg (show 0 ≤ 2/5-s by linarith)
      (show 0 ≤ 31/25+(3/5)*s-s^2 by linarith)]
  have hp1 : 0 < coupled 1 s := by
    unfold coupled
    nlinarith [mul_nonneg (show 0 ≤ s+2/5 by linarith) (sq_nonneg s)]
  have hpos : 0 < min (coupled 0 s) (coupled 1 s) := lt_min hp0 hp1
  unfold coupled at *
  nlinarith [mul_nonneg (show 0 ≤ 1-ε by linarith)
      (sub_nonneg.mpr (min_le_left (coupled 0 s) (coupled 1 s))),
    mul_nonneg h0 (sub_nonneg.mpr (min_le_right (coupled 0 s) (coupled 1 s)))]

/-- Primal and dual sides of the full eight-coordinate saddle eigen-equation. -/
def eigenEquation (ε t s : ℝ) (x : Primal) (y : Dual) : Prop :=
  s*x.a = y.f ∧ s*x.b = ε*x.b + k*y.g ∧ s*x.c = x.c-k*y.g ∧
  s*x.d = t*x.d ∧ s*x.e = 0 ∧ s*y.f = x.a ∧ s*y.g = k*(x.b-x.c) ∧ s*y.h = 0

theorem cell_gap {ε t s : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (ht : 1 ≤ t)
    (hs0 : -(2/5:ℝ) ≤ s) (hs1 : s ≤ 2/5) (hs : s ≠ 0)
    {x : Primal} {y : Dual} (heig : eigenEquation ε t s x y) :
    x=⟨0,0,0,0,0⟩ ∧ y=⟨0,0,0⟩ := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := heig
  have hp : coupled ε s ≠ 0 := (coupled_positive he0 he1 hs0 hs1).ne'
  have hsq : s^2 ≤ 4/25 := by
    nlinarith [mul_nonneg (show 0 ≤ 2/5+s by linarith) (show 0 ≤ 2/5-s by linarith)]
  have xa : x.a=0 := by
    apply (mul_eq_zero.mp (show (s^2-1)*x.a=0 by linear_combination s*a + f)).resolve_left
    linarith
  have yf : y.f=0 := by rw [←a,xa,mul_zero]
  have xd : x.d=0 := (mul_eq_zero.mp (show (s-t)*x.d=0 by linear_combination d)).resolve_left (by linarith)
  have xe := (mul_eq_zero.mp e).resolve_left hs
  have yh := (mul_eq_zero.mp h).resolve_left hs
  have xb : x.b=0 := by
    apply (mul_eq_zero.mp (show coupled ε s*x.b=0 from ?_)).resolve_left hp
    unfold coupled
    linear_combination (s*(s-1)-k^2)*b - k^2*c + k*(s-1)*g + (2*s-ε-1)*x.b*k_sq
  have xc : x.c=0 := by
    apply (mul_eq_zero.mp (show coupled ε s*x.c=0 from ?_)).resolve_left hp
    unfold coupled
    linear_combination -k^2*b + (s*(s-ε)-k^2)*c - k*(s-ε)*g + (2*s-ε-1)*x.c*k_sq
  have yg : y.g=0 := by
    have hh : s*y.g=0 := by simpa [xb,xc] using g
    exact (mul_eq_zero.mp hh).resolve_left hs
  cases x; cases y; simp_all

/-- No nonzero real eigenvalue in the closed interval [-2/5,2/5] on any
    piecewise-constant finite collection of cells. All coordinates are kept,
    including the geometrically undetermined primal and dual coordinates. -/
theorem family_gap {ι : Type*} {ε s : ℝ} {t : ι → ℝ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (ht : ∀ i, 1 ≤ t i)
    (hs0 : -(2/5:ℝ) ≤ s) (hs1 : s ≤ 2/5) (hs : s ≠ 0)
    {x : ι → Primal} {y : ι → Dual} (heig : ∀ i, eigenEquation ε (t i) s (x i) (y i)) :
    x=(fun _ => ⟨0,0,0,0,0⟩) ∧ y=(fun _ => ⟨0,0,0⟩) := by
  constructor
  · funext i; exact (cell_gap he0 he1 (ht i) hs0 hs1 hs (heig i)).1
  · funext i; exact (cell_gap he0 he1 (ht i) hs0 hs1 hs (heig i)).2

abbrev Full := Primal × Dual

noncomputable def operator (ε t : ℝ) (p : Full) : Full :=
  (⟨p.2.f, ε*p.1.b+k*p.2.g, p.1.c-k*p.2.g, t*p.1.d, 0⟩,constraint p.1)

def reduce (p : Full) : Full :=
  (⟨p.1.a,p.1.b,p.1.c,p.1.d,0⟩,⟨p.2.f,p.2.g,0⟩)

/-- The normal solution map in the original Euclidean cell coordinates.
    It first discards the incompatible entries of the load. -/
noncomputable def normalSolve (ε t : ℝ) (p : Full) : Full :=
  let b := (p.1.b+p.1.c+p.2.g/k)/(1+ε)
  let c := (p.1.b+p.1.c-ε*p.2.g/k)/(1+ε)
  (⟨p.2.f,b,c,p.1.d/t,0⟩,⟨p.1.a,(c-p.1.c)/k,0⟩)

def dotFull (p q : Full) : ℝ := dot p.1 q.1 + dotD p.2 q.2

theorem reduce_symmetric (p q : Full) : dotFull (reduce p) q = dotFull p (reduce q) := by
  simp [dotFull,reduce,dot,dotD]

theorem apply_normalSolve {ε t : ℝ} (he : 0 ≤ ε) (ht : 1 ≤ t) (p : Full) :
    operator ε t (normalSolve ε t p) = reduce p := by
  have hden : 1+ε ≠ 0 := by linarith
  have htn : t ≠ 0 := by linarith
  simp only [operator,normalSolve,reduce, constraint,Prod.mk.injEq,Primal.mk.injEq,Dual.mk.injEq]
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals field_simp [hden,htn,k_pos.ne']
  all_goals ring

theorem normalSolve_apply {ε t : ℝ} (he : 0 ≤ ε) (ht : 1 ≤ t) (p : Full) :
    normalSolve ε t (operator ε t p) = reduce p := by
  have hden : 1+ε ≠ 0 := by linarith
  have htn : t ≠ 0 := by linarith
  simp only [operator,normalSolve,reduce, constraint,Prod.mk.injEq,Primal.mk.injEq,Dual.mk.injEq]
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals field_simp [hden,htn,k_pos.ne']
  all_goals ring

theorem normalSolve_reduced (ε t : ℝ) (p : Full) :
    reduce (normalSolve ε t p)=normalSolve ε t p := rfl

theorem operator_reduced (ε t : ℝ) (p : Full) :
    reduce (operator ε t p)=operator ε t p := rfl

theorem normalSolve_penrose {ε t : ℝ} (he : 0 ≤ ε) (ht : 1 ≤ t) (p q : Full) :
    operator ε t (normalSolve ε t (operator ε t p)) = operator ε t p ∧
    normalSolve ε t (operator ε t (normalSolve ε t p)) = normalSolve ε t p ∧
    dotFull (operator ε t (normalSolve ε t p)) q =
      dotFull p (operator ε t (normalSolve ε t q)) ∧
    dotFull (normalSolve ε t (operator ε t p)) q =
      dotFull p (normalSolve ε t (operator ε t q)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [apply_normalSolve he ht,operator_reduced]
  · rw [normalSolve_apply he ht,normalSolve_reduced]
  · rw [apply_normalSolve he ht,apply_normalSolve he ht,reduce_symmetric]
  · rw [normalSolve_apply he ht,normalSolve_apply he ht,reduce_symmetric]

theorem coupled_norm_bound {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (x y z : ℝ) :
    4*(x^2+y^2+z^2) ≤ 25*((ε*x+k*z)^2+(y-k*z)^2+(k*(x-y))^2) := by
  let D := 25*((ε*x+k*z)^2+(y-k*z)^2+(k*(x-y))^2)-4*(x^2+y^2+z^2)
  have hid : 21*391*D = 391*(21*z+25*k*(ε*x-y))^2+
      (391*y+(625*ε-525)*x/2)^2+21*(169-15*ε)*(185*ε+1)*x^2/4 := by
    dsimp [D]
    linear_combination -9775*(25*ε^2*x^2-50*ε*x*y-21*x^2+42*x*y+4*y^2-42*z^2)*k_sq
  have hprod : 0 ≤ 21*(169-15*ε)*(185*ε+1)*x^2/4 := by
    have hA : 0 ≤ 169-15*ε := by linarith
    have hB : 0 ≤ 185*ε+1 := by linarith
    positivity
  have hD : 0 ≤ D := by
    nlinarith [sq_nonneg (21*z+25*k*(ε*x-y)),sq_nonneg (391*y+(625*ε-525)*x/2)]
  exact sub_nonneg.mp hD

theorem cell_form_bound {ε t : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (ht : 1 ≤ t)
    (p : Full) :
    4*dotFull (reduce p) (reduce p) ≤ 25*dotFull (operator ε t p) (operator ε t p) := by
  have h := coupled_norm_bound he0 he1 p.1.b p.1.c p.2.g
  have htt : 1 ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t+1 by linarith)]
  have hd := mul_nonneg (sub_nonneg.mpr htt) (sq_nonneg p.1.d)
  simp only [dotFull,dot,dotD,operator,reduce,constraint]
  nlinarith [sq_nonneg p.1.a,sq_nonneg p.1.d,sq_nonneg p.2.f]

theorem cell_normal_bound {ε t : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (ht : 1 ≤ t)
    (p : Full) :
    4*dotFull (normalSolve ε t p) (normalSolve ε t p) ≤ 25*dotFull p p := by
  have h := cell_form_bound he0 he1 ht (normalSolve ε t p)
  rw [normalSolve_reduced,apply_normalSolve he0 ht] at h
  apply le_trans h
  simp only [dotFull,dot,dotD,reduce]
  nlinarith [sq_nonneg p.1.e,sq_nonneg p.2.h]

/-- For the full pseudoinverse, the L² product norm on cell-constant loads is
    its Euclidean cell norm squared integrated with the positive element widths. -/
noncomputable def fullMass {ι : Type*} [Fintype ι] (weight : ι → ℝ) (p : ι → Full) : ℝ :=
  ∑ i, weight i * dotFull (p i) (p i)

theorem family_normal_bound {ι : Type*} [Fintype ι] (weight t : ι → ℝ) (p : ι → Full)
    (hw : ∀ i, 0 ≤ weight i) (ht : ∀ i, 1 ≤ t i)
    {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    fullMass weight (fun i => normalSolve ε (t i) (p i)) ≤ (5/2:ℝ)^2*fullMass weight p := by
  unfold fullMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ weight i * ((5/2:ℝ)^2*dotFull (p i) (p i)) :=
      mul_le_mul_of_nonneg_left (by linarith [cell_normal_bound he0 he1 (ht i) (p i)]) (hw i)
    _ = _ := by ring


theorem telescope (p : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (p (i+1)-p i) = p n-p 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Length-weighted moments for every ordered partition with endpoints 0 and 1.
    Increasingness only enters to regard the individual differences as weights. -/
theorem mesh_moments (node : ℕ → ℝ) (n : ℕ) (J : ℝ)
    (ha : node 0 = 0) (hb : node n = 1) :
    (∑ i : Fin n, (node (i.val+1)-node i.val)) = 1 ∧
    (∑ i : Fin n, (node (i.val+1)-node i.val)*avg J (node i.val) (node (i.val+1))) =
      (J+1)/2 := by
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun i => node (i+1)-node i),telescope,ha,hb]; norm_num
  · simp_rw [midpoint_integral]
    let p := fun i => node i+(J-1)*(node i)^2/2
    change (∑ i : Fin n, (p (i.val+1)-p i.val)) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => p (i+1)-p i),telescope]
    dsimp [p]; rw [ha,hb]; ring

theorem partition_normal_bound (node : ℕ → ℝ) (n : ℕ) (J : ℝ)
    (hJ : 1 ≤ J) (ha : node 0=0) (hb : node n=1) (hm : Monotone node)
    {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (p : Fin n → Full) :
    let w := fun i : Fin n => node (i.val+1)-node i.val
    let t := fun i : Fin n => avg J (node i.val) (node (i.val+1))
    fullMass w (fun i => normalSolve ε (t i) (p i)) ≤ (5/2:ℝ)^2*fullMass w p := by
  apply family_normal_bound
  · intro i; exact sub_nonneg.mpr (hm (Nat.le_succ i.val))
  · intro i
    exact (average_bounds hJ (ha ▸ hm (Nat.zero_le i.val)) (hm (Nat.le_succ i.val))
      (hb ▸ hm i.isLt)).1
  · exact he0
  · exact he1


theorem norm5over2 {ι : Type*} [Fintype ι] (weight t : ι → ℝ) (p : ι → Full)
    (hw : ∀ i, 0 ≤ weight i) (ht : ∀ i, 1 ≤ t i)
    {ε : ℝ} (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    Real.sqrt (fullMass weight (fun i => normalSolve ε (t i) (p i))) ≤
      (5/2:ℝ)*Real.sqrt (fullMass weight p) := by
  have h := Real.sqrt_le_sqrt (family_normal_bound weight t p hw ht he0 he1)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : 0 ≤ (5/2:ℝ))] at h

noncomputable def weightedDot {ι : Type*} [Fintype ι] (weight : ι → ℝ) (p q : ι → Full) : ℝ :=
  ∑ i, weight i * dotFull (p i) (q i)

/-- The two compositions of the assembled family are the same orthogonal
    projection in its weighted product inner product. -/
theorem family_penrose {ι : Type*} [Fintype ι] (weight t : ι → ℝ)
    (ht : ∀ i, 1 ≤ t i) {ε : ℝ} (he : 0 ≤ ε) (p q : ι → Full) :
    let A := fun (x : ι → Full) i => operator ε (t i) (x i)
    let G := fun (x : ι → Full) i => normalSolve ε (t i) (x i)
    A (G (A p)) = A p ∧ G (A (G p)) = G p ∧
    weightedDot weight (A (G p)) q = weightedDot weight p (A (G q)) ∧
    weightedDot weight (G (A p)) q = weightedDot weight p (G (A q)) := by
  dsimp only
  refine ⟨funext (fun i => (normalSolve_penrose he (ht i) (p i) (q i)).1),
    funext (fun i => (normalSolve_penrose he (ht i) (p i) (q i)).2.1), ?_, ?_⟩
  · unfold weightedDot
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (weight i * ·) (normalSolve_penrose he (ht i) (p i) (q i)).2.2.1
  · unfold weightedDot
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (weight i * ·) (normalSolve_penrose he (ht i) (p i) (q i)).2.2.2

/-- Lower bound for every upper spectral bound of the diagonal compressed
    multiplication operator, obtained on the constant-one test function. -/
theorem mesh_spectral_upper_bound (node : ℕ → ℝ) (n : ℕ) (J M : ℝ)
    (ha : node 0=0) (hb : node n=1) (hm : Monotone node)
    (hM : ∀ i : Fin n, avg J (node i.val) (node (i.val+1)) ≤ M) : (J+1)/2 ≤ M := by
  obtain ⟨hw,hv⟩ := mesh_moments node n J ha hb
  rw [←hv,←one_mul M,←hw,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hM i) (sub_nonneg.mpr (hm (Nat.le_succ i.val)))

/-- Coordinatewise spectral functional calculus of the diagonal leading matrix. -/
noncomputable def diagFun (φ : ℝ → ℝ) (ε t : ℝ) (x : Primal) : Primal :=
  ⟨φ 0*x.a,φ ε*x.b,φ 1*x.c,φ t*x.d,φ 0*x.e⟩

theorem cap_one (x : Primal) {ε t : ℝ} (he : ε ≤ 1) (ht : 1 ≤ t) :
    diagFun (fun a => min a 1) ε t x = leading ε 1 x := by
  simp [diagFun,leading,min_eq_left he,min_eq_right ht]

theorem high_one (x : Primal) {ε t : ℝ} (he : ε < 1) (ht : 1 ≤ t) :
    diagFun (fun a => if 1 ≤ a then 1 else 0) ε t x = high x := by
  simp [diagFun,high,ht,not_le_of_gt he]

theorem positive_range_mass (z w : ℝ) {ε t : ℝ} (he : 0 < ε) (ht : 1 ≤ t) :
    diagFun (fun a => if 0 < a then 1 else 0) ε t (v z w) = v z w := by
  simp [diagFun,v,he,show 0 < t by linarith]

end Saddle.GalerkinFamily
