import Saddle.Angle
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Saddle
open BigOperators ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- Finite diagonal functional calculus in an orthonormal basis. -/
noncomputable def diagonalMap (e : OrthonormalBasis ι ℝ H) (f : ι → ℝ) : H →L[ℝ] H :=
  ∑ i, (innerSL ℝ (e i)).smulRight (f i • e i)

theorem diagonal_map_form (e : OrthonormalBasis ι ℝ H) (f : ι → ℝ) (x y : H) :
    inner ℝ (diagonalMap e f x) y=∑ i, f i*(e.repr x i*e.repr y i) := by
  simp only [diagonalMap,sum_apply,smulRight_apply,innerSL_apply_apply,sum_inner,
    real_inner_smul_left,e.repr_apply_apply]
  apply Finset.sum_congr rfl; intro i _; ring

theorem diagonal_map_repr (e : OrthonormalBasis ι ℝ H) (f : ι → ℝ) (x : H) (i : ι) :
    e.repr (diagonalMap e f x) i=f i*e.repr x i := by
  classical
  rw [e.repr_apply_apply,real_inner_comm,diagonal_map_form]
  simp [e.repr_self,e.repr_apply_apply]

theorem coordinates_sq (e : OrthonormalBasis ι ℝ H) (x : H) :
    ∑ i, e.repr x i ^2=‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq (x:=x),← e.sum_inner_mul_inner x x]
  apply Finset.sum_congr rfl; intro i _
  rw [e.repr_apply_apply,real_inner_comm x,pow_two]

/-- Uniform norm bound for any finite spectral multiplier. -/
theorem diagonal_map_norm (e : OrthonormalBasis ι ℝ H) (f : ι → ℝ) {C : ℝ}
    (hc : 0≤C) (h : ∀ i, |f i|≤C) : ‖diagonalMap e f‖ ≤ C := by
  apply (diagonalMap e f).opNorm_le_bound hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow,←coordinates_sq e x,←coordinates_sq e (diagonalMap e f x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonal_map_repr,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [pow_le_pow_left₀ (abs_nonneg (f i)) (h i) 2, sq_abs (f i)]

private theorem min_difference_le (a s t : ℝ) : |min a s-min a t| ≤ |s-t| := by
  apply abs_sub_le_iff.mpr
  constructor <;> rcases le_total a s with h|h <;> rcases le_total a t with h'|h' <;>
    simp [h,h'] <;> linarith [le_abs_self (s-t),neg_le_abs (s-t)]

variable [FiniteDimensional ℝ H]
/-- The spectral cap min(A,tI), constructed from the actual spectral theorem. -/
noncomputable def finiteCap (A : H →L[ℝ] H) (hA : A.IsPositive) (t : ℝ) : H →L[ℝ] H :=
  diagonalMap (hA.isSymmetric.eigenvectorBasis rfl) (fun i => min (hA.isSymmetric.eigenvalues rfl i) t)

theorem finite_cap_eigen_bounds (A : H →L[ℝ] H) (hA : A.IsPositive) :
    ∀ i, 0 ≤ hA.isSymmetric.eigenvalues rfl i ∧ hA.isSymmetric.eigenvalues rfl i ≤ ‖A‖ := by
  intro i
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have he : A (e i)=l i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have he1 : ‖e i‖=1 := e.orthonormal.1 i
  have h := hA.inner_nonneg_left (e i)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,he1,one_pow,mul_one] at h
  have bound := A.le_opNorm (e i)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,he1,mul_one,mul_one] at bound
  exact ⟨h,bound⟩

theorem finite_cap_norm_lipschitz (A : H →L[ℝ] H) (hA : A.IsPositive) (s t : ℝ) :
    ‖finiteCap A hA s-finiteCap A hA t‖ ≤ |s-t| := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have heq : finiteCap A hA s-finiteCap A hA t =
      diagonalMap e (fun i => min (l i) s-min (l i) t) := by
    ext x
    apply e.repr.injective
    ext i
    simp only [sub_apply,finiteCap,map_sub,PiLp.sub_apply,diagonal_map_repr,e,l]
    ring
  rw [heq]
  exact diagonal_map_norm e _ (abs_nonneg _) (fun i => min_difference_le (l i) s t)

theorem finite_cap_at_norm (A : H →L[ℝ] H) (hA : A.IsPositive) : finiteCap A hA ‖A‖=A := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  ext x
  apply e.repr.injective
  ext i
  rw [finiteCap,diagonal_map_repr,min_eq_left (finite_cap_eigen_bounds A hA i).2]
  exact (hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i).symm

/-- Sharp pointwise form bounds and self-adjoint positivity of the cap. -/
theorem finite_cap_form_bounds (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ} (ht : 0≤t) :
    (finiteCap A hA t).IsPositive ∧ ∀ x,
    inner ℝ (finiteCap A hA t x) x ≤ inner ℝ (A x) x ∧
      inner ℝ (finiteCap A hA t x) x ≤ t*‖x‖^2 := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have form (x y : H) : inner ℝ (finiteCap A hA t x) y=
      ∑ i, min (l i) t*(e.repr x i*e.repr y i) := diagonal_map_form .. 
  have full (x : H) : inner ℝ (A x) x=∑ i, l i*(e.repr x i*e.repr x i) := by
    rw [←finite_cap_at_norm A hA,finiteCap,diagonal_map_form]
    apply Finset.sum_congr rfl; intro i _
    rw [min_eq_left (finite_cap_eigen_bounds A hA i).2]
  refine ⟨?_,?_⟩
  · apply ((finiteCap A hA t).isPositive_iff).mpr
    constructor
    · intro x y
      change inner ℝ (finiteCap A hA t x) y=inner ℝ x (finiteCap A hA t y)
      rw [real_inner_comm (finiteCap A hA t y) x,form,form]
      apply Finset.sum_congr rfl; intro i _; ring
    · intro x; rw [form]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_min (finite_cap_eigen_bounds A hA i).1 ht) (mul_self_nonneg _)
  · intro x
    rw [form,full,←coordinates_sq e x,Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (min_le_left ..) (mul_self_nonneg _))
    · apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (min_le_right ..) (mul_self_nonneg _)

/-- At a positive lower spectral edge, capping is multiplication by m on the positive range. -/
theorem finite_cap_at_gap (A : H →L[ℝ] H) (hA : A.IsPositive) {m : ℝ} (hm : 0≤m)
    (hD : ∀ x ∈ A.kerᗮ, m*‖x‖^2 ≤ inner ℝ (A x) x) :
    finiteCap A hA m=m • A.kerᗮ.starProjection := by
  classical
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have agree (i) : finiteCap A hA m (e i)=(m • A.kerᗮ.starProjection) (e i) := by
    have he : A (e i)=l i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
    have eq : finiteCap A hA m (e i) = (min (l i) m) • e i := by
      apply e.repr.injective; ext j
      change e.repr (diagonalMap e _ (e i)) j=_
      rw [diagonal_map_repr]
      by_cases h : i=j
      · subst j; simp [e.repr_self,l]
      · simp [e.repr_self,Ne.symm h]
    rw [eq,smul_apply]
    by_cases h : l i=0
    · have hz : e i ∈ A.ker := by change A (e i)=0; simp [he,h]
      have horth : e i∈A.kerᗮᗮ := Submodule.le_orthogonal_orthogonal _ hz
      rw [h,min_eq_left hm,(A.kerᗮ.starProjection_apply_eq_zero_iff).mpr horth,zero_smul,smul_zero]
    · have hz : e i∈A.kerᗮ := by
        intro y hy
        have hh := hA.isSymmetric y (e i)
        change inner ℝ (A y) (e i)=inner ℝ y (A (e i)) at hh
        rw [show A y=0 from hy,he,inner_zero_left,real_inner_smul_right] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left h
      have hb := hD (e i) hz
      rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1 i,one_pow,mul_one,mul_one] at hb
      rw [min_eq_right hb,Submodule.starProjection_eq_self_iff.mpr hz]
  ext x
  conv_lhs => rw [← e.sum_repr x]
  conv_rhs => rw [← e.sum_repr x]
  simp only [map_sum,map_smul,agree]

theorem finite_cap_form_concave (A : H →L[ℝ] H) (hA : A.IsPositive) (x : H) :
    ConcaveOn ℝ Set.univ (fun t => inner ℝ (finiteCap A hA t x) x) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul,finiteCap,diagonal_map_form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let l := hA.isSymmetric.eigenvalues rfl i
  let w := (hA.isSymmetric.eigenvectorBasis rfl).repr x i * (hA.isSymmetric.eigenvectorBasis rfl).repr x i
  have m₁ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left l s) ha)
    (mul_le_mul_of_nonneg_left (min_le_left l t) hb)
  have m₂ := add_le_add (mul_le_mul_of_nonneg_left (min_le_right l s) ha)
    (mul_le_mul_of_nonneg_left (min_le_right l t) hb)
  have hl : a*l+b*l=l := by rw [←add_mul,hab,one_mul]
  have hm := mul_le_mul_of_nonneg_right (le_min (m₁.trans hl.le) m₂) (show 0≤w from mul_self_nonneg _)
  change a*(min l s*w)+b*(min l t*w) ≤ _
  simpa only [add_mul,mul_assoc] using hm

/-- Compression profile using the actual Rayleigh infimum (on a nonempty unit sphere). -/
noncomputable def capProfile (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H) (t : ℝ) :=
  sInf {r : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (finiteCap A hA t (x:H)) (x:H)=r}

private theorem cap_profile_glb (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H)
    (v : N) (hv : ‖v‖=1) (t : ℝ) :
    IsGLB {r : ℝ | ∃ x : N, ‖x‖=1 ∧ inner ℝ (finiteCap A hA t (x:H)) (x:H)=r}
      (capProfile A hA N t) := by
  unfold capProfile
  apply isGLB_csInf
  · exact ⟨_,v,hv,rfl⟩
  refine ⟨-‖finiteCap A hA t‖,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have h := real_inner_le_norm (-finiteCap A hA t (x:H)) (x:H)
  have h' := (finiteCap A hA t).le_opNorm (x:H)
  have hn : ‖(x:H)‖=1 := hx
  rw [inner_neg_left,norm_neg,hn,mul_one] at h
  rw [hn,mul_one] at h'
  linarith

theorem finite_cap_profile_lipschitz (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H)
    (v : N) (hv : ‖v‖=1) : LipschitzWith 1 (capProfile A hA N) := by
  have step (s t : ℝ) : capProfile A hA N s-|s-t|≤capProfile A hA N t := by
    apply (cap_profile_glb A hA N v hv t).2
    rintro _ ⟨x,hx,rfl⟩
    have hlow := (cap_profile_glb A hA N v hv s).1 ⟨x,hx,rfl⟩
    have hn : ‖(x:H)‖=1 := hx
    have hform := real_inner_le_norm ((finiteCap A hA s-finiteCap A hA t) (x:H)) (x:H)
    have hop := (finiteCap A hA s-finiteCap A hA t).le_opNorm (x:H)
    rw [sub_apply,inner_sub_left,hn,mul_one] at hform
    rw [sub_apply,hn,mul_one] at hop
    linarith only [hlow,hform,hop,finite_cap_norm_lipschitz A hA s t]
  apply LipschitzWith.of_dist_le_mul; intro s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  apply abs_sub_le_iff.mpr
  have h := step t s
  rw [abs_sub_comm t s] at h
  constructor <;> linarith [step s t]

theorem finite_cap_profile_concave (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H)
    (v : N) (hv : ‖v‖=1) : ConcaveOn ℝ Set.univ (capProfile A hA N) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb hab
  apply (cap_profile_glb A hA N v hv _).2
  rintro _ ⟨x,hx,rfl⟩
  have h₁ := (cap_profile_glb A hA N v hv s).1 ⟨x,hx,rfl⟩
  have h₂ := (cap_profile_glb A hA N v hv t).1 ⟨x,hx,rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans
    ((finite_cap_form_concave A hA (x:H)).2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab)
end Saddle
