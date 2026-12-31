import Saddle.Angle
import Saddle.RealPolynomialBridge
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Saddle
open BigOperators ContinuousLinearMap

section Finite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- Spectral-coordinate projection onto the indicated subset of a finite orthonormal basis. -/
noncomputable def coordinateCut (e : OrthonormalBasis ι ℝ H) (p : ι → Prop)
    (x : H) : H := by
  classical
  exact e.repr.symm (WithLp.toLp 2 (fun i => if p i then e.repr x i else 0))

theorem coordinateCut_repr (e : OrthonormalBasis ι ℝ H) (p : ι → Prop)
    [DecidablePred p] (x : H) (i : ι) :
    e.repr (coordinateCut e p x) i = if p i then e.repr x i else 0 := by
  classical
  simp [coordinateCut]

private theorem coordinate_inner (e : OrthonormalBasis ι ℝ H) (x y : H) :
    (∑ i, e.repr x i * e.repr y i) = inner ℝ x y := by
  rw [← e.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [e.repr_apply_apply,e.repr_apply_apply,real_inner_comm x (e i)]

/-- In eigenvalue coordinates this uses the closed high interval and positive support. -/
noncomputable def spectralCut (A : H →L[ℝ] H) (hA : A.IsPositive) [FiniteDimensional ℝ H]
    (p : ℝ → Prop) : H → H :=
  coordinateCut (hA.isSymmetric.eigenvectorBasis rfl)
    (fun i => p (hA.isSymmetric.eigenvalues rfl i))


/-- Vectors whose eigenbasis coordinates vanish below the closed cut. -/
noncomputable def finiteThresholdSpace (A : H →L[ℝ] H) (hA : A.IsPositive)
    [FiniteDimensional ℝ H] (t : ℝ) : Submodule ℝ H where
  carrier := {x | ∀ i, hA.isSymmetric.eigenvalues rfl i < t →
    (hA.isSymmetric.eigenvectorBasis rfl).repr x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem finiteThreshold_projection (A : H →L[ℝ] H) (hA : A.IsPositive)
    [FiniteDimensional ℝ H] (t : ℝ) (x : H) :
    spectralCut A hA (t ≤ ·) x = (finiteThresholdSpace A hA t).starProjection x := by
  classical
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  change coordinateCut e (fun i => t ≤ l i) x = _
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro i hi
    change e.repr (coordinateCut e (fun i => t ≤ l i) x) i = 0
    rw [coordinateCut_repr,ite_eq_right (not_le.mpr hi)]
  · intro u hu
    rw [← coordinate_inner e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : t ≤ l i
    · simp [map_sub,coordinateCut_repr,h]
    · have he : e.repr u i = 0 := hu i (lt_of_not_ge h)
      simp [he]

/-- Nesting, the high-band form bound and invariance follow from the positive
operator itself and its finite-dimensional spectral theorem. -/
theorem finiteThreshold_spec (A : H →L[ℝ] H) (hA : A.IsPositive)
    [FiniteDimensional ℝ H] {t : ℝ} (ht : 0 < t) :
    finiteThresholdSpace A hA t ≤ A.kerᗮ ∧
    (∀ z ∈ finiteThresholdSpace A hA t, t*‖z‖^2 ≤ inner ℝ (A z) z) ∧
    (∀ z ∈ finiteThresholdSpace A hA t, A z ∈ finiteThresholdSpace A hA t) := by
  classical
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have hc (x : H) (i) : e.repr (A x) i = l i * e.repr x i :=
    hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i
  refine ⟨?_,?_,?_⟩
  · intro z hz u hu
    rw [← coordinate_inner e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : l i < t
    · have hzero : e.repr z i = 0 := hz i h
      simp [hzero]
    · have hpos : 0 < l i := ht.trans_le (le_of_not_gt h)
      have hy := hc u i
      have hu' : A u = 0 := hu
      rw [hu'] at hy
      have hprod : l i * e.repr u i = 0 := by simpa using hy.symm
      simp [((mul_eq_zero.mp hprod).resolve_left hpos.ne')]
  · intro z hz
    rw [← real_inner_self_eq_norm_sq (x:=z), ← coordinate_inner e, ← coordinate_inner e,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hc]
    by_cases h : l i < t
    · have hzero : e.repr z i = 0 := hz i h
      simp [hzero]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sq_nonneg (e.repr z i))]
  · intro z hz i hi
    change e.repr (A z) i = 0
    rw [hc,show e.repr z i = 0 from hz i hi,mul_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The finite-dimensional positive edge, with the actual threshold cut
constructed from A. Only lower-bound data for the two angles are needed. -/
theorem finite_spectral_threshold_exclusion [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {m t b k j s : ℝ} (hm : 0 < m) (hmt : m ≤ t) (hb : 0 < b)
    (hk : 0 < k) (hk1 : k ≤ 1) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hK : ∀ n, B n = 0 → k*‖n‖ ≤ ‖A.kerᗮ.starProjection n‖)
    (hJ : ∀ n, B n = 0 → j*‖n‖ ≤ ‖spectralCut A hA (t ≤ ·) n‖)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) (hs : 0 < s)
    (hsmall : s < edge b m t k j) : s ∉ spectrum ℝ (block A B) := by
  obtain ⟨hed,hE,hI⟩ := finiteThreshold_spec A hA (hm.trans_le hmt)
  apply invariant_threshold_exclusion A B hA (finiteThresholdSpace A hA t) hed hm hmt hb hk hk1
    hj hjk hD hE hI hK _ hB hs hsmall
  intro n hn
  simpa only [finiteThreshold_projection] using hJ n hn

end Finite
section Resolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a positive bounded operator the strictly shifted map is invertible
as a continuous linear map, with an actual bounded inverse. -/
theorem shifted_positive_inverse (A : H →L[ℝ] H) (hA : A.IsPositive)
    {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    ∃ R : H →L[ℝ] H,
      (∀ n, d • R n + s • A (R n) = n) ∧ (∀ x, R (d • x + s • A x) = x) := by
  let T : H →L[ℝ] H := d • ContinuousLinearMap.id ℝ H + s • A
  have hco (x : H) : d*‖x‖^2 ≤ inner ℝ (T x) x := by
    change _ ≤ inner ℝ (d • x + s • A x) x
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [mul_nonneg hs (hA.inner_nonneg_left x)]
  obtain ⟨hi,ho⟩ := coercive_bijective T hd hco
  let W := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr ho)
  exact ⟨W.symm.toContinuousLinearMap, W.apply_symm_apply, W.symm_apply_apply⟩

/-- The first compressed resolvent estimate in the proof of the two-threshold
theorem, on arbitrary real Hilbert spaces. E is a closed invariant high subspace. -/
theorem compressed_resolvent_bound (A : H →L[ℝ] H) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hed : E ≤ A.kerᗮ)
    {d s m t : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hm : 0 ≤ m) (hmt : m ≤ t)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E) :
    ∃ R : H →L[ℝ] H,
      (∀ n, d • R n + s • A (R n) = n) ∧ (∀ x, R (d • x + s • A x) = x) ∧
      ∀ n, inner ℝ (R n) n ≤
        d⁻¹*‖n‖^2 - (d⁻¹-(d+s*m)⁻¹)*‖A.kerᗮ.starProjection n‖^2
          - ((d+s*m)⁻¹-(d+s*t)⁻¹)*‖E.starProjection n‖^2 := by
  obtain ⟨R,hR,hL⟩ := shifted_positive_inverse A hA hd hs
  refine ⟨R,hR,hL,?_⟩
  intro n
  let D := A.kerᗮ
  let x := R n
  let U : Fin 3 → H → H := ![fun v => v-D.starProjection v,
    fun v => D.starProjection v - E.starProjection v, fun v => E.starProjection v]
  have split (v w : H) : inner ℝ (U 0 v) (U 0 w) + inner ℝ (U 1 v) (U 1 w) +
      inner ℝ (U 2 v) (U 2 w) = inner ℝ v w := by
    have h := split_inner E (D.starProjection v) (D.starProjection w)
    simp only [nested_proj D E hed] at h
    change inner ℝ (v-D.starProjection v) (w-D.starProjection w) +
      inner ℝ (D.starProjection v-E.starProjection v) (D.starProjection w-E.starProjection w) +
      inner ℝ (E.starProjection v) (E.starProjection w) = _
    linarith only [split_inner D v w,h]
  have full (v : H) := split v v
  simp only [real_inner_self_eq_norm_sq] at full
  have mid (v : H) : ‖U 1 v‖^2+‖U 2 v‖^2 = ‖D.starProjection v‖^2 := by
    change ‖D.starProjection v - E.starProjection v‖^2+‖E.starProjection v‖^2 = _
    simpa only [nested_proj D E hed,real_inner_self_eq_norm_sq] using
      split_inner E (D.starProjection v) (D.starProjection v)
  have hdm : 0 < d+s*m := by positivity
  have ht := hm.trans hmt
  have hdt : 0 < d+s*t := by positivity
  have w₀ := square_bound hd 1 (U 0 x) (U 0 n)
  have w₁ := square_bound hdm 1 (U 1 x) (U 1 n)
  have w₂ := square_bound hdt 1 (U 2 x) (U 2 n)
  simp only [mul_one,one_pow,one_div] at w₀ w₁ w₂
  have hx : inner ℝ x n = d*‖x‖^2 + s*inner ℝ (A x) x := by
    calc
      inner ℝ x n = inner ℝ (d • x + s • A x) x := by rw [hR]; exact real_inner_comm _ _
      _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq]
  have hxE := invariant_band_energy A hA E hed hD hE hI x
  change m*‖D.starProjection x‖^2 + (t-m)*‖U 2 x‖^2 ≤ inner ℝ (A x) x at hxE
  change inner ℝ x n ≤ d⁻¹*‖n‖^2-(d⁻¹-(d+s*m)⁻¹)*‖D.starProjection n‖^2
    -((d+s*m)⁻¹-(d+s*t)⁻¹)*‖U 2 n‖^2
  nlinarith only [w₀,w₁,w₂,split x n, hx, congrArg (d*·) (full x),
    congrArg (d⁻¹*·) (full n), congrArg ((s*m)*·) (mid x),
    congrArg (d⁻¹*·) (mid n), congrArg ((d+s*m)⁻¹*·) (mid n),
    mul_le_mul_of_nonneg_left hxE hs]

/-- The second compressed resolvent estimate, with the envelope and the unit
normalization in the manuscript. The map R realizes the actual inverse. -/
theorem compressed_resolvent_envelope (A : H →L[ℝ] H) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] (hed : E ≤ A.kerᗮ)
    {b s m t k j : ℝ} (hs : 0 < s) (hsb : s < b) (hm : 0 ≤ m) (hmt : m ≤ t)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E) :
    ∃ R : H →L[ℝ] H,
      (∀ n, (b^2-s^2) • R n + s • A (R n) = n) ∧
      (∀ x, R ((b^2-s^2) • x + s • A x) = x) ∧
      ∀ n, ‖n‖ = 1 → k^2 ≤ ‖A.kerᗮ.starProjection n‖^2 →
        j^2 ≤ ‖E.starProjection n‖^2 → b^2*inner ℝ (R n) n ≤ envelope b m t k j s := by
  let d := b^2-s^2
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hsb) (by linarith : 0 < b+s)]
  obtain ⟨R,hR,hL,hQ⟩ := compressed_resolvent_bound A hA E hed hd hs.le hm hmt hD hE hI
  refine ⟨R,hR,hL,?_⟩
  intro n hn hk hj
  have h₁ := hQ n
  rw [hn,one_pow,mul_one] at h₁
  have hdm : 0 < d+s*m := by positivity
  have lo : (d+s*m)⁻¹ ≤ d⁻¹ := inv_anti₀ hd (le_add_of_nonneg_right (mul_nonneg hs.le hm))
  have hi : (d+s*t)⁻¹ ≤ (d+s*m)⁻¹ :=
    inv_anti₀ hdm (by linarith only [mul_le_mul_of_nonneg_left hmt hs.le])
  have h := (h₁.trans (tail_bound lo hi hk hj))
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have hden (a : ℝ) : d+s*a = b^2+s*a-s^2 := by dsimp [d]; ring
  simpa only [hden, d, envelope, div_eq_mul_inv] using h'

end Resolvent

/-- The finite-dimensional two-threshold exclusion evaluated at the two infima
over unit vectors in the actual constraint kernel. -/
theorem finite_spectral_gap_exclusion {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (n₀ : B.ker) (hn₀ : ‖n₀‖=1) {m t b s : ℝ} (hm : 0<m) (hmt : m≤t) (hb : 0<b)
    (hk : 0 < projectionGap B.ker A.kerᗮ)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0<s) (hsm : s < edge b m t (projectionGap B.ker A.kerᗮ)
      (projectionGap B.ker (finiteThresholdSpace A hA t))) :
    s ∉ spectrum ℝ (block A B) := by
  obtain ⟨hed,hE,hI⟩ := finiteThreshold_spec A hA (hm.trans_le hmt)
  exact cutoff_gap_exclusion A B hA (finiteThresholdSpace A hA t) hed n₀ hn₀ hm hmt hb hk
    hD hE hI hB hs hsm

section PowerCut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded convex sequence of real numbers cannot initially increase. -/
private theorem bounded_convex_first (a : ℕ → ℝ) {C : ℝ} (hC : ∀ n, a n ≤ C)
    (hconv : ∀ n, 2*a (n+1) ≤ a n + a (n+2)) : a 1 ≤ a 0 := by
  by_contra! hn
  have hdiff (n : ℕ) : a 1-a 0 ≤ a (n+1)-a n := by
    induction n with
    | zero => rfl
    | succ n ih => linarith only [ih,hconv n]
  have hlin (n : ℕ) : n*(a 1-a 0)+a 0 ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih,hdiff n]
  obtain ⟨n,hn'⟩ := exists_nat_gt ((C - a 0)/(a 1-a 0))
  have := (div_lt_iff₀ (sub_pos.mpr hn)).mp hn'
  linarith only [this,hlin n,hC n]

/-- Vectors with uniformly bounded orbits of the normalized shifted operator. -/
def boundedOrbit (T : H →L[ℝ] H) : Submodule ℝ H where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖(T^n) x‖ ≤ C}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro c x ⟨C,hC⟩
    refine ⟨‖c‖*C,fun n => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

private theorem orbit_invariant (T : H →L[ℝ] H) {x : H} (hx : x ∈ boundedOrbit T) :
    T x ∈ boundedOrbit T := by
  obtain ⟨C,hC⟩ := hx
  exact ⟨C,fun n => by simpa only [pow_succ,mul_apply_eq_comp] using hC (n+1)⟩

/-- Convexity of squared norms of powers yields a sharp contraction bound on
the entire bounded-orbit subspace, with no compactness hypothesis. -/
theorem boundedOrbit_contraction (T : H →L[ℝ] H) (hsym : T.IsSymmetric)
    {x : H} (hx : x ∈ boundedOrbit T) : ‖T x‖ ≤ ‖x‖ := by
  obtain ⟨C,hC⟩ := hx
  let a (n : ℕ) := ‖(T^n) x‖^2
  have hbd (n : ℕ) : a n ≤ C^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  have hcv (n : ℕ) : 2*a (n+1) ≤ a n + a (n+2) := by
    let z := (T^n) x
    have he := norm_sub_sq_real (T (T z)) z
    have hpair : inner ℝ (T (T z)) z = ‖T z‖^2 :=
      (hsym (T z) z).trans (real_inner_self_eq_norm_sq _)
    rw [hpair] at he
    dsimp [a]
    simp only [pow_succ',mul_apply_eq_comp]
    nlinarith only [he,sq_nonneg ‖T (T z)-z‖]
  have h := bounded_convex_first a hbd hcv
  simp only [a,pow_one,pow_zero,one_apply_eq_self] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- Bounded orbits for a self-adjoint operator form a closed subspace. -/
theorem boundedOrbit_closed (T : H →L[ℝ] H) (hsym : T.IsSymmetric) :
    IsClosed ((boundedOrbit T : Submodule ℝ H) : Set H) := by
  have hor (x : H) (hx : x ∈ boundedOrbit T) (n : ℕ) :
      (T^n) x ∈ boundedOrbit T ∧ ‖(T^n) x‖ ≤ ‖x‖ := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact ⟨orbit_invariant T ih.1,(boundedOrbit_contraction T hsym ih.1).trans ih.2⟩
  have heq : ((boundedOrbit T : Submodule ℝ H) : Set H) =
      ⋂ n : ℕ, {x : H | ‖(T^n) x‖ ≤ ‖x‖} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun hx n => (hor x hx n).2,fun h => ⟨‖x‖,h⟩⟩
  rw [heq]
  exact isClosed_iInter (fun n => isClosed_le (T^n).continuous.norm continuous_norm)

/-- An affine decreasing rescaling. Its spectral multiplier is positive on
the spectrum of A and crosses one at t. -/
noncomputable def thresholdShift (A : H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  (‖A‖+1)⁻¹ • ((‖A‖+1+t) • ContinuousLinearMap.id ℝ H - A)

/-- Canonical intrinsic closed high subspace, including the eigenspace at t. -/
noncomputable def powerThresholdSpace (A : H →L[ℝ] H) (t : ℝ) : Submodule ℝ H :=
  boundedOrbit (thresholdShift A t)

private theorem thresholdShift_symmetric (A : H →L[ℝ] H) (hA : A.IsPositive) (t : ℝ) :
    (thresholdShift A t).IsSymmetric := by
  intro x y
  change inner ℝ ((‖A‖+1)⁻¹ • ((‖A‖+1+t) • x - A x)) y =
    inner ℝ x ((‖A‖+1)⁻¹ • ((‖A‖+1+t) • y - A y))
  rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,show inner ℝ (A x) y = inner ℝ x (A y) from hA.isSymmetric x y]

variable [CompleteSpace H]

/-- The canonical subspace has an actual orthogonal projection. -/
theorem powerThreshold_complete (A : H →L[ℝ] H) (hA : A.IsPositive) (t : ℝ) :
    CompleteSpace (powerThresholdSpace A t) :=
  (boundedOrbit_closed _ (thresholdShift_symmetric A hA t)).completeSpace_coe

/-- The threshold space supplies all subspace hypotheses of the Hilbert-space
two-threshold proof from A alone. -/
theorem powerThreshold_spec (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ} (ht : 0 < t) :
    powerThresholdSpace A t ≤ A.kerᗮ ∧
    (∀ z ∈ powerThresholdSpace A t, t*‖z‖^2 ≤ inner ℝ (A z) z) ∧
    (∀ z ∈ powerThresholdSpace A t, A z ∈ powerThresholdSpace A t) := by
  let E := powerThresholdSpace A t
  let T := thresholdShift A t
  let : CompleteSpace E := powerThreshold_complete A hA t
  let c := ‖A‖+1
  have hc : 0 < c := by dsimp [c]; positivity
  have sh (z : H) : T z = c⁻¹ • ((c+t) • z - A z) := rfl
  have restore (z : H) : A z = (c+t) • z - c • T z := by
    rw [sh,smul_smul,mul_inv_cancel₀ hc.ne',one_smul,sub_sub_cancel]
  have he (z : H) (hz : z ∈ E) : t*‖z‖^2 ≤ inner ℝ (A z) z := by
    have con := boundedOrbit_contraction T (thresholdShift_symmetric A hA t) hz
    have hform := (real_inner_le_norm (T z) z).trans
      (mul_le_mul_of_nonneg_right con (norm_nonneg _))
    calc
      t*‖z‖^2 ≤ (c+t)*‖z‖^2-c*inner ℝ (T z) z := by
        nlinarith only [mul_le_mul_of_nonneg_left hform hc.le]
      _ = inner ℝ (A z) z := by
        rw [restore z]
        rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hi (z : H) (hz : z ∈ E) : A z ∈ E := by
    rw [restore]
    exact E.sub_mem (E.smul_mem _ hz) (E.smul_mem _ (orbit_invariant T hz))
  refine ⟨?_,he,hi⟩
  intro z hz u hu
  let y := E.starProjection u
  have hy : y ∈ E := (E.orthogonalProjectionOnto u).property
  have horth := E.starProjection_inner_eq_zero u (A y) (hi y hy)
  change inner ℝ (u-y) (A y) = 0 at horth
  rw [inner_sub_left,← show inner ℝ (A u) y = inner ℝ u (A y) from hA.isSymmetric u y,show A u = 0 from hu,inner_zero_left,
    real_inner_comm (A y) y] at horth
  have lower := he y hy
  have yzero : y=0 := by
    apply norm_eq_zero.mp
    by_contra hy
    have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    linarith only [mul_pos ht (sq_pos_of_pos hypos), lower, horth]
  have horthu := E.starProjection_apply_eq_zero_iff.mp yzero
  exact (real_inner_comm _ _).trans (horthu z hz)

/-- Canonical two-threshold enclosure for arbitrary real Hilbert spaces.
The angles are infima over the actual constraint kernel. -/
theorem power_spectral_gap_exclusion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (n₀ : B.ker) (hn₀ : ‖n₀‖=1) {m t b s : ℝ} (hm : 0<m) (hmt : m≤t) (hb : 0<b)
    (hk : 0 < projectionGap B.ker A.kerᗮ)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) (hs : 0<s) :
    letI : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
    s < edge b m t (projectionGap B.ker A.kerᗮ)
      (projectionGap B.ker (powerThresholdSpace A t)) → s ∉ spectrum ℝ (block A B) := by
  let : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
  obtain ⟨hed,hE,hI⟩ := powerThreshold_spec A hA (hm.trans_le hmt)
  exact cutoff_gap_exclusion A B hA _ hed n₀ hn₀ hm hmt hb hk hD hE hI hB hs

omit [CompleteSpace H] in
/-- Every invariant subspace with the high-band form inequality lies in the
bounded-orbit cut. Thus the cut is intrinsically the largest such subspace. -/
theorem powerThreshold_maximal (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ}
    (ht : 0 ≤ t) (F : Submodule ℝ H)
    (hinv : ∀ z ∈ F, A z ∈ F) (hhi : ∀ z ∈ F, t*‖z‖^2 ≤ inner ℝ (A z) z) :
    F ≤ powerThresholdSpace A t := by
  let c := ‖A‖+1
  have hc : 0 < c := by dsimp [c]; positivity
  let T := thresholdShift A t
  have sh (z : H) : T z = c⁻¹ • ((c+t) • z - A z) := rfl
  have form (z : H) : inner ℝ (T z) z =
      c⁻¹*((c+t)*‖z‖^2-inner ℝ (A z) z) := by
    rw [sh,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hpos (z : H) : 0 ≤ inner ℝ (T z) z := by
    rw [form]
    apply mul_nonneg (inv_nonneg.mpr hc.le)
    have hbound := (real_inner_le_norm (A z) z).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm z) (norm_nonneg _))
    dsimp [c]
    nlinarith only [hbound,mul_nonneg ht (sq_nonneg ‖z‖),sq_nonneg ‖z‖]
  have hu (z : H) (hz : z ∈ F) : inner ℝ (T z) z ≤ ‖z‖^2 := by
    rw [form,← div_eq_inv_mul,div_le_iff₀ hc]
    linarith only [hhi z hz]
  have hT (z : H) (hz : z ∈ F) : T z ∈ F := by
    rw [sh]
    exact F.smul_mem _ (F.sub_mem (F.smul_mem _ hz) (hinv z hz))
  have hnorm (z : H) (hz : z ∈ F) : ‖T z‖ ≤ ‖z‖ := by
    let v := T z
    have h₀ := hpos (z-v)
    have hs : inner ℝ (T v) z = inner ℝ v (T z) := thresholdShift_symmetric A hA t v z
    simp only [map_sub,inner_sub_left,inner_sub_right,hs] at h₀
    change 0 ≤ (inner ℝ (T z) z - inner ℝ (T z) v) -
      (inner ℝ v (T z) - inner ℝ (T v) v) at h₀
    have hid : inner ℝ (T z) v = ‖T z‖^2 := real_inner_self_eq_norm_sq _
    rw [hid] at h₀
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [h₀,hu z hz,hu v (hT z hz)]
  intro x hx
  refine ⟨‖x‖,fun n => ?_⟩
  suffices h : (T^n) x ∈ F ∧ ‖(T^n) x‖ ≤ ‖x‖ from h.2
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ⟨hT _ ih.1,(hnorm _ ih.1).trans ih.2⟩


/-- The compressed resolvent on the canonical high subspace, in any dimension. -/
theorem power_compressed_resolvent_envelope (A : H →L[ℝ] H) (hA : A.IsPositive)
    {b s m t k j : ℝ} (hs : 0 < s) (hsb : s < b) (hm : 0 < m) (hmt : m ≤ t)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z) :
    letI : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
    ∃ R : H →L[ℝ] H,
      (∀ n, (b^2-s^2) • R n + s • A (R n) = n) ∧
      (∀ x, R ((b^2-s^2) • x + s • A x) = x) ∧
      ∀ n, ‖n‖ = 1 → k^2 ≤ ‖A.kerᗮ.starProjection n‖^2 →
        j^2 ≤ ‖(powerThresholdSpace A t).starProjection n‖^2 →
        b^2*inner ℝ (R n) n ≤ envelope b m t k j s := by
  let : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
  obtain ⟨hed,hE,hI⟩ := powerThreshold_spec A hA (hm.trans_le hmt)
  exact compressed_resolvent_envelope A hA _ hed hs hsb hm.le hmt hD hE hI

omit [CompleteSpace H] in
/-- An actual low eigenvector is orthogonal to any invariant high subspace. -/
private theorem lowEigen_orthogonal (A : H →L[ℝ] H) (hA : A.IsPositive)
    (E : Submodule ℝ H) [E.HasOrthogonalProjection] {t a : ℝ} (ha : a < t)
    (he : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hi : ∀ z ∈ E, A z ∈ E) {u : H} (hu : A u = a • u) : u ∈ Eᗮ := by
  let y := E.starProjection u
  have hy : y ∈ E := (E.orthogonalProjectionOnto u).property
  have h₀ := E.starProjection_inner_eq_zero u y hy
  have h₁ := E.starProjection_inner_eq_zero u (A y) (hi y hy)
  change inner ℝ (u-y) y=0 at h₀
  change inner ℝ (u-y) (A y)=0 at h₁
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₀
  rw [inner_sub_left,← show inner ℝ (A u) y=inner ℝ u (A y) from hA.isSymmetric u y,
    hu,real_inner_smul_left,real_inner_comm (A y) y] at h₁
  apply E.starProjection_apply_eq_zero_iff.mp
  change y=0
  by_contra hy'
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hy')
  nlinarith only [h₁,he y hy,congrArg (a*·) (sub_eq_zero.mp h₀),
    mul_pos (sub_pos.mpr ha) hp]

/-- Agreement of the bounded-orbit and closed-interval eigenbasis definitions
in finite dimension, with no separation assumption at the threshold. -/
theorem powerThreshold_eq_finite [FiniteDimensional ℝ H]
    (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ} (ht : 0<t) :
    powerThresholdSpace A t = finiteThresholdSpace A hA t := by
  let : CompleteSpace (powerThresholdSpace A t) := powerThreshold_complete A hA t
  obtain ⟨_,hes,his⟩ := powerThreshold_spec A hA ht
  obtain ⟨_,hef,hif⟩ := finiteThreshold_spec A hA ht
  refine le_antisymm ?_ (powerThreshold_maximal A hA ht.le _ hif hef)
  intro x hx i hi
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let l := hA.isSymmetric.eigenvalues rfl
  have hu : A (e i) = l i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have h := lowEigen_orthogonal A hA (powerThresholdSpace A t) hi hes his hu
  change e.repr x i=0
  rw [e.repr_apply_apply,real_inner_comm x (e i)]
  exact h x hx

end PowerCut

section ScalarMeasure

open MeasureTheory Filter
open scoped MeasureTheory

/-- For a finite measure, bounded power moments of a nonnegative function
characterize essential support where that function is at most one. -/
theorem bounded_moments_iff_ae_le_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ n : ℕ, Integrable (fun x => (f x)^n) μ) :
    (∃ C : ℝ, ∀ n : ℕ, (∫ x, (f x)^n ∂μ) ≤ C) ↔ (∀ᵐ x ∂μ, f x ≤ 1) := by
  constructor
  · rintro ⟨C,hC⟩
    have hq (q : ℚ) : ∀ᵐ x ∂μ, 1 < (q : ℝ) → f x < (q : ℝ) := by
      by_cases hq : 1 < (q : ℝ)
      · let S := {x : X | (q : ℝ) ≤ f x}
        have hS : MeasurableSet S := measurableSet_le measurable_const hf
        have hμ : μ S = 0 := by
          by_contra! hne
          have hp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg
            (Ne.symm (fun h => hne ((measureReal_eq_zero_iff (μ:=μ) (s:=S) (measure_ne_top μ S)).mp h)))
          obtain ⟨n,hnq⟩ := pow_unbounded_of_one_lt (C / μ.real S) hq
          have hg (x) (hx : x ∈ S) : (q:ℝ)^n ≤ (f x)^n :=
            pow_le_pow_left₀ (by linarith) hx n
          have hle := setIntegral_mono_on (μ:=μ) (s:=S) (integrable_const ((q:ℝ)^n)).integrableOn
            (hi n).integrableOn hS hg
          rw [setIntegral_const, smul_eq_mul] at hle
          have hle' := setIntegral_le_integral (s:=S) (hi n)
            (ae_of_all _ (fun x => pow_nonneg (hn x) n))
          have hcontra := (div_lt_iff₀ hp).mp hnq
          linarith only [hle,hle',hcontra,hC n]
        have hl : ∀ᵐ x ∂μ, f x < (q : ℝ) := by
          rw [ae_iff]
          simpa only [not_lt] using hμ
        filter_upwards [hl] with x hx using fun _ => hx
      · exact ae_of_all _ (fun _ h => False.elim (hq h))
    filter_upwards [ae_all_iff.mpr hq] with x hx
    by_contra! h
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn h
    exact (hx q hq₁).not_gt hq₂
  · intro h
    refine ⟨μ.real Set.univ,fun n => ?_⟩
    have hp : (fun x => (f x)^n) ≤ᵐ[μ] (fun _ => (1:ℝ)) := by
      filter_upwards [h] with x hx using pow_le_one₀ (hn x) hx
    simpa only [integral_const,smul_eq_mul,mul_one] using
      integral_mono_ae (hi n) (integrable_const (1:ℝ)) hp


/-- Squared multiplier of the normalized affine shift in spectral coordinates. -/
noncomputable def thresholdMoment (L t a : ℝ) : ℝ := ((L+1+t-a)/(L+1))^2

/-- With the scalar spectral measure at x, bounded orbits are exactly the
vectors with zero spectral mass strictly below t. The measure interface is its
usual compact-support bound and its polynomial squared-norm identities. -/
theorem powerThreshold_mem_iff_spectralMass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →L[ℝ] H) (x : H) {t : ℝ} (ht : 0 ≤ t)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hupper : ∀ᵐ a ∂μ, a ≤ ‖A‖)
    (hi : ∀ n : ℕ, Integrable (fun a => (thresholdMoment ‖A‖ t a)^n) μ)
    (hm : ∀ n : ℕ, ‖((thresholdShift A t)^n) x‖^2 = ∫ a, (thresholdMoment ‖A‖ t a)^n ∂μ) :
    x ∈ powerThresholdSpace A t ↔ μ (Set.Iio t) = 0 := by
  let f := thresholdMoment ‖A‖ t
  have hf : Measurable f := by
    change Measurable (fun a : ℝ => ((‖A‖+1+t-a)/(‖A‖+1))^2)
    fun_prop
  have hn (a) : 0 ≤ f a := sq_nonneg _
  have equiv (a : ℝ) (ha : a ≤ ‖A‖) : f a ≤ 1 ↔ t ≤ a := by
    have hd : 0 < ‖A‖+1 := by positivity
    let v := (‖A‖+1+t-a)/(‖A‖+1)
    have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
    change v^2 ≤ 1 ↔ t ≤ a
    have htest : v^2 ≤ 1 ↔ v ≤ 1 := by
      constructor
      · intro h; exact le_of_sq_le_sq (by simpa using h : v^2 ≤ (1:ℝ)^2) zero_le_one
      · intro h; nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+v by linarith)]
    rw [htest,show v ≤ 1 ↔ ‖A‖+1+t-a ≤ 1*(‖A‖+1) from div_le_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hAe : (∀ᵐ a ∂μ, f a ≤ 1) ↔ μ (Set.Iio t)=0 := by
    have hcut : (∀ᵐ a ∂μ, t ≤ a) ↔ μ (Set.Iio t)=0 := by
      rw [ae_iff]
      simp only [not_le, Set.Iio_def]
    rw [← hcut]
    constructor
    · intro h; filter_upwards [hupper,h] with a ha hg using (equiv a ha).mp hg
    · intro h; filter_upwards [hupper,h] with a ha hg using (equiv a ha).mpr hg
  rw [← hAe,← bounded_moments_iff_ae_le_one μ f hf hn hi]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C^2,fun n => ?_⟩
    rw [← hm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  · rintro ⟨C,hC⟩
    refine ⟨Real.sqrt C,fun n => ?_⟩
    exact Real.le_sqrt_of_sq_le ((hm n).le.trans (hC n))

end ScalarMeasure

section PositivePart
open scoped InnerProductSpace BigOperators Polynomial
open ContinuousLinearMap Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem positive_interval_resolvent (A : H →L[ℝ] H) (hA : A.IsPositive)
    {c : ℝ} (hc : c ∉ Set.Icc 0 ‖A‖) : IsUnit (A - c • (1 : H →L[ℝ] H)) := by
  rcases lt_or_ge c 0 with hneg | hpos
  · apply isUnit_iff_bijective.mpr
    apply coercive_bijective _ (e:=-c) (by linarith)
    intro x
    change -c*‖x‖^2 ≤ inner ℝ (A x - c • x) x
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [hA.inner_nonneg_left x]
  · have hlt : ‖A‖ < c := lt_of_not_ge (fun h => hc ⟨hpos,h⟩)
    have hunit : IsUnit (c • (1 : H →L[ℝ] H)-A) := by
      apply isUnit_iff_bijective.mpr
      apply coercive_bijective _ (e:=c-‖A‖) (by linarith)
      intro x
      change (c-‖A‖)*‖x‖^2 ≤ inner ℝ (c • x - A x) x
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      have h := (real_inner_le_norm (A x) x).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))
      linarith
    simpa only [neg_sub] using hunit.neg

private noncomputable def shiftPolynomial (M t : ℝ) : Polynomial ℝ :=
  Polynomial.C (M+1)⁻¹ * (Polynomial.C (M+1+t)-Polynomial.X)

omit [CompleteSpace H] in
private theorem shiftPolynomial_aeval (A : H →L[ℝ] H) (t : ℝ) :
    Polynomial.aeval A (shiftPolynomial ‖A‖ t) = thresholdShift A t := by
  simp [shiftPolynomial,thresholdShift,Algebra.algebraMap_eq_smul_one,add_smul]
  rfl

/-- The positive-part construction needed only for the low side. The image is
contained in the canonical power cut and the remaining operator has norm at most t. -/
theorem positive_part_cut_witness (A : H →L[ℝ] H) (hA : A.IsPositive)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ G : H →L[ℝ] H, G.IsSymmetric ∧ ‖A-G‖ ≤ t ∧ ∀ x, G x ∈ powerThresholdSpace A t := by
  let M := ‖A‖
  let S := Set.Icc (0:ℝ) M
  let f (a : ℝ) := max (a-t) 0
  let ε (j : ℕ) : ℝ := 1/(j+1)
  have hM : 0 ≤ M := norm_nonneg _
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hsa (x y : H) : inner ℝ (A x) y = inner ℝ x (A y) := hA.isSymmetric x y
  have hne : S.Nonempty := ⟨0,le_rfl,hM⟩
  have hres (a : ℝ) (h : a ∉ S) := positive_interval_resolvent A hA h
  obtain ⟨p,G,hp,hG⟩ := exists_real_cfc_limit hsa hne hres (Set.Subset.rfl (s:=S)) f hfc
  have herr (i : ℕ) (a : ℝ) (ha : a ∈ S) : |(p i).eval a-f a| ≤ ε i := (hp i a ha).le
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos (n : ℕ) : 0 ≤ ε n := by dsimp [ε]; positivity
  refine ⟨G,?_,?_,?_⟩
  · intro x y
    have ev (x : H) : Tendsto (fun n => Polynomial.aeval A (p n) x) atTop (𝓝 (G x)) :=
      ((ContinuousLinearMap.apply ℝ H x).continuous.continuousAt.tendsto).comp hG
    have hl := (ev x).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y))
    have hr := (tendsto_const_nhds (x:=x)).inner (𝕜:=ℝ) (ev y)
    exact tendsto_nhds_unique (hl.congr (fun n => selfAdj_poly_isSelfAdj hsa (p n) x y)) hr
  · have hlim : Tendsto (fun n => Polynomial.aeval A (Polynomial.X - p n)) atTop (𝓝 (A-G)) := by
      simpa only [map_sub,Polynomial.aeval_X] using (tendsto_const_nhds (x:=A)).sub hG
    apply le_of_tendsto_of_tendsto hlim.norm
      (show Tendsto (fun n => t+ε n) atTop (𝓝 t) by simpa using (tendsto_const_nhds (x:=t)).add hε)
    refine Eventually.of_forall (fun n => selfAdj_poly_opNorm_le hsa hne hres _ (add_nonneg ht (hεpos n)) ?_)
    intro a ha
    rw [Polynomial.eval_sub,Polynomial.eval_X]
    have hclip : |a-f a| ≤ t := by
      dsimp [f]
      rcases le_total a t with h | h
      · rw [max_eq_right (by linarith),sub_zero,abs_of_nonneg ha.1]; exact h
      · rw [max_eq_left (by linarith),sub_sub_cancel,abs_of_nonneg ht]
    have er := herr n a ha
    calc
      |a-(p n).eval a| = |(a-f a)+(f a-(p n).eval a)| := by ring_nf
      _ ≤ |a-f a|+|f a-(p n).eval a| := abs_add_le _ _
      _ ≤ t+ε n := by rw [abs_sub_comm (f a)]; exact add_le_add hclip er
  · intro x
    let D := (M+1+t)/(M+1)
    have hd : 0 < M+1 := by positivity
    have hD : 0 ≤ D := div_nonneg (by linarith) hd.le
    refine ⟨M*‖x‖,fun n => ?_⟩
    let q := (shiftPolynomial M t)^n
    have hq : Polynomial.aeval A q = (thresholdShift A t)^n := by
      dsimp [q,M]; rw [map_pow,shiftPolynomial_aeval]
    have hqm (a : ℝ) : q.eval a = ((M+1+t-a)/(M+1))^n := by
      simp [q,shiftPolynomial,div_eq_inv_mul]
    suffices hbd : ‖(thresholdShift A t)^n * G‖ ≤ M from
      (( (thresholdShift A t)^n * G).le_opNorm x).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    have hlim : Tendsto (fun i => Polynomial.aeval A (q * p i)) atTop (𝓝 ((thresholdShift A t)^n*G)) := by
      simpa only [map_mul,hq] using (tendsto_const_nhds (x:=(thresholdShift A t)^n)).mul hG
    apply le_of_tendsto_of_tendsto hlim.norm
      (show Tendsto (fun i => M+D^n*ε i) atTop (𝓝 M) by
        simpa using (tendsto_const_nhds (x:=M)).add ((tendsto_const_nhds (x:=D^n)).mul hε))
    refine Eventually.of_forall fun i => selfAdj_poly_opNorm_le hsa hne hres _ (add_nonneg hM
      (mul_nonneg (pow_nonneg hD n) (hεpos i))) ?_
    intro a ha
    let v := (M+1+t-a)/(M+1)
    have hv : 0 ≤ v := div_nonneg (by linarith only [ha.2,ht]) hd.le
    have hvD : v ≤ D := div_le_div_of_nonneg_right (by linarith only [ha.1]) hd.le
    have hqa : |q.eval a| ≤ D^n := by rw [hqm,abs_of_nonneg (pow_nonneg hv n)]; exact pow_le_pow_left₀ hv hvD n
    have hqf : |q.eval a*f a| ≤ M := by
      by_cases h : t≤a
      · have hv1 : v ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
        have hff : f a = a-t := max_eq_left (by linarith)
        rw [hqm,hff,abs_of_nonneg (mul_nonneg (pow_nonneg hv n) (by linarith))]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hv hv1) (by linarith : 0 ≤ a-t)).trans (by linarith only [ha.2,ht])
      · rw [show f a = 0 from max_eq_right (by linarith),mul_zero,abs_zero]; exact hM
    rw [Polynomial.eval_mul]
    calc
      |q.eval a * (p i).eval a| = |q.eval a*f a+q.eval a*((p i).eval a-f a)| := by ring_nf
      _ ≤ |q.eval a*f a| + |q.eval a*((p i).eval a-f a)| := abs_add_le _ _
      _ ≤ M+D^n*ε i := by rw [abs_mul (q.eval a) ((p i).eval a-f a)]; exact add_le_add hqf (mul_le_mul hqa (herr i a ha) (abs_nonneg _) (pow_nonneg hD n))

/-- The canonical low space satisfies the full operator norm bound, including t=0. -/
theorem powerThreshold_low_norm (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ}
    (ht : 0 ≤ t) (x : H) (hx : x ∈ (powerThresholdSpace A t)ᗮ) :
    ‖A x‖ ≤ t*‖x‖ := by
  obtain ⟨G,hG,hAG,hGE⟩ := positive_part_cut_witness A hA ht
  have hzero : G x = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    calc
      inner ℝ (G x) (G x) = inner ℝ x (G (G x)) := hG x (G x)
      _ = inner ℝ (G (G x)) x := real_inner_comm _ _
      _ = 0 := (Submodule.mem_orthogonal _ _).mp hx (G (G x)) (hGE (G x))
  have heq : (A-G) x = A x := by simp [hzero]
  rw [←heq]
  exact ((A-G).le_opNorm x).trans (mul_le_mul_of_nonneg_right hAG (norm_nonneg _))

/-- Upper Rayleigh estimate on the low side of the canonical cut. -/
theorem powerThreshold_low_form (A : H →L[ℝ] H) (hA : A.IsPositive) {t : ℝ}
    (ht : 0 ≤ t) (x : H) (hx : x ∈ (powerThresholdSpace A t)ᗮ) :
    inner ℝ (A x) x ≤ t*‖x‖^2 := by
  have h := (real_inner_le_norm (A x) x).trans
    (mul_le_mul_of_nonneg_right (powerThreshold_low_norm A hA ht x hx) (norm_nonneg _))
  linarith

/-- The high subspaces decrease when the positive threshold increases. -/
theorem powerThreshold_antitone (A : H →L[ℝ] H) (hA : A.IsPositive)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂) :
    powerThresholdSpace A t₂ ≤ powerThresholdSpace A t₁ := by
  obtain ⟨_,hhigh,hinv⟩ := powerThreshold_spec A hA (ht₁.trans_le h₁₂)
  exact powerThreshold_maximal A hA ht₁.le _ hinv fun x hx =>
    (mul_le_mul_of_nonneg_right h₁₂ (sq_nonneg ‖x‖)).trans (hhigh x hx)

end PositivePart

section ChordCompletion
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Chord bound for the norm of the actual compression of a two-sided inverse to N. -/
theorem inverse_chord_compression (C : H →L[ℝ] H) (hC : C.IsPositive)
    (N : Submodule ℝ H) [N.HasOrthogonalProjection] {t c d s : ℝ}
    (ht : 0 < t) (hct : c ≤ t) (hd : 0 < d) (hs : 0 < s)
    (hup : ∀ x, inner ℝ (C x) x ≤ t * inner ℝ x x)
    (hco : ∀ n ∈ N, c * inner ℝ n n ≤ inner ℝ (C n) n) :
    ∃ R : H →L[ℝ] H,
      (∀ n, d • R n + s • C (R n) = n) ∧ (∀ x, R (d • x + s • C x) = x) ∧
      ‖N.orthogonalProjectionOnto.comp (R.comp N.subtypeL)‖ ≤ (d+s*t-s*c)/(d*(d+s*t)) := by
  obtain ⟨R,hR,hL⟩ := shifted_positive_inverse C hC hd hs.le
  let T : H →L[ℝ] H := d • ContinuousLinearMap.id ℝ H + s • C
  have hT : T.IsSymmetric := (LinearMap.IsSymmetric.id.smul (show (starRingEnd ℝ) d=d from rfl)).add (hC.isSymmetric.smul (show (starRingEnd ℝ) s=s from rfl))
  have hTR (n : H) : T (R n) = n := hR n
  let W := N.orthogonalProjectionOnto.comp (R.comp N.subtypeL)
  have hform (x y : N) : inner ℝ (W x) y = inner ℝ (R (x:H)) (y:H) :=
    N.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have hsym : W.IsSymmetric := by
    intro x y
    change inner ℝ (W x) y = inner ℝ x (W y)
    calc
      _ = inner ℝ (R (x:H)) (y:H) := hform x y
      _ = inner ℝ (R (x:H)) (T (R y)) := by rw [hTR]
      _ = inner ℝ (T (R x)) (R (y:H)) := (hT _ _).symm
      _ = inner ℝ (R (y:H)) (x:H) := by rw [hTR,real_inner_comm]
      _ = inner ℝ x (W y) := (hform y x).symm.trans (real_inner_comm _ _)
  have energy (n : H) : inner ℝ (R n) n = d*inner ℝ (R n) (R n) + s*inner ℝ (C (R n)) (R n) := by
    simpa only [inner_add_left,real_inner_smul_left,real_inner_comm n (R n)] using
      (congrArg (fun v : H => inner ℝ v (R n)) (hR n)).symm
  let K := (d+s*t-s*c)/(d*(d+s*t))
  have hdt : 0<d+s*t := by positivity
  have hK : 0 ≤ K := div_nonneg (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hct)]) (by positivity)
  refine ⟨R,hR,hL,?_⟩
  change ‖W‖ ≤ K
  rw [W.norm_eq_iSup_rayleighQuotient hsym]
  apply ciSup_le
  intro n
  by_cases hn : n=0
  · simpa [hn] using hK
  have hn2 : 0<‖n‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hpos : 0 ≤ inner ℝ (W n) n := by
    rw [hform,energy]; exact add_nonneg (mul_nonneg hd.le (real_inner_self_nonneg)) (mul_nonneg hs.le (hC.inner_nonneg_left _))
  simp only [rayleighQuotient,reApplyInnerSelf_apply,RCLike.re_to_real,abs_div,abs_of_nonneg hpos,
    abs_of_pos hn2,div_le_iff₀ hn2]
  rw [hform]
  have h := weighted_form_bound C hC t d s 1 ht hd hs hup (R n) n
  rw [←energy] at h
  have hcoef := hco (n:H) n.property
  have hp := mul_le_mul_of_nonneg_left hcoef hs.le
  have heq : inner ℝ (n:H) (n:H) = ‖n‖^2 := real_inner_self_eq_norm_sq _
  dsimp [K]
  field_simp [hd.ne',hdt.ne'] at h ⊢
  rw [heq] at h hp
  change inner ℝ (R (n:H)) (n:H) * d * (d+s*t) ≤ (d+s*t-s*c)*‖n‖^2
  nlinarith only [h,hp]

end ChordCompletion

section SignedSingular
open Module
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On the first dim(H) indices, singular values of a real symmetric operator attain
exactly the absolute values of its signed eigenvalues. -/
theorem singularValues_eq_abs_eigenvalue_range (T : H →ₗ[ℝ] H) (hT : T.IsSymmetric) :
    Set.range (fun i : Fin (finrank ℝ H) => T.singularValues i.val) =
      Set.range (fun i : Fin (finrank ℝ H) => |hT.eigenvalues rfl i|) := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    let σ := T.singularValues i.val
    have hn : 0 ≤ σ := T.singularValues_nonneg _
    obtain ⟨v,hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues i.isLt).exists_hasEigenvector
    have hv2 : T (T v) = σ^2 • v := by
      have hv' := hv.apply_eq_smul
      rw [hT.adjoint_eq] at hv'
      exact hv'
    by_cases hz : T v + σ • v = 0
    · have he : End.HasEigenvalue T (-σ) := by
        apply End.hasEigenvalue_of_hasEigenvector (x:=v)
        exact ⟨End.mem_eigenspace_iff.mpr (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz),hv.2⟩
      obtain ⟨j,hj⟩ := hT.exists_eigenvalues_eq rfl he
      change hT.eigenvalues rfl j = -σ at hj
      exact ⟨j,by change |hT.eigenvalues rfl j|=σ; rw [hj,abs_neg,abs_of_nonneg hn]⟩
    · have he : End.HasEigenvalue T σ := by
        apply End.hasEigenvalue_of_hasEigenvector (x:=T v + σ • v)
        refine ⟨End.mem_eigenspace_iff.mpr ?_,hz⟩
        simp only [map_add,map_smul,hv2,smul_add,smul_smul,pow_two]
        abel
      obtain ⟨j,hj⟩ := hT.exists_eigenvalues_eq rfl he
      change hT.eigenvalues rfl j = σ at hj
      exact ⟨j,by change |hT.eigenvalues rfl j|=σ; rw [hj,abs_of_nonneg hn]⟩
  · rintro ⟨i,rfl⟩
    let a := hT.eigenvalues rfl i
    have h : End.HasEigenvalue (T.adjoint ∘ₗ T) (a^2) := by
      rw [hT.adjoint_eq]
      exact (hT.hasEigenvalue_eigenvalues rfl i).pow 2
    obtain ⟨j,hj⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq rfl h
    change T.isSymmetric_adjoint_comp_self.eigenvalues rfl j = a^2 at hj
    exact ⟨j,by change T.singularValues j.val = |a|; rw [T.singularValues_fin rfl, hj,Real.sqrt_sq_eq_abs]⟩

/-- The least singular value of a nonzero-dimensional symmetric matrix is the least
absolute signed eigenvalue, with no invertibility hypothesis. -/
theorem least_singularValue_signed (T : H →ₗ[ℝ] H) (hT : T.IsSymmetric) (hd : 0 < finrank ℝ H) :
    IsLeast (Set.range fun i : Fin (finrank ℝ H) => |hT.eigenvalues rfl i|)
      (T.singularValues (finrank ℝ H - 1)) := by
  rw [← singularValues_eq_abs_eigenvalue_range T hT]
  refine ⟨⟨⟨_,by omega⟩,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact T.singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)

end SignedSingular
end Saddle
