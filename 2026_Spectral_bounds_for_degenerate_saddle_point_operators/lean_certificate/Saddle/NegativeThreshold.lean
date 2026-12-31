import Saddle.Negative
import Saddle.SpectralBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Saddle
open ContinuousLinearMap

/-- Right-hand side of the dual negative-side threshold equation s = b^2 (ν^2/(t+s) + (1-ν^2)/(M+s)). -/
noncomputable def negThresholdFn (b t M ν s : ℝ) : ℝ :=
  b ^ 2 * (ν ^ 2 / (t + s) + (1 - ν ^ 2) / (M + s))

/-- Unique positive root d_-(t, ν) of s = negThresholdFn b t M ν s. -/
noncomputable def negThresholdEdge (b t M ν : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 < s ∧ s = negThresholdFn b t M ν s then h.choose else 0

theorem negThresholdFn_antitone {b t M ν x y : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 < x) (hxy : x < y) :
    negThresholdFn b t M ν y ≤ negThresholdFn b t M ν x := by
  have hy : 0 < y := hx.trans hxy
  have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
  have h1 : ν ^ 2 / (t + y) ≤ ν ^ 2 / (t + x) :=
    div_le_div_of_nonneg_left (sq_nonneg ν) (by linarith) (by linarith)
  have h2 : (1 - ν ^ 2) / (M + y) ≤ (1 - ν ^ 2) / (M + x) :=
    div_le_div_of_nonneg_left hw1 (by linarith) (by linarith)
  unfold negThresholdFn
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg b)

theorem negThreshold_exists_unique {b t M ν : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃! s : ℝ, 0 < s ∧ s = negThresholdFn b t M ν s := by
  have hM : 0 ≤ M := ht.trans htM
  let f : ℝ → ℝ := fun s => s - negThresholdFn b t M ν s
  have hcont : ∀ a c : ℝ, 0 < a → a ≤ c → ContinuousOn f (Set.Icc a c) := by
    intro a c ha _
    unfold f negThresholdFn
    have h1 : ContinuousOn (fun s : ℝ => ν ^ 2 / (t + s)) (Set.Icc a c) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun s hs => ne_of_gt (show 0 < t + s by linarith [hs.1]))
    have h2 : ContinuousOn (fun s : ℝ => (1 - ν ^ 2) / (M + s)) (Set.Icc a c) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun s hs => ne_of_gt (show 0 < M + s by linarith [hs.1]))
    exact continuousOn_id.sub (continuousOn_const.mul (h1.add h2))
  -- Lower point a > 0 where f a < 0
  let a : ℝ := min (b / 2) (b ^ 2 / (2 * (M + b)))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha_b : a ≤ b / 2 := min_le_left _ _
  have ha_M : a ≤ b ^ 2 / (2 * (M + b)) := min_le_right _ _
  have hfa : f a ≤ 0 := by
    have hfa_ge : b ^ 2 / (M + a) ≤ negThresholdFn b t M ν a := by
      have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
      have hcmp : 1 / (M + a) ≤ 1 / (t + a) := one_div_le_one_div_of_le (by linarith) (by linarith)
      unfold negThresholdFn
      have hlin : ν ^ 2 * (1 / (M + a)) + (1 - ν ^ 2) * (1 / (M + a)) ≤
          ν ^ 2 * (1 / (t + a)) + (1 - ν ^ 2) * (1 / (M + a)) := by
        linarith [mul_le_mul_of_nonneg_left hcmp (sq_nonneg ν)]
      have hsimp : ν ^ 2 * (1 / (M + a)) + (1 - ν ^ 2) * (1 / (M + a)) = 1 / (M + a) := by ring
      rw [hsimp] at hlin
      have hrew : ν ^ 2 / (t + a) + (1 - ν ^ 2) / (M + a) =
          ν ^ 2 * (1 / (t + a)) + (1 - ν ^ 2) * (1 / (M + a)) := by ring
      rw [hrew]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlin (sq_nonneg b)
    have hMa : M + a ≤ M + b := by linarith
    have hlow : b ^ 2 / (M + b) ≤ b ^ 2 / (M + a) :=
      div_le_div_of_nonneg_left (sq_nonneg b) (by linarith) hMa
    have ha_lt : a ≤ b ^ 2 / (M + b) := by
      have hpos : 0 < b ^ 2 / (M + b) := by positivity
      have hMb : M + b ≠ 0 := by linarith
      have hhalf : b ^ 2 / (2 * (M + b)) = (b ^ 2 / (M + b)) / 2 := by field_simp [hMb]
      linarith
    dsimp [f]; linarith
  -- Upper point c >= a where f c >= 0
  let c : ℝ := b + 1
  have hac : a ≤ c := by linarith
  have hfc : 0 ≤ f c := by
    have hfn_le : negThresholdFn b t M ν c ≤ b ^ 2 / c := by
      have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
      have h1 : 1 / (t + c) ≤ 1 / c := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / (M + c) ≤ 1 / c := one_div_le_one_div_of_le (by positivity) (by linarith)
      unfold negThresholdFn
      have hlin : ν ^ 2 / (t + c) + (1 - ν ^ 2) / (M + c) ≤ 1 / c := by
        have e1 : ν ^ 2 / (t + c) = ν ^ 2 * (1 / (t + c)) := by ring
        have e2 : (1 - ν ^ 2) / (M + c) = (1 - ν ^ 2) * (1 / (M + c)) := by ring
        rw [e1, e2]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ν), mul_le_mul_of_nonneg_left h2 hw1]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlin (sq_nonneg b)
    have hbc : b ^ 2 / c ≤ c := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < c)]
      dsimp [c]; nlinarith
    dsimp [f]; linarith
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hac (hcont a c ha hac) ⟨hfa, hfc⟩
  have hrpos : 0 < r := ha.trans_le hr.1
  have hreq : r = negThresholdFn b t M ν r := sub_eq_zero.mp hfr
  refine ⟨r, ⟨hrpos, hreq⟩, ?_⟩
  rintro s ⟨hs, hseq⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · have hanti := negThresholdFn_antitone (b := b) ht hM hν0 hν1 hs hlt
    linarith
  · rfl
  · have hanti := negThresholdFn_antitone (b := b) ht hM hν0 hν1 hrpos hgt
    linarith

theorem negThresholdEdge_spec {b t M ν : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    0 < negThresholdEdge b t M ν ∧
    negThresholdEdge b t M ν = negThresholdFn b t M ν (negThresholdEdge b t M ν) ∧
    ∀ s : ℝ, 0 < s → s < negThresholdEdge b t M ν → s < negThresholdFn b t M ν s := by
  have hex : ∃ s : ℝ, 0 < s ∧ s = negThresholdFn b t M ν s :=
    (negThreshold_exists_unique hb ht htM hν0 hν1).exists
  classical
  have hval : negThresholdEdge b t M ν = hex.choose := by
    unfold negThresholdEdge; exact dite_eq_left hex
  have hsp := hex.choose_spec
  rw [← hval] at hsp
  refine ⟨hsp.1, hsp.2, ?_⟩
  intro s hs hlt
  have hanti := negThresholdFn_antitone (b := b) ht (ht.trans htM) hν0 hν1 hs hlt
  linarith

/-- Uniform M-independent lower bound whenever ν > 0:
2 b^2 ν^2 / (sqrt(t^2 + 4 b^2 ν^2) + t) <= negThresholdEdge b t M ν. -/
theorem negThresholdEdge_uniform_lower {b t M ν : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    2 * (b * ν) ^ 2 / (Real.sqrt (t ^ 2 + 4 * (b * ν) ^ 2) + t) ≤ negThresholdEdge b t M ν := by
  have hsp := negThresholdEdge_spec hb ht htM hν0 hν1
  by_cases hν : ν = 0
  · subst hν; simp [hsp.1.le]
  have hbn : 0 < b * ν := mul_pos hb (lt_of_le_of_ne hν0 (Ne.symm hν))
  let d0 : ℝ := 2 * (b * ν) ^ 2 / (Real.sqrt (t ^ 2 + 4 * (b * ν) ^ 2) + t)
  have hd0_pos : 0 < d0 := (negative_endpoint (b := b * ν) (M := t) hbn ht).1
  have hd0_eq : d0 * (t + d0) = (b * ν) ^ 2 := by
    have hne := (negative_endpoint (b := b * ν) (M := t) hbn ht).2.1
    linarith
  have hd0_le_fn : d0 ≤ negThresholdFn b t M ν d0 := by
    have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
    have hMpos : 0 < M + d0 := by linarith
    have htpos : 0 < t + d0 := by linarith
    have heq1 : d0 = b ^ 2 * (ν ^ 2 / (t + d0)) := by
      rw [← mul_div_assoc, eq_div_iff htpos.ne']
      nlinarith [hd0_eq]
    unfold negThresholdFn
    have hnon : 0 ≤ b ^ 2 * ((1 - ν ^ 2) / (M + d0)) :=
      mul_nonneg (sq_nonneg b) (div_nonneg hw1 hMpos.le)
    linarith [mul_add (b ^ 2) (ν ^ 2 / (t + d0)) ((1 - ν ^ 2) / (M + d0))]
  by_contra! hlt
  have hanti := negThresholdFn_antitone (b := b) ht (ht.trans htM) hν0 hν1 hsp.1 hlt
  linarith

/-- Non-rationalized square-root lower bound `(sqrt(t^2 + 4 b^2 ν^2) - t) / 2 <= negThresholdEdge b t M ν`,
defined directly at the endpoint `t = ν = 0` without `0 / 0` division. -/
theorem negThresholdEdge_sqrt_lower {b t M ν : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    (Real.sqrt (t ^ 2 + 4 * b ^ 2 * ν ^ 2) - t) / 2 ≤ negThresholdEdge b t M ν := by
  have hsp := negThresholdEdge_spec hb ht htM hν0 hν1
  by_cases hν : ν = 0
  · subst hν
    rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_sq ht, sub_self, zero_div]
    exact hsp.1.le
  · have hrat := negThresholdEdge_uniform_lower hb ht htM hν0 hν1
    have hbn : 0 < b * ν := mul_pos hb (lt_of_le_of_ne hν0 (Ne.symm hν))
    have hrad_eq : t ^ 2 + 4 * b ^ 2 * ν ^ 2 = t ^ 2 + 4 * (b * ν) ^ 2 := by ring
    have hrad_pos : 0 < t ^ 2 + 4 * (b * ν) ^ 2 := by positivity
    have hden_pos : 0 < Real.sqrt (t ^ 2 + 4 * (b * ν) ^ 2) + t :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hrad_pos) ht
    have hsq : Real.sqrt (t ^ 2 + 4 * (b * ν) ^ 2) ^ 2 = t ^ 2 + 4 * (b * ν) ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    have heq : (Real.sqrt (t ^ 2 + 4 * b ^ 2 * ν ^ 2) - t) / 2 =
        2 * (b * ν) ^ 2 / (Real.sqrt (t ^ 2 + 4 * (b * ν) ^ 2) + t) := by
      rw [hrad_eq, div_eq_div_iff (by norm_num) hden_pos.ne']
      nlinarith [hsq]
    rw [heq]
    exact hrat

/-- At ν = 0, negThresholdEdge coincides with the classical Rusten-Winther negative endpoint. -/
theorem negThresholdEdge_at_zero {b t M : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) :
    negThresholdEdge b t M 0 = 2 * b ^ 2 / (Real.sqrt (M ^ 2 + 4 * b ^ 2) + M) := by
  have hM : 0 ≤ M := ht.trans htM
  have hu := negThreshold_exists_unique hb ht htM le_rfl zero_le_one
  have hsp := negThresholdEdge_spec hb ht htM le_rfl zero_le_one
  let d0 : ℝ := 2 * b ^ 2 / (Real.sqrt (M ^ 2 + 4 * b ^ 2) + M)
  have hd0_pos : 0 < d0 := (negative_endpoint (b := b) (M := M) hb hM).1
  have hd0_eq : d0 = negThresholdFn b t M 0 d0 := by
    unfold negThresholdFn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, zero_add]
    rw [← mul_div_assoc, eq_div_iff (by linarith : M + d0 ≠ 0)]
    linarith [(negative_endpoint (b := b) (M := M) hb hM).2.1]
  exact hu.unique ⟨hsp.1, hsp.2.1⟩ ⟨hd0_pos, hd0_eq⟩

/-- Canonical maximal closed A-invariant low spectral subspace F_t = 1_{[0,t]}(A)
constructed directly via powerThresholdSpace on the shifted nonnegative operator M I - A. -/
noncomputable def lowCutoffSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (M t : ℝ) : Submodule ℝ H :=
  powerThresholdSpace (M • ContinuousLinearMap.id ℝ H - A) (M - t)

theorem lowCutoff_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hA : A.IsPositive) {M t : ℝ} (hupper : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    (htM : t < M) :
    CompleteSpace (lowCutoffSpace A M t) ∧
    (∀ z ∈ lowCutoffSpace A M t, inner ℝ (A z) z ≤ t * ‖z‖ ^ 2) ∧
    (∀ z ∈ lowCutoffSpace A M t, A z ∈ lowCutoffSpace A M t) := by
  let S : H →L[ℝ] H := M • ContinuousLinearMap.id ℝ H - A
  have hS : S.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      change inner ℝ (M • x - A x) y = inner ℝ x (M • y - A y)
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      have hsym : inner ℝ (A x) y = inner ℝ x (A y) := hA.isSymmetric x y
      rw [hsym]
    · intro x
      change 0 ≤ inner ℝ (M • x - A x) x
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [hupper x]
  have hcomp : CompleteSpace (lowCutoffSpace A M t) := powerThreshold_complete S hS (M - t)
  have hsp := powerThreshold_spec S hS (sub_pos.mpr htM)
  refine ⟨hcomp, ?_, ?_⟩
  · intro z hz
    have hlow := hsp.2.1 z hz
    change (M - t) * ‖z‖ ^ 2 ≤ inner ℝ (M • z - A z) z at hlow
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hlow
    linarith
  · intro z hz
    have hSz : S z ∈ lowCutoffSpace A M t := hsp.2.2 z hz
    have hMz : M • z ∈ lowCutoffSpace A M t := (lowCutoffSpace A M t).smul_mem M hz
    have heq : A z = M • z - S z := by simp [S]
    rw [heq]
    exact (lowCutoffSpace A M t).sub_mem hMz hSz

/-- Dual Hilbert-space negative spectral exclusion with threshold t and low-projection infimum ν. -/
theorem negative_threshold_exclusion {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (hsurj : Function.Surjective B)
    (F : Submodule ℝ H) [F.HasOrthogonalProjection]
    {t M b ν s : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hb : 0 < b) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hupper : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    (hFinv : ∀ z ∈ F, A z ∈ F)
    (hFlow : ∀ z ∈ F, inner ℝ (A z) z ≤ t * ‖z‖ ^ 2)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hnu : ∀ z ∈ B.kerᗮ, ν * ‖z‖ ≤ ‖F.starProjection z‖)
    (hs : 0 < s) (hsmall : s < negThresholdEdge b t M ν) :
    -s ∉ spectrum ℝ (block A B) := by
  let T : H →L[ℝ] H := A + s • ContinuousLinearMap.id ℝ H
  have Tf (x : H) : T x = A x + s • x := rfl
  have Ts : T.IsSymmetric := by
    intro x y
    change inner ℝ (T x) y = inner ℝ x (T y)
    simp [Tf, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    exact hA.isSymmetric x y
  have Tlow (x : H) : s * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
    rw [Tf, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hA.inner_nonneg_left x]
  have Tup (x : H) : inner ℝ (T x) x ≤ (M + s) * ‖x‖ ^ 2 := by
    rw [Tf, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hupper x]
  have TupF (x : H) (hx : x ∈ F) : inner ℝ (T x) x ≤ (t + s) * ‖x‖ ^ 2 := by
    rw [Tf, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hFlow x hx]
  obtain ⟨hi, ho⟩ := coercive_bijective T hs Tlow
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho)
  let L := E.symm.toContinuousLinearMap
  have TL (q : H) : T (L q) = q := E.apply_symm_apply q
  have LT (q : H) : L (T q) = q := E.symm_apply_apply q
  -- F reduces T and hence L
  let PF := F.starProjection
  have commT (x : H) : PF (T x) = T (PF x) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · have hxF : PF x ∈ F := (F.orthogonalProjectionOnto x).property
      exact F.add_mem (hFinv _ hxF) (F.smul_mem s hxF)
    · intro y hy
      rw [← map_sub]
      have hTy : T y ∈ F := F.add_mem (hFinv y hy) (F.smul_mem s hy)
      exact (Ts _ _).trans (F.starProjection_inner_eq_zero x (T y) hTy)
  have commL (x : H) : PF (L x) = L (PF x) := by
    have hh := congrArg PF (TL x)
    rw [commT] at hh
    rw [← hh, LT]
  -- Lower bound <q, L q> >= ||q||^2 / a whenever T <= a I on the relevant reducing space
  have boundM (q : H) : ‖q‖ ^ 2 / (M + s) ≤ inner ℝ q (L q) := by
    let a := M + s
    have ha : 0 < a := by dsimp [a]; linarith
    have hpos := (mul_nonneg hs.le (sq_nonneg _)).trans (Tlow (L q - (1 / a) • q))
    rw [form_sub T Ts, TL, real_inner_self_eq_norm_sq] at hpos
    have hup := mul_le_mul_of_nonneg_left (Tup q) (sq_nonneg (1 / a))
    have id₁ : (1 / a) ^ 2 * (a * ‖q‖ ^ 2) = ‖q‖ ^ 2 / a := by field_simp
    rw [id₁] at hup
    simp only [div_eq_mul_inv] at hpos hup ⊢
    linarith
  have boundF (q : H) (hq : q ∈ F) : ‖q‖ ^ 2 / (t + s) ≤ inner ℝ q (L q) := by
    let a := t + s
    have ha : 0 < a := by dsimp [a]; linarith
    have hpos := (mul_nonneg hs.le (sq_nonneg _)).trans (Tlow (L q - (1 / a) • q))
    rw [form_sub T Ts, TL, real_inner_self_eq_norm_sq] at hpos
    have hup := mul_le_mul_of_nonneg_left (TupF q hq) (sq_nonneg (1 / a))
    have id₁ : (1 / a) ^ 2 * (a * ‖q‖ ^ 2) = ‖q‖ ^ 2 / a := by field_simp
    rw [id₁] at hup
    simp only [div_eq_mul_inv] at hpos hup ⊢
    linarith
  -- Split <q, L q> along F and F⊥
  have split_L (q : H) : ‖PF q‖ ^ 2 / (t + s) + ‖q - PF q‖ ^ 2 / (M + s) ≤ inner ℝ q (L q) := by
    have hsp := split_inner F q (L q)
    change inner ℝ (q - PF q) (L q - PF (L q)) + inner ℝ (PF q) (PF (L q)) = inner ℝ q (L q) at hsp
    rw [commL, ← map_sub] at hsp
    have h1 := boundF (PF q) (F.orthogonalProjectionOnto q).property
    have h2 := boundM (q - PF q)
    linarith
  have split_norm (q : H) : ‖q - PF q‖ ^ 2 + ‖PF q‖ ^ 2 = ‖q‖ ^ 2 := by
    have hv := split_inner F q q
    simpa [PF, real_inner_self_eq_norm_sq] using hv
  have hspec := negThresholdEdge_spec hb ht htM hν0 hν1
  have hlt := hspec.2.2 s hs hsmall
  have hgap : 0 < negThresholdFn b t M ν s - s := sub_pos.mpr hlt
  let W : V →L[ℝ] V := (B.comp (L.comp B.adjoint)) - s • ContinuousLinearMap.id ℝ V
  have Wf (v : V) : W v = B (L (B.adjoint v)) - s • v := rfl
  have Winv : Function.Bijective W := by
    apply coercive_bijective W hgap
    intro v
    rw [Wf, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (B _), ← B.adjoint_inner_left]
    let z := B.adjoint v
    have hzP : z ∈ B.kerᗮ := by
      intro w hw
      change inner ℝ w (B.adjoint v) = 0
      have hBw : B w = 0 := hw
      rw [real_inner_comm, B.adjoint_inner_left, hBw, inner_zero_right]
    have hlowB := adjoint_lower_of_surjective B hsurj hb hB v
    have hsqB : b ^ 2 * ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [norm_nonneg z, mul_nonneg hb.le (norm_nonneg v)]) hlowB]
    have hlowNu := hnu z hzP
    have hsqNu : ν ^ 2 * ‖z‖ ^ 2 ≤ ‖PF z‖ ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (PF z), mul_nonneg hν0 (norm_nonneg z)]) hlowNu]
    have hdiff : 0 ≤ 1 / (t + s) - 1 / (M + s) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hstep1 : (ν ^ 2 / (t + s) + (1 - ν ^ 2) / (M + s)) * ‖z‖ ^ 2 ≤
        ‖PF z‖ ^ 2 / (t + s) + ‖z - PF z‖ ^ 2 / (M + s) := by
      have hsn := split_norm z
      have h1 : ‖PF z‖ ^ 2 / (t + s) + ‖z - PF z‖ ^ 2 / (M + s) =
          (1 / (t + s) - 1 / (M + s)) * ‖PF z‖ ^ 2 + ‖z‖ ^ 2 / (M + s) := by
        rw [show ‖z - PF z‖ ^ 2 = ‖z‖ ^ 2 - ‖PF z‖ ^ 2 by linarith]; ring
      have h2 : (ν ^ 2 / (t + s) + (1 - ν ^ 2) / (M + s)) * ‖z‖ ^ 2 =
          (1 / (t + s) - 1 / (M + s)) * (ν ^ 2 * ‖z‖ ^ 2) + ‖z‖ ^ 2 / (M + s) := by ring
      rw [h1, h2]
      linarith [mul_le_mul_of_nonneg_left hsqNu hdiff]
    have hcoef_nonneg : 0 ≤ ν ^ 2 / (t + s) + (1 - ν ^ 2) / (M + s) := by
      have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
      exact add_nonneg (div_nonneg (sq_nonneg ν) (by linarith)) (div_nonneg hw1 (by linarith))
    have hstep2 : negThresholdFn b t M ν s * ‖v‖ ^ 2 ≤
        (ν ^ 2 / (t + s) + (1 - ν ^ 2) / (M + s)) * ‖z‖ ^ 2 := by
      unfold negThresholdFn
      have := mul_le_mul_of_nonneg_left hsqB hcoef_nonneg
      linarith
    have htot := (hstep2.trans hstep1).trans (split_L z)
    linarith
  have iffSolve (x : H) (y : V) (f : H) (g : V) :
      shifted A B (-s) (x, y) = (f, g) ↔ x = L (f - B.adjoint y) ∧ W y = B (L f) - g := by
    change (A x + B.adjoint y - (-s) • x, B x - (-s) • y) = (f, g) ↔ _
    rw [Prod.mk.injEq, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]
    constructor
    · rintro ⟨hf, hg⟩
      have hT : T x = f - B.adjoint y := by rw [Tf, ← hf]; abel
      have hxl : x = L (f - B.adjoint y) := by rw [← hT, LT]
      refine ⟨hxl, ?_⟩
      rw [Wf, ← hg, hxl, map_sub, map_sub]; abel
    · rintro ⟨hxl, hw⟩
      have hT : T x = f - B.adjoint y := by rw [hxl, TL]
      rw [Tf] at hT
      constructor
      · calc _ = (A x + s • x) + B.adjoint y := by abel
             _ = _ := by rw [hT]; abel
      · rw [Wf] at hw; rw [hxl, map_sub, map_sub]
        rw [← sub_eq_zero] at hw ⊢
        convert congrArg Neg.neg hw using 1 <;> abel
  have hshift : Function.Bijective (shifted A B (-s)) := by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨f, g⟩
    obtain ⟨y, hy, hu⟩ := (Function.bijective_iff_existsUnique _).mp Winv (B (L f) - g)
    refine ⟨(L (f - B.adjoint y), y), (iffSolve ..).mpr ⟨rfl, hy⟩, ?_⟩
    rintro ⟨z, v⟩ hv
    obtain ⟨hz, hw⟩ := (iffSolve ..).mp hv
    have hvy := hu v hw
    cases hvy; exact Prod.ext hz rfl
  exact (spectrum_iff_pencil A B (neg_ne_zero.mpr hs.ne')).mpr ((schur_bijective A B (neg_ne_zero.mpr hs.ne')).mp hshift)

/-- Exact 3x3 sharpness witness for the dual negative-side threshold bound d_-(t, ν):
A = diag(t, M), B = b (ν, sqrt(1 - ν^2)). -/
noncomputable def negWitnessMatrix (b t M ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t, 0, b * ν;
     0, M, b * Real.sqrt (1 - ν ^ 2);
     b * ν, b * Real.sqrt (1 - ν ^ 2), 0]

theorem negWitness_det {b t M ν s : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht : 0 ≤ t) (hM : 0 ≤ M) (hs : 0 < s) :
    Matrix.det (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) (-s) - negWitnessMatrix b t M ν) =
      -((t + s) * (M + s) * (s - negThresholdFn b t M ν s)) := by
  have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
  have hsq : Real.sqrt (1 - ν ^ 2) ^ 2 = 1 - ν ^ 2 := Real.sq_sqrt hw1
  have hts : t + s ≠ 0 := by linarith
  have hMs : M + s ≠ 0 := by linarith
  rw [Matrix.det_fin_three]
  simp [negWitnessMatrix, Matrix.algebraMap_eq_diagonal, Matrix.diagonal, negThresholdFn]
  field_simp [hts, hMs]
  ring_nf
  rw [hsq]
  ring

/-- -negThresholdEdge b t M ν is the greatest negative eigenvalue (closest to zero)
of the 3x3 witness matrix negWitnessMatrix b t M ν. -/
theorem negWitness_attains {b t M ν : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsGreatest {lam : ℝ | lam < 0 ∧ lam ∈ spectrum ℝ (negWitnessMatrix b t M ν)}
      (-negThresholdEdge b t M ν) := by
  have hsp := negThresholdEdge_spec hb ht htM hν0 hν1
  have hM : 0 ≤ M := ht.trans htM
  have hmem : ∀ s > 0, (-s ∈ spectrum ℝ (negWitnessMatrix b t M ν) ↔ s = negThresholdFn b t M ν s) := by
    intro s hs
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, negWitness_det hν0 hν1 ht hM hs,
        isUnit_iff_ne_zero, not_ne_iff, neg_eq_zero, mul_eq_zero, mul_eq_zero]
    constructor
    · rintro ((h1 | h2) | h3)
      · linarith
      · linarith
      · linarith
    · intro h3; right; linarith
  constructor
  · exact ⟨neg_lt_zero.mpr hsp.1, (hmem _ hsp.1).mpr hsp.2.1⟩
  · rintro lam ⟨hneg, hlam⟩
    have hpos : 0 < -lam := neg_pos.mpr hneg
    have hlam' : -(-lam) ∈ spectrum ℝ (negWitnessMatrix b t M ν) := by simpa using hlam
    have heq := (hmem (-lam) hpos).mp hlam'
    have hu := (negThreshold_exists_unique hb ht htM hν0 hν1).unique ⟨hpos, heq⟩ ⟨hsp.1, hsp.2.1⟩
    linarith

/-- Explicit data verification for the 3x3 negative-threshold witness `A = diag(t, M)`,
`B = b (ν, sqrt(1 - ν^2))`: leading norm is `M`, constraint gap is `b`, and for `t < M`
the canonical low spectral subspace `lowCutoffSpace A M t` is `span{e_0}` giving exact
projection fraction `ν` (whereas at `t = M`, `A ≤ M I` forces the full space and `ν = 1`). -/
theorem negWitness_data_exact {b t M ν : ℝ}
    (_hb : 0 < b) (_ht : 0 ≤ t) (htM : t ≤ M) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    let z : Fin 2 → ℝ := ![b * ν, b * Real.sqrt (1 - ν ^ 2)]
    (z 0 ^ 2 + z 1 ^ 2 = b ^ 2) ∧
    (∀ x : Fin 2 → ℝ, t * x 0 ^ 2 + M * x 1 ^ 2 ≤ M * (x 0 ^ 2 + x 1 ^ 2)) ∧
    (t * (0 : ℝ) ^ 2 + M * (1 : ℝ) ^ 2 = M * ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ∧
    (z 0 ^ 2 = ν ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) ∧
    (t = M → (∀ x : Fin 2 → ℝ, t * x 0 ^ 2 + M * x 1 ^ 2 ≤ t * (x 0 ^ 2 + x 1 ^ 2))) := by
  intro z
  have hw1 : 0 ≤ 1 - ν ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hν1) (show 0 ≤ 1 + ν by linarith)]
  have hsq : Real.sqrt (1 - ν ^ 2) ^ 2 = 1 - ν ^ 2 := Real.sq_sqrt hw1
  have hz : z 0 ^ 2 + z 1 ^ 2 = b ^ 2 := by
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq]
  refine ⟨hz, ?_, ?_, ?_, ?_⟩
  · intro x; nlinarith [sq_nonneg (x 0)]
  · ring
  · rw [hz]; simp only [z, Matrix.cons_val_zero]; ring
  · intro hEq x; rw [hEq]; linarith

end Saddle
