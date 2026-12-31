import Saddle.Cut
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Real polynomial bounds and Weierstrass construction adapted from
   lobpcg/math, ccafc693e1928ce52b4c688722c650e5da4f2f28,
   BackwardError/CoreFramework, LowerBounds and BandProjector.
MIT License

Copyright (c) 2026 Andrew Knyazev, Professor Emeritus

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
 -/

namespace Saddle
open scoped InnerProductSpace BigOperators Polynomial
open ContinuousLinearMap Filter Topology
/-- Self-adjoint bounded-below operator on a real Hilbert space is bijective, hence a unit. -/
theorem isUnit_of_selfAdj_bounded_below {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H}
    (hT_sa : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) :
    IsUnit T := by
  have hinj : Function.Injective T := by
    intro x y hxy
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [h0, norm_zero] at hle
    have hnx : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnx)
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_tend => ?_
    choose x hx using hu_mem
    have hx' : ∀ n, T (x n) = u n := hx
    have hu_cau : CauchySeq u := hu_tend.cauchySeq
    have hx_cau : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hu_cau ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu_cau (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm, ← hx' m, ← hx' n, ← map_sub] at h1
      have h2 := hbound (x m - x n)
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hx_cau
    have htend : Filter.Tendsto u Filter.atTop (nhds (T x0)) := by
      have h := T.continuous.continuousAt.tendsto.comp hx0
      have hfun : (fun n => T (x n)) = u := funext hx'
      simpa [Function.comp_def, hfun] using h
    have hy : y = T x0 := tendsto_nhds_unique hu_tend htend
    exact ⟨x0, hy.symm⟩
  have hsurj : Function.Surjective T := by
    have hK_orth_bot : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hTz : T z = 0 := by
        have h0 : ⟪T z, T z⟫_ℝ = 0 := by
          rw [hT_sa z (T z), real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp hz (T (T z)) ⟨T z, rfl⟩
        exact inner_self_eq_zero.mp h0
      have hle := hbound z
      rw [hTz, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
    have : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
    have htop : LinearMap.range T.toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range T.toLinearMap), hK_orth_bot,
        Submodule.bot_orthogonal_eq_top]
    intro y
    have : y ∈ LinearMap.range T.toLinearMap := by rw [htop]; trivial
    exact this
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨⟨T, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩, rfl⟩


/-- Every quadratic `(T - a I)² + b² I` with `b ≠ 0` for a self-adjoint bounded operator `T`
on a real Hilbert space is invertible (`IsUnit`). -/
theorem selfAdj_quad_isUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (a b : ℝ) (hb : b ≠ 0) :
    IsUnit ((T - a • (1 : E →L[ℝ] E)) ^ 2 + (b ^ 2) • (1 : E →L[ℝ] E)) := by
  set Q : E →L[ℝ] E := (T - a • 1) ^ 2 + (b ^ 2) • 1
  have hTa_sa : ∀ x y, ⟪(T - a • (1 : E →L[ℝ] E)) x, y⟫_ℝ = ⟪x, (T - a • 1) y⟫_ℝ := fun x y => by
    change ⟪T x - a • x, y⟫_ℝ = ⟪x, T y - a • y⟫_ℝ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hT_sa]
  have hQ_sa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ := fun x y => by
    dsimp only [Q]
    change ⟪(T - a • 1) ((T - a • 1) x) + b ^ 2 • x, y⟫_ℝ =
      ⟪x, (T - a • 1) ((T - a • 1) y) + b ^ 2 • y⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hTa_sa, hTa_sa]
  have hQ_lb : ∀ x, b ^ 2 * ‖x‖ ≤ ‖Q x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinner : ⟪x, Q x⟫_ℝ = ‖(T - a • (1 : E →L[ℝ] E)) x‖ ^ 2 + b ^ 2 * ‖x‖ ^ 2 := by
      dsimp only [Q]
      change ⟪x, (T - a • 1) ((T - a • 1) x) + b ^ 2 • x⟫_ℝ = _
      rw [inner_add_right, inner_smul_right, ← hTa_sa, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    have hcs : ⟪x, Q x⟫_ℝ ≤ ‖x‖ * ‖Q x‖ := real_inner_le_norm x (Q x)
    nlinarith [sq_nonneg ‖(T - a • (1 : E →L[ℝ] E)) x‖]
  exact isUnit_of_selfAdj_bounded_below hQ_sa (sq_pos_of_ne_zero hb) hQ_lb

/-- Real polynomial invertibility on a self-adjoint bounded operator: if `T` is self-adjoint with
`IsUnit (T - t • 1)` for all `t ∉ S`, and `f : ℝ[X]` is nonzero with `∀ t ∈ S, f.eval t ≠ 0`,
then `IsUnit (Polynomial.aeval T f)`. -/
theorem selfAdj_poly_isUnit_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : E →L[ℝ] E))) :
    ∀ (n : ℕ) (f : Polynomial ℝ), f.natDegree ≤ n → f ≠ 0 → (∀ t ∈ S, f.eval t ≠ 0) →
      IsUnit (Polynomial.aeval T f) := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hf0 _
    have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hfc; exact hf0 hfc
    rw [hfc, Polynomial.aeval_C]
    refine ⟨⟨(f.coeff 0) • 1, (f.coeff 0)⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · ext1 x; simp [smul_smul, inv_mul_cancel₀ hc0]
    · ext1 x; simp [smul_smul, mul_inv_cancel₀ hc0]
  | succ n ih =>
    intro f hdeg hf0 hS
    by_cases hdeg0 : f.natDegree = 0
    · exact ih f (by omega) hf0 hS
    have hdeg_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg0
    set fc : Polynomial ℂ := f.map (algebraMap ℝ ℂ)
    have hfc_deg : fc.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective f
    obtain ⟨z, hz⟩ : ∃ z : ℂ, Polynomial.IsRoot fc z :=
      IsAlgClosed.exists_root fc (by
        intro h0
        have : fc.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
        omega)
    by_cases him : z.im = 0
    · -- Real root `r = z.re`
      set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
      have hfr : Polynomial.IsRoot f r := by
        rw [Polynomial.IsRoot, hz_eq] at hz
        have hmap : Polynomial.eval (r : ℂ) fc = ((Polynomial.eval r f : ℝ) : ℂ) := by
          dsimp only [fc]
          rw [Polynomial.eval_map]
          exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) r
        rw [hmap] at hz
        exact Complex.ofReal_eq_zero.mp hz
      obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hfr
      have hg0 : g ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
      have hlin0 : (Polynomial.X - Polynomial.C r : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hg_deg : g.natDegree ≤ n := by
        have hsum : f.natDegree = (Polynomial.X - Polynomial.C r).natDegree + g.natDegree := by
          rw [hfg, Polynomial.natDegree_mul hlin0 hg0]
        rw [Polynomial.natDegree_X_sub_C] at hsum; omega
      have hr_not_S : r ∉ S := fun hrS => hS r hrS hfr
      have hgS : ∀ t ∈ S, g.eval t ≠ 0 := fun t ht hg0' =>
        hS t ht (by rw [hfg, Polynomial.eval_mul, hg0', mul_zero])
      have hu1 : IsUnit (Polynomial.aeval T (Polynomial.X - Polynomial.C r)) := by
        simpa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using
          hres r hr_not_S
      have hu2 : IsUnit (Polynomial.aeval T g) := ih g hg_deg hg0 hgS
      rw [hfg, map_mul]
      exact hu1.mul hu2
    · -- Complex conjugate root pair: monic real quadratic `q = (X - z.re)² + z.im²` divides `f`
      set q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
      have hq_monic : q.Monic := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).Monic :=
          (Polynomial.monic_X_sub_C z.re).pow 2
        have hdeg_c : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).degree <
            ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).degree := by
          rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
          calc (Polynomial.C (z.im ^ 2) : Polynomial ℝ).degree ≤ 0 := Polynomial.degree_C_le
            _ < (2 : ℕ) • (1 : WithBot ℕ) := by decide
        exact h1.add_of_left hdeg_c
      have hq_deg : q.natDegree = 2 := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial ℝ).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        have h2 : (Polynomial.C (z.im ^ 2) : Polynomial ℝ).natDegree < 2 := by
          rw [Polynomial.natDegree_C]; omega
        dsimp only [q]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      -- Show `q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z))`
      have hqc_eq : q.map (algebraMap ℝ ℂ) =
          (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
        apply Polynomial.funext; intro w
        simp only [q, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Complex.coe_algebraMap, sq]
        apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      -- `star z` is also a root of `fc`
      have hz_conj : Polynomial.IsRoot fc (starRingEnd ℂ z) := by
        rw [Polynomial.IsRoot] at hz ⊢
        have h := congrArg (starRingEnd ℂ) hz
        rw [map_zero] at h
        have hcomm : starRingEnd ℂ (Polynomial.eval z fc) =
            Polynomial.eval (starRingEnd ℂ z) fc := by
          dsimp only [fc]
          rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
          congr 1
        rwa [← hcomm]
      have hne_conj : z ≠ starRingEnd ℂ z := by
        intro heq
        have := congrArg Complex.im heq
        simp at this
        exact him (by linarith)
      have hqc_dvd : q.map (algebraMap ℝ ℂ) ∣ fc := by
        rw [hqc_eq]
        obtain ⟨h1, hh1⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hroot1 : Polynomial.IsRoot h1 (starRingEnd ℂ z) := by
          rw [Polynomial.IsRoot] at hz_conj ⊢
          rw [hh1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hz_conj
          exact (mul_eq_zero.mp hz_conj).resolve_left (sub_ne_zero.mpr hne_conj.symm)
        obtain ⟨h2, hh2⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
        exact ⟨h2, by rw [hh1, hh2, mul_assoc]⟩
      -- Hence `f %ₘ q = 0` over `ℝ`
      have hmod0 : f %ₘ q = 0 := by
        have hdiv := Polynomial.modByMonic_add_div f q
        have hmap_div := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
        rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
        have hrem_dvd : q.map (algebraMap ℝ ℂ) ∣ (f %ₘ q).map (algebraMap ℝ ℂ) := by
          have : (f %ₘ q).map (algebraMap ℝ ℂ) =
              fc - q.map (algebraMap ℝ ℂ) * (f /ₘ q).map (algebraMap ℝ ℂ) := by
            dsimp only [fc]; rw [← hmap_div]; abel
          rw [this]; exact dvd_sub hqc_dvd (dvd_mul_right _ _)
        by_contra hne
        have hmap_ne : (f %ₘ q).map (algebraMap ℝ ℂ) ≠ 0 :=
          fun h => hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
            (by rw [h, Polynomial.map_zero]))
        have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hmap_ne
        have hlt := Polynomial.degree_modByMonic_lt f hq_monic
        have hdeg_r : ((f %ₘ q).map (algebraMap ℝ ℂ)).natDegree = (f %ₘ q).natDegree :=
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
        have hdeg_q : (q.map (algebraMap ℝ ℂ)).natDegree = q.natDegree :=
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
        rw [hdeg_r, hdeg_q] at hle
        have hlt' : (f %ₘ q).natDegree < q.natDegree :=
          Polynomial.natDegree_lt_natDegree hne hlt
        omega
      set g := f /ₘ q
      have hfg : f = q * g := by
        have hdiv := Polynomial.modByMonic_add_div f q
        rw [hmod0, zero_add] at hdiv; exact hdiv.symm
      have hg0 : g ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
      have hg_deg : g.natDegree ≤ n := by
        have hsum : f.natDegree = q.natDegree + g.natDegree := by
          rw [hfg, Polynomial.natDegree_mul hq_monic.ne_zero hg0]
        rw [hq_deg] at hsum; omega
      have hgS : ∀ t ∈ S, g.eval t ≠ 0 := fun t ht hg0' =>
        hS t ht (by rw [hfg, Polynomial.eval_mul, hg0', mul_zero])
      have hu1 : IsUnit (Polynomial.aeval T q) := by
        have hq_eval : Polynomial.aeval T q =
            (T - z.re • (1 : E →L[ℝ] E)) ^ 2 + (z.im ^ 2) • (1 : E →L[ℝ] E) := by
          dsimp only [q]
          simp [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, smul_pow]
        rw [hq_eval]
        exact selfAdj_quad_isUnit hT_sa z.re z.im him
      have hu2 : IsUnit (Polynomial.aeval T g) := ih g hg_deg hg0 hgS
      rw [hfg, map_mul]
      exact hu1.mul hu2

/-- Spectral-radius operator norm bound for a self-adjoint bounded operator on a real Hilbert space:
if `Q` is self-adjoint and `Q - c • 1` is a unit for every `|c| > M` (`0 ≤ M`), then `‖Q‖ ≤ M`. -/
theorem selfAdj_opNorm_le_of_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Q : E →L[ℝ] E} (hQ_sa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hres : ∀ c : ℝ, M < |c| → IsUnit (Q - c • (1 : E →L[ℝ] E))) :
    ‖Q‖ ≤ M := by
  by_contra hlt; push Not at hlt
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_lt hM hlt
  have hu_pos : IsUnit (Q - ‖Q‖ • (1 : E →L[ℝ] E)) :=
    hres ‖Q‖ (by rwa [abs_of_pos hQ_pos])
  have hu_neg : IsUnit (Q + ‖Q‖ • (1 : E →L[ℝ] E)) := by
    have := hres (-‖Q‖) (by rwa [abs_neg, abs_of_pos hQ_pos])
    simpa [neg_smul, sub_neg_eq_add] using this
  set W : E →L[ℝ] E := (Q - ‖Q‖ • 1) * (Q + ‖Q‖ • 1)
  have hW_unit : IsUnit W := hu_pos.mul hu_neg
  obtain ⟨U, hU⟩ := hW_unit
  set R : E →L[ℝ] E := ((U⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hRW : R * W = 1 := by rw [← hU]; exact Units.inv_mul U
  have hW_eq : ∀ x, W x = Q (Q x) - (‖Q‖ ^ 2) • x := fun x => by
    dsimp only [W]
    rw [mul_apply_eq_comp]
    change Q (Q x + ‖Q‖ • x) - ‖Q‖ • (Q x + ‖Q‖ • x) = _
    rw [map_add, map_smul, smul_add, smul_smul, sq]
    abel
  -- Choose `t < ‖Q‖` so close to `‖Q‖` that `‖Q‖² - t² < 1 / (2 ‖Q‖² (‖R‖ + 1)²)`
  set ε : ℝ := 1 / (2 * ‖Q‖ ^ 2 * (‖R‖ + 1) ^ 2)
  have hε_pos : 0 < ε := by positivity
  set t : ℝ := Real.sqrt (max 0 (‖Q‖ ^ 2 - ε))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_lt : t < ‖Q‖ := by
    have h1 : max 0 (‖Q‖ ^ 2 - ε) < ‖Q‖ ^ 2 := max_lt (sq_pos_of_pos hQ_pos) (by linarith)
    calc t = Real.sqrt (max 0 (‖Q‖ ^ 2 - ε)) := rfl
      _ < Real.sqrt (‖Q‖ ^ 2) := Real.sqrt_lt_sqrt (le_max_left _ _) h1
      _ = ‖Q‖ := Real.sqrt_sq hQ_pos.le
  -- By definition of `‖Q‖`, there exists `y` with `t * ‖y‖ < ‖Q y‖`, hence unit `x` with `t < ‖Q x‖`
  have hex : ∃ x : E, ‖x‖ = 1 ∧ t < ‖Q x‖ := by
    have hnot : ¬ ∀ y : E, ‖Q y‖ ≤ t * ‖y‖ := fun hall =>
      not_le_of_gt ht_lt (ContinuousLinearMap.opNorm_le_bound Q ht_nn hall)
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    have hy0 : y ≠ 0 := fun h => by rw [h, map_zero, norm_zero, mul_zero] at hy; linarith
    have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny_pos),
        inv_mul_cancel₀ hny_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny_pos)]
      calc t = ‖y‖⁻¹ * (t * ‖y‖) := by field_simp [hny_pos.ne']
        _ < ‖y‖⁻¹ * ‖Q y‖ := mul_lt_mul_of_pos_left hy (inv_pos.mpr hny_pos)
  obtain ⟨x, hx1, hQx_gt⟩ := hex
  have hQx_sq : ‖Q‖ ^ 2 - ε < ‖Q x‖ ^ 2 := by
    have h1 : t ^ 2 < ‖Q x‖ ^ 2 := by nlinarith [ht_nn, norm_nonneg (Q x)]
    have h2 : ‖Q‖ ^ 2 - ε ≤ t ^ 2 := by
      dsimp only [t]; rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    linarith
  -- Compute `‖W x‖² ≤ ‖Q‖² (‖Q‖² - ‖Q x‖²) < 1 / (‖R‖ + 1)²`
  have hWx_sq : ‖W x‖ ^ 2 < (1 / (‖R‖ + 1)) ^ 2 := by
    have hQQ : ‖Q (Q x)‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖Q x‖ ^ 2 := by
      have := Q.le_opNorm (Q x)
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      rwa [mul_pow] at this
    have hinner : ⟪Q (Q x), x⟫_ℝ = ‖Q x‖ ^ 2 := by
      rw [hQ_sa, real_inner_self_eq_norm_sq]
    have hexp : ‖W x‖ ^ 2 = ‖Q (Q x)‖ ^ 2 - 2 * ‖Q‖ ^ 2 * ‖Q x‖ ^ 2 + ‖Q‖ ^ 4 := by
      rw [hW_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Q‖),
        hx1, mul_one, inner_smul_right, hinner]
      ring
    have hbound1 : ‖W x‖ ^ 2 ≤ ‖Q‖ ^ 2 * (‖Q‖ ^ 2 - ‖Q x‖ ^ 2) := by nlinarith
    have hbound2 : ‖Q‖ ^ 2 * (‖Q‖ ^ 2 - ‖Q x‖ ^ 2) < ‖Q‖ ^ 2 * ε :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hQ_pos)
    have hε_eq : ‖Q‖ ^ 2 * ε = (1 / (‖R‖ + 1)) ^ 2 / 2 := by
      dsimp only [ε]; field_simp [hQ_pos.ne', (by positivity : (‖R‖ + 1 : ℝ) ≠ 0)]
    have hpos_r : 0 < (1 / (‖R‖ + 1)) ^ 2 := by positivity
    linarith
  have hWx_lt : ‖W x‖ < 1 / (‖R‖ + 1) := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have hcontra : (1 : ℝ) < 1 := by
    calc (1 : ℝ) = ‖x‖ := hx1.symm
      _ = ‖R (W x)‖ := by
            have := congrArg (fun f : E →L[ℝ] E => f x) hRW
            rw [mul_apply_eq_comp, one_apply_eq_self] at this
            rw [this]
      _ ≤ ‖R‖ * ‖W x‖ := R.le_opNorm (W x)
      _ ≤ ‖R‖ * (1 / (‖R‖ + 1)) := mul_le_mul_of_nonneg_left hWx_lt.le (norm_nonneg R)
      _ < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
  exact lt_irrefl 1 hcontra

/-- **Operator polynomial norm bound on a real Hilbert space**:
if `T` is self-adjoint, `S : Set ℝ` is nonempty with `IsUnit (T - t • 1)` for all `t ∉ S`,
and `p : ℝ[X]` satisfies `∀ t ∈ S, |p.eval t| ≤ M` (`0 ≤ M`), then `‖Polynomial.aeval T p‖ ≤ M`. -/
theorem selfAdj_poly_opNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : E →L[ℝ] E)))
    (p : Polynomial ℝ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ S, |p.eval t| ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ M := by
  have hP_sa : ∀ q : Polynomial ℝ, ∀ x y, ⟪Polynomial.aeval T q x, y⟫_ℝ = ⟪x, Polynomial.aeval T q y⟫_ℝ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro x y
      rw [map_add, add_apply, add_apply, inner_add_left, inner_add_right, ih₁, ih₂]
    | monomial k a =>
      intro x y
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply, smul_apply,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      congr 1
      clear a
      induction k generalizing x y with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, hT_sa, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ',
          mul_apply_eq_comp]
  refine selfAdj_opNorm_le_of_resolvent (hP_sa p) hM fun c hc => ?_
  have heq : Polynomial.aeval T p - c • (1 : E →L[ℝ] E) =
      Polynomial.aeval T (p - Polynomial.C c) := by
    rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  have hneS : ∀ t ∈ S, (p - Polynomial.C c).eval t ≠ 0 := by
    intro t ht h0
    rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h0
    have hle := hbound t ht
    rw [h0] at hle
    linarith
  have hne0 : p - Polynomial.C c ≠ 0 := by
    intro h0
    obtain ⟨t₀, ht₀⟩ := hS_ne
    exact hneS t₀ ht₀ (by rw [h0, Polynomial.eval_zero])
  exact selfAdj_poly_isUnit_of_ne_zero hT_sa hres (p - Polynomial.C c).natDegree
    (p - Polynomial.C c) le_rfl hne0 hneS

theorem selfAdj_poly_isSelfAdj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (p : Polynomial ℝ) :
    ∀ x y : H, ⟪Polynomial.aeval T p x, y⟫_ℝ = ⟪x, Polynomial.aeval T p y⟫_ℝ := by
  have hpow : ∀ n : ℕ, ∀ x y : H, ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (T ^ n) y⟫_ℝ := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      calc ⟪(T ^ (n + 1)) x, y⟫_ℝ
          = ⟪T ((T ^ n) x), y⟫_ℝ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪(T ^ n) x, T y⟫_ℝ := hT_sa _ _
        _ = ⟪x, (T ^ n) (T y)⟫_ℝ := ih _ _
        _ = ⟪x, (T ^ (n + 1)) y⟫_ℝ := by rw [← mul_apply_eq_comp, ← pow_succ]
  intro x y
  have hrepr := Polynomial.as_sum_range_C_mul_X_pow p
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sum_apply, smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hpow n]

/-- Uniform real polynomial approximants to a continuous function on a closed interval
converge in operator norm when evaluated at a real self-adjoint operator with spectrum
in that interval. The rate displayed below concerns the scalar approximants. -/
theorem exists_real_cfc_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {T : H →L[ℝ] H} (hT_sa : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {S : Set ℝ} (hS_ne : S.Nonempty) (hres : ∀ t : ℝ, t ∉ S → IsUnit (T - t • (1 : H →L[ℝ] H)))
    {a b : ℝ} (hS_sub : S ⊆ Set.Icc a b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ (p : ℕ → Polynomial ℝ) (F : H →L[ℝ] H),
      (∀ n : ℕ, ∀ t ∈ Set.Icc a b, |(p n).eval t - f t| < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => Polynomial.aeval T (p n)) atTop (𝓝 F) := by
  have happrox : ∀ n : ℕ, ∃ q : Polynomial ℝ,
      ∀ t ∈ Set.Icc a b, |q.eval t - f t| < 1 / ((n : ℝ) + 1) := fun n =>
    exists_polynomial_near_of_continuousOn a b f hf.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using happrox
  have hcauchy : CauchySeq (fun n => Polynomial.aeval T (p n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hbd : ∀ t ∈ S, |(p m - p n).eval t| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      intro t ht
      have htm := hp m t (hS_sub ht)
      have htn := hp n t (hS_sub ht)
      rw [Polynomial.eval_sub]
      calc |(p m).eval t - (p n).eval t|
          = |((p m).eval t - f t) - ((p n).eval t - f t)| := by ring_nf
        _ ≤ |(p m).eval t - f t| + |(p n).eval t - f t| := abs_sub _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by linarith
    have hnorm := selfAdj_poly_opNorm_le hT_sa hS_ne hres (p m - p n) (by positivity) hbd
    have hm_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hn_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    linarith
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨p, F, hp, hF⟩

end Saddle
