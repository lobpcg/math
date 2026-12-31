import Saddle.Profile
import Saddle.HilbertCap
import Saddle.ProfileSharpness
import Mathlib.Analysis.Convex.Slope

namespace Saddle
open BigOperators ContinuousLinearMap Set MeasureTheory Filter
open scoped Topology

/-! ### Sharp combined spectral-cap bound (Section 4.1, Proposition 4.2)

Formalizes the sharp combined spectral-cap theory using finitely many spectral-cap coercivities
`a_j ≤ α_{t_j} = rayleighLower (hilbertCap A hA t_j) N_0` at `0 = t_0 < t_1 < ... < t_k`:
1. Concave secant slopes `σ_j = (φ_s(t_j) - φ_s(t_{j-1})) / (t_j - t_{j-1})` and strictly positive
   second-difference weights `c_j = σ_j - σ_{j+1} > 0` (`c_k = σ_k > 0`).
2. Elementary bandwise chord inequality `band_resolvent_chord_le` (`p q ⟨T⁻¹ v, v⟩ ≤ (p + q) ‖v‖² - ⟨T v, v⟩`)
   on any reducing subspace where `p I ≤ T ≤ q I`, requiring NO spectral measures or polynomials.
3. Unconditional Hilbert-space operator resolvent bound
   `∑ c_j ⟨A_{t_j} x, x⟩ ≤ (b² / s) (‖x‖² - d ⟨T⁻¹ x, x⟩)` for arbitrary bounded positive `A`.
4. Summation-by-parts identity `∑ c_j a_j = ∑ q_j (φ_s(t_j) - φ_s(t_{j-1}))` and Hilbert-space
   positive spectral exclusion `(0, s] ∩ spec(K) = ∅` whenever `∑ q_j (φ_s(t_j) - φ_s(t_{j-1})) > s`.
5. Concave slope admissibility `1 ≥ q_1 ≥ ... ≥ q_k ≥ 0` for exact cap coercivities `a_j = α_{t_j}`,
   exact `(k+1)`-primal / `k`-multiplier sharpness witness realizing all `a_j` and the combined-cap
   endpoint, dominance over every sampled cubic `root b t_m a_m`, and Section 4.3 `(0, 1, 4)` recovery. -/

section CombinedCapAlgebra

/-- Secant slope `(φ_s(t₂) - φ_s(t₁)) / (t₂ - t₁) = b² d / ((d + s t₁)(d + s t₂))`. -/
noncomputable def capSecantSlope (b s t₁ t₂ : ℝ) : ℝ :=
  b ^ 2 * (b ^ 2 - s ^ 2) / ((b ^ 2 - s ^ 2 + s * t₁) * (b ^ 2 - s ^ 2 + s * t₂))

/-- Nonnegative second-difference weight `c_j` on `hilbertCap A hA (t (j + 1))` for `0 ≤ j < k`. -/
noncomputable def capCombWeight (b s : ℝ) (k : ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j + 1 < k then
    capSecantSlope b s (t j) (t (j + 1)) - capSecantSlope b s (t (j + 1)) (t (j + 2))
  else
    capSecantSlope b s (t j) (t (j + 1))

/-- Finite-difference cap slope `q_j = (a (j + 1) - a j) / (t (j + 1) - t j)`. -/
noncomputable def capDataSlope (t a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (a (j + 1) - a j) / (t (j + 1) - t j)

theorem capSecantSlope_pos {b s t₁ t₂ : ℝ} (hs : 0 < s) (hsb : s < b)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) : 0 < capSecantSlope b s t₁ t₂ := by
  unfold capSecantSlope
  have hb : 0 < b := lt_trans hs hsb
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hd1 : 0 < b ^ 2 - s ^ 2 + s * t₁ := profile_denom_pos hs hsb ht₁
  have hd2 : 0 < b ^ 2 - s ^ 2 + s * t₂ := profile_denom_pos hs hsb ht₂
  exact div_pos (mul_pos (sq_pos_of_pos hb) hd) (mul_pos hd1 hd2)

theorem capSecantSlope_mul_sub {b s t₁ t₂ : ℝ} (hs : 0 < s) (hsb : s < b)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    capSecantSlope b s t₁ t₂ * (t₂ - t₁) = profilePhi b s t₂ - profilePhi b s t₁ := by
  have hd1 : b ^ 2 - s ^ 2 + s * t₁ ≠ 0 := (profile_denom_pos hs hsb ht₁).ne'
  have hd2 : b ^ 2 - s ^ 2 + s * t₂ ≠ 0 := (profile_denom_pos hs hsb ht₂).ne'
  unfold capSecantSlope profilePhi
  field_simp [hd1, hd2]
  ring

theorem capCombWeight_pos {b s : ℝ} {k : ℕ} {t : ℕ → ℝ}
    (hs : 0 < s) (hsb : s < b) (ht_nn : ∀ i, 0 ≤ t i)
    (hstrict : ∀ j < k, t j < t (j + 1)) {j : ℕ} (hj : j < k) :
    0 < capCombWeight b s k t j := by
  unfold capCombWeight
  split_ifs with hlt
  · unfold capSecantSlope
    have hb : 0 < b := lt_trans hs hsb
    have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
    have hd0 : 0 < b ^ 2 - s ^ 2 + s * t j := profile_denom_pos hs hsb (ht_nn j)
    have hd1 : 0 < b ^ 2 - s ^ 2 + s * t (j + 1) := profile_denom_pos hs hsb (ht_nn (j + 1))
    have hd2 : 0 < b ^ 2 - s ^ 2 + s * t (j + 2) := profile_denom_pos hs hsb (ht_nn (j + 2))
    have hstep : t j < t (j + 2) := lt_trans (hstrict j hj) (hstrict (j + 1) hlt)
    have hprod_lt : (b ^ 2 - s ^ 2 + s * t j) * (b ^ 2 - s ^ 2 + s * t (j + 1)) <
        (b ^ 2 - s ^ 2 + s * t (j + 1)) * (b ^ 2 - s ^ 2 + s * t (j + 2)) := by
      have h1 : b ^ 2 - s ^ 2 + s * t j < b ^ 2 - s ^ 2 + s * t (j + 2) := by nlinarith
      nlinarith
    have hnum : 0 < b ^ 2 * (b ^ 2 - s ^ 2) := mul_pos (sq_pos_of_pos hb) hd
    have hdiv := div_lt_div_of_pos_left hnum (mul_pos hd0 hd1) hprod_lt
    linarith
  · exact capSecantSlope_pos hs hsb (ht_nn j) (ht_nn (j + 1))

/-- Tail sum of `capCombWeight`: `∑_{j=m}^{k-1} c_j = σ_m` for `m < k`. -/
theorem capCombWeight_tail_sum (b s : ℝ) (k : ℕ) (t : ℕ → ℝ) :
    ∀ m ≤ k,
      ∑ j ∈ Finset.Ico m k, capCombWeight b s k t j =
        if m < k then capSecantSlope b s (t m) (t (m + 1)) else 0 := by
  intro m hm
  have hrec : ∀ d : ℕ, d ≤ k →
      ∑ j ∈ Finset.Ico (k - d) k, capCombWeight b s k t j =
        if k - d < k then capSecantSlope b s (t (k - d)) (t (k - d + 1)) else 0 := by
    intro d
    induction d with
    | zero =>
      intro _; simp
    | succ d ih =>
      intro hd
      have hkm : k - (d + 1) < k := by omega
      have hnext : k - (d + 1) + 1 = k - d := by omega
      have hnext2 : k - (d + 1) + 2 = k - d + 1 := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hkm, hnext, ih (by omega)]
      simp only [hkm, ↓reduceIte]
      unfold capCombWeight
      rw [hnext, hnext2]
      split_ifs with hlt <;> ring
  have h := hrec (k - m) (Nat.sub_le k m)
  rw [Nat.sub_sub_self hm] at h
  exact h

/-- Exact piecewise-linear interpolation identity at every node `t m` (`m ≤ k`):
`∑_{j<m} c_j t_{j+1} + (∑_{j=m}^{k-1} c_j) t_m = φ_s(t_m)`. -/
theorem capCombWeight_node_value {b s : ℝ} {k : ℕ} {t : ℕ → ℝ}
    (hs : 0 < s) (hsb : s < b) (ht0 : t 0 = 0) (ht_nn : ∀ i, 0 ≤ t i) :
    ∀ m ≤ k,
      (∑ j ∈ Finset.range m, capCombWeight b s k t j * t (j + 1)) +
        (∑ j ∈ Finset.Ico m k, capCombWeight b s k t j) * t m =
      profilePhi b s (t m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [profilePhi, ht0]
  | succ m ih =>
    intro hm
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have htail_m := capCombWeight_tail_sum b s k t m hm_lt.le
    have htail_m1 := capCombWeight_tail_sum b s k t (m + 1) hm
    simp only [hm_lt, ↓reduceIte] at htail_m
    have hsplit : ∑ j ∈ Finset.Ico m k, capCombWeight b s k t j =
        capCombWeight b s k t m + ∑ j ∈ Finset.Ico (m + 1) k, capCombWeight b s k t j :=
      Finset.sum_eq_sum_Ico_succ_bot hm_lt (f := capCombWeight b s k t)
    have hih := ih hm_lt.le
    rw [Finset.sum_range_succ]
    have hslope := capSecantSlope_mul_sub hs hsb (ht_nn m) (ht_nn (m + 1))
    have hmul : (capCombWeight b s k t m + ∑ j ∈ Finset.Ico (m + 1) k, capCombWeight b s k t j) *
        t (m + 1) = capSecantSlope b s (t m) (t (m + 1)) * t (m + 1) := by
      rw [← hsplit, htail_m]
    rw [htail_m] at hih
    linarith [hih, hmul, hslope]

/-- Exact summation by parts linking `∑ c_j a_{j+1}` to `∑ q_j (φ_s(t_{j+1}) - φ_s(t_j))`. -/
theorem combined_cap_sum_by_parts {b s : ℝ} {k : ℕ} {t a : ℕ → ℝ}
    (hs : 0 < s) (hsb : s < b) (ht_nn : ∀ i, 0 ≤ t i)
    (hstrict : ∀ j < k, t j < t (j + 1)) (ha0 : a 0 = 0) :
    ∑ j ∈ Finset.range k, capCombWeight b s k t j * a (j + 1) =
      ∑ j ∈ Finset.range k, capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) := by
  have hstep : ∀ j ∈ Finset.range k,
      capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) =
        capSecantSlope b s (t j) (t (j + 1)) * (a (j + 1) - a j) := by
    intro j hj
    have hlt := hstrict j (Finset.mem_range.mp hj)
    have hne : t (j + 1) - t j ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [← capSecantSlope_mul_sub hs hsb (ht_nn j) (ht_nn (j + 1))]
    unfold capDataSlope
    field_simp [hne]
  rw [Finset.sum_congr rfl hstep]
  have htel : ∀ m ≤ k,
      ∑ j ∈ Finset.range m, capSecantSlope b s (t j) (t (j + 1)) * (a (j + 1) - a j) =
        (∑ j ∈ Finset.range m, capCombWeight b s k t j * a (j + 1)) +
        (if m < k then capSecantSlope b s (t m) (t (m + 1)) * a m else 0) := by
    intro m
    induction m with
    | zero =>
      intro _; simp [ha0]
    | succ m ih =>
      intro hm
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ, ih hm_lt.le, Finset.sum_range_succ]
      simp only [hm_lt, ↓reduceIte]
      unfold capCombWeight
      split_ifs with hlt <;> ring
  have h := htel k le_rfl
  simp only [lt_irrefl, ↓reduceIte, add_zero] at h
  exact h.symm

end CombinedCapAlgebra

section CombinedCapHilbert

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
/-- Elementary bandwise chord inequality for the inverse of a symmetric operator `T`
on a closed `T`-invariant subspace `W` where `p I ≤ T ≤ q I` (`0 < p ≤ q`):
`p q ⟨u, v⟩ ≤ (p + q) ‖v‖² - ⟨T v, v⟩` whenever `u ∈ W` and `T u = v`. -/
theorem band_resolvent_chord_le (T : H →L[ℝ] H) (hTsym : T.IsSymmetric)
    (W : Submodule ℝ H) [CompleteSpace W] (hWinv : ∀ w ∈ W, T w ∈ W)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hlow : ∀ w ∈ W, p * ‖w‖ ^ 2 ≤ inner ℝ (T w) w)
    (hhigh : ∀ w ∈ W, inner ℝ (T w) w ≤ q * ‖w‖ ^ 2)
    {u v : H} (hu : u ∈ W) (hTu : T u = v) :
    p * q * inner ℝ u v ≤ (p + q) * ‖v‖ ^ 2 - inner ℝ (T v) v := by
  let m : ℝ := (p + q) / 2
  let r : ℝ := (q - p) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  -- Restrict S = T - m I to W and bound its operator norm by r via Rayleigh quotient
  let S : H →L[ℝ] H := T - m • ContinuousLinearMap.id ℝ H
  have hS_inv : ∀ w ∈ W, S w ∈ W := fun w hw => W.sub_mem (hWinv w hw) (W.smul_mem m hw)
  let SW : W →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun w => ⟨S w.1, hS_inv w.1 w.2⟩
        map_add' := fun w₁ w₂ => Subtype.ext (map_add S w₁.1 w₂.1)
        map_smul' := fun c w => Subtype.ext (map_smul S c w.1) }
      ‖S‖
      (fun w => S.le_opNorm w.1)
  have hSW_sym : SW.IsSymmetric := by
    intro w₁ w₂
    change inner ℝ (T w₁.1 - m • w₁.1) w₂.1 = inner ℝ w₁.1 (T w₂.1 - m • w₂.1)
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ (T w₁.1) w₂.1 = inner ℝ w₁.1 (T w₂.1) from hTsym w₁.1 w₂.1]
  have hSW_norm : ‖SW‖ ≤ r := by
    rw [SW.norm_eq_iSup_rayleighQuotient hSW_sym]
    apply ciSup_le
    intro w
    by_cases hw0 : w = 0
    · simp only [hw0, rayleighQuotient_apply_zero, abs_zero]; exact hr
    · have hnw : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      have hform : inner ℝ (SW w) w = inner ℝ (T w.1) w.1 - m * ‖w‖ ^ 2 := by
        change inner ℝ (T w.1 - m • w.1) w.1 = _
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; rfl
      have hnw_eq : ‖(w : H)‖ = ‖w‖ := rfl
      have hl : p * ‖w‖ ^ 2 ≤ inner ℝ (T w.1) w.1 := hnw_eq ▸ hlow w.1 w.2
      have hh : inner ℝ (T w.1) w.1 ≤ q * ‖w‖ ^ 2 := hnw_eq ▸ hhigh w.1 w.2
      have habs : |inner ℝ (SW w) w| ≤ r * ‖w‖ ^ 2 := by
        rw [hform, abs_le]; dsimp only [m, r]; constructor <;> linarith
      simp only [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, abs_div,
        abs_of_pos hnw, div_le_iff₀ hnw]
      exact habs
  have hSu_le : ‖v - m • u‖ ^ 2 ≤ r ^ 2 * ‖u‖ ^ 2 := by
    have h1 : ‖SW ⟨u, hu⟩‖ ≤ r * ‖(⟨u, hu⟩ : W)‖ :=
      (SW.le_opNorm ⟨u, hu⟩).trans (mul_le_mul_of_nonneg_right hSW_norm (norm_nonneg _))
    change ‖T u - m • u‖ ≤ r * ‖u‖ at h1
    rw [hTu] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at hsq
  -- Apply upper bound `T ≤ q I` at `w = v - p • u ∈ W`
  have hv_mem : v ∈ W := hTu ▸ hWinv u hu
  have hw_mem : v - p • u ∈ W := W.sub_mem hv_mem (W.smul_mem p hu)
  have hTw := hhigh (v - p • u) hw_mem
  -- Exact inner-product expansions
  have hTvu : inner ℝ (T v) u = ‖v‖ ^ 2 := by
    rw [show inner ℝ (T v) u = inner ℝ v (T u) from hTsym v u, hTu, real_inner_self_eq_norm_sq]
  have huv_sym : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  have hexp1 : ‖v - m • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * m * inner ℝ u v + m ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, huv_sym]
    ring
  have hexp2 : ‖v - p • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * p * inner ℝ u v + p ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, huv_sym]
    ring
  have hexp3 : inner ℝ (T (v - p • u)) (v - p • u) =
      inner ℝ (T v) v - 2 * p * ‖v‖ ^ 2 + p ^ 2 * inner ℝ u v := by
    rw [map_sub, map_smul, hTu, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hTvu, huv_sym]
    ring
  rw [hexp1] at hSu_le
  rw [hexp2, hexp3] at hTw
  have hterm1 : 0 ≤ p * (r ^ 2 * ‖u‖ ^ 2 - (‖v‖ ^ 2 - 2 * m * inner ℝ u v + m ^ 2 * ‖u‖ ^ 2)) :=
    mul_nonneg hp.le (sub_nonneg.mpr hSu_le)
  have hterm2 : 0 ≤ q * (‖v‖ ^ 2 - 2 * p * inner ℝ u v + p ^ 2 * ‖u‖ ^ 2) -
      (inner ℝ (T v) v - 2 * p * ‖v‖ ^ 2 + p ^ 2 * inner ℝ u v) :=
    sub_nonneg.mpr hTw
  have hid : (p + q) * ‖v‖ ^ 2 - inner ℝ (T v) v - p * q * inner ℝ u v =
      p * (r ^ 2 * ‖u‖ ^ 2 - (‖v‖ ^ 2 - 2 * m * inner ℝ u v + m ^ 2 * ‖u‖ ^ 2)) +
      (q * (‖v‖ ^ 2 - 2 * p * inner ℝ u v + p ^ 2 * ‖u‖ ^ 2) -
        (inner ℝ (T v) v - 2 * p * ‖v‖ ^ 2 + p ^ 2 * inner ℝ u v)) := by
    dsimp only [m, r]; ring
  linarith

/-- Unconditional Hilbert-space combined-cap resolvent inequality for ANY bounded positive `A`,
ANY strictly increasing positive nodes `0 = t 0 < t 1 < ... < t k`, and ANY `0 < s < b`:
`∑_{j=0}^{k-1} c_j ⟨hilbertCap A (t (j+1)) x, x⟩ ≤ (b² / s) (‖x‖² - (b² - s²) ⟨y, x⟩)`
where `((b² - s²) I + s A) y = x`. -/
theorem hilbert_combined_cap_resolvent_bound (A : H →L[ℝ] H) (hA : A.IsPositive)
    {b s : ℝ} {k : ℕ} {t : ℕ → ℝ}
    (hs : 0 < s) (hsb : s < b) (ht0 : t 0 = 0)
    (hstrict : ∀ j < k, t j < t (j + 1)) :
    let T : H →L[ℝ] H := (b ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ H + s • A
    ∀ x y : H, T y = x →
      ∑ j ∈ Finset.range k, capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) x) x ≤
        (b ^ 2 / s) * (‖x‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ y x) := by
  intro T x y hTy
  have hb : 0 < b := lt_trans hs hsb
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have ht_mono_le : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
    intro i j hij hjk
    induction j with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjk)).trans
          (hstrict j (Nat.lt_of_succ_le hjk)).le
  have ht_pos : ∀ j, 1 ≤ j → j ≤ k → 0 < t j := by
    intro j hj1 hjk
    have h1 : 0 < t 1 := by rw [← ht0]; exact hstrict 0 (lt_of_lt_of_le (Nat.zero_lt_one) (hj1.trans hjk))
    exact h1.trans_le (ht_mono_le 1 j hj1 hjk)
  have ht_nn : ∀ j, j ≤ k → 0 ≤ t j := by
    intro j hjk
    cases j with
    | zero => rw [ht0]
    | succ j => exact (ht_pos (j + 1) (Nat.succ_pos j) hjk).le
  -- Extend t beyond k monotonically so helper lemmas apply on all ℕ
  let t' : ℕ → ℝ := fun j => if j ≤ k then t j else t k + ((j - k : ℕ) : ℝ)
  have ht'_eq : ∀ j ≤ k, t' j = t j := fun j hj => by simp [t', hj]
  have ht'_nn : ∀ j, 0 ≤ t' j := by
    intro j; dsimp only [t']
    split_ifs with hj
    · exact ht_nn j hj
    · have hk_nn : 0 ≤ t k := ht_nn k le_rfl
      positivity
  have hT_sym : T.IsSymmetric := by
    intro u v
    change inner ℝ ((b ^ 2 - s ^ 2) • u + s • A u) v =
      inner ℝ u ((b ^ 2 - s ^ 2) • v + s • A v)
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      show inner ℝ (A u) v = inner ℝ u (A v) from hA.isSymmetric u v]
  have hT_coerc : ∀ v : H, (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
    intro v
    change (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • v + s • A v) v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg hs.le (hA.inner_nonneg_left v)]
  have hT_bij : Function.Bijective T := coercive_bijective T hd hT_coerc
  -- Nested reducing subspaces E 0 = ⊤, E m = powerThresholdSpace A (t m) for 1 ≤ m ≤ k
  let E : ℕ → Submodule ℝ H := fun m => if m = 0 then ⊤ else powerThresholdSpace A (t m)
  have hE_closed : ∀ m, IsClosed (E m : Set H) := fun m => by
    dsimp only [E]; by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact isClosed_univ
    · simp only [hm, ↓reduceIte]
      exact (completeSpace_coe_iff_isComplete.mp (powerThreshold_complete A hA (t m))).isClosed
  have hE_comp : ∀ m, CompleteSpace (E m) := fun m => (hE_closed m).completeSpace_coe
  have hE_invA : ∀ m, m ≤ k → ∀ z ∈ E m, A z ∈ E m := by
    intro m hm z hz
    dsimp only [E] at hz ⊢
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte] at hz ⊢; trivial
    · simp only [hm0, ↓reduceIte] at hz ⊢
      exact (powerThreshold_spec A hA (ht_pos m (Nat.pos_of_ne_zero hm0) hm)).2.2 z hz
  have hE_invT : ∀ m, m ≤ k → ∀ z ∈ E m, T z ∈ E m := fun m hm z hz =>
    (E m).add_mem ((E m).smul_mem _ hz) ((E m).smul_mem _ (hE_invA m hm z hz))
  have hE_lowA : ∀ m, m ≤ k → ∀ z ∈ E m, t m * ‖z‖ ^ 2 ≤ inner ℝ (A z) z := by
    intro m hm z hz
    dsimp only [E] at hz
    by_cases hm0 : m = 0
    · subst hm0; rw [ht0, zero_mul]; exact hA.inner_nonneg_left z
    · simp only [hm0, ↓reduceIte] at hz
      exact (powerThreshold_spec A hA (ht_pos m (Nat.pos_of_ne_zero hm0) hm)).2.1 z hz
  have hE_highA : ∀ m, 1 ≤ m → m ≤ k → ∀ z ∈ (E m)ᗮ, inner ℝ (A z) z ≤ t m * ‖z‖ ^ 2 := by
    intro m hm1 hmk z hz
    dsimp only [E] at hz
    rw [ite_eq_right (fun h => Nat.ne_of_gt hm1 h)] at hz
    exact powerThreshold_low_form A hA (ht_pos m hm1 hmk).le z hz
  have hE_anti : ∀ i j, i ≤ j → j ≤ k → E j ≤ E i := by
    intro i j hij hjk
    dsimp only [E]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hj0 : j ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      exact powerThreshold_antitone A hA (ht_pos i (Nat.pos_of_ne_zero hi0) (hij.trans hjk))
        (ht_mono_le i j hij hjk)
  -- Helper: projection onto any closed T-invariant subspace commutes with T
  have hproj_comm : ∀ (S : Submodule ℝ H) [CompleteSpace S],
      (∀ z ∈ S, T z ∈ S) → ∀ v, S.starProjection (T v) = T (S.starProjection v) := by
    intro S _ hSinv v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hSinv _ (S.orthogonalProjectionOnto v).property
    · intro w hw
      rw [← map_sub]
      exact (hT_sym _ _).trans (S.starProjection_inner_eq_zero v (T w) (hSinv w hw))
  -- Helper: projection onto E (m+1) commutes with every hilbertCap A hA (t (j+1))
  have hproj_comm_cap : ∀ m < k, ∀ j < k,
      letI : CompleteSpace (E (m + 1)) := hE_comp (m + 1)
      ∀ v, (E (m + 1)).starProjection (hilbertCap A hA (t (j + 1)) v) =
        hilbertCap A hA (t (j + 1)) ((E (m + 1)).starProjection v) := by
    intro m hm j hj v
    let : CompleteSpace (E (m + 1)) := hE_comp (m + 1)
    have hinv : ∀ z ∈ E (m + 1), A z ∈ E (m + 1) := hE_invA (m + 1) hm
    let : CompleteSpace (powerThresholdSpace A (t (j + 1))) := powerThreshold_complete A hA (t (j + 1))
    have hcomp_E : E (m + 1) = powerThresholdSpace A (t (j + 1)) ∨
        E (m + 1) ≤ powerThresholdSpace A (t (j + 1)) ∨
        powerThresholdSpace A (t (j + 1)) ≤ E (m + 1) := by
      rcases le_total m j with hmj | hjm
      · right; right
        have := hE_anti (m + 1) (j + 1) (Nat.succ_le_succ hmj) hj
        simpa [E] using this
      · right; left
        have := hE_anti (j + 1) (m + 1) (Nat.succ_le_succ hjm) hm
        simpa [E] using this
    have hle_or : E (m + 1) ≤ powerThresholdSpace A (t (j + 1)) ∨
        powerThresholdSpace A (t (j + 1)) ≤ E (m + 1) := by
      rcases hcomp_E with h | h
      · exact Or.inl h.le
      · exact h
    have hcapA : ∀ z, (E (m + 1)).starProjection (A z) = A ((E (m + 1)).starProjection z) := by
      intro z
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact hinv _ ((E (m + 1)).orthogonalProjectionOnto z).property
      · intro w hw
        rw [← map_sub]
        exact (hA.isSymmetric _ _).trans ((E (m + 1)).starProjection_inner_eq_zero z (A w) (hinv w hw))
    have hprojs : ∀ z,
        (E (m + 1)).starProjection ((powerThresholdSpace A (t (j + 1))).starProjection z) =
          (powerThresholdSpace A (t (j + 1))).starProjection ((E (m + 1)).starProjection z) := by
      intro z
      rcases hle_or with h1 | h2
      · rw [nested_proj _ _ h1]
        exact (Submodule.starProjection_eq_self_iff.mpr
          (h1 ((E (m + 1)).orthogonalProjectionOnto z).property)).symm
      · rw [nested_proj _ _ h2]
        exact Submodule.starProjection_eq_self_iff.mpr
          (h2 ((powerThresholdSpace A (t (j + 1))).orthogonalProjectionOnto z).property)
    change (E (m + 1)).starProjection
        (A (v - (powerThresholdSpace A (t (j + 1))).starProjection v) +
          t (j + 1) • (powerThresholdSpace A (t (j + 1))).starProjection v) =
      A ((E (m + 1)).starProjection v -
        (powerThresholdSpace A (t (j + 1))).starProjection ((E (m + 1)).starProjection v)) +
        t (j + 1) • (powerThresholdSpace A (t (j + 1))).starProjection ((E (m + 1)).starProjection v)
    rw [map_add, map_smul, hcapA, map_sub, hprojs]
  -- Downward induction on m = k - r (from m = k down to m = 0)
  have hind : ∀ r : ℕ, r ≤ k →
      ∀ v u : H, v ∈ E (k - r) → T u = v →
        ∑ j ∈ Finset.range k, capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) v) v ≤
          (b ^ 2 / s) * (‖v‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ u v) := by
    intro r
    induction r with
    | zero =>
      intro _ v u hv hTu
      rw [Nat.sub_zero] at hv
      -- Base case v ∈ E k: every cap acts as t (j + 1) • v
      have hcap_act : ∀ j ∈ Finset.range k,
          inner ℝ (hilbertCap A hA (t (j + 1)) v) v = t (j + 1) * ‖v‖ ^ 2 := by
        intro j hj
        have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        let : CompleteSpace (powerThresholdSpace A (t (j + 1))) :=
          powerThreshold_complete A hA (t (j + 1))
        have hvj : v ∈ powerThresholdSpace A (t (j + 1)) := by
          have hsub := hE_anti (j + 1) k hjk le_rfl
          simpa [E] using hsub hv
        have hprojv : (powerThresholdSpace A (t (j + 1))).starProjection v = v :=
          Submodule.starProjection_eq_self_iff.mpr hvj
        change inner ℝ (A (v - (powerThresholdSpace A (t (j + 1))).starProjection v) +
            t (j + 1) • (powerThresholdSpace A (t (j + 1))).starProjection v) v = _
        rw [hprojv, sub_self, map_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hlhs : ∑ j ∈ Finset.range k,
          capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) v) v =
          profilePhi b s (t k) * ‖v‖ ^ 2 := by
        have hrew : ∀ j ∈ Finset.range k,
            capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) v) v =
              (capCombWeight b s k t j * t (j + 1)) * ‖v‖ ^ 2 := fun j hj => by
          rw [hcap_act j hj]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
        congr 1
        have hnode := capCombWeight_node_value (k := k) (t := t') hs hsb
          (by rw [ht'_eq 0 (Nat.zero_le k), ht0]) ht'_nn k le_rfl
        simp only [Finset.Ico_self, Finset.sum_empty, zero_mul, add_zero, ht'_eq k le_rfl] at hnode
        have hcongr : ∑ j ∈ Finset.range k, capCombWeight b s k t j * t (j + 1) =
            ∑ j ∈ Finset.range k, capCombWeight b s k t' j * t' (j + 1) := by
          apply Finset.sum_congr rfl; intro j hj
          have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hcw : capCombWeight b s k t j = capCombWeight b s k t' j := by
            unfold capCombWeight; split_ifs with hlt
            · rw [ht'_eq j (by omega), ht'_eq (j + 1) hj1, ht'_eq (j + 2) (by omega)]
            · rw [ht'_eq j (by omega), ht'_eq (j + 1) hj1]
          rw [hcw, ht'_eq (j + 1) hj1]
        rw [hcongr, hnode]
      -- On E k, u ∈ E k and (d + s t k) ‖u‖² ≤ ⟨T u, u⟩ = ⟨v, u⟩, giving ⟨u, v⟩ ≤ (d + s t k)⁻¹ ‖v‖²
      let : CompleteSpace (E k) := hE_comp k
      have hu_mem : u ∈ E k := by
        have h1 : (E k).starProjection (T u) = T ((E k).starProjection u) :=
          hproj_comm (E k) (hE_invT k le_rfl) u
        rw [hTu, Submodule.starProjection_eq_self_iff.mpr hv] at h1
        have heq : (E k).starProjection u = u := hT_bij.1 (h1.symm.trans hTu.symm)
        rw [← heq]
        exact ((E k).orthogonalProjectionOnto u).property
      have hden_pos : 0 < b ^ 2 - s ^ 2 + s * t k := profile_denom_pos hs hsb (ht_nn k le_rfl)
      have hTu_low : (b ^ 2 - s ^ 2 + s * t k) * ‖u‖ ^ 2 ≤ inner ℝ v u := by
        rw [← hTu]
        change (b ^ 2 - s ^ 2 + s * t k) * ‖u‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • u + s • A u) u
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith [mul_le_mul_of_nonneg_left (hE_lowA k le_rfl u hu_mem) hs.le]
      have huv_le : (b ^ 2 - s ^ 2 + s * t k) * inner ℝ u v ≤ ‖v‖ ^ 2 := by
        have hcs : inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
        have h1 : (b ^ 2 - s ^ 2 + s * t k) * ‖u‖ ≤ ‖v‖ := by
          by_cases hu0 : ‖u‖ = 0
          · rw [hu0, mul_zero]; exact norm_nonneg v
          · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
            nlinarith
        have h2 : (b ^ 2 - s ^ 2 + s * t k) * inner ℝ u v ≤
            (b ^ 2 - s ^ 2 + s * t k) * (‖u‖ * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left (real_inner_le_norm u v) hden_pos.le
        nlinarith [norm_nonneg v]
      rw [hlhs]
      have hphi_eq : profilePhi b s (t k) =
          (b ^ 2 / s) * (1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) := by
        unfold profilePhi
        rw [div_eq_iff hden_pos.ne']
        have h1 : (1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) * (b ^ 2 - s ^ 2 + s * t k) =
            s * t k := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']; ring
        calc b ^ 2 * t k = (b ^ 2 / s) * (s * t k) := by field_simp [hs.ne']
          _ = (b ^ 2 / s) * ((1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) *
                (b ^ 2 - s ^ 2 + s * t k)) := by rw [h1]
          _ = (b ^ 2 / s) * (1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) *
                (b ^ 2 - s ^ 2 + s * t k) := by ring
      rw [hphi_eq]
      have hquot : inner ℝ u v ≤ ‖v‖ ^ 2 / (b ^ 2 - s ^ 2 + s * t k) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
      have hsub : (1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) * ‖v‖ ^ 2 ≤
          ‖v‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ u v := by
        have hmul := mul_le_mul_of_nonneg_left hquot hd.le
        have hrew : (b ^ 2 - s ^ 2) * (‖v‖ ^ 2 / (b ^ 2 - s ^ 2 + s * t k)) =
            (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k) * ‖v‖ ^ 2 := by ring
        linarith
      have hfactor : (b ^ 2 / s) * ((1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) * ‖v‖ ^ 2) =
          (b ^ 2 / s) * (1 - (b ^ 2 - s ^ 2) / (b ^ 2 - s ^ 2 + s * t k)) * ‖v‖ ^ 2 := by ring
      rw [← hfactor]
      exact mul_le_mul_of_nonneg_left hsub (div_nonneg (sq_nonneg b) hs.le)
    | succ r ih =>
      intro hrk v u hv hTu
      let m : ℕ := k - (r + 1)
      have hm_lt : m < k := by omega
      have hm_succ : m + 1 = k - r := by omega
      change v ∈ E m at hv
      let : CompleteSpace (E (m + 1)) := hE_comp (m + 1)
      let z : H := (E (m + 1)).starProjection v
      let w : H := v - z
      let uz : H := (E (m + 1)).starProjection u
      let uw : H := u - uz
      have hz_mem : z ∈ E (m + 1) := ((E (m + 1)).orthogonalProjectionOnto v).property
      have hw_orth : w ∈ (E (m + 1))ᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hz_Em : z ∈ E m := hE_anti m (m + 1) (Nat.le_succ m) hm_lt hz_mem
      have hw_Em : w ∈ E m := (E m).sub_mem hv hz_Em
      have hTuz : T uz = z := by
        dsimp only [uz, z]
        rw [← hproj_comm (E (m + 1)) (hE_invT (m + 1) hm_lt) u, hTu]
      have hTuw : T uw = w := by
        dsimp only [uw, w]; rw [map_sub, hTu, hTuz]
      -- Additive splitting of both sides across w ⊥ z
      have hnorm_split : ‖v‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 := by
        have hsp := split_inner (E (m + 1)) v v
        simpa only [real_inner_self_eq_norm_sq, z, w] using hsp.symm
      have huv_split : inner ℝ u v = inner ℝ uw w + inner ℝ uz z := by
        have hsp := split_inner (E (m + 1)) u v
        simpa only [uz, uw, z, w] using hsp.symm
      have hcap_split : ∀ j ∈ Finset.range k,
          inner ℝ (hilbertCap A hA (t (j + 1)) v) v =
            inner ℝ (hilbertCap A hA (t (j + 1)) w) w +
            inner ℝ (hilbertCap A hA (t (j + 1)) z) z := by
        intro j hj
        have hcomm := hproj_comm_cap m hm_lt j (Finset.mem_range.mp hj) v
        have hsp := split_inner (E (m + 1)) (hilbertCap A hA (t (j + 1)) v) v
        rw [hcomm, ← map_sub] at hsp
        simpa only [z, w] using hsp.symm
      -- Inductive bound on z ∈ E (m + 1) = E (k - r)
      have hz_bound := ih (Nat.le_of_succ_le hrk) z uz (hm_succ ▸ hz_mem) hTuz
      -- Band bound on w ∈ W_m := E m ⊓ (E (m + 1))ᗮ
      let Wm : Submodule ℝ H := E m ⊓ (E (m + 1))ᗮ
      have hWm_closed : IsClosed (Wm : Set H) :=
        (hE_closed m).inter (E (m + 1)).isClosed_orthogonal
      let : CompleteSpace Wm := hWm_closed.completeSpace_coe
      have hWm_invT : ∀ x' ∈ Wm, T x' ∈ Wm := by
        intro x' hx'
        refine ⟨hE_invT m hm_lt.le x' hx'.1, ?_⟩
        intro y' hy'
        rw [real_inner_comm, show inner ℝ (T x') y' = inner ℝ x' (T y') from hT_sym x' y']
        exact (real_inner_comm _ _).trans (hx'.2 (T y') (hE_invT (m + 1) hm_lt y' hy'))
      have huw_mem : uw ∈ Wm := by
        have h1 : (E m).starProjection (T u) = T ((E m).starProjection u) :=
          hproj_comm (E m) (hE_invT m hm_lt.le) u
        let : CompleteSpace (E m) := hE_comp m
        rw [hTu, Submodule.starProjection_eq_self_iff.mpr hv] at h1
        have hu_Em : u ∈ E m := by
          have heq : (E m).starProjection u = u := hT_bij.1 (h1.symm.trans hTu.symm)
          rw [← heq]; exact ((E m).orthogonalProjectionOnto u).property
        have huz_Em : uz ∈ E m :=
          hE_anti m (m + 1) (Nat.le_succ m) hm_lt ((E (m + 1)).orthogonalProjectionOnto u).property
        exact ⟨(E m).sub_mem hu_Em huz_Em, Submodule.sub_starProjection_mem_orthogonal u⟩
      let pm : ℝ := b ^ 2 - s ^ 2 + s * t m
      let qm : ℝ := b ^ 2 - s ^ 2 + s * t (m + 1)
      have hpm : 0 < pm := profile_denom_pos hs hsb (ht_nn m hm_lt.le)
      have hqm : 0 < qm := profile_denom_pos hs hsb (ht_nn (m + 1) hm_lt)
      have hpm_le_qm : pm ≤ qm := by
        dsimp only [pm, qm]; linarith [mul_le_mul_of_nonneg_left (hstrict m hm_lt).le hs.le]
      have hchord := band_resolvent_chord_le T hT_sym Wm hWm_invT hpm hpm_le_qm
        (fun x' hx' => by
          change (b ^ 2 - s ^ 2 + s * t m) * ‖x'‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • x' + s • A x') x'
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          linarith [mul_le_mul_of_nonneg_left (hE_lowA m hm_lt.le x' hx'.1) hs.le])
        (fun x' hx' => by
          change inner ℝ ((b ^ 2 - s ^ 2) • x' + s • A x') x' ≤ (b ^ 2 - s ^ 2 + s * t (m + 1)) * ‖x'‖ ^ 2
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          linarith [mul_le_mul_of_nonneg_left (hE_highA (m + 1) (Nat.succ_pos m) hm_lt x' hx'.2) hs.le])
        huw_mem hTuw
      -- Evaluate LHS on w: caps j < m give t(j+1) ‖w‖², caps j ≥ m give ⟨A w, w⟩
      have hw_cap : ∀ j ∈ Finset.range k,
          inner ℝ (hilbertCap A hA (t (j + 1)) w) w =
            if j < m then t (j + 1) * ‖w‖ ^ 2 else inner ℝ (A w) w := by
        intro j hj
        have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        let : CompleteSpace (powerThresholdSpace A (t (j + 1))) :=
          powerThreshold_complete A hA (t (j + 1))
        split_ifs with hjm
        · have hwj : w ∈ powerThresholdSpace A (t (j + 1)) := by
            have hsub := hE_anti (j + 1) m hjm hm_lt.le
            simpa [E] using hsub hw_Em
          have hprojw : (powerThresholdSpace A (t (j + 1))).starProjection w = w :=
            Submodule.starProjection_eq_self_iff.mpr hwj
          change inner ℝ (A (w - (powerThresholdSpace A (t (j + 1))).starProjection w) +
              t (j + 1) • (powerThresholdSpace A (t (j + 1))).starProjection w) w = _
          rw [hprojw, sub_self, map_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
        · have hsub : powerThresholdSpace A (t (j + 1)) ≤ E (m + 1) := by
            have := hE_anti (m + 1) (j + 1) (by omega) hjk
            simpa [E] using this
          have hw_orth_j : w ∈ (powerThresholdSpace A (t (j + 1)))ᗮ :=
            Submodule.orthogonal_le hsub hw_orth
          have hprojw : (powerThresholdSpace A (t (j + 1))).starProjection w = 0 :=
            ((powerThresholdSpace A (t (j + 1))).starProjection_apply_eq_zero_iff).mpr hw_orth_j
          change inner ℝ (A (w - (powerThresholdSpace A (t (j + 1))).starProjection w) +
              t (j + 1) • (powerThresholdSpace A (t (j + 1))).starProjection w) w = _
          rw [hprojw, sub_zero, smul_zero, add_zero]
      have hw_lhs : ∑ j ∈ Finset.range k,
          capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) w) w =
          (profilePhi b s (t m) - capSecantSlope b s (t m) (t (m + 1)) * t m) * ‖w‖ ^ 2 +
            capSecantSlope b s (t m) (t (m + 1)) * inner ℝ (A w) w := by
        have hsplit_set : Finset.range k = Finset.range m ∪ Finset.Ico m k := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m k) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
        rw [hsplit_set, Finset.sum_union hdisj]
        have hpart1 : ∑ j ∈ Finset.range m,
            capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) w) w =
            (∑ j ∈ Finset.range m, capCombWeight b s k t j * t (j + 1)) * ‖w‖ ^ 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          rw [hw_cap j (Finset.mem_range.mpr (lt_trans hjm hm_lt))]
          simp only [hjm, ↓reduceIte]; ring
        have hpart2 : ∑ j ∈ Finset.Ico m k,
            capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) w) w =
            (∑ j ∈ Finset.Ico m k, capCombWeight b s k t j) * inner ℝ (A w) w := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hjm : ¬ j < m := not_lt.mpr (Finset.mem_Ico.mp hj).1
          rw [hw_cap j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)]
          simp only [hjm, ↓reduceIte]
        rw [hpart1, hpart2]
        have htail := capCombWeight_tail_sum b s k t m hm_lt.le
        simp only [hm_lt, ↓reduceIte] at htail
        have hnode := capCombWeight_node_value (k := k) (t := t') hs hsb
          (by rw [ht'_eq 0 (Nat.zero_le k), ht0]) ht'_nn m hm_lt.le
        have hcw_eq : ∀ j < k, capCombWeight b s k t j = capCombWeight b s k t' j := by
          intro j hj; unfold capCombWeight; split_ifs with hlt
          · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega), ht'_eq (j + 2) (by omega)]
          · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega)]
        have hcongr1 : ∑ j ∈ Finset.range m, capCombWeight b s k t j * t (j + 1) =
            ∑ j ∈ Finset.range m, capCombWeight b s k t' j * t' (j + 1) := by
          apply Finset.sum_congr rfl; intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          rw [hcw_eq j (lt_trans hjm hm_lt), ht'_eq (j + 1) (by omega)]
        have hcongr2 : ∑ j ∈ Finset.Ico m k, capCombWeight b s k t j =
            ∑ j ∈ Finset.Ico m k, capCombWeight b s k t' j :=
          Finset.sum_congr rfl (fun j hj => hcw_eq j (Finset.mem_Ico.mp hj).2)
        rw [ht'_eq m hm_lt.le, ← hcongr1, ← hcongr2, htail] at hnode
        rw [htail]
        linear_combination hnode * ‖w‖ ^ 2
      -- Algebraically convert hchord into hw_bound
      have hw_bound : ∑ j ∈ Finset.range k,
          capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) w) w ≤
          (b ^ 2 / s) * (‖w‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ uw w) := by
        rw [hw_lhs]
        have hTw_eq : inner ℝ (T w) w = (b ^ 2 - s ^ 2) * ‖w‖ ^ 2 + s * inner ℝ (A w) w := by
          change inner ℝ ((b ^ 2 - s ^ 2) • w + s • A w) w = _
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [hTw_eq] at hchord
        have hrew : (b ^ 2 / s) * (‖w‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ uw w) -
            ((profilePhi b s (t m) - capSecantSlope b s (t m) (t (m + 1)) * t m) * ‖w‖ ^ 2 +
              capSecantSlope b s (t m) (t (m + 1)) * inner ℝ (A w) w) =
            (b ^ 2 * (b ^ 2 - s ^ 2) / (s * pm * qm)) *
              ((pm + qm) * ‖w‖ ^ 2 - ((b ^ 2 - s ^ 2) * ‖w‖ ^ 2 + s * inner ℝ (A w) w) -
                pm * qm * inner ℝ uw w) := by
          unfold profilePhi capSecantSlope
          have hpm_eq : b ^ 2 - s ^ 2 + s * t m = pm := rfl
          have hqm_eq : b ^ 2 - s ^ 2 + s * t (m + 1) = qm := rfl
          rw [hpm_eq, hqm_eq]
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hs.ne' hpm.ne') hqm.ne')
          field_simp [hs.ne', hpm.ne', hqm.ne']
          dsimp only [pm, qm]; ring
        have hcoef_nn : 0 ≤ b ^ 2 * (b ^ 2 - s ^ 2) / (s * pm * qm) :=
          div_nonneg (mul_nonneg (sq_nonneg b) hd.le) (mul_nonneg (mul_nonneg hs.le hpm.le) hqm.le)
        have hdiff_nn := mul_nonneg hcoef_nn (sub_nonneg.mpr hchord)
        linarith
      -- Combine w and z bounds
      have htot_lhs : ∑ j ∈ Finset.range k,
          capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) v) v =
          (∑ j ∈ Finset.range k, capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) w) w) +
          (∑ j ∈ Finset.range k, capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) z) z) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j hj
        rw [hcap_split j hj, mul_add]
      rw [htot_lhs, hnorm_split, huv_split]
      linarith [hw_bound, hz_bound]
  have h0 := hind k le_rfl x y (by simp [E]) hTy
  exact h0

/-- Main Hilbert-space positive spectral exclusion theorem for combined spectral caps
(Proposition 4.2): given ANY strictly increasing positive thresholds `0 = t 0 < t 1 < ... < t k`
and ANY lower bounds `a j ≤ rayleighLower (hilbertCap A hA (t j)) B.ker` (`a 0 = 0`),
whenever `∑ q_j (φ_s(t_j) - φ_s(t_{j-1})) > s` with `0 < s < b`, the entire interval `(0, s]`
is excluded from `spectrum ℝ (block A B)`. Works without closed-range or exact-slope assumptions. -/
theorem combined_caps_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (hA : A.IsPositive) (x₀ : B.ker) (hx₀ : ‖x₀‖ = 1)
    {b s : ℝ} {k : ℕ} {t a : ℕ → ℝ}
    (hb : 0 < b) (hs : 0 < s) (hsb : s < b)
    (ht0 : t 0 = 0) (ha0 : a 0 = 0)
    (hstrict : ∀ j < k, t j < t (j + 1))
    (ha_le : ∀ j < k, a (j + 1) ≤ rayleighLower (hilbertCap A hA (t (j + 1))) B.ker)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (htest : s < ∑ j ∈ Finset.range k,
      capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) :
    ∀ s' ∈ Ioc 0 s, s' ∉ spectrum ℝ (block A B) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have ht_nn_le : ∀ j ≤ k, 0 ≤ t j := by
    intro j hj
    induction j with
    | zero => rw [ht0]
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstrict j (Nat.lt_of_succ_le hj)).le
  let t' : ℕ → ℝ := fun j => if j ≤ k then t j else t k + ((j - k : ℕ) : ℝ)
  have ht'_eq : ∀ j ≤ k, t' j = t j := fun j hj => by simp [t', hj]
  have ht'_nn : ∀ j, 0 ≤ t' j := fun j => by
    dsimp only [t']; split_ifs with hj
    · exact ht_nn_le j hj
    · have := ht_nn_le k le_rfl; positivity
  have ht'_strict : ∀ j < k, t' j < t' (j + 1) := fun j hj => by
    rw [ht'_eq j hj.le, ht'_eq (j + 1) hj]; exact hstrict j hj
  have hcw_pos : ∀ j < k, 0 < capCombWeight b s k t j := by
    intro j hj
    have heq : capCombWeight b s k t j = capCombWeight b s k t' j := by
      unfold capCombWeight; split_ifs with hlt
      · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega), ht'_eq (j + 2) (by omega)]
      · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega)]
    rw [heq]
    exact capCombWeight_pos hs hsb ht'_nn ht'_strict hj
  have hsum_eq : ∑ j ∈ Finset.range k, capCombWeight b s k t j * a (j + 1) =
      ∑ j ∈ Finset.range k,
        capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) := by
    have h1 := combined_cap_sum_by_parts (k := k) (t := t') (a := a) hs hsb ht'_nn ht'_strict ha0
    have hL : ∑ j ∈ Finset.range k, capCombWeight b s k t j * a (j + 1) =
        ∑ j ∈ Finset.range k, capCombWeight b s k t' j * a (j + 1) := by
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      congr 1; unfold capCombWeight; split_ifs with hlt
      · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega), ht'_eq (j + 2) (by omega)]
      · rw [ht'_eq j (by omega), ht'_eq (j + 1) (by omega)]
    have hR : ∑ j ∈ Finset.range k,
        capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j)) =
        ∑ j ∈ Finset.range k,
          capDataSlope t' a j * (profilePhi b s (t' (j + 1)) - profilePhi b s (t' j)) := by
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      unfold capDataSlope
      rw [ht'_eq j hj'.le, ht'_eq (j + 1) hj']
    rw [hL, hR, h1]
  let Ival : ℝ := ∑ j ∈ Finset.range k, capCombWeight b s k t j * a (j + 1)
  have hη : 0 < Ival - s := by dsimp only [Ival]; linarith
  let θ : ℝ := max (1 - s * (Ival - s) / (b ^ 2 - s ^ 2)) 0
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have hθ_lt : θ < 1 :=
    max_lt (by have : 0 < s * (Ival - s) / (b ^ 2 - s ^ 2) := div_pos (mul_pos hs hη) hd; linarith)
      zero_lt_one
  let T : H →L[ℝ] H := (b ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ H + s • A
  have hT_coerc : ∀ v : H, (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
    intro v
    change (b ^ 2 - s ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • v + s • A v) v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg hs.le (hA.inner_nonneg_left v)]
  have hT_bij : Function.Bijective T := coercive_bijective T hd hT_coerc
  have hT_sym : ∀ u v : H, inner ℝ (T u) v = inner ℝ u (T v) := by
    intro u v
    change inner ℝ ((b ^ 2 - s ^ 2) • u + s • A u) v =
      inner ℝ u ((b ^ 2 - s ^ 2) • v + s • A v)
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      show inner ℝ (A u) v = inner ℝ u (A v) from hA.isSymmetric u v]
  have hQ_bound : ∀ x ∈ B.ker, ∀ y : H, T y = x → b ^ 2 * inner ℝ y x ≤ θ * ‖x‖ ^ 2 := by
    intro x hx y hy
    have hres := hilbert_combined_cap_resolvent_bound A hA hs hsb ht0 hstrict x y hy
    have hlow : Ival * ‖x‖ ^ 2 ≤
        ∑ j ∈ Finset.range k, capCombWeight b s k t j * inner ℝ (hilbertCap A hA (t (j + 1)) x) x := by
      dsimp only [Ival]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      have hcap_x : a (j + 1) * ‖x‖ ^ 2 ≤ inner ℝ (hilbertCap A hA (t (j + 1)) x) x := by
        have h1 := mul_le_mul_of_nonneg_right (ha_le j hj') (sq_nonneg ‖x‖)
        have h2 := rayleigh_lower_bound (hilbertCap A hA (t (j + 1))) B.ker x₀ hx₀ ⟨x, hx⟩
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hcap_x (hcw_pos j hj').le
      linarith
    have hchain : Ival * ‖x‖ ^ 2 ≤ (b ^ 2 / s) * (‖x‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ y x) :=
      hlow.trans hres
    have hmul_s := mul_le_mul_of_nonneg_left hchain hs.le
    have hsimp : s * ((b ^ 2 / s) * (‖x‖ ^ 2 - (b ^ 2 - s ^ 2) * inner ℝ y x)) =
        b ^ 2 * ‖x‖ ^ 2 - (b ^ 2 - s ^ 2) * (b ^ 2 * inner ℝ y x) := by
      field_simp [hs.ne']
    rw [hsimp] at hmul_s
    have hrearr : (b ^ 2 - s ^ 2) * (b ^ 2 * inner ℝ y x) ≤
        ((b ^ 2 - s ^ 2) - s * (Ival - s)) * ‖x‖ ^ 2 := by nlinarith
    have hdiv : b ^ 2 * inner ℝ y x ≤ (1 - s * (Ival - s) / (b ^ 2 - s ^ 2)) * ‖x‖ ^ 2 := by
      have h1 := (le_div_iff₀ hd).mpr (by linarith : b ^ 2 * inner ℝ y x * (b ^ 2 - s ^ 2) ≤
        ((b ^ 2 - s ^ 2) - s * (Ival - s)) * ‖x‖ ^ 2)
      have h2 : ((b ^ 2 - s ^ 2) - s * (Ival - s)) * ‖x‖ ^ 2 / (b ^ 2 - s ^ 2) =
          (1 - s * (Ival - s) / (b ^ 2 - s ^ 2)) * ‖x‖ ^ 2 := by
        field_simp [hd.ne']
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖x‖))
  -- Exact same pencil coercivity step as profile_integral_exclusion
  have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  let Q : H →L[ℝ] H := B.ker.starProjection
  have hpencil_s : ∃ ε > 0, ∀ v : H, ε * ‖v‖ ^ 2 ≤ inner ℝ (pencilMap A B s v) v := by
    let ε : ℝ := (1 - θ) * (b ^ 2 - s ^ 2)
    have hε : 0 < ε := mul_pos (sub_pos.mpr hθ_lt) hd
    refine ⟨ε, hε, fun v => ?_⟩
    obtain ⟨y, hy⟩ := hT_bij.2 (Q v)
    have hQ_inner : inner ℝ (Q v) v = ‖Q v‖ ^ 2 := by
      have h1 := B.ker.starProjection_inner_eq_zero v (Q v) (B.ker.orthogonalProjectionOnto v).property
      rw [inner_sub_left] at h1
      change inner ℝ v (Q v) - inner ℝ (Q v) (Q v) = 0 at h1
      rw [real_inner_comm (Q v) v, real_inner_self_eq_norm_sq] at h1
      linarith
    have hTvy : inner ℝ (T v) y = ‖Q v‖ ^ 2 := by
      rw [hT_sym v y, hy, real_inner_comm, hQ_inner]
    have hTv_ge : b ^ 2 * ‖Q v‖ ^ 2 ≤ θ * inner ℝ (T v) v := by
      have hTnn : 0 ≤ inner ℝ (T v) v := le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc v)
      have hcs : (inner ℝ (T v) y) ^ 2 ≤ inner ℝ (T v) v * inner ℝ (T y) y := by
        by_cases hy0 : inner ℝ (T y) y = 0
        · have hny : ‖y‖ ^ 2 = 0 := by have hc := hT_coerc y; rw [hy0] at hc; nlinarith [sq_nonneg ‖y‖]
          have hTy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hny)
          simp [hTy0]
        · have hTypos : 0 < inner ℝ (T y) y :=
            lt_of_le_of_ne (le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc y)) (Ne.symm hy0)
          let c : ℝ := inner ℝ (T v) y / inner ℝ (T y) y
          have hnon : 0 ≤ inner ℝ (T (v - c • y)) (v - c • y) :=
            le_trans (mul_nonneg hd.le (sq_nonneg _)) (hT_coerc _)
          have hexp : inner ℝ (T (v - c • y)) (v - c • y) =
              inner ℝ (T v) v - 2 * c * inner ℝ (T v) y + c ^ 2 * inner ℝ (T y) y := by
            rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
              real_inner_smul_right, hT_sym y v, real_inner_comm y (T v)]
            ring
          rw [hexp] at hnon
          have hsimp : -2 * c * inner ℝ (T v) y + c ^ 2 * inner ℝ (T y) y =
              -((inner ℝ (T v) y) ^ 2 / inner ℝ (T y) y) := by
            dsimp only [c]; field_simp [hTypos.ne']; ring
          have hdiv : (inner ℝ (T v) y) ^ 2 / inner ℝ (T y) y ≤ inner ℝ (T v) v := by linarith
          exact (div_le_iff₀ hTypos).mp hdiv
      have hby : b ^ 2 * inner ℝ (T y) y ≤ θ * ‖Q v‖ ^ 2 := by
        rw [hy, real_inner_comm]
        exact hQ_bound (Q v) (B.ker.orthogonalProjectionOnto v).property y hy
      rw [hTvy] at hcs
      by_cases hQv0 : ‖Q v‖ = 0
      · rw [hQv0]; simp; exact mul_nonneg hθ_nn hTnn
      · have hQv2 : 0 < ‖Q v‖ ^ 2 :=
          sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQv0))
        have h1 : b ^ 2 * (‖Q v‖ ^ 2) ^ 2 ≤ inner ℝ (T v) v * (b ^ 2 * inner ℝ (T y) y) := by
          nlinarith [sq_nonneg b]
        have h2 : inner ℝ (T v) v * (b ^ 2 * inner ℝ (T y) y) ≤
            inner ℝ (T v) v * (θ * ‖Q v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hby hTnn
        nlinarith
    have hP_ge : b ^ 2 * (‖v‖ ^ 2 - ‖Q v‖ ^ 2) ≤ inner ℝ (B.adjoint (B v)) v := by
      let z : H := v - Q v
      have hz_orth : z ∈ B.kerᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hBz : B z = B v := by
        dsimp only [z]
        have hBQ : B (Q v) = 0 := (B.ker.orthogonalProjectionOnto v).property
        rw [map_sub, hBQ, sub_zero]
      have hBnorm : b ^ 2 * ‖z‖ ^ 2 ≤ ‖B v‖ ^ 2 := by
        rw [← hBz]
        have h1 := hB z hz_orth
        nlinarith [norm_nonneg (B z), mul_nonneg hb.le (norm_nonneg z)]
      have hpyth : ‖z‖ ^ 2 = ‖v‖ ^ 2 - ‖Q v‖ ^ 2 := by
        have h0 : inner ℝ (Q v) z = 0 := hz_orth (Q v) (B.ker.orthogonalProjectionOnto v).property
        have h0' : inner ℝ z (Q v) = 0 := by rw [real_inner_comm]; exact h0
        have hsplit : v = z + Q v := by dsimp only [z]; abel
        have hnormv : ‖v‖ ^ 2 = ‖z‖ ^ 2 + ‖Q v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (x := v)]
          conv_lhs => rw [hsplit]
          rw [inner_add_left, inner_add_right, inner_add_right, h0, h0',
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          ring
        linarith
      rw [B.adjoint_inner_left, real_inner_self_eq_norm_sq, ← hpyth]
      exact hBnorm
    have hpen_eq : inner ℝ (pencilMap A B s v) v =
        inner ℝ (T v) v - b ^ 2 * ‖v‖ ^ 2 + inner ℝ (B.adjoint (B v)) v := by
      change inner ℝ (s • A v + B.adjoint (B v) - s ^ 2 • v) v =
        inner ℝ ((b ^ 2 - s ^ 2) • v + s • A v) v - b ^ 2 * ‖v‖ ^ 2 + inner ℝ (B.adjoint (B v)) v
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hpen_ge : (1 - θ) * inner ℝ (T v) v ≤ inner ℝ (pencilMap A B s v) v := by linarith
    have h1 : ε * ‖v‖ ^ 2 ≤ (1 - θ) * inner ℝ (T v) v := by
      dsimp only [ε]
      have := mul_le_mul_of_nonneg_left (hT_coerc v) (sub_nonneg.mpr hθ_lt.le)
      linarith
    linarith
  obtain ⟨ε, hε, hpen⟩ := hpencil_s
  intro s' ⟨hs'pos, hs'le⟩
  apply (spectrum_iff_pencil A B hs'pos.ne').mpr
  refine coercive_bijective (pencilMap A B s') (div_pos (mul_pos hs'pos hε) hs) (fun v => ?_)
  have hmon : (s' / s) * inner ℝ (pencilMap A B s v) v ≤ inner ℝ (pencilMap A B s' v) v := by
    have hAv : 0 ≤ inner ℝ (A v) v := hA.2 v
    have hBv : 0 ≤ inner ℝ (B.adjoint (B v)) v := by
      rw [B.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have hp1 : inner ℝ (pencilMap A B s v) v =
        s * inner ℝ (A v) v + inner ℝ (B.adjoint (B v)) v - s ^ 2 * ‖v‖ ^ 2 := by
      change inner ℝ (s • A v + B.adjoint (B v) - s ^ 2 • v) v = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hp2 : inner ℝ (pencilMap A B s' v) v =
        s' * inner ℝ (A v) v + inner ℝ (B.adjoint (B v)) v - s' ^ 2 * ‖v‖ ^ 2 := by
      change inner ℝ (s' • A v + B.adjoint (B v) - s' ^ 2 • v) v = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hp1, hp2]
    have h1 : s' / s * (s * inner ℝ (A v) v) = s' * inner ℝ (A v) v := by field_simp [hs.ne']
    have h2 : s' / s * inner ℝ (B.adjoint (B v)) v ≤ inner ℝ (B.adjoint (B v)) v := by
      have hratio : s' / s ≤ 1 := (div_le_one hs).mpr hs'le
      nlinarith
    have h3 : s' ^ 2 * ‖v‖ ^ 2 ≤ s' / s * (s ^ 2 * ‖v‖ ^ 2) := by
      have hsimp : s' / s * (s ^ 2 * ‖v‖ ^ 2) = s' * s * ‖v‖ ^ 2 := by field_simp [hs.ne']
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖v‖)
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hpen v) (div_nonneg hs'pos.le hs.le)
  have h3 : s' * ε / s * ‖v‖ ^ 2 = s' / s * (ε * ‖v‖ ^ 2) := by ring
  linarith

/-- For exact cap coercivities `a j = rayleighLower (hilbertCap A hA (t j)) N` (`a 0 = 0`),
concavity and 1-Lipschitz monotonicity of `t ↦ α_t` force `1 ≥ q_0 ≥ q_1 ≥ ... ≥ q_{k-1} ≥ 0`. -/
theorem exact_cap_slopes_admissible (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (x₀ : N) (hx₀ : ‖x₀‖ = 1)
    {k : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0) (hstrict : ∀ j < k, t j < t (j + 1)) :
    let a : ℕ → ℝ := fun j => if j = 0 then 0 else rayleighLower (hilbertCap A hA (t j)) N
    (∀ j < k, 0 ≤ capDataSlope t a j) ∧
    (∀ j, j + 1 < k → capDataSlope t a (j + 1) ≤ capDataSlope t a j) ∧
    (1 ≤ k → capDataSlope t a 0 ≤ 1) := by
  intro a
  let F := hilbertCuts A hA
  have ht_pos : ∀ j, 1 ≤ j → j ≤ k → 0 < t j := by
    intro j hj1 hjk
    have hrec : ∀ m, 1 ≤ m → m ≤ k → 0 < t m := by
      intro m; induction m with
      | zero => omega
      | succ m ih =>
        intro _ hmk
        cases m with
        | zero => rw [← ht0]; exact hstrict 0 hmk
        | succ m' => exact (ih (Nat.succ_pos m') (Nat.le_of_succ_le hmk)).trans (hstrict (m' + 1) hmk)
    exact hrec j hj1 hjk
  have ha_nn : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ a j := by
    intro j hj1 hjk
    simp only [a, Nat.ne_of_gt hj1, ↓reduceIte]
    apply (rayleigh_lower_glb (F.cap (t j)) N x₀ hx₀).2
    rintro _ ⟨x, _, rfl⟩
    exact (F.bounds hA (ht_pos j hj1 hjk)).1.2 (x : H)
  have ha_mono : ∀ j < k, a j ≤ a (j + 1) := by
    intro j hj
    cases j with
    | zero =>
      simp only [a, ↓reduceIte]
      exact ha_nn 1 le_rfl (Nat.succ_le_of_lt hj)
    | succ j =>
      simp only [a, Nat.succ_ne_zero, ↓reduceIte]
      apply (rayleigh_lower_glb (F.cap (t (j + 2))) N x₀ hx₀).2
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (rayleigh_lower_glb (F.cap (t (j + 1))) N x₀ hx₀).1 ⟨x, hx, rfl⟩
      have h2 := (F.form_difference hA (ht_pos (j + 1) (Nat.succ_pos j) (Nat.le_of_lt hj))
        (ht_pos (j + 2) (Nat.succ_pos _) hj) (hstrict (j + 1) hj).le (x : H)).1
      linarith
  have hconc := F.profile_concave hA (convex_Ioi (0 : ℝ)) N x₀ hx₀
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold capDataSlope
    exact div_nonneg (sub_nonneg.mpr (ha_mono j hj)) (sub_pos.mpr (hstrict j hj)).le
  · intro j hj
    have hlt0 : t j < t (j + 1) := hstrict j (Nat.lt_of_succ_lt hj)
    have hlt1 : t (j + 1) < t (j + 2) := hstrict (j + 1) hj
    have hlt02 : t j < t (j + 2) := lt_trans hlt0 hlt1
    have hden0 : 0 < t (j + 1) - t j := sub_pos.mpr hlt0
    have hden1 : 0 < t (j + 2) - t (j + 1) := sub_pos.mpr hlt1
    have hden02 : 0 < t (j + 2) - t j := sub_pos.mpr hlt02
    cases j with
    | zero =>
      -- Compare (a 2 - a 1)/(t 2 - t 1) ≤ a 1 / t 1 via secant to 0 using a(t) ≤ t and concavity on (0, ∞)
      -- For every unit x ∈ N: (A_{t_1} x, x) ≥ (t_1 / t_2) (A_{t_2} x, x) because min(λ, t_1) ≥ (t_1/t_2) min(λ, t_2)
      -- Even cleaner: take ε ∈ (0, t 1) and pass to limit via 1-Lipschitz continuity a(ε) ≤ ε!
      have ht1 : 0 < t 1 := ht_pos 1 le_rfl (Nat.le_of_lt hj)
      have ht2 : 0 < t 2 := ht_pos 2 (by omega) hj
      unfold capDataSlope
      rw [ht0, sub_zero, div_le_div_iff₀ hden1 ht1]
      simp only [zero_add, a, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, sub_zero]
      -- Prove t 1 * a 2 ≤ t 2 * a 1 directly from concavity at ε → 0
      suffices h : t 1 * rayleighLower (F.cap (t 2)) N ≤ t 2 * rayleighLower (F.cap (t 1)) N by
        linarith
      by_contra hlt
      push Not at hlt
      set δ : ℝ := (t 1 * rayleighLower (F.cap (t 2)) N - t 2 * rayleighLower (F.cap (t 1)) N) /
        (2 * t 2)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
      set ε : ℝ := min (t 1 / 2) δ
      have hε_pos : 0 < ε := lt_min (half_pos ht1) hδ
      have hε_lt1 : ε < t 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_leδ : ε ≤ δ := min_le_right _ _
      have hαε_nn : 0 ≤ rayleighLower (F.cap ε) N := by
        apply (rayleigh_lower_glb (F.cap ε) N x₀ hx₀).2
        rintro _ ⟨v, _, rfl⟩
        exact (F.bounds hA hε_pos).1.inner_nonneg_left (v : H)
      set lam : ℝ := (t 2 - t 1) / (t 2 - ε)
      set mu : ℝ := (t 1 - ε) / (t 2 - ε)
      have hden_e : 0 < t 2 - ε := by linarith
      have hlam_nn : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hlt1.le) hden_e.le
      have hmu_nn : 0 ≤ mu := div_nonneg (sub_nonneg.mpr hε_lt1.le) hden_e.le
      have hsum : lam + mu = 1 := by dsimp only [lam, mu]; field_simp [hden_e.ne']; ring
      have hcomb : lam * ε + mu * t 2 = t 1 := by
        dsimp only [lam, mu]; field_simp [hden_e.ne']; ring
      have hc : lam * rayleighLower (F.cap ε) N + mu * rayleighLower (F.cap (t 2)) N ≤
          rayleighLower (F.cap (lam * ε + mu * t 2)) N :=
        hconc.2 hε_pos ht2 hlam_nn hmu_nn hsum
      rw [hcomb] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hden_e.le
      have h1 : (t 2 - ε) * (lam * rayleighLower (F.cap ε) N + mu * rayleighLower (F.cap (t 2)) N) =
          (t 2 - t 1) * rayleighLower (F.cap ε) N + (t 1 - ε) * rayleighLower (F.cap (t 2)) N := by
        dsimp only [lam, mu]; field_simp [hden_e.ne']
      rw [h1] at hmul
      have hα2_le : rayleighLower (F.cap (t 2)) N ≤ t 2 := by
        have h2 := ((F.bounds hA ht2).2 (x₀ : H)).2
        rw [show ‖(x₀ : H)‖ = 1 from hx₀, one_pow, mul_one] at h2
        exact ((rayleigh_lower_glb (F.cap (t 2)) N x₀ hx₀).1 ⟨x₀, hx₀, rfl⟩).trans h2
      have hα1_nn : 0 ≤ rayleighLower (F.cap (t 1)) N := by
        have := ha_nn 1 le_rfl (Nat.le_of_lt hj)
        simpa [a] using this
      have hpos1 : 0 ≤ (t 2 - t 1) * rayleighLower (F.cap ε) N := mul_nonneg hden1.le hαε_nn
      have hpos2 : 0 ≤ ε * rayleighLower (F.cap (t 1)) N := mul_nonneg hε_pos.le hα1_nn
      have hup1 : ε * rayleighLower (F.cap (t 2)) N ≤ ε * t 2 :=
        mul_le_mul_of_nonneg_left hα2_le hε_pos.le
      have hup2 : ε * t 2 ≤ δ * t 2 := mul_le_mul_of_nonneg_right hε_leδ ht2.le
      have hδ_val : δ * t 2 =
          (t 1 * rayleighLower (F.cap (t 2)) N - t 2 * rayleighLower (F.cap (t 1)) N) / 2 := by
        dsimp only [δ]; field_simp [ht2.ne']
      linarith
    | succ j =>
      have htj : 0 < t (j + 1) := ht_pos (j + 1) (Nat.succ_pos j) (by omega)
      have htj2 : 0 < t (j + 3) := ht_pos (j + 3) (Nat.succ_pos _) hj
      let lam : ℝ := (t (j + 3) - t (j + 2)) / (t (j + 3) - t (j + 1))
      let mu : ℝ := (t (j + 2) - t (j + 1)) / (t (j + 3) - t (j + 1))
      have hlam_nn : 0 ≤ lam := div_nonneg hden1.le hden02.le
      have hmu_nn : 0 ≤ mu := div_nonneg hden0.le hden02.le
      have hsum : lam + mu = 1 := by dsimp only [lam, mu]; field_simp [hden02.ne']; ring
      have hcomb : lam * t (j + 1) + mu * t (j + 3) = t (j + 2) := by
        dsimp only [lam, mu]; field_simp [hden02.ne']; ring
      have hc := hconc.2 htj htj2 hlam_nn hmu_nn hsum
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      unfold capDataSlope
      simp only [a, Nat.succ_ne_zero, ↓reduceIte]
      rw [div_le_div_iff₀ hden1 hden0]
      have hmul := mul_le_mul_of_nonneg_left hc hden02.le
      have hrew : (t (j + 3) - t (j + 1)) *
          (lam * rayleighLower (F.cap (t (j + 1))) N + mu * rayleighLower (F.cap (t (j + 3))) N) =
          (t (j + 3) - t (j + 2)) * rayleighLower (F.cap (t (j + 1))) N +
          (t (j + 2) - t (j + 1)) * rayleighLower (F.cap (t (j + 3))) N := by
        dsimp only [lam, mu]; field_simp [hden02.ne']
      rw [hrew] at hmul
      linarith
  · intro hk
    unfold capDataSlope
    have ht1 : 0 < t 1 := ht_pos 1 le_rfl hk
    rw [ht0, sub_zero, div_le_one ht1]
    simp only [a, ↓reduceIte, sub_zero]
    have h1 := ((F.bounds hA ht1).2 (x₀ : H)).2
    rw [show ‖(x₀ : H)‖ = 1 from hx₀, one_pow, mul_one] at h1
    exact ((rayleigh_lower_glb (F.cap (t 1)) N x₀ hx₀).1 ⟨x₀, hx₀, rfl⟩).trans h1

end CombinedCapHilbert

section CombinedCapSharpness

/-- Canonical angular sequence `κ_q(0) = 1`, `κ_q(j) = √(q_{j-1})` (`1 ≤ j ≤ k`), `0` beyond `k`,
identifying the combined-cap test with `multiEnvelope` and `multiEdge`. -/
noncomputable def capKappa (k : ℕ) (t a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j ≤ k then Real.sqrt (capDataSlope t a (j - 1))
  else 0

/-- Sharpness of the combined spectral-cap bound (Proposition 4.2): for ANY `0 = t 0 < t 1 < ... < t k`
and ANY concave-admissible cap data `a 0 = 0`, `1 ≥ q_0 ≥ q_1 ≥ ... ≥ q_{k-1} ≥ 0` with `0 < a k`,
the `(k + 1)`-primal / `k`-multiplier diagonal matrix `(multiLevels k t, multiDirection k κ_q)`
realizes EVERY cap coercivity `∑ w_i min(t_i, t_m) = a m` (`1 ≤ m ≤ k`) AND attains the combined-cap
endpoint `multiEdge b k t κ_q` as its exact least positive eigenvalue, which dominates every
individual sampled cap cubic `root b (t m) (a m)`. -/
theorem combined_caps_attained {b : ℝ} {k : ℕ} {t a : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht0 : t 0 = 0) (ha0 : a 0 = 0)
    (hstrict : ∀ j < k, t j < t (j + 1))
    (hq_nn : ∀ j < k, 0 ≤ capDataSlope t a j)
    (hq_anti : ∀ j, j + 1 < k → capDataSlope t a (j + 1) ≤ capDataSlope t a j)
    (hq0_le1 : capDataSlope t a 0 ≤ 1)
    (hak_pos : 0 < a k) :
    let tExt : ℕ → ℝ := fun j => if j ≤ k then t j else t k + ((j - k : ℕ) : ℝ)
    let κ := capKappa k t a
    (dot (multiDirection k κ) (multiDirection k κ) = 1) ∧
    (∀ m ≤ k, ∑ i : Fin (k + 1), multiDirection k κ i ^ 2 * min (tExt i.1) (tExt m) = a m) ∧
    IsLeast {s : ℝ | 0 < s ∧ planeEigen (multiLevels k tExt) (multiDirection k κ) b s}
      (multiEdge b k tExt κ) ∧
    (∀ m, 1 ≤ m → m ≤ k → 0 < a m → root b (t m) (a m) ≤ multiEdge b k tExt κ) := by
  intro tExt κ
  have ht_mono_le : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
    intro i j hij hjk
    induction j with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjk)).trans
          (hstrict j (Nat.lt_of_succ_le hjk)).le
  have htExt_eq : ∀ j ≤ k, tExt j = t j := fun j hj => by simp [tExt, hj]
  have htExt0 : tExt 0 = 0 := by rw [htExt_eq 0 (Nat.zero_le k), ht0]
  have htExt_mono : Monotone tExt := by
    intro i j hij
    dsimp only [tExt]
    split_ifs with hi hj
    · exact ht_mono_le i j hij hj
    · have h1 : t i ≤ t k := ht_mono_le i k hi le_rfl
      have h2 : (0 : ℝ) ≤ ((j - k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · omega
    · have : i - k ≤ j - k := Nat.sub_le_sub_right hij k
      have hcast : ((i - k : ℕ) : ℝ) ≤ ((j - k : ℕ) : ℝ) := Nat.cast_le.mpr this
      linarith
  have htExt1 : 0 < tExt 1 := by
    rw [htExt_eq 1 hk, ← ht0]; exact hstrict 0 hk
  have hκ0 : κ 0 = 1 := by simp [κ, capKappa]
  have hκend : κ (k + 1) = 0 := by
    dsimp only [κ, capKappa]
    have h2 : ¬ k + 1 ≤ k := by omega
    simp [h2]
  have hκ_nn : ∀ i, 0 ≤ κ i := fun i => by
    dsimp only [κ, capKappa]; split_ifs <;> positivity
  have hq_anti_le : ∀ i j, i ≤ j → j < k → capDataSlope t a j ≤ capDataSlope t a i := by
    intro i j hij hjk
    induction j with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hq_anti j hjk).trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hjk))
  have hκ_anti : Antitone κ := by
    intro i j hij
    dsimp only [κ, capKappa]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      split_ifs with hj0 hjk
      · exact le_rfl
      · have hqle1 : capDataSlope t a (j - 1) ≤ 1 :=
          (hq_anti_le 0 (j - 1) (Nat.zero_le _) (by omega)).trans hq0_le1
        calc Real.sqrt (capDataSlope t a (j - 1)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hqle1
          _ = 1 := Real.sqrt_one
      · exact zero_le_one
    · have hj0 : j ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      by_cases hjk : j ≤ k
      · have hik : i ≤ k := hij.trans hjk
        simp only [hik, hjk, ↓reduceIte]
        exact Real.sqrt_le_sqrt (hq_anti_le (i - 1) (j - 1) (Nat.sub_le_sub_right hij 1) (by omega))
      · simp only [hjk, ↓reduceIte]; split_ifs <;> positivity
  have hκ_sq : ∀ j, 1 ≤ j → j ≤ k → κ j ^ 2 = capDataSlope t a (j - 1) := by
    intro j hj1 hjk
    dsimp only [κ, capKappa]
    simp only [Nat.ne_of_gt hj1, hjk, ↓reduceIte]
    exact Real.sq_sqrt (hq_nn (j - 1) (by omega))
  have hq0_pos : 0 < capDataSlope t a 0 := by
    by_contra hle
    push Not at hle
    have hq0_zero : capDataSlope t a 0 = 0 := le_antisymm hle (hq_nn 0 hk)
    have hall : ∀ j < k, capDataSlope t a j = 0 := fun j hj =>
      le_antisymm ((hq_anti_le 0 j (Nat.zero_le j) hj).trans hq0_zero.le) (hq_nn j hj)
    have ha_zero : ∀ m ≤ k, a m = 0 := by
      intro m
      induction m with
      | zero => intro _; exact ha0
      | succ m ih =>
        intro hm
        have hq := hall m (Nat.lt_of_succ_le hm)
        unfold capDataSlope at hq
        have hne : t (m + 1) - t m ≠ 0 := (sub_pos.mpr (hstrict m (Nat.lt_of_succ_le hm))).ne'
        have hsub0 : a (m + 1) - a m = 0 := (div_eq_zero_iff.mp hq).resolve_right hne
        linarith [ih (Nat.le_of_succ_le hm)]
    linarith [ha_zero k le_rfl]
  have hk1_pos : 0 < κ 1 := by
    dsimp only [κ, capKappa]
    simp only [Nat.one_ne_zero, hk, ↓reduceIte, Nat.sub_self]
    exact Real.sqrt_pos.mpr hq0_pos
  have hfacts := multiDirection_facts k hκ0 hκend hκ_anti hκ_nn
  have hatt := multi_threshold_attained hb hk htExt_mono htExt0 htExt1 hκ0 hκend hκ_anti hκ_nn hk1_pos
  -- Exact capped-energy identity ∑ w_i min(t_i, t_m) = a m
  have hcap_exact : ∀ m ≤ k,
      ∑ i : Fin (k + 1), multiDirection k κ i ^ 2 * min (tExt i.1) (tExt m) = a m := by
    intro m hm
    have hsq : ∀ i : Fin (k + 1), multiDirection k κ i ^ 2 = multiWeight κ i.1 := fun i =>
      Real.sq_sqrt (multiWeight_nonneg hκ_anti hκ_nn i.1)
    simp_rw [hsq]
    rw [Fin.sum_univ_eq_sum_range (fun i => multiWeight κ i * min (tExt i) (tExt m)) (k + 1)]
    -- Induction on m ≤ k
    induction m with
    | zero =>
      rw [htExt0, ha0]
      apply Finset.sum_eq_zero; intro i _
      have hi_nn : 0 ≤ tExt i := by rw [← htExt0]; exact htExt_mono (Nat.zero_le i)
      rw [min_eq_right hi_nn, mul_zero]
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hdiff_sum :
          (∑ i ∈ Finset.range (k + 1), multiWeight κ i * min (tExt i) (tExt (m + 1))) -
          (∑ i ∈ Finset.range (k + 1), multiWeight κ i * min (tExt i) (tExt m)) =
          (∑ i ∈ Finset.Ico (m + 1) (k + 1), multiWeight κ i) * (tExt (m + 1) - tExt m) := by
        rw [← Finset.sum_sub_distrib]
        have hsplit : Finset.range (k + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (k + 1) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (k + 1)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hlow0 : ∑ i ∈ Finset.range (m + 1),
            (multiWeight κ i * min (tExt i) (tExt (m + 1)) -
              multiWeight κ i * min (tExt i) (tExt m)) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [min_eq_left (htExt_mono (him.trans (Nat.le_succ m))),
            min_eq_left (htExt_mono him), sub_self]
        rw [hlow0, zero_add, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i hi
        have hmi : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [min_eq_right (htExt_mono hmi), min_eq_right (htExt_mono ((Nat.le_succ m).trans hmi))]
        ring
      have htail := multiWeight_tail_sum k (m + 1) (by omega) hκend
      rw [htail, hκ_sq (m + 1) (Nat.succ_pos m) hm, Nat.add_sub_cancel,
        htExt_eq (m + 1) hm, htExt_eq m hm_lt.le] at hdiff_sum
      have hqmul : capDataSlope t a m * (t (m + 1) - t m) = a (m + 1) - a m := by
        unfold capDataSlope
        have hne : t (m + 1) - t m ≠ 0 := (sub_pos.mpr (hstrict m hm_lt)).ne'
        field_simp [hne]
      rw [hqmul, ← htExt_eq (m + 1) hm, ← htExt_eq m hm_lt.le] at hdiff_sum
      linarith [ih hm_lt.le]
  -- Dominance over every sampled cap cubic root b (t m) (a m)
  have hdom : ∀ m, 1 ≤ m → m ≤ k → 0 < a m → root b (t m) (a m) ≤ multiEdge b k tExt κ := by
    intro m hm1 hmk ham
    have htm : 0 < t m := by
      rw [← htExt_eq m hmk]; exact htExt1.trans_le (htExt_mono hm1)
    have hle_tm : a m ≤ t m := by
      have hcap := hcap_exact m hmk
      rw [← hcap, ← htExt_eq m hmk]
      calc ∑ i : Fin (k + 1), multiDirection k κ i ^ 2 * min (tExt i.1) (tExt m)
          ≤ ∑ i : Fin (k + 1), multiDirection k κ i ^ 2 * tExt m :=
            Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
        _ = (∑ i : Fin (k + 1), multiDirection k κ i ^ 2) * tExt m := (Finset.sum_mul ..).symm
        _ = 1 * tExt m := by
            congr 1
            have h1 := hfacts.1
            unfold dot at h1; simp_rw [← sq] at h1; exact h1
        _ = tExt m := one_mul _
    let r : ℝ := root b (t m) (a m)
    have hr_spec := root_spec hb ham hle_tm
    have hr_le_min : r ≤ min (t m) b := hr_spec.1.2
    by_contra hgt
    push Not at hgt
    -- At s = multiEdge < r ≤ min(t_m, b), cubic b (t m) (a m) s > 0, giving multiEnvelope s < 1!
    let s : ℝ := multiEdge b k tExt κ
    have hs_pos : 0 < s := (multiEdge_positive hb).1
    have hs_lt_min : s < min (t m) b := lt_of_lt_of_le hgt hr_le_min
    have hs_ltb : s < b := lt_of_lt_of_le hs_lt_min (min_le_right _ _)
    have hcub_pos : 0 < cubic b (t m) (a m) s :=
      (root_test hb ham hle_tm hs_pos.le hs_lt_min.le).2.mp hgt
    have hd_pos : 0 < b ^ 2 - s ^ 2 := by nlinarith
    have hden_tm : 0 < b ^ 2 - s ^ 2 + s * t m := profile_denom_pos hs_pos hs_ltb htm.le
    have hcap_phi : s < b ^ 2 * a m / (b ^ 2 - s ^ 2 + s * t m) := by
      rw [lt_div_iff₀ hden_tm]
      exact (profile_capped_cubic_iff (b := b) (s := s) (t := t m) (αt := a m)).mpr hcub_pos
    have hphi_ge : b ^ 2 * a m / (b ^ 2 - s ^ 2 + s * t m) ≤
        ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (tExt j) := by
      have hsq : ∀ i : Fin (k + 1), multiDirection k κ i ^ 2 = multiWeight κ i.1 := fun i =>
        Real.sq_sqrt (multiWeight_nonneg hκ_anti hκ_nn i.1)
      have hcap_m := hcap_exact m hmk
      simp_rw [hsq] at hcap_m
      rw [Fin.sum_univ_eq_sum_range (fun i => multiWeight κ i * min (tExt i) (tExt m)) (k + 1),
        htExt_eq m hmk] at hcap_m
      rw [← hcap_m, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have htj_nn : 0 ≤ tExt j := by rw [← htExt0]; exact htExt_mono (Nat.zero_le j)
      have hineq := profile_capped_cubic_ineq hs_pos hs_ltb htm htj_nn
      have hrew : b ^ 2 * (multiWeight κ j * min (tExt j) (t m)) / (b ^ 2 - s ^ 2 + s * t m) =
          multiWeight κ j * (b ^ 2 * min (tExt j) (t m) / (b ^ 2 - s ^ 2 + s * t m)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hineq (multiWeight_nonneg hκ_anti hκ_nn j)
    have hF_lt : multiEnvelope b k tExt κ s < 1 := by
      have hsub := profile_multiEnvelope_sub_one hs_pos hs_ltb k tExt κ
        (fun i => by rw [← htExt0]; exact htExt_mono (Nat.zero_le i)) hκ0 hκend
      have hneg : s * (s - ∑ j ∈ Finset.range (k + 1), multiWeight κ j * profilePhi b s (tExt j)) /
          (b ^ 2 - s ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs_pos (by linarith)) hd_pos
      linarith
    -- Contradiction: s = multiEdge < b must satisfy multiEnvelope s = 1
    classical
    have hspec_s : multiEnvelope b k tExt κ s = 1 := by
      dsimp only [s] at hs_ltb ⊢
      unfold multiEdge at hs_ltb ⊢
      split_ifs at hs_ltb ⊢ with hex
      · exact hex.choose_spec.2
      · exact absurd hs_ltb (lt_irrefl b)
    linarith
  exact ⟨hfacts.1, hcap_exact, hatt, hdom⟩

/-- Section 4.3 exact recovery: on `A = diag(0, 1, 4)`, `v = (1, 1, 1)^T / √3`, the two cap samples
`(t_1, a_1) = (1, 2/3)` and `(t_2, a_2) = (4, 5/3)` yield slopes `q_0 = 2/3`, `q_1 = 1/3`,
recovering the exact three-atom test `F_4(s) < 1` for every `0 < s < b`. -/
theorem combined_caps_sec43_recovery {b s : ℝ} (hs : 0 < s) (hsb : s < b) :
    let t : ℕ → ℝ := fun j => if j = 0 then 0 else if j = 1 then 1 else 4
    let a : ℕ → ℝ := fun j => if j = 0 then 0 else if j = 1 then 2 / 3 else 5 / 3
    capDataSlope t a 0 = 2 / 3 ∧
    capDataSlope t a 1 = 1 / 3 ∧
    (∑ j ∈ Finset.range 2, capDataSlope t a j * (profilePhi b s (t (j + 1)) - profilePhi b s (t j))) - s =
      ((b ^ 2 - s ^ 2) / s) *
        (1 - (1 / 3 : ℝ) * (b ^ 2 / (b ^ 2 - s ^ 2) + b ^ 2 / (b ^ 2 - s ^ 2 + s) +
          b ^ 2 / (b ^ 2 - s ^ 2 + 4 * s))) := by
  intro t a
  have hq0 : capDataSlope t a 0 = 2 / 3 := by unfold capDataSlope; norm_num [t, a]
  have hq1 : capDataSlope t a 1 = 1 / 3 := by unfold capDataSlope; norm_num [t, a]
  refine ⟨hq0, hq1, ?_⟩
  have ht0' : t 0 = 0 := rfl
  have ht1' : t 1 = 1 := rfl
  have ht2' : t 2 = 4 := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_one, hq0, hq1,
    show (1 : ℕ) + 1 = 2 from rfl, ht0', ht1', ht2']
  set d0 : ℝ := b ^ 2 - s ^ 2
  set d1 : ℝ := b ^ 2 - s ^ 2 + s
  set d4 : ℝ := b ^ 2 - s ^ 2 + 4 * s
  have hd0 : d0 ≠ 0 := (by dsimp only [d0]; nlinarith : 0 < d0).ne'
  have hd1 : d1 ≠ 0 := (by dsimp only [d1]; nlinarith : 0 < d1).ne'
  have hd4 : d4 ≠ 0 := (by dsimp only [d4]; nlinarith : 0 < d4).ne'
  unfold profilePhi
  rw [mul_zero, zero_div, sub_zero, mul_one, mul_one, show s * 4 = 4 * s by ring]
  change (2 / 3 : ℝ) * (b ^ 2 / d1) + (1 / 3) * (b ^ 2 * 4 / d4 - b ^ 2 / d1) - s =
    (d0 / s) * (1 - (1 / 3 : ℝ) * (b ^ 2 / d0 + b ^ 2 / d1 + b ^ 2 / d4))
  field_simp [hs.ne', hd0, hd1, hd4]
  dsimp only [d0, d1, d4]
  ring

end CombinedCapSharpness

/-! ### Full cap-curve left-derivative optimality, projection dominance, and single-atom separation
(Section 4.1 remark after Proposition 4.2) -/

section FullCapCurve

/-- Left secant infimum (left derivative) of a cap curve on `(0, M]`, extended by `1` at `0`. -/
noncomputable def capLeftSlope (a : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then sInf ((fun v => (a u - a v) / (u - v)) '' Ico 0 u) else 1

private theorem left_secants_nonneg {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    ∀ d ∈ (fun v => (a u - a v) / (u - v)) '' Ico 0 u, 0 ≤ d := by
  rintro _ ⟨v, hv, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (hmono ⟨hv.1, hv.2.le.trans hu.2⟩
    ⟨hu.1.le, hu.2⟩ hv.2.le)) (sub_nonneg.mpr hv.2.le)

theorem capLeftSlope_le_secant {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    {u v : ℝ} (hu : u ∈ Ioc 0 M) (hv : v ∈ Ico 0 u) :
    capLeftSlope a u ≤ (a u - a v) / (u - v) := by
  rw [capLeftSlope, ite_eq_left hu.1]
  exact csInf_le ⟨0, left_secants_nonneg hmono hu⟩ ⟨v, hv, rfl⟩

theorem secant_le_capLeftSlope {M : ℝ} {a : ℝ → ℝ} (hconc : ConcaveOn ℝ (Icc 0 M) a)
    {u v : ℝ} (hu : u ∈ Ioc 0 M) (hv : v ∈ Ioo 0 u) :
    (a u - a v) / (u - v) ≤ capLeftSlope a v := by
  rw [capLeftSlope, ite_eq_left hv.1]
  apply le_csInf ((nonempty_Ico.mpr hv.1).image _)
  rintro _ ⟨w, hw, rfl⟩
  exact hconc.slope_anti_adjacent ⟨hw.1, hw.2.le.trans (hv.2.le.trans hu.2)⟩
    ⟨hu.1.le, hu.2⟩ hw.2 hv.2

theorem capLeftSlope_bounds {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) {u : ℝ} (hu : u ∈ Ioc 0 M) :
    0 ≤ capLeftSlope a u ∧ capLeftSlope a u ≤ 1 := by
  constructor
  · rw [capLeftSlope, ite_eq_left hu.1]
    exact le_csInf ((nonempty_Ico.mpr hu.1).image _) (left_secants_nonneg hmono hu)
  · refine (capLeftSlope_le_secant hmono hu (v := 0) ⟨le_rfl, hu.1⟩).trans ?_
    have h := hlip.dist_le_mul u ⟨hu.1.le, hu.2⟩ 0 ⟨le_rfl, hu.1.le.trans hu.2⟩
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero, abs_of_pos hu.1] at h
    rw [sub_zero, div_le_iff₀ hu.1, one_mul]
    exact (le_abs_self _).trans h

theorem capLeftSlope_antitone {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M)) :
    AntitoneOn (capLeftSlope a) (Icc 0 M) := by
  intro v hv u hu hvu
  rcases hvu.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hu' : u ∈ Ioc 0 M := ⟨hv.1.trans_lt hlt, hu.2⟩
  rcases hv.1.eq_or_lt with h0 | hpos
  · rw [← h0, show capLeftSlope a 0 = 1 by simp [capLeftSlope]]
    exact (capLeftSlope_bounds hmono hlip hu').2
  exact (capLeftSlope_le_secant hmono hu' ⟨hv.1, hlt⟩).trans
    (secant_le_capLeftSlope hconc hu' ⟨hpos, hlt⟩)

theorem capLeftSlope_left_continuous {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    ContinuousWithinAt (capLeftSlope a) (Iic u) u := by
  apply tendsto_order.mpr
  constructor
  · intro L hL
    filter_upwards [Ioc_mem_nhdsLE hu.1] with w hw
    exact hL.trans_le (capLeftSlope_antitone hmono hconc hlip
      ⟨hw.1.le, hw.2.trans hu.2⟩ ⟨hu.1.le, hu.2⟩ hw.2)
  · intro U hU
    rw [capLeftSlope, ite_eq_left hu.1] at hU
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ico.mpr hu.1).image _) hU
    have hcont : ContinuousWithinAt a (Iic u) u := by
      apply (hlip.continuousOn u ⟨hu.1.le, hu.2⟩).mono_of_mem_nhdsWithin
      exact mem_of_superset (Ioc_mem_nhdsLE hu.1) (fun w hw => ⟨hw.1.le, hw.2.trans hu.2⟩)
    have hc : ContinuousWithinAt (fun w => (a w - a v) / (w - v)) (Iic u) u :=
      (hcont.sub continuousWithinAt_const).div
        (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hv.2.ne')
    have he := (tendsto_order.mp hc).2 U hd
    filter_upwards [Ioc_mem_nhdsLE hv.2, he] with w hw h
    exact lt_of_le_of_lt (capLeftSlope_le_secant hmono
      ⟨hv.1.trans_lt hw.1, hw.2.trans hu.2⟩ ⟨hv.1, hw.1⟩) h

theorem capLeftSlope_hasDerivWithinAt {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    HasDerivWithinAt a (capLeftSlope a u) (Iio u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Iio, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
  have hc := (capLeftSlope_left_continuous hmono hconc hlip hu).mono Iio_subset_Iic_self
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    rw [slope_comm, slope_def_field]
    exact capLeftSlope_le_secant hmono hu ⟨hv.1.le, hv.2⟩
  · filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    rw [slope_comm, slope_def_field]
    exact secant_le_capLeftSlope hconc hu hv

theorem capLeftSlope_eq_derivWithin {M : ℝ} {a : ℝ → ℝ} (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M))
    {u : ℝ} (hu : u ∈ Ioc 0 M) :
    capLeftSlope a u = derivWithin a (Iio u) u :=
  ((capLeftSlope_hasDerivWithinAt hmono hconc hlip hu).derivWithin
    (uniqueDiffWithinAt_Iio u)).symm

theorem capLeftSlope_integral {M : ℝ} {a : ℝ → ℝ} (ha0 : a 0 = 0)
    (hmono : MonotoneOn a (Icc 0 M)) (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) {t : ℝ} (ht : t ∈ Icc 0 M) :
    (∫ u in Ioc 0 t, capLeftSlope a u) = a t := by
  have hnt : -t ≤ 0 := neg_nonpos.mpr ht.1
  have hmaps : MapsTo Neg.neg (Icc (-t) 0) (Icc 0 M) := by
    intro x hx
    exact ⟨neg_nonneg.mpr hx.2, (neg_le.mp hx.1).trans ht.2⟩
  have hint : IntervalIntegrable (fun u => capLeftSlope a (-u)) volume (-t) 0 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hnt]
    intro u hu v hv huv
    exact capLeftSlope_antitone hmono hconc hlip (hmaps hv) (hmaps hu) (neg_le_neg huv)
  have hcont : ContinuousOn (fun u => -a (-u)) (Icc (-t) 0) :=
    (hlip.continuousOn.comp continuous_neg.continuousOn hmaps).neg
  have hderiv : ∀ x ∈ Ioo (-t) 0,
      HasDerivWithinAt (fun u => -a (-u)) (capLeftSlope a (-x)) (Ioi x) x := by
    intro x hx
    have hxm : -x ∈ Ioc 0 M := ⟨neg_pos.mpr hx.2, (hmaps (Ioo_subset_Icc_self hx)).2⟩
    have h := capLeftSlope_hasDerivWithinAt hmono hconc hlip hxm
    have hmap : MapsTo Neg.neg (Ioi x) (Iio (-x)) :=
      fun y hy => show -y < -x from neg_lt_neg (show x < y from hy)
    simpa [Function.comp_def, Pi.neg_def] using
      (h.comp x (hasDerivAt_neg x).hasDerivWithinAt hmap).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hnt hcont hderiv hint
  simpa only [intervalIntegral.integral_comp_neg, neg_zero, neg_neg,
    intervalIntegral.integral_of_le ht.1, ha0, zero_sub] using hFTC

/-- Every nondecreasing concave 1-Lipschitz cap curve `a` on `[0, M]` with `a 0 = 0`, `a M > 0`
is the exact capped energy `t ↦ ∫ min(λ, t) dμ` of a probability law `μ` on `[0, M]` whose closed
tails equal `capLeftSlope a`. -/
theorem cap_curve_representation {M : ℝ} (hM : 0 < M) (a : ℝ → ℝ) (ha0 : a 0 = 0)
    (hmono : MonotoneOn a (Icc 0 M)) (hconc : ConcaveOn ℝ (Icc 0 M) a)
    (hlip : LipschitzOnWith 1 a (Icc 0 M)) (hpos : 0 < a M) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 M)ᶜ = 0 ∧
      0 < μ.real (Ioc 0 M) ∧ (∀ t ∈ Icc 0 M, (∫ lam, min lam t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = capLeftSlope a u) := by
  have hr : ∀ u ∈ Ioc 0 M, 0 ≤ capLeftSlope a u ∧ capLeftSlope a u ≤ 1 :=
    fun _ hu => capLeftSlope_bounds hmono hlip hu
  have ha : AntitoneOn (capLeftSlope a) (Ioc 0 M) :=
    (capLeftSlope_antitone hmono hconc hlip).mono Ioc_subset_Icc_self
  let μ := profileMeasure hr ha
  obtain ⟨hprob, hsupp, htail⟩ := profileMeasure_spec hM hr ha
    (fun _ hu => capLeftSlope_left_continuous hmono hconc hlip hu)
  have : IsProbabilityMeasure μ := hprob
  have hi : ∀ t ∈ Ioc 0 M, (∫ u in Ioc 0 t, μ.real (Icc u M)) = a t := by
    intro t ht
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc
      (g := capLeftSlope a) (fun u hu => htail u ⟨hu.1, hu.2.trans ht.2⟩)) ?_
    exact capLeftSlope_integral ha0 hmono hconc hlip ⟨ht.1.le, ht.2⟩
  refine ⟨μ, hprob, hsupp, ?_, ?_, htail⟩
  · by_contra! hnot
    have hz : (∫ u in Ioc 0 M, μ.real (Icc u M)) = 0 := by
      have hc : EqOn (fun u => μ.real (Icc u M)) (fun _ => (0 : ℝ)) (Ioc 0 M) := by
        intro u hu
        have hsub : Icc u M ⊆ Ioc 0 M := fun _ hx => ⟨hu.1.trans_le hx.1, hx.2⟩
        exact le_antisymm ((measureReal_mono hsub).trans hnot) measureReal_nonneg
      rw [setIntegral_congr_fun measurableSet_Ioc hc]
      simp
    rw [hi M ⟨hM, le_rfl⟩] at hz
    exact hpos.ne' hz
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · rw [ha0]
      calc
        _ = ∫ _ : ℝ, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
          exact min_eq_right hlam.1
        _ = 0 := by simp
    exact (profile_tonelli_cap μ htpos hsupp).1.trans (hi t ⟨htpos, ht.2⟩)

private theorem powerThreshold_at_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →L[ℝ] H) (hA : A.IsPositive) :
    powerThresholdSpace A 0 = ⊤ := by
  refine top_unique (powerThreshold_maximal A hA le_rfl ⊤ (fun _ _ => trivial) ?_)
  intro x _
  rw [zero_mul]
  exact hA.inner_nonneg_left x

private noncomputable def nonnegativeCuts {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : A.IsPositive) :
    CapCutFamily A (Ici 0) where
  space := powerThresholdSpace A
  projection := (hilbertCuts A hA).projection
  nested := by
    intro s hs t _ hst
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl | hpos
    · rw [powerThreshold_at_zero A hA]; exact le_top
    exact powerThreshold_antitone A hA hpos hst
  nonneg _ ht := ht
  invariant := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | hpos
    · rw [powerThreshold_at_zero A hA]; exact fun _ _ => trivial
    exact (powerThreshold_spec A hA hpos).2.2
  high := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | hpos
    · intro x _
      rw [zero_mul]
      exact hA.inner_nonneg_left x
    exact (powerThreshold_spec A hA hpos).2.1
  low _ ht := powerThreshold_low_form A hA ht

/-- The operator cap curve `t ↦ rayleighLower (hilbertCap A hA t) N` vanishes at `0` and is
monotone, concave, and 1-Lipschitz on `[0, M]`. -/
theorem hilbert_cap_curve_shape {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) (M : ℝ) :
    let a := fun u => rayleighLower (hilbertCap A hA u) N
    a 0 = 0 ∧ MonotoneOn a (Icc 0 M) ∧ ConcaveOn ℝ (Icc 0 M) a ∧
      LipschitzOnWith 1 a (Icc 0 M) := by
  let F := nonnegativeCuts A hA
  have hsub : Icc (0 : ℝ) M ⊆ Ici 0 := fun _ hx => hx.1
  have hcap0 : hilbertCap A hA 0 = 0 := by
    let _ := (hilbertCuts A hA).projection 0
    apply ContinuousLinearMap.ext
    intro x
    have he : x ∈ (hilbertCuts A hA).space 0 := by
      change x ∈ powerThresholdSpace A 0
      rw [powerThreshold_at_zero A hA]; exact trivial
    change A (x - ((hilbertCuts A hA).space 0).starProjection x) +
      (0 : ℝ) • ((hilbertCuts A hA).space 0).starProjection x = 0
    rw [Submodule.starProjection_eq_self_iff.mpr he]; simp
  have hmono : MonotoneOn (fun u => rayleighLower (hilbertCap A hA u) N) (Icc 0 M) := by
    intro s hs t ht hst
    refine (rayleigh_lower_glb (hilbertCap A hA t) N v hv).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdiff := (F.form_difference hA hs.1 ht.1 hst x.1).1
    have hlo := (rayleigh_lower_glb (hilbertCap A hA s) N v hv).1 ⟨x, hx, rfl⟩
    change rayleighLower (hilbertCap A hA s) N ≤ inner ℝ (F.cap t x.1) x.1
    change rayleighLower (hilbertCap A hA s) N ≤ inner ℝ (F.cap s x.1) x.1 at hlo
    linarith
  refine ⟨?_, hmono,
    (F.profile_concave hA (convex_Ici _) N v hv).subset hsub (convex_Icc _ _),
    (F.profile_lipschitz hA N v hv).mono hsub⟩
  change rayleighLower (hilbertCap A hA 0) N = 0
  rw [hcap0]
  apply le_antisymm
  · exact (rayleigh_lower_glb _ N v hv).1 ⟨v, hv, by simp⟩
  · refine (rayleigh_lower_glb _ N v hv).2 ?_
    rintro _ ⟨x, _, rfl⟩; simp

/-- Piecewise-linear lower approximation error of `φ_s` on the uniform `n`-grid `u_j = j M / n`:
for every `λ ∈ [0, M]`, `φ_s(λ) - ∑ c_j min(λ, u_{j+1}) ≤ b² M / ((b² - s²) n)`. -/
private theorem uniform_grid_phi_approx {b s M : ℝ} (hs : 0 < s) (hsb : s < b)
    (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : lam ∈ Icc 0 M) :
    let u : ℕ → ℝ := fun j => (j : ℝ) * (M / n)
    profilePhi b s lam - ∑ j ∈ Finset.range n, capCombWeight b s n u j * min lam (u (j + 1)) ≤
      b ^ 2 * M / ((b ^ 2 - s ^ 2) * n) := by
  intro u
  have hb : 0 < b := lt_trans hs hsb
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hΔ : 0 < M / n := div_pos hM hn_pos
  have hu0 : u 0 = 0 := by simp [u]
  have hu_nn : ∀ i, 0 ≤ u i := fun i => mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hu_strict : ∀ j < n, u j < u (j + 1) := by
    intro j _; dsimp only [u]; rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hun : u n = M := by dsimp only [u]; field_simp [hn_pos.ne']
  -- Find index m < n with u m ≤ lam ≤ u (m + 1)
  have hex : ∃ m < n, u m ≤ lam ∧ lam ≤ u (m + 1) := by
    rcases eq_or_lt_of_le hlam.2 with hEq | hlt
    · refine ⟨n - 1, by omega, ?_, ?_⟩
      · have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
        calc u (n - 1) ≤ u n := mul_le_mul_of_nonneg_right h1 hΔ.le
          _ = M := hun
          _ = lam := hEq.symm
      · rw [Nat.sub_add_cancel hn, hun, hEq]
    · let m := Nat.floor (lam / (M / n))
      have hm_le : (m : ℝ) ≤ lam / (M / n) := Nat.floor_le (div_nonneg hlam.1 hΔ.le)
      have hm_lt_real : (m : ℝ) < (n : ℝ) := by
        calc (m : ℝ) ≤ lam / (M / n) := hm_le
          _ < M / (M / n) := div_lt_div_of_pos_right hlt hΔ
          _ = (n : ℝ) := by field_simp [hM.ne', hn_pos.ne']
      have hm_lt : m < n := Nat.cast_lt.mp hm_lt_real
      have hsucc : lam / (M / n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨m, hm_lt, (le_div_iff₀ hΔ).mp hm_le, ?_⟩
      dsimp only [u]
      rw [Nat.cast_add, Nat.cast_one]
      exact ((div_lt_iff₀ hΔ).mp hsucc).le
  obtain ⟨m, hm_lt, hlo, hhi⟩ := hex
  have hcw_nn : ∀ j < n, 0 ≤ capCombWeight b s n u j := fun j hj =>
    (capCombWeight_pos hs hsb hu_nn hu_strict hj).le
  -- Bound ∑ c_j min(lam, u_{j+1}) ≥ ∑ c_j min(u m, u_{j+1}) = φ_s(u m)
  have hsum_ge : profilePhi b s (u m) ≤
      ∑ j ∈ Finset.range n, capCombWeight b s n u j * min lam (u (j + 1)) := by
    have hnode := capCombWeight_node_value hs hsb hu0 hu_nn m hm_lt.le
    rw [← hnode]
    have hsplit : ∑ j ∈ Finset.range n, capCombWeight b s n u j * min lam (u (j + 1)) =
        (∑ j ∈ Finset.range m, capCombWeight b s n u j * min lam (u (j + 1))) +
        (∑ j ∈ Finset.Ico m n, capCombWeight b s n u j * min lam (u (j + 1))) := by
      have hu_eq : Finset.range n = Finset.range m ∪ Finset.Ico m n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hu_eq, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.sum_mul]
    apply add_le_add
    · refine Finset.sum_le_sum (fun j hj => ?_)
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hj1_le : u (j + 1) ≤ u m :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj_lt)) hΔ.le
      rw [min_eq_right (hj1_le.trans hlo)]
    · refine Finset.sum_le_sum (fun j hj => ?_)
      have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      have hum_le : u m ≤ u (j + 1) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hΔ.le
      exact mul_le_mul_of_nonneg_left (le_min hlo hum_le) (hcw_nn j hjn)
  -- Bound φ_s(lam) - φ_s(u m) ≤ φ_s(u (m+1)) - φ_s(u m) = capSecantSlope * Δ ≤ (b²/d) Δ
  have hphi_le : profilePhi b s lam ≤ profilePhi b s (u (m + 1)) := by
    have hdiff := capSecantSlope_mul_sub hs hsb hlam.1 (hu_nn (m + 1))
    have hnn := mul_nonneg (capSecantSlope_pos hs hsb hlam.1 (hu_nn (m + 1))).le (sub_nonneg.mpr hhi)
    linarith
  have hstep_eq := capSecantSlope_mul_sub hs hsb (hu_nn m) (hu_nn (m + 1))
  have hslope_le : capSecantSlope b s (u m) (u (m + 1)) ≤ b ^ 2 / (b ^ 2 - s ^ 2) := by
    unfold capSecantSlope
    have hd1 : b ^ 2 - s ^ 2 ≤ b ^ 2 - s ^ 2 + s * u m := by nlinarith [hu_nn m]
    have hd2 : b ^ 2 - s ^ 2 ≤ b ^ 2 - s ^ 2 + s * u (m + 1) := by nlinarith [hu_nn (m + 1)]
    have hprod : (b ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2) ≤
        (b ^ 2 - s ^ 2 + s * u m) * (b ^ 2 - s ^ 2 + s * u (m + 1)) :=
      mul_le_mul hd1 hd2 hd.le (hd.le.trans hd1)
    have h1 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg b) hd.le) (mul_pos hd hd) hprod
    have h2 : b ^ 2 * (b ^ 2 - s ^ 2) / ((b ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2)) = b ^ 2 / (b ^ 2 - s ^ 2) := by
      field_simp [hd.ne']
    linarith
  have hdu : u (m + 1) - u m = M / n := by
    dsimp only [u]; rw [Nat.cast_add, Nat.cast_one]; ring
  have hgap : profilePhi b s (u (m + 1)) - profilePhi b s (u m) ≤ b ^ 2 * M / ((b ^ 2 - s ^ 2) * n) := by
    rw [← hstep_eq, hdu]
    calc capSecantSlope b s (u m) (u (m + 1)) * (M / n)
        ≤ (b ^ 2 / (b ^ 2 - s ^ 2)) * (M / n) := mul_le_mul_of_nonneg_right hslope_le hΔ.le
      _ = b ^ 2 * M / ((b ^ 2 - s ^ 2) * n) := by rw [div_mul_div_comm]
  linarith

/-- Full cap-curve exclusion: any probability law `μ` on `[0, M]` whose cap moments bound the
exact operator cap coercivities `∫ min(λ, t) dμ ≤ α_t` for all `t ∈ (0, M]` excludes the open
interval `(0, profileEdge μ b)` from `spectrum ℝ (block A B)`, proved directly from
`hilbert_combined_cap_resolvent_bound` on uniform grids without any external spectral measure on `A`. -/
theorem cap_curve_exclusion {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : B.ker) (hv : ‖v‖ = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (hsupp : μ (Icc 0 M)ᶜ = 0)
    (hpos : 0 < μ.real (Ioc 0 M)) (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hc : ∀ t ∈ Ioc 0 M, (∫ lam, min lam t ∂μ) ≤ rayleighLower (hilbertCap A hA t) B.ker) :
    ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B) := by
  intro s hs
  have hspec := profileEdge_spec μ hsupp hb hpos
  have hsb : s < b := hs.2.trans_le hspec.2.1
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith [hs.1, hsb]
  have hFs : profileF μ b s < 1 := hspec.2.2.2 s hs.1 hs.2
  -- Equivalently ∫ φ_s dμ > s
  have hphi_int_eq : ∫ lam, profilePhi b s lam ∂μ =
      (b ^ 2 / s) * (1 - ((b ^ 2 - s ^ 2) / b ^ 2) * profileF μ b s) := by
    have hae := ae_mem_Icc_of_compl_zero hsupp
    have hint_F : Integrable (fun lam => b ^ 2 / (b ^ 2 - s ^ 2 + s * lam)) μ := by
      refine Integrable.of_bound
        ((measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable)
        (b ^ 2 / (b ^ 2 - s ^ 2)) ?_
      filter_upwards [hae] with lam hlam
      have hden := profile_denom_pos hs.1 hsb hlam.1
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (sq_pos_of_pos hb) hden)]
      exact div_le_div_of_nonneg_left (sq_nonneg b) hd (by nlinarith [hs.1, hlam.1])
    have hpt : ∀ᵐ lam ∂μ, profilePhi b s lam =
        (b ^ 2 / s) * (1 - ((b ^ 2 - s ^ 2) / b ^ 2) * (b ^ 2 / (b ^ 2 - s ^ 2 + s * lam))) := by
      filter_upwards [hae] with lam hlam
      set denom : ℝ := b ^ 2 - s ^ 2 + s * lam with hdenom_def
      have hden : denom ≠ 0 := (profile_denom_pos hs.1 hsb hlam.1).ne'
      unfold profilePhi
      rw [← hdenom_def]
      field_simp [hs.1.ne', hb.ne', hden]
      dsimp only [denom]
      ring
    rw [integral_congr_ae hpt, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) (hint_F.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    rfl
  have hphi_gt : s < ∫ lam, profilePhi b s lam ∂μ := by
    rw [hphi_int_eq]
    have h1 : 0 < (b ^ 2 - s ^ 2) * (1 - profileF μ b s) := mul_pos hd (sub_pos.mpr hFs)
    have h2 : (b ^ 2 / s) * (1 - ((b ^ 2 - s ^ 2) / b ^ 2) * profileF μ b s) - s =
        (b ^ 2 - s ^ 2) * (1 - profileF μ b s) / s := by
      field_simp [hs.1.ne', hb.ne']; ring
    linarith [div_pos h1 hs.1]
  -- Pick n ≥ 1 large enough that b² M / ((b² - s²) n) < (∫ φ_s dμ - s) / 2
  set gap : ℝ := (∫ lam, profilePhi b s lam ∂μ) - s with hgap_def
  have hgap_pos : 0 < gap := sub_pos.mpr hphi_gt
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * (b ^ 2 * M) / ((b ^ 2 - s ^ 2) * gap))
  let n : ℕ := max 1 n0
  have hn1 : 1 ≤ n := le_max_left 1 n0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have herr_lt : b ^ 2 * M / ((b ^ 2 - s ^ 2) * n) < gap / 2 := by
    have h1 : 2 * (b ^ 2 * M) / ((b ^ 2 - s ^ 2) * gap) < (n : ℝ) :=
      lt_of_lt_of_le hn0 (Nat.cast_le.mpr (le_max_right 1 n0))
    have h2 := (div_lt_iff₀ (mul_pos hd hgap_pos)).mp h1
    rw [div_lt_iff₀ (mul_pos hd hn_pos)]
    linarith
  let u : ℕ → ℝ := fun j => (j : ℝ) * (M / n)
  let a : ℕ → ℝ := fun j => if j = 0 then 0 else ∫ lam, min lam (u j) ∂μ
  have hu0 : u 0 = 0 := by simp [u]
  have hu_strict : ∀ j < n, u j < u (j + 1) := by
    intro j _; dsimp only [u]; rw [Nat.cast_add, Nat.cast_one]
    have : 0 < M / n := div_pos hM hn_pos; nlinarith
  have hu_nn : ∀ i, 0 ≤ u i := fun i => mul_nonneg (Nat.cast_nonneg i) (div_nonneg hM.le hn_pos.le)
  have hu_mem : ∀ j < n, u (j + 1) ∈ Ioc 0 M := by
    intro j hj
    refine ⟨mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) (div_pos hM hn_pos), ?_⟩
    dsimp only [u]
    have hle : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hj)
    calc ((j + 1 : ℕ) : ℝ) * (M / n) ≤ (n : ℝ) * (M / n) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hM.le hn_pos.le)
      _ = M := by field_simp [hn_pos.ne']
  -- Integrate uniform_grid_phi_approx against μ
  have hint_phi : Integrable (fun lam => profilePhi b s lam) μ := by
    refine Integrable.of_bound
      ((measurable_const.mul measurable_id).div
        (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
      (b ^ 2 * M / (b ^ 2 - s ^ 2)) ?_
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    have hden := profile_denom_pos hs.1 hsb hlam.1
    change ‖b ^ 2 * lam / (b ^ 2 - s ^ 2 + s * lam)‖ ≤ b ^ 2 * M / (b ^ 2 - s ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg b) hlam.1) hden.le)]
    exact div_le_div₀ (mul_nonneg (sq_nonneg b) hM.le)
      (mul_le_mul_of_nonneg_left hlam.2 (sq_nonneg b)) hd (by nlinarith [hs.1, hlam.1])
  have hint_min : ∀ j < n, Integrable (fun lam => capCombWeight b s n u j * min lam (u (j + 1))) μ := by
    intro j _
    have hbase : Integrable (fun lam : ℝ => min lam (u (j + 1))) μ := by
      refine Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable M ?_
      filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
      change ‖min lam (u (j + 1))‖ ≤ M
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hlam.1 (hu_nn (j + 1)))]
      exact (min_le_left _ _).trans hlam.2
    exact hbase.const_mul (capCombWeight b s n u j)
  have hint_sum : Integrable (fun lam => ∑ j ∈ Finset.range n,
      capCombWeight b s n u j * min lam (u (j + 1))) μ :=
    integrable_finsetSum (Finset.range n) (fun j hj => hint_min j (Finset.mem_range.mp hj))
  have hle_int := integral_mono_ae (hint_phi.sub hint_sum) (integrable_const _) (by
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with lam hlam
    exact uniform_grid_phi_approx hs.1 hsb hM hn1 hlam)
  simp only [Pi.sub_apply] at hle_int
  rw [integral_sub hint_phi hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum (Finset.range n) (fun j hj => hint_min j (Finset.mem_range.mp hj))] at hle_int
  have hsum_eq : ∑ j ∈ Finset.range n, ∫ lam, capCombWeight b s n u j * min lam (u (j + 1)) ∂μ =
      ∑ j ∈ Finset.range n, capCombWeight b s n u j * a (j + 1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul]; simp [a]
  rw [hsum_eq] at hle_int
  have htest_n : s < ∑ j ∈ Finset.range n,
      capDataSlope u a j * (profilePhi b s (u (j + 1)) - profilePhi b s (u j)) := by
    rw [← combined_cap_sum_by_parts hs.1 hsb hu_nn hu_strict (rfl : a 0 = 0)]
    linarith
  have ha_le : ∀ j < n, a (j + 1) ≤ rayleighLower (hilbertCap A hA (u (j + 1))) B.ker := by
    intro j hj
    have h1 : a (j + 1) = ∫ lam, min lam (u (j + 1)) ∂μ := by simp [a]
    rw [h1]
    exact hc (u (j + 1)) (hu_mem j hj)
  exact combined_caps_exclusion A B hA v hv hb hs.1 hsb hu0 (rfl : a 0 = 0) hu_strict ha_le
    hB htest_n s ⟨hs.1, le_rfl⟩

/-- Complete full cap-curve optimum (remark after Proposition 4.2): every admissible cap curve `a`
generates a probability law `μ` on `[0, M]` with `μ([u, M]) = a'_-(u)` and `∫ min(λ, t) dμ = a(t)`
whose endpoint `profileEdge μ b` universally excludes `(0, profileEdge μ b)` for every Hilbert-space
pair with cap coercivities `≥ a` and is attained on one `L^2(μ)` operator pair with exact cap curve
`a`, exact norm `M`, exact gap `b`, and an endpoint eigenvector. -/
theorem whole_curve_optimum {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (a : ℝ → ℝ)
    (ha0 : a 0 = 0) (hmono : MonotoneOn a (Icc 0 M))
    (hconc : ConcaveOn ℝ (Icc 0 M) a) (hlip : LipschitzOnWith 1 a (Icc 0 M))
    (hpos : 0 < a M) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Icc 0 M)ᶜ = 0 ∧ 0 < μ.real (Ioc 0 M) ∧
      (∀ t ∈ Icc 0 M, (∫ lam, min lam t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = capLeftSlope a u) ∧
      (∀ (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive),
        (∃ v : B.ker, ‖v‖ = 1) → (∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖) →
        (∀ t ∈ Ioc 0 M, a t ≤ rayleighLower (hilbertCap A hA t) B.ker) →
        ∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      (∃ (A : ProfileFullH μ →L[ℝ] ProfileFullH μ) (B : ProfileFullH μ →L[ℝ] ProfileFullV μ)
        (hA : A.IsPositive),
        ‖A‖ = M ∧
        (∀ z ∈ B.kerᗮ, ‖B z‖ = b * ‖z‖) ∧
        (∃ z ∈ B.kerᗮ, z ≠ 0) ∧
        (∃ x₀ : B.ker, ‖x₀‖ = 1) ∧
        (∀ x ∈ B.ker, x ≠ 0 → A x ≠ 0) ∧
        (∀ t ∈ Ioc 0 M, rayleighLower (hilbertCap A hA t) B.ker = a t) ∧
        IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} (profileEdge μ b) ∧
        (∃ w : ProfileFullH μ × ProfileFullV μ, w ≠ 0 ∧ block A B w = profileEdge μ b • w)) := by
  obtain ⟨μ, hμ, hsupp, hposm, he, htail⟩ :=
    cap_curve_representation hM a ha0 hmono hconc hlip hpos
  refine ⟨μ, hμ, hsupp, hposm, he, htail, ?_, ?_⟩
  · rintro A B hA ⟨v, hv⟩ hB hc
    refine cap_curve_exclusion A B hA v hv μ hM hb hsupp hposm hB ?_
    intro t ht
    rw [he t ⟨ht.1.le, ht.2⟩]
    exact hc t ht
  · obtain ⟨A, B, hA, hN, hBgap, hBne, hx0, hred, hcap, _, hleast, hw⟩ :=
      profile_L2_cap_complete_witness μ hM hsupp hb hposm
    refine ⟨A, B, hA, hN, hBgap, hBne, hx0, hred, ?_, hleast, hw⟩
    intro t ht
    exact (hcap t ht).trans (he t ⟨ht.1.le, ht.2⟩)

/-- Increment lower bound from the inclusive high projector at the right endpoint. -/
private theorem cap_increase_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : A.IsPositive)
    {w u : ℝ} (hw : 0 ≤ w) (hwu : w < u) (x : H) :
    letI := powerThreshold_complete A hA u
    (u - w) * ‖(powerThresholdSpace A u).starProjection x‖ ^ 2 ≤
      inner ℝ (hilbertCap A hA u x) x - inner ℝ (hilbertCap A hA w x) x := by
  let F := nonnegativeCuts A hA
  let E := F.space u
  let : E.HasOrthogonalProjection := F.projection u
  let p := E.starProjection x
  let y := x - p
  have hu : 0 ≤ u := hw.trans hwu.le
  have split (s : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) :
      inner ℝ (F.cap s x) x = inner ℝ (F.cap s y) y + s * ‖p‖ ^ 2 := by
    let := F.projection s
    have hmem : p ∈ E := (E.orthogonalProjectionOnto x).property
    have hP : (F.space s).starProjection p = p :=
      Submodule.starProjection_eq_self_iff.mpr (F.nested s hs u hu hsu hmem)
    have hCp : F.cap s p = s • p := by
      change A (p - (F.space s).starProjection p) + s • (F.space s).starProjection p = _
      rw [hP, sub_self, map_zero, zero_add]
    have horth : inner ℝ y p = 0 := E.starProjection_inner_eq_zero x p hmem
    have hsym : inner ℝ (F.cap s y) p = inner ℝ y (F.cap s p) :=
      (F.bounds hA hs).1.isSymmetric y p
    have hsum : y + p = x := sub_add_cancel _ _
    calc
      inner ℝ (F.cap s x) x = inner ℝ (F.cap s (y + p)) (y + p) := by rw [hsum]
      _ = _ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hCp,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm y p, horth]
        ring
  have hl := (F.form_difference hA hw hu hwu.le y).1
  change (u - w) * ‖p‖ ^ 2 ≤ inner ℝ (F.cap u x) x - inner ℝ (F.cap w x) x
  rw [split u hu le_rfl, split w hw hwu.le]
  linarith only [hl]

/-- Pointwise dominance: the squared projection gap `κ_u²` never exceeds the left derivative
`capLeftSlope` of the exact cap-coercivity curve `t ↦ α_t`. -/
theorem projection_sq_le_capLeftSlope {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (hA : A.IsPositive)
    (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1) {u : ℝ} (hu : 0 < u) :
    letI := powerThreshold_complete A hA u
    (projectionGap N (powerThresholdSpace A u)) ^ 2 ≤
      capLeftSlope (fun t => rayleighLower (hilbertCap A hA t) N) u := by
  let E := powerThresholdSpace A u
  let : CompleteSpace E := powerThreshold_complete A hA u
  rw [capLeftSlope, ite_eq_left hu]
  apply le_csInf ((nonempty_Ico.mpr hu).image _)
  rintro _ ⟨w, hw, rfl⟩
  apply (le_div_iff₀ (sub_pos.mpr hw.2)).mpr
  apply le_sub_iff_add_le.mpr
  apply (rayleigh_lower_glb _ N v hv).2
  rintro _ ⟨x, hx, rfl⟩
  have h0 := gap_properties N E v hv
  have h1 := h0.2.2 x
  rw [hx, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.1 h1 2) (sub_nonneg.mpr hw.2.le)
  have h3 := (rayleigh_lower_glb (hilbertCap A hA w) N v hv).1 ⟨x, hx, rfl⟩
  rw [mul_comm]
  exact add_le_of_le_sub_right ((h2.trans (cap_increase_lower A hA hw.1 hw.2 x)).trans
    (sub_le_sub_left h3 _))

/-- Equivalence between the strict integral test and `s < profileEdge μ b`. -/
theorem cap_integral_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b s : ℝ} (hμ : μ (Icc 0 M)ᶜ = 0) (hp : 0 < μ.real (Ioc 0 M))
    (hs : 0 < s) (hsb : s < b) :
    (s < ∫ u in Ioc 0 M, profilePhiDeriv b s u * μ.real (Icc u M)) ↔
      s < profileEdge μ b := by
  have hb := hs.trans hsb
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  obtain ⟨h0, _, he, hlt⟩ := profileEdge_spec μ hμ hb hp
  obtain ⟨h₁, h₂⟩ := profileF_sub_one_eq μ hμ hs hsb
  rw [eq_div_iff hd.ne'] at h₂
  constructor
  · intro h
    by_contra! hn
    have hle := hn.trans_lt hsb
    have hi := (profileSlope_strictMono μ hμ hb).monotoneOn ⟨h0.le, hle⟩ ⟨hs.le, hsb⟩ hn
    have hzero := (profileF_sub_one_eq μ hμ h0 hle).1
    rw [he hle, sub_self] at hzero
    have hz := (mul_eq_zero.mp hzero.symm).resolve_left h0.ne'
    have hf := mul_nonneg hs.le (hz ▸ hi : 0 ≤ profileSlope μ b s)
    nlinarith [mul_nonneg hf hd.le, mul_pos hs (sub_pos.mpr h)]
  · intro h
    have hf := hlt s hs h
    by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hf) hd,
      mul_nonneg hs.le (sub_nonneg.mpr hn)]

/-- Full-curve dominance over the exact projection-profile test: whenever `s ∈ (0, b)` passes the
strict integral test with the actual squared projection gaps `κ_u²`, `s < profileEdge μ b` for the
full cap-curve probability law `μ`. -/
theorem cap_strict_from_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hA : A.IsPositive) (N : Submodule ℝ H) (v : N) (hv : ‖v‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M b s : ℝ} (hμ : μ (Icc 0 M)ᶜ = 0) (hp : 0 < μ.real (Ioc 0 M))
    (hs : 0 < s) (hsb : s < b)
    (ht : ∀ u ∈ Ioc 0 M, μ.real (Icc u M) =
       capLeftSlope (fun t => rayleighLower (hilbertCap A hA t) N) u)
    (hg : s < ∫ u in Ioc 0 M, profilePhiDeriv b s u *
       (letI := powerThreshold_complete A hA u; (projectionGap N (powerThresholdSpace A u)) ^ 2)) :
    s < profileEdge μ b := by
  rw [← cap_integral_iff μ hμ hp hs hsb]
  have hanti : AntitoneOn (fun u => profilePhiDeriv b s u * μ.real (Icc u M)) (Icc 0 M) := by
    intro u hu w hw huw
    refine mul_le_mul ?_ (measureReal_mono (Icc_subset_Icc_left huw)) measureReal_nonneg
      (profilePhiDeriv_pos hs hsb hu.1).le
    have hd := profile_denom_pos hs hsb hu.1
    unfold profilePhiDeriv
    apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg b) (by nlinarith)) (sq_pos_of_pos hd)
    exact pow_le_pow_left₀ hd.le (add_le_add_right (mul_le_mul_of_nonneg_left huw hs.le) _) _
  refine hg.trans_le (setIntegral_mono_on ?_ ((hanti.integrableOn_isCompact isCompact_Icc).mono_set
    Ioc_subset_Icc_self) measurableSet_Ioc ?_)
  · by_contra hn
    rw [integral_undef hn] at hg
    exact hs.not_gt hg
  · intro u hu
    rw [ht u hu]
    exact mul_le_mul_of_nonneg_left (projection_sq_le_capLeftSlope A hA N v hv hu.1)
      (profilePhiDeriv_pos hs hsb hu.1.le).le

/-- Single-atom separation witness (Section 4.1 remark after Proposition 4.2): on the concrete
single-atom model with `‖A‖ = b = 2`, `α_2 = 1`, the one-sample cap slope at `t_1 = 2` is
`q_1 = 1/2 > 0 = κ_2²` and gives cubic root `r(2, 1) < 1` (since `p_{2, 1}(1) = -1 < 0`),
whereas the projector at `t = 1` gives `κ_1² = 1` and the exact positive edge `r(1, 1) = 1`. -/
theorem sampled_caps_single_atom_separation :
    let μ := Measure.dirac (1 : ℝ)
    ∃ (A : ProfileFullH μ →L[ℝ] ProfileFullH μ)
      (B : ProfileFullH μ →L[ℝ] ProfileFullV μ) (hA : A.IsPositive),
      let a := fun u => rayleighLower (hilbertCap A hA u) B.ker
      let g := fun u =>
        have : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hA u
        (projectionGap B.ker (powerThresholdSpace A u)) ^ 2
      ‖A‖ = 2 ∧
      (∀ z ∈ B.kerᗮ, ‖B z‖ = 2 * ‖z‖) ∧
      a 2 = 1 ∧ (a 2 - 0) / 2 = 1 / 2 ∧
      g 1 = 1 ∧ g 2 = 0 ∧
      g 2 < (a 2 - 0) / 2 ∧
      IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} 1 ∧
      cubic 2 2 (a 2) 1 = -1 ∧
      root 2 2 (a 2) < root 2 1 (1 * g 1) ∧
      root 2 1 (1 * g 1) = 1 := by
  intro μ
  have hb : (0 : ℝ) < 2 := by norm_num
  have hsupp : μ (Icc 0 2)ᶜ = 0 := by norm_num [μ, Measure.dirac_apply, Set.indicator]
  have hmass : 0 < μ.real (Ioc 0 2) := by
    norm_num [μ, Measure.real, Measure.dirac_apply, Set.indicator]
  obtain ⟨A, B, hA, hnorm, hBgap, _, ⟨v0, hv0⟩, _, hcap, hprof, hleast, _⟩ :=
    profile_L2_cap_complete_witness μ hb hsupp hb hmass
  have hedge : profileEdge μ 2 = 1 := by
    have h1 : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
    have hf : profileF μ 2 1 = 1 := by norm_num [μ, profileF, integral_dirac]
    have hex : ∃ s ∈ Ioo 0 2, profileF μ 2 s = 1 := ⟨1, h1, hf⟩
    rw [profileEdge, dite_eq_left hex]
    exact profile_root_unique μ hsupp hex.choose_spec.1 h1 hex.choose_spec.2 hf
  rw [hedge] at hleast
  refine ⟨A, B, hA, ?_⟩
  intro a g
  have ha2 : a 2 = 1 := by
    have h1 := hcap 2 (by norm_num)
    simpa [a, μ, integral_dirac, min_eq_left (show (1 : ℝ) ≤ 2 by norm_num)] using h1
  have hg_eval : ∀ u ∈ Ioc (0 : ℝ) 2, g u = μ.real (Icc u 2) := by
    intro u hu
    let : CompleteSpace (powerThresholdSpace A u) := powerThreshold_complete A hA u
    have hgp : projectionGap B.ker (powerThresholdSpace A u) = Real.sqrt (μ.real (Icc u 2)) := by
      apply le_antisymm
      · refine csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩ ?_
        refine ⟨v0, hv0, ?_⟩
        have h1 := hprof u hu v0.1 v0.2 hv0
        rw [← h1, Real.sqrt_sq (norm_nonneg _)]
      · refine le_csInf ⟨_, v0, hv0, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hprof u hu x.1 x.2 hx
        rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    change (projectionGap B.ker (powerThresholdSpace A u)) ^ 2 = μ.real (Icc u 2)
    rw [hgp, Real.sq_sqrt measureReal_nonneg]
  have hg1 : g 1 = 1 := by
    rw [hg_eval 1 (by norm_num)]
    norm_num [μ, Measure.real, Measure.dirac_apply, Set.indicator]
  have hg2 : g 2 = 0 := by
    rw [hg_eval 2 (by norm_num)]
    norm_num [μ, Measure.real, Measure.dirac_apply, Set.indicator]
  have hcub : cubic 2 2 (a 2) 1 = -1 := by rw [ha2]; norm_num [cubic]
  have hsat : root 2 1 (1 * g 1) = 1 := by
    rw [hg1, one_mul, saturated_root zero_lt_one hb]; norm_num
  have hlt : root 2 2 (a 2) < 1 := by
    rw [ha2]
    apply lt_of_not_ge
    intro h
    have hn := (root_test (t := 2) hb zero_lt_one (by norm_num) zero_le_one (by norm_num)).1.mp h
    norm_num [cubic] at hn
  refine ⟨hnorm, hBgap, ha2, by rw [ha2]; norm_num, hg1, hg2, by rw [hg2, ha2]; norm_num,
    hleast, hcub, by rw [hsat]; exact hlt, hsat⟩

end FullCapCurve

end Saddle
