import Saddle.SupCapScalar

/-! From scalar ordered cap data to actual Hilbert-space resolvents.
The quadratic comparisons use inclusive spectral cuts, even for the zero node.
The last pencil step specializes the proof in Saddle.MultiThreshold. -/
namespace Saddle
open Set ContinuousLinearMap
noncomputable section
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem at_zero_cut (A : H →L[ℝ] H) (hA : A.IsPositive) : powerThresholdSpace A 0 = ⊤ := by
  apply top_unique
  apply powerThreshold_maximal A hA le_rfl
  · simp
  · intro z _; simpa using hA.inner_nonneg_left z

theorem cap_increase_le (A : H →L[ℝ] H) (hA : A.IsPositive) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (x : H) :
    letI := powerThreshold_complete A hA u
    inner ℝ (hilbertCap A hA v x) x - inner ℝ (hilbertCap A hA u x) x ≤
      (v-u)*‖(powerThresholdSpace A u).starProjection x‖^2 := by
  let E := powerThresholdSpace A u
  let : CompleteSpace E := powerThreshold_complete A hA u
  let F := powerThresholdSpace A v
  let : CompleteSpace F := powerThreshold_complete A hA v
  let C := hilbertCap A hA v
  have hv := hu.trans_lt huv
  have inv : ∀ z ∈ E, A z ∈ E := by
    rcases hu.eq_or_lt with h|h
    · have top : E = ⊤ := by unfold E; rw [←h, at_zero_cut A hA]
      simp [top]
    exact (powerThreshold_spec A hA h).2.2
  have inc : F ≤ E := by
    rcases hu.eq_or_lt with h|h
    · unfold E; rw [←h, at_zero_cut A hA]; exact le_top
    exact powerThreshold_antitone A hA h huv.le
  have comm (y : H) : E.starProjection (A y) = A (E.starProjection y) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact inv _ (E.orthogonalProjectionOnto y).property
    · intro z hz
      rw [← map_sub]
      exact (hA.isSymmetric _ _).trans (E.starProjection_inner_eq_zero y _ (inv z hz))
  have h1 : E.starProjection (C x) = C (E.starProjection x) := by
    have hh : E.starProjection (F.starProjection x) = F.starProjection x :=
      Submodule.starProjection_eq_self_iff.mpr (inc (F.orthogonalProjectionOnto x).property)
    change E.starProjection (A (x - F.starProjection x) + v • F.starProjection x) =
      A (E.starProjection x - F.starProjection (E.starProjection x)) +
        v • F.starProjection (E.starProjection x)
    rw [map_add, map_smul, comm, map_sub, hh, nested_proj E F inc]
  have h2 := (split_inner E (C x) x).symm
  rw [h1, ←map_sub] at h2
  have bd := ((hilbertCuts A hA).bounds hA (show v ∈ Ioi 0 from hv)).2
  change inner ℝ (C x) x - inner ℝ (splitCap A E u x) x ≤ (v-u)*‖E.starProjection x‖^2
  rw [h2, split_cap_form A hA E inv, real_inner_self_eq_norm_sq]
  have lo : inner ℝ (C (x-E.starProjection x)) (x-E.starProjection x) ≤
      inner ℝ (A (x-E.starProjection x)) (x-E.starProjection x) := (bd _).1
  have hi : inner ℝ (C (E.starProjection x)) (E.starProjection x) ≤ v * ‖E.starProjection x‖^2 :=
    (bd _).2
  linarith only [lo,hi]

/-- Transfer a right-endpoint quadrature estimate to the cap increments, with
an explicit allowance of one mesh interval for the left endpoint. -/
theorem capSum_operator (A : H →L[ℝ] H) (hA : A.IsPositive)
    {d s δ : ℝ} (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ)
    (x y : H) (hx : ‖x‖ = 1) (hy : d • y + s • A y = x) (n : ℕ) :
    capSum d s δ n (fun u => inner ℝ (hilbertCap A hA u x) x) ≤
      d⁻¹ - inner ℝ y x + s/(d*d)*δ := by
  let t := capGrid δ
  let (i : ℕ) : CompleteSpace (powerThresholdSpace A (t i)) :=
    powerThreshold_complete A hA (t i)
  let m := fun i => ‖(powerThresholdSpace A (t i)).starProjection x‖^2
  have ht (i : ℕ) : 0 < t (i+1) := by
    unfold t; rw [capGrid_step]; exact add_pos_of_nonneg_of_pos (capGrid_nn hδ _) hδ
  obtain ⟨R, _, hL, hb⟩ := many_canonical_thresholds A hA t (capGrid_mono hδ)
    (capGrid_zero _) ht hd hs.le
  have bd := hb x n (fun i => m (i+1)) hx (fun _ _ => le_rfl)
  rw [show R x = y by rw [←hy, hL]] at bd
  let f := fun u => inner ℝ (hilbertCap A hA u x) x
  let w := capWeight d s δ
  have m0 : m 0 = 1 := by
    have htop : powerThresholdSpace A (t 0) = ⊤ := by
      rw [show t 0 = 0 from capGrid_zero _, at_zero_cut A hA]
    have he : (powerThresholdSpace A (t 0)).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
    dsimp only [m]; rw [he,hx,one_pow]
  have aux (k : ℕ) : capSum d s δ k f + w k * δ * m k ≤
      (∑ i ∈ Finset.range k, ((d+s*t i)⁻¹-(d+s*t (i+1))⁻¹)*m (i+1)) + s/(d*d)*δ := by
    induction k with
    | zero =>
      simp only [capSum, Finset.range_zero, Finset.sum_empty, zero_add, m0, mul_one]
      exact mul_le_mul_of_nonneg_right (capWeight_upper hd hs hδ _) hδ.le
    | succ k ih =>
      rw [capSum_step, Finset.sum_range_succ]
      have hstep : t (k+1)-t k=δ := by unfold t; rw [capGrid_step]; ring
      have hc : f (t (k+1))-f (t k) ≤ (t (k+1)-t k)*m k :=
        cap_increase_le A hA (capGrid_nn hδ k) (by linarith only [hstep,hδ]) x
      rw [hstep] at hc
      have hcd : w k * (f (t (k+1))-f (t k)) ≤ w k * δ * m k := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hc (capWeight_nn hd hs hδ _)
      have hrem : w (k+1) * δ * m (k+1) ≤ ((d+s*t k)⁻¹-(d+s*t (k+1))⁻¹)*m (k+1) := by
        rw [←capWeight_drop hd hs hδ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (capWeight_anti hd hs hδ (Nat.le_succ k)) hδ.le) (sq_nonneg _)
      dsimp only [w,t] at *
      linarith only [hcd, hrem, ih]
  have rem : 0 ≤ w n * δ * m n := mul_nonneg (mul_nonneg (capWeight_nn hd hs hδ _) hδ.le)
    (sq_nonneg _)
  change capSum d s δ n f ≤ _
  linarith only [aux n,rem,bd]

/-- Scalar bound used for either a discrete sum or a full measure. -/
def CapTest (M d s : ℝ) (a : ℝ → ℝ) (c : ℝ) : Prop :=
  a 0 = 0 ∧ ∀ (δ : ℝ), 0 < δ → ∀ n : ℕ, capGrid δ n = M →
    d⁻¹ - c ≤ capSum d s δ n a + s/(d*d)*δ

theorem cap_order_form (A : H →L[ℝ] H) (ha : A.IsPositive) (x y : H)
    {M d s c : ℝ} (hM : 0 < M) (hd : 0 < d) (hs : 0 < s) (a : ℝ → ℝ)
    (h : CapTest M d s a c)
    (hx : ‖x‖ = 1) (hy : d • y + s • A y = x)
    (hae : ∀ t ∈ Ioc 0 M, a t ≤ inner ℝ (hilbertCap A ha t x) x) :
    inner ℝ y x ≤ c := by
  let g := fun u => inner ℝ (hilbertCap A ha u x) x
  have hzero : a 0 = g 0 := by
    let E := powerThresholdSpace A 0
    let : CompleteSpace E := powerThreshold_complete A ha 0
    have he : E.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (by unfold E; rw [at_zero_cut A ha]; trivial)
    change a 0 = inner ℝ (A (x-E.starProjection x) + (0:ℝ) • E.starProjection x) x
    rw [he,h.1]; simp
  by_contra! hgap
  let D := inner ℝ y x - c
  have hD : 0 < D := sub_pos.mpr hgap
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (s/(d*d)) * M / D)
  have hnpos : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let δ := M / n
  have hδ : 0 < δ := div_pos hM hnpos
  have hgr : capGrid δ n = M := by unfold capGrid δ; field_simp
  have hbudget : 2 * (s/(d*d)) * δ < D := by
    rw [show δ=M/n from rfl, ←mul_div_assoc, div_lt_iff₀ hnpos, mul_comm D]
    exact (div_lt_iff₀ hD).mp hn
  have low := h.2 δ hδ n hgr
  have high : capSum d s δ n g ≤ d⁻¹-inner ℝ y x + s/(d*d)*δ :=
    capSum_operator A ha hd hs hδ x y hx hy n
  have mid : capSum d s δ n a ≤ capSum d s δ n g := by
    apply capSum_order hd hs hδ n _ _ hzero
    intro i hi
    rcases (capGrid_nn hδ i).eq_or_lt with h0|h0
    · rw [←h0, hzero]
    exact hae _ ⟨h0,(capGrid_mono hδ hi).trans_eq hgr⟩
  unfold D at hbudget
  linarith only [low,mid,high,hbudget]

/-- Exclusion on an arbitrary real Hilbert pair. The input is a lower curve for
the actual caps and a scalar quadrature estimate. -/
theorem cap_test_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (x₀ : B.ker) (hx₀ : ‖x₀‖ = 1) {M b s c : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hs : 0 < s) (hsb : s < b) (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (a : ℝ → ℝ) (htest : CapTest M (b^2-s^2) s a c)
    (hdata : ∀ t ∈ Ioc 0 M, a t ≤ rayleighLower (hilbertCap A ha t) B.ker)
    (hbc : b ^ 2 * c < 1) : s ∉ spectrum ℝ (block A B) := by
  have hd : 0 < b ^ 2 - s ^ 2 := by nlinarith
  obtain ⟨R,hR,_⟩ := shifted_positive_inverse A ha hd hs.le
  have hR_bound : ∀ n ∈ B.ker, inner ℝ (R n) n ≤ c * ‖n‖ ^ 2 := by
    intro n hn
    by_cases hnz : n = 0
    · simp [hnz]
    have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hnz
    let u : H := ‖n‖⁻¹ • n
    have hun : u ∈ B.ker := B.ker.smul_mem _ hn
    have hunorm : ‖u‖ = 1 := by simp [u, norm_smul, hnpos.ne']
    have hu_bd := cap_order_form A ha u (R u) hM hd hs a htest hunorm (hR u)
      (fun t ht => (hdata t ht).trans ((rayleigh_lower_glb _ B.ker x₀ hx₀).1
        ⟨⟨u,hun⟩,hunorm,rfl⟩))
    have hscale : inner ℝ (R u) u = (‖n‖⁻¹) ^ 2 * inner ℝ (R n) n := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hscale] at hu_bd
    have hmul := mul_le_mul_of_nonneg_left hu_bd (sq_nonneg ‖n‖)
    have hcancel : ‖n‖ ^ 2 * ((‖n‖⁻¹) ^ 2 * inner ℝ (R n) n) = inner ℝ (R n) n := by
      field_simp [hnpos.ne']
    rw [hcancel] at hmul
    simpa [mul_comm] using hmul
  -- Use positive_pencil from Coercivity / Resolvent via R
  have hT_form : ∀ x : H, (1 - b ^ 2 * c) * (b ^ 2 - s ^ 2) * ‖x‖ ^ 2 ≤
      inner ℝ ((s • A + B.adjoint.comp B - (s ^ 2) • ContinuousLinearMap.id ℝ H) x) x := by
    intro x
    let n : H := B.ker.starProjection x
    let p : H := x - n
    have hn : n ∈ B.ker := (B.ker.orthogonalProjectionOnto x).property
    have hp_mem : p ∈ B.kerᗮ := Submodule.sub_starProjection_mem_orthogonal (K := B.ker) x
    have hB_low : b ^ 2 * ‖p‖ ^ 2 ≤ inner ℝ (B.adjoint (B x)) x := by
      have hBx : B x = B p := by
        have hx : x = p + n := by simp [p]
        have hBn : B n = 0 := hn
        rw [hx, map_add, hBn, add_zero]
      rw [ContinuousLinearMap.adjoint_inner_left, hBx, real_inner_self_eq_norm_sq]
      have hl := hB p hp_mem
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (B p), mul_nonneg hb.le (norm_nonneg p)]) hl]
    have hsplit_norm : ‖p‖ ^ 2 + ‖n‖ ^ 2 = ‖x‖ ^ 2 := by
      have hv := split_inner B.ker x x
      simpa [p, n, real_inner_self_eq_norm_sq] using hv
    let T : H →L[ℝ] H := (b ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ H + s • A
    have hT_sym : ∀ u v : H, inner ℝ (T u) v = inner ℝ u (T v) := by
      intro u v
      change inner ℝ ((b ^ 2 - s ^ 2) • u + s • A u) v = inner ℝ u ((b ^ 2 - s ^ 2) • v + s • A v)
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have hsym : inner ℝ (A u) v = inner ℝ u (A v) := ha.isSymmetric u v
      rw [hsym]
    have hTR : ∀ w, T (R w) = w := fun w => hR w
    have hT_pos : ∀ w, (b ^ 2 - s ^ 2) * ‖w‖ ^ 2 ≤ inner ℝ (T w) w := by
      intro w
      change (b ^ 2 - s ^ 2) * ‖w‖ ^ 2 ≤ inner ℝ ((b ^ 2 - s ^ 2) • w + s • A w) w
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [mul_nonneg hs.le (ha.inner_nonneg_left w)]
    have hxn : inner ℝ x n = ‖n‖ ^ 2 := by
      have hpn : inner ℝ p n = 0 := by
        rw [real_inner_comm]; exact hp_mem n hn
      have hx : x = p + n := by simp [p]
      rw [hx, inner_add_left, hpn, zero_add, real_inner_self_eq_norm_sq]
    have hcs_T : ‖n‖ ^ 2 ≤ c * inner ℝ (T x) x := by
      by_cases hn0 : n = 0
      · simp only [hn0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have hc0 : 0 ≤ c := by
          by_contra! hlt
          have h0_le : 0 ≤ inner ℝ (R x₀) x₀ := by
            have := hT_pos (R x₀)
            rw [hTR] at this
            rw [real_inner_comm]
            exact (mul_nonneg hd.le (sq_nonneg _)).trans this
          have := hR_bound x₀ x₀.property
          have hnorm0 : ‖(x₀ : H)‖ = 1 := hx₀
          rw [hnorm0, one_pow, mul_one] at this
          linarith
        exact mul_nonneg hc0 ((mul_nonneg hd.le (sq_nonneg _)).trans (hT_pos x))
      · have hpos_n : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn0)
        have hquad : ∀ lam : ℝ, 0 ≤ inner ℝ (T x) x - 2 * lam * ‖n‖ ^ 2 + lam ^ 2 * inner ℝ (R n) n := by
          intro lam
          have h0' := (mul_nonneg hd.le (sq_nonneg _)).trans (hT_pos (x - lam • R n))
          have hex : inner ℝ (T (x - lam • R n)) (x - lam • R n) =
              inner ℝ (T x) x - 2 * lam * ‖n‖ ^ 2 + lam ^ 2 * inner ℝ (R n) n := by
            rw [map_sub, map_smul, hTR, inner_sub_left, inner_sub_right, inner_sub_right,
                real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
            have hsym1 : inner ℝ (T x) (R n) = inner ℝ x n := by rw [hT_sym x (R n), hTR]
            have hsym2 : inner ℝ n x = inner ℝ x n := real_inner_comm x n
            have hsym3 : inner ℝ n (R n) = inner ℝ (R n) n := real_inner_comm (R n) n
            rw [hsym1, hsym2, hsym3, hxn]; ring
          linarith
        have hRnn_pos : 0 < inner ℝ (R n) n := by
          have hne : R n ≠ 0 := by intro h0'; have := hTR n; rw [h0', map_zero] at this; exact hn0 this.symm
          have h1 := hT_pos (R n)
          rw [hTR, real_inner_comm] at h1
          exact lt_of_lt_of_le (mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hne))) h1
        have hspec := hquad (‖n‖ ^ 2 / inner ℝ (R n) n)
        have hsimp : inner ℝ (T x) x - 2 * (‖n‖ ^ 2 / inner ℝ (R n) n) * ‖n‖ ^ 2 +
            (‖n‖ ^ 2 / inner ℝ (R n) n) ^ 2 * inner ℝ (R n) n =
            inner ℝ (T x) x - ‖n‖ ^ 4 / inner ℝ (R n) n := by
          field_simp [hRnn_pos.ne']; ring
        rw [hsimp] at hspec
        have hdiv : ‖n‖ ^ 4 ≤ inner ℝ (R n) n * inner ℝ (T x) x := by
          have := (div_le_iff₀ hRnn_pos).mp (by linarith : ‖n‖ ^ 4 / inner ℝ (R n) n ≤ inner ℝ (T x) x)
          linarith
        have hTnonneg : 0 ≤ inner ℝ (T x) x := (mul_nonneg hd.le (sq_nonneg _)).trans (hT_pos x)
        have hmul : ‖n‖ ^ 4 ≤ c * ‖n‖ ^ 2 * inner ℝ (T x) x :=
          hdiv.trans (mul_le_mul_of_nonneg_right (hR_bound n hn) hTnonneg)
        nlinarith [hpos_n]
    -- Now combine: <T x, x> - b^2 ||n||^2 >= (1 - b^2 c) <T x, x> >= (1 - b^2 c)(b^2 - s^2) ||x||^2
    have hcore : (1 - b ^ 2 * c) * (b ^ 2 - s ^ 2) * ‖x‖ ^ 2 ≤ inner ℝ (T x) x - b ^ 2 * ‖n‖ ^ 2 := by
      have h1 : (1 - b ^ 2 * c) * inner ℝ (T x) x ≤ inner ℝ (T x) x - b ^ 2 * ‖n‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hcs_T (sq_nonneg b)]
      have h2 : (1 - b ^ 2 * c) * ((b ^ 2 - s ^ 2) * ‖x‖ ^ 2) ≤ (1 - b ^ 2 * c) * inner ℝ (T x) x :=
        mul_le_mul_of_nonneg_left (hT_pos x) (by linarith)
      linarith
    -- Relate inner(T x, x) - b^2 ||n||^2 to inner((s A + B*B - s^2 I) x, x):
    have hdiff : inner ℝ (T x) x - b ^ 2 * ‖n‖ ^ 2 =
        s * inner ℝ (A x) x + b ^ 2 * ‖p‖ ^ 2 - s ^ 2 * ‖x‖ ^ 2 := by
      change inner ℝ ((b ^ 2 - s ^ 2) • x + s • A x) x - b ^ 2 * ‖n‖ ^ 2 = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [hsplit_norm]
    have hpencil : inner ℝ ((s • A + B.adjoint.comp B - (s ^ 2) • ContinuousLinearMap.id ℝ H) x) x =
        s * inner ℝ (A x) x + inner ℝ (B.adjoint (B x)) x - s ^ 2 * ‖x‖ ^ 2 := by
      change inner ℝ (s • A x + B.adjoint (B x) - (s ^ 2) • x) x = _
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hcore, hdiff, hpencil, hB_low]
  have hmargin : 0 < (1 - b ^ 2 * c) * (b ^ 2 - s ^ 2) := mul_pos (by linarith) hd
  exact (spectrum_iff_pencil A B hs.ne').mpr (coercive_bijective _ hmargin hT_form)

end
end Saddle
