import Saddle.Exact
import Saddle.Edge
import Saddle.Negative
import Saddle.Applications

namespace Saddle

/-! ### 1. Opening 2x2 coupled motivating example
A_ε = diag(ε, 1), B = (1, -1) / sqrt(2), 0 <= ε < 1.
The one-angle bound is ε (collapsing to 0), whereas every positive eigenvalue
strictly exceeds 2/5 uniformly down to the singular limit ε = 0. -/

noncomputable def openingMatrix (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ε, 0, (Real.sqrt 2)⁻¹;
     0, 1, -(Real.sqrt 2)⁻¹;
     (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]

theorem opening_det (ε s : ℝ) :
    Matrix.det (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) s - openingMatrix ε) =
      s ^ 3 - (1 + ε) * s ^ 2 - (1 - ε) * s + (1 + ε) / 2 := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [Matrix.det_fin_three]
  simp [openingMatrix, Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  ring_nf
  rw [hsq]
  ring

theorem opening_uniform_lower_two_fifths {ε s : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    (hs : 0 < s) (hmem : s ∈ spectrum ℝ (openingMatrix ε)) :
    (2 : ℝ) / 5 < s := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, opening_det, isUnit_iff_ne_zero, not_ne_iff] at hmem
  by_contra! hle
  have h1 : (1 : ℝ) / 250 ≤ s ^ 3 - s ^ 2 - s + 1 / 2 := by
    have hfac : s ^ 3 - s ^ 2 - s + 1 / 2 - 1 / 250 =
        (2 / 5 - s) * (1 + (2 / 5 + s) - (s ^ 2 + (2 / 5) * s + (2 / 5) ^ 2)) := by ring
    have hpos1 : 0 ≤ 2 / 5 - s := by linarith
    have hpos2 : 0 < 1 + (2 / 5 + s) - (s ^ 2 + (2 / 5) * s + (2 / 5) ^ 2) := by nlinarith
    nlinarith [mul_nonneg hpos1 hpos2.le]
  have h2 : 0 ≤ ε * (1 / 2 + s - s ^ 2) := mul_nonneg hε0 (by nlinarith)
  nlinarith

theorem opening_one_angle_collapses {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    root 1 ε ε = ε := by
  rw [saturated_root hε0 zero_lt_one, min_eq_left hε1]

/-! ### 2. Rescaled 3x3 full-pseudoinverse strict separation witness
A = diag(0, 1, 4), v = (1, 1, 1)^T / sqrt(3), B = 2 sqrt(3) P_{v^⊥} (b = 2 sqrt(3), b^2 = 12).
Classical negative gap d_- = 2 exactly.
Every capped cubic satisfies p_{u, (1+u)/3}(4/3) = 20u/9 - 260/27 <= -20/27 < 0,
so r_cap < 4/3, whereas F_4(4/3) = 20817/20930 < 1, so ell_4 > 4/3.
Hence both signed spectral gaps exceed 4/3 and ||K†|| < 3/4, which no capped cubic certifies. -/

theorem rescaled_b_sq : (2 * Real.sqrt 3) ^ 2 = 12 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

theorem rescaled_neg_endpoint_eq_two :
    2 * (2 * Real.sqrt 3) ^ 2 / (Real.sqrt (4 ^ 2 + 4 * (2 * Real.sqrt 3) ^ 2) + 4) = 2 := by
  rw [rescaled_b_sq]
  have hsqrt : Real.sqrt (4 ^ 2 + 4 * (12 : ℝ)) = 8 := by
    rw [show (4 : ℝ) ^ 2 + 4 * 12 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

theorem rescaled_cap_cubic_at_four_thirds {u : ℝ} (_hu1 : 1 ≤ u) (hu4 : u ≤ 4) :
    cubic (2 * Real.sqrt 3) u ((1 + u) / 3) (4 / 3) = 20 / 9 * u - 260 / 27 ∧
    cubic (2 * Real.sqrt 3) u ((1 + u) / 3) (4 / 3) ≤ -20 / 27 := by
  unfold cubic
  rw [rescaled_b_sq]
  constructor <;> linarith

theorem rescaled_all_caps_below_four_thirds {u : ℝ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) :
    root (2 * Real.sqrt 3) u ((1 + u) / 3) < 4 / 3 := by
  have hb : 0 < 2 * Real.sqrt 3 := by positivity
  have hc : 0 < (1 + u) / 3 := by linarith
  have hcu : (1 + u) / 3 ≤ u := by linarith
  have hneg : cubic (2 * Real.sqrt 3) u ((1 + u) / 3) (4 / 3) < 0 := by
    linarith [(rescaled_cap_cubic_at_four_thirds hu1 hu4).2]
  have hrt := root_spec hb hc hcu
  by_contra! hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [heq] at hneg; linarith [hrt.2]
  · have hdec' := cubic_decreases (b := 2 * Real.sqrt 3) (t := u) (c := (1 + u) / 3)
      (show 0 ≤ (4 : ℝ) / 3 by norm_num) hlt (hrt.1.2.trans (min_le_left _ _)) (hrt.1.2.trans (min_le_right _ _))
    linarith [hrt.2]

theorem rescaled_two_threshold_at_four_thirds :
    envelope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) (4 / 3) = 20817 / 20930 ∧
    envelope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) (4 / 3) < 1 := by
  unfold envelope
  rw [rescaled_b_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  constructor <;> norm_num

theorem rescaled_two_threshold_above_four_thirds :
    (4 : ℝ) / 3 < edge (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) := by
  have hb : 0 < 2 * Real.sqrt 3 := by positivity
  have hb43 : (4 : ℝ) / 3 < 2 * Real.sqrt 3 := by
    have : ((4 : ℝ) / 3) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by rw [rescaled_b_sq]; norm_num
    nlinarith [hb]
  have hk : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hk1 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hj : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
  have hjk : Real.sqrt (1 / 3) ≤ Real.sqrt (2 / 3) := Real.sqrt_le_sqrt (by norm_num)
  by_contra! hle
  set e := edge (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3))
  have hepos : 0 < e := (edge_positive hb).1
  have heb : e < 2 * Real.sqrt 3 := hle.trans_lt hb43
  have hroot : envelope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) e = 1 := by
    classical
    have hex : ∃ s : ℝ, (0 < s ∧ s < 2 * Real.sqrt 3) ∧
        envelope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) s = 1 := by
      by_contra hnone
      have he_eq : e = 2 * Real.sqrt 3 := by dsimp [e, edge]; exact dite_eq_right hnone
      linarith
    have he_eq : e = hex.choose := by dsimp [e, edge]; exact dite_eq_left hex
    rw [he_eq]; exact hex.choose_spec.2
  have hF43 := rescaled_two_threshold_at_four_thirds.2
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hroot; linarith
  · rw [envelope_identity _ _ hepos.le heb (by norm_num) (by norm_num)] at hroot
    rw [envelope_identity _ _ (by norm_num) hb43 (by norm_num) (by norm_num)] at hF43
    have hs1 : slope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) e = 0 := by
      rcases mul_eq_zero.mp (show e * slope (2 * Real.sqrt 3) 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) e = 0 by linarith) with h | h
      · linarith
      · exact h
    have hs2 := slope_strict (b := 2 * Real.sqrt 3) (m := 1) (t := 4) (by norm_num) (by norm_num)
      hj hjk hk1 hepos.le hlt hb43
    nlinarith

/-- Full two-sided pseudoinverse separation: both signed endpoints exceed 4/3,
so max(ell_4⁻¹, d_-⁻¹) < 3/4, whereas every cap yields root⁻¹ > 3/4. -/
theorem rescaled_pseudoinverse_strict_separation :
    let b := 2 * Real.sqrt 3
    let ell := edge b 1 4 (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3))
    let dm := 2 * b ^ 2 / (Real.sqrt (4 ^ 2 + 4 * b ^ 2) + 4)
    dm = 2 ∧
    max ell⁻¹ dm⁻¹ < 3 / 4 ∧
    (∀ u : ℝ, 1 ≤ u → u ≤ 4 → (3 : ℝ) / 4 < (root b u ((1 + u) / 3))⁻¹) := by
  intro b ell dm
  have hdm : dm = 2 := rescaled_neg_endpoint_eq_two
  have hell : (4 : ℝ) / 3 < ell := rescaled_two_threshold_above_four_thirds
  have h1 : ell⁻¹ < 3 / 4 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have h2 : dm⁻¹ < 3 / 4 := by rw [hdm]; norm_num
  refine ⟨hdm, max_lt h1 h2, ?_⟩
  intro u hu1 hu4
  have hrlt := rescaled_all_caps_below_four_thirds hu1 hu4
  have hrpos : 0 < root b u ((1 + u) / 3) :=
    (root_spec (show (0 : ℝ) < b by dsimp [b]; positivity) (by linarith) (by linarith)).1.1
  rw [lt_inv_comm₀ (by norm_num) hrpos]
  norm_num; linarith

/-! ### 3. Direct universal Herzog–Mach bound and non-cap comparison witness on Section 4.3
For A = diag(0, 1, 4) and v = (1, 1, 1)^T / √3 (α = (Av, v) = 5/3):
1. Every admissible Herzog–Mach splitting 0 ≤ C ≤ A, C ≤ tI satisfies c = (Cv, v) ≤ min(t, 5/3),
   and its quartic q_HM(b, t, c; s) = t² s² + 2 s³ (c - s) + (s² - b²)(c - s)² has a positive root
   strictly below 3/5 (at b = 1) and strictly below 4/3 (at b² = 12), hence strictly below ℓ₄.
2. Because the Loewner order is not a lattice, the explicit rational non-cap comparison matrix
   C = diag(0, [[1/2, 3/4], [3/4, 11/4]]) obeys 0 ≤ C ≤ A and C ≤ 3I, yet (Cv, v) = 19/12 > 4/3 = α₃,
   giving Lemma 3.1 cubic roots > 3/5 (at b = 1) and > 4/3 (at b² = 12), beating every spectral cap. -/

/-- Herzog–Mach quartic polynomial `t² s² + 2 s³ (c - s) + (s² - b²)(c - s)²`
(negative at `s = 0`, positive at `s = min(c, b)`). -/
def hmQuartic (b t c s : ℝ) : ℝ :=
  t ^ 2 * s ^ 2 + 2 * s ^ 3 * (c - s) + (s ^ 2 - b ^ 2) * (c - s) ^ 2

/-- Strict monotonicity of the normalized Herzog–Mach ratio
`hmQuartic b t c s / (c - s)² + b² = t² (s/(c-s))² + 2 s³/(c-s) + s²` on `(0, c)`. -/
lemma hmQuartic_ratio_strictMono {b t c s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hs₂ : s₂ < c) :
    hmQuartic b t c s₁ / (c - s₁) ^ 2 < hmQuartic b t c s₂ / (c - s₂) ^ 2 := by
  have hr₁ : 0 < c - s₁ := sub_pos.mpr (h12.trans hs₂)
  have hr₂ : 0 < c - s₂ := sub_pos.mpr hs₂
  have h1 : hmQuartic b t c s₁ / (c - s₁) ^ 2 =
      t ^ 2 * (s₁ / (c - s₁)) ^ 2 + 2 * s₁ ^ 3 / (c - s₁) + s₁ ^ 2 - b ^ 2 := by
    unfold hmQuartic; field_simp [hr₁.ne']; ring
  have h2 : hmQuartic b t c s₂ / (c - s₂) ^ 2 =
      t ^ 2 * (s₂ / (c - s₂)) ^ 2 + 2 * s₂ ^ 3 / (c - s₂) + s₂ ^ 2 - b ^ 2 := by
    unfold hmQuartic; field_simp [hr₂.ne']; ring
  rw [h1, h2]
  have hq : s₁ / (c - s₁) < s₂ / (c - s₂) := by
    rw [div_lt_div_iff₀ hr₁ hr₂]; nlinarith
  have hq0 : 0 ≤ s₁ / (c - s₁) := div_nonneg hs₁.le hr₁.le
  have hq2 : (s₁ / (c - s₁)) ^ 2 ≤ (s₂ / (c - s₂)) ^ 2 := by nlinarith
  have hterm1 : t ^ 2 * (s₁ / (c - s₁)) ^ 2 ≤ t ^ 2 * (s₂ / (c - s₂)) ^ 2 :=
    mul_le_mul_of_nonneg_left hq2 (sq_nonneg t)
  have hterm2 : 2 * s₁ ^ 3 / (c - s₁) < 2 * s₂ ^ 3 / (c - s₂) := by
    rw [div_lt_div_iff₀ hr₁ hr₂]
    have hcube : s₁ ^ 3 < s₂ ^ 3 := pow_lt_pow_left₀ h12 hs₁.le (by norm_num)
    have hcr : c - s₂ < c - s₁ := by linarith
    nlinarith [pow_pos hs₁ 3]
  have hterm3 : s₁ ^ 2 < s₂ ^ 2 := by nlinarith
  linarith

theorem sec43_hm_universal_lt_three_fifths {t c : ℝ} (hc : 0 < c) (hct : c ≤ t)
    (hca : c ≤ 5 / 3) :
    (∃! r : ℝ, 0 < r ∧ r < c ∧ hmQuartic 1 t c r = 0) ∧
    (∀ r : ℝ, 0 < r → r < c → hmQuartic 1 t c r = 0 → r < min c 1 ∧ r < 3 / 5) := by
  have hcont : Continuous (hmQuartic 1 t c) := by unfold hmQuartic; fun_prop
  have h0 : hmQuartic 1 t c 0 < 0 := by
    unfold hmQuartic; nlinarith [sq_pos_of_pos hc]
  have huniq : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < c → hmQuartic 1 t c r₁ = 0 →
      0 < r₂ → r₂ < c → hmQuartic 1 t c r₂ = 0 → r₁ = r₂ := by
    intro r₁ r₂ h10 h1c hz1 h20 h2c hz2
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have hsm := hmQuartic_ratio_strictMono (b := 1) (t := t) h10 hlt h2c
      rw [hz1, hz2, zero_div, zero_div] at hsm; linarith
    · exact heq
    · have hsm := hmQuartic_ratio_strictMono (b := 1) (t := t) h20 hgt h1c
      rw [hz1, hz2, zero_div, zero_div] at hsm; linarith
  by_cases hle : c ≤ 3 / 5
  · have hc_pos : hmQuartic 1 t c c > 0 := by
      unfold hmQuartic
      have ht : 0 < t := lt_of_lt_of_le hc hct
      nlinarith [sq_pos_of_pos ht, sq_pos_of_pos hc]
    obtain ⟨r, ⟨hr0, hrc⟩, hz⟩ :=
      intermediate_value_Icc hc.le hcont.continuousOn ⟨h0.le, hc_pos.le⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun he => by rw [← he] at hz; linarith)
    have hr_ltc : r < c := lt_of_le_of_ne hrc (fun he => by rw [he] at hz; linarith)
    refine ⟨⟨r, ⟨hr_pos, hr_ltc, hz⟩, fun s ⟨hs0, hsc, hsz⟩ => huniq s r hs0 hsc hsz hr_pos hr_ltc hz⟩, ?_⟩
    intro s hs0 hsc _
    exact ⟨lt_min hsc (lt_of_lt_of_le hsc (by linarith)), lt_of_lt_of_le hsc hle⟩
  · push Not at hle
    have hpos35 : 0 < hmQuartic 1 t c (3 / 5) := by
      set x : ℝ := c - 3 / 5
      have hx0 : 0 < x := sub_pos.mpr hle
      have hx1 : x ≤ 16 / 15 := by dsimp [x]; linarith
      have ht2 : c ^ 2 ≤ t ^ 2 := by nlinarith
      have hquad : 0 < (-7 / 25 : ℝ) * x ^ 2 + (108 / 125) * x + 81 / 625 := by
        have hconc : (0 : ℝ) ≤ x * (16 / 15 - x) := mul_nonneg hx0.le (sub_nonneg.mpr hx1)
        nlinarith
      unfold hmQuartic
      have hrew : c ^ 2 * (3 / 5 : ℝ) ^ 2 + 2 * (3 / 5) ^ 3 * (c - 3 / 5) +
          ((3 / 5) ^ 2 - 1 ^ 2) * (c - 3 / 5) ^ 2 =
          (-7 / 25 : ℝ) * x ^ 2 + (108 / 125) * x + 81 / 625 := by
        dsimp [x]; ring
      nlinarith
    obtain ⟨r, ⟨hr0, hr35⟩, hz⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 5) hcont.continuousOn ⟨h0.le, hpos35.le⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun he => by rw [← he] at hz; linarith)
    have hr_lt : r < 3 / 5 := lt_of_le_of_ne hr35 (fun he => by rw [he] at hz; linarith)
    have hr_ltc : r < c := hr_lt.trans hle
    refine ⟨⟨r, ⟨hr_pos, hr_ltc, hz⟩, fun s ⟨hs0, hsc, hsz⟩ => huniq s r hs0 hsc hsz hr_pos hr_ltc hz⟩, ?_⟩
    intro s hs0 hsc hsz
    have hsr : s = r := huniq s r hs0 hsc hsz hr_pos hr_ltc hz
    rw [hsr]
    exact ⟨lt_min hr_ltc (by linarith), hr_lt⟩

theorem sec43_hm_universal_lt_four_thirds {t c : ℝ} (hc : 0 < c) (hct : c ≤ t)
    (hca : c ≤ 5 / 3) :
    (∃! r : ℝ, 0 < r ∧ r < c ∧ hmQuartic (2 * Real.sqrt 3) t c r = 0) ∧
    (∀ r : ℝ, 0 < r → r < c → hmQuartic (2 * Real.sqrt 3) t c r = 0 →
      r < min c (2 * Real.sqrt 3) ∧ r < 4 / 3) := by
  have hb_gt : (4 : ℝ) / 3 < 2 * Real.sqrt 3 := by
    have : ((4 : ℝ) / 3) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by rw [rescaled_b_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hcont : Continuous (hmQuartic (2 * Real.sqrt 3) t c) := by unfold hmQuartic; fun_prop
  have h0 : hmQuartic (2 * Real.sqrt 3) t c 0 < 0 := by
    unfold hmQuartic; rw [rescaled_b_sq]; nlinarith [sq_pos_of_pos hc]
  have huniq : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < c → hmQuartic (2 * Real.sqrt 3) t c r₁ = 0 →
      0 < r₂ → r₂ < c → hmQuartic (2 * Real.sqrt 3) t c r₂ = 0 → r₁ = r₂ := by
    intro r₁ r₂ h10 h1c hz1 h20 h2c hz2
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have hsm := hmQuartic_ratio_strictMono (b := 2 * Real.sqrt 3) (t := t) h10 hlt h2c
      rw [hz1, hz2, zero_div, zero_div] at hsm; linarith
    · exact heq
    · have hsm := hmQuartic_ratio_strictMono (b := 2 * Real.sqrt 3) (t := t) h20 hgt h1c
      rw [hz1, hz2, zero_div, zero_div] at hsm; linarith
  by_cases hle : c ≤ 4 / 3
  · have hc_pos : hmQuartic (2 * Real.sqrt 3) t c c > 0 := by
      unfold hmQuartic
      have ht : 0 < t := lt_of_lt_of_le hc hct
      nlinarith [sq_pos_of_pos ht, sq_pos_of_pos hc]
    obtain ⟨r, ⟨hr0, hrc⟩, hz⟩ :=
      intermediate_value_Icc hc.le hcont.continuousOn ⟨h0.le, hc_pos.le⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun he => by rw [← he] at hz; linarith)
    have hr_ltc : r < c := lt_of_le_of_ne hrc (fun he => by rw [he] at hz; linarith)
    refine ⟨⟨r, ⟨hr_pos, hr_ltc, hz⟩, fun s ⟨hs0, hsc, hsz⟩ => huniq s r hs0 hsc hsz hr_pos hr_ltc hz⟩, ?_⟩
    intro s hs0 hsc _
    exact ⟨lt_min hsc (lt_of_lt_of_le hsc (hle.trans hb_gt.le)), lt_of_lt_of_le hsc hle⟩
  · push Not at hle
    have hpos43 : 0 < hmQuartic (2 * Real.sqrt 3) t c (4 / 3) := by
      set x : ℝ := c - 4 / 3
      have hx0 : 0 < x := sub_pos.mpr hle
      have hx1 : x ≤ 1 / 3 := by dsimp [x]; linarith
      have ht2 : c ^ 2 ≤ t ^ 2 := by nlinarith
      have hquad : 0 < (-76 / 9 : ℝ) * x ^ 2 + (256 / 27) * x + 256 / 81 := by
        have hconc : (0 : ℝ) ≤ x * (1 / 3 - x) := mul_nonneg hx0.le (sub_nonneg.mpr hx1)
        nlinarith
      unfold hmQuartic
      rw [rescaled_b_sq]
      have hrew : c ^ 2 * (4 / 3 : ℝ) ^ 2 + 2 * (4 / 3) ^ 3 * (c - 4 / 3) +
          ((4 / 3) ^ 2 - 12) * (c - 4 / 3) ^ 2 =
          (-76 / 9 : ℝ) * x ^ 2 + (256 / 27) * x + 256 / 81 := by
        dsimp [x]; ring
      nlinarith
    obtain ⟨r, ⟨hr0, hr43⟩, hz⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 3) hcont.continuousOn ⟨h0.le, hpos43.le⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun he => by rw [← he] at hz; linarith)
    have hr_lt : r < 4 / 3 := lt_of_le_of_ne hr43 (fun he => by rw [he] at hz; linarith)
    have hr_ltc : r < c := hr_lt.trans hle
    refine ⟨⟨r, ⟨hr_pos, hr_ltc, hz⟩, fun s ⟨hs0, hsc, hsz⟩ => huniq s r hs0 hsc hsz hr_pos hr_ltc hz⟩, ?_⟩
    intro s hs0 hsc hsz
    have hsr : s = r := huniq s r hs0 hsc hsz hr_pos hr_ltc hz
    rw [hsr]
    exact ⟨lt_min hr_ltc (hr_lt.trans hb_gt), hr_lt⟩

/-- Explicit rational non-cap comparison matrix `C = diag(0, [[1/2, 3/4], [3/4, 11/4]])` on `ℝ³`:
satisfies `0 ≤ C ≤ diag(0, 1, 4)` and `C ≤ 3 I`, yet `(C v, v) = 19/12 > 4/3 = α₃` for
`v = (1, 1, 1)^T / √3` (showing `C ≰ A₃`), and Lemma 3.1's cubic root `r(3, 19/12)` exceeds
`3/5 > r_cap` at `b = 1` and `4/3 > r_cap` at `b² = 12`. -/
theorem sec43_noncap_matrix_witness :
    let qA : ℝ × ℝ × ℝ → ℝ := fun x => x.2.1 ^ 2 + 4 * x.2.2 ^ 2
    let qC : ℝ × ℝ × ℝ → ℝ := fun x =>
      (1 / 2 : ℝ) * x.2.1 ^ 2 + (3 / 2) * x.2.1 * x.2.2 + (11 / 4) * x.2.2 ^ 2
    (∀ x, 0 ≤ qC x ∧ qC x ≤ qA x ∧ qC x ≤ 3 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ∧
    qC ((Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹) = 19 / 12 ∧
    (4 / 3 : ℝ) < 19 / 12 ∧
    cubic 1 3 (19 / 12) (3 / 5) = 179 / 1500 ∧
    (3 / 5 : ℝ) < root 1 3 (19 / 12) ∧
    cubic (2 * Real.sqrt 3) 3 (19 / 12) (4 / 3) = 1 / 27 ∧
    (4 / 3 : ℝ) < root (2 * Real.sqrt 3) 3 (19 / 12) := by
  intro qA qC
  have hforms : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ qC x ∧ qC x ≤ qA x ∧ qC x ≤ 3 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) := by
    intro ⟨x0, x1, x2⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [qC]
      have h : (1 / 2 : ℝ) * x1 ^ 2 + (3 / 2) * x1 * x2 + (11 / 4) * x2 ^ 2 =
          (1 / 2) * (x1 + (3 / 2) * x2) ^ 2 + (13 / 8) * x2 ^ 2 := by ring
      rw [h]; positivity
    · dsimp only [qA, qC]
      have h : (x1 ^ 2 + 4 * x2 ^ 2) -
          ((1 / 2 : ℝ) * x1 ^ 2 + (3 / 2) * x1 * x2 + (11 / 4) * x2 ^ 2) =
          (1 / 2) * (x1 - (3 / 2) * x2) ^ 2 + (1 / 8) * x2 ^ 2 := by ring
      linarith [sq_nonneg (x1 - (3 / 2 : ℝ) * x2), sq_nonneg x2]
    · dsimp only [qC]
      have h : 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) -
          ((1 / 2 : ℝ) * x1 ^ 2 + (3 / 2) * x1 * x2 + (11 / 4) * x2 ^ 2) =
          3 * x0 ^ 2 + (1 / 4) * (x2 - 3 * x1) ^ 2 + (1 / 4) * x1 ^ 2 := by ring
      linarith [sq_nonneg x0, sq_nonneg (x2 - 3 * x1), sq_nonneg x1]
  have hsq3 : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have hv : qC ((Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹) = 19 / 12 := by
    dsimp only [qC]
    have hmul : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by rw [← sq, hsq3]
    rw [hsq3, mul_assoc, hmul]; norm_num
  have hcub1 : cubic 1 3 (19 / 12) (3 / 5) = 179 / 1500 := by unfold cubic; norm_num
  have hrt1 : (3 / 5 : ℝ) < root 1 3 (19 / 12) := by
    refine (root_test zero_lt_one (by norm_num : (0 : ℝ) < 19 / 12) (by norm_num : (19 / 12 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) ≤ min 3 1)).2.mpr ?_
    rw [hcub1]; norm_num
  have hcub12 : cubic (2 * Real.sqrt 3) 3 (19 / 12) (4 / 3) = 1 / 27 := by
    unfold cubic; rw [rescaled_b_sq]; norm_num
  have hb12 : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  have hb_gt43 : (4 / 3 : ℝ) ≤ 2 * Real.sqrt 3 := by
    have : ((4 : ℝ) / 3) ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by rw [rescaled_b_sq]; norm_num
    nlinarith [hb12]
  have hrt12 : (4 / 3 : ℝ) < root (2 * Real.sqrt 3) 3 (19 / 12) := by
    refine (root_test hb12 (by norm_num : (0 : ℝ) < 19 / 12) (by norm_num : (19 / 12 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 4 / 3) (le_min (by norm_num) hb_gt43)).2.mpr ?_
    rw [hcub12]; norm_num
  exact ⟨hforms, hv, by norm_num, hcub1, hrt1, hcub12, hrt12⟩

end Saddle
