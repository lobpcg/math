import Saddle.ManyThresholds
import Saddle.Witness
import Saddle.Angle

namespace Saddle
open ContinuousLinearMap BigOperators

/-- Spectral mass weight on the i-th threshold level. -/
def multiWeight (κ : ℕ → ℝ) (i : ℕ) : ℝ := κ i ^ 2 - κ (i + 1) ^ 2

/-- Slope function for the k-threshold positive resolvent equation. -/
noncomputable def multiSlope (b : ℝ) (k : ℕ) (t κ : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), multiWeight κ i * slopeTerm b (t i) s

/-- Scalar resolvent envelope F_{t_1,...,t_k}(s) for k thresholds. -/
noncomputable def multiEnvelope (b : ℝ) (k : ℕ) (t κ : ℕ → ℝ) (s : ℝ) : ℝ :=
  b ^ 2 * ∑ i ∈ Finset.range (k + 1), multiWeight κ i / (b ^ 2 + s * t i - s ^ 2)

/-- Sharp k-threshold positive spectral endpoint ell_{t_1,...,t_k}. -/
noncomputable def multiEdge (b : ℝ) (k : ℕ) (t κ : ℕ → ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, (0 < s ∧ s < b) ∧ multiEnvelope b k t κ s = 1 then h.choose else b

theorem multiWeight_nonneg {κ : ℕ → ℝ} (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i) (i : ℕ) :
    0 ≤ multiWeight κ i := by
  unfold multiWeight
  have hle : κ (i + 1) ≤ κ i := hanti (Nat.le_succ i)
  nlinarith [hnonneg i, hnonneg (i + 1)]

theorem multiWeight_sum {κ : ℕ → ℝ} (k : ℕ) (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) :
    ∑ i ∈ Finset.range (k + 1), multiWeight κ i = 1 := by
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, (κ i ^ 2 - κ (i + 1) ^ 2) = κ 0 ^ 2 - κ n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h := htel (k + 1)
  simpa [multiWeight, h0, hend] using h

theorem multiWeight_tail_sum {κ : ℕ → ℝ} (k j : ℕ) (hj : j ≤ k + 1) (hend : κ (k + 1) = 0) :
    ∑ i ∈ Finset.Ico j (k + 1), multiWeight κ i = κ j ^ 2 := by
  have htel : ∀ n : ℕ, j ≤ n →
      ∑ i ∈ Finset.Ico j n, (κ i ^ 2 - κ (i + 1) ^ 2) = κ j ^ 2 - κ n ^ 2 := by
    intro n hjn
    induction n with
    | zero =>
      have : j = 0 := Nat.le_zero.mp hjn
      subst this; simp
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
      · simp
      · have hle : j ≤ n := Nat.le_of_lt_succ hlt
        rw [Finset.sum_Ico_succ_top hle, ih hle]
        ring
  simpa [multiWeight, hend] using htel (k + 1) hj

theorem multiEnvelope_identity {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ} {s : ℝ}
    (ht : ∀ i, 0 ≤ t i) (h0 : κ 0 = 1) (hend : κ (k + 1) = 0)
    (hs : 0 ≤ s) (hsb : s < b) :
    multiEnvelope b k t κ s = 1 + s * multiSlope b k t κ s := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      b ^ 2 * (multiWeight κ i / (b ^ 2 + s * t i - s ^ 2)) =
      multiWeight κ i + s * (multiWeight κ i * slopeTerm b (t i) s) := by
    intro i _
    have hd := (denom_pos hs hsb (ht i)).ne'
    unfold slopeTerm
    field_simp
    ring
  calc
    multiEnvelope b k t κ s
      = ∑ i ∈ Finset.range (k + 1), b ^ 2 * (multiWeight κ i / (b ^ 2 + s * t i - s ^ 2)) := by
          unfold multiEnvelope; rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (k + 1), (multiWeight κ i + s * (multiWeight κ i * slopeTerm b (t i) s)) :=
          Finset.sum_congr rfl hterm
    _ = (∑ i ∈ Finset.range (k + 1), multiWeight κ i) +
          s * ∑ i ∈ Finset.range (k + 1), multiWeight κ i * slopeTerm b (t i) s := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 + s * multiSlope b k t κ s := by
          rw [multiWeight_sum k h0 hend]; rfl

theorem multiSlope_strict {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ} {x y : ℝ}
    (ht : ∀ i, 0 ≤ t i) (h0 : κ 0 = 1) (hend : κ (k + 1) = 0)
    (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < b) :
    multiSlope b k t κ x < multiSlope b k t κ y := by
  have hsum : ∑ i ∈ Finset.range (k + 1), multiWeight κ i = 1 := multiWeight_sum k h0 hend
  have hex : ∃ i ∈ Finset.range (k + 1), 0 < multiWeight κ i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ Finset.range (k + 1), multiWeight κ i ≤ 0 :=
      Finset.sum_nonpos (fun i hi => hall i hi)
    linarith
  obtain ⟨i₀, hi₀, hw₀⟩ := hex
  unfold multiSlope
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (slopeTerm_strict (ht i) hx hxy hy).le
      (multiWeight_nonneg hanti hnonneg i)
  · exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (slopeTerm_strict (ht i₀) hx hxy hy) hw₀⟩

theorem multiSlope_zero_neg {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (ht1 : 0 < t 1)
    (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) (hend : κ (k + 1) = 0) :
    multiSlope b k t κ 0 < 0 := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1), multiWeight κ i * t i := by
    have hsplit : ∑ i ∈ Finset.range (k + 1), multiWeight κ i * t i =
        multiWeight κ 0 * t 0 + ∑ i ∈ Finset.Ico 1 (k + 1), multiWeight κ i * t i := by
      have h1 : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
    rw [hsplit, ht0, mul_zero, zero_add]
    have hlow : t 1 * ∑ i ∈ Finset.Ico 1 (k + 1), multiWeight κ i ≤
        ∑ i ∈ Finset.Ico 1 (k + 1), multiWeight κ i * t i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h1i : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hti : t 1 ≤ t i := hmono h1i
      nlinarith [multiWeight_nonneg hanti hnonneg i]
    rw [multiWeight_tail_sum k 1 (by omega) hend] at hlow
    have hpos : 0 < t 1 * κ 1 ^ 2 := mul_pos ht1 (sq_pos_of_pos hk1)
    linarith
  have hid : multiSlope b k t κ 0 =
      -(∑ i ∈ Finset.range (k + 1), multiWeight κ i * t i) / b ^ 2 := by
    unfold multiSlope slopeTerm
    simp only [zero_sub, zero_mul, add_zero]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hid]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsum_pos) (sq_pos_of_pos hb)

theorem multi_root_unique {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ} {x y : ℝ}
    (ht : ∀ i, 0 ≤ t i) (h0 : κ 0 = 1) (hend : κ (k + 1) = 0)
    (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hx : 0 < x) (hxb : x < b) (hy : 0 < y) (hyb : y < b)
    (hex : multiEnvelope b k t κ x = 1) (hey : multiEnvelope b k t κ y = 1) : x = y := by
  rw [multiEnvelope_identity ht h0 hend hx.le hxb] at hex
  rw [multiEnvelope_identity ht h0 hend hy.le hyb] at hey
  have sx : multiSlope b k t κ x = 0 := by
    rcases mul_eq_zero.mp (show x * multiSlope b k t κ x = 0 by linarith) with h | h
    · linarith
    · exact h
  have sy : multiSlope b k t κ y = 0 := by
    rcases mul_eq_zero.mp (show y * multiSlope b k t κ y = 0 by linarith) with h | h
    · linarith
    · exact h
  rcases lt_trichotomy x y with h | h | h
  · linarith [multiSlope_strict ht h0 hend hanti hnonneg hx.le h hyb]
  · exact h
  · linarith [multiSlope_strict ht h0 hend hanti hnonneg hy.le h hxb]

theorem multiSlope_cont {b z : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hz : z < b) :
    ContinuousOn (multiSlope b k t κ) (Set.Icc 0 z) := by
  have hterm : ∀ i, ContinuousOn (fun s => multiWeight κ i * slopeTerm b (t i) s) (Set.Icc 0 z) := by
    intro i
    change ContinuousOn (fun x : ℝ => multiWeight κ i * ((x - t i) / (b ^ 2 + x * t i - x ^ 2))) (Set.Icc 0 z)
    apply continuousOn_const.mul
    have hp : ContinuousOn (fun x : ℝ => x - t i) (Set.Icc 0 z) := continuousOn_id.sub continuousOn_const
    have hq : ContinuousOn (fun x : ℝ => b ^ 2 + x * t i - x ^ 2) (Set.Icc 0 z) :=
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).sub (continuousOn_id.pow 2)
    exact hp.div hq (fun x hx => (denom_pos hx.1 (hx.2.trans_lt hz) (ht i)).ne')
  have hsum : ∀ S : Finset ℕ, ContinuousOn (fun s => ∑ i ∈ S, multiWeight κ i * slopeTerm b (t i) s) (Set.Icc 0 z) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have hfn : (fun x => ∑ i ∈ insert a s, multiWeight κ i * slopeTerm b (t i) x) =
          (fun x => multiWeight κ a * slopeTerm b (t a) x + ∑ i ∈ s, multiWeight κ i * slopeTerm b (t i) x) := by
        funext x; exact Finset.sum_insert ha
      rw [hfn]
      exact (hterm a).add ih
  exact hsum (Finset.range (k + 1))

theorem multi_crossing {b z : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (ht1 : 0 < t 1)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hk1 : 0 < κ 1) (hz : 0 < z) (hzb : z < b) (hF : 1 ≤ multiEnvelope b k t κ z) :
    ∃ r : ℝ, (0 < r ∧ r ≤ z) ∧ multiEnvelope b k t κ r = 1 := by
  have ht : ∀ i, 0 ≤ t i := fun i => by rw [← ht0]; exact hmono (Nat.zero_le i)
  have hneg := multiSlope_zero_neg (hz.trans hzb) hk hmono ht0 ht1 hanti hnonneg hk1 hend
  rw [multiEnvelope_identity ht h0 hend hz.le hzb] at hF
  have hpos : 0 ≤ multiSlope b k t κ z :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ z * multiSlope b k t κ z) hz
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hz.le (multiSlope_cont ht hzb) ⟨hneg.le, hpos⟩
  have hp : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  refine ⟨r, ⟨hp, hr.2⟩, ?_⟩
  rw [multiEnvelope_identity ht h0 hend hp.le (hr.2.trans_lt hzb), he]; ring

theorem multiEdge_positive {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ} (hb : 0 < b) :
    0 < multiEdge b k t κ ∧ multiEdge b k t κ ≤ b := by
  classical
  unfold multiEdge; split_ifs with h
  · exact ⟨h.choose_spec.1.1, h.choose_spec.1.2.le⟩
  · exact ⟨hb, le_rfl⟩

theorem multi_below_edge {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (ht1 : 0 < t 1)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hk1 : 0 < κ 1) (hs : 0 < s) (hse : s < multiEdge b k t κ) :
    multiEnvelope b k t κ s < 1 := by
  have ht : ∀ i, 0 ≤ t i := fun i => by rw [← ht0]; exact hmono (Nat.zero_le i)
  have hsb := hse.trans_le (multiEdge_positive hb).2
  by_contra! h
  obtain ⟨r, hr, he⟩ := multi_crossing hk hmono ht0 ht1 h0 hend hanti hnonneg hk1 hs hsb h
  have hroot : ∃ x : ℝ, (0 < x ∧ x < b) ∧ multiEnvelope b k t κ x = 1 :=
    ⟨r, ⟨hr.1, hr.2.trans_lt hsb⟩, he⟩
  have hsame := multi_root_unique ht h0 hend hanti hnonneg hr.1 (hr.2.trans_lt hsb)
    hroot.choose_spec.1.1 hroot.choose_spec.1.2 he hroot.choose_spec.2
  classical
  rw [multiEdge, dite_eq_left hroot, ← hsame] at hse
  linarith [hr.2]

/-- Algebraic equivalence between the weighted sum multiEnvelope and the
telescoping difference sum in many_canonical_thresholds. -/
theorem multiEnvelope_eq_telescoping (b : ℝ) (k : ℕ) (t κ : ℕ → ℝ) (s : ℝ)
    (ht0 : t 0 = 0) (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) :
    let d := b ^ 2 - s ^ 2
    multiEnvelope b k t κ s =
      b ^ 2 * (d⁻¹ - ∑ i ∈ Finset.range k, ((d + s * t i)⁻¹ - (d + s * t (i + 1))⁻¹) * κ (i + 1) ^ 2) := by
  intro d
  unfold multiEnvelope
  congr 1
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (κ i ^ 2 - κ (i + 1) ^ 2) * (d + s * t i)⁻¹ =
      κ 0 ^ 2 * (d + s * t 0)⁻¹ - κ (n + 1) ^ 2 * (d + s * t n)⁻¹ -
      ∑ i ∈ Finset.range n, ((d + s * t i)⁻¹ - (d + s * t (i + 1))⁻¹) * κ (i + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have h := hsum k
  rw [ht0, h0, hend] at h
  simp only [mul_zero, add_zero, one_pow, one_mul, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero] at h
  have hrew : ∑ i ∈ Finset.range (k + 1), multiWeight κ i / (b ^ 2 + s * t i - s ^ 2) =
      ∑ i ∈ Finset.range (k + 1), (κ i ^ 2 - κ (i + 1) ^ 2) * (d + s * t i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i _
    unfold multiWeight
    rw [div_eq_mul_inv]
    congr 2; dsimp [d]; ring
  rw [hrew, h]

/-- Full Hilbert-space positive spectral exclusion for the k-threshold bound ell_{t_1,...,t_k}. -/
theorem multi_threshold_exclusion {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (x₀ : B.ker) (hx₀ : ‖x₀‖ = 1)
    {b s : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (hp : ∀ i, 0 < t (i + 1))
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hk1 : 0 < κ 1)
    (hgap : ∀ i < k,
      let : CompleteSpace (powerThresholdSpace A (t (i + 1))) :=
        powerThreshold_complete A ha (t (i + 1))
      κ (i + 1) ≤ projectionGap B.ker (powerThresholdSpace A (t (i + 1))))
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hs : 0 < s) (hse : s < multiEdge b k t κ) :
    s ∉ spectrum ℝ (block A B) := by
  have hsb : s < b := hse.trans_le (multiEdge_positive hb).2
  have hd : 0 < b ^ 2 - s ^ 2 := by simpa using denom_pos hs.le hsb (a := 0) (by norm_num)
  have hF : multiEnvelope b k t κ s < 1 :=
    multi_below_edge hb hk hmono ht0 (hp 0) h0 hend hanti hnonneg hk1 hs hse
  set c : ℝ := (b ^ 2 - s ^ 2)⁻¹ -
    ∑ i ∈ Finset.range k, ((b ^ 2 - s ^ 2 + s * t i)⁻¹ - (b ^ 2 - s ^ 2 + s * t (i + 1))⁻¹) * κ (i + 1) ^ 2
  have hbc : b ^ 2 * c < 1 := by
    have heq := multiEnvelope_eq_telescoping b k t κ s ht0 h0 hend
    dsimp only at heq
    rw [heq] at hF
    exact hF
  have hR_all := many_canonical_thresholds A ha t hmono ht0 hp hd hs.le
  obtain ⟨R, hR, _, hbound⟩ := hR_all
  have hR_bound : ∀ n ∈ B.ker, inner ℝ (R n) n ≤ c * ‖n‖ ^ 2 := by
    intro n hn
    by_cases hnz : n = 0
    · simp [hnz]
    have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hnz
    let u : H := ‖n‖⁻¹ • n
    have hun : u ∈ B.ker := B.ker.smul_mem _ hn
    have hunorm : ‖u‖ = 1 := by simp [u, norm_smul, hnpos.ne']
    have hmass : ∀ i < k,
        letI : CompleteSpace (powerThresholdSpace A (t (i + 1))) :=
          powerThreshold_complete A ha (t (i + 1))
        κ (i + 1) ^ 2 ≤ ‖(powerThresholdSpace A (t (i + 1))).starProjection u‖ ^ 2 := by
      intro i hi
      let : CompleteSpace (powerThresholdSpace A (t (i + 1))) :=
        powerThreshold_complete A ha (t (i + 1))
      have hle1 : κ (i + 1) ≤ projectionGap B.ker (powerThresholdSpace A (t (i + 1))) := hgap i hi
      have hle2 := (gap_properties B.ker (powerThresholdSpace A (t (i + 1))) x₀ hx₀).2.2 ⟨u, hun⟩
      change projectionGap B.ker _ * ‖u‖ ≤ _ at hle2
      rw [hunorm, mul_one] at hle2
      have hle : κ (i + 1) ≤ ‖(powerThresholdSpace A (t (i + 1))).starProjection u‖ := hle1.trans hle2
      exact sq_le_sq' (by linarith [hnonneg (i + 1), norm_nonneg ((powerThresholdSpace A (t (i + 1))).starProjection u)]) hle
    have hu_bd := hbound u k (fun i => κ (i + 1) ^ 2) hunorm hmass
    have hscale : inner ℝ (R u) u = (‖n‖⁻¹) ^ 2 * inner ℝ (R n) n := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hscale] at hu_bd
    have hmul := mul_le_mul_of_nonneg_left hu_bd (sq_nonneg ‖n‖)
    have hcancel : ‖n‖ ^ 2 * ((‖n‖⁻¹) ^ 2 * inner ℝ (R n) n) = inner ℝ (R n) n := by
      field_simp [hnpos.ne']
    rw [hcancel] at hmul
    simpa [c, mul_comm] using hmul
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

/-- Missing root in (0, b) forces κ 1 = 1 (zero weight on the kernel level 0). -/
theorem multi_missing_root_forces_unit {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (ht1 : 0 < t 1)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hk1 : 0 < κ 1)
    (hnone : ¬ ∃ s : ℝ, (0 < s ∧ s < b) ∧ multiEnvelope b k t κ s = 1) :
    κ 1 = 1 := by
  have hk1_le : κ 1 ≤ 1 := by rw [← h0]; exact hanti (Nat.zero_le 1)
  by_contra hne
  have hlt : κ 1 < 1 := lt_of_le_of_ne hk1_le hne
  let w : ℝ := 1 - κ 1 ^ 2
  have hw : 0 < w := by dsimp [w]; nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + κ 1 by linarith)]
  have hw1 : w ≤ 1 := by dsimp [w]; nlinarith [sq_nonneg (κ 1)]
  let z : ℝ := b * (1 - w / 2)
  have hz : 0 < z := mul_pos hb (by linarith)
  have hzb : z < b := by dsimp [z]; nlinarith [mul_pos hb hw]
  have hd0 : 0 < b ^ 2 - z ^ 2 := by simpa using denom_pos hz.le hzb (a := 0) (by norm_num)
  have hone : 1 < b ^ 2 * (w / (b ^ 2 - z ^ 2)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hd0]; dsimp only [z]
    nlinarith [mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hw)]
  have ht : ∀ i, 0 ≤ t i := fun i => by rw [← ht0]; exact hmono (Nat.zero_le i)
  have hterm0 : w / (b ^ 2 - z ^ 2) ≤ ∑ i ∈ Finset.range (k + 1), multiWeight κ i / (b ^ 2 + z * t i - z ^ 2) := by
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0eq : multiWeight κ 0 / (b ^ 2 + z * t 0 - z ^ 2) = w / (b ^ 2 - z ^ 2) := by
      simp [multiWeight, w, h0, ht0]
    rw [h0eq]
    have hrest : 0 ≤ ∑ i ∈ Finset.Ico 1 (k + 1), multiWeight κ i / (b ^ 2 + z * t i - z ^ 2) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (multiWeight_nonneg hanti hnonneg i) (denom_pos hz.le hzb (ht i)).le)
    linarith
  have hF : 1 ≤ multiEnvelope b k t κ z := by
    unfold multiEnvelope
    have hmul := mul_le_mul_of_nonneg_left hterm0 (sq_nonneg b)
    linarith
  obtain ⟨r, hr, he⟩ := multi_crossing hk hmono ht0 ht1 h0 hend hanti hnonneg hk1 hz hzb hF
  exact hnone ⟨r, ⟨hr.1, hr.2.trans_lt hzb⟩, he⟩

/-- Diagonal levels and unit kernel direction for the (k+1)-primal, k-multiplier extremizer. -/
def multiLevels (k : ℕ) (t : ℕ → ℝ) : Fin (k + 1) → ℝ := fun i => t i.1

noncomputable def multiDirection (k : ℕ) (κ : ℕ → ℝ) : Fin (k + 1) → ℝ :=
  fun i => Real.sqrt (multiWeight κ i.1)

theorem multiDirection_facts (k : ℕ) {κ : ℕ → ℝ}
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i) :
    dot (multiDirection k κ) (multiDirection k κ) = 1 ∧
    ∀ j ≤ k, ∑ i : Fin (k + 1), (if j ≤ i.1 then multiDirection k κ i ^ 2 else 0) = κ j ^ 2 := by
  have hsq : ∀ i : Fin (k + 1), multiDirection k κ i ^ 2 = multiWeight κ i.1 := fun i =>
    Real.sq_sqrt (multiWeight_nonneg hanti hnonneg i.1)
  constructor
  · unfold dot
    simp_rw [← sq, hsq]
    rw [Fin.sum_univ_eq_sum_range (multiWeight κ) (k + 1)]
    exact multiWeight_sum k h0 hend
  · intro j hj
    simp_rw [hsq]
    rw [Fin.sum_univ_eq_sum_range (fun i => if j ≤ i then multiWeight κ i else 0) (k + 1)]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (k + 1)).filter (fun i => j ≤ i) = Finset.Ico j (k + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
    exact multiWeight_tail_sum k j (by omega) hend

/-- Exact attainment of the k-threshold bound ell_{t_1,...,t_k} by the (k+1)-primal, k-multiplier matrix. -/
theorem multi_threshold_attained {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (hmono : Monotone t) (ht0 : t 0 = 0) (ht1 : 0 < t 1)
    (h0 : κ 0 = 1) (hend : κ (k + 1) = 0) (hanti : Antitone κ) (hnonneg : ∀ i, 0 ≤ κ i)
    (hk1 : 0 < κ 1) :
    IsLeast {s : ℝ | 0 < s ∧ planeEigen (multiLevels k t) (multiDirection k κ) b s}
      (multiEdge b k t κ) := by
  have ht : ∀ i, 0 ≤ t i := fun i => by rw [← ht0]; exact hmono (Nat.zero_le i)
  have hunit := (multiDirection_facts k h0 hend hanti hnonneg).1
  have heigen : ∀ s, 0 < s → s < b →
      (planeEigen (multiLevels k t) (multiDirection k κ) b s ↔ multiEnvelope b k t κ s = 1) := by
    intro s hs hsb
    unfold multiLevels
    rw [projected_eigen_iff (fun i => ht i.1) hunit hs hsb]
    have hsq : ∀ i : Fin (k + 1), multiDirection k κ i ^ 2 = multiWeight κ i.1 := fun i =>
      Real.sq_sqrt (multiWeight_nonneg hanti hnonneg i.1)
    simp_rw [hsq]
    rw [Fin.sum_univ_eq_sum_range (fun i => multiWeight κ i / (b ^ 2 + s * t i - s ^ 2)) (k + 1)]
    rfl
  have he := multiEdge_positive (k := k) (t := t) (κ := κ) hb
  constructor
  · refine ⟨he.1, ?_⟩
    classical
    unfold multiEdge; split_ifs with h
    · exact (heigen _ h.choose_spec.1.1 h.choose_spec.1.2).mpr h.choose_spec.2
    · have hk1_eq := multi_missing_root_forces_unit hb hk hmono ht0 ht1 h0 hend hanti hnonneg hk1 h
      let e : Fin (k + 1) → ℝ := fun i => if i = 0 then 1 else 0
      have hv0 : multiDirection k κ 0 = 0 := by
        simp [multiDirection, multiWeight, h0, hk1_eq]
      have hdot : dot (multiDirection k κ) e = 0 := by
        unfold dot
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp [e, hv0]
        · intro i _ hi
          simp [e, hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      refine ⟨e, e, ?_, hdot, ?_, ?_⟩
      · intro hz; have := congrFun hz (0 : Fin (k + 1)); norm_num [e] at this
      · intro i
        by_cases hi : i = 0
        · subst hi; simp [multiLevels, e, ht0]
        · simp [e, hi]
      · intro i
        rw [hdot, mul_zero, sub_zero]
  · intro s hs
    by_contra! hlt
    have hF := multi_below_edge hb hk hmono ht0 ht1 h0 hend hanti hnonneg hk1 hs.1 hlt
    have heq := (heigen s hs.1 (hlt.trans_le he.2)).mp hs.2
    linarith

end Saddle
