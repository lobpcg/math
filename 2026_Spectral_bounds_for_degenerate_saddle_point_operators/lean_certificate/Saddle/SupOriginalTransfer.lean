import Saddle.SupFiniteBound
import Saddle.SupProfileSharp

/-!
# Original operators and the complexified Hilbert product

Data are evaluated on the ambient operator and the constraint kernel with
the common primal kernel removed. The infimum defining the constraint gap
is that of the original constraint. Only nonzero shifts are transferred
through the reduction, so no invertibility of the original block is required.
-/

namespace Saddle
open ContinuousLinearMap MeasureTheory Set

section
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A real eigenvector for the block in product coordinates gives membership
in the complex spectrum for the Hilbert product, also at the zero shift. -/
theorem eigen_complex_mem (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    {w : H × V} {s : ℝ} (hw : w ≠ 0) (he : block A B w = s • w) :
    (s : ℂ) ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)) := by
  rw [complexified_real_shift, hilbertBlock_spectrum, spectrum.mem_iff, isUnit_iff_bijective]
  intro hbij
  have hzero : (algebraMap ℝ _ s - block A B) w = 0 := by
    change s • w - block A B w = 0
    rw [he, sub_self]
  exact hw (hbij.1 (hzero.trans (map_zero _).symm))

/-- Transfer the entire open positive exclusion interval. All complex
spectral points are real and the positive ones lie above or at the bound. -/
theorem original_complex_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    {r : ℝ} (hexcl : ∀ s ∈ Ioo 0 r, s ∉ spectrum ℝ (block A B)) :
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → r ≤ z.re) := by
  intro z hz
  rw [complexified_block_spectrum A B ha.isSymmetric] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨Complex.ofReal_im _, fun h => le_of_not_gt (fun hlt => hexcl s ⟨h,hlt⟩ hs)⟩

/-- Transfer arbitrary sampled data, including the zero node. The slope
parameters are supplied separately from the geometric projection gaps. -/
theorem original_sampled_caps_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < constraintBlockGap B) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1)
    (hdata : ∀ j ≤ k, rayleighLower (hilbertCap A ha (t j)) (B.ker ⊓ primalSpace A B) =
      ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) :
    let r := multiEdge (constraintBlockGap B) k t κ
    (∀ s ∈ Ioo 0 r, s ∉ spectrum ℝ (block A B)) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → r ≤ z.re) := by
  intro r
  let U := primalSpace A B
  let R := reducedA A B
  let hR : R.IsPositive := load_compression_positive A ha U
  let F := reducedB A B
  let w : U := ⟨v.val,v.property.2⟩
  let u : F.ker := ⟨w,Subtype.ext ((reduction_action A B ha.isSymmetric w 0).2.1.trans v.property.1)⟩
  have hu : ‖u‖ = 1 := hv
  have hred : ∀ j ≤ k, rayleighLower (hilbertCap R hR (t j)) F.ker =
      ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [ht0, Finset.range_zero, Finset.sum_empty]
      exact (sample_hilbert_cap_curve_shape R hR F.ker u hu (t k)).1
    · exact (original_cap_infimum A B ha (ht0.ge.trans_lt (ht hpos))).trans (hdata j hj)
  have hreal : ∀ s ∈ Ioo 0 r, s ∉ spectrum ℝ (block A B) := by
    intro s hs
    apply ((nonzero_reduction A B ha.isSymmetric hs.1.ne').not).mpr
    exact sampled_caps_exclusion R F hR u hu hb hk ht ht0 h0 hend hanti hnonneg hk1
      (original_reduced_constraint_bound A B ha) hred hs.1 hs.2
  exact ⟨hreal, original_complex_exclusion A B ha hreal⟩

/-- Starting only from positive final cap coercivity, construct the scores
from actual ambient samples and prove both the scalar test and the spectral bound. -/
theorem original_sampled_caps (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    {k : ℕ} {t : ℕ → ℝ}
    (hb : 0 < constraintBlockGap B) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (hpos : 0 < rayleighLower (hilbertCap A ha (t k)) (B.ker ⊓ primalSpace A B)) :
    let a := fun u => rayleighLower (hilbertCap A ha u) (B.ker ⊓ primalSpace A B)
    let b := constraintBlockGap B
    ∃ κ : ℕ → ℝ, κ 0 = 1 ∧ κ (k+1) = 0 ∧ Antitone κ ∧ (∀ i, 0 ≤ κ i) ∧
      0 < κ 1 ∧
      (∀ i < k, κ (i+1)^2 = (a (t (i+1))-a (t i))/(t (i+1)-t i)) ∧
      (∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) ∧
      (∀ s : ℝ, 0 < s → s < b →
        ((s < ∑ i ∈ Finset.range k, κ (i+1)^2 *
          (profilePhi b s (t (i+1)) - profilePhi b s (t i))) ↔ s < multiEdge b k t κ)) ∧
      (∀ s ∈ Ioo 0 (multiEdge b k t κ), s ∉ spectrum ℝ (block A B)) ∧
      ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
        z.im = 0 ∧ (0 < z.re → multiEdge b k t κ ≤ z.re) := by
  intro a b
  obtain ⟨ha0,hmono,hconc,hlip⟩ := sample_hilbert_cap_curve_shape A ha _ v hv (t k)
  obtain ⟨κ,h0,hend,hanti,hnonneg,hk1,hslopes,hdata⟩ :=
    cap_sample_slopes hk ht ht0 a ha0 hmono hconc hlip hpos
  exact ⟨κ,h0,hend,hanti,hnonneg,hk1,hslopes,hdata,
    fun _ => sampled_caps_strict_iff hb hk ht ht0 h0 hend hanti hnonneg hk1,
    original_sampled_caps_exclusion A B ha v hv hb hk ht ht0 h0 hend hanti hnonneg hk1 hdata⟩

/-- An integrated lower profile suffices for the original, possibly singular,
block. The input gap may be a certified lower bound. -/
theorem original_complex_cap_curve (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M b : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hsupp : μ (Icc 0 M)ᶜ = 0) (hpos : 0 < μ.real (Ioc 0 M))
    (hB : b ≤ constraintBlockGap B)
    (hc : ∀ t ∈ Ioc 0 M, (∫ x, min x t ∂μ) ≤
      rayleighLower (hilbertCap A ha t) (B.ker ⊓ primalSpace A B)) :
    (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → profileEdge μ b ≤ z.re) := by
  have h := original_cap_curve_exclusion A B ha v hv μ hM hb hsupp hpos hB hc
  exact ⟨h,original_complex_exclusion A B ha h⟩

/-- The pointwise upper-tail data refer to the original spectral projectors
and the reduced constraint kernel in the original primal space. -/
theorem original_complex_projection (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {M b : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hsupp : μ (Icc 0 M)ᶜ = 0) (hpos : 0 < μ.real (Ioc 0 M))
    (hB : b ≤ constraintBlockGap B)
    (htail : ∀ u ∈ Ioc 0 M, letI := powerThreshold_complete A ha u
      μ.real (Icc u M) ≤ (projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A u))^2) :
    (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → profileEdge μ b ≤ z.re) :=
  original_complex_cap_curve A B ha v hv μ hM hb hsupp hpos hB
    (profile_cap_link A ha _ v hv μ hsupp htail)

/-- Construct the probability and the bound directly from the measured
ambient cap curve. Neither the probability nor the inequality relating its
integrals to the curve has to be supplied. -/
theorem original_full_curve (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    {M : ℝ} (hM : 0 < M) (hb : 0 < constraintBlockGap B)
    (hpos : 0 < rayleighLower (hilbertCap A ha M) (B.ker ⊓ primalSpace A B)) :
    let a := fun u => rayleighLower (hilbertCap A ha u) (B.ker ⊓ primalSpace A B)
    let b := constraintBlockGap B
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Icc 0 M)ᶜ = 0 ∧ 0 < μ.real (Ioc 0 M) ∧
      (∀ t ∈ Icc 0 M, (∫ x, min x t ∂μ) = a t) ∧
      (∀ u ∈ Ioc 0 M, μ.real (Icc u M) = sample_capLeftSlope a u) ∧
      (∀ s ∈ Ioo 0 (profileEdge μ b), s ∉ spectrum ℝ (block A B)) ∧
      ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
        z.im = 0 ∧ (0 < z.re → profileEdge μ b ≤ z.re) := by
  intro a b
  obtain ⟨ha0,hmono,hconc,hlip⟩ := sample_hilbert_cap_curve_shape A ha _ v hv M
  obtain ⟨μ,hμ,hs,hp,hc,ht⟩ := sample_cap_curve_representation hM a ha0 hmono hconc hlip hpos
  exact ⟨μ,hμ,hs,hp,hc,ht,original_complex_cap_curve A B ha v hv μ hM hb hs hp le_rfl
    (fun t hu => (hc t ⟨hu.1.le,hu.2⟩).le)⟩

end

/-- One operator pair simultaneously realizes both original data sets and the
least positive spectral value of the complexified Hilbert product block. -/
theorem full_curve_complex_witness (μ : Measure ℝ) [IsProbabilityMeasure μ] {M b : ℝ}
    (hM : 0 < M) (hsupp : μ (Icc 0 M)ᶜ = 0) (hb : 0 < b) (hpos : 0 < μ.real (Ioc 0 M)) :
    let HF := WithLp 2 (Lp ℝ 2 μ × WithLp 2 (ℝ × ℝ))
    let VF := WithLp 2 ((ℝ ∙ profileOne μ)ᗮ × WithLp 2 (ℝ × ℝ))
    ∃ (A : HF →L[ℝ] HF) (B : HF →L[ℝ] VF) (ha : A.IsPositive),
      ‖A‖ = M ∧ Function.Surjective B ∧ A.ker ⊓ B.ker = ⊥ ∧
      (∃ x : ↥(B.ker ⊓ primalSpace A B), ‖x‖ = 1) ∧ constraintBlockGap B = b ∧
      (∀ t ∈ Ioc 0 M, rayleighLower (hilbertCap A ha t) (B.ker ⊓ primalSpace A B) =
        ∫ x, min x t ∂μ) ∧
      (∀ t ∈ Ioc 0 M, letI := powerThreshold_complete A ha t
        (projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A t))^2 = μ.real (Icc t M)) ∧
      IsLeast {s : ℝ | 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B))}
        (profileEdge μ b) ∧
      ∃ w ≠ 0, block A B w = profileEdge μ b • w := by
  intro HF VF
  obtain ⟨A,B,ha,hN,ho,hk,hv,hz,hg,hc,hprof,hx,_,hw⟩ :=
    full_curve_witness μ hM hsupp hb hpos
  have hker : B.ker ⊓ primalSpace A B = B.ker := by simp [primalSpace,hk]
  refine ⟨A,B,ha,hN,ho,hk,?_,constraint_gap_of_scaled_isometry B hz hg,?_,?_,?_,hw⟩
  · rw [hker]
    exact hv
  · rw [hker]
    exact hc
  · rw [hker]
    exact hprof
  · obtain ⟨w,hw,he⟩ := hw
    exact ⟨⟨(profileEdge_spec μ hsupp hb hpos).1,eigen_complex_mem A B hw he⟩,
      fun s h => (original_complex_exclusion A B ha hx (s : ℂ) h.2).2 h.1⟩

end Saddle
