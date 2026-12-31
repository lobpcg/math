import Saddle.SupThresholdWitness
import Saddle.SupOriginalTransfer
import Saddle.DarcyWitness

/- Bridges from the actual reduced data to the exact finite witnesses.
   This separate root does not depend on Saddle.CombinedCaps. -/
namespace UnifiedWitness
open Saddle ContinuousLinearMap Set
noncomputable section
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- An exact reciprocal norm, with the four Moore–Penrose equations. -/
def PenroseData (B : H →L[ℝ] V) (b : ℝ) : Prop :=
  ∃ G : V →L[ℝ] H, B ∘L G ∘L B = B ∧ G ∘L B ∘L G = G ∧
    (B ∘L G).IsSymmetric ∧ (G ∘L B).IsSymmetric ∧ b = ‖G‖⁻¹

theorem gapData (B : H →L[ℝ] V) {b : ℝ} (hb : 0 < b)
    (h : constraintBlockGap B = b) : PenroseData B b := by
  subst b
  exact constraint_penrose_gap B hb

/-- The endpoint is positive, belongs to the complexified block spectrum
    and bounds the real part of every positive spectral value. -/
def PositiveEdge (A : H →L[ℝ] H) (B : H →L[ℝ] V) (r : ℝ) : Prop :=
  0 < r ∧ (r : ℂ) ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → r ≤ z.re)

theorem edgeTransfer (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    {r : ℝ} (he : ∃ w, w ≠ 0 ∧ block A B w = r • w)
    (hmin : IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A B)} r) :
    PositiveEdge A B r := by
  obtain ⟨w,hw,hwe⟩ := he
  exact ⟨hmin.1.1, eigen_complex_mem A B hw hwe, original_complex_exclusion A B ha
    (fun _ hs hmem => hs.2.not_ge (hmin.2 ⟨hs.1,hmem⟩))⟩

/-- All geometric measurements and the edge hold for the very same diagonal pair.
    The direction contains all k+1 coordinates, including zero weights. -/
theorem exactLevels {b : ℝ} {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1) :
    let A := capDiagonal (multiLevels k t)
    let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
    let B := capProjection v b
    A.IsPositive ∧ ‖A‖ = t k ∧ B.ker = ℝ ∙ v ∧ ‖v‖ = 1 ∧
      Module.finrank ℝ (ℝ ∙ v)ᗮ = k ∧ Function.Surjective B ∧
      A.ker ⊓ B.ker = ⊥ ∧ constraintBlockGap B = b ∧ PenroseData B b ∧
      (∀ j, 1 ≤ j → j ≤ k → projectionGap B.ker (powerThresholdSpace A (t j)) = κ j) ∧
      (∃ w, w ≠ 0 ∧ block A B w = multiEdge b k t κ • w) ∧
      PositiveEdge A B (multiEdge b k t κ) := by
  intro A v B
  obtain ⟨ha,hn,hker,hv,hd,hs,htr,hgap,hcuts,he,hmin⟩ :=
    ThresholdWitness.multilevel_realization hb hk ht ht0 h0 hend hanti hnonneg hk1
  exact ⟨ha,hn,hker,hv,hd,hs,htr,hgap,gapData B hb hgap,hcuts,he,edgeTransfer A B ha he hmin⟩

/-- The original complexified problem, without a surjectivity assumption. -/
theorem originalLevels (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    {k : ℕ} {t κ : ℕ → ℝ}
    (hb : 0 < constraintBlockGap B) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (h0 : κ 0 = 1) (hend : κ (k+1) = 0) (hanti : Antitone κ)
    (hnonneg : ∀ i, 0 ≤ κ i) (hk1 : 0 < κ 1)
    (hgap : ∀ i < k,
      letI := powerThreshold_complete A ha (t (i + 1))
      κ (i+1) ≤ projectionGap (B.ker ⊓ primalSpace A B) (powerThresholdSpace A (t (i+1)))) :
    PenroseData B (constraintBlockGap B) ∧
    ∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
      z.im = 0 ∧ (0 < z.re → multiEdge (constraintBlockGap B) k t κ ≤ z.re) := by
  let U := primalSpace A B
  let R := reducedA A B
  let hR : R.IsPositive := load_compression_positive A ha U
  let F := reducedB A B
  let w : U := ⟨v.val,v.property.2⟩
  let u : F.ker := ⟨w,Subtype.ext ((reduction_action A B ha.isSymmetric w 0).2.1.trans v.property.1)⟩
  have hu : ‖u‖ = 1 := hv
  have hp (i : ℕ) : 0 < t (i+1) := by rw [← ht0]; exact ht (by omega)
  refine ⟨gapData B hb rfl, original_complex_exclusion A B ha ?_⟩
  intro s hs
  apply ((nonzero_reduction A B ha.isSymmetric hs.1.ne').not).mpr
  refine multi_threshold_exclusion R F hR u hu hb hk ht.monotone ht0 hp h0 hend hanti
    hnonneg hk1 ?_ (original_reduced_constraint_bound A B ha) hs.1 hs.2
  intro i hi
  exact (hgap i hi).trans_eq (original_cut_gap A B ha (hp i)).symm

/-- Start with the ambient samples. One slope sequence controls the original
    complex exclusion, dominance and one pair attaining all cap data. -/
theorem originalCapsSharp (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    (v : ↥(B.ker ⊓ primalSpace A B)) (hv : ‖v‖ = 1)
    {k : ℕ} {t : ℕ → ℝ}
    (hb : 0 < constraintBlockGap B) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (hpos : 0 < rayleighLower (hilbertCap A ha (t k)) (B.ker ⊓ primalSpace A B)) :
    let a := fun u => rayleighLower (hilbertCap A ha u) (B.ker ⊓ primalSpace A B)
    let b := constraintBlockGap B
    PenroseData B b ∧ ∃ κ : ℕ → ℝ, κ 0 = 1 ∧ κ (k+1) = 0 ∧ Antitone κ ∧
      (∀ i, 0 ≤ κ i) ∧ 0 < κ 1 ∧
      (∀ i < k, κ (i+1)^2 = (a (t (i+1))-a (t i))/(t (i+1)-t i)) ∧
      (∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) ∧
      (0 < multiEdge b k t κ ∧ multiEdge b k t κ ≤ b) ∧
      (∀ s : ℝ, 0 < s → s < b →
        ((s < ∑ i ∈ Finset.range k, κ (i+1)^2 *
          (profilePhi b s (t (i+1)) - profilePhi b s (t i))) ↔ s < multiEdge b k t κ)) ∧
      (∀ z ∈ spectrum ℂ (complexifiedOperator (hilbertBlock A B)),
       z.im = 0 ∧ (0 < z.re → multiEdge b k t κ ≤ z.re)) ∧
      (∀ j, 1 ≤ j → j ≤ k → root b (t j) (a (t j)) ≤ multiEdge b k t κ) ∧
      (let D := capDiagonal (multiLevels k t)
       let u : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
       let C := capProjection u b
       ∃ hD : D.IsPositive, ‖D‖ = t k ∧ C.ker = ℝ ∙ u ∧ ‖u‖ = 1 ∧
         Module.finrank ℝ (ℝ ∙ u)ᗮ = k ∧ Function.Surjective C ∧
         D.ker ⊓ C.ker = ⊥ ∧ constraintBlockGap C = b ∧ PenroseData C b ∧
         (∀ j, 1 ≤ j → j ≤ k → rayleighLower (hilbertCap D hD (t j)) C.ker = a (t j)) ∧
         (∃ w, w ≠ 0 ∧ block D C w = multiEdge b k t κ • w) ∧
         PositiveEdge D C (multiEdge b k t κ)) := by
  intro a b
  obtain ⟨κ,h0,hend,hanti,hnn,hk1,hslopes,hdata,htest,_,hexcl⟩ :=
    original_sampled_caps A B ha v hv hb hk ht ht0 hpos
  change ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i) at hdata
  refine ⟨gapData B hb rfl,κ,h0,hend,hanti,hnn,hk1,hslopes,hdata,
    multiEdge_positive hb,htest,hexcl,?_,?_⟩
  · intro j hj hjk
    rw [hdata j hjk]
    exact sampled_caps_dominate_cubics hb hk ht ht0 h0 hend hanti hnn hk1 j hj hjk
  intro D u C
  obtain ⟨hD,hnorm,hker,hu,hd,hsurj,_,hcaps,heigen,hleast⟩ :=
    sampled_caps_attained hb hk ht ht0 h0 hend hanti hnn hk1
  obtain ⟨hcommon,hgap,_⟩ := sampled_caps_exact_gap hb hk ht ht0 h0 hend hanti hnn hk1
  refine ⟨hD,hnorm,hker,hu,hd,hsurj,hcommon,hgap,gapData C hb hgap,?_,heigen,
    edgeTransfer D C hD heigen hleast⟩
  intro j hj hjk
  rw [hdata j hjk]
  exact hcaps j hj hjk
end
end UnifiedWitness
