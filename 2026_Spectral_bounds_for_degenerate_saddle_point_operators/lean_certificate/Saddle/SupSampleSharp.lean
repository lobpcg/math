import Saddle.SupFiniteBound
import Saddle.SupFiniteWitness

/-!
# Sharp spectral guarantee from measured cap values

The input consists of a Hilbert saddle pair, a lower bound on its constraint
gap, and an increasing list of cap levels. The successive differences of its
cap coercivities determine one test. A single Euclidean pair matches the
entire sample list and attains the endpoint of the test.
-/

namespace Saddle

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- An end-to-end statement of sampled-cap sharpness. No angle data are
inputs. The same slopes give exclusion for the given pair, dominance over
each individual sampled cubic and attainment for a pair with leading norm
equal to the final level and constraint gap exactly b. The final level
need not equal the original leading norm. When it does, the attaining pair
also preserves that datum. -/
theorem hilbert_sampled_caps_sharp (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    (v : B.ker) (hv : ‖v‖ = 1) {b : ℝ} {k : ℕ} {t : ℕ → ℝ}
    (hb : 0 < b) (hk : 1 ≤ k) (ht : StrictMono t) (ht0 : t 0 = 0)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    (hpos : 0 < rayleighLower (hilbertCap A hA (t k)) B.ker) :
    let a := fun u => rayleighLower (hilbertCap A hA u) B.ker
    ∃ κ : ℕ → ℝ, κ 0 = 1 ∧ κ (k+1) = 0 ∧ Antitone κ ∧ (∀ i, 0 ≤ κ i) ∧
      0 < κ 1 ∧
      (∀ i < k, κ (i+1)^2 = (a (t (i+1))-a (t i))/(t (i+1)-t i)) ∧
      (∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i)) ∧
      (0 < multiEdge b k t κ ∧ multiEdge b k t κ ≤ b) ∧
      (∀ s : ℝ, 0 < s → s < b →
        ((s < ∑ i ∈ Finset.range k, κ (i+1)^2 *
          (profilePhi b s (t (i+1)) - profilePhi b s (t i))) ↔ s < multiEdge b k t κ)) ∧
      (∀ s : ℝ, 0 < s → s < multiEdge b k t κ → s ∉ spectrum ℝ (block A B)) ∧
      (∀ j, 1 ≤ j → j ≤ k → root b (t j) (a (t j)) ≤ multiEdge b k t κ) ∧
      (let D := capDiagonal (multiLevels k t)
       let u : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (multiDirection k κ)
       let C := capProjection u b
       ∃ hD : D.IsPositive, ‖D‖ = t k ∧ C.ker = ℝ ∙ u ∧ ‖u‖ = 1 ∧
         Module.finrank ℝ (ℝ ∙ u)ᗮ = k ∧ Function.Surjective C ∧
         D.ker ⊓ C.ker = ⊥ ∧ constraintBlockGap C = b ∧
         (∀ z ∈ C.kerᗮ, ‖C z‖ = b * ‖z‖) ∧
         (∃ z ∈ C.kerᗮ, ‖z‖ = 1 ∧ ‖C z‖ = b) ∧
         (∀ j ≤ k, rayleighLower (hilbertCap D hD (t j)) C.ker = a (t j)) ∧
         (∃ w, w ≠ 0 ∧ block D C w = multiEdge b k t κ • w) ∧
         IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block D C)} (multiEdge b k t κ)) := by
  intro a
  obtain ⟨κ,h0,hend,hanti,hnn,hk1,hslopes,hdata,htest,hexcl⟩ :=
    hilbert_sampled_caps A B hA v hv hb hk ht ht0 hB hpos
  change ∀ j ≤ k, a (t j) = ∑ i ∈ Finset.range j, κ (i+1)^2 * (t (i+1)-t i) at hdata
  refine ⟨κ,h0,hend,hanti,hnn,hk1,hslopes,hdata,multiEdge_positive hb,htest,hexcl,?_,?_⟩
  · intro j hj hjk
    rw [hdata j hjk]
    exact sampled_caps_dominate_cubics hb hk ht ht0 h0 hend hanti hnn hk1 j hj hjk
  intro D u C
  obtain ⟨hD,hnorm,hker,hu,hd,hsurj,hscale,hcaps,heigen,hleast⟩ :=
    sampled_caps_attained hb hk ht ht0 h0 hend hanti hnn hk1
  obtain ⟨hcommon,hgap,hunit⟩ := sampled_caps_exact_gap hb hk ht ht0 h0 hend hanti hnn hk1
  refine ⟨hD,hnorm,hker,hu,hd,hsurj,hcommon,hgap,hscale,hunit,?_,heigen,hleast⟩
  intro j hj
  rw [hdata j hj]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have huC : u ∈ C.ker := by
      rw [show C.ker = ℝ ∙ u from hker]
      exact Submodule.mem_span_singleton_self u
    rw [ht0,Finset.range_zero,Finset.sum_empty]
    exact (sample_hilbert_cap_curve_shape D hD C.ker ⟨u,huC⟩ hu (t k)).1
  · exact hcaps j hjpos hj

end Saddle
