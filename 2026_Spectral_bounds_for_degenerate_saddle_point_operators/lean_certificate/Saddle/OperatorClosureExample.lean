import Saddle.SupFiniteWitness
import Saddle.NewWitnesses
import Saddle.CertifiedInputs
import Saddle.DarcyWitness
import Saddle.CapExample

/-! §4.3, from the actual diagonal and projection to the scalar comparisons
    and back to the Moore–Penrose norm in the original Hilbert product. -/
namespace Saddle
namespace Example014
open ContinuousLinearMap
noncomputable section

abbrev H := EuclideanSpace ℝ (Fin 3)
def A : H →L[ℝ] H := capDiagonal (multiLevels 2 capExampleHeights)
def v : H := WithLp.toLp 2 (multiDirection 2 capExampleAngles)
def B (b : ℝ) : H →L[ℝ] (ℝ ∙ v)ᗮ := capProjection v b
def ell (b : ℝ) := edge b 1 4 (Real.sqrt (2/3)) (Real.sqrt (1/3))

/-- The data are those of the five-dimensional block, for every scale. -/
theorem measurements {b : ℝ} (hb : 0 < b) :
    A.IsPositive ∧ ‖A‖ = 4 ∧
    (∀ x : H, A x 0 = 0 ∧ A x 1 = x 1 ∧ A x 2 = 4*x 2) ∧
    (∀ i, v i = (Real.sqrt 3)⁻¹) ∧ ‖v‖ = 1 ∧
    (B b).ker = ℝ ∙ v ∧ Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 ∧ Function.Surjective (B b) ∧
    A.ker ⊓ (B b).ker = ⊥ ∧ constraintBlockGap (B b) = b ∧
    inner ℝ (A v) v = 5/3 ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ (block A (B b))} (ell b) := by
  have ht : StrictMono capExampleHeights := by
    intro i j h
    exact pow_lt_pow_left₀ (Nat.cast_lt.mpr h) (Nat.cast_nonneg _) (by decide)
  have hanti : Antitone capExampleAngles := by
    apply antitone_nat_of_succ_le
    rintro (_|_|_|i)
    · exact Real.sqrt_le_iff.mpr ⟨by norm_num [capExampleAngles],by norm_num [capExampleAngles]⟩
    · exact Real.sqrt_le_sqrt (by norm_num)
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hnn : ∀ i, 0 ≤ capExampleAngles i := by
    rintro (_|_|_|i) <;> norm_num [capExampleAngles]; positivity
  obtain ⟨hA,hn,hker,hv,hd,hs,_,_,_,_⟩ :=
    sampled_caps_attained (k:=2) hb (by decide) ht (by norm_num [capExampleHeights])
      rfl rfl hanti hnn (by norm_num [capExampleAngles])
  obtain ⟨hz,hgap,_⟩ :=
    sampled_caps_exact_gap (k:=2) hb (by decide) ht (by norm_num [capExampleHeights])
      rfl rfl hanti hnn (by norm_num [capExampleAngles])
  obtain ⟨_,_,_,_,_,hw,_,_,hleast⟩ := sampled_caps_014 hb
  have hv3 (i : Fin 3) : v i = Real.sqrt (1/3) := hw i
  have hcoord (x : H) : A x 0 = 0 ∧ A x 1 = x 1 ∧ A x 2 = 4*x 2 := by
    norm_num [A,capDiagonal_coord,multiLevels,capExampleHeights]
  refine ⟨hA,hn.trans (by norm_num [capExampleHeights]),hcoord,?_,hv,hker,hd,hs,hz,hgap,?_,hleast⟩
  · intro i
    rw [hv3,one_div,Real.sqrt_inv]
  · rw [A,capDiagonal,diagonal_map_form]
    simp only [EuclideanSpace.basisFun_repr,Fin.sum_univ_three,hv3,←sq]
    norm_num [multiLevels,capExampleHeights]

/-- All Herzog–Mach splittings with positive reduced coercivity on the
    kernel line. The upper cutoff may be any valid bound on the base form. -/
theorem hm_all (C : H →L[ℝ] H) (t : ℝ)
    (_hC : C.IsPositive) (hCA : (A-C).IsPositive)
    (ht : (t • (1 : H →L[ℝ] H) - C).IsPositive)
    (hc : 0 < rayleighLower C (B 1).ker) :
    let c := inner ℝ (C v) v
    (∀ b : ℝ, 0 < b → rayleighLower C (B b).ker = c) ∧
    0 < c ∧ c ≤ min t (5/3) ∧
    (∃! r : ℝ, 0 < r ∧ r < c ∧ hmQuartic 1 t c r = 0) ∧
    (∀ r : ℝ, 0 < r → r < c → hmQuartic 1 t c r = 0 → r < min c 1 ∧ r < 3/5) ∧
    (∃! r : ℝ, 0 < r ∧ r < c ∧ hmQuartic (2*Real.sqrt 3) t c r = 0) ∧
    (∀ r : ℝ, 0 < r → r < c → hmQuartic (2*Real.sqrt 3) t c r = 0 →
      r < min c (2*Real.sqrt 3) ∧ r < 4/3) := by
  intro c
  obtain ⟨_,_,_,_,hv,_,_,_,_,_,ha,_⟩ := measurements (b:=1) one_pos
  have hline (b : ℝ) (hb : 0 < b) : rayleighLower C (B b).ker = c := by
    rw [show (B b).ker = ℝ ∙ v from (capProjection_facts v hb).1]
    exact cap_rayleigh_line v hv C
  rw [hline 1 one_pos] at hc
  have hca : c ≤ 5/3 := by
    have h := hCA.inner_nonneg_left v
    rw [sub_apply,inner_sub_left,ha] at h
    exact sub_nonneg.mp h
  have hct : c ≤ t := by
    have h := ht.inner_nonneg_left v
    change 0 ≤ inner ℝ (t • v - C v) v at h
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at h
    exact sub_nonneg.mp h
  obtain ⟨h1,h2⟩ := sec43_hm_universal_lt_three_fifths hc hct hca
  exact ⟨hline,hc,le_min hct hca,h1,h2,sec43_hm_universal_lt_four_thirds hc hct hca⟩

/-- Exact capped coercivities for the operator, including the small caps. -/
theorem cap_actual {b u : ℝ} (hb : 0 < b) (hA : A.IsPositive) (hu : 0 < u) (hu4 : u ≤ 4) :
    rayleighLower (hilbertCap A hA u) (B b).ker = (min 1 u + u)/3 := by
  obtain ⟨_,_,_,_,hv,hker,_⟩ := measurements hb
  have eq : hilbertCap A hA u = capDiagonal (fun i => min (multiLevels 2 capExampleHeights i) u) :=
    capDiagonal_capped _ hA hu
  rw [hker,cap_rayleigh_line _ hv,eq,capDiagonal,diagonal_map_form]
  obtain ⟨_,_,_,_,_,hw,_⟩ := sampled_caps_014 hb
  have hv3 (i : Fin 3) : v i = Real.sqrt (1/3) := hw i
  simp only [EuclideanSpace.basisFun_repr,hv3,←sq]
  change (∑ i : Fin 3, min (capExampleHeights i.val) u * Real.sqrt (1/3) ^ 2) = _
  rw [Fin.sum_univ_three]
  norm_num [capExampleHeights,min_eq_left hu.le,min_eq_right hu4]
  ring


set_option maxHeartbeats 800000 in
/-- The MP norm is exactly the reciprocal of the positive edge, since
    the sharp positive edge is below the certified negative gap. -/
theorem rescaled_exact :
    let b := 2 * Real.sqrt 3
    let F := B b
    let T := hilbertBlock A F
    A.IsPositive ∧ ‖A‖ = 4 ∧ constraintBlockGap F = b ∧
    2*b^2/(Real.sqrt (4^2+4*b^2)+4) = 2 ∧
    (4 : ℝ)/3 < ell b ∧ ell b < 2 ∧
    IsLeast {s : ℝ | 0 < s ∧ s ∈ spectrum ℝ T} (ell b) ∧
    (∀ s : ℝ, 0 < s → s < 2 → -s ∉ spectrum ℝ T) ∧
    ∃ hi : Function.Bijective (block (reducedA A F) (reducedB A F)),
      let G := hilbertPseudoInverse A F hi
      T ∘L G ∘L T = T ∧ G ∘L T ∘L G = G ∧
      (T ∘L G).IsSymmetric ∧ (G ∘L T).IsSymmetric ∧
      ‖G‖ = (ell b)⁻¹ ∧ ‖G‖ < 3/4 := by
  intro b F T
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ha,hM,_,_,hv,hker,_,hs,_,hg,hav,he⟩ := measurements hb
  have hneg : 2*b^2/(Real.sqrt (4^2+4*b^2)+4) = 2 := rescaled_neg_endpoint_eq_two
  have hel : 4/3 < ell b := rescaled_two_threshold_above_four_thirds
  have heu : ell b < 2 := by
    apply lt_of_le_of_lt (edge_le_weighted_coercivity (by norm_num) (by norm_num) hb
      (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_one.mpr (by norm_num))
      (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by norm_num)))
    rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have hbF : 0 < constraintBlockGap F := hb.trans_eq hg.symm
  have hc := closed_range_of_constraint_gap F hbF (constraintBlockGap_bound F)
  have hn (s : ℝ) (h : 0 < s) (hs2 : s < 2) : -s ∉ spectrum ℝ (block A F) := by
    refine negative_exclusion A F ha hs (M:=4) (by norm_num) (fun x => ?_)
      hb (fun z hz => ?_) h (hs2.trans_eq hneg.symm)
    · simpa only [hM] using form_global_upper A x
    · exact (capProjection_facts v hb).2.2 z hz |>.ge
  have hi : Function.Bijective (block (reducedA A F) (reducedB A F)) := by
    apply (original_invertibility A F ha hc).mpr
    refine ⟨5/3,by norm_num,?_⟩
    intro x _ hx
    have hvF : v ∈ F.ker := by
      rw [show F.ker = ℝ ∙ v from hker]
      exact Submodule.mem_span_singleton_self v
    have hα : rayleighLower A F.ker = 5/3 := by
      rw [show F.ker = ℝ ∙ v from hker, cap_rayleigh_line v hv A,hav]
    rw [← hα]
    exact rayleigh_lower_bound A F.ker ⟨v,hvF⟩ hv ⟨x,hx⟩
  have hnrm : ‖hilbertPseudoInverse A F hi‖ = (ell b)⁻¹ := by
    apply le_antisymm
    · refine (pseudoInverse_bound_from_gaps A F ha.isSymmetric hi he.1.1
        (show (0:ℝ)<2 by norm_num) ?_ ?_).trans ?_
      · intro s hp hu hx
        exact hu.not_ge (he.2 ⟨hp,(nonzero_reduction A F ha.isSymmetric hp.ne').mpr hx⟩)
      · intro s hp hu hx
        exact hn s hp hu ((nonzero_reduction A F ha.isSymmetric (neg_ne_zero.mpr hp.ne')).mpr hx)
      · exact max_le le_rfl (by simpa only [one_div] using one_div_le_one_div_of_le he.1.1 heu.le)
    · rw [pseudoInverse_norm_eq]
      have mem := (nonzero_reduction A F ha.isSymmetric he.1.1.ne').mp he.1.2
      have low := inverse_norm_lower_from_spectral (reducedHilbertUnit A F hi).unit he.1.1.ne'
        (by rw [IsUnit.unit_spec,hilbertBlock_spectrum]; exact mem)
      rwa [abs_of_pos (inv_pos.mpr he.1.1)] at low
  refine ⟨ha,hM,hg,hneg,hel,heu,?_,?_,hi,?_⟩
  · rw [show T = hilbertBlock A F from rfl,hilbertBlock_spectrum]
    exact he
  · rw [show T = hilbertBlock A F from rfl,hilbertBlock_spectrum]
    exact hn
  obtain ⟨h1,h2,h3,h4⟩ := hilbertPseudoInverse_penrose A F ha.isSymmetric hi
  refine ⟨h1,h2,h3,h4,hnrm,?_⟩
  rw [hnrm,inv_lt_comm₀ he.1.1 (by norm_num)]
  norm_num
  exact hel
end
end Example014
end Saddle
