import Saddle.LawBand
import Saddle.ProfileClosureCap

/- The scalar Borel law is constructed from actual inclusive projections.
   The same law represents the cap, the resolvent and the rational function
   b² A ((b²-s²) I + s A)⁻¹ for every shift in the open test interval. -/
namespace VectorLaw
open Saddle Set MeasureTheory ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem phiIdentity (A : H →L[ℝ] H) (ha : A.IsPositive)
    {M : ℝ} (hM : 0 < M) (hmax : ‖A‖ ≤ M) (x : H) (hx : ‖x‖ = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 M)ᶜ = 0)
    (htail : Tail A ha x μ M) {b s : ℝ} (hs : 0 < s) (hsb : s < b)
    (y : H) (hy : (b^2-s^2) • y + s • A y = x) :
    inner ℝ ((b^2) • A y) x = ∫ w, profilePhi b s w ∂μ ∧
    inner ℝ ((b^2) • A y) x = ∫ u in Ioc 0 M, profilePhiDeriv b s u * profileVectorTail A ha x u := by
  have hd : 0 < b^2-s^2 := by nlinarith
  have hh := resolventIntegral A ha hM hmax x hx μ hsupp htail hd hs y hy
  have form : profileF μ b s = b^2 * inner ℝ y x := by
    rw [hh,← integral_const_mul]
    simp only [profileF,div_eq_mul_inv]
  have id := (profileF_sub_one_eq μ hsupp hs hsb).2
  rw [form,eq_div_iff hd.ne'] at id
  have w := congrArg (fun z => inner ℝ z x) hy
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx,one_pow] at w
  have h : inner ℝ ((b^2) • A y) x = ∫ u in Ioc 0 M, profilePhiDeriv b s u * μ.real (Icc u M) := by
    rw [real_inner_smul_left]
    apply mul_left_cancel₀ hs.ne'
    linear_combination b^2 * w - id
  refine ⟨h.trans (profile_tonelli_phi μ hsupp hs hsb).symm,h.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact congrArg (profilePhiDeriv b s u * ·) (htail u hu)

theorem vectorIdentities (A : H →L[ℝ] H) (ha : A.IsPositive)
    {M : ℝ} (hM : 0 < M) (hmax : ‖A‖ ≤ M) (x : H) (hx : ‖x‖ = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 M)ᶜ = 0 ∧ Tail A ha x μ M ∧
      (∀ t ∈ Ioc 0 M, inner ℝ (hilbertCap A ha t x) x = ∫ w, min w t ∂μ) ∧
      (∀ b s : ℝ, 0 < s → s < b → ∃ y : H, (b^2-s^2) • y + s • A y = x ∧
        inner ℝ y x = (∫ w, (b^2-s^2+s*w)⁻¹ ∂μ) ∧
        inner ℝ ((b^2) • A y) x = (∫ w, profilePhi b s w ∂μ) ∧
        inner ℝ ((b^2) • A y) x =
          ∫ u in Ioc 0 M, profilePhiDeriv b s u * profileVectorTail A ha x u) := by
  obtain ⟨μ,hp,hc,ht⟩ := profileVectorLaw A ha hM hmax x hx
  let _ := hp
  refine ⟨μ,hp,hc,ht,fun t h => (capIdentity A ha x hx μ hc ht h).trans
    (profile_tonelli_cap μ h.1 hc).1.symm,?_⟩
  intro b s hs hsb
  have hd : 0 < b^2-s^2 := by nlinarith
  obtain ⟨R,hR,_⟩ := shifted_positive_inverse A ha hd hs.le
  exact ⟨R x,hR x,resolventIntegral A ha hM hmax x hx μ hc ht hd hs _ (hR x),
    phiIdentity A ha hM hmax x hx μ hc ht hs hsb _ (hR x)⟩

theorem integralTest (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive)
    {M b s : ℝ} (hM : 0 < M) (hmax : ‖A‖ ≤ M) (hs : 0 < s) (hsb : s < b)
    (hB : ∀ z ∈ B.kerᗮ, b * ‖z‖ ≤ ‖B z‖)
    {G : ℝ → ℝ} (hG : Measurable G) (hr : ∀ u ∈ Ioc 0 M, 0 ≤ G u ∧ G u ≤ 1)
    (hsmall : ∀ u ∈ Ioc 0 M, G u ≤ profileGamma A ha B.ker u)
    (htest : s < ∫ u in Ioc 0 M, profilePhiDeriv b s u * G u) :
    ∀ s' ∈ Ioc 0 s, s' ∉ spectrum ℝ (block A B) := by
  refine profile_integral_exclusion A B ha (hs.trans hsb) hs hsb hB hG
    (fun u hu => (hr u hu).2) (fun u hu => (hr u hu).1) ?_ htest
  intro x hk hx
  obtain ⟨μ,hp,hc,ht⟩ := profileVectorLaw A ha hM hmax x hx
  let _ := hp
  refine ⟨μ,hp,hc,?_,?_⟩
  · intro u hu
    rw [ht u hu]
    exact (hsmall u hu).trans (profileGamma_le_tail A ha B.ker ⟨x,hk⟩ hx u)
  · intro y hy
    exact resolventIntegral A ha hM hmax x hx μ hc ht (by nlinarith : 0 < b^2-s^2) hs y hy
end VectorLaw
