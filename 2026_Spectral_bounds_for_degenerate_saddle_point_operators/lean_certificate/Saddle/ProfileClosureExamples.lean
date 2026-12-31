import Saddle.ProfileClosureCalculus
import Saddle.ProfileClosureMeasure
import Mathlib.Analysis.Convex.Deriv

namespace Saddle
open MeasureTheory Set Filter
open scoped Topology

theorem profileKernel_strict {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    StrictConvexOn ℝ (Ico 0 b) (fun u : ℝ => b^2/(b^2-u^2+u*x)) := by
  let K := fun u : ℝ => b^2/(b^2-u^2+u*x)
  let D := fun u : ℝ => b^2*((2*u-x)/(b^2+u*x-u^2)^2)
  have hpos (u : ℝ) (hu : u ∈ Ico 0 b) : 0 < b^2+u*x-u^2 := by
    nlinarith [hu.1,hu.2,mul_nonneg hu.1 hx]
  have hd (u : ℝ) (hu : 0 < b^2+u*x-u^2) : HasDerivAt K (D u) u := by
    have h := (reciprocal_first_derivative b x u hu.ne').const_mul (b^2)
    convert h using 1
    ext z; dsimp [K]; rw [show b^2-z^2+z*x = b^2+z*x-z^2 by ring,mul_one_div]
  refine strictConvexOn_of_deriv2_pos' (convex_Ico _ _)
    (fun u hu => (hd u (hpos u hu)).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hp := hpos u hu
  have hD : deriv K =ᶠ[𝓝 u] D := by
    have he : ∀ᶠ w in 𝓝 u, 0 < b^2+w*x-w^2 :=
      (show Continuous (fun w : ℝ => b^2+w*x-w^2) by fun_prop).continuousAt (lt_mem_nhds hp)
    exact he.mono (fun w hw => (hd w hw).deriv)
  change 0 < deriv (deriv K) u
  rw [hD.deriv_eq]
  have hh := ((reciprocal_second_derivative b x u hp.ne').const_mul (b^2)).deriv
  rw [show deriv D u = _ from hh]
  positivity

/-- Strict convexity survives averaging over every probability law, including a point mass. -/
theorem profileF_strict (μ : Measure ℝ) [IsProbabilityMeasure μ] {Λ b : ℝ}
    (hsupp : μ (Icc 0 Λ)ᶜ = 0) (hb : 0 < b) :
    StrictConvexOn ℝ (Ico 0 b) (profileF μ b) := by
  let K := fun u x : ℝ => b^2/(b^2-u^2+u*x)
  have hi (u : ℝ) (hu : u ∈ Ico 0 b) : Integrable (K u) μ := by
    have hd : 0 < b^2-u^2 := by nlinarith [hu.1,hu.2]
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by unfold K; fun_prop)) (b^2/(b^2-u^2))
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    have hx' : b^2-u^2 ≤ b^2-u^2+u*x := le_add_of_nonneg_right (mul_nonneg hu.1 hx.1)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg b) (hd.le.trans hx'))]
    exact div_le_div_of_nonneg_left (sq_nonneg b) hd hx'
  refine ⟨convex_Ico _ _, ?_⟩
  intro u hu v hv huv c d hc hd hcd
  let s := c • u + d • v
  have hs : s ∈ Ico 0 b := convex_Ico (0:ℝ) b hu hv hc.le hd.le hcd
  let g := fun x => c*K u x + d*K v x - K s x
  have hg : Integrable g μ :=
    ((hi u hu).const_mul c |>.add ((hi v hv).const_mul d)).sub (hi s hs)
  have hp : ∀ᵐ x ∂μ, 0 < g x := by
    filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with x hx
    exact sub_pos.mpr ((profileKernel_strict hb hx.1).2 hu hv huv hc hd hcd)
  have hnn : 0 ≤ᵐ[μ] g := hp.mono (fun _ h => h.le)
  have hgt : 0 < ∫ x, g x ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
    intro he
    have hez := (integral_eq_zero_iff_of_nonneg_ae hnn hg).mp he.symm
    obtain ⟨_,h1,h2⟩ := (hp.and hez).exists
    exact h1.ne' h2
  unfold g at hgt
  have hsum : Integrable (fun x => c*K u x + d*K v x) μ :=
    ((hi u hu).const_mul c).add ((hi v hv).const_mul d)
  rw [integral_sub hsum (hi s hs),
      integral_add ((hi u hu).const_mul c) ((hi v hv).const_mul d),
      integral_const_mul, integral_const_mul] at hgt
  exact sub_pos.mp hgt

/-- The unextended uniform model on L² itself has the interior eigenvalue.
    No extra summands are required for this claim. -/
theorem uniform_atom_free_edge {Λ b : ℝ} (hΛ : 0 < Λ) (hb : 0 < b) :
    let μ := uniformMeasure Λ
    letI := uniformMeasure_isProbability hΛ
    let e := profileEdge μ b
    μ {0} = 0 ∧ (∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = 1 - u/Λ) ∧
    Tendsto (profileF μ b) (𝓝[<] b) atTop ∧ e ∈ Ioo 0 b ∧
    (∀ s ∈ Ioo 0 b, profileF μ b s = 1 ↔ s = e) ∧
    ∃ w : Lp ℝ 2 μ × (ℝ ∙ profileOne μ)ᗮ, w ≠ 0 ∧
      block (profileMulA μ hΛ uniformMeasure_supp) (profileB μ b) w = e • w := by
  intro μ e
  let _ : IsProbabilityMeasure μ := uniformMeasure_isProbability hΛ
  obtain ⟨he,heb,ht⟩ := profileEdge_uniform_interior hΛ hb
  refine ⟨?_,fun _ hu => uniformMeasure_tail hΛ hu,(profile_uniform_diverges hΛ hb).2,
    ⟨he,heb⟩,?_,profile_L2_interior_eigen μ hΛ uniformMeasure_supp he heb ht⟩
  · simp [μ,uniformMeasure]
  intro s hs
  exact ⟨fun h => profile_root_unique μ uniformMeasure_supp hs ⟨he,heb⟩ h ht,
    fun h => h.symm ▸ ht⟩
end Saddle
