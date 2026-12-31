import Saddle.CapExample
import Mathlib.Analysis.SpecificLimits.Basic

namespace Saddle
open Filter Set
open scoped Topology

theorem root_le_coercivity {b m c : ℝ} (hb : 0<b) (hc : 0<c) (hcm : c≤m) :
    root b m c ≤ c := by
  obtain ⟨hr,hp⟩ := root_spec hb hc hcm
  have rle := hr.2.trans (min_le_left ..)
  unfold cubic at hp
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right (a:=b^2) _ (sq_pos_of_pos hb)
  nlinarith only [hp,mul_nonneg (sq_nonneg (root b m c)) (sub_nonneg.mpr rle)]

/-- The one-angle loss is asymptotically quadratic with sharp leading constant m. -/
theorem small_angle_ratio_limit {b m : ℝ} (hb : 0<b) (hm : 0<m) :
    Tendsto (fun k : ℝ => root b m (m*k^2)/(m*k^2)) (𝓝[>] 0) (𝓝 1) := by
  let L := 𝓝[>] (0:ℝ)
  let r := fun k : ℝ => root b m (m*k^2)
  have pos : ∀ᶠ k in L, 0<k := self_mem_nhdsWithin
  have small : ∀ᶠ k in L, k<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have lim : Tendsto (fun k : ℝ => m*k^2) L (𝓝 0) := by
    have hId : Tendsto (fun k : ℝ => k) L (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hId.pow 2).const_mul m
  have props : ∀ᶠ k in L, 0<m*k^2 ∧ m*k^2≤m := by
    filter_upwards [pos,small] with k hk hk1
    refine ⟨mul_pos hm (sq_pos_of_pos hk),?_⟩
    nlinarith only [mul_nonneg hm.le (mul_nonneg (sub_nonneg.mpr hk1.le) (show 0 ≤ 1+k by linarith))]
  have rlim : Tendsto r L (𝓝 0) := by
    apply squeeze_zero' _ _ lim
    · filter_upwards [props] with k hk; exact (root_spec hb hk.1 hk.2).1.1.le
    · filter_upwards [props] with k hk; exact root_le_coercivity hb hk.1 hk.2
  have denlim : Tendsto (fun k => b^2+m*r k-(r k)^2) L (𝓝 (b^2)) := by
    simpa using ((tendsto_const_nhds (x:=b^2)).add (rlim.const_mul m)).sub (rlim.pow 2)
  have hratio := (tendsto_const_nhds (x:=b^2)).div denlim (pow_ne_zero 2 hb.ne')
  have equals : (fun k => b^2/(b^2+m*r k-(r k)^2)) =ᶠ[L] (fun k => r k/(m*k^2)) := by
    filter_upwards [props] with k hk
    have h := (root_spec hb hk.1 hk.2).2
    change cubic b m (m*k^2) (r k) = 0 at h
    unfold cubic at h
    have eq : (m*k^2)*b^2=(r k)*(b^2+m*r k-(r k)^2) := by linarith only [h]
    have nz : b^2+m*r k-(r k)^2≠0 := by
      intro hh; rw [hh,mul_zero] at eq; exact (mul_ne_zero hk.1.ne' (pow_ne_zero 2 hb.ne')) eq
    exact (div_eq_div_iff nz hk.1.ne').mpr (by linarith only [eq])
  simpa [div_self (pow_ne_zero 2 hb.ne'),r,L] using hratio.congr' equals

theorem negative_endpoint_limit {b : ℝ} (hb : 0<b) :
    Tendsto (fun M : ℝ => 2*b^2/(Real.sqrt (M^2+4*b^2)+M)) atTop (𝓝 0) := by
  have lim : Tendsto (fun M : ℝ => 2*b^2/M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    exact div_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) hM.le)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    exact div_le_div_of_nonneg_left (by positivity) hM (le_add_of_nonneg_left (Real.sqrt_nonneg _))
end Saddle
