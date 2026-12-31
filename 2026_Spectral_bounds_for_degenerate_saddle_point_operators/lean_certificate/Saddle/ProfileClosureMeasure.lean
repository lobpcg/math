import Saddle.ProfileSharpness

namespace Saddle
open Set MeasureTheory Filter
open scoped Topology ENNReal

/-- Closed upper tails on the measured interval determine every closed ray. -/
theorem profile_ray {Λ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ (Icc 0 Λ)ᶜ = 0) {G : ℝ → ℝ}
    (ht : ∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = G u) (u : ℝ) :
    μ.real (Ici u) = profileExt Λ G u := by
  unfold profileExt
  split_ifs with hu hv
  · have he : Ici u =ᵐ[μ] (univ : Set ℝ) := by
      filter_upwards [ae_mem_Icc_of_compl_zero hs] with x hx
      exact ⟨fun _ => trivial, fun _ => hu.trans hx.1⟩
    rw [measureReal_congr he, probReal_univ]
  · have he : Ici u =ᵐ[μ] Icc u Λ := by
      filter_upwards [ae_mem_Icc_of_compl_zero hs] with x hx
      exact ⟨fun h => ⟨h,hx.2⟩,fun h => h.1⟩
    rw [measureReal_congr he, ht u ⟨not_le.mp hu,hv⟩]
  · have he : Ici u =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Icc_of_compl_zero hs] with x hx
      exact ⟨fun h => (hv (le_trans h hx.2)).elim, fun h => False.elim h⟩
    rw [measureReal_congr he,measureReal_empty]

/-- Uniqueness includes both endpoints and any prescribed terminal atom. -/
theorem profile_probability_unique {Λ : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {G : ℝ → ℝ}
    (hm : μ (Icc 0 Λ)ᶜ = 0) (hn : ν (Icc 0 Λ)ᶜ = 0)
    (ht : ∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = G u)
    (ht' : ∀ u ∈ Ioc 0 Λ, ν.real (Icc u Λ) = G u) : μ = ν := by
  apply Measure.ext_of_Ici
  intro u
  have he := (profile_ray hm ht u).trans (profile_ray hn ht' u).symm
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal he

/-- The missing right limit is exactly the atom at the origin. -/
theorem profile_tail_limit {Λ : ℝ} (hΛ : 0 < Λ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hs : μ (Icc 0 Λ)ᶜ = 0) {G : ℝ → ℝ}
    (ht : ∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = G u) :
    Tendsto G (𝓝[>] 0) (𝓝 (1 - μ.real {0})) ∧
    μ.real {0} = 1 - Function.rightLim G 0 := by
  have hupper : Tendsto (fun u => μ.real (Icc (0-u) (0+u))) (𝓝[>] 0) (𝓝 (μ.real {0})) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top μ {0})).comp
      ((tendsto_measure_Icc_nhdsWithin_right μ 0).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hlim : Tendsto (fun u => μ.real (Ico 0 u)) (𝓝[>] 0) (𝓝 (μ.real {0})) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact measureReal_mono (singleton_subset_iff.mpr ⟨le_rfl,hu⟩)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      refine measureReal_mono (fun x hx => ⟨?_,?_⟩)
      · linarith [hx.1]
      · linarith [hx.2]
  have htend : Tendsto G (𝓝[>] 0) (𝓝 (1 - μ.real {0})) := by
    refine (tendsto_const_nhds.sub hlim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hΛ] with u hu
    have hi : μ.real (Icc 0 Λ) = 1 := by
      have he : Icc 0 Λ =ᵐ[μ] (univ : Set ℝ) := by
        filter_upwards [ae_mem_Icc_of_compl_zero hs] with x hx
        exact ⟨fun _ => trivial,fun _ => hx⟩
      rw [measureReal_congr he,probReal_univ]
    have hd : Disjoint (Ico 0 u) (Icc u Λ) :=
      disjoint_left.mpr (fun _ h1 h2 => h1.2.not_ge h2.1)
    rw [← Ico_union_Icc_eq_Icc hu.1.le hu.2.le,measureReal_union hd measurableSet_Icc,
      ht _ ⟨hu.1,hu.2.le⟩] at hi
    linarith
  refine ⟨htend,?_⟩
  rw [rightLim_eq_of_tendsto htend]
  ring

/-- Existence, uniqueness and mass at zero for the actual Stieltjes construction. -/
theorem profileMeasure_complete {Λ : ℝ} (hΛ : 0 < Λ) {G : ℝ → ℝ}
    (hr : ∀ u ∈ Ioc 0 Λ, 0 ≤ G u ∧ G u ≤ 1)
    (ha : AntitoneOn G (Ioc 0 Λ))
    (hl : ∀ u ∈ Ioc 0 Λ, ContinuousWithinAt G (Iic u) u) :
    let μ := profileMeasure hr ha
    IsProbabilityMeasure μ ∧ μ (Icc 0 Λ)ᶜ = 0 ∧
    (∀ u ∈ Ioc 0 Λ, μ.real (Icc u Λ) = G u) ∧
    μ.real {0} = 1 - Function.rightLim G 0 ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Icc 0 Λ)ᶜ = 0 →
      (∀ u ∈ Ioc 0 Λ, ν.real (Icc u Λ) = G u) → ν = μ := by
  intro μ
  obtain ⟨hp, hs, ht⟩ := profileMeasure_spec hΛ hr ha hl
  exact ⟨hp, hs, ht, (profile_tail_limit hΛ hs ht).2,
    fun _ _ hs' ht' => profile_probability_unique hs' hs ht' ht⟩

/-- The divergence asserted for the uniform example, including the logarithm itself. -/
theorem profile_uniform_diverges {Λ b : ℝ} (hΛ : 0 < Λ) (hb : 0 < b) :
    Tendsto (fun s => Real.log (1 + s * Λ / (b ^ 2 - s ^ 2))) (𝓝[<] b) atTop ∧
    Tendsto (profileF (uniformMeasure Λ) b) (𝓝[<] b) atTop := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[<] b) (𝓝 b) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hd : Tendsto (fun s => b ^ 2 - s ^ 2) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by have h := (tendsto_const_nhds (x:=b^2)).sub (hs.pow 2); rw [sub_self] at h; exact h,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs'
    exact show 0 < b ^ 2 - s ^ 2 by nlinarith [hs'.1, hs'.2]
  have hdiv : Tendsto (fun s => s * Λ / (b ^ 2 - s ^ 2)) (𝓝[<] b) atTop := by
    simp only [div_eq_mul_inv]
    exact (hs.mul_const Λ).pos_mul_atTop (mul_pos hb hΛ) (tendsto_inv_nhdsGT_zero.comp hd)
  have hlog : Tendsto (fun s => Real.log (1 + s * Λ / (b ^ 2 - s ^ 2))) (𝓝[<] b) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ hdiv)
  have hmul := ((tendsto_const_nhds (x:=b^2)).div (hs.mul_const Λ)
    (mul_pos hb hΛ).ne').pos_mul_atTop (by positivity) hlog
  refine ⟨hlog,hmul.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hb] with s hs'
  exact (profileF_uniform hΛ hs'.1 hs'.2).symm

end Saddle
