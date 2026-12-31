import Saddle.Benchmark
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

namespace Saddle
open ContinuousLinearMap
abbrev TailSpace := lp (fun _ : ℕ => ℝ) 2

/-- The first coefficient is t/2, matching the manuscript's indexing from one. -/
noncomputable def tailCoefficient (t : ℝ) (i : ℕ) : ℝ := t/((i:ℝ)+2)

theorem tailCoefficient_bounds {t : ℝ} (ht : 0<t) (i : ℕ) :
    0<tailCoefficient t i ∧ tailCoefficient t i < t := by
  have h : 0 < (i:ℝ)+2 := by positivity
  refine ⟨div_pos ht h,(div_lt_iff₀ h).mpr ?_⟩
  nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) i)]

noncomputable def tailDiagonal (t : ℝ) (ht : 0<t) : TailSpace →L[ℝ] TailSpace :=
  lp.mapCLM 2 (fun i : ℕ => tailCoefficient t i • ContinuousLinearMap.id ℝ ℝ) ht.le
    (fun i => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tailCoefficient_bounds ht i).1]
      simpa using (tailCoefficient_bounds ht i).2.le)

theorem tailDiagonal_apply (t : ℝ) (ht : 0<t) (x : TailSpace) (i : ℕ) :
    tailDiagonal t ht x i = tailCoefficient t i*x i := rfl

theorem tailDiagonal_positive (t : ℝ) (ht : 0<t) : (tailDiagonal t ht).IsPositive := by
  apply ((tailDiagonal t ht).isPositive_iff).mpr
  constructor
  · intro x y
    change (∑' i, y i*(tailCoefficient t i*x i)) = ∑' i, (tailCoefficient t i*y i)*x i
    apply tsum_congr
    intro i; ring
  · intro x
    change 0 ≤ ∑' i, x i*(tailCoefficient t i*x i)
    apply tsum_nonneg
    intro i
    nlinarith [mul_nonneg (tailCoefficient_bounds ht i).1.le (sq_nonneg (x i))]

theorem tailDiagonal_injective (t : ℝ) (ht : 0<t) : Function.Injective (tailDiagonal t ht) := by
  intro x y h
  ext i
  exact (mul_left_cancel₀ (tailCoefficient_bounds ht i).1.ne') (congrArg (fun u : TailSpace => u i) h)

theorem tailDiagonal_single (t : ℝ) (ht : 0<t) (i : ℕ) :
    tailDiagonal t ht (lp.single 2 i (1:ℝ)) = tailCoefficient t i • lp.single 2 i 1 := by
  ext j
  by_cases h : j=i
  · subst j
    simp [tailDiagonal_apply]
  · simp [tailDiagonal_apply,h]

theorem tailDiagonal_range_not_closed (t : ℝ) (ht : 0<t) :
    ¬ IsClosed (Set.range (tailDiagonal t ht)) := by
  intro hc
  obtain ⟨K,hK⟩ := (tailDiagonal t ht).antilipschitz_of_injective_of_isClosed_range
    (tailDiagonal_injective t ht) hc
  obtain ⟨i,hi⟩ := exists_nat_gt ((K:ℝ)*t)
  let e : TailSpace := lp.single 2 i 1
  have he : ‖e‖=1 := by simp [e,lp.norm_single (p:=2) (by norm_num : (0:ENNReal)<2)]
  have h := hK.le_mul_dist e 0
  rw [map_zero,dist_zero_right,dist_zero_right,he,tailDiagonal_single,norm_smul,
    Real.norm_eq_abs,abs_of_pos (tailCoefficient_bounds ht i).1] at h
  change 1 ≤ (K:ℝ)*(tailCoefficient t i*‖e‖) at h
  rw [he,mul_one] at h
  have hi' : (0:ℝ) < (i:ℝ)+2 := by positivity
  unfold tailCoefficient at h
  field_simp [hi.ne] at h
  linarith

/-- The entire added infinite-dimensional block, including spectral limit points,
excludes every positive shift strictly below b. -/
theorem tail_block_exclusion (t b : ℝ) (ht : 0<t) {s : ℝ} (hs : 0<s) (hsb : s<b) :
    s ∉ spectrum ℝ (block (tailDiagonal t ht) (b • ContinuousLinearMap.id ℝ TailSpace)) := by
  let A := tailDiagonal t ht
  let B := b • ContinuousLinearMap.id ℝ TailSpace
  apply (spectrum_iff_pencil A B hs.ne').mpr
  have hc : 0 < b^2-s^2 := by nlinarith [mul_pos (sub_pos.mpr hsb) (by linarith : 0<b+s)]
  apply coercive_bijective (pencilMap A B s) hc
  intro x
  rw [pencil_energy]
  unfold energy
  have hpos := (tailDiagonal_positive t ht).inner_nonneg_left x
  have eqB : ‖B x‖=b*‖x‖ := by
    change ‖b • x‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hs.trans hsb)]
  rw [eqB]
  nlinarith [mul_nonneg hs.le hpos]
section DirectSum
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Direct sums retain both component spectra, including non-eigenvalues. -/
theorem direct_sum_spectrum (T : E →L[ℝ] E) (U : F →L[ℝ] F) :
    spectrum ℝ (T.prodMap U) = spectrum ℝ T ∪ spectrum ℝ U := by
  ext s
  apply not_iff_not.mp
  simp only [Set.mem_union,not_or,spectrum.notMem_iff,ContinuousLinearMap.isUnit_iff_bijective]
  let f := algebraMap ℝ (E →L[ℝ] E) s - T
  let g := algebraMap ℝ (F →L[ℝ] F) s - U
  change Function.Bijective (Prod.map f g) ↔ Function.Bijective f ∧ Function.Bijective g
  constructor
  · rintro ⟨hi,ho⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro x y e
      exact congrArg Prod.fst (hi (show Prod.map f g (x,0)=Prod.map f g (y,0) by simp [e]))
    · intro x; obtain ⟨z,hz⟩ := ho (x,0); exact ⟨z.1,congrArg Prod.fst hz⟩
    · intro x y e
      exact congrArg Prod.snd (hi (show Prod.map f g (0,x)=Prod.map f g (0,y) by simp [e]))
    · intro x; obtain ⟨z,hz⟩ := ho (0,x); exact ⟨z.2,congrArg Prod.snd hz⟩
  · rintro ⟨hf,hg⟩
    exact ⟨fun x y he => Prod.ext (hf.1 (congrArg Prod.fst he)) (hg.1 (congrArg Prod.snd he)),
      fun x => by
        obtain ⟨y,hy⟩ := hf.2 x.1
        obtain ⟨z,hz⟩ := hg.2 x.2
        exact ⟨(y,z),Prod.ext hy hz⟩⟩

/-- Appending these infinitely many saddle pairs preserves any attained
least positive spectral value at or below b. -/
theorem nonclosed_tail_preserves_edge (T : E →L[ℝ] E) (t b r : ℝ) (ht : 0<t)
    (hr : IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ T} r) (hrb : r≤b) :
    IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ
      (T.prodMap (block (tailDiagonal t ht) (b • ContinuousLinearMap.id ℝ TailSpace)))} r := by
  rw [direct_sum_spectrum]
  refine ⟨⟨hr.1.1,Or.inl hr.1.2⟩,?_⟩
  rintro s ⟨hs,h|h⟩
  · exact hr.2 ⟨hs,h⟩
  · by_contra! hlt
    exact tail_block_exclusion t b ht hs (hlt.trans_le hrb) h

-- Nonclosedness also holds for the full, enlarged leading operator.
omit [CompleteSpace E] in
theorem nonclosed_leading_direct_sum (A : E →L[ℝ] E) (t : ℝ) (ht : 0<t) :
    ¬ IsClosed (Set.range (A.prodMap (tailDiagonal t ht))) := by
  intro h
  have hpre := h.preimage (continuous_const.prodMk continuous_id : Continuous (fun x : TailSpace => ((0:E),x)))
  apply tailDiagonal_range_not_closed t ht
  convert hpre using 1
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(0,y),Prod.ext (map_zero A) rfl⟩
  · rintro ⟨z,hz⟩
    exact ⟨z.2,congrArg Prod.snd hz⟩
end DirectSum
end Saddle
