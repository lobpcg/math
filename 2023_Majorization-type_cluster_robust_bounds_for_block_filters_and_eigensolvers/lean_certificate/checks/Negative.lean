import MajorizationBounds

/-!
Negative, sharpness, and hypothesis-necessity controls for `MajorizationBounds`:
1. Weak majorization does not imply componentwise `≤`: `[2, 2] ≺_w [3, 1]` while `2 > 1`.
2. Weak majorization does not imply strong majorization: `[1, 1] ≺_w [2, 1]` with unequal sums.
3. Nonincreasing ordering of `Φ_τ` is essential: `[6, 1]` is not weakly majorized by `[2, 3]`.
4. Lemma 3.1 requires `∠(𝒳, 𝒴) < π/2`: orthogonal `X = e_0, Ỹ = e_1` yield singular `Xᴴ Ỹ = 0`.
5. Lemma 3.3 requires `f(λ_i) ≠ 0`: zero filter value collapses `F * Y` to rank 0.
6. Theorem 4.2 requires `λ_p > λ_{p+1}`: at zero gap `γ = 0`, `σ_p = 1` for every Krylov degree.
7. Exact sharpness witnesses for Theorems 3.5 & 3.8 (exact equality in all components & partial sums).
8. Strict improvement of Theorem 4.2 eqs. (4.4)–(4.5) over Li–Zhang eqs. (4.6)–(4.7) (`8/15 < 2/3`
   and `34/225 < 2/9`).
-/

open scoped Matrix ComplexOrder

namespace MajorizationBounds.Controls

/-- Control 1: `[2, 2] ≺_w [3, 1]` holds without componentwise dominance. -/
example : (![(2 : ℝ), 2] ≺_w ![(3 : ℝ), 1]) ∧
    ¬ (∀ i : Fin 2, (![(2 : ℝ), 2]) i ≤ (![(3 : ℝ), 1]) i) :=
  control_weak_majorizes_not_componentwise

/-- Control 2: `[1, 1] ≺_w [2, 1]` holds while strong majorization fails. -/
example : (![(1 : ℝ), 1] ≺_w ![(2 : ℝ), 1]) ∧ ¬ StrongMajorizes ![(1 : ℝ), 1] ![(2 : ℝ), 1] :=
  control_weak_majorizes_not_strong

/-- Control 3: Reversing `Φ_τ`'s descending order violates majorization (`6 + 1 = 7 > 5 = 2 + 3`). -/
example : ¬ (![(6 : ℝ), 1] ≺_w ![(2 : ℝ), 3]) :=
  control_reversed_order_breaks_majorization

/-- Control 4: Orthogonal subspaces (`∠(𝒳, 𝒴) = π/2`) break invertibility of `Xᴴ Ỹ` in Lemma 3.1. -/
example :
    let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let Yt : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    Xᴴ * X = 1 ∧ Ytᴴ * Yt = 1 ∧ ¬ IsUnit (Xᴴ * Yt).det :=
  control_orthogonal_subspaces_singular

/-- Control 5: A vanishing filter value `f(λ_0) = 0` breaks full rank of `Y' = F Y` in Lemma 3.3. -/
example :
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let Y : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    ¬ ((F * Y)ᴴ * (F * Y)).PosDef :=
  control_zero_filter_rank_drop

/-- Control 6: Zero spectral gap yields `σ = 1` for every Chebyshev degree `l`. -/
example (l : ℕ) : chebSigma l 0 1 1 = 1 :=
  control_zero_gap_cheb_no_decay l 0 1

/-- Control 7: Concrete `4 × 4` witness (`p = 2`) attaining exact equality in Theorem 3.5 with
`a = [1/2, 1/4]`, `b = [1, 1/2]`, `d = [2, 1]`, giving `tanΘ(𝒳, 𝒴') = [1, 1/8]`. -/
example :
    ∃ (S : NormalFilter 4 2) (Y UY V' : Matrix (Fin 4) (Fin 2) ℂ),
      S.Xᴴ * Y = 1 ∧ UYᴴ * UY = 1 ∧ V'ᴴ * V' = 1 ∧
      tanAngles le_rfl S.X UY 0 = 2 ∧ tanAngles le_rfl S.X UY 1 = 1 ∧
      tanAngles le_rfl S.X V' 0 = 1 ∧ tanAngles le_rfl S.X V' 1 = 1 / 8 := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let b : Fin 2 → ℝ := ![1, 1 / 2]
  let d : Fin 2 → ℝ := ![2, 1]
  have ha_pos : ∀ j : Fin 2, 0 < a j := fun j => by fin_cases j <;> norm_num [a]
  have ha_anti : Antitone a := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num [a]
  have hb_nn : ∀ j : Fin 2, 0 ≤ b j := fun j => by fin_cases j <;> norm_num [b]
  have hb_anti : Antitone b := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num [b]
  have hd_nn : ∀ j : Fin 2, 0 ≤ d j := fun j => by fin_cases j <;> norm_num [d]
  have hd_anti : Antitone d := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num [d]
  obtain ⟨S, Y, UY, V', _, _, _, _, hXY, hUY, _, _, _, hV', _, _, _, _, _, htanY, htanV⟩ :=
    sharpness_witness_theorem_3_5 2 a b d ha_pos ha_anti hb_nn hb_anti hd_nn hd_anti
  refine ⟨S, Y, UY, V', hXY, hUY, hV', ?_, ?_, ?_, ?_⟩
  · simpa [d] using htanY 0
  · simpa [d] using htanY 1
  · have := htanV 0; norm_num [a, b, d] at this; exact this
  · have := htanV 1; norm_num [a, b, d] at this; exact this

/-- Control 8: Concrete `4 × 4` Hermitian witness (`p = 2`) attaining exact equality in
Lemma 3.7 and Theorem 3.8 simultaneously. -/
example :
    ∃ (H : HermitianFilter 4 2) (V' : Matrix (Fin 4) (Fin 2) ℂ),
      V'ᴴ * V' = 1 ∧
      (2 - H.ritzVals V' 1) / (H.ritzVals V' 1 - 0) = 1 ∧
      (2 - H.ritzVals V' 0) / (H.ritzVals V' 0 - 0) = 1 / 16 := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let d : Fin 2 → ℝ := ![2, 1]
  have ha_pos : ∀ j : Fin 2, 0 < a j := fun j => by fin_cases j <;> norm_num [a]
  have ha_anti : Antitone a := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num [a]
  have hd_nn : ∀ j : Fin 2, 0 ≤ d j := fun j => by fin_cases j <;> norm_num [d]
  have hd_anti : Antitone d := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num [d]
  obtain ⟨H, V', _, hV', _, hquot⟩ :=
    sharpness_witness_theorem_3_8 (p := 2) (by decide) (lamMin := 0) (lamTop := 2) (by norm_num)
      a d 1 ha_pos ha_anti (by norm_num) hd_nn hd_anti
  refine ⟨H, V', hV', ?_, ?_⟩
  · have h0 := hquot 0
    have hrev0 : Fin.rev (0 : Fin 2) = 1 := by decide
    rw [hrev0] at h0
    norm_num [a, d] at h0; rw [sub_zero]; exact h0
  · have h1 := hquot 1
    have hrev1 : Fin.rev (1 : Fin 2) = 0 := by decide
    rw [hrev1] at h1
    norm_num [a, d] at h1; rw [sub_zero]; exact h1

/-- Control 9: Strict improvement of Theorem 4.2 eqs. (4.4)–(4.5) over Li–Zhang eqs. (4.6)–(4.7). -/
example :
    chebSigma 1 0 1 2 + chebSigma 1 0 1 3 < chebSigma 1 0 1 2 + chebSigma 1 0 1 2 ∧
    chebSigma 1 0 1 2 ^ 2 + chebSigma 1 0 1 3 ^ 2 <
      chebSigma 1 0 1 2 ^ 2 + chebSigma 1 0 1 2 ^ 2 := by
  obtain ⟨h0, h1, hlt1, hlt2⟩ := strict_improvement_over_li_zhang
  exact ⟨by simpa using hlt1, by simpa using hlt2⟩

end MajorizationBounds.Controls
