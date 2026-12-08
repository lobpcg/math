module

public import PlatosCave.MomentDensity

/-!
# OneBandCheck

Formalization of the single-band (`N = 1`) algebraic limiting case justifying the multi-band /
nonzero-polynomial-defect qualification in the Conclusions of
*Repeated Lanczos eigenvectors as reflections in Plato's cave* (matching the external `OneBand.lean`
audit check):

For `N = 1`, `A = [1]`, any positive horizon `k ≥ 1`, and any perturbation tolerance `t > 0`,
there exists an admissible `k`-step run with:
- strictly positive first local recurrence residual `0 < ε ≤ t`,
- exact zero cross-band leakage (`D E_0 = Π_0 D`, vacuous for `N = 1`),
- exact Rayleigh–Ritz compression `J^* A_* J = L^* A_* L = D A_* L = A`, and
- zero-leak observation norm `‖P‖ = ‖D‖ = √(5 (k + 1))` (polynomial in `k`, independent of `t`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial BigOperators
open MeasureTheory

namespace PlatosCave

/-- Adjacency matrix of the `(k + 1)`-vertex path graph. -/
def pathMat (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

lemma pathMat_isHermitian (k : ℕ) : (pathMat k).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real]
  ext i j
  simp [pathMat, or_comm]

lemma pathMat_mulVec_single (k : ℕ) (j : Fin k) :
    pathMat k *ᵥ (Pi.single j.castSucc (1 : ℝ)) =
      (if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ (1 : ℝ) else 0) +
      Pi.single j.succ (1 : ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pathMat, Matrix.of_apply, Fin.val_castSucc]
  by_cases hj : 0 < j.1
  · simp only [hj, ↓reduceDIte, Pi.single_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | omega | norm_num
  · simp only [hj, ↓reduceDIte, Pi.zero_apply, zero_add, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | omega | norm_num

/-- **One-band polynomial-growth witness**:
For `N = 1`, `A = [1]`, every positive horizon `k ≥ 1`, and every tolerance `t > 0`, setting
`ε = t / (1 + ‖pathMat k‖) ∈ (0, t]` produces a finite admissible run with nonzero first local
residual `‖A e_0 - (1 • e_0 + ε • e_0)‖ = ε` that admits a zero-leak scalar `L²([1-2t, 1+2t], dt)`
realization (Theorem 5.1) of observation norm `‖P‖ = ‖D‖ = √(5 (k + 1))`, independent of `t`. -/
theorem one_band_noisy_zero_leak (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hA : A.IsHermitian := Matrix.isHermitian_one
    let ε : ℝ := t / (1 + ‖pathMat k‖)
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 1)
    let V : Matrix (Fin 1) (Fin (k + 1)) ℝ := Matrix.of fun _ _ => 1
    let r : ℝ := 2 * t
    let hr : 0 < r := by positivity
    let lam := hA.eigenvalues
    let A_star := caveOp lam hr
    let E := fun i : Fin 1 => bandProj lam hr i
    let UA : Matrix (Fin 1) (Fin 1) ℝ := hA.eigenvectorUnitary.1
    let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun i => WithLp.toLp 2 (UA *ᵥ Pi.single i 1)
    let projA : Fin 1 → (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun i => matCLM (Matrix.vecMulVec (v i).ofLp (v i).ofLp)
    0 < ε ∧ ε ≤ t ∧
    ‖matCLM A e0 - ((1 : ℝ) • e0 + ε • e0)‖ = ε ∧
    Nonempty (AdmissibleCertificate A hA (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε) t) ∧
    ∃ (b : CaveSpace lam r) (φ : Fin (k + 1) → CaveSpace lam r)
      (J L : EuclideanSpace ℝ (Fin 1) →L[ℝ] CaveSpace lam r),
      let c : ℝ := (Real.sqrt (5 * (k + 1 : ℝ)))⁻¹
      let D : CaveSpace lam r →L[ℝ] EuclideanSpace ℝ (Fin 1) := c⁻¹ • J.adjoint
      let P : CaveSpace lam r →L[ℝ] CaveSpace lam r := L.comp D
      ‖b‖ = 1 ∧ φ 0 = b ∧ Orthonormal ℝ φ ∧
      (∀ j : Fin k, A_star (φ j.castSucc) =
        ∑ s : Fin (k + 1), tridiagUnder (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε) s j • φ s) ∧
      D.comp L = 1 ∧ P.comp P = P ∧
      ‖D‖ = Real.sqrt (5 * (k + 1 : ℝ)) ∧ ‖P‖ = Real.sqrt (5 * (k + 1 : ℝ)) ∧
      (∀ j : Fin (k + 1), D (φ j) = WithLp.toLp 2 (fun s => V s j)) ∧
      J.adjoint.comp (A_star.comp J) = matCLM A ∧
      L.adjoint.comp (A_star.comp L) = matCLM A ∧
      D.comp (A_star.comp L) = matCLM A ∧
      (∀ i : Fin 1, D.comp (E i) = (projA i).comp D) := by
  intro A hA ε e0 V r hr lam A_star E UA v projA
  have hden_pos : 0 < 1 + ‖pathMat k‖ := by positivity
  have hε_pos : 0 < ε := div_pos ht hden_pos
  have hε_le : ε ≤ t := by
    dsimp only [ε]; rw [div_le_iff₀ hden_pos]
    nlinarith [norm_nonneg (pathMat k)]
  have hres_eq : ‖matCLM A e0 - ((1 : ℝ) • e0 + ε • e0)‖ = ε := by
    have hAe0 : matCLM A e0 = e0 := by
      ext s; change (A *ᵥ e0.ofLp) s = e0.ofLp s; simp [A]
    have hsub : matCLM A e0 - ((1 : ℝ) • e0 + ε • e0) = (-ε) • e0 := by
      rw [hAe0, one_smul]; module
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 ^ 2 := by rw [norm_toLp_sq]; simp [dotProduct, Pi.single_apply]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, he0_norm, mul_one]
  -- Eigenvalue of `A = 1 : Matrix (Fin 1) (Fin 1) ℝ` is `1`
  have hlam0 : lam 0 = 1 := by
    have hUA_L : UAᵀ * UA = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
    have hA_eq : A = UA * Matrix.diagonal lam * UAᵀ := by
      have h := hA.spectral_theorem
      have h' : A = (hA.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ lam) *
          (star (hA.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ)) := by
        simpa [Unitary.conjStarAlgAut_apply] using h
      simpa [UA, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] using h'
    have hmul := real_symm_eigenvector_mulVec hUA_L hA_eq 0
    have h1 : (UA *ᵥ Pi.single 0 (1 : ℝ)) ⬝ᵥ (UA *ᵥ Pi.single 0 (1 : ℝ)) = 1 := by
      rw [isometry_dotProduct hUA_L]; simp [dotProduct, Pi.single_apply]
    have h2 : (A *ᵥ (UA *ᵥ Pi.single 0 (1 : ℝ))) ⬝ᵥ (UA *ᵥ Pi.single 0 (1 : ℝ)) = lam 0 := by
      rw [hmul, smul_dotProduct, smul_eq_mul, h1, mul_one]
    have h3 : (A *ᵥ (UA *ᵥ Pi.single 0 (1 : ℝ))) = UA *ᵥ Pi.single 0 (1 : ℝ) := by simp [A]
    rw [h3, h1] at h2
    exact h2.symm
  -- Build finite admissible certificate `B = I + ε • pathMat k` at radius `t`
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := 1 + ε • pathMat k
  have hB_herm : B.IsHermitian :=
    Matrix.isHermitian_one.add (by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_smul]
      exact congrArg (ε • ·) ((conjTranspose_eq_transpose_real _).symm.trans (pathMat_isHermitian k).eq))
  have hB_norm : ‖B - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)‖ ≤ t := by
    have hdiff : B - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) = ε • pathMat k := by
      dsimp only [B]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [norm_nonneg (pathMat k)]
  have hB_spec : ∀ m : Fin (k + 1), ∃ i : Fin 1, |hB_herm.eigenvalues m - lam i| ≤ t := by
    intro m
    refine ⟨0, ?_⟩
    rw [hlam0]
    have hI_herm : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).IsHermitian := Matrix.isHermitian_one
    obtain ⟨j, hj⟩ := weyl_eigenvalue_enclosure hI_herm hB_herm hB_norm m
    have h1_eig : hI_herm.eigenvalues j = 1 := by
      set U1 := hI_herm.eigenvectorUnitary.1
      have hU1_L : U1ᵀ * U1 = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp hI_herm.eigenvectorUnitary.2
        rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
      have hI_eq : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) =
          U1 * Matrix.diagonal hI_herm.eigenvalues * U1ᵀ := by
        have h := hI_herm.spectral_theorem
        have h' : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) =
            hI_herm.eigenvectorUnitary.1 *
            Matrix.diagonal (RCLike.ofReal ∘ hI_herm.eigenvalues) *
            star hI_herm.eigenvectorUnitary.1 := by
          simpa [Unitary.conjStarAlgAut_apply] using h
        simpa [U1, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] using h'
      have hmul := real_symm_eigenvector_mulVec hU1_L hI_eq j
      have hdot1 : (U1 *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (U1 *ᵥ Pi.single j (1 : ℝ)) = 1 := by
        rw [isometry_dotProduct hU1_L]; simp [dotProduct, Pi.single_apply]
      have hdot2 := congrArg (· ⬝ᵥ (U1 *ᵥ Pi.single j (1 : ℝ))) hmul
      simp only [Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, hdot1, mul_one] at hdot2
      exact hdot2.symm
    rw [h1_eig] at hj
    exact hj
  let u : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun j => WithLp.toLp 2 (Pi.single j 1)
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]
  have hu_rec : ∀ j : Fin k, B *ᵥ (u j.castSucc).ofLp =
      ∑ s : Fin (k + 1), tridiagUnder (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε) s j • (u s).ofLp := by
    intro j
    have htrid : ∀ s : Fin (k + 1), tridiagUnder (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε) s j =
        (if s = j.castSucc then (1 : ℝ) else 0) +
        (if s = j.succ then ε else 0) +
        (if s.1 + 1 = j.1 then ε else 0) := by
      intro s
      simp only [tridiagUnder, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | ring
    simp_rw [htrid, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j.castSucc, Finset.sum_eq_single j.succ]
    · simp only [↓reduceIte, one_smul]
      have hB_apply : B *ᵥ (u j.castSucc).ofLp = (u j.castSucc).ofLp +
          ε • (pathMat k *ᵥ Pi.single j.castSucc (1 : ℝ)) := by
        dsimp only [B, u]
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rw [hB_apply, pathMat_mulVec_single k j, smul_add]
      have hS3 : ∑ s : Fin (k + 1), (if s.1 + 1 = j.1 then ε else 0) • (u s).ofLp =
          ε • (if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ (1 : ℝ) else 0) := by
        by_cases hj0 : 0 < j.1
        · simp only [hj0, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
          · have : j.1 - 1 + 1 = j.1 := by omega
            simp [this, u]
          · intro s _ hs
            have hne : s.1 + 1 ≠ j.1 := fun heq => hs (Fin.ext (by dsimp; omega))
            simp [hne]
          · simp
        · simp only [hj0, ↓reduceDIte, smul_zero]
          refine Finset.sum_eq_zero fun s _ => ?_
          have hne : s.1 + 1 ≠ j.1 := by omega
          simp [hne]
      rw [hS3]
      dsimp only [u]; abel
    · intro s _ hs; simp [hs]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  let cert : AdmissibleCertificate A hA (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε) t :=
    ⟨k + 1, B, hB_herm, u, hu_orth, hB_spec, hu_rec⟩
  -- Apply Proposition 3.4 + Theorem 5.1 on the single band `I_0 = [1 - 2t, 1 + 2t]`
  have hdisj : ∀ i j : Fin 1, i ≠ j → 2 * r < |lam i - lam j| := fun i j hij =>
    (hij (Subsingleton.elim i j)).elim
  obtain ⟨w, w_min, w_max, hw_smooth, hw_min_pos, hw_lo, hw_hi, _, _, hp0, hrec_p, horth_w⟩ :=
    prop_moments_known (r := r) zero_lt_one hA (fun _ => hε_pos) ht.le (by dsimp only [r]; linarith) cert
  have hw_meas : AEStronglyMeasurable w (caveMeasure lam r) :=
    hw_smooth.continuous.aestronglyMeasurable
  -- Show `bandGram lam r w p 0 = 1` and `H_val 0 = k + 1`
  have hband_eq_cave : bandSet lam r 0 = caveSet lam r := by
    ext x; simp [caveSet, bandSet]
  have hG0 : bandGram lam r w (lanczosPoly (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε)) 0 = 1 := by
    ext j l
    simp only [bandGram, Matrix.of_apply, hband_eq_cave, Matrix.one_apply]
    exact horth_w j l
  have hv0_sq : (v 0).ofLp 0 ^ 2 = 1 := by
    have hUA_L : UAᵀ * UA = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_real] at h
    have h1 : (v 0).ofLp ⬝ᵥ (v 0).ofLp = 1 := by
      dsimp only [v]; rw [isometry_dotProduct hUA_L]; simp [dotProduct, Pi.single_apply]
    simpa [dotProduct, sq] using h1
  have hH0 : (Vᵀ *ᵥ (v 0).ofLp) ⬝ᵥ
      ((bandGram lam r w (lanczosPoly (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε)) 0)⁻¹ *ᵥ
        (Vᵀ *ᵥ (v 0).ofLp)) = (k + 1 : ℝ) := by
    have h1inv : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹ = 1 := by simp
    rw [hG0, h1inv, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, V, Matrix.of_apply,
      Fin.sum_univ_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    rw [← sq, hv0_sq, mul_one]
  have hMH : max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
      (fun i : Fin 1 => (Vᵀ *ᵥ (v i).ofLp) ⬝ᵥ
        ((bandGram lam r w (lanczosPoly (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε)) i)⁻¹ *ᵥ
          (Vᵀ *ᵥ (v i).ofLp)))) = (k + 1 : ℝ) := by
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩)
        (fun i : Fin 1 => (Vᵀ *ᵥ (v i).ofLp) ⬝ᵥ
          ((bandGram lam r w (lanczosPoly (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => ε)) i)⁻¹ *ᵥ
            (Vᵀ *ᵥ (v i).ofLp))) = (k + 1 : ℝ) := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; simp [Fin.eq_zero x]
      simp only [huniv, Finset.sup'_singleton, hH0]
    rw [hsup, max_eq_right]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨_, _, _, b, φ, J, L, hb_norm, hφ0, hφ_orth, _, hφ_rec, _, _, hDL, hPP, hD_norm, hP_norm,
      _, hDObs, _, hJAJ, hLAL, hDAL, _, _, hDE, _, _, _⟩ :=
    platos_cave_theorem zero_lt_one hA hr hdisj (V := V) hw_min_pos hw_meas hw_lo hw_hi hp0 hrec_p horth_w
  rw [hMH] at hD_norm hP_norm hDL hPP hDObs hDAL hDE
  refine ⟨hε_pos, hε_le, hres_eq, ⟨cert⟩, b, φ, J, L,
    hb_norm, hφ0, hφ_orth, hφ_rec, hDL, hPP, hD_norm.trans (inv_inv _), hP_norm.trans (inv_inv _),
    hDObs, hJAJ, hLAL, hDAL, hDE⟩

end PlatosCave
