module

public import MajorizationBounds.SingularValues

/-!
# PrincipalAngles

Principal angles between complex subspaces, cosine and tangent angle tuples
`cosAngles` and `tanAngles`, Moore–Penrose pseudoinverse for full-column-rank
matrices, **Lemma 2.1** (`lm:tangentform`: singular-value representation of
tangent principal angles via `V⊥ᴴ Ũ (Vᴴ Ũ)†` and its `ℓ²` operator norm),
and subspace-enlargement / column-restriction monotonicity lemmas supporting
Sections 2.2, 3, and 4 of:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder

namespace MajorizationBounds

section PseudoinverseFullCol

/-- Left Moore–Penrose pseudoinverse `M† = (Mᴴ M)⁻¹ Mᴴ` for a matrix `M` with full column rank
(i.e. `(Mᴴ * M).PosDef`). -/
noncomputable def pinvFullCol {t s : ℕ} (M : Matrix (Fin t) (Fin s) ℂ) :
    Matrix (Fin s) (Fin t) ℂ :=
  (Mᴴ * M)⁻¹ * Mᴴ

lemma isUnit_det_of_posDef {s : ℕ} {G : Matrix (Fin s) (Fin s) ℂ} (hG : G.PosDef) :
    IsUnit G.det := by
  rw [isUnit_iff_ne_zero, hG.1.det_eq_prod_eigenvalues]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact Complex.ofReal_ne_zero.mpr (hG.eigenvalues_pos i).ne'

lemma pinvFullCol_mul_self {t s : ℕ} {M : Matrix (Fin t) (Fin s) ℂ}
    (hM : (Mᴴ * M).PosDef) :
    pinvFullCol M * M = 1 := by
  unfold pinvFullCol
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hM)

lemma pinvFullCol_mul_conjTranspose {t s : ℕ} {M : Matrix (Fin t) (Fin s) ℂ}
    (hM : (Mᴴ * M).PosDef) :
    pinvFullCol M * (pinvFullCol M)ᴴ = (Mᴴ * M)⁻¹ := by
  unfold pinvFullCol
  have hH : (Mᴴ * M).IsHermitian := hM.1
  have hinvH : ((Mᴴ * M)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hH.eq]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hinvH.eq]
  calc (Mᴴ * M)⁻¹ * Mᴴ * (M * (Mᴴ * M)⁻¹)
      = ((Mᴴ * M)⁻¹ * (Mᴴ * M)) * (Mᴴ * M)⁻¹ := by simp [Matrix.mul_assoc]
    _ = (Mᴴ * M)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hM), Matrix.one_mul]

/-- The four Penrose axioms for `pinvFullCol M` when `Mᴴ * M` is positive definite. -/
lemma pinvFullCol_penrose {t s : ℕ} {M : Matrix (Fin t) (Fin s) ℂ}
    (hM : (Mᴴ * M).PosDef) :
    M * pinvFullCol M * M = M ∧
    pinvFullCol M * M * pinvFullCol M = pinvFullCol M ∧
    (M * pinvFullCol M).IsHermitian ∧
    (pinvFullCol M * M).IsHermitian := by
  have h1 : pinvFullCol M * M = 1 := pinvFullCol_mul_self hM
  refine ⟨by rw [Matrix.mul_assoc, h1, Matrix.mul_one],
          by rw [h1, Matrix.one_mul], ?_, by rw [h1]; exact Matrix.isHermitian_one⟩
  have hinvH : ((Mᴴ * M)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM.1.eq]
  unfold pinvFullCol
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hinvH.eq, Matrix.mul_assoc]

/-- Right multiplication of a full-column-rank matrix `M` by an invertible square matrix `G`
transforms `pinvFullCol (M * G) = G⁻¹ * pinvFullCol M`. -/
lemma pinvFullCol_mul_invertible {t s : ℕ} {M : Matrix (Fin t) (Fin s) ℂ}
    (hM : (Mᴴ * M).PosDef) {G Ginv : Matrix (Fin s) (Fin s) ℂ}
    (hGL : Ginv * G = 1) (hGR : G * Ginv = 1) :
    pinvFullCol (M * G) = Ginv * pinvFullCol M := by
  have hGdet : IsUnit G.det := Matrix.isUnit_det_of_left_inverse hGL
  have hGHdet : IsUnit Gᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hGdet))
  have hGinvH : Ginvᴴ * Gᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hGR
  have hprod : ((M * G)ᴴ * (M * G)) * (Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ) = 1 := by
    calc ((M * G)ᴴ * (M * G)) * (Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ)
        = Gᴴ * (Mᴴ * M) * (G * Ginv) * (Mᴴ * M)⁻¹ * Ginvᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Gᴴ * ((Mᴴ * M) * (Mᴴ * M)⁻¹) * Ginvᴴ := by
            rw [hGR, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Gᴴ * Ginvᴴ := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hM), Matrix.mul_one]
      _ = 1 := by
            simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hGL
  have hinv_eq : ((M * G)ᴴ * (M * G))⁻¹ = Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ := by
    have hdetMG : IsUnit ((M * G)ᴴ * (M * G)).det := by
      have hEq : (M * G)ᴴ * (M * G) = Gᴴ * (Mᴴ * M) * G := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq, Matrix.det_mul, Matrix.det_mul]
      exact (hGHdet.mul (isUnit_det_of_posDef hM)).mul hGdet
    calc ((M * G)ᴴ * (M * G))⁻¹
        = ((M * G)ᴴ * (M * G))⁻¹ * (((M * G)ᴴ * (M * G)) * (Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ)) := by
            rw [hprod, Matrix.mul_one]
      _ = (((M * G)ᴴ * (M * G))⁻¹ * ((M * G)ᴴ * (M * G))) * (Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ) := by
            simp [Matrix.mul_assoc]
      _ = Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ := by
            rw [Matrix.nonsing_inv_mul _ hdetMG, Matrix.one_mul]
  unfold pinvFullCol
  rw [hinv_eq, Matrix.conjTranspose_mul]
  calc Ginv * (Mᴴ * M)⁻¹ * Ginvᴴ * (Gᴴ * Mᴴ)
      = Ginv * (Mᴴ * M)⁻¹ * (Ginvᴴ * Gᴴ) * Mᴴ := by simp [Matrix.mul_assoc]
    _ = Ginv * ((Mᴴ * M)⁻¹ * Mᴴ) := by rw [hGinvH, Matrix.mul_one, Matrix.mul_assoc]

/-- If `M.mulVec` is injective, then `Mᴴ * M` is positive definite. -/
lemma posDef_conjTranspose_mul_self_of_injective {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hM : Function.Injective M.mulVec) :
    (Mᴴ * M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self M).1, fun x hx => ?_⟩
  have hMx : M *ᵥ x ≠ 0 := fun h0 => hx (hM (by rwa [Matrix.mulVec_zero]))
  have hpos : 0 < ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hMx ?_)
    ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have hEq : star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = ((‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_mulVec_dotProduct_mulVec]
    exact star_dotProduct_self_eq_ofReal_norm_sq (WithLp.toLp 2 (M *ᵥ x))
  rw [hEq, Complex.lt_def]
  exact ⟨hpos, rfl⟩

/-- For square invertible `M`, `pinvFullCol M = M⁻¹`. -/
lemma pinvFullCol_eq_inv_of_square {s : ℕ} {M : Matrix (Fin s) (Fin s) ℂ}
    (hdet : IsUnit M.det) :
    pinvFullCol M = M⁻¹ := by
  have hM : (Mᴴ * M).PosDef := posDef_conjTranspose_mul_self_of_injective
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hdet))
  have h1 := pinvFullCol_mul_self hM
  calc pinvFullCol M = pinvFullCol M * (M * M⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (pinvFullCol M * M) * M⁻¹ := by simp [Matrix.mul_assoc]
    _ = M⁻¹ := by rw [h1, Matrix.one_mul]

/-- If `Vᴴ * Ũ` has full column rank (`(Vᴴ * Ũ)ᴴ * (Vᴴ * Ũ)` PosDef) and `Vᴴ * V = 1`,
then `Ũᴴ * Ũ` is positive definite as well. -/
lemma posDef_gram_of_proj_posDef {n t s : ℕ}
    {V : Matrix (Fin n) (Fin t) ℂ} (hV : Vᴴ * V = 1)
    {Ut : Matrix (Fin n) (Fin s) ℂ} (hVU : ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)).PosDef) :
    (Utᴴ * Ut).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self Ut).1, fun x hx => ?_⟩
  have h1 : 0 < (star x ⬝ᵥ (((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)) *ᵥ x)).re := hVU.re_dotProduct_pos hx
  have hle : (star x ⬝ᵥ (((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)) *ᵥ x)).re ≤ (star x ⬝ᵥ ((Utᴴ * Ut) *ᵥ x)).re := by
    rw [← norm_sq_toLp_mulVec (Vᴴ * Ut) x, ← norm_sq_toLp_mulVec Ut x]
    have hVnorm : ‖Vᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose, l2_opNorm_le_iff_re_dotProduct zero_le_one]
      intro y
      rw [hV, Matrix.one_mulVec, re_star_dotProduct_self, one_pow, one_mul]
    have hstep : ‖WithLp.toLp 2 ((Vᴴ * Ut) *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (Ut *ᵥ x)‖ := by
      have hmul : WithLp.toLp 2 ((Vᴴ * Ut) *ᵥ x) = cmatCLM Vᴴ (WithLp.toLp 2 (Ut *ᵥ x)) := by
        simp [cmatCLM_apply, Matrix.mulVec_mulVec]
      rw [hmul]
      calc ‖cmatCLM Vᴴ (WithLp.toLp 2 (Ut *ᵥ x))‖
          ≤ ‖cmatCLM Vᴴ‖ * ‖WithLp.toLp 2 (Ut *ᵥ x)‖ := (cmatCLM Vᴴ).le_opNorm _
        _ ≤ 1 * ‖WithLp.toLp 2 (Ut *ᵥ x)‖ := by
              rw [cmatCLM_norm]; exact mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)
        _ = ‖WithLp.toLp 2 (Ut *ᵥ x)‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have him : (star x ⬝ᵥ ((Utᴴ * Ut) *ᵥ x)).im = 0 := by
    rw [← star_mulVec_dotProduct_mulVec]
    have := star_dotProduct_self_eq_ofReal_norm_sq (WithLp.toLp 2 (Ut *ᵥ x))
    change (star (Ut *ᵥ x) ⬝ᵥ (Ut *ᵥ x)).im = 0
    rw [this, Complex.ofReal_im]
  rw [Complex.lt_def]
  exact ⟨lt_of_lt_of_le h1 hle, him.symm⟩

end PseudoinverseFullCol

section CosAndTanAngles

/-- Cosines of the principal angles from `U` (`s`-dim, orthonormal columns) to `V` (`t`-dim,
orthonormal columns) with `s ≤ t`, arranged in nonincreasing order `cos θ_s ≥ ... ≥ cos θ_1`. -/
noncomputable def cosAngles {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ) : Fin s → ℝ :=
  fun k => singVal (Vᴴ * U) (k.cast (min_eq_right hs).symm)

/-- Tangents of the principal angles from `U` to `V` with `s ≤ t`, arranged in nonincreasing
order `tan θ_1 ≥ ... ≥ tan θ_s`, where `tan θ_k = √((cos θ_k)⁻² - 1)`. -/
noncomputable def tanAngles {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ) : Fin s → ℝ :=
  fun k => Real.sqrt (max 0 ((cosAngles hs V U (Fin.rev k))⁻¹ ^ 2 - 1))

lemma cosAngles_nonneg {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ) (k : Fin s) :
    0 ≤ cosAngles hs V U k :=
  singVal_nonneg _ _

lemma cosAngles_antitone {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ) :
    Antitone (cosAngles hs V U) :=
  fun _ _ hij => singVal_antitone (Vᴴ * U) hij

lemma cosAngles_le_one {n t s : ℕ} (hs : s ≤ t)
    {V : Matrix (Fin n) (Fin t) ℂ} (hV : Vᴴ * V = 1)
    {U : Matrix (Fin n) (Fin s) ℂ} (hU : Uᴴ * U = 1) (k : Fin s) :
    cosAngles hs V U k ≤ 1 := by
  have hsq : (cosAngles hs V U k) ^ 2 ≤ 1 ^ 2 := by
    rw [cosAngles, singVal_sq, one_pow]
    refine eigenvalues₀_le_of_subspace (Matrix.posSemidef_conjTranspose_mul_self (Vᴴ * U)).1
      _ (W := ⊤) (by simp) fun x _ => ?_
    rw [one_mul, ← norm_sq_toLp_mulVec]
    have hVnorm : ‖Vᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose, l2_opNorm_le_iff_re_dotProduct zero_le_one]
      intro y
      rw [hV, Matrix.one_mulVec, re_star_dotProduct_self, one_pow, one_mul]
    have hstep : ‖WithLp.toLp 2 ((Vᴴ * U) *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
      have hmul : WithLp.toLp 2 ((Vᴴ * U) *ᵥ x.ofLp) = cmatCLM Vᴴ (WithLp.toLp 2 (U *ᵥ x.ofLp)) := by
        simp [cmatCLM_apply, Matrix.mulVec_mulVec]
      rw [hmul]
      calc ‖cmatCLM Vᴴ (WithLp.toLp 2 (U *ᵥ x.ofLp))‖
          ≤ ‖cmatCLM Vᴴ‖ * ‖WithLp.toLp 2 (U *ᵥ x.ofLp)‖ := (cmatCLM Vᴴ).le_opNorm _
        _ ≤ 1 * ‖WithLp.toLp 2 (U *ᵥ x.ofLp)‖ := by
              rw [cmatCLM_norm]; exact mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)
        _ = ‖x‖ := by rw [one_mul, isometry_norm hU x]
    exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
  exact le_of_sq_le_sq hsq zero_le_one

lemma tanAngles_nonneg {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ) (k : Fin s) :
    0 ≤ tanAngles hs V U k :=
  Real.sqrt_nonneg _

lemma tanAngles_antitone {n t s : ℕ} (hs : s ≤ t)
    {V : Matrix (Fin n) (Fin t) ℂ} {U : Matrix (Fin n) (Fin s) ℂ}
    (hpos : ∀ k : Fin s, 0 < cosAngles hs V U k) :
    Antitone (tanAngles hs V U) := by
  intro i j hij
  have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
  have hcos : cosAngles hs V U (Fin.rev i) ≤ cosAngles hs V U (Fin.rev j) :=
    cosAngles_antitone hs V U hrev
  have hinv : (cosAngles hs V U (Fin.rev j))⁻¹ ≤ (cosAngles hs V U (Fin.rev i))⁻¹ :=
    inv_anti₀ (hpos (Fin.rev i)) hcos
  have hsq : (cosAngles hs V U (Fin.rev j))⁻¹ ^ 2 ≤ (cosAngles hs V U (Fin.rev i))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (hpos _))) hinv 2
  exact Real.sqrt_le_sqrt (max_le_max_left 0 (sub_le_sub_right hsq 1))

lemma tanAngles_sq {n t s : ℕ} (hs : s ≤ t)
    {V : Matrix (Fin n) (Fin t) ℂ} (hV : Vᴴ * V = 1)
    {U : Matrix (Fin n) (Fin s) ℂ} (hU : Uᴴ * U = 1)
    (hpos : ∀ k : Fin s, 0 < cosAngles hs V U k) (k : Fin s) :
    (tanAngles hs V U k) ^ 2 = (cosAngles hs V U (Fin.rev k))⁻¹ ^ 2 - 1 := by
  have hle1 : cosAngles hs V U (Fin.rev k) ≤ 1 := cosAngles_le_one hs hV hU (Fin.rev k)
  have hge1 : 1 ≤ (cosAngles hs V U (Fin.rev k))⁻¹ :=
    one_le_inv₀ (hpos (Fin.rev k)) |>.mpr hle1
  have hnn : 0 ≤ (cosAngles hs V U (Fin.rev k))⁻¹ ^ 2 - 1 := by nlinarith
  rw [tanAngles, Real.sq_sqrt (le_max_left _ _), max_eq_right hnn]

lemma one_add_tanAngles_sq {n t s : ℕ} (hs : s ≤ t)
    {V : Matrix (Fin n) (Fin t) ℂ} (hV : Vᴴ * V = 1)
    {U : Matrix (Fin n) (Fin s) ℂ} (hU : Uᴴ * U = 1)
    (hpos : ∀ k : Fin s, 0 < cosAngles hs V U k) (k : Fin s) :
    1 + (tanAngles hs V U k) ^ 2 = (cosAngles hs V U (Fin.rev k))⁻¹ ^ 2 := by
  rw [tanAngles_sq hs hV hU hpos k]; ring

/-- Symmetry of principal angles for equal-dimensional subspaces `s = t`. -/
lemma cosAngles_symm {n s : ℕ} (V U : Matrix (Fin n) (Fin s) ℂ) :
    cosAngles le_rfl U V = cosAngles le_rfl V U := by
  ext k
  have h := singVal_conjTranspose (Vᴴ * U) (k.cast (min_eq_right le_rfl).symm)
  simpa [cosAngles, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h

lemma tanAngles_symm {n s : ℕ} (V U : Matrix (Fin n) (Fin s) ℂ) :
    tanAngles le_rfl U V = tanAngles le_rfl V U := by
  ext k; simp [tanAngles, cosAngles_symm]

/-- Basis invariance of `cosAngles` and `tanAngles` under unitary right-multiplication. -/
lemma cosAngles_mul_unitary {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ)
    {QV : Matrix (Fin t) (Fin t) ℂ} (_hQVL : QVᴴ * QV = 1) (hQVR : QV * QVᴴ = 1)
    {QU : Matrix (Fin s) (Fin s) ℂ} (hQUL : QUᴴ * QU = 1) (hQUR : QU * QUᴴ = 1) :
    cosAngles hs (V * QV) (U * QU) = cosAngles hs V U := by
  ext k
  unfold cosAngles
  have hEq : (V * QV)ᴴ * (U * QU) = QVᴴ * (Vᴴ * U) * QU := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hEq, singVal_mul_unitary _ hQUL hQUR, singVal_unitary_mul (by simpa using hQVR)]

lemma tanAngles_mul_unitary {n t s : ℕ} (hs : s ≤ t)
    (V : Matrix (Fin n) (Fin t) ℂ) (U : Matrix (Fin n) (Fin s) ℂ)
    {QV : Matrix (Fin t) (Fin t) ℂ} (hQVL : QVᴴ * QV = 1) (hQVR : QV * QVᴴ = 1)
    {QU : Matrix (Fin s) (Fin s) ℂ} (hQUL : QUᴴ * QU = 1) (hQUR : QU * QUᴴ = 1) :
    tanAngles hs (V * QV) (U * QU) = tanAngles hs V U := by
  ext k; simp [tanAngles, cosAngles_mul_unitary hs V U hQVL hQVR hQUL hQUR]

/-- `((Vᴴ * U)ᴴ * (Vᴴ * U)).PosDef` implies strictly positive cosine singular values. -/
lemma cosAngles_pos_of_posDef {n t s : ℕ} (hs : s ≤ t)
    {V : Matrix (Fin n) (Fin t) ℂ} {U : Matrix (Fin n) (Fin s) ℂ}
    (hVU : ((Vᴴ * U)ᴴ * (Vᴴ * U)).PosDef) (k : Fin s) :
    0 < cosAngles hs V U k := by
  have hsq : 0 < (cosAngles hs V U k) ^ 2 := by
    rw [cosAngles, singVal_sq]
    exact posDef_eigenvalues₀_pos hVU _
  nlinarith [cosAngles_nonneg hs V U k]

end CosAndTanAngles

section Lemma2_1

/-- **Lemma 2.1 (Part 1 — Tangent Singular-Value Representation)** (`lm:tangentform` of
Zhou–Argentati–Knyazev–Neymeyr 2023):
Let `V ∈ ℂ^{n×t}` and `V⊥ ∈ ℂ^{n×r}` be complementary orthonormal basis matrices
(`Vᴴ V = I_t`, `V⊥ᴴ V⊥ = I_r`, `V Vᴴ + V⊥ V⊥ᴴ = I_n`).
Let `Ũ ∈ ℂ^{n×s}` (`s ≤ min(t, r)`) be any (not necessarily orthonormal) basis matrix
for which `Vᴴ Ũ` has full column rank (`((Vᴴ Ũ)ᴴ (Vᴴ Ũ)).PosDef`), and let `U` be any
orthonormal basis matrix of the same column space (`U = Ũ G` with `Uᴴ U = I_s` and invertible `G`).
Then the `s` largest singular values of `V⊥ᴴ Ũ (Vᴴ Ũ)†` coincide with `tanΘ(U, V)`. -/
theorem lemma_2_1_tangent_singular_values {n t r s : ℕ}
    (hst : s ≤ t) (hsr : s ≤ r)
    {V : Matrix (Fin n) (Fin t) ℂ} {Vp : Matrix (Fin n) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (_hVp : Vpᴴ * Vp = 1) (hcomp : V * Vᴴ + Vp * Vpᴴ = 1)
    {Ut U : Matrix (Fin n) (Fin s) ℂ} (hU : Uᴴ * U = 1)
    {G Ginv : Matrix (Fin s) (Fin s) ℂ} (hUG : U = Ut * G)
    (hGL : Ginv * G = 1) (hGR : G * Ginv = 1)
    (hVUt : ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)).PosDef) :
    ∀ k : Fin s,
      singVal (Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)) ⟨k.1, lt_of_lt_of_le k.2 (le_min hsr hst)⟩ =
        tanAngles hst V U k := by
  -- Step 1: Basis invariance reduces `Ut` to orthonormal `U`
  have hVU_eq : Vᴴ * U = (Vᴴ * Ut) * G := by rw [hUG, Matrix.mul_assoc]
  have hVU_pd : ((Vᴴ * U)ᴴ * (Vᴴ * U)).PosDef := by
    rw [hVU_eq]
    have hEq : ((Vᴴ * Ut) * G)ᴴ * ((Vᴴ * Ut) * G) = Gᴴ * ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)) * G := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    refine hVUt.conjTranspose_mul_mul_same ?_
    exact Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det G |>.mpr (Matrix.isUnit_det_of_left_inverse hGL))
  have hpinv_inv : Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut) = Vpᴴ * U * pinvFullCol (Vᴴ * U) := by
    have h1 := pinvFullCol_mul_invertible hVUt hGL hGR
    rw [hVU_eq, hUG, h1]
    calc Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)
        = Vpᴴ * Ut * (G * Ginv) * pinvFullCol (Vᴴ * Ut) := by rw [hGR, Matrix.mul_one]
      _ = Vpᴴ * (Ut * G) * (Ginv * pinvFullCol (Vᴴ * Ut)) := by simp [Matrix.mul_assoc]
  rw [hpinv_inv]
  -- Step 2: Set `M = Vᴴ * U`, `G_M = Mᴴ * M` (PosDef), `R = G_M^{1/2}`, `C = Vpᴴ * U * R⁻¹`
  set B : Matrix (Fin r) (Fin t) ℂ := Vpᴴ * U * pinvFullCol (Vᴴ * U)
  set M : Matrix (Fin t) (Fin s) ℂ := Vᴴ * U
  obtain ⟨R, Rinv, hRH, hRinvH, hRR, hRRi, hRiR⟩ := exists_posDef_sqrt_inv hVU_pd
  have hRinv_sq : Rinv * Rinv = (Mᴴ * M)⁻¹ := by
    have hprod : (Mᴴ * M) * (Rinv * Rinv) = 1 := by
      rw [← hRR]
      calc (R * R) * (Rinv * Rinv) = R * (R * Rinv) * Rinv := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hRRi, Matrix.mul_one, hRRi]
    calc Rinv * Rinv = ((Mᴴ * M)⁻¹ * (Mᴴ * M)) * (Rinv * Rinv) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hVU_pd), Matrix.one_mul]
      _ = (Mᴴ * M)⁻¹ * ((Mᴴ * M) * (Rinv * Rinv)) := by simp [Matrix.mul_assoc]
      _ = (Mᴴ * M)⁻¹ := by rw [hprod, Matrix.mul_one]
  set C : Matrix (Fin r) (Fin s) ℂ := Vpᴴ * U * Rinv
  -- Key identity 1: `B * Bᴴ = C * Cᴴ`
  have hBBH : B * Bᴴ = C * Cᴴ := by
    calc B * Bᴴ = (Vpᴴ * U) * (pinvFullCol M * (pinvFullCol M)ᴴ) * (Vpᴴ * U)ᴴ := by
            simp [B, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Vpᴴ * U) * (Mᴴ * M)⁻¹ * (Vpᴴ * U)ᴴ := by rw [pinvFullCol_mul_conjTranspose hVU_pd]
      _ = (Vpᴴ * U) * (Rinv * Rinvᴴ) * (Vpᴴ * U)ᴴ := by rw [hRinvH.eq, hRinv_sq]
      _ = C * Cᴴ := by simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  -- Key identity 2: `Cᴴ * C = (Mᴴ * M)⁻¹ - 1`
  have hVpVp : Uᴴ * (Vp * Vpᴴ) * U = 1 - Mᴴ * M := by
    have h1 : Vp * Vpᴴ = 1 - V * Vᴴ := eq_sub_of_add_eq' hcomp
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
    simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hCHC : Cᴴ * C = (Mᴴ * M)⁻¹ - 1 := by
    calc Cᴴ * C = Rinvᴴ * (Uᴴ * (Vp * Vpᴴ) * U) * Rinv := by
            simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Rinv * (1 - Mᴴ * M) * Rinv := by rw [hRinvH.eq, hVpVp]
      _ = Rinv * Rinv - Rinv * (R * R) * Rinv := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hRR]
      _ = (Mᴴ * M)⁻¹ - 1 := by
            rw [hRinv_sq]
            have h1 : Rinv * (R * R) * Rinv = 1 := by
              calc Rinv * (R * R) * Rinv = (Rinv * R) * (R * Rinv) := by simp [Matrix.mul_assoc]
                _ = 1 := by rw [hRiR, hRRi, Matrix.one_mul]
            rw [h1]
  -- Step 3: Diagonalize `Mᴴ * M` to identify eigenvalues of `(Mᴴ * M)⁻¹ - 1`
  have hpos := cosAngles_pos_of_posDef hst hVU_pd
  intro k
  have hsq : (singVal B ⟨k.1, lt_of_lt_of_le k.2 (le_min hsr hst)⟩) ^ 2 = (tanAngles hst V U k) ^ 2 := by
    rw [tanAngles_sq hst hV hU hpos k]
    rw [singVal_sq B _, eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose B _]
    have hBC : (Matrix.posSemidef_self_mul_conjTranspose B).1.eigenvalues₀
          ⟨k.1, lt_of_lt_of_le k.2 (by simpa using hsr)⟩ =
        (Matrix.posSemidef_conjTranspose_mul_self C).1.eigenvalues₀
          ⟨k.1, by simp⟩ := by
      have h1 : (Matrix.posSemidef_self_mul_conjTranspose B).1.eigenvalues₀
            ⟨k.1, lt_of_lt_of_le k.2 (by simpa using hsr)⟩ =
          (Matrix.posSemidef_self_mul_conjTranspose C).1.eigenvalues₀
            ⟨k.1, lt_of_lt_of_le k.2 (by simpa using hsr)⟩ :=
        congrFun (eigenvalues₀_congr
          (Matrix.posSemidef_self_mul_conjTranspose B).1
          (Matrix.posSemidef_self_mul_conjTranspose C).1 hBBH) _
      rw [h1, ← eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose C ⟨k.1, lt_of_lt_of_le k.2 (le_min hsr le_rfl)⟩]
    rw [hBC]
    -- Now compute eigenvalues of `Cᴴ * C = (Mᴴ * M)⁻¹ - 1` via unitary diagonalization of `Mᴴ * M`
    let W : Matrix (Fin s) (Fin s) ℂ := (hVU_pd.1.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ)
    have hWL : Wᴴ * W = 1 := Unitary.coe_star_mul_self hVU_pd.1.eigenvectorUnitary
    have hWR : W * Wᴴ = 1 := Unitary.coe_mul_star_self hVU_pd.1.eigenvectorUnitary
    have hspec : Mᴴ * M = W * Matrix.diagonal (fun i => (hVU_pd.1.eigenvalues i : ℂ)) * Wᴴ := by
      have h := hVU_pd.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      simpa [W, Function.comp_def] using h
    have hinv_spec : (Mᴴ * M)⁻¹ = W * Matrix.diagonal (fun i => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ)) * Wᴴ := by
      let Dinv := Matrix.diagonal (fun i : Fin s => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ))
      have hprod : (Mᴴ * M) * (W * Dinv * Wᴴ) = 1 := by
        rw [hspec]
        calc W * Matrix.diagonal (fun i => (hVU_pd.1.eigenvalues i : ℂ)) * Wᴴ * (W * Dinv * Wᴴ)
            = W * (Matrix.diagonal (fun i => (hVU_pd.1.eigenvalues i : ℂ)) * Dinv) * Wᴴ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Wᴴ W, hWL, Matrix.one_mul]
          _ = W * 1 * Wᴴ := by
                congr 2
                rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
                congr 1; ext i
                exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hVU_pd.eigenvalues_pos i).ne')
          _ = 1 := by rw [Matrix.mul_one, hWR]
      calc (Mᴴ * M)⁻¹ = (Mᴴ * M)⁻¹ * ((Mᴴ * M) * (W * Dinv * Wᴴ)) := by rw [hprod, Matrix.mul_one]
        _ = ((Mᴴ * M)⁻¹ * (Mᴴ * M)) * (W * Dinv * Wᴴ) := by simp [Matrix.mul_assoc]
        _ = W * Dinv * Wᴴ := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hVU_pd), Matrix.one_mul]
    have hW_conj : Wᴴ * (Cᴴ * C) * W =
        Matrix.diagonal (fun i => (((hVU_pd.1.eigenvalues i)⁻¹ - 1 : ℝ) : ℂ)) := by
      rw [hCHC, hinv_spec]
      calc Wᴴ * (W * Matrix.diagonal (fun i => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ)) * Wᴴ - 1) * W
          = Wᴴ * (W * Matrix.diagonal (fun i => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ)) * Wᴴ) * W - Wᴴ * W := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = (Wᴴ * W) * Matrix.diagonal (fun i => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ)) * (Wᴴ * W) - Wᴴ * W := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => ((hVU_pd.1.eigenvalues i)⁻¹ : ℂ)) - 1 := by
              rw [hWL, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun i => (((hVU_pd.1.eigenvalues i)⁻¹ - 1 : ℝ) : ℂ)) := by
              ext a b
              by_cases hab : a = b
              · subst hab; simp
              · simp [hab]
    have hev_u := eigenvalues₀_unitary_conj (Matrix.posSemidef_conjTranspose_mul_self C).1 hWL hWR
    have hev_d := eigenvalues₀_diagonal_real (fun i : Fin s => (hVU_pd.1.eigenvalues i)⁻¹ - 1)
    have h1 := congrFun hev_u (k.cast (Fintype.card_fin s).symm)
    have h2 := congrFun hev_d k
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul (Matrix.posSemidef_conjTranspose_mul_self C).1 W)
      (isHermitian_diagonal_real (fun i : Fin s => (hVU_pd.1.eigenvalues i)⁻¹ - 1)) hW_conj)
      (k.cast (Fintype.card_fin s).symm)
    have h3 : (Matrix.posSemidef_conjTranspose_mul_self C).1.eigenvalues₀
          (k.cast (Fintype.card_fin s).symm) =
        sortDesc (fun i : Fin s => (hVU_pd.1.eigenvalues i)⁻¹ - 1) k :=
      h1.symm.trans (hcg.trans h2)
    rw [show (⟨k.1, by simp⟩ : Fin (Fintype.card (Fin s))) =
      k.cast (Fintype.card_fin s).symm from Fin.ext rfl, h3]
    -- Show `sortDesc (fun i => (hVU_pd.1.eigenvalues i)⁻¹ - 1) k = (cosAngles hst V U (Fin.rev k))⁻¹ ^ 2 - 1`
    let e : Fin s ≃ Fin s :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin s)))).symm.trans
        (finCongr (Fintype.card_fin s))
    have hcomp_ev : (fun i : Fin s => (hVU_pd.1.eigenvalues i)⁻¹ - 1) =
        (fun j : Fin s => (hVU_pd.1.eigenvalues₀ ((Fin.rev j).cast (Fintype.card_fin s).symm))⁻¹ - 1) ∘
          (e.trans Fin.revPerm) := by
      ext i; simp [Matrix.IsHermitian.eigenvalues, e]
    have hanti : Antitone (fun j : Fin s =>
        (hVU_pd.1.eigenvalues₀ ((Fin.rev j).cast (Fintype.card_fin s).symm))⁻¹ - 1) := by
      intro i j hij
      have hrev : (Fin.rev j).cast (Fintype.card_fin s).symm ≤ (Fin.rev i).cast (Fintype.card_fin s).symm :=
        Fin.rev_le_rev.mpr hij
      have hle := hVU_pd.1.eigenvalues₀_antitone hrev
      have hpos_i : 0 < hVU_pd.1.eigenvalues₀ ((Fin.rev i).cast (Fintype.card_fin s).symm) :=
        posDef_eigenvalues₀_pos hVU_pd _
      exact sub_le_sub_right (inv_anti₀ hpos_i hle) 1
    rw [hcomp_ev, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hanti]
    have hcos_sq : (cosAngles hst V U (Fin.rev k)) ^ 2 =
        hVU_pd.1.eigenvalues₀ ((Fin.rev k).cast (Fintype.card_fin s).symm) := by
      rw [cosAngles, singVal_sq]; rfl
    rw [inv_pow, hcos_sq]
  exact (sq_eq_sq₀ (singVal_nonneg _ _) (tanAngles_nonneg _ _ _ _)).mp hsq

/-- **Lemma 2.1 (Part 2 — Operator Norm)**:
`‖V⊥ᴴ Ũ (Vᴴ Ũ)†‖₂ = tan ∠(U, V) = tanAngles hst V U 0`. -/
theorem lemma_2_1_opNorm {n t r s : ℕ} (hs0 : 0 < s)
    (hst : s ≤ t) (hsr : s ≤ r)
    {V : Matrix (Fin n) (Fin t) ℂ} {Vp : Matrix (Fin n) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hVp : Vpᴴ * Vp = 1) (hcomp : V * Vᴴ + Vp * Vpᴴ = 1)
    {Ut U : Matrix (Fin n) (Fin s) ℂ} (hU : Uᴴ * U = 1)
    {G Ginv : Matrix (Fin s) (Fin s) ℂ} (hUG : U = Ut * G)
    (hGL : Ginv * G = 1) (hGR : G * Ginv = 1)
    (hVUt : ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)).PosDef) :
    ‖Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)‖ = tanAngles hst V U ⟨0, hs0⟩ := by
  have hmin0 : 0 < min r t := lt_of_lt_of_le hs0 (le_min hsr hst)
  rw [← singVal_zero_eq_l2_opNorm hmin0]
  exact lemma_2_1_tangent_singular_values hst hsr hV hVp hcomp hU hUG hGL hGR hVUt ⟨0, hs0⟩

end Lemma2_1

section SubspaceMonotonicity

/-- **Subspace Enlargement Monotonicity** (used at the end of Theorem 3.5 and in Theorem 4.2):
If `U₁` (`n × s`) and `U₂` (`n × p`, `s ≤ p`) have orthonormal columns with `U₁ U₁ᴴ ⪯ U₂ U₂ᴴ`
(i.e. `span(U₁) ⊆ span(U₂)`), and `V` (`n × s`) has orthonormal columns with `Vᴴ U₁` full rank,
then `cosΘ(V, U₁) ≤ cosΘ(V, U₂)` and `tanΘ(V, U₂) ≤ tanΘ(V, U₁)`. -/
lemma cosAngles_le_of_proj_le {n s p : ℕ} (hsp : s ≤ p)
    {V U1 : Matrix (Fin n) (Fin s) ℂ} {U2 : Matrix (Fin n) (Fin p) ℂ}
    (hproj : (U2 * U2ᴴ - U1 * U1ᴴ).PosSemidef) (k : Fin s) :
    cosAngles le_rfl U1 V k ≤ cosAngles hsp U2 V k := by
  have hsq : (cosAngles le_rfl U1 V k) ^ 2 ≤ (cosAngles hsp U2 V k) ^ 2 := by
    rw [cosAngles, cosAngles, singVal_sq, singVal_sq]
    have hdiff : (U2ᴴ * V)ᴴ * (U2ᴴ * V) - (U1ᴴ * V)ᴴ * (U1ᴴ * V) =
        Vᴴ * (U2 * U2ᴴ - U1 * U1ᴴ) * V := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hpsd : ((U2ᴴ * V)ᴴ * (U2ᴴ * V) - (U1ᴴ * V)ᴴ * (U1ᴴ * V)).PosSemidef := by
      rw [hdiff]
      exact hproj.conjTranspose_mul_mul_same V
    exact eigenvalues₀_le_of_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self (U1ᴴ * V)).1
      (Matrix.posSemidef_conjTranspose_mul_self (U2ᴴ * V)).1 hpsd _
  exact le_of_sq_le_sq hsq (cosAngles_nonneg hsp U2 V k)

lemma tanAngles_le_of_proj_le {n s p : ℕ} (hsp : s ≤ p)
    {V U1 : Matrix (Fin n) (Fin s) ℂ} {U2 : Matrix (Fin n) (Fin p) ℂ}
    (hpos : ∀ k : Fin s, 0 < cosAngles le_rfl U1 V k)
    (hproj : (U2 * U2ᴴ - U1 * U1ᴴ).PosSemidef) (k : Fin s) :
    tanAngles hsp U2 V k ≤ tanAngles le_rfl U1 V k := by
  have hcos : cosAngles le_rfl U1 V (Fin.rev k) ≤ cosAngles hsp U2 V (Fin.rev k) :=
    cosAngles_le_of_proj_le hsp hproj (Fin.rev k)
  have hinv : (cosAngles hsp U2 V (Fin.rev k))⁻¹ ≤ (cosAngles le_rfl U1 V (Fin.rev k))⁻¹ :=
    inv_anti₀ (hpos (Fin.rev k)) hcos
  have hsq : (cosAngles hsp U2 V (Fin.rev k))⁻¹ ^ 2 ≤ (cosAngles le_rfl U1 V (Fin.rev k))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le (hpos _) hcos))) hinv 2
  exact Real.sqrt_le_sqrt (max_le_max_left 0 (sub_le_sub_right hsq 1))

/-- If `U₂ = [U₁, Uext]` in the sense that `U₁ = U₂ * E` for an isometry `E` (`Eᴴ E = 1`),
then `U₂ U₂ᴴ - U₁ U₁ᴴ` is positive semidefinite. -/
lemma proj_sub_posSemidef_of_isometry {n s p : ℕ}
    {U1 : Matrix (Fin n) (Fin s) ℂ} {U2 : Matrix (Fin n) (Fin p) ℂ}
    {E : Matrix (Fin p) (Fin s) ℂ} (hE : Eᴴ * E = 1) (hfac : U1 = U2 * E) :
    (U2 * U2ᴴ - U1 * U1ᴴ).PosSemidef := by
  have hI_EE : ((1 : Matrix (Fin p) (Fin p) ℂ) - E * Eᴴ).PosSemidef := by
    have hidem : (1 - E * Eᴴ)ᴴ * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
      have hH : (E * Eᴴ).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose E).1
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      have hsq : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
        calc (E * Eᴴ) * (E * Eᴴ) = E * (Eᴴ * E) * Eᴴ := by simp [Matrix.mul_assoc]
          _ = E * Eᴴ := by rw [hE, Matrix.mul_one]
      rw [hsq]; abel
    rw [← hidem]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - E * Eᴴ)
  have hEq : U2 * U2ᴴ - U1 * U1ᴴ = U2 * (1 - E * Eᴴ) * U2ᴴ := by
    rw [hfac, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [hEq]
  exact hI_EE.mul_mul_conjTranspose_same U2

end SubspaceMonotonicity

end MajorizationBounds
