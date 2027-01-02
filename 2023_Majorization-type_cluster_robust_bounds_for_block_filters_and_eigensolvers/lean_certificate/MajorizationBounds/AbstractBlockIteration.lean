module

public import MajorizationBounds.PrincipalAngles

/-!
# AbstractBlockIteration

Formalization of all results in Section 3 of:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).

Contents:
- `lemma_3_1_biorthogonal`: Lemma 3.1 (`lm:auxvec`), Rutishauser biorthogonal basis `Y = Ỹ (Xᴴ Ỹ)⁻¹`
- `lemma_3_2_single_angle`: Lemma 3.2 (`lm:blme`), eq. (3.2) single-vector tangent bound
- `lemma_3_3_aux_subspace`: Lemma 3.3 (`lm:blmervi`), eq. (3.4) full rank of `Y'_i = f(A) Y_i` and single-angle bound
- `lemma_3_4_single_ritz`: Lemma 3.4 (`lm:blmervi1`), eqs. (3.5), (3.6), (3.3) single Ritz-value bound
- `theorem_3_5_multi_angle_majorization`: Theorem 3.5 (`thm:blmemajor`), eq. (3.7) multi-angle majorization
- `theorem_3_5_elim_aux`: eq. (3.9) elimination of auxiliary subspace `Y_τ`
- `remark_3_1_abstract_invariant`: Remark 3.1, eq. (3.8) abstract invariant-subspace bound
- `lemma_3_6_squared_majorization`: Lemma 3.6 (`lm:blmervimajor`), eq. (3.10) squared multi-angle majorization
- `lemma_3_7_ritz_tangent_majorization`: Lemma 3.7 (`lm:blmervimajor1`), eq. (3.11) Ritz-to-tangent majorization
- `theorem_3_8_ritz_majorization`: Theorem 3.8 (`thm:blmervimajor`), cluster-robust Ritz-value majorization
- `remark_3_2_abstract_ritz` and `remark_3_2_interior_sine_to_tangent`: Remark 3.2, eqs. (3.12)–(3.13)
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder

namespace MajorizationBounds

section OrthonormalizationAndSelection

/-- Every full-column-rank matrix `Ut : Matrix (Fin n) (Fin s) ℂ` (meaning `(Utᴴ * Ut).PosDef`)
admits an orthonormal basis `U = Ut * Rinv` of the same column space with `Uᴴ * U = 1`,
`R * Rinv = 1`, `Rinv * R = 1`, and `Ut = U * R`. -/
lemma exists_orthonormal_basis_of_posDef_gram {n s : ℕ}
    {Ut : Matrix (Fin n) (Fin s) ℂ} (hUt : (Utᴴ * Ut).PosDef) :
    ∃ (U : Matrix (Fin n) (Fin s) ℂ) (R Rinv : Matrix (Fin s) (Fin s) ℂ),
      Uᴴ * U = 1 ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧ U = Ut * Rinv ∧ Ut = U * R := by
  obtain ⟨R, Rinv, _, hRinvH, hRR, hRRi, hRiR⟩ := exists_posDef_sqrt_inv hUt
  refine ⟨Ut * Rinv, R, Rinv, ?_, hRRi, hRiR, rfl, ?_⟩
  · calc (Ut * Rinv)ᴴ * (Ut * Rinv)
        = Rinvᴴ * (Utᴴ * Ut) * Rinv := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Rinv * (R * R) * Rinv := by rw [hRinvH.eq, ← hRR]
      _ = (Rinv * R) * (R * Rinv) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hRiR, hRRi, Matrix.one_mul]
  · calc Ut = Ut * (Rinv * R) := by rw [hRiR, Matrix.mul_one]
      _ = (Ut * Rinv) * R := by simp [Matrix.mul_assoc]

/-- Column-selection matrix `E_τ ∈ ℂ^{p × t}` selecting columns `τ 0, ..., τ (t-1)` of `I_p`. -/
def colSelect {p t : ℕ} (τ : Fin t → Fin p) : Matrix (Fin p) (Fin t) ℂ :=
  Matrix.of fun i j => if i = τ j then 1 else 0

lemma colSelect_conjTranspose_mul_self {p t : ℕ} {τ : Fin t → Fin p}
    (hτ : Function.Injective τ) :
    (colSelect τ)ᴴ * colSelect τ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, colSelect, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ b)]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : τ b ≠ τ a := fun h => hab (hτ h.symm)
      simp [hab, hne]
  · intro i _ hi
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_colSelect_apply {n p t : ℕ} (M : Matrix (Fin n) (Fin p) ℂ) (τ : Fin t → Fin p)
    (r : Fin n) (j : Fin t) :
    (M * colSelect τ) r j = M r (τ j) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp [colSelect]
  · intro i _ hi; simp [colSelect, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma colSelect_conjTranspose_mul_apply {p t q : ℕ} (τ : Fin t → Fin p)
    (M : Matrix (Fin p) (Fin q) ℂ) (j : Fin t) (c : Fin q) :
    ((colSelect τ)ᴴ * M) j c = M (τ j) c := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp [colSelect, Matrix.conjTranspose_apply]
  · intro i _ hi; simp [colSelect, Matrix.conjTranspose_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lower-block embedding isometry `J_tail : Matrix (Fin (n - t)) (Fin (n - p)) ℂ` embedding
`ℂ^{n-p}` into the last `n - p` rows of `ℂ^{n-t}` (for `t ≤ p ≤ n`). -/
def tailEmbed {n p t : ℕ} (_htp : t ≤ p) (_hpn : p ≤ n) :
    Matrix (Fin (n - t)) (Fin (n - p)) ℂ :=
  Matrix.of fun r c => if r.1 = (p - t) + c.1 then 1 else 0

lemma tailEmbed_conjTranspose_mul_self {n p t : ℕ} (htp : t ≤ p) (hpn : p ≤ n) :
    (tailEmbed htp hpn)ᴴ * tailEmbed htp hpn = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, tailEmbed, Matrix.of_apply]
  let rb : Fin (n - t) := ⟨(p - t) + b.1, by omega⟩
  rw [Finset.sum_eq_single rb]
  · by_cases hab : a = b
    · subst hab; simp [rb]
    · have hne_val : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm)
      simp [rb, hab, hne_val]
  · intro r _ hr
    have hne : r.1 ≠ (p - t) + b.1 := fun h => hr (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pinvFullCol_one {s : ℕ} : pinvFullCol (1 : Matrix (Fin s) (Fin s) ℂ) = 1 := by
  unfold pinvFullCol
  simp

lemma card_univ_sdiff_image {p t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ) :
    (Finset.univ \ Finset.univ.image τ).card = p - t := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]

lemma tailEmbed_mul_apply_lt {n p t q : ℕ} (htp : t ≤ p) (hpn : p ≤ n)
    (G : Matrix (Fin (n - p)) (Fin q) ℂ) (r : Fin (n - t)) (c : Fin q) (hr : r.1 < p - t) :
    (tailEmbed htp hpn * G) r c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : r.1 ≠ (p - t) + j.1 := by omega
  simp [tailEmbed, hne]

lemma tailEmbed_mul_apply_ge {n p t q : ℕ} (htp : t ≤ p) (hpn : p ≤ n)
    (G : Matrix (Fin (n - p)) (Fin q) ℂ) (r : Fin (n - t)) (c : Fin q) (hr : p - t ≤ r.1) :
    (tailEmbed htp hpn * G) r c = G ⟨r.1 - (p - t), by omega⟩ c := by
  rw [Matrix.mul_apply]
  let j0 : Fin (n - p) := ⟨r.1 - (p - t), by omega⟩
  rw [Finset.sum_eq_single j0]
  · have hEq : r.1 = (p - t) + j0.1 := by change r.1 = (p - t) + (r.1 - (p - t)); omega
    simp [tailEmbed, hEq]
  · intro j _ hj
    have hne : r.1 ≠ (p - t) + j.1 := by
      intro h; exact hj (Fin.ext (by change j.1 = r.1 - (p - t); omega))
    simp [tailEmbed, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `U1 = U2 * M` with `U1ᴴ U1 = 1` and `U2ᴴ U2 = 1`, then `Mᴴ M = 1`, hence
`U2 U2ᴴ - U1 U1ᴴ` is positive semidefinite. -/
lemma proj_sub_posSemidef_of_span_le {n s p : ℕ}
    {U1 : Matrix (Fin n) (Fin s) ℂ} {U2 : Matrix (Fin n) (Fin p) ℂ}
    (hU1 : U1ᴴ * U1 = 1) (hU2 : U2ᴴ * U2 = 1)
    {M : Matrix (Fin p) (Fin s) ℂ} (hfac : U1 = U2 * M) :
    (U2 * U2ᴴ - U1 * U1ᴴ).PosSemidef := by
  have hM : Mᴴ * M = 1 := by
    calc Mᴴ * M = Mᴴ * (U2ᴴ * U2) * M := by rw [hU2, Matrix.mul_one]
      _ = (U2 * M)ᴴ * (U2 * M) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U1ᴴ * U1 := by rw [← hfac]
      _ = 1 := hU1
  exact proj_sub_posSemidef_of_isometry hM hfac

end OrthonormalizationAndSelection

section NormalFilterSetup

/-- Spectral decomposition of a normal matrix `A = Q diag(λ) Qᴴ` with filter `F = f(A) = Q diag(f ∘ λ) Qᴴ`
and `p`-dimensional target invariant subspace `X = span{q_0, ..., q_{p-1}}` (Subsection 2.1). -/
structure NormalFilter (n p : ℕ) where
  hpn : p ≤ n
  Q : Matrix (Fin n) (Fin n) ℂ
  hQL : Qᴴ * Q = 1
  hQR : Q * Qᴴ = 1
  lam : Fin n → ℂ
  f : ℂ → ℂ

namespace NormalFilter

variable {n p : ℕ} (S : NormalFilter n p)

/-- The normal matrix `A = Q diag(λ) Qᴴ`. -/
def A : Matrix (Fin n) (Fin n) ℂ :=
  S.Q * Matrix.diagonal S.lam * S.Qᴴ

/-- The filtered matrix `F = f(A) = Q diag(f(λ)) Qᴴ`. -/
def F : Matrix (Fin n) (Fin n) ℂ :=
  S.Q * Matrix.diagonal (S.f ∘ S.lam) * S.Qᴴ

/-- Orthonormal basis matrix `X ∈ ℂ^{n × p}` of the target invariant subspace `𝒳`. -/
def X : Matrix (Fin n) (Fin p) ℂ :=
  Matrix.of fun r j => S.Q r ⟨j.1, lt_of_lt_of_le j.2 S.hpn⟩

/-- Orthonormal basis matrix `X⊥ ∈ ℂ^{n × (n - p)}` of `𝒳⊥`. -/
def Xperp : Matrix (Fin n) (Fin (n - p)) ℂ :=
  Matrix.of fun r j => S.Q r ⟨p + j.1, by omega⟩

/-- Target eigenvalue values `f(λ_i)` for `i ∈ Fin p`. -/
def fTarget : Fin p → ℂ :=
  fun i => S.f (S.lam ⟨i.1, lt_of_lt_of_le i.2 S.hpn⟩)

/-- Unwanted eigenvalue values `f(λ_{p+j})` for `j ∈ Fin (n - p)`. -/
def fTail : Fin (n - p) → ℂ :=
  fun j => S.f (S.lam ⟨p + j.1, by omega⟩)

/-- Assumption (2.1) (`\eqref{ca}`): `max_{j > p} |f(λ_j)| < min_{i ≤ p} |f(λ_i)|`. -/
def SatisfiesFilterAssumption : Prop :=
  ∀ (j : Fin (n - p)) (i : Fin p), ‖S.fTail j‖ < ‖S.fTarget i‖

lemma fTarget_ne_zero_of_assumption (hpn_lt : p < n) (hca : S.SatisfiesFilterAssumption)
    (i : Fin p) : S.fTarget i ≠ 0 := by
  have hlt := hca ⟨0, by omega⟩ i
  have hpos : 0 < ‖S.fTarget i‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  exact norm_pos_iff.mp hpos

lemma X_conjTranspose_mul_X : S.Xᴴ * S.X = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun S.hQL ⟨a.1, lt_of_lt_of_le a.2 S.hpn⟩) ⟨b.1, lt_of_lt_of_le b.2 S.hpn⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hiff : (⟨a.1, lt_of_lt_of_le a.2 S.hpn⟩ : Fin n) = ⟨b.1, lt_of_lt_of_le b.2 S.hpn⟩ ↔ a = b := by
    simp [Fin.ext_iff]
  simpa [X, Matrix.conjTranspose_apply, hiff] using h

lemma Xperp_conjTranspose_mul_Xperp : S.Xperpᴴ * S.Xperp = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun S.hQL ⟨p + a.1, by omega⟩) ⟨p + b.1, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hiff : (⟨p + a.1, by omega⟩ : Fin n) = ⟨p + b.1, by omega⟩ ↔ a = b := by
    simp [Fin.ext_iff]
  simpa [Xperp, Matrix.conjTranspose_apply, hiff] using h

lemma X_mul_X_conjTranspose_add_Xperp : S.X * S.Xᴴ + S.Xperp * S.Xperpᴴ = 1 := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun S.hQR a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  have hsplit : ∑ k : Fin n, S.Q a k * S.Qᴴ k b =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < p), S.Q a k * S.Qᴴ k b) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < p), S.Q a k * S.Qᴴ k b) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 < p) _).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 S.hpn⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro k hk
      have hklt : k.1 < p := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.1, hklt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [X, Matrix.conjTranspose_apply]
  · refine Finset.sum_bij (fun j _ => ⟨p + j.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ¬ (p + j.1 < p); omega⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro k hk
      have hkge : ¬ k.1 < p := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.1 - p, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _; simp [Xperp, Matrix.conjTranspose_apply]

lemma Q_conjTranspose_mul_F : S.Qᴴ * S.F = Matrix.diagonal (S.f ∘ S.lam) * S.Qᴴ := by
  calc S.Qᴴ * S.F = (S.Qᴴ * S.Q) * Matrix.diagonal (S.f ∘ S.lam) * S.Qᴴ := by
          simp [F, Matrix.mul_assoc]
    _ = Matrix.diagonal (S.f ∘ S.lam) * S.Qᴴ := by rw [S.hQL, Matrix.one_mul]

lemma X_conjTranspose_mul_F : S.Xᴴ * S.F = Matrix.diagonal S.fTarget * S.Xᴴ := by
  ext i c
  have hrow := congrFun (congrFun S.Q_conjTranspose_mul_F ⟨i.1, lt_of_lt_of_le i.2 S.hpn⟩) c
  rw [Matrix.diagonal_mul] at hrow ⊢
  simpa [X, fTarget, Matrix.mul_apply, Matrix.conjTranspose_apply] using hrow

lemma Xperp_conjTranspose_mul_F : S.Xperpᴴ * S.F = Matrix.diagonal S.fTail * S.Xperpᴴ := by
  ext i c
  have hrow := congrFun (congrFun S.Q_conjTranspose_mul_F ⟨p + i.1, by omega⟩) c
  rw [Matrix.diagonal_mul] at hrow ⊢
  simpa [Xperp, fTail, Matrix.mul_apply, Matrix.conjTranspose_apply] using hrow

/-- Orthonormal basis `X_τ = X * colSelect τ` for an injective index selection `τ : Fin t → Fin p`. -/
def Xsub {t : ℕ} (τ : Fin t → Fin p) : Matrix (Fin n) (Fin t) ℂ :=
  S.X * colSelect τ

lemma Xsub_conjTranspose_mul_self {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ) :
    (S.Xsub τ)ᴴ * S.Xsub τ = 1 := by
  calc (S.Xsub τ)ᴴ * S.Xsub τ
      = (colSelect τ)ᴴ * (S.Xᴴ * S.X) * colSelect τ := by
          simp [Xsub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [S.X_conjTranspose_mul_X, Matrix.mul_one, colSelect_conjTranspose_mul_self hτ]

lemma Xsub_conjTranspose_mul_F {t : ℕ} (τ : Fin t → Fin p) :
    (S.Xsub τ)ᴴ * S.F = Matrix.diagonal (S.fTarget ∘ τ) * (S.Xsub τ)ᴴ := by
  calc (S.Xsub τ)ᴴ * S.F
      = (colSelect τ)ᴴ * (S.Xᴴ * S.F) := by simp [Xsub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (colSelect τ)ᴴ * (Matrix.diagonal S.fTarget * S.Xᴴ) := by rw [S.X_conjTranspose_mul_F]
    _ = ((colSelect τ)ᴴ * Matrix.diagonal S.fTarget) * S.Xᴴ := by simp [Matrix.mul_assoc]
    _ = (Matrix.diagonal (S.fTarget ∘ τ) * (colSelect τ)ᴴ) * S.Xᴴ := by
          congr 1
          ext j c
          rw [colSelect_conjTranspose_mul_apply, Matrix.diagonal_mul]
          by_cases h : τ j = c
          · subst h; simp [colSelect, Matrix.conjTranspose_apply]
          · simp [colSelect, Matrix.conjTranspose_apply, h, Ne.symm h]
    _ = Matrix.diagonal (S.fTarget ∘ τ) * (S.Xsub τ)ᴴ := by
          simp [Xsub, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Complementary orthonormal basis `XsubPerp τ ∈ ℂ^{n × (n - t)}` whose first `p - t` columns
are the columns of `X` outside `range τ` and whose last `n - p` columns are `Xperp`. -/
noncomputable def XsubPerp {t : ℕ} (τ : Fin t → Fin p) (hτ : Function.Injective τ) :
    Matrix (Fin n) (Fin (n - t)) ℂ :=
  let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
  let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
  Matrix.of fun r q =>
    if hq : q.1 < p - t then
      S.Q r ⟨(compEmb ⟨q.1, hq⟩).1, lt_of_lt_of_le (compEmb ⟨q.1, hq⟩).2 S.hpn⟩
    else
      S.Q r ⟨p + (q.1 - (p - t)), by
        have htp : t ≤ p := by
          have := Fintype.card_le_of_injective τ hτ
          simpa using this
        omega⟩

lemma XsubPerp_col_index_inj {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ) :
    let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
    let idxPerp : Fin (n - t) → Fin n := fun q =>
      if hq : q.1 < p - t then
        ⟨(compEmb ⟨q.1, hq⟩).1, lt_of_lt_of_le (compEmb ⟨q.1, hq⟩).2 S.hpn⟩
      else
        ⟨p + (q.1 - (p - t)), by omega⟩
    Function.Injective idxPerp ∧
    (∀ (j : Fin t) (q : Fin (n - t)), (⟨(τ j).1, lt_of_lt_of_le (τ j).2 S.hpn⟩ : Fin n) ≠ idxPerp q) ∧
    (∀ k : Fin n, (∃ j : Fin t, k = ⟨(τ j).1, lt_of_lt_of_le (τ j).2 S.hpn⟩) ∨
      (∃ q : Fin (n - t), k = idxPerp q)) := by
  intro compSet htp compEmb idxPerp
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ hEq
    dsimp only [idxPerp] at hEq
    by_cases h₁ : q₁.1 < p - t <;> by_cases h₂ : q₂.1 < p - t
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hval : compEmb ⟨q₁.1, h₁⟩ = compEmb ⟨q₂.1, h₂⟩ :=
        Fin.ext (by simpa using congrArg Fin.val hEq)
      exact Fin.ext (by simpa using congrArg Fin.val (compEmb.injective hval))
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      have hlt := (compEmb ⟨q₁.1, h₁⟩).2
      dsimp at hval; omega
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      have hlt := (compEmb ⟨q₂.1, h₂⟩).2
      dsimp at hval; omega
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)
  · intro j q hEq
    dsimp only [idxPerp] at hEq
    by_cases hq : q.1 < p - t
    · simp only [hq, ↓reduceDIte] at hEq
      have hmem : compEmb ⟨q.1, hq⟩ ∈ compSet := Finset.orderEmbOfFin_mem compSet (card_univ_sdiff_image hτ) _
      have hnot : compEmb ⟨q.1, hq⟩ ∉ Finset.univ.image τ := (Finset.mem_sdiff.mp hmem).2
      have heq' : τ j = compEmb ⟨q.1, hq⟩ := Fin.ext (by simpa using congrArg Fin.val hEq)
      exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq'⟩)
    · simp only [hq, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      have hlt := (τ j).2
      dsimp at hval; omega
  · intro k
    by_cases hkp : k.1 < p
    · let kp : Fin p := ⟨k.1, hkp⟩
      by_cases him : kp ∈ Finset.univ.image τ
      · rcases Finset.mem_image.mp him with ⟨j, _, hj⟩
        left
        exact ⟨j, Fin.ext (by simpa [kp] using congrArg Fin.val hj.symm)⟩
      · right
        have hmem : kp ∈ compSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, him⟩
        have hrange : kp ∈ Set.range compEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases hrange with ⟨r, hr⟩
        have hpn := S.hpn
        have hrlt : r.1 < p - t := r.2
        refine ⟨⟨r.1, by omega⟩, ?_⟩
        simp only [idxPerp, hrlt, ↓reduceDIte]
        exact Fin.ext (by simpa [kp] using congrArg Fin.val hr.symm)
    · right
      refine ⟨⟨(p - t) + (k.1 - p), by omega⟩, ?_⟩
      have hnot : ¬ ((p - t) + (k.1 - p) < p - t) := by omega
      simp only [idxPerp, hnot, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

lemma XsubPerp_conjTranspose_mul_self {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ) :
    (S.XsubPerp τ hτ)ᴴ * S.XsubPerp τ hτ = 1 := by
  have ⟨hinj, _, _⟩ := S.XsubPerp_col_index_inj hτ
  let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
  have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
  let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
  let idxPerp : Fin (n - t) → Fin n := fun q =>
    if hq : q.1 < p - t then
      ⟨(compEmb ⟨q.1, hq⟩).1, lt_of_lt_of_le (compEmb ⟨q.1, hq⟩).2 S.hpn⟩
    else
      ⟨p + (q.1 - (p - t)), by omega⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun S.hQL (idxPerp a)) (idxPerp b)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hiff : idxPerp a = idxPerp b ↔ a = b := hinj.eq_iff
  have hcol : ∀ r q, S.XsubPerp τ hτ r q = S.Q r (idxPerp q) := by
    intro r q
    simp only [XsubPerp, idxPerp, Matrix.of_apply]
    split_ifs <;> rfl
  simpa [hcol, Matrix.conjTranspose_apply, hiff] using h

lemma Xsub_add_XsubPerp_proj {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ) :
    S.Xsub τ * (S.Xsub τ)ᴴ + S.XsubPerp τ hτ * (S.XsubPerp τ hτ)ᴴ = 1 := by
  have ⟨hinj, hdisj, hcov⟩ := S.XsubPerp_col_index_inj hτ
  let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
  have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
  let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
  let idxPerp : Fin (n - t) → Fin n := fun q =>
    if hq : q.1 < p - t then
      ⟨(compEmb ⟨q.1, hq⟩).1, lt_of_lt_of_le (compEmb ⟨q.1, hq⟩).2 S.hpn⟩
    else
      ⟨p + (q.1 - (p - t)), by omega⟩
  let idxSub : Fin t → Fin n := fun j => ⟨(τ j).1, lt_of_lt_of_le (τ j).2 S.hpn⟩
  have hSub_inj : Function.Injective idxSub := fun j₁ j₂ h =>
    hτ (Fin.ext (by simpa [idxSub] using congrArg Fin.val h))
  let s1 : Finset (Fin n) := Finset.univ.image idxSub
  let s2 : Finset (Fin n) := Finset.univ.image idxPerp
  have hs_disj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨q, _, hEq⟩
    exact hdisj j q hEq.symm
  have hs_union : s1 ∪ s2 = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, s1, s2, Finset.mem_image, true_and]
    rcases hcov k with ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  have h := congrFun (congrFun S.hQR a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, ← hs_union, Finset.sum_union hs_disj]
  have hcol1 : ∀ r j, S.Xsub τ r j = S.Q r (idxSub j) := by
    intro r j; rw [Xsub, mul_colSelect_apply]; rfl
  have hcol2 : ∀ r q, S.XsubPerp τ hτ r q = S.Q r (idxPerp q) := by
    intro r q
    simp only [XsubPerp, idxPerp, Matrix.of_apply]
    split_ifs <;> rfl
  congr 1
  · rw [Finset.sum_image (fun x _ y _ h => hSub_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hcol1, Matrix.conjTranspose_apply]
  · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [hcol2, Matrix.conjTranspose_apply, idxPerp, compEmb, compSet]

/-- Key structural identity for biorthogonal `Y` (`Xᴴ Y = 1`):
`(XsubPerp τ)ᴴ * (Y * colSelect τ) = tailEmbed * (Xperpᴴ * (Y * colSelect τ))`. -/
lemma XsubPerp_conjTranspose_mul_Ysub {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    (S.XsubPerp τ hτ)ᴴ * (Y * colSelect τ) = tailEmbed htp S.hpn * (S.Xperpᴴ * (Y * colSelect τ)) := by
  intro htp
  ext q j
  by_cases hq : q.1 < p - t
  · rw [tailEmbed_mul_apply_lt htp S.hpn _ q j hq]
    let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
    let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
    have hnot : compEmb ⟨q.1, hq⟩ ≠ τ j := by
      intro hEq
      have hmem := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem compSet (card_univ_sdiff_image hτ) ⟨q.1, hq⟩)).2
      exact hmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩)
    have hrow : ((S.XsubPerp τ hτ)ᴴ * (Y * colSelect τ)) q j =
        (S.Xᴴ * Y) (compEmb ⟨q.1, hq⟩) (τ j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_colSelect_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      simp [XsubPerp, X, hq, compSet, compEmb]
    rw [hrow, hbiorth, Matrix.one_apply]
    simp [hnot]
  · have hge : p - t ≤ q.1 := not_lt.mp hq
    rw [tailEmbed_mul_apply_ge htp S.hpn _ q j hge]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp [XsubPerp, Xperp, hq]

/-- Filtered version of the structural identity:
`(XsubPerp τ)ᴴ * (F * (Y * colSelect τ)) = tailEmbed * (diag(fTail) * (Xperpᴴ * (Y * colSelect τ)))`. -/
lemma XsubPerp_conjTranspose_mul_F_Ysub {t : ℕ} {τ : Fin t → Fin p} (hτ : Function.Injective τ)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    (S.XsubPerp τ hτ)ᴴ * (S.F * (Y * colSelect τ)) =
      tailEmbed htp S.hpn * (Matrix.diagonal S.fTail * (S.Xperpᴴ * (Y * colSelect τ))) := by
  intro htp
  ext q j
  have hQF := S.Q_conjTranspose_mul_F
  by_cases hq : q.1 < p - t
  · rw [tailEmbed_mul_apply_lt htp S.hpn _ q j hq]
    let compSet : Finset (Fin p) := Finset.univ \ Finset.univ.image τ
    let compEmb : Fin (p - t) ↪o Fin p := compSet.orderEmbOfFin (card_univ_sdiff_image hτ)
    have hnot : compEmb ⟨q.1, hq⟩ ≠ τ j := by
      intro hEq
      have hmem := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem compSet (card_univ_sdiff_image hτ) ⟨q.1, hq⟩)).2
      exact hmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩)
    have hrow : ((S.XsubPerp τ hτ)ᴴ * (S.F * (Y * colSelect τ))) q j =
        S.fTarget (compEmb ⟨q.1, hq⟩) * (S.Xᴴ * Y) (compEmb ⟨q.1, hq⟩) (τ j) := by
      rw [← Matrix.mul_assoc]
      have hXF : ∀ c, ((S.XsubPerp τ hτ)ᴴ * S.F) q c = S.fTarget (compEmb ⟨q.1, hq⟩) * S.Xᴴ (compEmb ⟨q.1, hq⟩) c := by
        intro c
        have h1 := congrFun (congrFun S.X_conjTranspose_mul_F (compEmb ⟨q.1, hq⟩)) c
        rw [Matrix.diagonal_mul] at h1
        rw [← h1]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [XsubPerp, X, Matrix.conjTranspose_apply, hq, compSet, compEmb]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hXF c, mul_colSelect_apply, mul_assoc]
    rw [hrow, hbiorth, Matrix.one_apply]
    simp [hnot]
  · have hge : p - t ≤ q.1 := not_lt.mp hq
    rw [tailEmbed_mul_apply_ge htp S.hpn _ q j hge]
    rw [← Matrix.mul_assoc (S.XsubPerp τ hτ)ᴴ S.F, ← Matrix.mul_assoc (Matrix.diagonal S.fTail) S.Xperpᴴ]
    have hrow : ∀ c, ((S.XsubPerp τ hτ)ᴴ * S.F) q c =
        (Matrix.diagonal S.fTail * S.Xperpᴴ) ⟨q.1 - (p - t), by omega⟩ c := by
      intro c
      rw [← S.Xperp_conjTranspose_mul_F, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [XsubPerp, Xperp, Matrix.conjTranspose_apply, hq]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hrow c]

end NormalFilter

end NormalFilterSetup

section Lemma3_1

/-- **Lemma 3.1** (`lm:auxvec`, eq. (3.1) of Zhou–Argentati–Knyazev–Neymeyr 2023):
Given orthonormal basis matrices `X, Ỹ ∈ ℂ^{n × p}` with `∠(𝒳, 𝒴) < π/2` (equivalently
`((Xᴴ Ỹ)ᴴ (Xᴴ Ỹ)).PosDef`), the `p × p` matrix `Xᴴ Ỹ` is invertible, and
`Y = Ỹ (Xᴴ Ỹ)⁻¹` satisfies `Xᴴ Y = I_p` (biorthogonality eq. (3.1)) and `(Yᴴ Y).PosDef`. -/
theorem lemma_3_1_biorthogonal {n p : ℕ}
    {X Yt : Matrix (Fin n) (Fin p) ℂ}
    (_hX : Xᴴ * X = 1) (hYt : Ytᴴ * Yt = 1)
    (hXYt : ((Xᴴ * Yt)ᴴ * (Xᴴ * Yt)).PosDef) :
    let Y : Matrix (Fin n) (Fin p) ℂ := Yt * (Xᴴ * Yt)⁻¹
    IsUnit (Xᴴ * Yt).det ∧
    Xᴴ * Y = 1 ∧
    (Yᴴ * Y).PosDef := by
  have hdet_gram : IsUnit ((Xᴴ * Yt)ᴴ * (Xᴴ * Yt)).det := isUnit_det_of_posDef hXYt
  have hdet : IsUnit (Xᴴ * Yt).det := by
    rw [Matrix.det_mul] at hdet_gram
    exact isUnit_of_mul_isUnit_right hdet_gram
  refine ⟨hdet, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hdet
  · have hEq : (Yt * (Xᴴ * Yt)⁻¹)ᴴ * (Yt * (Xᴴ * Yt)⁻¹) =
        ((Xᴴ * Yt)⁻¹)ᴴ * (1 : Matrix (Fin p) (Fin p) ℂ) * (Xᴴ * Yt)⁻¹ := by
      calc (Yt * (Xᴴ * Yt)⁻¹)ᴴ * (Yt * (Xᴴ * Yt)⁻¹)
          = ((Xᴴ * Yt)⁻¹)ᴴ * (Ytᴴ * Yt) * (Xᴴ * Yt)⁻¹ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((Xᴴ * Yt)⁻¹)ᴴ * 1 * (Xᴴ * Yt)⁻¹ := by rw [hYt]
    rw [hEq]
    refine Matrix.PosDef.one.conjTranspose_mul_mul_same ?_
    have hinv_unit : IsUnit ((Xᴴ * Yt)⁻¹).det := by
      have hmul : (Xᴴ * Yt) * (Xᴴ * Yt)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
      have hdet1 : (Xᴴ * Yt).det * ((Xᴴ * Yt)⁻¹).det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero))
    exact Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hinv_unit)

end Lemma3_1

section Theorem3_5AndLemmas

/-- **Core Multi-Angle Majorization for Any Power `c`** (shared engine of Theorem 3.5 for `c = 1`
and Lemma 3.6 for `c = 2`, Subsection 6.5 of Zhou–Argentati–Knyazev–Neymeyr 2023):
Given `S : NormalFilter n p`, biorthogonal `Y` (`Xᴴ Y = 1`), an injective selection
`τ : Fin t → Fin p` with `t ≤ n - p`, and `∀ j, f(λ_{τ j}) ≠ 0`:
1. `Y_τ = Y * colSelect τ` and `Y'_τ = F * Y_τ` have full column rank `t`.
2. For any orthonormal bases `U_τ` of `Y_τ` and `U'_τ` of `Y'_τ`:
   `tan^c Θ(X_τ, Y'_τ) ≺_w (Φ_τ · Φ̂_t · tanΘ(X_τ, Y_τ))^c`.
3. If `Y_orth` is an orthonormal basis of `Y` (`Y = Y_orth * G`), then componentwise:
   `tanΘ(X_τ, Y_τ) ≤ tanΘ_t(X, Y)`. -/
theorem multi_angle_majorization_pow {n p t : ℕ} (S : NormalFilter n p)
    {τ : Fin t → Fin p} (hτ : Function.Injective τ) (htnp : t ≤ n - p)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hf_nz : ∀ j : Fin t, S.fTarget (τ j) ≠ 0) (c : ℕ) :
    let Ytau := Y * colSelect τ
    let Y'tau := S.F * Ytau
    (Ytauᴴ * Ytau).PosDef ∧
    (Y'tauᴴ * Y'tau).PosDef ∧
    ∀ {Utau U'tau : Matrix (Fin n) (Fin t) ℂ}
      {G1 G1i G2 G2i : Matrix (Fin t) (Fin t) ℂ},
      Utauᴴ * Utau = 1 → Utau = Ytau * G1 → G1i * G1 = 1 → G1 * G1i = 1 →
      U'tauᴴ * U'tau = 1 → U'tau = Y'tau * G2 → G2i * G2 = 1 → G2 * G2i = 1 →
      (∀ k : Fin t, 0 < cosAngles le_rfl (S.Xsub τ) U'tau k) ∧
      (fun k : Fin t => (tanAngles le_rfl (S.Xsub τ) U'tau k) ^ c) ≺_w
        (fun k : Fin t =>
          (sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) k *
           sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩ *
           tanAngles le_rfl (S.Xsub τ) Utau k) ^ c) := by
  have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
  have htnt : t ≤ n - t := by omega
  let Ytau := Y * colSelect τ
  let Y'tau := S.F * Ytau
  have hXYtau : (S.Xsub τ)ᴴ * Ytau = 1 := by
    calc (S.Xsub τ)ᴴ * Ytau
        = (colSelect τ)ᴴ * (S.Xᴴ * Y) * colSelect τ := by
            simp [NormalFilter.Xsub, Ytau, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hbiorth, Matrix.mul_one, colSelect_conjTranspose_mul_self hτ]
  have hXYtau_pd : (((S.Xsub τ)ᴴ * Ytau)ᴴ * ((S.Xsub τ)ᴴ * Ytau)).PosDef := by
    rw [hXYtau]; simpa using Matrix.PosDef.one
  have hYtau_pd : (Ytauᴴ * Ytau).PosDef :=
    posDef_gram_of_proj_posDef (S.Xsub_conjTranspose_mul_self hτ) hXYtau_pd
  let Dtau : Matrix (Fin t) (Fin t) ℂ := Matrix.diagonal (S.fTarget ∘ τ)
  let DtauInv : Matrix (Fin t) (Fin t) ℂ := Matrix.diagonal (fun j => (S.fTarget (τ j))⁻¹)
  have hDtau_L : DtauInv * Dtau = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (hf_nz j)
  have hDtau_R : Dtau * DtauInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (hf_nz j)
  have hDtau_det : IsUnit Dtau.det := Matrix.isUnit_det_of_left_inverse hDtau_L
  have hXY'tau : (S.Xsub τ)ᴴ * Y'tau = Dtau := by
    calc (S.Xsub τ)ᴴ * Y'tau = ((S.Xsub τ)ᴴ * S.F) * Ytau := by simp [Y'tau, Matrix.mul_assoc]
      _ = Dtau * ((S.Xsub τ)ᴴ * Ytau) := by rw [S.Xsub_conjTranspose_mul_F, Matrix.mul_assoc]
      _ = Dtau := by rw [hXYtau, Matrix.mul_one]
  have hXY'tau_pd : (((S.Xsub τ)ᴴ * Y'tau)ᴴ * ((S.Xsub τ)ᴴ * Y'tau)).PosDef := by
    rw [hXY'tau]
    exact posDef_conjTranspose_mul_self_of_injective
      (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Dtau).mpr hDtau_det))
  have hY'tau_pd : (Y'tauᴴ * Y'tau).PosDef :=
    posDef_gram_of_proj_posDef (S.Xsub_conjTranspose_mul_self hτ) hXY'tau_pd
  refine ⟨hYtau_pd, hY'tau_pd, ?_⟩
  intro Utau U'tau G1 G1i G2 G2i hU1 hU1eq hG1L hG1R hU2 hU2eq hG2L hG2R
  have hXU'tau_pd : (((S.Xsub τ)ᴴ * U'tau)ᴴ * ((S.Xsub τ)ᴴ * U'tau)).PosDef := by
    have hEq : ((S.Xsub τ)ᴴ * U'tau)ᴴ * ((S.Xsub τ)ᴴ * U'tau) =
        G2ᴴ * (((S.Xsub τ)ᴴ * Y'tau)ᴴ * ((S.Xsub τ)ᴴ * Y'tau)) * G2 := by
      rw [hU2eq]
      simp [Y'tau, Ytau, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact hXY'tau_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det G2).mpr (Matrix.isUnit_det_of_left_inverse hG2L)))
  refine ⟨cosAngles_pos_of_posDef le_rfl hXU'tau_pd, ?_⟩
  -- Apply Lemma 2.1 to `Ytau` and `Y'tau`
  let G : Matrix (Fin (n - p)) (Fin t) ℂ := S.Xperpᴴ * Ytau
  let Dtail : Matrix (Fin (n - p)) (Fin (n - p)) ℂ := Matrix.diagonal S.fTail
  have hW_eq : (S.XsubPerp τ hτ)ᴴ * Ytau * pinvFullCol ((S.Xsub τ)ᴴ * Ytau) =
      tailEmbed htp S.hpn * G := by
    rw [hXYtau, pinvFullCol_one, Matrix.mul_one]
    exact S.XsubPerp_conjTranspose_mul_Ysub hτ hbiorth
  have hW'_eq : (S.XsubPerp τ hτ)ᴴ * Y'tau * pinvFullCol ((S.Xsub τ)ᴴ * Y'tau) =
      tailEmbed htp S.hpn * (Dtail * G * DtauInv) := by
    rw [hXY'tau, pinvFullCol_eq_inv_of_square hDtau_det]
    have hDinv : Dtau⁻¹ = DtauInv := by
      calc Dtau⁻¹ = Dtau⁻¹ * (Dtau * DtauInv) := by rw [hDtau_R, Matrix.mul_one]
        _ = (Dtau⁻¹ * Dtau) * DtauInv := by simp [Matrix.mul_assoc]
        _ = DtauInv := by rw [Matrix.nonsing_inv_mul _ hDtau_det, Matrix.one_mul]
    rw [hDinv]
    have h1 := S.XsubPerp_conjTranspose_mul_F_Ysub hτ hbiorth
    calc (S.XsubPerp τ hτ)ᴴ * Y'tau * DtauInv
        = (tailEmbed htp S.hpn * (Dtail * G)) * DtauInv := by rw [h1]
      _ = tailEmbed htp S.hpn * (Dtail * G * DtauInv) := by simp [Matrix.mul_assoc]
  have hlem1 := lemma_2_1_tangent_singular_values le_rfl htnt
    (S.Xsub_conjTranspose_mul_self hτ) (S.XsubPerp_conjTranspose_mul_self hτ)
    (S.Xsub_add_XsubPerp_proj hτ) hU1 hU1eq hG1L hG1R hXYtau_pd
  have hlem2 := lemma_2_1_tangent_singular_values le_rfl htnt
    (S.Xsub_conjTranspose_mul_self hτ) (S.XsubPerp_conjTranspose_mul_self hτ)
    (S.Xsub_add_XsubPerp_proj hτ) hU2 hU2eq hG2L hG2R hXY'tau_pd
  have hSG : ∀ k : Fin t, singValLead (le_min htnp le_rfl) G k = tanAngles le_rfl (S.Xsub τ) Utau k := by
    intro k
    have h1 := hlem1 k
    rw [hW_eq] at h1
    have h2 := singVal_isometry_mul_eq (by omega : n - p ≤ n - t)
      (tailEmbed_conjTranspose_mul_self htp S.hpn) G ⟨k.1, lt_of_lt_of_le k.2 (le_min htnp le_rfl)⟩
    exact h2.symm.trans h1
  have hSprod : ∀ k : Fin t, singValLead (le_min htnp le_rfl) (Dtail * G * DtauInv) k =
      tanAngles le_rfl (S.Xsub τ) U'tau k := by
    intro k
    have h1 := hlem2 k
    rw [hW'_eq] at h1
    have h2 := singVal_isometry_mul_eq (by omega : n - p ≤ n - t)
      (tailEmbed_conjTranspose_mul_self htp S.hpn) (Dtail * G * DtauInv)
      ⟨k.1, lt_of_lt_of_le k.2 (le_min htnp le_rfl)⟩
    exact h2.symm.trans h1
  have hSDtail : ∀ k : Fin t, singValLead (le_min htnp htnp) Dtail k =
      sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩ := by
    intro k
    have hd := congrFun (singVal_diagonal S.fTail) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩
    exact hd
  have hSDtau : ∀ k : Fin t, singValLead (le_min le_rfl le_rfl) DtauInv k =
      sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) k := by
    intro k
    have hd := congrFun (singVal_diagonal (fun j : Fin t => (S.fTarget (τ j))⁻¹)) k
    have hidx : (⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl le_rfl)⟩ : Fin (min t t)) =
        k.cast (min_self t).symm := Fin.ext rfl
    rw [singValLead, hidx]
    simpa only [DtauInv, norm_inv] using hd
  have hmaj := lemma_2_2_product htnp htnp le_rfl le_rfl Dtail G DtauInv c
  have hlhs : (fun k : Fin t => (singValLead (le_min htnp le_rfl) (Dtail * G * DtauInv) k) ^ c) =
      (fun k : Fin t => (tanAngles le_rfl (S.Xsub τ) U'tau k) ^ c) := by
    ext k; rw [hSprod k]
  have hrhs : (fun k : Fin t =>
      (singValLead (le_min htnp htnp) Dtail k *
       singValLead (le_min htnp le_rfl) G k *
       singValLead (le_min le_rfl le_rfl) DtauInv k) ^ c) =
      (fun k : Fin t =>
        (sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) k *
         sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩ *
         tanAngles le_rfl (S.Xsub τ) Utau k) ^ c) := by
    ext k; rw [hSDtail k, hSG k, hSDtau k]; ring
  rw [hlhs, hrhs] at hmaj
  exact hmaj

/-- **Column-Restriction Monotonicity** (Subsection 6.4 and eq. (3.9) of Zhou–Argentati–Knyazev–Neymeyr 2023):
`tanΘ(X_τ, Y_τ) ≤ tanΘ_t(X, Y)` componentwise whenever `p ≤ n - p` (so `t ≤ p ≤ n - p`). -/
theorem tanAngles_sub_le_lead {n p t : ℕ} (S : NormalFilter n p)
    {τ : Fin t → Fin p} (hτ : Function.Injective τ) (hpnp : p ≤ n - p)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    {Utau : Matrix (Fin n) (Fin t) ℂ} (hUtau : Utauᴴ * Utau = 1)
    {G1 G1i : Matrix (Fin t) (Fin t) ℂ} (hU1 : Utau = (Y * colSelect τ) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    ∀ k : Fin t,
      tanAngles le_rfl (S.Xsub τ) Utau k ≤
        tanAngles le_rfl S.X Yorth ⟨k.1, lt_of_lt_of_le k.2 htp⟩ := by
  intro htp k
  have htnp : t ≤ n - p := le_trans htp hpnp
  have htnt : t ≤ n - t := by omega
  let Ytau := Y * colSelect τ
  have hXYtau : (S.Xsub τ)ᴴ * Ytau = 1 := by
    calc (S.Xsub τ)ᴴ * Ytau
        = (colSelect τ)ᴴ * (S.Xᴴ * Y) * colSelect τ := by
            simp [NormalFilter.Xsub, Ytau, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hbiorth, Matrix.mul_one, colSelect_conjTranspose_mul_self hτ]
  have hXYtau_pd : (((S.Xsub τ)ᴴ * Ytau)ᴴ * ((S.Xsub τ)ᴴ * Ytau)).PosDef := by
    rw [hXYtau]; simpa using Matrix.PosDef.one
  have hXY_pd : ((S.Xᴴ * Y)ᴴ * (S.Xᴴ * Y)).PosDef := by
    rw [hbiorth]; simpa using Matrix.PosDef.one
  have hlem_sub := lemma_2_1_tangent_singular_values le_rfl htnt
    (S.Xsub_conjTranspose_mul_self hτ) (S.XsubPerp_conjTranspose_mul_self hτ)
    (S.Xsub_add_XsubPerp_proj hτ) hUtau hU1 hG1L hG1R hXYtau_pd k
  have hlem_full := lemma_2_1_tangent_singular_values le_rfl hpnp
    S.X_conjTranspose_mul_X S.Xperp_conjTranspose_mul_Xperp
    S.X_mul_X_conjTranspose_add_Xperp hYorth hY0 hG0L hG0R hXY_pd
    ⟨k.1, lt_of_lt_of_le k.2 htp⟩
  have hW_sub : (S.XsubPerp τ hτ)ᴴ * Ytau * pinvFullCol ((S.Xsub τ)ᴴ * Ytau) =
      tailEmbed htp S.hpn * (S.Xperpᴴ * Y * colSelect τ) := by
    rw [hXYtau, pinvFullCol_one, Matrix.mul_one, S.XsubPerp_conjTranspose_mul_Ysub hτ hbiorth, Matrix.mul_assoc]
  have hW_full : S.Xperpᴴ * Y * pinvFullCol (S.Xᴴ * Y) = S.Xperpᴴ * Y := by
    rw [hbiorth, pinvFullCol_one, Matrix.mul_one]
  rw [hW_sub] at hlem_sub
  rw [hW_full] at hlem_full
  have hiso := singVal_isometry_mul_eq (by omega : n - p ≤ n - t)
    (tailEmbed_conjTranspose_mul_self htp S.hpn) (S.Xperpᴴ * Y * colSelect τ)
    ⟨k.1, lt_of_lt_of_le k.2 (le_min htnp le_rfl)⟩
  rw [← hlem_sub, ← hlem_full, hiso]
  exact singVal_mul_isometry_le (S.Xperpᴴ * Y) (colSelect_conjTranspose_mul_self hτ) htp
    ⟨k.1, lt_of_lt_of_le k.2 (le_min htnp le_rfl)⟩

/-- **Theorem 3.5** (`thm:blmemajor`, eq. (3.7) of Zhou–Argentati–Knyazev–Neymeyr 2023):
For any injective index selection `τ : Fin t → Fin p` with `t ≤ n - p`, biorthogonal `Y`,
`∀ i : Fin p, f(λ_i) ≠ 0`, and orthonormal bases `U_τ` of `Y_τ` and `V'` of `Y' = F * Y`:
`tanΘ(X_τ, Y') ≺_w Φ_τ · Φ̂_t · tanΘ(X_τ, Y_τ)`. -/
theorem theorem_3_5_multi_angle_majorization {n p t : ℕ} (S : NormalFilter n p)
    {τ : Fin t → Fin p} (hτ : Function.Injective τ) (htnp : t ≤ n - p)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hf_nz : ∀ i : Fin p, S.fTarget i ≠ 0)
    {Utau : Matrix (Fin n) (Fin t) ℂ} (hUtau : Utauᴴ * Utau = 1)
    {G1 G1i : Matrix (Fin t) (Fin t) ℂ} (hU1 : Utau = (Y * colSelect τ) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1)
    {V' : Matrix (Fin n) (Fin p) ℂ} (hV' : V'ᴴ * V' = 1)
    {Gp Gpi : Matrix (Fin p) (Fin p) ℂ} (hV'eq : V' = (S.F * Y) * Gp)
    (_hGpL : Gpi * Gp = 1) (hGpR : Gp * Gpi = 1) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    tanAngles htp V' (S.Xsub τ) ≺_w
      (fun k : Fin t =>
        sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) k *
        sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩ *
        tanAngles le_rfl (S.Xsub τ) Utau k) := by
  intro htp
  obtain ⟨_, hY'tau_pd, hcore⟩ :=
    multi_angle_majorization_pow S hτ htnp hbiorth (fun j => hf_nz (τ j)) 1
  obtain ⟨U'tau, R, Rinv, hU'tau, hRRi, hRiR, hU'eq, _⟩ :=
    exists_orthonormal_basis_of_posDef_gram hY'tau_pd
  obtain ⟨hpos_cos, hmaj_sub⟩ := hcore hUtau hU1 hG1L hG1R hU'tau hU'eq hRRi hRiR
  have hfac : U'tau = V' * (Gpi * colSelect τ * Rinv) := by
    calc U'tau = S.F * (Y * colSelect τ) * Rinv := hU'eq
      _ = (S.F * Y) * (colSelect τ * Rinv) := by simp [Matrix.mul_assoc]
      _ = (S.F * Y) * (Gp * Gpi) * (colSelect τ * Rinv) := by rw [hGpR, Matrix.mul_one]
      _ = ((S.F * Y) * Gp) * (Gpi * colSelect τ * Rinv) := by simp [Matrix.mul_assoc]
      _ = V' * (Gpi * colSelect τ * Rinv) := by rw [← hV'eq]
  have hproj : (V' * V'ᴴ - U'tau * U'tauᴴ).PosSemidef :=
    proj_sub_posSemidef_of_span_le hU'tau hV' hfac
  have hpos_symm : ∀ k : Fin t, 0 < cosAngles le_rfl U'tau (S.Xsub τ) k := by
    intro k; rw [cosAngles_symm]; exact hpos_cos k
  have hle_tan : ∀ k : Fin t,
      tanAngles htp V' (S.Xsub τ) k ≤ tanAngles le_rfl (S.Xsub τ) U'tau k := by
    intro k
    rw [tanAngles_symm U'tau (S.Xsub τ)]
    exact tanAngles_le_of_proj_le htp hpos_symm hproj k
  have h1 : tanAngles htp V' (S.Xsub τ) ≺_w tanAngles le_rfl (S.Xsub τ) U'tau :=
    weakMajorizes_of_le hle_tan
  exact weakMajorizes_trans h1 (by simpa [pow_one] using hmaj_sub)

/-- **Theorem 3.5 — Auxiliary-Subspace Elimination** (eq. (3.9) of Zhou–Argentati–Knyazev–Neymeyr 2023):
`tanΘ(X_τ, Y') ≺_w Φ_τ · Φ̂_t · tanΘ_t(X, Y)`. -/
theorem theorem_3_5_elim_aux {n p t : ℕ} (S : NormalFilter n p)
    {τ : Fin t → Fin p} (hτ : Function.Injective τ) (hpnp : p ≤ n - p)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    (hf_nz : ∀ i : Fin p, S.fTarget i ≠ 0)
    {V' : Matrix (Fin n) (Fin p) ℂ} (hV' : V'ᴴ * V' = 1)
    {Gp Gpi : Matrix (Fin p) (Fin p) ℂ} (hV'eq : V' = (S.F * Y) * Gp)
    (hGpL : Gpi * Gp = 1) (hGpR : Gp * Gpi = 1) :
    have htp : t ≤ p := by simpa using Fintype.card_le_of_injective τ hτ
    have htnp : t ≤ n - p := le_trans htp hpnp
    tanAngles htp V' (S.Xsub τ) ≺_w
      (fun k : Fin t =>
        sortDesc (fun j : Fin t => ‖S.fTarget (τ j)‖⁻¹) k *
        sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 htnp⟩ *
        tanAngles le_rfl S.X Yorth ⟨k.1, lt_of_lt_of_le k.2 htp⟩) := by
  intro htp htnp
  obtain ⟨hYtau_pd, _, _⟩ :=
    multi_angle_majorization_pow S hτ htnp hbiorth (fun j => hf_nz (τ j)) 1
  obtain ⟨Utau, R, Rinv, hUtau, hRRi, hRiR, hU1, _⟩ :=
    exists_orthonormal_basis_of_posDef_gram hYtau_pd
  have h1 := theorem_3_5_multi_angle_majorization S hτ htnp hbiorth hf_nz
    hUtau hU1 hRRi hRiR hV' hV'eq hGpL hGpR
  have h2 := tanAngles_sub_le_lead S hτ hpnp hbiorth hYorth hY0 hG0L hG0R hUtau hU1 hRRi hRiR
  refine weakMajorizes_trans h1 (weakMajorizes_of_le fun k => ?_)
  refine mul_le_mul_of_nonneg_left (h2 k) ?_
  exact mul_nonneg (sortDesc_nonneg (fun _ => inv_nonneg.mpr (norm_nonneg _)) k)
    (sortDesc_nonneg (fun _ => norm_nonneg _) _)

/-- **Lemma 3.2** (`lm:blme`, eq. (3.2) of Zhou–Argentati–Knyazev–Neymeyr 2023):
For each `i : Fin p` with `p ≤ n - p` (and `p < n`), `σ_i = (max_{j≥p} |f(λ_j)|) / |f(λ_i)|`:
`tan ∠(x_i, 𝒴') ≤ σ_i tan ∠(x_i, y_i) ≤ σ_i tan ∠(𝒳, 𝒴)`. -/
theorem lemma_3_2_single_angle {n p : ℕ} (S : NormalFilter n p)
    (hpnp : p ≤ n - p) (i : Fin p)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    (hf_nz : ∀ q : Fin p, S.fTarget q ≠ 0)
    {Ui : Matrix (Fin n) (Fin 1) ℂ} (hUi : Uiᴴ * Ui = 1)
    {g1 g1i : Matrix (Fin 1) (Fin 1) ℂ} (hUieq : Ui = (Y * colSelect (fun _ : Fin 1 => i)) * g1)
    (hg1L : g1i * g1 = 1) (hg1R : g1 * g1i = 1)
    {V' : Matrix (Fin n) (Fin p) ℂ} (hV' : V'ᴴ * V' = 1)
    {Gp Gpi : Matrix (Fin p) (Fin p) ℂ} (hV'eq : V' = (S.F * Y) * Gp)
    (hGpL : Gpi * Gp = 1) (hGpR : Gp * Gpi = 1) :
    have h1p : 1 ≤ p := by have := i.2; omega
    have h1np : 1 ≤ n - p := le_trans h1p hpnp
    let σi : ℝ := sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨0, h1np⟩ / ‖S.fTarget i‖
    tanAngles h1p V' (S.Xsub (fun _ : Fin 1 => i)) ⟨0, Nat.zero_lt_one⟩ ≤
      σi * tanAngles le_rfl (S.Xsub (fun _ : Fin 1 => i)) Ui ⟨0, Nat.zero_lt_one⟩ ∧
    σi * tanAngles le_rfl (S.Xsub (fun _ : Fin 1 => i)) Ui ⟨0, Nat.zero_lt_one⟩ ≤
      σi * tanAngles le_rfl S.X Yorth ⟨0, by have := i.2; omega⟩ := by
  intro h1p h1np σi
  let τ : Fin 1 → Fin p := fun _ => i
  have hτ : Function.Injective τ := fun a b _ => Subsingleton.elim a b
  have hmaj := theorem_3_5_multi_angle_majorization S hτ h1np hbiorth hf_nz
    hUi hUieq hg1L hg1R hV' hV'eq hGpL hGpR ⟨0, Nat.zero_lt_one⟩
  have hIic0 : Finset.Iic (⟨0, Nat.zero_lt_one⟩ : Fin 1) = {⟨0, Nat.zero_lt_one⟩} := by
    ext x; simp [Fin.ext_iff]
  have hsort1 : ∀ a : Fin 1 → ℝ, sortDesc a ⟨0, Nat.zero_lt_one⟩ = a ⟨0, Nat.zero_lt_one⟩ := by
    intro a
    rw [sortDesc_eq_self_of_antitone (fun x y _ => by rw [Subsingleton.elim x y])]
  rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, hsort1, hsort1, hsort1] at hmaj
  have hσ_eq : ‖S.fTarget i‖⁻¹ * sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨0, h1np⟩ = σi := by
    simp [σi, div_eq_mul_inv, mul_comm]
  have hpart1 : tanAngles h1p V' (S.Xsub τ) ⟨0, Nat.zero_lt_one⟩ ≤
      σi * tanAngles le_rfl (S.Xsub τ) Ui ⟨0, Nat.zero_lt_one⟩ := by
    simpa [τ, hσ_eq] using hmaj
  have hle := tanAngles_sub_le_lead S hτ hpnp hbiorth hYorth hY0 hG0L hG0R hUi hUieq hg1L hg1R
    ⟨0, Nat.zero_lt_one⟩
  have hσ_nn : 0 ≤ σi :=
    div_nonneg (sortDesc_nonneg (fun _ => norm_nonneg _) _) (norm_nonneg _)
  exact ⟨hpart1, mul_le_mul_of_nonneg_left hle hσ_nn⟩

/-- **Lemma 3.3** (`lm:blmervi`, eq. (3.4) of Zhou–Argentati–Knyazev–Neymeyr 2023):
For `0 < i ≤ p ≤ n - p` and `∀ j : Fin i, f(λ_j) ≠ 0`, the matrix `Y'_i = F * Y_i` has full
column rank `i` (`(Y'_iᴴ Y'_i).PosDef`), and for orthonormal bases `U_i` of `Y_i` and `U'_i` of `Y'_i`:
`tan ∠(𝒳_i, 𝒴'_i) ≤ (max_{j≥p} |f(λ_j)| / min_{j<i} |f(λ_j)|) * tan ∠(𝒳_i, 𝒴_i)`. -/
theorem lemma_3_3_aux_subspace {n p i : ℕ} (S : NormalFilter n p)
    (hi0 : 0 < i) (hip : i ≤ p) (hinp : i ≤ n - p)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hf_nz : ∀ j : Fin i, S.fTarget (Fin.castLE hip j) ≠ 0) :
    let τ : Fin i → Fin p := Fin.castLE hip
    let Y'i := S.F * (Y * colSelect τ)
    (Y'iᴴ * Y'i).PosDef ∧
    ∀ {Ui U'i : Matrix (Fin n) (Fin i) ℂ}
      {G1 G1i G2 G2i : Matrix (Fin i) (Fin i) ℂ},
      Uiᴴ * Ui = 1 → Ui = (Y * colSelect τ) * G1 → G1i * G1 = 1 → G1 * G1i = 1 →
      U'iᴴ * U'i = 1 → U'i = Y'i * G2 → G2i * G2 = 1 → G2 * G2i = 1 →
      tanAngles le_rfl (S.Xsub τ) U'i ⟨0, hi0⟩ ≤
        sortDesc (fun j : Fin i => ‖S.fTarget (τ j)‖⁻¹) ⟨0, hi0⟩ *
        sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨0, lt_of_lt_of_le hi0 hinp⟩ *
        tanAngles le_rfl (S.Xsub τ) Ui ⟨0, hi0⟩ := by
  let τ : Fin i → Fin p := Fin.castLE hip
  have hτ : Function.Injective τ := Fin.castLE_injective hip
  obtain ⟨_, hY'i_pd, hcore⟩ := multi_angle_majorization_pow S hτ hinp hbiorth hf_nz 1
  refine ⟨hY'i_pd, ?_⟩
  intro Ui U'i G1 G1i G2 G2i hU1 hU1eq hG1L hG1R hU2 hU2eq hG2L hG2R
  obtain ⟨hpos_cos', hmaj⟩ := hcore hU1 hU1eq hG1L hG1R hU2 hU2eq hG2L hG2R
  have h0 := hmaj ⟨0, hi0⟩
  have hIic0 : Finset.Iic (⟨0, hi0⟩ : Fin i) = {⟨0, hi0⟩} := by
    ext x; simp [Fin.ext_iff, Fin.le_def]
  rw [hIic0, Finset.sum_singleton, Finset.sum_singleton] at h0
  have hantiL : Antitone (tanAngles le_rfl (S.Xsub τ) U'i) := tanAngles_antitone le_rfl hpos_cos'
  have hXU_pd : (((S.Xsub τ)ᴴ * Ui)ᴴ * ((S.Xsub τ)ᴴ * Ui)).PosDef := by
    have hXYtau : (S.Xsub τ)ᴴ * (Y * colSelect τ) = 1 := by
      calc (S.Xsub τ)ᴴ * (Y * colSelect τ)
          = (colSelect τ)ᴴ * (S.Xᴴ * Y) * colSelect τ := by
              simp [NormalFilter.Xsub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hbiorth, Matrix.mul_one, colSelect_conjTranspose_mul_self hτ]
    have hEq : (S.Xsub τ)ᴴ * Ui = G1 := by
      rw [hU1eq, ← Matrix.mul_assoc, hXYtau, Matrix.one_mul]
    rw [hEq]
    exact posDef_conjTranspose_mul_self_of_injective
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det G1).mpr (Matrix.isUnit_det_of_left_inverse hG1L)))
  have hantiR : Antitone (fun k : Fin i =>
      sortDesc (fun j : Fin i => ‖S.fTarget (τ j)‖⁻¹) k *
      sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 hinp⟩ *
      tanAngles le_rfl (S.Xsub τ) Ui k) :=
    antitone_mul_of_nonneg
      (antitone_mul_of_nonneg (sortDesc_antitone _)
        (fun _ _ h => sortDesc_antitone _ h)
        (fun _ => sortDesc_nonneg (fun _ => inv_nonneg.mpr (norm_nonneg _)) _)
        (fun _ => sortDesc_nonneg (fun _ => norm_nonneg _) _))
      (tanAngles_antitone le_rfl (cosAngles_pos_of_posDef le_rfl hXU_pd))
      (fun _ => mul_nonneg (sortDesc_nonneg (fun _ => inv_nonneg.mpr (norm_nonneg _)) _)
        (sortDesc_nonneg (fun _ => norm_nonneg _) _))
      (fun _ => tanAngles_nonneg _ _ _ _)
  simp only [pow_one] at h0
  rw [sortDesc_eq_self_of_antitone hantiL, sortDesc_eq_self_of_antitone hantiR] at h0
  exact h0

/-- **Lemma 3.6** (`lm:blmervimajor`, eq. (3.10) of Zhou–Argentati–Knyazev–Neymeyr 2023):
`tan²Θ(𝒳_i, 𝒴'_i) ≺_w Φ_i² · Φ̂_i² · tan²Θ(𝒳_i, 𝒴_i)`. -/
theorem lemma_3_6_squared_majorization {n p i : ℕ} (S : NormalFilter n p)
    (hip : i ≤ p) (hinp : i ≤ n - p)
    {Y : Matrix (Fin n) (Fin p) ℂ} (hbiorth : S.Xᴴ * Y = 1)
    (hf_nz : ∀ j : Fin i, S.fTarget (Fin.castLE hip j) ≠ 0)
    {Ui U'i : Matrix (Fin n) (Fin i) ℂ}
    {G1 G1i G2 G2i : Matrix (Fin i) (Fin i) ℂ}
    (hU1 : Uiᴴ * Ui = 1) (hU1eq : Ui = (Y * colSelect (Fin.castLE hip)) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1)
    (hU2 : U'iᴴ * U'i = 1) (hU2eq : U'i = (S.F * (Y * colSelect (Fin.castLE hip))) * G2)
    (hG2L : G2i * G2 = 1) (hG2R : G2 * G2i = 1) :
    let τ : Fin i → Fin p := Fin.castLE hip
    (fun k : Fin i => (tanAngles le_rfl (S.Xsub τ) U'i k) ^ 2) ≺_w
      (fun k : Fin i =>
        (sortDesc (fun j : Fin i => ‖S.fTarget (τ j)‖⁻¹) k *
         sortDesc (fun j : Fin (n - p) => ‖S.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 hinp⟩ *
         tanAngles le_rfl (S.Xsub τ) Ui k) ^ 2) := by
  let τ : Fin i → Fin p := Fin.castLE hip
  have hτ : Function.Injective τ := Fin.castLE_injective hip
  obtain ⟨_, _, hcore⟩ := multi_angle_majorization_pow S hτ hinp hbiorth hf_nz 2
  exact (hcore hU1 hU1eq hG1L hG1R hU2 hU2eq hG2L hG2R).2

end Theorem3_5AndLemmas

section Remark3_1

/-- **Remark 3.1** (eq. (3.8) of Zhou–Argentati–Knyazev–Neymeyr 2023):
Abstract invariant-subspace tangent majorization bound:
If `V ∈ ℂ^{n×t}` and `V⊥ ∈ ℂ^{n×r}` are complementary orthonormal bases leaving `F` block-diagonal
(`Vᴴ F = (Vᴴ F V) Vᴴ` and `V⊥ᴴ F = (V⊥ᴴ F V⊥) V⊥ᴴ`), `G = Vᴴ F V` is invertible, `Vᴴ Ũ` has full
column rank `s ≤ min(t, r)`, `U` is an orthonormal basis of `Ũ`, and `U_F` is an orthonormal basis
of `F Ũ`, then:
`tan^c Θ(U_F, V) ≺_w S_s^c((Vᴴ F V)⁻¹) · S_s^c(V⊥ᴴ F V⊥) · tan^c Θ(U, V)` for every `c : ℕ`
(setting `c = 1` gives eq. (3.8); `c = 2` is used in Remark 3.2 eqs. (3.12)–(3.13)). -/
theorem remark_3_1_abstract_invariant {n t r s : ℕ}
    (hst : s ≤ t) (hsr : s ≤ r)
    {V : Matrix (Fin n) (Fin t) ℂ} {Vp : Matrix (Fin n) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hVp : Vpᴴ * Vp = 1) (hcomp : V * Vᴴ + Vp * Vpᴴ = 1)
    (F : Matrix (Fin n) (Fin n) ℂ)
    (hinvV : Vᴴ * F = (Vᴴ * F * V) * Vᴴ)
    (hinvVp : Vpᴴ * F = (Vpᴴ * F * Vp) * Vpᴴ)
    {Ginv : Matrix (Fin t) (Fin t) ℂ}
    (hGL : Ginv * (Vᴴ * F * V) = 1) (hGR : (Vᴴ * F * V) * Ginv = 1)
    {Ut U UF : Matrix (Fin n) (Fin s) ℂ}
    (hU : Uᴴ * U = 1) (hUF : UFᴴ * UF = 1)
    {R1 R1i R2 R2i : Matrix (Fin s) (Fin s) ℂ}
    (hUeq : U = Ut * R1) (hR1L : R1i * R1 = 1) (hR1R : R1 * R1i = 1)
    (hUFeq : UF = (F * Ut) * R2) (hR2L : R2i * R2 = 1) (hR2R : R2 * R2i = 1)
    (hVUt : ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)).PosDef) (c : ℕ) :
    (fun k : Fin s => (tanAngles hst V UF k) ^ c) ≺_w
      (fun k : Fin s =>
        (singValLead (le_min hst hst) Ginv k *
         singValLead (le_min hsr hsr) (Vpᴴ * F * Vp) k *
         tanAngles hst V U k) ^ c) := by
  set G : Matrix (Fin t) (Fin t) ℂ := Vᴴ * F * V
  set Wt : Matrix (Fin t) (Fin s) ℂ := Vᴴ * Ut
  -- Polar factor `Wt = W * D` with `Wᴴ W = 1` and Hermitian `D = (Wtᴴ Wt)^{1/2}`
  obtain ⟨D, Dinv, _, hDinvH, hDD, hDDi, hDiD⟩ := exists_posDef_sqrt_inv hVUt
  set W : Matrix (Fin t) (Fin s) ℂ := Wt * Dinv
  have hW_iso : Wᴴ * W = 1 := by
    calc Wᴴ * W = Dinvᴴ * (Wtᴴ * Wt) * Dinv := by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * (D * D) * Dinv := by rw [hDinvH.eq, ← hDD]
      _ = (Dinv * D) * (D * Dinv) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDiD, hDDi, Matrix.one_mul]
  have hWt_eq : Wt = W * D := by
    calc Wt = Wt * (Dinv * D) := by rw [hDiD, Matrix.mul_one]
      _ = W * D := by simp [W, Matrix.mul_assoc]
  have hGW_pd : ((G * W)ᴴ * (G * W)).PosDef := by
    have hG_det : IsUnit G.det := Matrix.isUnit_det_of_left_inverse hGL
    have hGW_inj : Function.Injective (G * W).mulVec := by
      intro x y hxy
      have hWx : W *ᵥ x = W *ᵥ y := by
        have hGinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).mpr hG_det)
        exact hGinj (by simpa [Matrix.mulVec_mulVec] using hxy)
      have := congrArg (Wᴴ *ᵥ ·) hWx
      simpa [Matrix.mulVec_mulVec, hW_iso] using this
    exact posDef_conjTranspose_mul_self_of_injective hGW_inj
  have hVFUt : Vᴴ * (F * Ut) = G * Wt := by
    calc Vᴴ * (F * Ut) = (Vᴴ * F) * Ut := by simp [Matrix.mul_assoc]
      _ = G * Wt := by rw [hinvV]; simp [G, Wt, Matrix.mul_assoc]
  have hVFUt_pd : ((Vᴴ * (F * Ut))ᴴ * (Vᴴ * (F * Ut))).PosDef := by
    have hEq : (Vᴴ * (F * Ut))ᴴ * (Vᴴ * (F * Ut)) = Dᴴ * ((G * W)ᴴ * (G * W)) * D := by
      rw [hVFUt, hWt_eq]
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact hGW_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det D).mpr (Matrix.isUnit_det_of_left_inverse hDiD)))
  -- Key factorization from Subsection 6.6:
  -- `Vpᴴ * F * Ut * (Vᴴ * F * Ut)† = (Vpᴴ F Vp) * (Vpᴴ Ut (Vᴴ Ut)†) * (W (G W)†)`
  have hpinv_fac : pinvFullCol (Vᴴ * (F * Ut)) = pinvFullCol Wt * (W * pinvFullCol (G * W)) := by
    calc pinvFullCol (Vᴴ * (F * Ut))
        = pinvFullCol ((G * W) * D) := by rw [hVFUt, hWt_eq, ← Matrix.mul_assoc]
      _ = Dinv * pinvFullCol (G * W) := pinvFullCol_mul_invertible hGW_pd hDiD hDDi
      _ = (pinvFullCol Wt * Wt) * (Dinv * pinvFullCol (G * W)) := by
            rw [pinvFullCol_mul_self hVUt, Matrix.one_mul]
      _ = pinvFullCol Wt * ((Wt * Dinv) * pinvFullCol (G * W)) := by simp [Matrix.mul_assoc]
      _ = pinvFullCol Wt * (W * pinvFullCol (G * W)) := rfl
  have hmat_fac : Vpᴴ * (F * Ut) * pinvFullCol (Vᴴ * (F * Ut)) =
      (Vpᴴ * F * Vp) * (Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)) * (W * pinvFullCol (G * W)) := by
    have h1 : Vpᴴ * (F * Ut) = (Vpᴴ * F * Vp) * (Vpᴴ * Ut) := by
      calc Vpᴴ * (F * Ut) = (Vpᴴ * F) * Ut := by rw [Matrix.mul_assoc]
        _ = (Vpᴴ * F * Vp * Vpᴴ) * Ut := congrArg (· * Ut) hinvVp
        _ = (Vpᴴ * F * Vp) * (Vpᴴ * Ut) := by rw [Matrix.mul_assoc]
    rw [h1, hpinv_fac]
    simp only [Wt, Matrix.mul_assoc]
  -- Apply Lemma 2.1 to `Ut` and `F * Ut`
  have hlemU := lemma_2_1_tangent_singular_values hst hsr hV hVp hcomp hU hUeq hR1L hR1R hVUt
  have hlemUF := lemma_2_1_tangent_singular_values hst hsr hV hVp hcomp hUF hUFeq hR2L hR2R hVFUt_pd
  -- Bound `singVal (W * pinvFullCol (G * W)) k ≤ singVal Ginv k` via Cauchy interlacing
  have hWpinv_le : ∀ k : Fin s,
      singVal (W * pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (by simp [hst])⟩ ≤
        singVal Ginv ⟨k.1, lt_of_lt_of_le k.2 (le_min hst hst)⟩ := by
    intro k
    have hiso : singVal (W * pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (by simp [hst])⟩ =
        singVal (pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hst)⟩ :=
      singVal_isometry_mul_eq hst hW_iso (pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hst)⟩
    rw [hiso]
    have hpinv_sq : (singVal (pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hst)⟩) ^ 2 =
        ((singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩)⁻¹) ^ 2 := by
      obtain ⟨M, Minv, hMH, hMinvH, hMM, hMMi, hMiM⟩ := exists_posDef_sqrt_inv hGW_pd
      have hsq_eq : pinvFullCol (G * W) * (pinvFullCol (G * W))ᴴ = Minv * Minvᴴ := by
        rw [pinvFullCol_mul_conjTranspose hGW_pd, hMinvH.eq]
        have hprod : ((G * W)ᴴ * (G * W)) * (Minv * Minv) = 1 := by
          rw [← hMM]
          calc (M * M) * (Minv * Minv) = M * (M * Minv) * Minv := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hMMi, Matrix.mul_one, hMMi]
        calc ((G * W)ᴴ * (G * W))⁻¹
            = ((G * W)ᴴ * (G * W))⁻¹ * (((G * W)ᴴ * (G * W)) * (Minv * Minv)) := by rw [hprod, Matrix.mul_one]
          _ = (((G * W)ᴴ * (G * W))⁻¹ * ((G * W)ᴴ * (G * W))) * (Minv * Minv) := by simp [Matrix.mul_assoc]
          _ = Minv * Minv := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hGW_pd), Matrix.one_mul]
      have h1 : (singVal (pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hst)⟩) ^ 2 =
          (singVal Minv (k.cast (min_self s).symm)) ^ 2 := by
        rw [singVal_sq, eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose,
          singVal_sq, eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose]
        exact congrFun (eigenvalues₀_congr
          (Matrix.posSemidef_self_mul_conjTranspose (pinvFullCol (G * W))).1
          (Matrix.posSemidef_self_mul_conjTranspose Minv).1 hsq_eq) _
      have h2 : (singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩) ^ 2 =
          (singVal M ((Fin.rev k).cast (min_self s).symm)) ^ 2 := by
        rw [singVal_sq, singVal_sq]
        have hMsq : (G * W)ᴴ * (G * W) = Mᴴ * M := by rw [hMH.eq, hMM]
        exact congrFun (eigenvalues₀_congr
          (Matrix.posSemidef_conjTranspose_mul_self (G * W)).1
          (Matrix.posSemidef_conjTranspose_mul_self M).1 hMsq) _
      rw [h1, singVal_inv_rev hMiM hMMi k, inv_pow, inv_pow, ← h2]
    have hlower_interlace :
        (singVal G ⟨t - 1 - k.1, by have := k.2; omega⟩) ^ 2 ≤
          (singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩) ^ 2 := by
      rw [singVal_sq, singVal_sq]
      set hH := Matrix.posSemidef_conjTranspose_mul_self G
      let idxH : Fin (Fintype.card (Fin t)) := ⟨t - 1 - k.1, by have := k.2; simp; omega⟩
      let idxW : Fin (Fintype.card (Fin s)) := ⟨(Fin.rev k).1, by rw [Fintype.card_fin]; exact (Fin.rev k).2⟩
      obtain ⟨V, hVdim, hV⟩ := exists_topSubspace_eigenvalues₀ hH.1 idxH
      let f : EuclideanSpace ℂ (Fin s) →ₗ[ℂ] EuclideanSpace ℂ (Fin t) := (cmatCLM W).toLinearMap
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hnorm := isometry_norm hW_iso (x - y)
        change ‖f (x - y)‖ = ‖x - y‖ at hnorm
        rw [map_sub, hxy, sub_self, norm_zero] at hnorm
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
      let M : Submodule ℂ (EuclideanSpace ℂ (Fin s)) := V.comap f
      have hM_dim : (Fin.rev k).1 + 1 ≤ Module.finrank ℂ M := by
        have hmap_eq : M.map f = V ⊓ LinearMap.range f := by
          ext y
          simp only [M, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range]
          constructor
          · rintro ⟨x, hxV, rfl⟩; exact ⟨hxV, x, rfl⟩
          · rintro ⟨hyV, x, rfl⟩; exact ⟨x, hyV, rfl⟩
        have hdim_range : Module.finrank ℂ (LinearMap.range f) = s := by
          have h1 := finrank_map_of_injective hf_inj (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
          rw [Submodule.map_top, finrank_top, finrank_euclideanSpace_fin] at h1
          exact h1
        have hdim_sup : Module.finrank ℂ (V ⊔ LinearMap.range f : Submodule ℂ _) ≤ t := by
          calc Module.finrank ℂ (V ⊔ LinearMap.range f : Submodule ℂ _)
              ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin t)) := Submodule.finrank_le _
            _ = t := finrank_euclideanSpace_fin
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.range f)
        have hmap_dim : Module.finrank ℂ (M.map f) = Module.finrank ℂ M :=
          finrank_map_of_injective hf_inj M
        rw [hmap_eq] at hmap_dim
        have hrev_val : (Fin.rev k).1 = s - (k.1 + 1) := Fin.val_rev k
        have hidxH_val : idxH.1 = t - 1 - k.1 := rfl
        have hklt := k.2
        omega
      refine le_eigenvalues₀_of_subspace (Matrix.posSemidef_conjTranspose_mul_self (G * W)).1
        idxW (V := M) (by show idxW.1 + 1 ≤ _; exact hM_dim) fun x hxM => ?_
      have h1 := hV (f x) hxM
      have hfx_norm : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := isometry_norm_sq hW_iso x
      rw [hfx_norm] at h1
      have hquad : (star (f x).ofLp ⬝ᵥ ((Gᴴ * G) *ᵥ (f x).ofLp)).re =
          (star x.ofLp ⬝ᵥ (((G * W)ᴴ * (G * W)) *ᵥ x.ofLp)).re := by
        rw [← norm_sq_toLp_mulVec G (f x).ofLp, ← norm_sq_toLp_mulVec (G * W) x.ofLp]
        simp [f, Matrix.mulVec_mulVec]
      rwa [hquad] at h1
    have hG_pos : 0 < singVal G ⟨t - 1 - k.1, by have := k.2; omega⟩ := by
      have hG_pd : (Gᴴ * G).PosDef := posDef_conjTranspose_mul_self_of_injective
        (Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_left_inverse hGL)))
      have hsq_pos : 0 < (singVal G ⟨t - 1 - k.1, by have := k.2; omega⟩) ^ 2 := by
        rw [singVal_sq]; exact posDef_eigenvalues₀_pos hG_pd _
      nlinarith [singVal_nonneg G ⟨t - 1 - k.1, by have := k.2; omega⟩]
    have hlower : singVal G ⟨t - 1 - k.1, by have := k.2; omega⟩ ≤
        singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩ :=
      le_of_sq_le_sq hlower_interlace (singVal_nonneg _ _)
    have hinv_le : (singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩)⁻¹ ≤
        singVal Ginv ⟨k.1, lt_of_lt_of_le k.2 (le_min hst hst)⟩ := by
      have hGinv_rev := singVal_inv_rev hGL hGR ⟨k.1, lt_of_lt_of_le k.2 hst⟩
      have hrev_eq : ((Fin.rev (⟨k.1, lt_of_lt_of_le k.2 hst⟩ : Fin t)).cast (min_self t).symm) =
          (⟨t - 1 - k.1, by have := k.2; omega⟩ : Fin (min t t)) := by
        ext; simp [Fin.val_rev]; omega
      rw [hrev_eq] at hGinv_rev
      have hcast : (⟨k.1, lt_of_lt_of_le k.2 hst⟩ : Fin t).cast (min_self t).symm =
          (⟨k.1, lt_of_lt_of_le k.2 (le_min hst hst)⟩ : Fin (min t t)) := Fin.ext rfl
      rw [hcast] at hGinv_rev
      rw [hGinv_rev]
      exact inv_anti₀ hG_pos hlower
    have hpinv_eq : singVal (pinvFullCol (G * W)) ⟨k.1, lt_of_lt_of_le k.2 (le_min le_rfl hst)⟩ =
        (singVal (G * W) ⟨(Fin.rev k).1, lt_of_lt_of_le (Fin.rev k).2 (le_min hst le_rfl)⟩)⁻¹ :=
      (sq_eq_sq₀ (singVal_nonneg _ _) (inv_nonneg.mpr (singVal_nonneg _ _))).mp hpinv_sq
    rw [hpinv_eq]
    exact hinv_le
  -- Combine Lemma 2.2 with `hmat_fac`, `hlemU`, `hlemUF`, and `hWpinv_le`
  have hmaj := lemma_2_2_product hsr hsr hst hst
    (Vpᴴ * F * Vp) (Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)) (W * pinvFullCol (G * W)) c
  have hlhs : (fun k : Fin s =>
      (singValLead (le_min hsr hst)
        ((Vpᴴ * F * Vp) * (Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)) * (W * pinvFullCol (G * W))) k) ^ c) =
      (fun k : Fin s => (tanAngles hst V UF k) ^ c) := by
    ext k; rw [singValLead, ← hmat_fac, hlemUF k]
  rw [hlhs] at hmaj
  refine weakMajorizes_trans hmaj (weakMajorizes_of_le fun k => ?_)
  refine pow_le_pow_left₀ ?_ ?_ c
  · exact mul_nonneg (mul_nonneg (singValLead_nonneg _ _ k) (singValLead_nonneg _ _ k))
      (singValLead_nonneg _ _ k)
  · have h1 : singValLead (le_min hsr hst) (Vpᴴ * Ut * pinvFullCol (Vᴴ * Ut)) k = tanAngles hst V U k :=
      hlemU k
    have h2 : singValLead (le_min hst hst) (W * pinvFullCol (G * W)) k ≤
        singValLead (le_min hst hst) Ginv k := hWpinv_le k
    rw [h1]
    have hnn : 0 ≤ singValLead (le_min hsr hsr) (Vpᴴ * F * Vp) k * tanAngles hst V U k :=
      mul_nonneg (singValLead_nonneg _ _ k) (tanAngles_nonneg _ _ _ _)
    calc singValLead (le_min hsr hsr) (Vpᴴ * F * Vp) k * tanAngles hst V U k *
          singValLead (le_min hst hst) (W * pinvFullCol (G * W)) k
        ≤ singValLead (le_min hsr hsr) (Vpᴴ * F * Vp) k * tanAngles hst V U k *
          singValLead (le_min hst hst) Ginv k := mul_le_mul_of_nonneg_left h2 hnn
      _ = singValLead (le_min hst hst) Ginv k * singValLead (le_min hsr hsr) (Vpᴴ * F * Vp) k *
          tanAngles hst V U k := by ring

end Remark3_1

section HermitianRitzBounds

/-- Spectral decomposition of a Hermitian matrix `A = Q diag(λ) Qᴴ` with sorted real eigenvalues
`λ_0 ≥ λ_1 ≥ ... ≥ λ_{n-1}` and gap `λ_{p-1} > λ_p` (Subsection 2.1). -/
structure HermitianFilter (n p : ℕ) where
  hp0 : 0 < p
  hpn : p < n
  Q : Matrix (Fin n) (Fin n) ℂ
  hQL : Qᴴ * Q = 1
  hQR : Q * Qᴴ = 1
  lamR : Fin n → ℝ
  hlam_anti : Antitone lamR
  hgap : lamR ⟨p, hpn⟩ < lamR ⟨p - 1, by omega⟩
  f : ℂ → ℂ

namespace HermitianFilter

variable {n p : ℕ} (H : HermitianFilter n p)

/-- Forgetful map to `NormalFilter n p`. -/
def toNormal : NormalFilter n p where
  hpn := le_of_lt H.hpn
  Q := H.Q
  hQL := H.hQL
  hQR := H.hQR
  lam := fun j => (H.lamR j : ℂ)
  f := H.f

lemma A_isHermitian : H.toNormal.A.IsHermitian := by
  have hD : (Matrix.diagonal (fun j => (H.lamR j : ℂ))).IsHermitian := isHermitian_diagonal_real H.lamR
  have h1 := isHermitian_conjTranspose_mul_mul hD H.Qᴴ
  simpa [NormalFilter.A, toNormal, Matrix.conjTranspose_conjTranspose] using h1

/-- Smallest eigenvalue `λ_n = lamR ⟨n - 1, _⟩`. -/
def lamMin : ℝ := H.lamR ⟨n - 1, by have := H.hp0; have := H.hpn; omega⟩

lemma lamMin_le (j : Fin n) : H.lamMin ≤ H.lamR j :=
  H.hlam_anti (show j ≤ ⟨n - 1, by have := H.hp0; have := H.hpn; omega⟩ from Nat.le_pred_of_lt j.2)

lemma lamMin_lt_target (j : Fin p) : H.lamMin < H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ := by
  have h1 : H.lamMin ≤ H.lamR ⟨p, H.hpn⟩ := H.lamMin_le ⟨p, H.hpn⟩
  have h2 : H.lamR ⟨p - 1, by have := H.hp0; have := H.hpn; omega⟩ ≤ H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ :=
    H.hlam_anti (show (⟨j.1, lt_trans j.2 H.hpn⟩ : Fin n) ≤ ⟨p - 1, by have := H.hp0; have := H.hpn; omega⟩ by
      change j.1 ≤ p - 1; have := H.hp0; omega)
  linarith [H.hgap]

/-- Shifted PSD matrix `Ã = A - λ_min I = Q diag(λ - λ_min) Qᴴ` and its Hermitian square root `Ã^{1/2}`. -/
noncomputable def AtildeSqrt : Matrix (Fin n) (Fin n) ℂ :=
  H.Q * Matrix.diagonal (fun j => (Real.sqrt (H.lamR j - H.lamMin) : ℂ)) * H.Qᴴ

lemma AtildeSqrt_isHermitian : H.AtildeSqrt.IsHermitian := by
  have hD := isHermitian_diagonal_real (fun j => Real.sqrt (H.lamR j - H.lamMin))
  have h1 := isHermitian_conjTranspose_mul_mul hD H.Qᴴ
  simpa [AtildeSqrt, Matrix.conjTranspose_conjTranspose] using h1

lemma AtildeSqrt_sq : H.AtildeSqrt * H.AtildeSqrt =
    H.toNormal.A - (H.lamMin : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  calc H.AtildeSqrt * H.AtildeSqrt
      = H.Q * Matrix.diagonal (fun j => (Real.sqrt (H.lamR j - H.lamMin) : ℂ)) *
          ((H.Qᴴ * H.Q) * Matrix.diagonal (fun j => (Real.sqrt (H.lamR j - H.lamMin) : ℂ))) * H.Qᴴ := by
            simp [AtildeSqrt, Matrix.mul_assoc]
    _ = H.Q * (Matrix.diagonal (fun j => (Real.sqrt (H.lamR j - H.lamMin) : ℂ)) *
          Matrix.diagonal (fun j => (Real.sqrt (H.lamR j - H.lamMin) : ℂ))) * H.Qᴴ := by
            rw [H.hQL, Matrix.one_mul]; simp [Matrix.mul_assoc]
    _ = H.Q * Matrix.diagonal (fun j => ((H.lamR j - H.lamMin : ℝ) : ℂ)) * H.Qᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext j
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (H.lamMin_le j))]
    _ = H.Q * (Matrix.diagonal (fun j => (H.lamR j : ℂ)) - (H.lamMin : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * H.Qᴴ := by
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
    _ = H.toNormal.A - (H.lamMin : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          congr 1
          calc H.Q * ((H.lamMin : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * H.Qᴴ
              = (H.lamMin : ℂ) • (H.Q * H.Qᴴ) := by simp
            _ = (H.lamMin : ℂ) • 1 := by rw [H.hQR]

/-- Ritz values `η_0 ≥ ... ≥ η_{k-1}` of `A` in an orthonormal subspace `V ∈ ℂ^{n × k}`. -/
noncomputable def ritzVals {k : ℕ} (V : Matrix (Fin n) (Fin k) ℂ) : Fin k → ℝ :=
  fun j => (isHermitian_conjTranspose_mul_mul H.A_isHermitian V).eigenvalues₀
    (j.cast (Fintype.card_fin k).symm)

lemma ritzVals_antitone {k : ℕ} (V : Matrix (Fin n) (Fin k) ℂ) : Antitone (H.ritzVals V) :=
  fun _ _ hij => (isHermitian_conjTranspose_mul_mul H.A_isHermitian V).eigenvalues₀_antitone hij

lemma ritzVals_le_lamR {k : ℕ} {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) (hkn : k ≤ n)
    (j : Fin k) : H.ritzVals V j ≤ H.lamR ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := by
  have hci := eigenvalues₀_conjTranspose_mul_le H.A_isHermitian hV hkn j
  have hA_ev : H.A_isHermitian.eigenvalues₀ ⟨j.1, lt_of_lt_of_le j.2 (by simpa using hkn)⟩ =
      H.lamR ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := by
    have hU := eigenvalues₀_unitary_conj H.A_isHermitian H.hQL H.hQR
    have hEq : H.Qᴴ * H.toNormal.A * H.Q = Matrix.diagonal (fun q => (H.lamR q : ℂ)) := by
      calc H.Qᴴ * (H.Q * Matrix.diagonal (fun q => (H.lamR q : ℂ)) * H.Qᴴ) * H.Q
          = (H.Qᴴ * H.Q) * Matrix.diagonal (fun q => (H.lamR q : ℂ)) * (H.Qᴴ * H.Q) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (H.lamR q : ℂ)) := by rw [H.hQL, Matrix.one_mul, Matrix.mul_one]
    have h1 := congrFun hU ⟨j.1, lt_of_lt_of_le j.2 (by simpa using hkn)⟩
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian H.Q)
      (isHermitian_diagonal_real H.lamR) hEq) ⟨j.1, lt_of_lt_of_le j.2 (by simpa using hkn)⟩
    have hd := congrFun (eigenvalues₀_diagonal_real H.lamR) ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
    rw [sortDesc_eq_self_of_antitone H.hlam_anti] at hd
    exact h1.symm.trans (hcg.trans hd)
  exact hci.trans_eq hA_ev

/-- Eigenvalues of `(Ã^{1/2} V)ᴴ (Ã^{1/2} V) = Vᴴ (A - λ_min I) V` equal `ritzVals V - λ_min`. -/
lemma singVal_AtildeSqrt_mul_sq {k : ℕ} {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) (hkn : k ≤ n)
    (j : Fin k) :
    (singVal (H.AtildeSqrt * V) ⟨j.1, lt_of_lt_of_le j.2 (le_min hkn le_rfl)⟩) ^ 2 =
      H.ritzVals V j - H.lamMin := by
  rw [singVal_sq]
  have hEq : (H.AtildeSqrt * V)ᴴ * (H.AtildeSqrt * V) =
      Vᴴ * H.toNormal.A * V - (H.lamMin : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    calc (H.AtildeSqrt * V)ᴴ * (H.AtildeSqrt * V)
        = Vᴴ * (H.AtildeSqrtᴴ * H.AtildeSqrt) * V := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * (H.AtildeSqrt * H.AtildeSqrt) * V := by rw [H.AtildeSqrt_isHermitian.eq]
      _ = Vᴴ * (H.toNormal.A - (H.lamMin : ℂ) • 1) * V := by rw [H.AtildeSqrt_sq]
      _ = Vᴴ * H.toNormal.A * V - (H.lamMin : ℂ) • (Vᴴ * V) := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Vᴴ * H.toNormal.A * V - (H.lamMin : ℂ) • 1 := by rw [hV]
  -- Shift eigenvalues by `-λ_min` via spectral diagonalization of `Vᴴ A V`
  set hVAV := isHermitian_conjTranspose_mul_mul H.A_isHermitian V
  let U : Matrix (Fin k) (Fin k) ℂ := (hVAV.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  have hUL : Uᴴ * U = 1 := Unitary.coe_star_mul_self hVAV.eigenvectorUnitary
  have hUR : U * Uᴴ = 1 := Unitary.coe_mul_star_self hVAV.eigenvectorUnitary
  have hdiag : Uᴴ * ((H.AtildeSqrt * V)ᴴ * (H.AtildeSqrt * V)) * U =
      Matrix.diagonal (fun q : Fin k => ((hVAV.eigenvalues q - H.lamMin : ℝ) : ℂ)) := by
    rw [hEq]
    have hspec : Vᴴ * H.toNormal.A * V = U * Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) * Uᴴ := by
      have h := hVAV.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      simpa [U, Function.comp_def] using h
    have hstep1 : Uᴴ * (Vᴴ * H.toNormal.A * V) * U = Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) := by
      calc Uᴴ * (Vᴴ * H.toNormal.A * V) * U
          = Uᴴ * (U * Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) * Uᴴ) * U := by
              congr 1; congr 1
        _ = (Uᴴ * U) * Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) * (Uᴴ * U) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) := by
              rw [hUL, Matrix.one_mul, Matrix.mul_one]
    calc Uᴴ * (Vᴴ * H.toNormal.A * V - (H.lamMin : ℂ) • 1) * U
        = Uᴴ * (Vᴴ * H.toNormal.A * V) * U - (H.lamMin : ℂ) • (Uᴴ * U) := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.diagonal (fun q => (hVAV.eigenvalues q : ℂ)) - (H.lamMin : ℂ) • 1 := by
            rw [hstep1, hUL]
      _ = Matrix.diagonal (fun q : Fin k => ((hVAV.eigenvalues q - H.lamMin : ℝ) : ℂ)) := by
            ext a b
            by_cases hab : a = b
            · subst hab; simp
            · simp [hab]
  have hev_u := eigenvalues₀_unitary_conj (Matrix.posSemidef_conjTranspose_mul_self (H.AtildeSqrt * V)).1 hUL hUR
  have hev_d := eigenvalues₀_diagonal_real (fun q : Fin k => hVAV.eigenvalues q - H.lamMin)
  have h1 := congrFun hev_u (j.cast (Fintype.card_fin k).symm)
  have h2 := congrFun hev_d j
  have hcg := congrFun (eigenvalues₀_congr
    (isHermitian_conjTranspose_mul_mul (Matrix.posSemidef_conjTranspose_mul_self (H.AtildeSqrt * V)).1 U)
    (isHermitian_diagonal_real (fun q : Fin k => hVAV.eigenvalues q - H.lamMin)) hdiag)
    (j.cast (Fintype.card_fin k).symm)
  have h3 := h1.symm.trans (hcg.trans h2)
  -- `sortDesc (hVAV.eigenvalues q - lamMin) j = hVAV.eigenvalues₀ j - lamMin`
  let e : Fin k ≃ Fin k :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm.trans
      (finCongr (Fintype.card_fin k))
  have hcomp : (fun q : Fin k => hVAV.eigenvalues q - H.lamMin) =
      (fun q : Fin k => hVAV.eigenvalues₀ (q.cast (Fintype.card_fin k).symm) - H.lamMin) ∘ e := by
    ext q; simp [Matrix.IsHermitian.eigenvalues, e]
  have hanti : Antitone (fun q : Fin k => hVAV.eigenvalues₀ (q.cast (Fintype.card_fin k).symm) - H.lamMin) :=
    fun _ _ hij => sub_le_sub_right (hVAV.eigenvalues₀_antitone hij) _
  rw [hcomp, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hanti] at h3
  exact h3

end HermitianFilter

/-- **Lemma 3.7** (`lm:blmervimajor1`, eq. (3.11) of Zhou–Argentati–Knyazev–Neymeyr 2023):
For any `0 < i ≤ p < n`, orthonormal `U'_i ∈ ℂ^{n×i}` of `𝒴'_i ⊆ 𝒴'` (with orthonormal `V' ∈ ℂ^{n×p}`
of `𝒴'`, `U'_i = V' * E`, `Eᴴ E = 1`), and invertible `X_iᴴ U'_i` (`IsUnit ((X_iᴴ U'_i).det)`):
1. Every Ritz value `η'_j` (`j < i`) of `A` in `𝒴'` satisfies `λ_min < η'_j`.
2. `[(λ_0 - η'_0)/(η'_0 - λ_min), ..., (λ_{i-1} - η'_{i-1})/(η'_{i-1} - λ_min)] ≺_w tan²Θ(𝒳_i, 𝒴'_i)`. -/
theorem lemma_3_7_ritz_tangent_majorization {n p i : ℕ} (H : HermitianFilter n p)
    (hip : i ≤ p)
    {U'i : Matrix (Fin n) (Fin i) ℂ} (hU'i : U'iᴴ * U'i = 1)
    {V' : Matrix (Fin n) (Fin p) ℂ} (_hV' : V'ᴴ * V' = 1)
    {E : Matrix (Fin p) (Fin i) ℂ} (hE : Eᴴ * E = 1) (hfac : U'i = V' * E)
    (hXU_inv : IsUnit ((H.toNormal.Xsub (Fin.castLE hip))ᴴ * U'i).det) :
    let τ : Fin i → Fin p := Fin.castLE hip
    (∀ j : Fin i, H.lamMin < H.ritzVals V' (τ j)) ∧
    (fun j : Fin i =>
      (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
        (H.ritzVals V' (τ j) - H.lamMin)) ≺_w
      (fun j : Fin i => (tanAngles le_rfl (H.toNormal.Xsub τ) U'i j) ^ 2) := by
  let τ : Fin i → Fin p := Fin.castLE hip
  have hτ : Function.Injective τ := Fin.castLE_injective hip
  have hin : i ≤ n := le_trans hip (le_of_lt H.hpn)
  let Xi : Matrix (Fin n) (Fin i) ℂ := H.toNormal.Xsub τ
  have hXi : Xiᴴ * Xi = 1 := H.toNormal.Xsub_conjTranspose_mul_self hτ
  -- Step 1: Matrix factorization `DtildeSqrt = Xiᴴ * (AtildeSqrt * U'i) * (Xiᴴ * U'i)⁻¹`
  let DtildeSqrt : Matrix (Fin i) (Fin i) ℂ :=
    Matrix.diagonal fun j => (Real.sqrt (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) : ℂ)
  have hXiAtilde : Xiᴴ * H.AtildeSqrt = DtildeSqrt * Xiᴴ := by
    ext j c
    have hQA : H.Qᴴ * H.AtildeSqrt =
        Matrix.diagonal (fun q => (Real.sqrt (H.lamR q - H.lamMin) : ℂ)) * H.Qᴴ := by
      calc H.Qᴴ * H.AtildeSqrt
          = (H.Qᴴ * H.Q) * Matrix.diagonal (fun q => (Real.sqrt (H.lamR q - H.lamMin) : ℂ)) * H.Qᴴ := by
              simp [HermitianFilter.AtildeSqrt, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (Real.sqrt (H.lamR q - H.lamMin) : ℂ)) * H.Qᴴ := by
              rw [H.hQL, Matrix.one_mul]
    have hrow := congrFun (congrFun hQA ⟨j.1, lt_of_lt_of_le j.2 hin⟩) c
    rw [Matrix.diagonal_mul] at hrow ⊢
    have hXi_col : ∀ r, Xiᴴ j r = H.Qᴴ ⟨j.1, lt_of_lt_of_le j.2 hin⟩ r := by
      intro r
      simp [Xi, NormalFilter.Xsub, NormalFilter.X, HermitianFilter.toNormal,
        Matrix.conjTranspose_apply, mul_colSelect_apply, τ]
    rw [Matrix.mul_apply] at hrow ⊢
    simp only [hXi_col]
    exact hrow
  have hfac_D : DtildeSqrt = Xiᴴ * (H.AtildeSqrt * U'i) * (Xiᴴ * U'i)⁻¹ := by
    symm
    calc Xiᴴ * (H.AtildeSqrt * U'i) * (Xiᴴ * U'i)⁻¹
        = (Xiᴴ * H.AtildeSqrt) * U'i * (Xiᴴ * U'i)⁻¹ := by simp [Matrix.mul_assoc]
      _ = DtildeSqrt * ((Xiᴴ * U'i) * (Xiᴴ * U'i)⁻¹) := by rw [hXiAtilde]; simp [Matrix.mul_assoc]
      _ = DtildeSqrt := by rw [Matrix.mul_nonsing_inv _ hXU_inv, Matrix.mul_one]
  -- Step 2: Show `S_i(AtildeSqrt * U'i) > 0` (hence `λ_min < η̃_j ≤ η'_j`)
  have hD_pos : ∀ j : Fin i, 0 < Real.sqrt (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) := fun j =>
    Real.sqrt_pos.mpr (sub_pos.mpr (H.lamMin_lt_target (τ j)))
  have hD_sing : ∀ j : Fin i, singValLead (le_min le_rfl le_rfl) DtildeSqrt j =
      Real.sqrt (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) := by
    intro j
    have hd := congrFun (singVal_diagonal (fun q : Fin i =>
      (Real.sqrt (H.lamR ⟨q.1, lt_of_lt_of_le q.2 hin⟩ - H.lamMin) : ℂ))) j
    have hnorm : (fun q : Fin i => ‖(Real.sqrt (H.lamR ⟨q.1, lt_of_lt_of_le q.2 hin⟩ - H.lamMin) : ℂ)‖) =
        (fun q : Fin i => Real.sqrt (H.lamR ⟨q.1, lt_of_lt_of_le q.2 hin⟩ - H.lamMin)) := by
      ext q; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hD_pos q)]
    have hanti : Antitone (fun q : Fin i => Real.sqrt (H.lamR ⟨q.1, lt_of_lt_of_le q.2 hin⟩ - H.lamMin)) :=
      fun _ _ h => Real.sqrt_le_sqrt (sub_le_sub_right (H.hlam_anti h) _)
    rw [hnorm, sortDesc_eq_self_of_antitone hanti] at hd
    exact hd
  -- `AtildeSqrt * U'i` has strictly positive singular values because `Xiᴴ * (AtildeSqrt * U'i) = DtildeSqrt * (Xiᴴ * U'i)` is invertible!
  have hB2_pos : ∀ j : Fin i, 0 < singValLead (le_min hin le_rfl) (H.AtildeSqrt * U'i) j := by
    intro j
    have hD_det : IsUnit DtildeSqrt.det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun q _ => Complex.ofReal_ne_zero.mpr (hD_pos q).ne'
    have hprod_det : IsUnit (Xiᴴ * (H.AtildeSqrt * U'i)).det := by
      have hEq : Xiᴴ * (H.AtildeSqrt * U'i) = DtildeSqrt * (Xiᴴ * U'i) := by
        rw [← Matrix.mul_assoc, hXiAtilde, Matrix.mul_assoc]
      rw [hEq, Matrix.det_mul]
      exact hD_det.mul hXU_inv
    have hB2_inj : Function.Injective (H.AtildeSqrt * U'i).mulVec := by
      intro x y hxy
      have h1 : (Xiᴴ * (H.AtildeSqrt * U'i)) *ᵥ x = (Xiᴴ * (H.AtildeSqrt * U'i)) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec x Xiᴴ, ← Matrix.mulVec_mulVec y Xiᴴ, hxy]
      exact (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hprod_det)) h1
    have hB2_pd : ((H.AtildeSqrt * U'i)ᴴ * (H.AtildeSqrt * U'i)).PosDef :=
      posDef_conjTranspose_mul_self_of_injective hB2_inj
    have hsq_pos : 0 < (singValLead (le_min hin le_rfl) (H.AtildeSqrt * U'i) j) ^ 2 := by
      rw [singValLead, singVal_sq]; exact posDef_eigenvalues₀_pos hB2_pd _
    nlinarith [singValLead_nonneg (le_min hin le_rfl) (H.AtildeSqrt * U'i) j]
  -- Cauchy interlacing: `η̃_j ≤ η'_j`
  have hritz_le : ∀ j : Fin i, H.ritzVals U'i j ≤ H.ritzVals V' (τ j) := by
    intro j
    have hEq : U'iᴴ * H.toNormal.A * U'i = Eᴴ * (V'ᴴ * H.toNormal.A * V') * E := by
      rw [hfac]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hci := eigenvalues₀_conjTranspose_mul_le
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian V') hE hip j
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian U'i)
      (isHermitian_conjTranspose_mul_mul (isHermitian_conjTranspose_mul_mul H.A_isHermitian V') E) hEq)
      (j.cast (Fintype.card_fin i).symm)
    exact hcg.le.trans hci
  have hηt_pos : ∀ j : Fin i, 0 < H.ritzVals U'i j - H.lamMin := by
    intro j
    rw [← H.singVal_AtildeSqrt_mul_sq hU'i hin j]
    exact sq_pos_of_pos (hB2_pos j)
  have hη'_gt : ∀ j : Fin i, H.lamMin < H.ritzVals V' (τ j) := fun j => by
    linarith [hηt_pos j, hritz_le j]
  refine ⟨hη'_gt, ?_⟩
  -- Step 3: Apply Lemma 2.2 (Part 2 — Quotient Majorization) with `c = 2`!
  have hquot := lemma_2_2_quotient le_rfl hin le_rfl le_rfl Xiᴴ (H.AtildeSqrt * U'i) (Xiᴴ * U'i)⁻¹ hB2_pos 2
  -- Identify each of the 4 singular-value factors:
  have hS_XiH : ∀ j : Fin i, singValLead (le_min le_rfl hin) Xiᴴ j = 1 := by
    intro j
    have hsq : (singValLead (le_min le_rfl hin) Xiᴴ j) ^ 2 = 1 ^ 2 := by
      rw [singValLead, singVal_sq, eigenvalues₀_conjTranspose_mul_eq_mul_conjTranspose, one_pow]
      have hEq : Xiᴴ * (Xiᴴ)ᴴ = Matrix.diagonal (fun _ : Fin i => ((1 : ℝ) : ℂ)) := by
        rw [Matrix.conjTranspose_conjTranspose, hXi]
        ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      have hcg := congrFun (eigenvalues₀_congr
        (Matrix.posSemidef_self_mul_conjTranspose Xiᴴ).1
        (isHermitian_diagonal_real (fun _ : Fin i => (1 : ℝ))) hEq)
        (j.cast (Fintype.card_fin i).symm)
      have hd := congrFun (eigenvalues₀_diagonal_real (fun _ : Fin i => (1 : ℝ))) j
      rw [sortDesc_eq_self_of_antitone (fun _ _ _ => le_rfl)] at hd
      exact hcg.trans hd
    exact (sq_eq_sq₀ (singValLead_nonneg _ _ j) zero_le_one).mp hsq
  have hXU_pd : ((Xiᴴ * U'i)ᴴ * (Xiᴴ * U'i)).PosDef :=
    posDef_conjTranspose_mul_self_of_injective
      (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hXU_inv))
  have hcos_pos := cosAngles_pos_of_posDef le_rfl hXU_pd
  have hS_inv_sq : ∀ j : Fin i, (singValLead (le_min le_rfl le_rfl) (Xiᴴ * U'i)⁻¹ j) ^ 2 =
      1 + (tanAngles le_rfl Xi U'i j) ^ 2 := by
    intro j
    have hidx : (⟨j.1, lt_of_lt_of_le j.2 (le_min le_rfl le_rfl)⟩ : Fin (min i i)) =
        j.cast (min_self i).symm := Fin.ext rfl
    rw [singValLead, hidx,
      singVal_inv_rev (Matrix.nonsing_inv_mul _ hXU_inv) (Matrix.mul_nonsing_inv _ hXU_inv) j]
    exact (one_add_tanAngles_sq le_rfl hXi hU'i hcos_pos j).symm
  have hlhs_eq : (fun j : Fin i =>
      (singValLead (le_min le_rfl le_rfl) (Xiᴴ * (H.AtildeSqrt * U'i) * (Xiᴴ * U'i)⁻¹) j /
        singValLead (le_min hin le_rfl) (H.AtildeSqrt * U'i) j) ^ 2) =
      (fun j : Fin i =>
        (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) / (H.ritzVals U'i j - H.lamMin)) := by
    ext j
    have hnn : 0 ≤ H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin :=
      le_of_lt (sub_pos.mpr (H.lamMin_lt_target (τ j)))
    rw [← hfac_D, div_pow, hD_sing j, Real.sq_sqrt hnn,
      singValLead, H.singVal_AtildeSqrt_mul_sq hU'i hin j]
  have hrhs_eq : (fun j : Fin i =>
      (singValLead (le_min le_rfl hin) Xiᴴ j * singValLead (le_min le_rfl le_rfl) (Xiᴴ * U'i)⁻¹ j) ^ 2) =
      (fun j : Fin i => 1 + (tanAngles le_rfl Xi U'i j) ^ 2) := by
    ext j
    rw [hS_XiH j, one_mul, hS_inv_sq j]
  rw [hlhs_eq, hrhs_eq] at hquot
  -- Subtract `1` and pass from `η̃_j` to `η'_j`!
  have hsub := weakMajorizes_sub_const 1 hquot
  have hstep1 : (fun j : Fin i =>
      (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
        (H.ritzVals V' (τ j) - H.lamMin)) ≺_w
      (fun j : Fin i =>
        (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) / (H.ritzVals U'i j - H.lamMin) - 1) := by
    refine weakMajorizes_of_le fun j => ?_
    have hnum_nn : 0 ≤ H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin :=
      le_of_lt (sub_pos.mpr (H.lamMin_lt_target (τ j)))
    have hden1 : 0 < H.ritzVals U'i j - H.lamMin := hηt_pos j
    have hden2 : 0 < H.ritzVals V' (τ j) - H.lamMin := sub_pos.mpr (hη'_gt j)
    have hsub_id : (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
        (H.ritzVals V' (τ j) - H.lamMin) =
        (H.lamR ⟨j.1, lt_of_lt_of_le j.2 hin⟩ - H.lamMin) / (H.ritzVals V' (τ j) - H.lamMin) - 1 := by
      field_simp; ring
    rw [hsub_id]
    exact sub_le_sub_right (div_le_div_of_nonneg_left hnum_nn hden1 (sub_le_sub_right (hritz_le j) _)) 1
  have hrhs_simp : (fun j : Fin i => 1 + (tanAngles le_rfl Xi U'i j) ^ 2 - 1) =
      (fun j : Fin i => (tanAngles le_rfl Xi U'i j) ^ 2) := by
    ext j; ring
  rw [hrhs_simp] at hsub
  exact weakMajorizes_trans hstep1 hsub

/-- **Lemma 3.4** (`lm:blmervi1`, eq. (3.5) of Zhou–Argentati–Knyazev–Neymeyr 2023):
Single-Ritz-value inequality `(λ_{i-1} - η'_{i-1}) / (η'_{i-1} - λ_min) ≤ tan² ∠(𝒳_i, 𝒴'_i)`
(and in fact for every `j < i`, `(λ_j - η'_j) / (η'_j - λ_min) ≤ tan² ∠(𝒳_i, 𝒴'_i)`). -/
theorem lemma_3_4_single_ritz {n p i : ℕ} (H : HermitianFilter n p)
    (hi0 : 0 < i) (hip : i ≤ p)
    {U'i : Matrix (Fin n) (Fin i) ℂ} (hU'i : U'iᴴ * U'i = 1)
    {V' : Matrix (Fin n) (Fin p) ℂ} (hV' : V'ᴴ * V' = 1)
    {E : Matrix (Fin p) (Fin i) ℂ} (hE : Eᴴ * E = 1) (hfac : U'i = V' * E)
    (hXU_inv : IsUnit ((H.toNormal.Xsub (Fin.castLE hip))ᴴ * U'i).det)
    (j : Fin i) :
    (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (Fin.castLE hip j)) /
      (H.ritzVals V' (Fin.castLE hip j) - H.lamMin) ≤
    (tanAngles le_rfl (H.toNormal.Xsub (Fin.castLE hip)) U'i ⟨0, hi0⟩) ^ 2 := by
  let τ : Fin i → Fin p := Fin.castLE hip
  obtain ⟨_, hmaj⟩ := lemma_3_7_ritz_tangent_majorization H hip hU'i hV' hE hfac hXU_inv
  have h0 := hmaj ⟨0, hi0⟩
  have hIic0 : Finset.Iic (⟨0, hi0⟩ : Fin i) = {⟨0, hi0⟩} := by ext x; simp [Fin.ext_iff, Fin.le_def]
  rw [hIic0, Finset.sum_singleton, Finset.sum_singleton] at h0
  have hXU_pd : (((H.toNormal.Xsub τ)ᴴ * U'i)ᴴ * ((H.toNormal.Xsub τ)ᴴ * U'i)).PosDef :=
    posDef_conjTranspose_mul_self_of_injective
      (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hXU_inv))
  have hantiR : Antitone (fun q : Fin i => (tanAngles le_rfl (H.toNormal.Xsub τ) U'i q) ^ 2) :=
    fun _ _ hij => pow_le_pow_left₀ (tanAngles_nonneg _ _ _ _)
      (tanAngles_antitone le_rfl (cosAngles_pos_of_posDef le_rfl hXU_pd) hij) 2
  rw [sortDesc_eq_self_of_antitone hantiR] at h0
  have hle_max : (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
      (H.ritzVals V' (τ j) - H.lamMin) ≤
      sortDesc (fun q : Fin i =>
        (H.lamR ⟨q.1, lt_trans (lt_of_lt_of_le q.2 hip) H.hpn⟩ - H.ritzVals V' (τ q)) /
          (H.ritzVals V' (τ q) - H.lamMin)) ⟨0, hi0⟩ := by
    have hsub := sum_subset_le_sum_sortDesc (fun q : Fin i =>
        (H.lamR ⟨q.1, lt_trans (lt_of_lt_of_le q.2 hip) H.hpn⟩ - H.ritzVals V' (τ q)) /
          (H.ritzVals V' (τ q) - H.lamMin)) {j} ⟨0, hi0⟩ (by simp)
    simpa [hIic0] using hsub
  exact hle_max.trans h0

/-- **Theorem 3.8** (`thm:blmervimajor` of Zhou–Argentati–Knyazev–Neymeyr 2023):
Cluster-robust Ritz-value majorization bound (both with auxiliary subspace `𝒴_i` and eliminating
`𝒴_i` in favor of `tan²Θ_i(𝒳, 𝒴)`):
`[(λ_0 - η'_0)/(η'_0 - λ_min), ..., (λ_{i-1} - η'_{i-1})/(η'_{i-1} - λ_min)]`
`≺_w Φ_i² · Φ̂_i² · tan²Θ(𝒳_i, 𝒴_i) ≤ Φ_i² · Φ̂_i² · tan²Θ_i(𝒳, 𝒴)`. -/
theorem theorem_3_8_ritz_majorization {n p i : ℕ} (H : HermitianFilter n p)
    (hip : i ≤ p) (hpnp : p ≤ n - p)
    {Y Yorth : Matrix (Fin n) (Fin p) ℂ} (hbiorth : H.toNormal.Xᴴ * Y = 1)
    (hYorth : Yorthᴴ * Yorth = 1)
    {G0 G0i : Matrix (Fin p) (Fin p) ℂ} (hY0 : Yorth = Y * G0)
    (hG0L : G0i * G0 = 1) (hG0R : G0 * G0i = 1)
    (hf_nz : ∀ q : Fin p, H.toNormal.fTarget q ≠ 0)
    {Ui : Matrix (Fin n) (Fin i) ℂ} (hUi : Uiᴴ * Ui = 1)
    {G1 G1i : Matrix (Fin i) (Fin i) ℂ} (hU1 : Ui = (Y * colSelect (Fin.castLE hip)) * G1)
    (hG1L : G1i * G1 = 1) (hG1R : G1 * G1i = 1)
    {V' : Matrix (Fin n) (Fin p) ℂ} (hV' : V'ᴴ * V' = 1)
    {Gp Gpi : Matrix (Fin p) (Fin p) ℂ} (hV'eq : V' = (H.toNormal.F * Y) * Gp)
    (_hGpL : Gpi * Gp = 1) (hGpR : Gp * Gpi = 1) :
    let τ : Fin i → Fin p := Fin.castLE hip
    have hinp : i ≤ n - p := le_trans hip hpnp
    (∀ j : Fin i, H.lamMin < H.ritzVals V' (τ j)) ∧
    ((fun j : Fin i =>
      (H.lamR ⟨j.1, lt_trans (lt_of_lt_of_le j.2 hip) H.hpn⟩ - H.ritzVals V' (τ j)) /
        (H.ritzVals V' (τ j) - H.lamMin)) ≺_w
      (fun k : Fin i =>
        (sortDesc (fun j : Fin i => ‖H.toNormal.fTarget (τ j)‖⁻¹) k *
         sortDesc (fun j : Fin (n - p) => ‖H.toNormal.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 hinp⟩ *
         tanAngles le_rfl (H.toNormal.Xsub τ) Ui k) ^ 2)) ∧
    (∀ k : Fin i,
      (sortDesc (fun j : Fin i => ‖H.toNormal.fTarget (τ j)‖⁻¹) k *
       sortDesc (fun j : Fin (n - p) => ‖H.toNormal.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 hinp⟩ *
       tanAngles le_rfl (H.toNormal.Xsub τ) Ui k) ^ 2 ≤
      (sortDesc (fun j : Fin i => ‖H.toNormal.fTarget (τ j)‖⁻¹) k *
       sortDesc (fun j : Fin (n - p) => ‖H.toNormal.fTail j‖) ⟨k.1, lt_of_lt_of_le k.2 hinp⟩ *
       tanAngles le_rfl H.toNormal.X Yorth (τ k)) ^ 2) := by
  let τ : Fin i → Fin p := Fin.castLE hip
  have hτ : Function.Injective τ := Fin.castLE_injective hip
  have hinp : i ≤ n - p := le_trans hip hpnp
  obtain ⟨_, hY'i_pd, _⟩ :=
    multi_angle_majorization_pow H.toNormal hτ hinp hbiorth (fun j => hf_nz (τ j)) 2
  obtain ⟨U'i, R, Rinv, hU'i, hRRi, hRiR, hU'eq, _⟩ :=
    exists_orthonormal_basis_of_posDef_gram hY'i_pd
  -- Factor `U'i = V' * E` with isometric `E = Gpi * colSelect τ * Rinv`
  let E : Matrix (Fin p) (Fin i) ℂ := Gpi * colSelect τ * Rinv
  have hfac : U'i = V' * E := by
    calc U'i = H.toNormal.F * (Y * colSelect τ) * Rinv := hU'eq
      _ = (H.toNormal.F * Y) * (Gp * Gpi) * (colSelect τ * Rinv) := by
            rw [hGpR, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = ((H.toNormal.F * Y) * Gp) * (Gpi * colSelect τ * Rinv) := by simp [Matrix.mul_assoc]
      _ = V' * E := by rw [← hV'eq]
  have hE : Eᴴ * E = 1 := by
    calc Eᴴ * E = Eᴴ * (V'ᴴ * V') * E := by rw [hV', Matrix.mul_one]
      _ = (V' * E)ᴴ * (V' * E) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U'iᴴ * U'i := by rw [← hfac]
      _ = 1 := hU'i
  -- `X_iᴴ U'i = diag(fTarget ∘ τ) * Rinv` is invertible
  have hXU_inv : IsUnit ((H.toNormal.Xsub τ)ᴴ * U'i).det := by
    have hXYi : (H.toNormal.Xsub τ)ᴴ * (Y * colSelect τ) = 1 := by
      calc (H.toNormal.Xsub τ)ᴴ * (Y * colSelect τ)
          = (colSelect τ)ᴴ * (H.toNormal.Xᴴ * Y) * colSelect τ := by
              simp [NormalFilter.Xsub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hbiorth, Matrix.mul_one, colSelect_conjTranspose_mul_self hτ]
    have hEq : (H.toNormal.Xsub τ)ᴴ * U'i = Matrix.diagonal (H.toNormal.fTarget ∘ τ) * Rinv := by
      rw [hU'eq]
      calc (H.toNormal.Xsub τ)ᴴ * (H.toNormal.F * (Y * colSelect τ) * Rinv)
          = ((H.toNormal.Xsub τ)ᴴ * H.toNormal.F) * (Y * colSelect τ) * Rinv := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (H.toNormal.fTarget ∘ τ) * ((H.toNormal.Xsub τ)ᴴ * (Y * colSelect τ)) * Rinv := by
              rw [H.toNormal.Xsub_conjTranspose_mul_F]; simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (H.toNormal.fTarget ∘ τ) * Rinv := by rw [hXYi, Matrix.mul_one]
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal]
    have hD_unit : IsUnit (∏ j : Fin i, H.toNormal.fTarget (τ j)) :=
      isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hf_nz (τ j))
    exact hD_unit.mul (Matrix.isUnit_det_of_left_inverse hRRi)
  obtain ⟨hη'_gt, hlem37⟩ := lemma_3_7_ritz_tangent_majorization H hip hU'i hV' hE hfac hXU_inv
  have hlem36 := lemma_3_6_squared_majorization H.toNormal hip hinp hbiorth
    (fun j => hf_nz (τ j)) hUi hU1 hG1L hG1R hU'i hU'eq hRRi hRiR
  have hsub_le := tanAngles_sub_le_lead H.toNormal hτ hpnp hbiorth hYorth hY0 hG0L hG0R
    hUi hU1 hG1L hG1R
  refine ⟨hη'_gt, weakMajorizes_trans hlem37 hlem36, fun k => ?_⟩
  refine pow_le_pow_left₀ ?_ ?_ 2
  · exact mul_nonneg
      (mul_nonneg (sortDesc_nonneg (fun _ => inv_nonneg.mpr (norm_nonneg _)) k)
        (sortDesc_nonneg (fun _ => norm_nonneg _) _))
      (tanAngles_nonneg _ _ _ _)
  · refine mul_le_mul_of_nonneg_left (hsub_le k) ?_
    exact mul_nonneg (sortDesc_nonneg (fun _ => inv_nonneg.mpr (norm_nonneg _)) k)
      (sortDesc_nonneg (fun _ => norm_nonneg _) _)

/-- **Remark 3.2 (Part 1 — Abstract Ritz Bound)** (eq. (3.12) of Zhou–Argentati–Knyazev–Neymeyr 2023):
Combining Lemma 3.7 (for `i = p`) with Remark 3.1 (`c = 2`) yields the abstract Ritz-value
majorization bound for any `F` leaving `𝒳` and `𝒳⊥` invariant. -/
theorem remark_3_2_abstract_ritz {n p : ℕ} (H : HermitianFilter n p)
    (hpnp : p ≤ n - p)
    (F : Matrix (Fin n) (Fin n) ℂ)
    (hinvX : H.toNormal.Xᴴ * F = (H.toNormal.Xᴴ * F * H.toNormal.X) * H.toNormal.Xᴴ)
    (hinvXp : H.toNormal.Xperpᴴ * F = (H.toNormal.Xperpᴴ * F * H.toNormal.Xperp) * H.toNormal.Xperpᴴ)
    {Ginv : Matrix (Fin p) (Fin p) ℂ}
    (hGL : Ginv * (H.toNormal.Xᴴ * F * H.toNormal.X) = 1)
    (hGR : (H.toNormal.Xᴴ * F * H.toNormal.X) * Ginv = 1)
    {Ut U UF : Matrix (Fin n) (Fin p) ℂ}
    (hU : Uᴴ * U = 1) (hUF : UFᴴ * UF = 1)
    {R1 R1i R2 R2i : Matrix (Fin p) (Fin p) ℂ}
    (hUeq : U = Ut * R1) (hR1L : R1i * R1 = 1) (hR1R : R1 * R1i = 1)
    (hUFeq : UF = (F * Ut) * R2) (hR2L : R2i * R2 = 1) (hR2R : R2 * R2i = 1)
    (hXUt : ((H.toNormal.Xᴴ * Ut)ᴴ * (H.toNormal.Xᴴ * Ut)).PosDef) :
    (∀ j : Fin p, H.lamMin < H.ritzVals UF j) ∧
    (fun j : Fin p =>
      (H.lamR ⟨j.1, lt_trans j.2 H.hpn⟩ - H.ritzVals UF j) / (H.ritzVals UF j - H.lamMin)) ≺_w
      (fun k : Fin p =>
        (singValLead (le_min le_rfl le_rfl) Ginv k *
         singValLead (le_min hpnp hpnp) (H.toNormal.Xperpᴴ * F * H.toNormal.Xperp) k *
         tanAngles le_rfl H.toNormal.X U k) ^ 2) := by
  have hXsub_eq : H.toNormal.Xsub (Fin.castLE le_rfl) = H.toNormal.X := by
    ext r j; rw [NormalFilter.Xsub, mul_colSelect_apply]; rfl
  have hXU_inv : IsUnit ((H.toNormal.Xsub (Fin.castLE le_rfl))ᴴ * UF).det := by
    have hEq : (H.toNormal.Xsub (Fin.castLE le_rfl))ᴴ * UF =
        (H.toNormal.Xᴴ * F * H.toNormal.X) * (H.toNormal.Xᴴ * Ut) * R2 := by
      rw [hXsub_eq, hUFeq]
      calc H.toNormal.Xᴴ * (F * Ut * R2)
          = (H.toNormal.Xᴴ * F) * (Ut * R2) := by simp [Matrix.mul_assoc]
        _ = (H.toNormal.Xᴴ * F * H.toNormal.X * H.toNormal.Xᴴ) * (Ut * R2) := congrArg (· * (Ut * R2)) hinvX
        _ = (H.toNormal.Xᴴ * F * H.toNormal.X) * (H.toNormal.Xᴴ * Ut) * R2 := by simp [Matrix.mul_assoc]
    rw [hEq, Matrix.det_mul, Matrix.det_mul]
    have hG_det : IsUnit (H.toNormal.Xᴴ * F * H.toNormal.X).det := Matrix.isUnit_det_of_left_inverse hGL
    have hXUt_det : IsUnit (H.toNormal.Xᴴ * Ut).det := by
      have h := isUnit_det_of_posDef hXUt
      rw [Matrix.det_mul] at h
      exact isUnit_of_mul_isUnit_right h
    have hR2_det : IsUnit R2.det := Matrix.isUnit_det_of_left_inverse hR2L
    exact (hG_det.mul hXUt_det).mul hR2_det
  obtain ⟨hgt, hlem37⟩ := lemma_3_7_ritz_tangent_majorization H le_rfl hUF hUF
    (by simp : (1 : Matrix (Fin p) (Fin p) ℂ)ᴴ * 1 = 1) (by simp) hXU_inv
  have hrem31 := remark_3_1_abstract_invariant le_rfl hpnp
    H.toNormal.X_conjTranspose_mul_X H.toNormal.Xperp_conjTranspose_mul_Xperp
    H.toNormal.X_mul_X_conjTranspose_add_Xperp F hinvX hinvXp hGL hGR
    hU hUF hUeq hR1L hR1R hUFeq hR2L hR2R hXUt 2
  rw [hXsub_eq] at hlem37
  exact ⟨hgt, weakMajorizes_trans hlem37 hrem31⟩

/-- **Remark 3.2 (Part 2 — Interior-Eigenvalue Sine-to-Tangent Transfer)** (eq. (3.13) of
Zhou–Argentati–Knyazev–Neymeyr 2023):
Given `ζ > 0` and a Knyazev–Argentati (2010) sine-squared majorization
`ζ⁻¹ |λ_j - μ_j| ≺_w sin²Θ(F U, V)` with `|λ_j - μ_j| < ζ` and `cosΘ(F U, V) > 0`,
applying `α ↦ α / (1 - α)` and Remark 3.1 gives eq. (3.13):
`|λ_j - μ_j| / (ζ - |λ_j - μ_j|) ≺_w S_t²((Vᴴ F V)⁻¹) · S_t²(V⊥ᴴ F V⊥) · tan²Θ(U, V)`. -/
theorem remark_3_2_interior_sine_to_tangent {n t r : ℕ}
    (htr : t ≤ r)
    {V : Matrix (Fin n) (Fin t) ℂ} {Vp : Matrix (Fin n) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hVp : Vpᴴ * Vp = 1) (hcomp : V * Vᴴ + Vp * Vpᴴ = 1)
    (F : Matrix (Fin n) (Fin n) ℂ)
    (hinvV : Vᴴ * F = (Vᴴ * F * V) * Vᴴ)
    (hinvVp : Vpᴴ * F = (Vpᴴ * F * Vp) * Vpᴴ)
    {Ginv : Matrix (Fin t) (Fin t) ℂ}
    (hGL : Ginv * (Vᴴ * F * V) = 1) (hGR : (Vᴴ * F * V) * Ginv = 1)
    {Ut U UF : Matrix (Fin n) (Fin t) ℂ}
    (hU : Uᴴ * U = 1) (hUF : UFᴴ * UF = 1)
    {R1 R1i R2 R2i : Matrix (Fin t) (Fin t) ℂ}
    (hUeq : U = Ut * R1) (hR1L : R1i * R1 = 1) (hR1R : R1 * R1i = 1)
    (hUFeq : UF = (F * Ut) * R2) (hR2L : R2i * R2 = 1) (hR2R : R2 * R2i = 1)
    (hVUt : ((Vᴴ * Ut)ᴴ * (Vᴴ * Ut)).PosDef)
    {ζ : ℝ} (hζ : 0 < ζ) (err : Fin t → ℝ)
    (herr_nn : ∀ j, 0 ≤ err j) (herr_lt : ∀ j, err j < ζ)
    (hsin_maj : (fun j => err j / ζ) ≺_w (fun j => 1 - (cosAngles le_rfl V UF j) ^ 2)) :
    (fun j => err j / (ζ - err j)) ≺_w
      (fun k =>
        (singValLead (le_min le_rfl le_rfl) Ginv k *
         singValLead (le_min htr htr) (Vpᴴ * F * Vp) k *
         tanAngles le_rfl V U k) ^ 2) := by
  have hcos_pos : ∀ j : Fin t, 0 < cosAngles le_rfl V UF j := by
    have hVUF_pd : ((Vᴴ * UF)ᴴ * (Vᴴ * UF)).PosDef := by
      have hG_det : IsUnit (Vᴴ * F * V).det := Matrix.isUnit_det_of_left_inverse hGL
      have hVUt_det : IsUnit (Vᴴ * Ut).det := by
        have h := isUnit_det_of_posDef hVUt
        rw [Matrix.det_mul] at h
        exact isUnit_of_mul_isUnit_right h
      have hR2_det : IsUnit R2.det := Matrix.isUnit_det_of_left_inverse hR2L
      have hdet : IsUnit (Vᴴ * UF).det := by
        have hEq : Vᴴ * UF = (Vᴴ * F * V) * (Vᴴ * Ut) * R2 := by
          rw [hUFeq]
          calc Vᴴ * (F * Ut * R2) = (Vᴴ * F) * (Ut * R2) := by simp [Matrix.mul_assoc]
            _ = (Vᴴ * F * V * Vᴴ) * (Ut * R2) := congrArg (· * (Ut * R2)) hinvV
            _ = (Vᴴ * F * V) * (Vᴴ * Ut) * R2 := by simp [Matrix.mul_assoc]
        rw [hEq, Matrix.det_mul, Matrix.det_mul]
        exact (hG_det.mul hVUt_det).mul hR2_det
      exact posDef_conjTranspose_mul_self_of_injective
        (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet))
    exact cosAngles_pos_of_posDef le_rfl hVUF_pd
  have hu : ∀ j : Fin t, err j / ζ ∈ Set.Ico (0 : ℝ) 1 := fun j =>
    ⟨div_nonneg (herr_nn j) (le_of_lt hζ), (div_lt_one hζ).mpr (herr_lt j)⟩
  have hv : ∀ j : Fin t, 1 - (cosAngles le_rfl V UF j) ^ 2 ∈ Set.Ico (0 : ℝ) 1 := fun j => by
    have hle1 := cosAngles_le_one le_rfl hV hUF j
    have hpos := hcos_pos j
    exact ⟨by nlinarith, by nlinarith⟩
  have htrans := weakMajorizes_div_one_sub hu hv hsin_maj
  have hlhs : (fun j : Fin t => (err j / ζ) / (1 - err j / ζ)) = (fun j => err j / (ζ - err j)) := by
    ext j
    have hsub : ζ - err j ≠ 0 := (sub_pos.mpr (herr_lt j)).ne'
    field_simp
  have hrhs : (fun j : Fin t => (1 - (cosAngles le_rfl V UF j) ^ 2) / (1 - (1 - (cosAngles le_rfl V UF j) ^ 2))) =
      (fun j : Fin t => (tanAngles le_rfl V UF j) ^ 2) ∘ Fin.revPerm := by
    ext j
    have hpos := hcos_pos j
    simp only [Function.comp_apply, Fin.revPerm_apply]
    rw [tanAngles_sq le_rfl hV hUF hcos_pos (Fin.rev j), Fin.rev_rev, inv_pow]
    field_simp; ring
  rw [hlhs, hrhs, weakMajorizes_perm_right Fin.revPerm] at htrans
  exact weakMajorizes_trans htrans
    (remark_3_1_abstract_invariant le_rfl htr hV hVp hcomp F hinvV hinvVp hGL hGR
      hU hUF hUeq hR1L hR1R hUFeq hR2L hR2R hVUt 2)

end HermitianRitzBounds

end MajorizationBounds
