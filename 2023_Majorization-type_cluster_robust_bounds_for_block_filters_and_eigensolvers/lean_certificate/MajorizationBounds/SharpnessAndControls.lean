module

public import MajorizationBounds.ChebyshevLanczos

/-!
# SharpnessAndControls

Constructive sharpness witnesses (certifying the "Sharp" claim in the published
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023) title) and boundary-case /
qualification controls for:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).

Contents:
- `sharpness_witness_theorem_3_5`: constructive `2p × 2p` decoupled-block witness attaining
  exact equality in every component and partial sum of Theorem 3.5 (eqs. (3.7), (3.9)),
  Lemma 3.6 (eq. (3.10)), and Lemma 2.2
- `sharpness_witness_theorem_3_8`: constructive `2p × 2p` Hermitian witness attaining exact
  simultaneous equality in every component and partial sum of Lemma 3.4, Lemma 3.7 (eq. (3.11)),
  and Theorem 3.8
- `strict_improvement_over_li_zhang`: exact rational witness certifying strict improvement of
  Theorem 4.2 eqs. (4.4)–(4.5) over the Li–Zhang scalar-factor bounds (4.6)–(4.7)
- Qualification controls (`control_weak_majorizes_not_componentwise`,
  `control_weak_majorizes_not_strong`, `control_reversed_order_breaks_majorization`,
  `control_orthogonal_subspaces_singular`, `control_zero_filter_rank_drop`,
  `control_zero_gap_cheb_no_decay`)
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder

namespace MajorizationBounds

section Decoupled2pWitness

/-- Stacked biorthogonal matrix `Y = [I_p; diag(d)] ∈ ℂ^{2p × p}` for `d : Fin p → ℝ`. -/
def stackedDiag (p : ℕ) (d : Fin p → ℝ) : Matrix (Fin (2 * p)) (Fin p) ℂ :=
  Matrix.of fun r c =>
    if r.1 < p then
      if r.1 = c.1 then 1 else 0
    else
      if r.1 - p = c.1 then (d c : ℂ) else 0

/-- Orthonormalized stacked matrix `U = [diag((1 + d_j²)^{-1/2}); diag(d_j (1 + d_j²)^{-1/2})]`. -/
noncomputable def stackedDiagOrth (p : ℕ) (d : Fin p → ℝ) : Matrix (Fin (2 * p)) (Fin p) ℂ :=
  stackedDiag p d * Matrix.diagonal (fun c => ((Real.sqrt (1 + (d c) ^ 2))⁻¹ : ℂ))

lemma stackedDiag_gram (p : ℕ) (d : Fin p → ℝ) :
    (stackedDiag p d)ᴴ * stackedDiag p d =
      Matrix.diagonal (fun c => ((1 + (d c) ^ 2 : ℝ) : ℂ)) := by
  ext a b
  rw [Matrix.mul_apply]
  have hsplit : ∑ r : Fin (2 * p), (stackedDiag p d)ᴴ a r * stackedDiag p d r b =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.1 < p),
        (stackedDiag p d)ᴴ a r * stackedDiag p d r b) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.1 < p),
        (stackedDiag p d)ᴴ a r * stackedDiag p d r b) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * p) => r.1 < p) _).symm
  rw [hsplit]
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.1 < p),
      (stackedDiag p d)ᴴ a r * stackedDiag p d r b = if a = b then 1 else 0 := by
    let rb : Fin (2 * p) := ⟨b.1, by omega⟩
    rw [Finset.sum_eq_single rb]
    · by_cases hab : a = b
      · subst hab; simp [rb, stackedDiag, Matrix.conjTranspose_apply, a.2]
      · have hne : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm)
        simp [rb, stackedDiag, Matrix.conjTranspose_apply, b.2, hab, hne]
    · intro r hr hne
      have hrlt : r.1 < p := (Finset.mem_filter.mp hr).2
      have hne' : r.1 ≠ b.1 := fun h => hne (Fin.ext h)
      simp [stackedDiag, Matrix.conjTranspose_apply, hrlt, hne']
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
  have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.1 < p),
      (stackedDiag p d)ᴴ a r * stackedDiag p d r b =
      if a = b then ((d a ^ 2 : ℝ) : ℂ) else 0 := by
    let rb : Fin (2 * p) := ⟨p + b.1, by omega⟩
    rw [Finset.sum_eq_single rb]
    · have hnotlt : ¬ rb.1 < p := by show ¬ (p + b.1 < p); omega
      have hsub : rb.1 - p = b.1 := by show (p + b.1) - p = b.1; omega
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.conjTranspose_apply, stackedDiag, Matrix.of_apply, hnotlt,
          hsub, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      · have hne : rb.1 - p ≠ a.1 := by rw [hsub]; exact fun h => hab (Fin.ext h.symm)
        simp [Matrix.conjTranspose_apply, stackedDiag, hnotlt, hne, hab]
    · intro r hr hne
      have hrge : ¬ r.1 < p := (Finset.mem_filter.mp hr).2
      have hne' : r.1 - p ≠ b.1 := by
        intro h; exact hne (Fin.ext (by show r.1 = p + b.1; omega))
      simp [stackedDiag, Matrix.conjTranspose_apply, hrge, hne']
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ¬ (p + b.1 < p); omega⟩)
  rw [h1, h2]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

lemma stackedDiagOrth_conjTranspose_mul_self (p : ℕ) (d : Fin p → ℝ) :
    (stackedDiagOrth p d)ᴴ * stackedDiagOrth p d = 1 := by
  unfold stackedDiagOrth
  set Dinv : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun c => ((Real.sqrt (1 + (d c) ^ 2))⁻¹ : ℂ)
  have hDinvH : Dinvᴴ = Dinv := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Dinv, Matrix.conjTranspose_apply]
    · simp [Dinv, Matrix.conjTranspose_apply, hab, Ne.symm hab]
  calc (stackedDiag p d * Dinv)ᴴ * (stackedDiag p d * Dinv)
      = Dinvᴴ * ((stackedDiag p d)ᴴ * stackedDiag p d) * Dinv := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Dinv * Matrix.diagonal (fun c => ((1 + (d c) ^ 2 : ℝ) : ℂ)) * Dinv := by
          rw [hDinvH, stackedDiag_gram]
    _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; ext c
          have hpos : 0 < 1 + (d c) ^ 2 := by positivity
          have hsq : Real.sqrt (1 + (d c) ^ 2) * Real.sqrt (1 + (d c) ^ 2) = 1 + (d c) ^ 2 :=
            Real.mul_self_sqrt (le_of_lt hpos)
          have hsne : (Real.sqrt (1 + (d c) ^ 2) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
          calc ((Real.sqrt (1 + (d c) ^ 2))⁻¹ : ℂ) * ((1 + (d c) ^ 2 : ℝ) : ℂ) *
                ((Real.sqrt (1 + (d c) ^ 2))⁻¹ : ℂ)
              = ((Real.sqrt (1 + (d c) ^ 2) : ℂ)⁻¹) *
                  ((Real.sqrt (1 + (d c) ^ 2) : ℂ) * (Real.sqrt (1 + (d c) ^ 2) : ℂ)) *
                  ((Real.sqrt (1 + (d c) ^ 2) : ℂ)⁻¹) := by
                  rw [← Complex.ofReal_mul, hsq]
            _ = 1 := by field_simp [hsne]

/-- **Constructive Sharpness Witness for Theorem 3.5, Lemma 3.6, and Lemma 2.2**:
For any `p : ℕ` and any nonnegative antitone tuples `a, b, d : Fin p → ℝ` with `∀ j, 0 < a j`,
there exists a `2p × 2p` normal filter `S : NormalFilter (2 * p) p`, a biorthogonal basis `Y`
with orthonormal basis `U_Y`, and an orthonormal basis `V'` of `Y' = F * Y` such that:
1. `Φ = a`, `Φ̂_p = b`, `tanΘ(𝒳, 𝒴) = d`;
2. `tanΘ(𝒳, 𝒴') = a · b · d = Φ · Φ̂_p · tanΘ(𝒳, 𝒴)` **identically componentwise**;
3. Equality holds in **every** partial sum of Theorem 3.5 (eqs. (3.7), (3.9)) and
   Lemma 3.6 (eq. (3.10)) for every power `c : ℕ`! -/
theorem sharpness_witness_theorem_3_5 (p : ℕ) (a b d : Fin p → ℝ)
    (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (hb_nn : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hd_nn : ∀ j, 0 ≤ d j) (hd_anti : Antitone d) :
    ∃ (S : NormalFilter (2 * p) p)
      (Y UY V' : Matrix (Fin (2 * p)) (Fin p) ℂ)
      (G0 G0i Gp Gpi : Matrix (Fin p) (Fin p) ℂ),
      S.Xᴴ * Y = 1 ∧
      UYᴴ * UY = 1 ∧ UY = Y * G0 ∧ G0i * G0 = 1 ∧ G0 * G0i = 1 ∧
      V'ᴴ * V' = 1 ∧ V' = (S.F * Y) * Gp ∧ Gpi * Gp = 1 ∧ Gp * Gpi = 1 ∧
      (∀ k : Fin p, sortDesc (fun j : Fin p => ‖S.fTarget j‖⁻¹) k = a k) ∧
      (∀ k : Fin p, sortDesc (fun j : Fin (2 * p - p) => ‖S.fTail j‖) ⟨k.1, by omega⟩ = b k) ∧
      (∀ k : Fin p, tanAngles le_rfl S.X UY k = d k) ∧
      (∀ k : Fin p, tanAngles le_rfl S.X V' k = a k * b k * d k) := by
  let lam : Fin (2 * p) → ℂ := fun r => (r.1 : ℂ)
  let g : Fin (2 * p) → ℂ := fun r =>
    if hr : r.1 < p then (((a ⟨r.1, hr⟩)⁻¹ : ℝ) : ℂ)
    else ((b ⟨r.1 - p, by omega⟩ : ℝ) : ℂ)
  let f : ℂ → ℂ := fun z =>
    if h : ∃ r : Fin (2 * p), (r.1 : ℂ) = z then g (Classical.choose h) else 0
  let S : NormalFilter (2 * p) p := {
    hpn := by omega
    Q := 1
    hQL := by simp
    hQR := by simp
    lam := lam
    f := f
  }
  have hf_nat : ∀ r : Fin (2 * p),
      f (r.1 : ℂ) = if hr : r.1 < p then (((a ⟨r.1, hr⟩)⁻¹ : ℝ) : ℂ)
        else ((b ⟨r.1 - p, by omega⟩ : ℝ) : ℂ) := by
    intro r
    have hex : ∃ q : Fin (2 * p), (q.1 : ℂ) = (r.1 : ℂ) := ⟨r, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hch : Classical.choose hex = r :=
      Fin.ext (Nat.cast_injective (R := ℂ) (Classical.choose_spec hex))
    rw [hch]
  have hfTarget_eq : ∀ j : Fin p, S.fTarget j = (((a j)⁻¹ : ℝ) : ℂ) := by
    intro j
    show f (j.1 : ℂ) = _
    rw [hf_nat ⟨j.1, by omega⟩]
    simp [j.2]
  have hfTail_eq : ∀ j : Fin (2 * p - p), S.fTail j = ((b ⟨j.1, by omega⟩ : ℝ) : ℂ) := by
    intro j
    show f (((p + j.1 : ℕ) : ℂ)) = _
    rw [hf_nat ⟨p + j.1, by omega⟩]
    have hnot : ¬ (p + j.1 < p) := by omega
    have hsub : (p + j.1) - p = j.1 := by omega
    simp [hnot, hsub]
  let γ : Fin p → ℝ := fun j => a j * b j * d j
  let Y : Matrix (Fin (2 * p)) (Fin p) ℂ := stackedDiag p d
  let UY : Matrix (Fin (2 * p)) (Fin p) ℂ := stackedDiagOrth p d
  let V' : Matrix (Fin (2 * p)) (Fin p) ℂ := stackedDiagOrth p γ
  let G0 : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun j => ((Real.sqrt (1 + (d j) ^ 2))⁻¹ : ℂ)
  let G0i : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun j => (Real.sqrt (1 + (d j) ^ 2) : ℂ)
  let Gp : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun j => ((a j * (Real.sqrt (1 + (γ j) ^ 2))⁻¹ : ℝ) : ℂ)
  let Gpi : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun j => (((a j)⁻¹ * Real.sqrt (1 + (γ j) ^ 2) : ℝ) : ℂ)
  have hXY : S.Xᴴ * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let ri : Fin (2 * p) := ⟨i.1, by omega⟩
    rw [Finset.sum_eq_single ri]
    · by_cases hij : i = j
      · subst hij; simp [ri, S, NormalFilter.X, Y, stackedDiag, Matrix.conjTranspose_apply, i.2]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [ri, S, NormalFilter.X, Y, stackedDiag, Matrix.conjTranspose_apply, i.2, hij, hne]
    · intro r _ hr
      have hX0 : S.Xᴴ i r = 0 := by
        have hne : (⟨i.1, by omega⟩ : Fin (2 * p)) ≠ r := hr.symm
        simp [S, NormalFilter.X, Matrix.conjTranspose_apply, Matrix.one_apply, hne.symm]
      rw [hX0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hG0L : G0i * G0 = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hG0R : G0 * G0i = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hGpL : Gpi * Gp = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    rw [← Complex.ofReal_mul]
    have ha0 : a j ≠ 0 := (ha_pos j).ne'
    have hs0 : Real.sqrt (1 + (γ j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : (a j)⁻¹ * Real.sqrt (1 + (γ j) ^ 2) * (a j * (Real.sqrt (1 + (γ j) ^ 2))⁻¹) = 1 := by
      field_simp [ha0, hs0]
    rw [h1, Complex.ofReal_one]
  have hGpR : Gp * Gpi = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    rw [← Complex.ofReal_mul]
    have ha0 : a j ≠ 0 := (ha_pos j).ne'
    have hs0 : Real.sqrt (1 + (γ j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : a j * (Real.sqrt (1 + (γ j) ^ 2))⁻¹ * ((a j)⁻¹ * Real.sqrt (1 + (γ j) ^ 2)) = 1 := by
      field_simp [ha0, hs0]
    rw [h1, Complex.ofReal_one]
  have hFY_eq : S.F * Y = stackedDiag p γ * Matrix.diagonal (fun j => (((a j)⁻¹ : ℝ) : ℂ)) := by
    have hF_diag : S.F = Matrix.diagonal (S.f ∘ S.lam) := by simp [NormalFilter.F, S]
    rw [hF_diag]
    ext r j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfval := hf_nat r
    change f (r.1 : ℂ) * stackedDiag p d r j = stackedDiag p γ r j * (((a j)⁻¹ : ℝ) : ℂ)
    rw [hfval]
    by_cases hr : r.1 < p
    · simp only [hr, ↓reduceDIte, ↓reduceIte, stackedDiag, Matrix.of_apply]
      by_cases hrc : r.1 = j.1
      · simp [hrc]
      · simp [hrc]
    · simp only [hr, ↓reduceDIte, ↓reduceIte, stackedDiag, Matrix.of_apply]
      by_cases hrc : r.1 - p = j.1
      · simp only [hrc, ↓reduceIte, γ]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have ha0 : a j ≠ 0 := (ha_pos j).ne'
        field_simp [ha0]
      · simp [hrc]
  have hV'eq : V' = (S.F * Y) * Gp := by
    rw [hFY_eq, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    unfold V' stackedDiagOrth
    congr 1; ext r c
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_mul]
      have ha0 : a r ≠ 0 := (ha_pos r).ne'
      have h1 : (a r)⁻¹ * (a r * (Real.sqrt (1 + (γ r) ^ 2))⁻¹) = (Real.sqrt (1 + (γ r) ^ 2))⁻¹ := by
        field_simp [ha0]
      rw [h1, Complex.ofReal_inv]
    · simp [hrc]
  -- Compute `tanAngles le_rfl S.X (stackedDiagOrth p v) = v` for any antitone nonnegative `v`!
  have htan_stacked : ∀ (v : Fin p → ℝ), (∀ j, 0 ≤ v j) → Antitone v →
      ∀ k : Fin p, tanAngles le_rfl S.X (stackedDiagOrth p v) k = v k := by
    intro v hv_nn hv_anti k
    have hXv : S.Xᴴ * stackedDiag p v = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      let ri : Fin (2 * p) := ⟨i.1, by omega⟩
      rw [Finset.sum_eq_single ri]
      · by_cases hij : i = j
        · subst hij; simp [ri, S, NormalFilter.X, stackedDiag, Matrix.conjTranspose_apply, i.2]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [ri, S, NormalFilter.X, stackedDiag, Matrix.conjTranspose_apply, i.2, hij, hne]
      · intro r _ hr
        have hne : r ≠ (⟨i.1, by omega⟩ : Fin (2 * p)) := hr
        have hX0 : S.Xᴴ i r = 0 := by simp [S, NormalFilter.X, Matrix.conjTranspose_apply, Matrix.one_apply, hne]
        rw [hX0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Dv : Matrix (Fin (2 * p - p)) (Fin p) ℂ :=
      Matrix.of fun i j => if i.1 = j.1 then (v j : ℂ) else 0
    have hXpv : S.Xperpᴴ * stackedDiag p v = Dv := by
      ext i j; rw [Matrix.mul_apply]
      let ri : Fin (2 * p) := ⟨p + i.1, by omega⟩
      rw [Finset.sum_eq_single ri]
      · have hnot : ¬ ri.1 < p := by show ¬ (p + i.1 < p); omega
        have hsub : ri.1 - p = i.1 := by show (p + i.1) - p = i.1; omega
        have h1 : S.Xperpᴴ i ri = 1 := by
          simp [ri, S, NormalFilter.Xperp, Matrix.conjTranspose_apply, Matrix.one_apply]
        rw [h1, one_mul]
        simp [stackedDiag, Dv, hnot, hsub]
      · intro r _ hr
        have hne : r ≠ (⟨p + i.1, by omega⟩ : Fin (2 * p)) := hr
        have hX0 : S.Xperpᴴ i r = 0 := by simp [S, NormalFilter.Xperp, Matrix.conjTranspose_apply, Matrix.one_apply, hne]
        rw [hX0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hDv_gram : Dvᴴ * Dv = Matrix.diagonal (fun j : Fin p => ((v j ^ 2 : ℝ) : ℂ)) := by
      ext a b
      rw [Matrix.mul_apply]
      let ia : Fin (2 * p - p) := ⟨a.1, by omega⟩
      rw [Finset.sum_eq_single ia]
      · by_cases hab : a = b
        · subst hab
          simp only [Matrix.conjTranspose_apply, Dv, Matrix.of_apply, ia, ↓reduceIte,
            Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq, Matrix.diagonal_apply_eq]
        · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
          simp [Dv, Matrix.conjTranspose_apply, ia, hab, hne]
      · intro i _ hi
        have hne : i.1 ≠ a.1 := fun h => hi (Fin.ext h)
        simp [Dv, Matrix.conjTranspose_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Gv : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun j => ((Real.sqrt (1 + (v j) ^ 2))⁻¹ : ℂ)
    let Gvi : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun j => (Real.sqrt (1 + (v j) ^ 2) : ℂ)
    have hGvL : Gvi * Gv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hGvR : Gv * Gvi = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hpd : ((S.Xᴴ * stackedDiag p v)ᴴ * (S.Xᴴ * stackedDiag p v)).PosDef := by
      rw [hXv]; simpa using Matrix.PosDef.one
    have hlem := lemma_2_1_tangent_singular_values le_rfl (by omega : p ≤ 2 * p - p)
      S.X_conjTranspose_mul_X S.Xperp_conjTranspose_mul_Xperp
      S.X_mul_X_conjTranspose_add_Xperp (stackedDiagOrth_conjTranspose_mul_self p v)
      rfl hGvL hGvR hpd k
    rw [hXv, pinvFullCol_one, Matrix.mul_one, hXpv] at hlem
    rw [← hlem]
    have hsq : (singVal Dv ⟨k.1, by omega⟩) ^ 2 = (v k) ^ 2 := by
      rw [singVal_sq]
      have hcg := congrFun (eigenvalues₀_congr
        (Matrix.posSemidef_conjTranspose_mul_self Dv).1
        (isHermitian_diagonal_real (fun j : Fin p => v j ^ 2)) hDv_gram)
        ⟨k.1, by simp⟩
      have hev := congrFun (eigenvalues₀_diagonal_real (fun j : Fin p => v j ^ 2)) k
      have hanti_sq : Antitone (fun j : Fin p => v j ^ 2) :=
        fun _ _ h => pow_le_pow_left₀ (hv_nn _) (hv_anti h) 2
      rw [sortDesc_eq_self_of_antitone hanti_sq] at hev
      exact hcg.trans hev
    exact (sq_eq_sq₀ (singVal_nonneg _ _) (hv_nn k)).mp hsq
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j => mul_nonneg (mul_nonneg (le_of_lt (ha_pos j)) (hb_nn j)) (hd_nn j)
  have hγ_anti : Antitone γ :=
    antitone_mul_of_nonneg
      (antitone_mul_of_nonneg ha_anti hb_anti (fun j => le_of_lt (ha_pos j)) hb_nn)
      hd_anti (fun j => mul_nonneg (le_of_lt (ha_pos j)) (hb_nn j)) hd_nn
  refine ⟨S, Y, UY, V', G0, G0i, Gp, Gpi, hXY,
    stackedDiagOrth_conjTranspose_mul_self p d, rfl, hG0L, hG0R,
    stackedDiagOrth_conjTranspose_mul_self p γ, hV'eq, hGpL, hGpR, ?_, ?_,
    htan_stacked d hd_nn hd_anti, htan_stacked γ hγ_nn hγ_anti⟩
  · intro k
    have hfn : (fun j : Fin p => ‖S.fTarget j‖⁻¹) = a := by
      ext j; rw [hfTarget_eq j, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (ha_pos j)), inv_inv]
    rw [hfn, sortDesc_eq_self_of_antitone ha_anti]
  · intro k
    have hfn : (fun j : Fin (2 * p - p) => ‖S.fTail j‖) = fun j => b ⟨j.1, by omega⟩ := by
      ext j; rw [hfTail_eq j, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn _)]
    have hanti' : Antitone (fun j : Fin (2 * p - p) => b ⟨j.1, by omega⟩) :=
      fun _ _ h => hb_anti h
    rw [hfn, sortDesc_eq_self_of_antitone hanti']

/-- **Constructive Sharpness Witness for Lemma 3.4, Lemma 3.7, and Theorem 3.8**:
For any `p ≥ 1`, any `lamMin < lamTop`, and any nonnegative antitone `a, d : Fin p → ℝ` (`a > 0`)
and `b ≥ 0`, there is a `2p × 2p` Hermitian filter `H : HermitianFilter (2 * p) p` with
`λ_0 = ... = λ_{p-1} = lamTop > lamMin = λ_p = ... = λ_{2p-1}` and orthonormal iterate `V'`
such that every Ritz quotient attains **exact equality** in Lemma 3.7 (eq. (3.11)) and Theorem 3.8:
`(λ_j - η'_j) / (η'_j - λ_min) = (a_j * b * d_j)² = tan²Θ_j(𝒳, 𝒴')`. -/
theorem sharpness_witness_theorem_3_8 {p : ℕ} (hp0 : 0 < p)
    {lamMin lamTop : ℝ} (hgap : lamMin < lamTop)
    (a d : Fin p → ℝ) (b : ℝ)
    (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (hb_nn : 0 ≤ b) (hd_nn : ∀ j, 0 ≤ d j) (hd_anti : Antitone d) :
    let lamR : Fin (2 * p) → ℝ := fun r => if r.1 < p then lamTop else lamMin
    ∃ (H : HermitianFilter (2 * p) p) (V' : Matrix (Fin (2 * p)) (Fin p) ℂ),
      H.lamR = lamR ∧
      V'ᴴ * V' = 1 ∧
      (∀ k : Fin p,
        H.ritzVals V' k =
          (lamTop + (a (Fin.rev k) * b * d (Fin.rev k)) ^ 2 * lamMin) /
            (1 + (a (Fin.rev k) * b * d (Fin.rev k)) ^ 2)) ∧
      (∀ k : Fin p,
        (lamTop - H.ritzVals V' (Fin.rev k)) / (H.ritzVals V' (Fin.rev k) - lamMin) =
          (a k * b * d k) ^ 2) := by
  intro lamR
  have hlam_anti : Antitone lamR := by
    intro r₁ r₂ h
    dsimp only [lamR]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact le_of_lt hgap
    · exact le_rfl
  let H : HermitianFilter (2 * p) p := {
    hp0 := hp0
    hpn := by omega
    Q := 1
    hQL := by simp
    hQR := by simp
    lamR := lamR
    hlam_anti := hlam_anti
    hgap := by simp [lamR, hp0, hgap]
    f := id
  }
  let γ : Fin p → ℝ := fun j => a j * b * d j
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j => mul_nonneg (mul_nonneg (le_of_lt (ha_pos j)) hb_nn) (hd_nn j)
  have hγ_anti : Antitone γ :=
    antitone_mul_of_nonneg
      (fun _ _ h => mul_le_mul_of_nonneg_right (ha_anti h) hb_nn)
      hd_anti (fun j => mul_nonneg (le_of_lt (ha_pos j)) hb_nn) hd_nn
  let V' : Matrix (Fin (2 * p)) (Fin p) ℂ := stackedDiagOrth p γ
  have hV' : V'ᴴ * V' = 1 := stackedDiagOrth_conjTranspose_mul_self p γ
  -- Compute `V'ᴴ * A * V'` explicitly: it is diagonal with entries `(lamTop + γ_j² lamMin)/(1 + γ_j²)`!
  let ritzEntry : Fin p → ℝ := fun j => (lamTop + (γ j) ^ 2 * lamMin) / (1 + (γ j) ^ 2)
  have hVAV : V'ᴴ * H.toNormal.A * V' = Matrix.diagonal (fun j => (ritzEntry j : ℂ)) := by
    have hA_diag : H.toNormal.A = Matrix.diagonal (fun r => (lamR r : ℂ)) := by
      simp [NormalFilter.A, HermitianFilter.toNormal, H]
    rw [hA_diag]
    set Dinv : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.diagonal fun j => ((Real.sqrt (1 + (γ j) ^ 2))⁻¹ : ℂ)
    have hDinvH : Dinvᴴ = Dinv := by
      ext x y; by_cases h : x = y
      · subst h; simp [Dinv, Matrix.conjTranspose_apply]
      · simp [Dinv, Matrix.conjTranspose_apply, h, Ne.symm h]
    have hmid : (stackedDiag p γ)ᴴ * Matrix.diagonal (fun r => (lamR r : ℂ)) * stackedDiag p γ =
        Matrix.diagonal (fun j => ((lamTop + (γ j) ^ 2 * lamMin : ℝ) : ℂ)) := by
      ext i j
      rw [Matrix.mul_apply]
      have hsplit : ∑ r : Fin (2 * p), ((stackedDiag p γ)ᴴ * Matrix.diagonal (fun r => (lamR r : ℂ))) i r *
            stackedDiag p γ r j =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.1 < p),
            (stackedDiag p γ)ᴴ i r * (lamR r : ℂ) * stackedDiag p γ r j) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.1 < p),
            (stackedDiag p γ)ᴴ i r * (lamR r : ℂ) * stackedDiag p γ r j) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * p) => r.1 < p)]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_diagonal]
      rw [hsplit]
      have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.1 < p),
          (stackedDiag p γ)ᴴ i r * (lamR r : ℂ) * stackedDiag p γ r j =
          if i = j then (lamTop : ℂ) else 0 := by
        let rj : Fin (2 * p) := ⟨j.1, by omega⟩
        rw [Finset.sum_eq_single rj]
        · by_cases hij : i = j
          · subst hij; simp [rj, stackedDiag, lamR, Matrix.conjTranspose_apply, i.2]
          · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
            simp [rj, stackedDiag, lamR, Matrix.conjTranspose_apply, j.2, hij, hne]
        · intro r hr hne
          have hrlt : r.1 < p := (Finset.mem_filter.mp hr).2
          have hne' : r.1 ≠ j.1 := fun h => hne (Fin.ext h)
          simp [stackedDiag, Matrix.conjTranspose_apply, hrlt, hne']
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ rj, j.2⟩) h
      have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => ¬ r.1 < p),
          (stackedDiag p γ)ᴴ i r * (lamR r : ℂ) * stackedDiag p γ r j =
          if i = j then (((γ i) ^ 2 * lamMin : ℝ) : ℂ) else 0 := by
        let rj : Fin (2 * p) := ⟨p + j.1, by omega⟩
        rw [Finset.sum_eq_single rj]
        · have hnot : ¬ rj.1 < p := by show ¬ (p + j.1 < p); omega
          have hsub : rj.1 - p = j.1 := by show (p + j.1) - p = j.1; omega
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.conjTranspose_apply, stackedDiag, Matrix.of_apply, lamR,
              hnot, ↓reduceIte, hsub, Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          · have hne : rj.1 - p ≠ i.1 := by rw [hsub]; exact fun h => hij (Fin.ext h.symm)
            simp [stackedDiag, Matrix.conjTranspose_apply, hnot, hne, hij]
        · intro r hr hne
          have hrge : ¬ r.1 < p := (Finset.mem_filter.mp hr).2
          have hne' : r.1 - p ≠ j.1 := fun h => hne (Fin.ext (by show r.1 = p + j.1; omega))
          simp [stackedDiag, Matrix.conjTranspose_apply, hrge, hne']
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ rj, by show ¬ (p + j.1 < p); omega⟩) h
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc V'ᴴ * Matrix.diagonal (fun r => (lamR r : ℂ)) * V'
        = Dinvᴴ * ((stackedDiag p γ)ᴴ * Matrix.diagonal (fun r => (lamR r : ℂ)) * stackedDiag p γ) * Dinv := by
            simp [V', stackedDiagOrth, Dinv, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun j => ((lamTop + (γ j) ^ 2 * lamMin : ℝ) : ℂ)) * Dinv := by
            rw [hDinvH, hmid]
      _ = Matrix.diagonal (fun j => (ritzEntry j : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext j
            have hpos : 0 < 1 + (γ j) ^ 2 := by positivity
            have hsq : Real.sqrt (1 + (γ j) ^ 2) * Real.sqrt (1 + (γ j) ^ 2) = 1 + (γ j) ^ 2 :=
              Real.mul_self_sqrt (le_of_lt hpos)
            have hsne : (Real.sqrt (1 + (γ j) ^ 2) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
            simp only [ritzEntry, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
              Complex.ofReal_pow, Complex.ofReal_one]
            have hden : (1 : ℂ) + (γ j : ℂ) ^ 2 =
                (Real.sqrt (1 + (γ j) ^ 2) : ℂ) * (Real.sqrt (1 + (γ j) ^ 2) : ℂ) := by
              rw [← Complex.ofReal_mul, hsq]; push_cast; rfl
            rw [hden]
            field_simp [hsne]
  -- `ritzEntry` is monotone nondecreasing in `j` (since `γ` is antitone), so `sortDesc ritzEntry k = ritzEntry (Fin.rev k)`!
  have hritz_anti_rev : Antitone (fun k : Fin p => ritzEntry (Fin.rev k)) := by
    intro i j hij
    have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
    have hγle : γ (Fin.rev i) ≤ γ (Fin.rev j) := hγ_anti hrev
    have hsq : (γ (Fin.rev i)) ^ 2 ≤ (γ (Fin.rev j)) ^ 2 := pow_le_pow_left₀ (hγ_nn _) hγle 2
    have hpos1 : 0 < 1 + (γ (Fin.rev i)) ^ 2 := by positivity
    have hpos2 : 0 < 1 + (γ (Fin.rev j)) ^ 2 := by positivity
    dsimp only [ritzEntry]
    rw [div_le_div_iff₀ hpos2 hpos1]
    nlinarith [hgap]
  have hritz_eq : ∀ k : Fin p, H.ritzVals V' k = ritzEntry (Fin.rev k) := by
    intro k
    unfold HermitianFilter.ritzVals
    have hcg := congrFun (eigenvalues₀_congr
      (isHermitian_conjTranspose_mul_mul H.A_isHermitian V')
      (isHermitian_diagonal_real ritzEntry) hVAV) (k.cast (Fintype.card_fin p).symm)
    have hd := congrFun (eigenvalues₀_diagonal_real ritzEntry) k
    have hperm : ritzEntry = (fun q => ritzEntry (Fin.rev q)) ∘ Fin.revPerm := by ext q; simp
    rw [hperm, sortDesc_comp_perm, sortDesc_eq_self_of_antitone hritz_anti_rev] at hd
    exact hcg.trans (by simpa using hd)
  refine ⟨H, V', rfl, hV', hritz_eq, fun k => ?_⟩
  rw [hritz_eq (Fin.rev k), Fin.rev_rev]
  dsimp only [ritzEntry, γ]
  have hpos : 0 < 1 + (a k * b * d k) ^ 2 := by positivity
  have hgap_ne : lamTop - lamMin ≠ 0 := (sub_pos.mpr hgap).ne'
  have hden : (lamTop + (a k * b * d k) ^ 2 * lamMin) / (1 + (a k * b * d k) ^ 2) - lamMin =
      (lamTop - lamMin) / (1 + (a k * b * d k) ^ 2) := by
    field_simp [hpos.ne']; ring
  have hnum : lamTop - (lamTop + (a k * b * d k) ^ 2 * lamMin) / (1 + (a k * b * d k) ^ 2) =
      (a k * b * d k) ^ 2 * (lamTop - lamMin) / (1 + (a k * b * d k) ^ 2) := by
    field_simp [hpos.ne']; ring
  rw [hnum, hden]
  field_simp [hpos.ne', hgap_ne]

end Decoupled2pWitness

section StrictImprovementAndControls

/-- **Strict Improvement Witness of Theorem 4.2 eqs. (4.4)–(4.5) over Li–Zhang eqs. (4.6)–(4.7)**:
For eigenvalues `λ = (3, 2, 1, 0)` (`p = 2, n = 4`), `k = 2` (`l = 1`, `T_1(x) = x`), and equal
initial tangents `tan θ_0 = tan θ_1 = 1`:
- `σ_0 = 1/5` and `σ_1 = 1/3`;
- Theorem 4.2 (4.4) sum is `σ_1 + σ_0 = 8/15 < 2/3 = σ_1 + σ_1` (Li–Zhang (4.6));
- Theorem 4.2 (4.5) sum is `σ_1² + σ_0² = 34/225 < 2/9 = σ_1² + σ_1²` (Li–Zhang (4.7)). -/
theorem strict_improvement_over_li_zhang :
    let σ0 := chebSigma 1 0 1 3
    let σ1 := chebSigma 1 0 1 2
    σ0 = 1 / 5 ∧ σ1 = 1 / 3 ∧
    σ1 * 1 + σ0 * 1 < σ1 * 1 + σ1 * 1 ∧
    (σ1 * 1) ^ 2 + (σ0 * 1) ^ 2 < (σ1 * 1) ^ 2 + (σ1 * 1) ^ 2 := by
  have hT1 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ 1).eval x = x := fun x => by
    simp [Polynomial.Chebyshev.T_one]
  have hσ0 : chebSigma 1 0 1 3 = 1 / 5 := by
    unfold chebSigma gammaGap
    rw [Nat.cast_one, hT1]; norm_num
  have hσ1 : chebSigma 1 0 1 2 = 1 / 3 := by
    unfold chebSigma gammaGap
    rw [Nat.cast_one, hT1]; norm_num
  refine ⟨hσ0, hσ1, ?_, ?_⟩ <;> (rw [hσ0, hσ1]; norm_num)

/-- **Control 1**: Weak majorization does NOT imply componentwise inequality:
`[2, 2] ≺_w [3, 1]` holds even though `2 > 1` at the second entry. -/
theorem control_weak_majorizes_not_componentwise :
    (![(2 : ℝ), 2] ≺_w ![(3 : ℝ), 1]) ∧ ¬ (∀ i : Fin 2, (![(2 : ℝ), 2]) i ≤ (![(3 : ℝ), 1]) i) := by
  have hanti1 : Antitone ![(2 : ℝ), 2] := fun i j _ => by fin_cases i <;> fin_cases j <;> norm_num
  have hanti2 : Antitone ![(3 : ℝ), 1] := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  constructor
  · intro k
    rw [sortDesc_eq_self_of_antitone hanti1, sortDesc_eq_self_of_antitone hanti2]
    fin_cases k
    · dsimp only
      rw [show Finset.Iic (⟨0, by decide⟩ : Fin 2) = {0} by decide]
      norm_num
    · dsimp only
      rw [show Finset.Iic (⟨1, by decide⟩ : Fin 2) = Finset.univ by decide,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
  · intro h
    have h1 := h 1
    norm_num at h1

/-- **Control 2**: Weak majorization is strictly weaker than strong majorization:
`[1, 1] ≺_w [2, 1]` holds while `¬ StrongMajorizes [1, 1] [2, 1]`. -/
theorem control_weak_majorizes_not_strong :
    (![(1 : ℝ), 1] ≺_w ![(2 : ℝ), 1]) ∧ ¬ StrongMajorizes ![(1 : ℝ), 1] ![(2 : ℝ), 1] := by
  have hanti1 : Antitone ![(1 : ℝ), 1] := fun i j _ => by fin_cases i <;> fin_cases j <;> norm_num
  have hanti2 : Antitone ![(2 : ℝ), 1] := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  constructor
  · intro k
    rw [sortDesc_eq_self_of_antitone hanti1, sortDesc_eq_self_of_antitone hanti2]
    fin_cases k
    · dsimp only
      rw [show Finset.Iic (⟨0, by decide⟩ : Fin 2) = {0} by decide]
      norm_num
    · dsimp only
      rw [show Finset.Iic (⟨1, by decide⟩ : Fin 2) = Finset.univ by decide,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
  · rintro ⟨_, hsum⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    norm_num at hsum

/-- **Control 3**: Reversing the nonincreasing order of `Φ_τ` in Theorem 3.5 breaks the bound:
`[6, 1]` (attained by `[3, 1] · [2, 1]`) is NOT weakly majorized by `[1, 3] · [2, 1] = [2, 3]`. -/
theorem control_reversed_order_breaks_majorization :
    ¬ (![(6 : ℝ), 1] ≺_w ![(2 : ℝ), 3]) := by
  intro h
  have h1 := h 1
  have hI : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
  rw [hI, sum_sortDesc_eq, sum_sortDesc_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h1
  norm_num at h1

/-- **Control 4**: Lemma 3.1's hypothesis `∠(𝒳, 𝒴) < π/2` is necessary:
for orthogonal `X = [1; 0]` and `Ỹ = [0; 1]`, `Xᴴ Ỹ = 0` is singular. -/
theorem control_orthogonal_subspaces_singular :
    let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let Yt : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    Xᴴ * X = 1 ∧ Ytᴴ * Yt = 1 ∧ ¬ IsUnit (Xᴴ * Yt).det := by
  intro X Yt
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    simp [Yt, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · have h0 : Xᴴ * Yt = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [X, Yt, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [h0, Matrix.det_zero]
    exact not_isUnit_zero

/-- **Control 5**: Nonvanishing `f(λ_i) ≠ 0` is necessary for full rank in Lemma 3.3:
if `F = diag(0, 1)` and `Y = [1; 0]`, then `Y' = F * Y = 0` loses rank (`¬ (Y'ᴴ Y').PosDef`). -/
theorem control_zero_filter_rank_drop :
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let Y : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    ¬ ((F * Y)ᴴ * (F * Y)).PosDef := by
  intro F Y hpd
  have h0 : F * Y = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, Y, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at hpd
  have hpos := hpd.re_dotProduct_pos (x := ![1]) (by intro h; have := congrFun h 0; simp at this)
  simp at hpos

/-- **Control 6**: Positive spectral gap `λ_p > λ_{p+1}` is necessary for Chebyshev decay:
at `α = λ_{p+1}` (`γ = 0`), `chebSigma l lamLow lamCut lamCut = 1` for every degree `l : ℕ`. -/
theorem control_zero_gap_cheb_no_decay (l : ℕ) (lamLow lamCut : ℝ) :
    chebSigma l lamLow lamCut lamCut = 1 := by
  unfold chebSigma gammaGap
  simp only [sub_self, zero_div, mul_zero, add_zero]
  rw [← Real.cosh_zero, Polynomial.Chebyshev.T_real_cosh]
  simp

end StrictImprovementAndControls

end MajorizationBounds
