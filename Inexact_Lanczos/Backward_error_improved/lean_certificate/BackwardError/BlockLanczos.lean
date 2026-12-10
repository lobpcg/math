module

public import BackwardError.SheetShift
public import BackwardError.ContinuousTail

/-!
# BlockLanczos (Section 6: Theorems 6.1 and 6.2, eqs. (6.1)–(6.7))

Variable-block symmetric Lanczos extension on the fixed infinite-sheet Hilbert core
`(H₀, A₀, {E_i^{(0)}})` and balanced `q`-sheet saturation for arbitrary eigenvalue multiplicity
`m_i ≥ 1`:

1. **Variable-block partitions & strict block-upper nilpotency (`BlockPartition`)**:
   - Arbitrary positive block widths `p_1, …, p_m ≥ 1`, cumulative offsets `M_j = ∑_{a < j} p_a`,
     total dimension `M = M_m`, block-index map `blockOf`, block inclusions `blockIncl`.
   - Any strictly block upper triangular matrix `R` satisfies `R ^ m = 0` independently of
     `p_1, …, p_m` (`strictBlockUpper_pow_eq_zero`), and `paigeK m R` remains strictly block
     upper triangular (`isStrictBlockUpper_paigeK`), yielding automatic prefix/block shift
     invariance for every block step `j` (`paigeK_block_prefix_invariance`).
   - Automatic Gram splitting `Qᵀ Q = 1 + R + Rᵀ` for any block-orthonormal frame `Q = [V_1, …, V_m]`
     (`blockGramSplit`) and exact first-block preservation `Φ_{opt,[1]} = col(V_1, 0, …)`
     (`stackedLift_first_block_blockPartition`).
2. **Theorem 6.1 (`thm:block-lift`, eqs. (6.1)–(6.3))**:
   - **(i) `theorem_block_lift_part_i`**: minimal Davis lift on `m = k + 1` sheets with `κ_opt = √m`,
     `rank ≤ 2 M_k`, `Φ_{opt,[1]} = col(V_1, 0, …)`, preserving `B_k`, plus the block
     `K_0 ⊈ S_sat` criterion (`ran Φ_{opt,[m]} ⊆ K_0` when `B_1, …, B_k` have full row rank, so
     `‖N_0* φ_end‖ < 1` at any unit `φ_end ∈ ran Φ_{opt,[m]}` certifies `K_0 ⊈ S_sat` for
     exact-`α_opt` continuous coupling).
   - **(ii) `theorem_block_lift_part_ii`**: observation-independent Krylov singular-value floor
     `α ≥ max {‖F‖ / ‖D‖, α_sv}` with `α_sv ≥ α_Ritz` (eq. (6.1)), and block minimal-polynomial
     floor `‖B_s ⋯ B_1‖_2 ≤ ‖P_min(Z_M) col(I_{p_1}, 0)‖_2 ≤ minPolyBandBound sd α` with `0 < α`
     whenever `k ≥ s` and `B_1, …, B_s` have full row rank (eq. (6.2)).
   - **(iii) `theorem_block_lift_part_iii`**: verbatim variable-block transfer of sheet-shift
     intertwining, exact block commutator identity eq. (6.3), and off-cluster coupling bound.
3. **Theorem 6.2 (`thm:block-saturation`, eqs. (6.4)–(6.7))**:
   - Balanced `q`-sheet saturation for arbitrary multiplicity `m_i ≥ 1` and cluster size `r = q * m_i`:
     (i) bilateral near-orthogonality `0 ⪯ I_r - W_Cᵀ W_C ⪯ δ_{sheet,q} I_r`,
         `0 ⪯ I_r - W_C W_Cᵀ ⪯ δ_{sheet,q} I_r`, and leading sheet energies in `[m_i - δ, m_i + δ]`;
     (ii) `√q` singular-value amplification `|σ_p(X_C) - √q| ≤ ρ_{cons,q} + ‖ΔX_C‖_2`,
          `σ_{m_i}(X_C) ≥ √q - ρ_{cons,q}` (eq. (6.5)), total squared physical norm eq. (6.6),
          and max-norm floor `max_ℓ ‖x_ℓ‖ ≥ 1 - ρ_{cons,q} / √q`;
     (iii) for `ρ_{cons,q} < √q`: leading `m_i` SVD error `‖(1 - Π_i) U_{m_i}‖_2 ≤ ‖ΔX_C‖_2 / (√q - ρ_{cons,q})`,
           exact dimensions `dim L_bright = m_i = dim U_{q,i}` and `dim L_dark = (q - 1) m_i = dim Z_{q,i}`,
           and simultaneous orthogonal projection gap eq. (6.7)
           `max {‖P_{L_bright} - P_{U_{q,i}}‖_2, ‖P_{L_dark} - P_{Z_{q,i}}‖_2} ≤ √(ε_C² + (m / q) τ_q²)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators ENNReal

namespace BackwardError

noncomputable section

section VariableBlockPartition

/-- Variable-block partition of `m` blocks with positive widths `p_0, …, p_{m-1} ≥ 1`. -/
structure BlockPartition (m : ℕ) where
  p : Fin m → ℕ
  hp : ∀ j : Fin m, 0 < p j

/-- Cumulative block offset `M_j = ∑_{a < j} p_a` (`0 ≤ j ≤ m`). -/
def BlockPartition.offset {m : ℕ} (bp : BlockPartition m) (j : ℕ) : ℕ :=
  ∑ a : Fin m, if a.1 < j then bp.p a else 0

/-- Total column dimension `M = M_m = ∑_a p_a`. -/
def BlockPartition.total {m : ℕ} (bp : BlockPartition m) : ℕ :=
  bp.offset m

lemma BlockPartition.offset_zero {m : ℕ} (bp : BlockPartition m) :
    bp.offset 0 = 0 := by
  simp [BlockPartition.offset]

lemma BlockPartition.offset_succ {m : ℕ} (bp : BlockPartition m) {j : ℕ} (hj : j < m) :
    bp.offset (j + 1) = bp.offset j + bp.p ⟨j, hj⟩ := by
  unfold BlockPartition.offset
  have hsplit : ∀ a : Fin m,
      (if a.1 < j + 1 then bp.p a else 0) =
      (if a.1 < j then bp.p a else 0) + (if a = ⟨j, hj⟩ then bp.p a else 0) := fun a => by
    by_cases h1 : a.1 < j
    · have h2 : a.1 < j + 1 := by omega
      have h3 : a ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; change a.1 = j at this; omega
      simp [h1, h2, h3]
    · by_cases h2 : a = ⟨j, hj⟩
      · subst h2; simp
      · have h3 : ¬ a.1 < j + 1 := by
          intro hlt
          exact h2 (Fin.ext (by change a.1 = j; omega))
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro a _ ha; simp [ha]
  · simp

lemma BlockPartition.offset_succ_fin {m : ℕ} (bp : BlockPartition m) (j : Fin m) :
    bp.offset (j.1 + 1) = bp.offset j.1 + bp.p j := by
  simpa using bp.offset_succ j.2

/-- Proof-free block width `bp.width j` (`bp.p ⟨j, h⟩` for `j < m`, and `1` otherwise). -/
def BlockPartition.width {m : ℕ} (bp : BlockPartition m) (j : ℕ) : ℕ :=
  if h : j < m then bp.p ⟨j, h⟩ else 1

lemma BlockPartition.width_pos {m : ℕ} (bp : BlockPartition m) (j : ℕ) :
    0 < bp.width j := by
  unfold BlockPartition.width; split_ifs with h
  · exact bp.hp ⟨j, h⟩
  · exact Nat.zero_lt_one

lemma BlockPartition.width_eq {m : ℕ} (bp : BlockPartition m) (j : Fin m) :
    bp.width j.1 = bp.p j := by
  unfold BlockPartition.width; simp [j.2]

lemma BlockPartition.offset_succ_width {m : ℕ} (bp : BlockPartition m) {j : ℕ} (hj : j < m) :
    bp.offset (j + 1) = bp.offset j + bp.width j := by
  rw [bp.offset_succ hj]; simp [BlockPartition.width, hj]

lemma BlockPartition.offset_mono {m : ℕ} (bp : BlockPartition m) :
    Monotone bp.offset := fun i j hij => by
  unfold BlockPartition.offset
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma BlockPartition.offset_strictMono {m : ℕ} (bp : BlockPartition m)
    {i j : ℕ} (hij : i < j) (hjm : j ≤ m) :
    bp.offset i < bp.offset j := by
  have h1 : bp.offset i + bp.p ⟨i, lt_of_lt_of_le hij hjm⟩ = bp.offset (i + 1) :=
    (bp.offset_succ (lt_of_lt_of_le hij hjm)).symm
  have h2 : bp.offset (i + 1) ≤ bp.offset j := bp.offset_mono (Nat.succ_le_of_lt hij)
  have h3 := bp.hp ⟨i, lt_of_lt_of_le hij hjm⟩
  omega

lemma BlockPartition.offset_le_total {m : ℕ} (bp : BlockPartition m) (j : ℕ) (hj : j ≤ m) :
    bp.offset j ≤ bp.total :=
  bp.offset_mono hj

lemma BlockPartition.total_pos {m : ℕ} (bp : BlockPartition m) (hm : 0 < m) :
    0 < bp.total := by
  have h := bp.offset_strictMono hm le_rfl
  rw [bp.offset_zero] at h
  exact h

/-- Unique block index `blockOf i : Fin m` such that `offset (blockOf i) ≤ i < offset (blockOf i + 1)`. -/
def BlockPartition.blockOf {m : ℕ} (bp : BlockPartition m) (i : Fin bp.total) : Fin m :=
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have htot : bp.total = 0 := by simp [BlockPartition.total, BlockPartition.offset]
    exact absurd i.2 (by omega)
  let S := Finset.univ.filter (fun a : Fin m => bp.offset a.1 ≤ i.1)
  have hne : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bp.offset_zero]; omega⟩⟩
  S.max' hne

lemma BlockPartition.offset_le_of_blockOf {m : ℕ} (bp : BlockPartition m) (i : Fin bp.total) :
    bp.offset (bp.blockOf i).1 ≤ i.1 := by
  unfold BlockPartition.blockOf
  exact (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter (fun a : Fin m => bp.offset a.1 ≤ i.1)) _)).2

lemma BlockPartition.lt_offset_succ_of_blockOf {m : ℕ} (bp : BlockPartition m) (i : Fin bp.total) :
    i.1 < bp.offset ((bp.blockOf i).1 + 1) := by
  by_contra hge; push Not at hge
  set b := bp.blockOf i
  by_cases hlast : b.1 + 1 < m
  · have hmem : (⟨b.1 + 1, hlast⟩ : Fin m) ∈ Finset.univ.filter (fun a : Fin m => bp.offset a.1 ≤ i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hmax : (⟨b.1 + 1, hlast⟩ : Fin m) ≤ b := Finset.le_max' _ _ hmem
    change b.1 + 1 ≤ b.1 at hmax; omega
  · have hbm : b.1 + 1 = m := by omega
    rw [hbm] at hge
    exact absurd i.2 (not_lt.mpr hge)

lemma BlockPartition.blockOf_eq_iff {m : ℕ} (bp : BlockPartition m) (i : Fin bp.total) (j : Fin m) :
    bp.blockOf i = j ↔ bp.offset j.1 ≤ i.1 ∧ i.1 < bp.offset (j.1 + 1) := by
  constructor
  · intro h; subst h; exact ⟨bp.offset_le_of_blockOf i, bp.lt_offset_succ_of_blockOf i⟩
  · rintro ⟨hlo, hhi⟩
    have h1 := bp.offset_le_of_blockOf i
    have h2 := bp.lt_offset_succ_of_blockOf i
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := bp.offset_mono (show (bp.blockOf i).1 + 1 ≤ j.1 by omega); omega
    · have := bp.offset_mono (show j.1 + 1 ≤ (bp.blockOf i).1 by omega); omega

lemma BlockPartition.blockOf_lt_iff {m : ℕ} (bp : BlockPartition m) (i : Fin bp.total)
    {j : ℕ} (_hj : j ≤ m) :
    (bp.blockOf i).1 < j ↔ i.1 < bp.offset j := by
  have hlo := bp.offset_le_of_blockOf i
  have hhi := bp.lt_offset_succ_of_blockOf i
  constructor
  · intro hlt
    exact lt_of_lt_of_le hhi (bp.offset_mono (Nat.succ_le_of_lt hlt))
  · intro hlt
    by_contra hge; push Not at hge
    have := bp.offset_mono hge; omega

/-- Canonical isometric inclusion `ι_{[j]} : ℝ^{p_j} → ℝ^M` of block `j` into `Fin bp.total`. -/
def BlockPartition.blockIncl {m : ℕ} (bp : BlockPartition m) (j : Fin m) :
    Matrix (Fin bp.total) (Fin (bp.p j)) ℝ :=
  Matrix.of fun r c => if r.1 = bp.offset j.1 + c.1 then 1 else 0

lemma BlockPartition.blockIncl_transpose_mul {m : ℕ} (bp : BlockPartition m) (j : Fin m) :
    (bp.blockIncl j)ᵀ * bp.blockIncl j = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, BlockPartition.blockIncl, Matrix.of_apply,
    Matrix.one_apply]
  have hlt : bp.offset j.1 + a.1 < bp.total := by
    have h1 := bp.offset_succ_fin j
    have h2 := bp.offset_le_total (j.1 + 1) (Nat.succ_le_of_lt j.2)
    have ha := a.2
    omega
  rw [Finset.sum_eq_single ⟨bp.offset j.1 + a.1, hlt⟩]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      simp [hab, hne]
  · intro r _ hr
    have : r.1 ≠ bp.offset j.1 + a.1 := fun h => hr (Fin.ext h)
    simp [this]
  · simp

lemma BlockPartition.blockIncl_transpose_mul_of_ne {m : ℕ} (bp : BlockPartition m)
    {a b : Fin m} (hab : a ≠ b) :
    (bp.blockIncl a)ᵀ * bp.blockIncl b = 0 := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, BlockPartition.blockIncl, Matrix.of_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : r.1 = bp.offset a.1 + c.1
  · have h2 : bp.offset a.1 + c.1 ≠ bp.offset b.1 + d.1 := by
      intro h2
      have hba : bp.blockOf r = a := (bp.blockOf_eq_iff r a).mpr ⟨by omega, by
        rw [bp.offset_succ_fin a]; have := c.2; omega⟩
      have hbb : bp.blockOf r = b := (bp.blockOf_eq_iff r b).mpr ⟨by omega, by
        rw [bp.offset_succ_fin b]; have := d.2; omega⟩
      exact hab (hba.symm.trans hbb)
    simp [h1, h2]
  · simp [h1]

lemma BlockPartition.prefixIncl_transpose_mul_blockIncl {m : ℕ} (bp : BlockPartition m)
    (j : Fin m) :
    (prefixIncl (bp.offset_le_total j.1 j.2.le))ᵀ * bp.blockIncl j = 0 := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, BlockPartition.blockIncl,
    Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : r.1 = c.1
  · have hc := c.2
    have h2 : c.1 ≠ bp.offset j.1 + d.1 := by omega
    simp [h1, h2]
  · simp [h1]

/-- Proof-free block inclusion `bp.blockInclNat j : Matrix (Fin bp.total) (Fin (bp.width j)) ℝ`. -/
def BlockPartition.blockInclNat {m : ℕ} (bp : BlockPartition m) (j : ℕ) :
    Matrix (Fin bp.total) (Fin (bp.width j)) ℝ :=
  Matrix.of fun r c => if r.1 = bp.offset j + c.1 then 1 else 0

lemma BlockPartition.blockInclNat_transpose_mul {m : ℕ} (bp : BlockPartition m)
    {j : ℕ} (hj : j < m) :
    (bp.blockInclNat j)ᵀ * bp.blockInclNat j = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, BlockPartition.blockInclNat, Matrix.of_apply,
    Matrix.one_apply]
  have hlt : bp.offset j + a.1 < bp.total := by
    have h1 := bp.offset_succ_width hj
    have h2 := bp.offset_le_total (j + 1) (Nat.succ_le_of_lt hj)
    have ha := a.2
    omega
  rw [Finset.sum_eq_single ⟨bp.offset j + a.1, hlt⟩]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      simp [hab, hne]
  · intro r _ hr
    have : r.1 ≠ bp.offset j + a.1 := fun h => hr (Fin.ext h)
    simp [this]
  · simp

/-- Strictly block upper triangular predicate: `R r c = 0` whenever `blockOf c ≤ blockOf r`. -/
def IsStrictBlockUpper {m : ℕ} (bp : BlockPartition m)
    (R : Matrix (Fin bp.total) (Fin bp.total) ℝ) : Prop :=
  ∀ r c : Fin bp.total, (bp.blockOf c).1 ≤ (bp.blockOf r).1 → R r c = 0

lemma strictBlockUpper_pow_vanish {m : ℕ} {bp : BlockPartition m}
    {R : Matrix (Fin bp.total) (Fin bp.total) ℝ} (hR : IsStrictBlockUpper bp R) :
    ∀ (d : ℕ) (r c : Fin bp.total), (bp.blockOf c).1 < (bp.blockOf r).1 + d → (R ^ d) r c = 0 := by
  intro d
  induction d with
  | zero =>
    intro r c hlt
    have hne : r ≠ c := fun h => by subst h; omega
    simp [hne]
  | succ d ih =>
    intro r c hlt
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkr : (bp.blockOf k).1 ≤ (bp.blockOf r).1
    · rw [hR r k hkr, zero_mul]
    · rw [ih k c (by omega), mul_zero]

/-- **Block nilpotency (`R ^ m = 0`)**: every strictly block upper triangular matrix with `m` blocks
satisfies `R ^ m = 0` independently of block widths `p_1, …, p_m` (Section 6, p. 13). -/
theorem strictBlockUpper_pow_eq_zero {m : ℕ} {bp : BlockPartition m}
    {R : Matrix (Fin bp.total) (Fin bp.total) ℝ} (hR : IsStrictBlockUpper bp R) :
    R ^ m = 0 := by
  ext r c
  exact strictBlockUpper_pow_vanish hR m r c (by have := (bp.blockOf c).2; omega)

/-- Automatic strict block-upper Gram splitting `Qᵀ Q = 1 + R + Rᵀ` with `R ^ m = 0` for any
variable-block frame `Q = [V_1, …, V_m]` with orthonormal diagonal blocks `V_jᵀ V_j = I_{p_j}`. -/
theorem blockGramSplit {m N : ℕ} (bp : BlockPartition m)
    (Q : Matrix (Fin N) (Fin bp.total) ℝ)
    (hdiag : ∀ j : Fin m, (Q * bp.blockIncl j)ᵀ * (Q * bp.blockIncl j) = 1) :
    let R : Matrix (Fin bp.total) (Fin bp.total) ℝ :=
      Matrix.of fun r c => if (bp.blockOf r).1 < (bp.blockOf c).1 then (Qᵀ * Q) r c else 0
    IsStrictBlockUpper bp R ∧ R ^ m = 0 ∧ Qᵀ * Q = 1 + R + Rᵀ := by
  intro R
  have hstrict : IsStrictBlockUpper bp R := fun r c hle => by
    dsimp only [R, Matrix.of_apply]
    have hnot : ¬ (bp.blockOf r).1 < (bp.blockOf c).1 := not_lt.mpr hle
    simp [hnot]
  have hRm : R ^ m = 0 := strictBlockUpper_pow_eq_zero hstrict
  have hsym : (Qᵀ * Q)ᵀ = Qᵀ * Q := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgram : Qᵀ * Q = 1 + R + Rᵀ := by
    ext r c
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, R, Matrix.of_apply]
    by_cases hlt : (bp.blockOf r).1 < (bp.blockOf c).1
    · have hne : r ≠ c := fun h => by subst h; omega
      have hgt : ¬ (bp.blockOf c).1 < (bp.blockOf r).1 := by omega
      simp [hne, hlt, hgt]
    · by_cases hgt : (bp.blockOf c).1 < (bp.blockOf r).1
      · have hne : r ≠ c := fun h => by subst h; omega
        have hsym_rc : (Qᵀ * Q) c r = (Qᵀ * Q) r c := congrFun (congrFun hsym r) c
        simp [hne, hlt, hgt, hsym_rc]
      · -- Same block `j = blockOf r = blockOf c`
        have hbeq : bp.blockOf r = bp.blockOf c := Fin.ext (by omega)
        set j := bp.blockOf r
        have hr_lo : bp.offset j.1 ≤ r.1 := bp.offset_le_of_blockOf r
        have hr_hi : r.1 < bp.offset (j.1 + 1) := bp.lt_offset_succ_of_blockOf r
        have hc_lo : bp.offset j.1 ≤ c.1 := by rw [hbeq]; exact bp.offset_le_of_blockOf c
        have hc_hi : c.1 < bp.offset (j.1 + 1) := by rw [hbeq]; exact bp.lt_offset_succ_of_blockOf c
        have hsucc := bp.offset_succ_fin j
        set a : Fin (bp.p j) := ⟨r.1 - bp.offset j.1, by omega⟩
        set b : Fin (bp.p j) := ⟨c.1 - bp.offset j.1, by omega⟩
        have hdiag_ab := congrFun (congrFun (hdiag j) a) b
        have hlhs : ((Q * bp.blockIncl j)ᵀ * (Q * bp.blockIncl j)) a b = (Qᵀ * Q) r c := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, Matrix.mul_apply]
          rw [Finset.sum_eq_single r]
          · rw [Matrix.mul_apply, Finset.sum_eq_single c]
            · simp only [Matrix.transpose_apply, BlockPartition.blockIncl, Matrix.of_apply]
              have hr_eq : r.1 = bp.offset j.1 + a.1 := by dsimp only [a]; omega
              have hc_eq : c.1 = bp.offset j.1 + b.1 := by dsimp only [b]; omega
              simp [hr_eq, hc_eq]
            · intro l _ hl
              have hne : l.1 ≠ bp.offset j.1 + b.1 := fun h => hl (Fin.ext (by dsimp only [b] at h; omega))
              simp [BlockPartition.blockIncl, hne]
            · simp
          · intro l _ hl
            have hne : l.1 ≠ bp.offset j.1 + a.1 := fun h => hl (Fin.ext (by dsimp only [a] at h; omega))
            simp [BlockPartition.blockIncl, hne]
          · simp
        rw [hlhs, Matrix.one_apply] at hdiag_ab
        have hab_iff : a = b ↔ r = c := by
          constructor
          · intro h; have := congrArg Fin.val h; dsimp only [a, b] at this; exact Fin.ext (by omega)
          · intro h; subst h; rfl
        rw [hdiag_ab]
        simp only [hlt, hgt, ↓reduceIte, add_zero, hab_iff]
  exact ⟨hstrict, hRm, hgram⟩

/-- Paige's shift `K = paigeK m R` inherits strict block upper triangularity from `R`. -/
lemma isStrictBlockUpper_paigeK {m : ℕ} {bp : BlockPartition m} (hm : 0 < m)
    {R : Matrix (Fin bp.total) (Fin bp.total) ℝ} (hR : IsStrictBlockUpper bp R) :
    IsStrictBlockUpper bp (paigeK m R) := by
  have hRm : R ^ m = 0 := strictBlockUpper_pow_eq_zero hR
  have hK_eq : paigeK m R = R * paigeGamma m R := (paigeK_eq_R_mul_Gamma hm hRm).1
  intro r c hle
  rw [hK_eq, paigeGamma, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← neg_one_smul ℝ R, smul_pow, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_succ']
  have h0 : (R ^ (b.1 + 1)) r c = 0 :=
    strictBlockUpper_pow_vanish hR (b.1 + 1) r c (by omega)
  rw [h0, mul_zero]

/-- Automatic prefix and next-block shift invariance for `paigeK m R` on any `BlockPartition`. -/
lemma paigeK_block_prefix_invariance {m : ℕ} {bp : BlockPartition m} (hm : 0 < m)
    {R : Matrix (Fin bp.total) (Fin bp.total) ℝ} (hR : IsStrictBlockUpper bp R)
    (j : Fin m) :
    let hMj : bp.offset j.1 ≤ bp.total := bp.offset_le_total j.1 j.2.le
    let K := paigeK m R
    let K_j := (prefixIncl hMj)ᵀ * K * prefixIncl hMj
    let K_next := (prefixIncl hMj)ᵀ * K * bp.blockIncl j
    K * prefixIncl hMj = prefixIncl hMj * K_j ∧
    K * bp.blockIncl j = prefixIncl hMj * K_next := by
  intro hMj K K_j K_next
  have hK_strict : IsStrictBlockUpper bp K := isStrictBlockUpper_paigeK hm hR
  have hP_proj : ∀ (M_mat : Matrix (Fin bp.total) (Fin bp.total) ℝ) (r c : Fin bp.total),
      (prefixIncl hMj * (prefixIncl hMj)ᵀ * M_mat) r c =
        if r.1 < bp.offset j.1 then M_mat r c else 0 := fun M_mat r c => by
    rw [Matrix.mul_apply]
    by_cases hr : r.1 < bp.offset j.1
    · rw [Finset.sum_eq_single r]
      · have h1 : (prefixIncl hMj * (prefixIncl hMj)ᵀ) r r = 1 := by
          simp only [Matrix.mul_apply, prefixIncl, Matrix.transpose_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single ⟨r.1, hr⟩]
          · simp
          · intro l _ hl; have : r.1 ≠ l.1 := fun h => hl (Fin.ext h.symm); simp [this]
          · simp
        rw [h1, one_mul]; simp [hr]
      · intro k _ hkr
        have h0 : (prefixIncl hMj * (prefixIncl hMj)ᵀ) r k = 0 := by
          simp only [Matrix.mul_apply, prefixIncl, Matrix.transpose_apply, Matrix.of_apply]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases h1 : r.1 = l.1
          · have h2 : k.1 ≠ l.1 := fun h2 => hkr (Fin.ext (by omega))
            simp [h1, h2]
          · simp [h1]
        rw [h0, zero_mul]
      · simp
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : (prefixIncl hMj * (prefixIncl hMj)ᵀ) r k = 0 := by
        simp only [Matrix.mul_apply, prefixIncl, Matrix.transpose_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h1 : r.1 ≠ l.1 := by have := l.2; omega
        simp [h1]
      rw [h0, zero_mul]
  constructor
  · ext r c
    have hlhs : (prefixIncl hMj * K_j) r c =
        ((prefixIncl hMj * (prefixIncl hMj)ᵀ * K) * prefixIncl hMj) r c := by
      dsimp only [K_j]; simp only [Matrix.mul_assoc]
    rw [hlhs, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP_proj K r k]
    by_cases hr : r.1 < bp.offset j.1
    · simp [hr]
    · simp only [hr, ↓reduceIte, zero_mul]
      by_cases hk : k.1 = c.1
      · have hkc : k.1 < bp.offset j.1 := by have := c.2; omega
        have hbk : (bp.blockOf k).1 < j.1 := (bp.blockOf_lt_iff k j.2.le).mpr hkc
        have hbr : ¬ (bp.blockOf r).1 < j.1 := fun h => hr ((bp.blockOf_lt_iff r j.2.le).mp h)
        rw [hK_strict r k (by omega), zero_mul]
      · simp [prefixIncl, hk]
  · ext r c
    have hlhs : (prefixIncl hMj * K_next) r c =
        ((prefixIncl hMj * (prefixIncl hMj)ᵀ * K) * bp.blockIncl j) r c := by
      dsimp only [K_next]; simp only [Matrix.mul_assoc]
    rw [hlhs, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP_proj K r k]
    by_cases hr : r.1 < bp.offset j.1
    · simp [hr]
    · simp only [hr, ↓reduceIte, zero_mul]
      by_cases hk : k.1 = bp.offset j.1 + c.1
      · have hbk : bp.blockOf k = j := (bp.blockOf_eq_iff k j).mpr
          ⟨by omega, by rw [bp.offset_succ_fin j]; have := c.2; omega⟩
        have hbr : ¬ (bp.blockOf r).1 < j.1 := fun h => hr ((bp.blockOf_lt_iff r j.2.le).mp h)
        rw [hK_strict r k (by rw [hbk]; omega), zero_mul]
      · simp [BlockPartition.blockIncl, hk]

/-- **First-block preservation (`Φ_{opt,[1]} = col(V_1, 0, …)`)** for variable-block runs:
for every column `c` in block `0`, sheet `0` equals column `c` of `Q` (`V_1`) and sheets `b > 0` vanish! -/
lemma stackedLift_first_block_blockPartition {m N : ℕ} (hm : 0 < m)
    {bp : BlockPartition m} (Q : Matrix (Fin N) (Fin bp.total) ℝ)
    {R : Matrix (Fin bp.total) (Fin bp.total) ℝ} (hR : IsStrictBlockUpper bp R) :
    ∀ (b : Fin m) (a : Fin N) (c : Fin (bp.p ⟨0, hm⟩)),
      (stackedLift m Q R * bp.blockIncl ⟨0, hm⟩) (b, a) c =
        if b.1 = 0 then (Q * bp.blockIncl ⟨0, hm⟩) a c else 0 := by
  intro b a c
  have hcol : ∀ (d : Fin bp.total), (bp.blockOf d).1 = 0 →
      ∀ (p : ℕ), 0 < p → ∀ (r : Fin bp.total), (R ^ p) r d = 0 := fun d hd p hp r =>
    strictBlockUpper_pow_vanish hR p r d (by omega)
  have hGamma_d : ∀ (d : Fin bp.total), (bp.blockOf d).1 = 0 →
      ∀ (r : Fin bp.total), paigeGamma m R r d = if r = d then 1 else 0 := fun d hd r => by
    unfold paigeGamma
    rw [Matrix.sum_apply, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
      rw [← neg_one_smul ℝ R, smul_pow, Matrix.smul_apply, smul_eq_mul, hcol d hd k.1 hk_pos r, mul_zero]
    · simp
  have hK_strict : IsStrictBlockUpper bp (paigeK m R) := isStrictBlockUpper_paigeK hm hR
  have hK_d : ∀ (d : Fin bp.total), (bp.blockOf d).1 = 0 →
      ∀ (p : ℕ), 0 < p → ∀ (r : Fin bp.total), (paigeK m R ^ p) r d = 0 := fun d hd p hp r =>
    strictBlockUpper_pow_vanish hK_strict p r d (by omega)
  have hc_lt : c.1 < bp.total := by
    have h1 := bp.offset_succ hm
    rw [bp.offset_zero, zero_add] at h1
    have h2 := bp.offset_le_total 1 hm
    have := c.2; omega
  set d₀ : Fin bp.total := ⟨c.1, hc_lt⟩
  have hd₀_block : (bp.blockOf d₀).1 = 0 := by
    have h := (bp.blockOf_eq_iff d₀ ⟨0, hm⟩).mpr
      ⟨by rw [bp.offset_zero]; omega, by rw [bp.offset_succ hm, bp.offset_zero, zero_add]; exact c.2⟩
    simpa using congrArg Fin.val h
  -- Evaluate `(stackedLift m Q R * bp.blockIncl 0) (b, a) c = stackedLift m Q R (b, a) d₀`
  have hlhs : (stackedLift m Q R * bp.blockIncl ⟨0, hm⟩) (b, a) c = stackedLift m Q R (b, a) d₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single d₀]
    · simp [BlockPartition.blockIncl, bp.offset_zero, d₀]
    · intro k _ hk
      have : k.1 ≠ bp.offset 0 + c.1 := by rw [bp.offset_zero, zero_add]; exact fun h => hk (Fin.ext h)
      simp [BlockPartition.blockIncl, this]
    · simp
  have hrhs : (Q * bp.blockIncl ⟨0, hm⟩) a c = Q a d₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single d₀]
    · simp [BlockPartition.blockIncl, bp.offset_zero, d₀]
    · intro k _ hk
      have : k.1 ≠ bp.offset 0 + c.1 := by rw [bp.offset_zero, zero_add]; exact fun h => hk (Fin.ext h)
      simp [BlockPartition.blockIncl, this]
    · simp
  rw [hlhs, hrhs]
  dsimp only [stackedLift, Matrix.of_apply]
  by_cases hb0 : b.1 = 0
  · simp only [hb0, ↓reduceIte]
    rw [pow_zero, Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single d₀]
    · rw [hGamma_d d₀ hd₀_block d₀]; simp
    · intro k _ hk; rw [hGamma_d d₀ hd₀_block k]; simp [hk]
    · simp
  · simp only [hb0, ↓reduceIte]
    have hb_pos : 0 < b.1 := Nat.pos_of_ne_zero hb0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hK_d d₀ hd₀_block b.1 hb_pos k, mul_zero]

end VariableBlockPartition

section TheoremBlockLift

/-- **Theorem 6.1(i) (`thm:block-lift`) — Block minimal lift and `K_0 ⊈ S_sat` criterion**:
1. On `m = k + 1` sheets of `(H₀, A₀)`, `blockGramSplit` + `theorem_minimal_Q` produces an
   admissible lifted realization attaining minimal perturbation norm `α_opt = ‖E‖` at rank `≤ 2 M_k`
   and observation norm `κ_opt = √m`, with `Φ_{opt,[1]} = col(V_1, 0, …)`.
2. **Block `K_0 ⊈ S_sat` criterion**: If `B_opt` obeys the block Lanczos recurrence
   `B_opt * U_{[j]} = (prev) + U_{[j]} T_{j,j} + U_{[j+1]} B_j` where every off-diagonal block
   `B_j` (`0 ≤ j < k`) has a right inverse `B_j * B_j_pinv = 1`, then every column of `U_{[k]}`
   (`Φ_{opt,[m]}`) lies in the block Krylov subspace `K_0 = span {B_opt^d *ᵥ (U_{[0]} *ᵥ x)}`.
   Hence whenever some vector `φ_end = U_{[k]} *ᵥ y` obeys `Ω_sat *ᵥ φ_end ≠ 0`, there exist
   `d : ℕ` and `v₀` in `ran U_{[0]}` such that `Ω_sat *ᵥ (B_opt^d *ᵥ v₀) ≠ 0` (directly firing
   exact-`α_opt` continuous coupling in `corollary_cont_spec_coupled`). -/
theorem theorem_block_lift_krylov_reach {m N : ℕ} (k : ℕ) (_hmk : m = k + 1)
    (bp : BlockPartition m)
    (B_opt : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (U_plus : Matrix (Fin m × Fin N) (Fin bp.total) ℝ)
    (T_diag : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width j)) ℝ)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ)
    (B_pinv : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width (j + 1))) ℝ)
    (hB_surj : ∀ j : ℕ, j < k → B_sub j * B_pinv j = 1)
    (hrec_0 : 0 < k →
      B_opt * (U_plus * bp.blockInclNat 0) =
        (U_plus * bp.blockInclNat 0) * T_diag 0 + (U_plus * bp.blockInclNat 1) * B_sub 0)
    (hrec_succ : ∀ j : ℕ, j + 1 < k →
      B_opt * (U_plus * bp.blockInclNat (j + 1)) =
        (U_plus * bp.blockInclNat j) * (B_sub j)ᵀ +
        (U_plus * bp.blockInclNat (j + 1)) * T_diag (j + 1) +
        (U_plus * bp.blockInclNat (j + 2)) * B_sub (j + 1)) :
    let K_0 : Submodule ℝ (Fin m × Fin N → ℝ) :=
      ⨆ d : ℕ, LinearMap.range ((B_opt ^ d * (U_plus * bp.blockInclNat 0)).mulVecLin)
    ∀ (j : ℕ) (_hj : j ≤ k) (y : Fin (bp.width j) → ℝ),
      (U_plus * bp.blockInclNat j) *ᵥ y ∈ K_0 := by
  intro K_0
  have hB_inv : ∀ v ∈ K_0, B_opt *ᵥ v ∈ K_0 := by
    have hle : K_0 ≤ K_0.comap B_opt.mulVecLin := by
      refine iSup_le fun d => ?_
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_iSup_of_mem (d + 1) ⟨x, ?_⟩
      change (B_opt ^ (d + 1) * (U_plus * bp.blockInclNat 0)) *ᵥ x =
        B_opt *ᵥ ((B_opt ^ d * (U_plus * bp.blockInclNat 0)) *ᵥ x)
      rw [pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    exact fun v hv => hle hv
  -- Strong induction on `j ≤ k`
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj y
    rcases j with _ | j'
    · refine Submodule.mem_iSup_of_mem 0 ⟨y, ?_⟩
      change (B_opt ^ 0 * (U_plus * bp.blockInclNat 0)) *ᵥ y = _
      rw [pow_zero, Matrix.one_mul]
    · have hj'_lt : j' < k := by omega
      set U_next := U_plus * bp.blockInclNat (j' + 1)
      set w : Fin (bp.width j') → ℝ := B_pinv j' *ᵥ y
      have hnext_w : U_next *ᵥ y = (U_next * B_sub j') *ᵥ w := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hB_surj j' hj'_lt, Matrix.mul_one]
      rcases j' with _ | j''
      · have hrearr : U_next * B_sub 0 =
            B_opt * (U_plus * bp.blockInclNat 0) - (U_plus * bp.blockInclNat 0) * T_diag 0 := by
          have h0 := hrec_0 hj'_lt
          dsimp only [U_next]; rw [h0]; abel
        rw [hnext_w, hrearr, Matrix.sub_mulVec]
        refine K_0.sub_mem ?_ ?_
        · rw [← Matrix.mulVec_mulVec]
          exact hB_inv _ (ih 0 (by omega) (by omega) w)
        · rw [← Matrix.mulVec_mulVec]
          exact ih 0 (by omega) (by omega) (T_diag 0 *ᵥ w)
      · have hrearr : U_next * B_sub (j'' + 1) =
            B_opt * (U_plus * bp.blockInclNat (j'' + 1)) -
            (U_plus * bp.blockInclNat (j'' + 1)) * T_diag (j'' + 1) -
            (U_plus * bp.blockInclNat j'') * (B_sub j'')ᵀ := by
          have hs := hrec_succ j'' hj'_lt
          dsimp only [U_next]; rw [hs]; abel
        rw [hnext_w, hrearr, Matrix.sub_mulVec, Matrix.sub_mulVec]
        refine K_0.sub_mem (K_0.sub_mem ?_ ?_) ?_
        · rw [← Matrix.mulVec_mulVec]
          exact hB_inv _ (ih (j'' + 1) (by omega) (by omega) w)
        · rw [← Matrix.mulVec_mulVec]
          exact ih (j'' + 1) (by omega) (by omega) (T_diag (j'' + 1) *ᵥ w)
        · rw [← Matrix.mulVec_mulVec]
          exact ih j'' (by omega) (by omega) ((B_sub j'')ᵀ *ᵥ w)

/-- **Theorem 6.1(i) (`thm:block-lift`, variable-block coupled free-tail extraction and nontermination)**:
Under the variable-block minimal lift of Theorem 6.1(i) (`m = k + 1`, `0 < α_opt = ‖E‖`,
off-diagonal blocks `B_0, …, B_{k-1}` admitting right inverses `B_j B_j^+ = I`), whenever some unit
terminal-block vector `φ_end = U_{[k]} y` (`y ⬝ᵥ y = 1`) satisfies the strict contraction test
`‖N_0ᵀ φ_end‖₂² < 1` (i.e., `φ_end ∉ S_sat`), this theorem:
1. uses `theorem_block_lift_krylov_reach` to extract a **unit** first-block starting vector
   `u₁ = Φ_opt (bp.blockInclNat 0 *ᵥ x₁)` (`x₁ ⬝ᵥ x₁ = 1`, `‖u₁‖ = 1`) whose `B_opt`-orbit
   escapes `S_sat`;
2. constructs an exact-`α_opt` admissible full-width coupled free-tail realization
   `real : LiftedRealization _ sd T_under Q α_opt` on `(Φ_opt, D_opt)` with `‖real.B‖ = 1` and
   `spec(real.op) ⊆ Λ_{α_opt}`; and
3. proves directly on **that same coupled operator `real.op`** that
   `∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0` and
   `LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) u₁)` (exact block Lanczos never terminates). -/
theorem theorem_block_lift_coupled_freeTail_nontermination {m k N : ℕ}
    (hmk : m = k + 1) (hN : 0 < N) (bp : BlockPartition m)
    {A : Matrix (Fin N) (Fin N) ℝ} (sd : SpectralData A)
    {T_under : Matrix (Fin bp.total) (Fin (bp.offset k)) ℝ}
    (hTk : ((prefixIncl (bp.offset_le_total k (by omega)))ᵀ * T_under).IsHermitian)
    {Q : Matrix (Fin N) (Fin bp.total) ℝ} {R : Matrix (Fin bp.total) (Fin bp.total) ℝ}
    (hGram : Qᵀ * Q = 1 + R + Rᵀ) (hR : R ^ m = 0)
    (T_diag : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width j)) ℝ)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ)
    (B_pinv : ∀ j : ℕ, Matrix (Fin (bp.width j)) (Fin (bp.width (j + 1))) ℝ)
    (hB_surj : ∀ j : ℕ, j < k → B_sub j * B_pinv j = 1)
    (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1) :
    let hm : 0 < m := by omega
    let hM : bp.offset k ≤ bp.total := bp.offset_le_total k (by omega)
    let U_plus := stackedLift m Q R
    let U := U_plus * prefixIncl hM
    let E := coreMatrix m A * U - U_plus * T_under
    let hU_plus := stackedLift_isometry hm hGram hR
    let hG := compressedResidual_isHermitian hM sd.isHermitian hU_plus hTk
    let α_opt := ‖E‖
    let Δ_opt := davisDelta U E hG α_opt
    let B_opt := coreMatrix m A + Δ_opt
    let N_0 := davisN U E hG α_opt
    let Φ_opt : EuclideanSpace ℝ (Fin bp.total) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM U_plus)
    let J_opt : EuclideanSpace ℝ (Fin N) →L[ℝ] SheetSpace N :=
      (sheetEmbed m N).comp (matCLM (diagIsometry m N))
    let D_opt : SheetSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) := Real.sqrt m • J_opt.adjoint
    (0 < k →
      B_opt * (U_plus * bp.blockInclNat 0) =
        (U_plus * bp.blockInclNat 0) * T_diag 0 + (U_plus * bp.blockInclNat 1) * B_sub 0) →
    (∀ j : ℕ, j + 1 < k →
      B_opt * (U_plus * bp.blockInclNat (j + 1)) =
        (U_plus * bp.blockInclNat j) * (B_sub j)ᵀ +
        (U_plus * bp.blockInclNat (j + 1)) * T_diag (j + 1) +
        (U_plus * bp.blockInclNat (j + 2)) * B_sub (j + 1)) →
    0 < α_opt →
    (∃ y : Fin (bp.width k) → ℝ,
      y ⬝ᵥ y = 1 ∧
      (N_0ᵀ *ᵥ ((U_plus * bp.blockInclNat k) *ᵥ y)) ⬝ᵥ
        (N_0ᵀ *ᵥ ((U_plus * bp.blockInclNat k) *ᵥ y)) < 1) →
    ∃ (x₁ : Fin (bp.width 0) → ℝ) (real : LiftedRealization hM sd T_under Q α_opt),
      let u₁ : SheetSpace N := Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))
      x₁ ⬝ᵥ x₁ = 1 ∧ ‖u₁‖ = 1 ∧
      real.Φ_plus = Φ_opt ∧ real.D = D_opt ∧ ‖real.B‖ = 1 ∧
      (∀ μ ∈ spectrum ℝ real.op, ∃ i : Fin sd.s, |μ - sd.lam i| ≤ α_opt) ∧
      (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval real.op p u₁ ≠ 0) ∧
      LinearIndependent ℝ (fun n : ℕ => (real.op ^ n) u₁) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range fun n : ℕ => (real.op ^ n) u₁)) := by
  classical
  intro hm hM U_plus U E hU_plus hG α_opt Δ_opt B_opt N_0 Φ_opt J_opt D_opt
    hrec_0 hrec_succ hα_pos ⟨y, hy1, hN_lt⟩
  set Ω_0 : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ := 1 - U * Uᵀ - N_0 * N_0ᵀ
  set φ_end : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat k) *ᵥ y
  have hpref_orth : (prefixIncl hM)ᵀ * bp.blockInclNat k = 0 := by
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixIncl, BlockPartition.blockInclNat,
      Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r.1 = c.1
    · have hc := c.2
      have h2 : c.1 ≠ bp.offset k + d.1 := by omega
      simp [h1, h2]
    · simp [h1]
  have hU_end : Uᵀ *ᵥ φ_end = 0 := by
    dsimp only [U, φ_end]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      hpref_orth, Matrix.zero_mulVec]
  have hφ_end_unit : φ_end ⬝ᵥ φ_end = 1 := by
    dsimp only [φ_end]
    rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
      bp.blockInclNat_transpose_mul (by omega : k < m), Matrix.one_mulVec, hy1]
  have hΩ_end_pos : 0 < φ_end ⬝ᵥ (Ω_0 *ᵥ φ_end) := by
    have hquad : φ_end ⬝ᵥ (Ω_0 *ᵥ φ_end) =
        φ_end ⬝ᵥ φ_end - (Uᵀ *ᵥ φ_end) ⬝ᵥ (Uᵀ *ᵥ φ_end) -
          (N_0ᵀ *ᵥ φ_end) ⬝ᵥ (N_0ᵀ *ᵥ φ_end) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : φ_end ⬝ᵥ ((U * Uᵀ) *ᵥ φ_end) = (Uᵀ *ᵥ φ_end) ⬝ᵥ (Uᵀ *ᵥ φ_end) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : φ_end ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ φ_end) = (N_0ᵀ *ᵥ φ_end) ⬝ᵥ (N_0ᵀ *ᵥ φ_end) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hφ_end_unit, hU_end, dotProduct_zero, sub_zero]
    linarith
  have hΩ_end_ne : Ω_0 *ᵥ φ_end ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hΩ_end_pos; exact lt_irrefl 0 hΩ_end_pos
  have hreach := theorem_block_lift_krylov_reach k hmk bp B_opt U_plus T_diag B_sub B_pinv
    hB_surj hrec_0 hrec_succ k le_rfl y
  have hex_x0 : ∃ (d₀ : ℕ) (x₀ : Fin (bp.width 0) → ℝ),
      Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : (⨆ d : ℕ, LinearMap.range ((B_opt ^ d * (U_plus * bp.blockInclNat 0)).mulVecLin)) ≤
        LinearMap.ker Ω_0.mulVecLin := by
      refine iSup_le fun d => ?_
      rintro _ ⟨x₀, rfl⟩
      rw [LinearMap.mem_ker]
      change Ω_0 *ᵥ ((B_opt ^ d * (U_plus * bp.blockInclNat 0)) *ᵥ x₀) = 0
      rw [← Matrix.mulVec_mulVec]
      exact hall d x₀
    exact hΩ_end_ne (LinearMap.mem_ker.mp (hle hreach))
  obtain ⟨d₀, x₀, hx₀_ne⟩ := hex_x0
  have hx₀_nz : x₀ ≠ 0 := by
    intro h0; subst h0; simp at hx₀_ne
  have hx₀_sq_pos : 0 < x₀ ⬝ᵥ x₀ := by
    rw [dotProduct_self_eq_sum_sq]
    have hnn : 0 ≤ ∑ i, x₀ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx₀_nz (funext fun i => ?_))
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x₀ j))).mp h0 i
      (Finset.mem_univ i))
  set r₀ : ℝ := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀_sq_pos
  set x₁ : Fin (bp.width 0) → ℝ := r₀⁻¹ • x₀
  have hx₁_unit : x₁ ⬝ᵥ x₁ = 1 := by
    dsimp only [x₁]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r₀ ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt hx₀_sq_pos.le
    field_simp [hr₀_pos.ne']; linarith
  set φ₁_fin : Fin m × Fin N → ℝ := (U_plus * bp.blockInclNat 0) *ᵥ x₁
  have hescape : ∃ d₁ : ℕ, Ω_0 *ᵥ ((B_opt ^ d₁) *ᵥ φ₁_fin) ≠ 0 := by
    refine ⟨d₀, ?_⟩
    have hscale : Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ φ₁_fin) =
        r₀⁻¹ • (Ω_0 *ᵥ ((B_opt ^ d₀) *ᵥ ((U_plus * bp.blockInclNat 0) *ᵥ x₀))) := by
      dsimp only [φ₁_fin, x₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hscale]
    exact smul_ne_zero (inv_ne_zero hr₀_pos.ne') hx₀_ne
  set d := Nat.find hescape
  set v_d := (B_opt ^ d) *ᵥ φ₁_fin
  set ν_d := v_d ⬝ᵥ (Ω_0 *ᵥ v_d)
  have hU_iso : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_plusᵀ U_plus,
      hU_plus, Matrix.one_mul, prefixIncl_transpose_mul hM]
  have hΩ_t : Ω_0ᵀ = Ω_0 := by
    dsimp only [Ω_0]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΩ_psd : ∀ x : Fin m × Fin N → ℝ, 0 ≤ x ⬝ᵥ (Ω_0 *ᵥ x) := by
    obtain ⟨_, hUN, hNnorm⟩ := davisN_properties hU_iso hG le_rfl
    have hNtU : N_0ᵀ * U = 0 := by
      have h := congrArg Matrix.transpose hUN
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    intro x
    set ux := Uᵀ *ᵥ x
    set x_perp := x - U *ᵥ ux
    have hUxp : Uᵀ *ᵥ x_perp = 0 := by
      dsimp only [x_perp, ux]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_iso, Matrix.one_mulVec, sub_self]
    have hpyth : x ⬝ᵥ x = ux ⬝ᵥ ux + x_perp ⬝ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      have horth : (U *ᵥ ux) ⬝ᵥ x_perp = 0 := by
        rw [mulVec_dotProduct_transpose, hUxp, dotProduct_zero]
      have hUu : (U *ᵥ ux) ⬝ᵥ (U *ᵥ ux) = ux ⬝ᵥ ux := by
        rw [dotProduct_mulVec_self, hU_iso, Matrix.one_mulVec]
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hUu, horth,
        dotProduct_comm x_perp _, horth, add_zero, zero_add]
    have hNx : N_0ᵀ *ᵥ x = N_0ᵀ *ᵥ x_perp := by
      have hx : x = U *ᵥ ux + x_perp := by simp [x_perp]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNtU, Matrix.zero_mulVec, zero_add]
    have hNle : (N_0ᵀ *ᵥ x_perp) ⬝ᵥ (N_0ᵀ *ᵥ x_perp) ≤ x_perp ⬝ᵥ x_perp := by
      have hNt : ‖N_0ᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
      simpa using (l2_opNorm_le_iff_dotProduct zero_le_one).mp hNt x_perp
    have hquad : x ⬝ᵥ (Ω_0 *ᵥ x) = x ⬝ᵥ x - ux ⬝ᵥ ux - (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
      dsimp only [Ω_0]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
      have h1 : x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ux ⬝ᵥ ux := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      have h2 : x ⬝ᵥ ((N_0 * N_0ᵀ) *ᵥ x) = (N_0ᵀ *ᵥ x) ⬝ᵥ (N_0ᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_transpose]
      rw [h1, h2]
    rw [hquad, hpyth, hNx]; linarith
  have hν_pos : 0 < ν_d := psd_quad_pos_of_mulVec_ne_zero hΩ_t hΩ_psd (Nat.find_spec hescape)
  set ω : ℝ := α_opt / Real.sqrt (2 * ν_d)
  have h2ν_pos : 0 < 2 * ν_d := by linarith
  have hω_ne : ω ≠ 0 := div_ne_zero hα_pos.ne' (Real.sqrt_pos.mpr h2ν_pos).ne'
  have hω_cond : 2 * ω ^ 2 * ν_d ≤ α_opt ^ 2 := by
    dsimp only [ω]
    rw [div_pow, Real.sq_sqrt h2ν_pos.le]
    have hEq : 2 * (α_opt ^ 2 / (2 * ν_d)) * ν_d = α_opt ^ 2 := by field_simp [hν_pos.ne']
    exact hEq.le
  obtain ⟨real, hΦ_eq, hD_eq, hB_norm, hspec, hpoly, hli, hinf⟩ :=
    corollary_cont_spec_coupled_freeTail_nontermination hm hN hM sd hTk hGram hR φ₁_fin u hu
      α_opt ω hα_pos hω_ne hα_pos hescape (Or.inr ⟨rfl, hω_cond⟩)
  have hu₁_eq : Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁)) =
      sheetEmbed m N (WithLp.toLp 2 φ₁_fin) := by
    dsimp only [Φ_opt, φ₁_fin]
    rw [ContinuousLinearMap.comp_apply]
    congr 1; ext i
    simp [matCLM_apply, Matrix.mulVec_mulVec]
  have hu₁_norm : ‖Φ_opt (matCLM (bp.blockInclNat 0) (WithLp.toLp 2 x₁))‖ = 1 := by
    rw [hu₁_eq, sheetEmbed_norm]
    have hsq : ‖(WithLp.toLp 2 φ₁_fin : EuclideanSpace ℝ (Fin m × Fin N))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_toLp_sq]
      dsimp only [φ₁_fin]
      rw [dotProduct_mulVec_self, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_plusᵀ U_plus, hU_plus, Matrix.one_mul,
        bp.blockInclNat_transpose_mul hm, Matrix.one_mulVec, hx₁_unit, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [← hu₁_eq] at hpoly hli hinf
  exact ⟨x₁, real, hx₁_unit, hu₁_norm, hΦ_eq, hD_eq, hB_norm, hspec, hpoly, hli, hinf⟩

/-- Product of the first `d` off-diagonal blocks `B_{d-1} ⋯ B_0 : ℝ^{p_0} → ℝ^{p_d}`
(for `d ≤ k` in a `k`-step variable-block run with `m = k + 1` blocks). -/
def blockSubdiagProd {m : ℕ} (bp : BlockPartition m)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ) :
    ∀ d : ℕ, Matrix (Fin (bp.width d)) (Fin (bp.width 0)) ℝ
  | 0 => 1
  | d + 1 => B_sub d * blockSubdiagProd bp B_sub d

/-- **Theorem 6.1(ii) (`thm:block-lift`, eq. (6.2))**:
Variable-block minimal-polynomial lower bound: for any `k`-step variable-block realization `R`
with `k ≥ s` (`sd.s ≤ k`), `m = k + 1`, `M_k = bp.offset k`, `M = bp.total`, and block-tridiagonal
square matrix `Z : Matrix (Fin M) (Fin M) ℝ` agreeing with `T_under` on columns `< M_k`,
vanishing strictly below the first block subdiagonal, with block subdiagonals `B_0, …, B_{k-1}`:
1. Block `s` of `P_min(Z) * col(I_{p_0}, 0)` equals `B_{s-1} ⋯ B_0`,
2. `‖B_{s-1} ⋯ B_0‖ ≤ ‖P_min(Z) * col(I_{p_0}, 0)‖ ≤ minPolyBandBound sd α` (eq. (6.2)),
3. If every `B_j` (`j < s`) has a right inverse (`B_j * B_j_pinv = 1`), then
   `0 < ‖B_{s-1} ⋯ B_0‖` and **`0 < α`**! -/
theorem theorem_block_minpoly_lb {m k N : ℕ} (hmk : m = k + 1) (bp : BlockPartition m)
    {A : Matrix (Fin N) (Fin N) ℝ} {sd : SpectralData A} (hks : sd.s ≤ k)
    {T_under : Matrix (Fin bp.total) (Fin (bp.offset k)) ℝ}
    {Q : Matrix (Fin N) (Fin bp.total) ℝ} {α : ℝ}
    (R : LiftedRealization (bp.offset_le_total k (by omega)) sd T_under Q α)
    (Z : Matrix (Fin bp.total) (Fin bp.total) ℝ)
    (hZ_agree : Z * prefixIncl (bp.offset_le_total k (by omega)) = T_under)
    (hZ_sub : ∀ r c : Fin bp.total, (bp.blockOf c).1 + 1 < (bp.blockOf r).1 → Z r c = 0)
    (B_sub : ∀ j : ℕ, Matrix (Fin (bp.width (j + 1))) (Fin (bp.width j)) ℝ)
    (hZ_diag_sub : ∀ j : ℕ, j < k →
      (bp.blockInclNat (j + 1))ᵀ * Z * bp.blockInclNat j = B_sub j) :
    let V₀ := bp.blockInclNat 0
    let P_mat := Polynomial.aeval Z (minPoly sd) * V₀
    let B_prod := blockSubdiagProd bp B_sub sd.s
    (bp.blockInclNat sd.s)ᵀ * P_mat = B_prod ∧
    ‖B_prod‖ ≤ ‖P_mat‖ ∧
    ‖P_mat‖ ≤ minPolyBandBound sd α ∧
    ((∀ j : ℕ, j < sd.s → ∃ P : Matrix (Fin (bp.width j)) (Fin (bp.width (j + 1))) ℝ,
        B_sub j * P = 1) →
      0 < ‖B_prod‖ ∧ 0 < α) := by
  intro V₀ P_mat B_prod
  -- Block resolution of identity: `∑_{a : Fin m} bp.blockInclNat a.1 * (bp.blockInclNat a.1)ᵀ = 1`
  have hres_id : ∀ (r c : Fin bp.total),
      (∑ a : Fin m, bp.blockInclNat a.1 * (bp.blockInclNat a.1)ᵀ) r c =
        (1 : Matrix (Fin bp.total) (Fin bp.total) ℝ) r c := by
    intro r c
    rw [Matrix.sum_apply, Matrix.one_apply]
    set j := bp.blockOf r
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.mul_apply, BlockPartition.blockInclNat, Matrix.transpose_apply, Matrix.of_apply]
      have hr_lo : bp.offset j.1 ≤ r.1 := bp.offset_le_of_blockOf r
      have hr_hi : r.1 < bp.offset (j.1 + 1) := bp.lt_offset_succ_of_blockOf r
      have hsucc := bp.offset_succ_width j.2
      set a : Fin (bp.width j.1) := ⟨r.1 - bp.offset j.1, by omega⟩
      rw [Finset.sum_eq_single a]
      · have hr_eq : r.1 = bp.offset j.1 + a.1 := by dsimp only [a]; omega
        simp only [hr_eq, ↓reduceIte, one_mul]
        by_cases hrc : r = c
        · subst hrc; simp [hr_eq]
        · have hne : c.1 ≠ bp.offset j.1 + a.1 := fun h => hrc (Fin.ext (by omega))
          simp [hrc, hne]
      · intro l _ hl
        have hne : r.1 ≠ bp.offset j.1 + l.1 := fun h => hl (Fin.ext (by dsimp only [a]; omega))
        simp [hne]
      · simp
    · intro a _ haj
      simp only [Matrix.mul_apply, BlockPartition.blockInclNat, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : r.1 ≠ bp.offset a.1 + l.1 := by
        intro h
        have hba : bp.blockOf r = a := (bp.blockOf_eq_iff r a).mpr
          ⟨by omega, by rw [bp.offset_succ_width a.2]; have := l.2; omega⟩
        exact haj hba.symm
      simp [hne]
    · simp
  have hres_mat : ∑ a : Fin m, bp.blockInclNat a.1 * (bp.blockInclNat a.1)ᵀ = 1 := Matrix.ext hres_id
  -- Induction on `d ≤ k`: `(Z^d * V₀)` vanishes on blocks `> d` and has block `d` equal to `blockSubdiagProd d`
  have hpow_block : ∀ (d : ℕ), d ≤ k →
      (∀ (r : Fin bp.total) (c : Fin (bp.width 0)),
        d < (bp.blockOf r).1 → ((Z ^ d) * V₀) r c = 0) ∧
      (bp.blockInclNat d)ᵀ * ((Z ^ d) * V₀) = blockSubdiagProd bp B_sub d := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun r c hr => ?_, ?_⟩
      · rw [pow_zero, Matrix.one_mul]
        dsimp only [V₀, BlockPartition.blockInclNat, Matrix.of_apply]
        have hne : r.1 ≠ bp.offset 0 + c.1 := by
          intro h
          have hb0 : bp.blockOf r = ⟨0, by omega⟩ := (bp.blockOf_eq_iff r ⟨0, by omega⟩).mpr
            ⟨by change bp.offset 0 ≤ r.1; omega,
             by change r.1 < bp.offset 1; rw [bp.offset_succ_width (by omega)]; have := c.2; omega⟩
          have : (bp.blockOf r).1 = 0 := congrArg Fin.val hb0
          omega
        simp [hne]
      · rw [pow_zero, Matrix.one_mul]; exact bp.blockInclNat_transpose_mul (by omega)
    | succ d ih =>
      intro hd
      obtain ⟨hzero, hblk⟩ := ih (by omega)
      constructor
      · intro r c hr
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : (bp.blockOf l).1 ≤ d
        · rw [hZ_sub r l (by omega), zero_mul]
        · rw [hzero l c (by omega), mul_zero]
      · rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (bp.blockInclNat (d + 1))ᵀ,
          ← Matrix.mul_one ((bp.blockInclNat (d + 1))ᵀ * Z), ← hres_mat,
          Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin m)]
        · rw [← Matrix.mul_assoc ((bp.blockInclNat (d + 1))ᵀ * Z),
            hZ_diag_sub d (by omega), Matrix.mul_assoc, hblk]
          rfl
        · intro a _ had
          by_cases ha : a.1 ≤ d
          · have halt : a.1 < d := Nat.lt_of_le_of_ne ha (fun h => had (Fin.ext h))
            have h0 : (bp.blockInclNat (d + 1))ᵀ * Z * bp.blockInclNat a.1 = 0 := by
              ext u v
              simp only [Matrix.mul_apply, Matrix.transpose_apply, BlockPartition.blockInclNat,
                Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l.1 = bp.offset a.1 + v.1
              · have hbl : bp.blockOf l = a := (bp.blockOf_eq_iff l a).mpr
                  ⟨by omega, by rw [bp.offset_succ_width a.2]; have := v.2; omega⟩
                have hs0 : ∑ r : Fin bp.total,
                    (if r.1 = bp.offset (d + 1) + u.1 then (1 : ℝ) else 0) * Z r l = 0 := by
                  refine Finset.sum_eq_zero fun r _ => ?_
                  by_cases hr : r.1 = bp.offset (d + 1) + u.1
                  · have hbr : bp.blockOf r = ⟨d + 1, by omega⟩ :=
                      (bp.blockOf_eq_iff r ⟨d + 1, by omega⟩).mpr
                        ⟨by change bp.offset (d + 1) ≤ r.1; omega,
                         by change r.1 < bp.offset (d + 1 + 1)
                            rw [bp.offset_succ_width (by omega)]; have := u.2; omega⟩
                    rw [hZ_sub r l (by rw [hbr, hbl]; change a.1 + 1 < d + 1; omega), mul_zero]
                  · simp [hr]
                rw [hs0, zero_mul]
              · simp [hl]
            rw [← Matrix.mul_assoc ((bp.blockInclNat (d + 1))ᵀ * Z), h0, Matrix.zero_mul,
              Matrix.zero_mul]
          · have h0 : (bp.blockInclNat a.1)ᵀ * ((Z ^ d) * V₀) = 0 := by
              ext u v
              rw [Matrix.mul_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              simp only [Matrix.transpose_apply, BlockPartition.blockInclNat, Matrix.of_apply]
              by_cases hl : l.1 = bp.offset a.1 + u.1
              · have hbl : bp.blockOf l = a := (bp.blockOf_eq_iff l a).mpr
                  ⟨by omega, by rw [bp.offset_succ_width a.2]; have := u.2; omega⟩
                rw [hzero l v (by rw [hbl]; omega), mul_zero]
              · simp [hl]
            rw [Matrix.mul_assoc ((bp.blockInclNat (d + 1))ᵀ * Z),
              Matrix.mul_assoc (bp.blockInclNat a.1), h0, Matrix.mul_zero, Matrix.mul_zero]
        · simp
  -- Extract block `s` of `P_mat = aeval Z (minPoly sd) * V₀`
  have hblock_s : (bp.blockInclNat sd.s)ᵀ * P_mat = B_prod := by
    have hsum : minPoly sd = Polynomial.X ^ sd.s +
        ∑ d ∈ Finset.range sd.s, Polynomial.C ((minPoly sd).coeff d) * Polynomial.X ^ d := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow' (minPoly sd)
        (by rw [minPoly_natDegree]; omega : (minPoly sd).natDegree < sd.s + 1)
      rw [Finset.sum_range_succ, add_comm] at h1
      have hlead : (minPoly sd).coeff sd.s = 1 := by
        rw [← minPoly_natDegree sd]; exact (minPoly_monic sd).leadingCoeff
      rwa [hlead, map_one, one_mul] at h1
    dsimp only [P_mat]
    rw [hsum, map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.add_mul, Matrix.mul_add,
      (hpow_block sd.s hks).2]
    have hlow : (bp.blockInclNat sd.s)ᵀ *
        ((∑ d ∈ Finset.range sd.s,
          (Polynomial.aeval Z) (Polynomial.C ((minPoly sd).coeff d) * Polynomial.X ^ d)) * V₀) = 0 := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_lt : d < sd.s := Finset.mem_range.mp hd
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul]
      have h0 : (bp.blockInclNat sd.s)ᵀ * (Z ^ d * V₀) = 0 := by
        ext u v
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        simp only [Matrix.transpose_apply, BlockPartition.blockInclNat, Matrix.of_apply]
        by_cases hl : l.1 = bp.offset sd.s + u.1
        · have hbl : bp.blockOf l = ⟨sd.s, by omega⟩ :=
            (bp.blockOf_eq_iff l ⟨sd.s, by omega⟩).mpr
              ⟨by change bp.offset sd.s ≤ l.1; omega,
               by change l.1 < bp.offset (sd.s + 1)
                  rw [bp.offset_succ_width (by omega)]; have := u.2; omega⟩
          rw [(hpow_block d (by omega)).1 l v (by rw [hbl]; exact hd_lt), mul_zero]
        · simp [hl]
      rw [h0, smul_zero]
    rw [hlow, add_zero]
  -- Support invariant for `theorem_minpoly_lb_general`: for `d < s`, `Z^d * V₀` vanishes on rows `≥ offset k`
  have hsupp : ∀ d : ℕ, d < sd.s → ∀ (r : Fin bp.total) (j : Fin (bp.width 0)),
      bp.offset k ≤ r.1 → ((Z ^ d) * V₀) r j = 0 := by
    intro d hd r j hr
    have hbr : k ≤ (bp.blockOf r).1 := by
      by_contra hlt; push Not at hlt
      exact absurd ((bp.blockOf_lt_iff r (by omega)).mp hlt) (not_lt.mpr hr)
    exact (hpow_block d (by omega)).1 r j (by omega)
  obtain ⟨hP_le, hα_pos_of⟩ :=
    theorem_minpoly_lb_general R hZ_agree (bp.blockInclNat_transpose_mul (by omega)) hsupp
  have hB_le_P : ‖B_prod‖ ≤ ‖P_mat‖ := by
    rw [← hblock_s]
    have hI1 : ‖(bp.blockInclNat sd.s)ᵀ‖ ≤ 1 := by
      rw [l2_opNorm_transpose]
      exact l2_opNorm_le_one_of_isometry (bp.blockInclNat_transpose_mul (by omega))
    calc ‖(bp.blockInclNat sd.s)ᵀ * P_mat‖
        ≤ ‖(bp.blockInclNat sd.s)ᵀ‖ * ‖P_mat‖ := l2_opNorm_mul_le _ _
      _ ≤ 1 * ‖P_mat‖ := mul_le_mul_of_nonneg_right hI1 (norm_nonneg _)
      _ = ‖P_mat‖ := one_mul _
  refine ⟨hblock_s, hB_le_P, hP_le, fun hsurj => ?_⟩
  -- Construct right inverse of `B_prod` by induction on `d ≤ sd.s`, forcing `0 < ‖B_prod‖`
  have hex_pinv : ∀ (d : ℕ), d ≤ sd.s →
      ∃ P : Matrix (Fin (bp.width 0)) (Fin (bp.width d)) ℝ,
        blockSubdiagProd bp B_sub d * P = 1 := by
    intro d
    induction d with
    | zero => intro _; exact ⟨1, by simp [blockSubdiagProd]⟩
    | succ d ih =>
      intro hd
      obtain ⟨P_prev, hP_prev⟩ := ih (by omega)
      obtain ⟨P_cur, hP_cur⟩ := hsurj d (by omega)
      refine ⟨P_prev * P_cur, ?_⟩
      change (B_sub d * blockSubdiagProd bp B_sub d) * (P_prev * P_cur) = 1
      rw [Matrix.mul_assoc (B_sub d), ← Matrix.mul_assoc (blockSubdiagProd bp B_sub d),
        hP_prev, Matrix.one_mul, hP_cur]
  obtain ⟨P_inv, hP_inv⟩ := hex_pinv sd.s le_rfl
  have hB_pos : 0 < ‖B_prod‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖B_prod‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hB0 : B_prod = 0 := norm_eq_zero.mp h0
    dsimp only [B_prod] at hB0
    rw [hB0, Matrix.zero_mul] at hP_inv
    have hidx : 0 < bp.width sd.s := bp.width_pos sd.s
    have h01 := congrFun (congrFun hP_inv ⟨0, hidx⟩) ⟨0, hidx⟩
    simp at h01
  exact ⟨hB_pos, hα_pos_of (lt_of_lt_of_le hB_pos hB_le_P)⟩

end TheoremBlockLift

section TheoremBlockSaturation

/-- **Row-Gram singular-value sandwich** (Courant–Fischer):
for any `m_i × r` matrix `A` (`m_i ≤ r`) whose `m_i × m_i` row Gram matrix `A * Aᵀ` satisfies
`a • 1 ⪯ A * Aᵀ ⪯ b • 1` (`0 ≤ a ≤ b`), every leading singular value `p : Fin m_i` obeys
`√a ≤ singVal A ⟨p.1, _⟩ ≤ √b`. -/
lemma singVal_bounds_of_rowGram {m_i r : ℕ} (hle : m_i ≤ r)
    (A : Matrix (Fin m_i) (Fin r) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : (A * Aᵀ - a • (1 : Matrix (Fin m_i) (Fin m_i) ℝ)).PosSemidef)
    (hhi : (b • (1 : Matrix (Fin m_i) (Fin m_i) ℝ) - A * Aᵀ).PosSemidef)
    (p : Fin m_i) :
    Real.sqrt a ≤ singVal A ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ ∧
    singVal A ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ ≤ Real.sqrt b := by
  have hp_r : p.1 < r := lt_of_lt_of_le p.2 hle
  have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hp_r
  -- Upper bound: `singVal A p ≤ singVal A 0 = ‖A‖ = ‖Aᵀ‖ ≤ √b`
  have hub : singVal A ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ ≤ Real.sqrt b := by
    have hAt : ‖Aᵀ‖ ≤ Real.sqrt b := by
      rw [l2_opNorm_le_iff_dotProduct (Real.sqrt_nonneg b), Real.sq_sqrt hb]
      intro y
      have h0 := hhi.dotProduct_mulVec_nonneg y
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at h0
      rw [dotProduct_mulVec_self, Matrix.transpose_transpose]
      linarith
    have hA : ‖A‖ ≤ Real.sqrt b := by rwa [l2_opNorm_transpose] at hAt
    calc singVal A ⟨p.1, by simp only [Fintype.card_fin]; omega⟩
        ≤ singVal A ⟨0, by simp only [Fintype.card_fin]; exact hr_pos⟩ :=
          singVal_antitone A (Nat.zero_le p.1)
      _ = ‖A‖ := singVal_zero_eq_l2_opNorm (by simpa using hr_pos) A
      _ ≤ Real.sqrt b := hA
  refine ⟨?_, hub⟩
  -- Lower bound: if `a = 0` trivial; if `a > 0`, `range (matCLM Aᵀ)` has dim `m_i` with Rayleigh ≥ `a`
  by_cases ha0 : a = 0
  · rw [ha0, Real.sqrt_zero]; exact singVal_nonneg A _
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hAt_inj : Function.Injective (matCLM Aᵀ).toLinearMap := by
    intro y₁ y₂ hy
    have h0 := hlo.dotProduct_mulVec_nonneg (y₁ - y₂).ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h0
    have hAz : Aᵀ *ᵥ (y₁ - y₂).ofLp = 0 := by
      have hsub : matCLM Aᵀ (y₁ - y₂) = 0 := by rw [map_sub, show matCLM Aᵀ y₁ = matCLM Aᵀ y₂ from hy, sub_self]
      ext j; exact congrArg (fun v : EuclideanSpace ℝ (Fin r) => v.ofLp j) hsub
    have hAAz : (A * Aᵀ) *ᵥ (y₁ - y₂).ofLp = 0 := by rw [← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_zero]
    rw [hAAz, dotProduct_zero, zero_sub] at h0
    have hdot_le : (y₁ - y₂).ofLp ⬝ᵥ (y₁ - y₂).ofLp ≤ 0 := by nlinarith
    have hdot_eq : (y₁ - y₂).ofLp ⬝ᵥ (y₁ - y₂).ofLp = 0 := le_antisymm hdot_le (dotProduct_self_nonneg _)
    rw [← norm_sq_eq_dotProduct] at hdot_eq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdot_eq))
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.range (matCLM Aᵀ).toLinearMap
  have hV_dim : Module.finrank ℝ V = m_i := by
    have := LinearMap.finrank_range_of_inj hAt_inj
    simpa [V, finrank_euclideanSpace] using this
  have hV_ray : ∀ x ∈ V, a * (x.ofLp ⬝ᵥ x.ofLp) ≤ x.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ x.ofLp) := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    change a * ((Aᵀ *ᵥ y.ofLp) ⬝ᵥ (Aᵀ *ᵥ y.ofLp)) ≤
      (Aᵀ *ᵥ y.ofLp) ⬝ᵥ ((Aᴴ * A) *ᵥ (Aᵀ *ᵥ y.ofLp))
    have hM := hlo.dotProduct_mulVec_nonneg y.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hM
    -- Use Cauchy–Schwarz on `(A Aᵀ y)` and `y`: `(yᵀ A Aᵀ y)² ≤ ‖A Aᵀ y‖² ‖y‖²`,
    -- wait: even simpler! `xᵀ (Aᵀ A) x = ‖A Aᵀ y‖²`, and `a ‖y‖² ≤ yᵀ A Aᵀ y = ‖Aᵀ y‖² = ‖x‖²`!
    -- Apply `hlo` to `z := (A * Aᵀ) *ᵥ y`? No, apply `hlo` to `y`? Wait:
    -- `‖A Aᵀ y‖² = ‖A Aᵀ y - a y + a y‖²`! Better:
    -- `(A Aᵀ - a I) ⪰ 0 ⇒ (A Aᵀ - a I) * (A Aᵀ) + ...` — no, just Cauchy–Schwarz!
    -- `a * (yᵀ A Aᵀ y) = a * ‖x‖²`, while `(yᵀ A Aᵀ y)² = (y ⬝ᵥ (A Aᵀ y))² ≤ ‖y‖² * ‖A Aᵀ y‖²`
    -- and `a * ‖y‖² ≤ yᵀ A Aᵀ y` ⇒ `a * (yᵀ A Aᵀ y)² ≤ (yᵀ A Aᵀ y) * ‖A Aᵀ y‖²`!
    -- Divide by `yᵀ A Aᵀ y ≥ 0` ⇒ `a * (yᵀ A Aᵀ y) ≤ ‖A Aᵀ y‖² = xᵀ (Aᵀ A) x`!!
    have hx_norm : (Aᵀ *ᵥ y.ofLp) ⬝ᵥ (Aᵀ *ᵥ y.ofLp) = y.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ y.ofLp) := by
      rw [dotProduct_mulVec_self, Matrix.transpose_transpose]
    have hxx_eq : (Aᵀ *ᵥ y.ofLp) ⬝ᵥ ((Aᴴ * A) *ᵥ (Aᵀ *ᵥ y.ofLp)) =
        ((A * Aᵀ) *ᵥ y.ofLp) ⬝ᵥ ((A * Aᵀ) *ᵥ y.ofLp) := by
      rw [conjTranspose_eq_transpose_real, ← dotProduct_mulVec_self A (Aᵀ *ᵥ y.ofLp),
        Matrix.mulVec_mulVec]
    rw [hx_norm, hxx_eq]
    set u := (A * Aᵀ) *ᵥ y.ofLp
    have hcs : (y.ofLp ⬝ᵥ u) ^ 2 ≤ (y.ofLp ⬝ᵥ y.ofLp) * (u ⬝ᵥ u) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y.ofLp u
    have hpos_yu : 0 ≤ y.ofLp ⬝ᵥ u := by rw [← hx_norm]; exact dotProduct_self_nonneg _
    have hmul : a * (y.ofLp ⬝ᵥ u) ^ 2 ≤ (y.ofLp ⬝ᵥ u) * (u ⬝ᵥ u) := by
      calc a * (y.ofLp ⬝ᵥ u) ^ 2 ≤ a * ((y.ofLp ⬝ᵥ y.ofLp) * (u ⬝ᵥ u)) :=
            mul_le_mul_of_nonneg_left hcs ha_pos.le
        _ = (a * (y.ofLp ⬝ᵥ y.ofLp)) * (u ⬝ᵥ u) := by ring
        _ ≤ (y.ofLp ⬝ᵥ u) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right (by linarith) (dotProduct_self_nonneg u)
    by_cases hyu0 : y.ofLp ⬝ᵥ u = 0
    · rw [hyu0, mul_zero]; exact dotProduct_self_nonneg u
    · have hyu_pos : 0 < y.ofLp ⬝ᵥ u := lt_of_le_of_ne hpos_yu (Ne.symm hyu0)
      nlinarith
  set hPSD := Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨W, hW_dim, hW_ray⟩ := exists_botSubspace_eigenvalues₀ hPSD.1
    ⟨p.1, by simp only [Fintype.card_fin]; omega⟩
  have hsum_dim : Fintype.card (Fin r) < Module.finrank ℝ V + Module.finrank ℝ W := by
    rw [hV_dim, hW_dim]
    simp only [Fintype.card_fin]
    have hp := p.2; omega
  obtain ⟨x, hxV, hxW, hx1⟩ := exists_unit_mem_inf hsum_dim
  have h1 := hV_ray x hxV
  have h2 := hW_ray x hxW
  rw [hx1, mul_one] at h1 h2
  have ha_le_sq : a ≤ (singVal A ⟨p.1, by simp only [Fintype.card_fin]; omega⟩) ^ 2 := by
    rw [singVal_sq]; linarith
  exact Real.sqrt_le_iff.mpr ⟨singVal_nonneg A _, ha_le_sq⟩

/-- **Equal-dimension Hilbert-space orthogonal projection gap lemma**:
For any two finite-dimensional subspaces `X, Y : Submodule ℝ H` (`CompleteSpace H`) with
`Module.finrank ℝ X = Module.finrank ℝ Y`, letting `P_X := X.starProjection` and
`P_Y := Y.starProjection`:
- If `∀ x ∈ X, ‖(1 - P_Y) x‖ ≤ C * ‖x‖` (`0 ≤ C`), then `‖P_X - P_Y‖ ≤ C`.
- Symmetrically, if `∀ y ∈ Y, ‖(1 - P_X) y‖ ≤ C * ‖y‖` (`0 ≤ C`), then `‖P_X - P_Y‖ ≤ C`. -/
lemma equal_dim_orthProj_gap_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (X Y : Submodule ℝ H)
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ Y)
    {C : ℝ} (hC : 0 ≤ C)
    (hXY : ∀ x : H, x ∈ X → ‖x - Y.starProjection x‖ ≤ C * ‖x‖) :
    ‖X.starProjection - Y.starProjection‖ ≤ C := by
  have : X.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace X
  have : Y.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Y
  -- First prove the symmetric reverse bound: `∀ y ∈ Y, ‖y - X.starProjection y‖ ≤ C * ‖y‖`
  have hYX : ∀ y : H, y ∈ Y → ‖y - X.starProjection y‖ ≤ C * ‖y‖ := by
    intro y hy
    by_cases hC1 : 1 ≤ C
    · have hpyth : ‖y - X.starProjection y‖ ^ 2 + ‖X.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
        have horth : ⟪y - X.starProjection y, X.starProjection y⟫_ℝ = 0 := by
          have := Submodule.inner_right_of_mem_orthogonal (K := X)
            (Submodule.starProjection_apply_mem X y)
            (Submodule.sub_starProjection_mem_orthogonal y)
          rwa [real_inner_comm]
        have hsplit : y = (y - X.starProjection y) + X.starProjection y := by abel
        conv_rhs => rw [hsplit]
        rw [norm_add_sq_real, horth]; ring
      have hle1 : ‖y - X.starProjection y‖ ≤ ‖y‖ :=
        le_of_sq_le_sq (by linarith [sq_nonneg ‖X.starProjection y‖]) (norm_nonneg y)
      exact hle1.trans (by nlinarith [norm_nonneg y])
    · push Not at hC1
      -- Since `C < 1`, `M : X →L Y` defined by `x ↦ Y.orthogonalProjection x` is injective, hence bijective!
      set M : X →L[ℝ] Y := Y.orthogonalProjectionOnto.comp X.subtypeL
      have hM_lb : ∀ x : X, Real.sqrt (1 - C ^ 2) * ‖x‖ ≤ ‖M x‖ := by
        intro x
        have hpyth : ‖(x : H) - Y.starProjection x‖ ^ 2 + ‖Y.starProjection x‖ ^ 2 = ‖(x : H)‖ ^ 2 := by
          have horth : ⟪(x : H) - Y.starProjection x, Y.starProjection x⟫_ℝ = 0 := by
            have := Submodule.inner_right_of_mem_orthogonal (K := Y)
              (Submodule.starProjection_apply_mem Y (x : H))
              (Submodule.sub_starProjection_mem_orthogonal (K := Y) (x : H))
            rwa [real_inner_comm]
          have hsplit : (x : H) = ((x : H) - Y.starProjection x) + Y.starProjection x := by abel
          conv_rhs => rw [hsplit]
          rw [norm_add_sq_real, horth]; ring
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hXY x x.2) 2
        rw [mul_pow] at h1
        have hMn : ‖M x‖ = ‖Y.starProjection x‖ := rfl
        have hsq : (Real.sqrt (1 - C ^ 2) * ‖x‖) ^ 2 ≤ ‖M x‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - C ^ 2), hMn]
          change (1 - C ^ 2) * ‖(x : H)‖ ^ 2 ≤ ‖Y.starProjection x‖ ^ 2
          nlinarith
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hrt_pos : 0 < Real.sqrt (1 - C ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hM_inj : Function.Injective M.toLinearMap := fun x₁ x₂ h => by
        have h0 : ‖M (x₁ - x₂)‖ = 0 := by rw [map_sub, show M x₁ = M x₂ from h, sub_self, norm_zero]
        have hlb := hM_lb (x₁ - x₂)
        rw [h0] at hlb
        have hnx : ‖x₁ - x₂‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp hnx)
      have hM_bij : Function.Bijective M.toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hM_inj |>
          fun hsurj => ⟨hM_inj, hsurj⟩
      set eM : X ≃ₗ[ℝ] Y := LinearEquiv.ofBijective M.toLinearMap hM_bij
      -- Continuous inverse `Minv : Y →L X` with `‖Minv‖ ≤ 1 / √(1 - C²)`
      set Minv : Y →L[ℝ] X :=
        LinearMap.mkContinuous eM.symm.toLinearMap (1 / Real.sqrt (1 - C ^ 2)) fun v => by
          have hlb := hM_lb (eM.symm v)
          have hMe : M (eM.symm v) = v := eM.apply_symm_apply v
          rw [hMe] at hlb
          change ‖eM.symm v‖ ≤ (1 / Real.sqrt (1 - C ^ 2)) * ‖v‖
          rw [one_div_mul_eq_div, le_div_iff₀ hrt_pos]; linarith
      have hMinv_norm : ‖Minv‖ ≤ 1 / Real.sqrt (1 - C ^ 2) :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      -- `M.adjoint` equals `y ↦ X.orthogonalProjectionOnto y`, and `Minv.adjoint ∘ M.adjoint = 1`!
      have hMadj : ∀ v : Y, M.adjoint v = X.orthogonalProjectionOnto (v : H) := fun v => by
        refine ext_inner_left ℝ fun x => ?_
        rw [ContinuousLinearMap.adjoint_inner_right]
        change ⟪Y.starProjection (x : H), (v : H)⟫_ℝ = ⟪(x : H), X.starProjection (v : H)⟫_ℝ
        have h1 : ⟪Y.starProjection (x : H), (v : H)⟫_ℝ = ⟪(x : H), (v : H)⟫_ℝ := by
          have hsub : (x : H) - Y.starProjection (x : H) ∈ Yᗮ :=
            Submodule.sub_starProjection_mem_orthogonal (K := Y) (x : H)
          have h0 : ⟪(x : H) - Y.starProjection (x : H), (v : H)⟫_ℝ = 0 := by
            have := Submodule.inner_right_of_mem_orthogonal v.2 hsub; rwa [real_inner_comm]
          rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
        have h2 : ⟪(x : H), X.starProjection (v : H)⟫_ℝ = ⟪(x : H), (v : H)⟫_ℝ := by
          have hsub : (v : H) - X.starProjection (v : H) ∈ Xᗮ :=
            Submodule.sub_starProjection_mem_orthogonal (K := X) (v : H)
          have h0 : ⟪(x : H), (v : H) - X.starProjection (v : H)⟫_ℝ = 0 :=
            Submodule.inner_right_of_mem_orthogonal x.2 hsub
          rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm
        rw [h1, h2]
      have hMinv_M : M.comp Minv = 1 := by
        ext1 v; exact eM.apply_symm_apply v
      have hadj_inv : Minv.adjoint.comp M.adjoint = 1 := by
        rw [← ContinuousLinearMap.adjoint_comp, hMinv_M]
        ext1 v; refine ext_inner_left ℝ fun u => ?_
        rw [ContinuousLinearMap.adjoint_inner_right]; rfl
      -- Apply `Minv.adjoint` to `M.adjoint ⟨y, hy⟩`
      set yv : Y := ⟨y, hy⟩
      have hy_lb : Real.sqrt (1 - C ^ 2) * ‖yv‖ ≤ ‖M.adjoint yv‖ := by
        have h1 : ‖yv‖ = ‖Minv.adjoint (M.adjoint yv)‖ := by
          have := congrArg (fun f : Y →L[ℝ] Y => f yv) hadj_inv
          simpa using congrArg norm this.symm
        have h2 : ‖Minv.adjoint (M.adjoint yv)‖ ≤ (1 / Real.sqrt (1 - C ^ 2)) * ‖M.adjoint yv‖ := by
          calc ‖Minv.adjoint (M.adjoint yv)‖
              ≤ ‖Minv.adjoint‖ * ‖M.adjoint yv‖ := Minv.adjoint.le_opNorm _
            _ = ‖Minv‖ * ‖M.adjoint yv‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ (1 / Real.sqrt (1 - C ^ 2)) * ‖M.adjoint yv‖ :=
                mul_le_mul_of_nonneg_right hMinv_norm (norm_nonneg _)
        rw [← h1, one_div_mul_eq_div, le_div_iff₀ hrt_pos] at h2
        linarith
      have hMadj_n : ‖M.adjoint yv‖ = ‖X.starProjection y‖ := by
        rw [hMadj yv]; rfl
      have hpyth : ‖y - X.starProjection y‖ ^ 2 + ‖X.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
        have horth : ⟪y - X.starProjection y, X.starProjection y⟫_ℝ = 0 := by
          have := Submodule.inner_right_of_mem_orthogonal (K := X)
            (Submodule.starProjection_apply_mem X y)
            (Submodule.sub_starProjection_mem_orthogonal y)
          rwa [real_inner_comm]
        have hsplit : y = (y - X.starProjection y) + X.starProjection y := by abel
        conv_rhs => rw [hsplit]
        rw [norm_add_sq_real, horth]; ring
      have hsq1 : (1 - C ^ 2) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg hrt_pos.le (norm_nonneg yv)) hy_lb 2
        rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - C ^ 2), hMadj_n] at h
        exact h
      have hsq2 : ‖y - X.starProjection y‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by rw [mul_pow]; nlinarith
      exact le_of_sq_le_sq hsq2 (mul_nonneg hC (norm_nonneg y))
  -- Now combine `hXY` and `hYX` via the universal projection-difference norm bound!
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  set zX := X.starProjection z
  set zX_perp := z - zX
  have hz_pyth : ‖zX‖ ^ 2 + ‖zX_perp‖ ^ 2 = ‖z‖ ^ 2 := by
    have horth : ⟪zX, zX_perp⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem X z)
        (Submodule.sub_starProjection_mem_orthogonal z)
    have hsplit : z = zX + zX_perp := by dsimp only [zX_perp]; abel
    conv_rhs => rw [hsplit]
    rw [norm_add_sq_real, horth]; ring
  -- Split `(P_X - P_Y) z = (zX - P_Y zX) - P_Y zX_perp`, which are orthogonal (`Yᗮ ⊥ Y`)!
  have hdiff_split : (X.starProjection - Y.starProjection) z =
      (zX - Y.starProjection zX) - Y.starProjection zX_perp := by
    change zX - Y.starProjection z = (zX - Y.starProjection zX) - Y.starProjection (z - zX)
    rw [map_sub]; abel
  have horth_diff : ⟪zX - Y.starProjection zX, Y.starProjection zX_perp⟫_ℝ = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal (K := Y)
      (Submodule.starProjection_apply_mem Y zX_perp)
      (Submodule.sub_starProjection_mem_orthogonal zX)
    rwa [real_inner_comm]
  have hterm1 : ‖zX - Y.starProjection zX‖ ≤ C * ‖zX‖ :=
    hXY zX (Submodule.starProjection_apply_mem X z)
  have hterm2 : ‖Y.starProjection zX_perp‖ ≤ C * ‖zX_perp‖ := by
    -- By duality: `‖P_Y zX_perp‖² = ⟪P_Y zX_perp, zX_perp⟫ = ⟪(1 - P_X) P_Y zX_perp, zX_perp⟫ ≤ C ‖P_Y zX_perp‖ ‖zX_perp‖`
    set w := Y.starProjection zX_perp
    have hwY : w ∈ Y := Submodule.starProjection_apply_mem Y zX_perp
    have h1 : ‖w‖ ^ 2 = ⟪w - X.starProjection w, zX_perp⟫_ℝ := by
      have hwy : ⟪w, zX_perp⟫_ℝ = ‖w‖ ^ 2 := by
        have horth : ⟪w, zX_perp - w⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal hwY
            (Submodule.sub_starProjection_mem_orthogonal zX_perp)
        rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at horth
        exact horth
      have hwx : ⟪X.starProjection w, zX_perp⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem X w)
          (Submodule.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_left, hwy, hwx, sub_zero]
    have h2 : ‖w‖ ^ 2 ≤ (C * ‖w‖) * ‖zX_perp‖ := by
      rw [h1]
      calc ⟪w - X.starProjection w, zX_perp⟫_ℝ
          ≤ ‖w - X.starProjection w‖ * ‖zX_perp‖ := real_inner_le_norm _ _
        _ ≤ (C * ‖w‖) * ‖zX_perp‖ := mul_le_mul_of_nonneg_right (hYX w hwY) (norm_nonneg _)
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact mul_nonneg hC (norm_nonneg _)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  have hsq : ‖(X.starProjection - Y.starProjection) z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [hdiff_split, norm_sub_sq_real, horth_diff, mul_zero, sub_zero]
    have hs1 := pow_le_pow_left₀ (norm_nonneg _) hterm1 2
    have hs2 := pow_le_pow_left₀ (norm_nonneg _) hterm2 2
    rw [mul_pow] at hs1 hs2 ⊢
    nlinarith [hz_pyth]
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg z))

/-- Helper isometry `P_{q,i} : ℝ^{q m_i} →L SheetSpace N` onto `span{e_0, …, e_{q-1}} ⊗ ran O_i`. -/
private def blockSheetIsoFun {N q m_i : ℕ} (O_i : Matrix (Fin N) (Fin m_i) ℝ)
    (a : EuclideanSpace ℝ (Fin (q * m_i))) (b : ℕ) : EuclideanSpace ℝ (Fin N) :=
  if hb : b < q then
    matCLM O_i (WithLp.toLp 2 (fun c : Fin m_i => a.ofLp (finProdFinEquiv (⟨b, hb⟩, c))))
  else 0

private lemma blockSheetIsoFun_mem {N q m_i : ℕ} (O_i : Matrix (Fin N) (Fin m_i) ℝ)
    (a : EuclideanSpace ℝ (Fin (q * m_i))) : Memℓp (blockSheetIsoFun O_i a) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range q) fun b hb => ?_
  have hnot : ¬ b < q := by simpa [Finset.mem_range] using hb
  simp [blockSheetIsoFun, hnot]

private lemma blockSheetIsoFun_norm_sq {N q m_i : ℕ} {O_i : Matrix (Fin N) (Fin m_i) ℝ}
    (hO_iso : O_iᵀ * O_i = 1) (a : EuclideanSpace ℝ (Fin (q * m_i))) :
    ‖(⟨blockSheetIsoFun O_i a, blockSheetIsoFun_mem O_i a⟩ : SheetSpace N)‖ ^ 2 = ‖a‖ ^ 2 := by
  have hO_norm : ∀ u : EuclideanSpace ℝ (Fin m_i), ‖matCLM O_i u‖ = ‖u‖ := fun u => by
    have hsq : ‖matCLM O_i u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hO_iso,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range q)]
  · rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ b : Fin q, ‖blockSheetIsoFun O_i a b.1‖ ^ 2 =
        ∑ b : Fin q, ∑ c : Fin m_i, (a.ofLp (finProdFinEquiv (b, c))) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [blockSheetIsoFun, b.2, ↓reduceDIte, hO_norm, norm_toLp_sq, dotProduct_self_eq_sum_sq]
    rw [h1, ← Fintype.sum_prod_type', norm_sq_eq_dotProduct, dotProduct_self_eq_sum_sq]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
  · intro b hb
    have hnot : ¬ b < q := by simpa [Finset.mem_range] using hb
    change ‖blockSheetIsoFun O_i a b‖ ^ 2 = 0; simp [blockSheetIsoFun, hnot]

private def blockSheetIso {N m_i : ℕ} (q : ℕ) {O_i : Matrix (Fin N) (Fin m_i) ℝ}
    (hO_iso : O_iᵀ * O_i = 1) :
    EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨blockSheetIsoFun O_i a, blockSheetIsoFun_mem O_i a⟩
      map_add' := fun x y => by
        refine lp.ext (funext fun b => ?_)
        change blockSheetIsoFun O_i (x + y) b = blockSheetIsoFun O_i x b + blockSheetIsoFun O_i y b
        dsimp only [blockSheetIsoFun]; split_ifs
        · rw [← map_add]; congr 1
        · simp
      map_smul' := fun s x => by
        refine lp.ext (funext fun b => ?_)
        change blockSheetIsoFun O_i (s • x) b = s • blockSheetIsoFun O_i x b
        dsimp only [blockSheetIsoFun]; split_ifs
        · rw [← map_smul]; congr 1
        · simp }
    1
    (fun a => by
      rw [one_mul]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (blockSheetIsoFun_norm_sq hO_iso a)))

private lemma blockSheetIso_norm {N m_i : ℕ} (q : ℕ) {O_i : Matrix (Fin N) (Fin m_i) ℝ}
    (hO_iso : O_iᵀ * O_i = 1) (a : EuclideanSpace ℝ (Fin (q * m_i))) :
    ‖blockSheetIso q hO_iso a‖ = ‖a‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (blockSheetIsoFun_norm_sq hO_iso a)

private lemma blockSheetIso_iso {N m_i : ℕ} (q : ℕ) {O_i : Matrix (Fin N) (Fin m_i) ℝ}
    (hO_iso : O_iᵀ * O_i = 1) :
    (blockSheetIso q hO_iso).adjoint.comp (blockSheetIso q hO_iso) = 1 := by
  ext1 a; refine ext_inner_left ℝ fun b => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
  have h1 : ‖blockSheetIso q hO_iso b + blockSheetIso q hO_iso a‖ ^ 2 = ‖b + a‖ ^ 2 := by
    rw [← map_add, blockSheetIso_norm]
  have h2 : ‖blockSheetIso q hO_iso b - blockSheetIso q hO_iso a‖ ^ 2 = ‖b - a‖ ^ 2 := by
    rw [← map_sub, blockSheetIso_norm]
  rw [norm_add_sq_real, norm_add_sq_real, blockSheetIso_norm, blockSheetIso_norm] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real, blockSheetIso_norm, blockSheetIso_norm] at h2
  linarith

private lemma blockSheetIso_adj {N m_i : ℕ} (q : ℕ) {O_i : Matrix (Fin N) (Fin m_i) ℝ}
    (hO_iso : O_iᵀ * O_i = 1) (z : SheetSpace N) :
    (blockSheetIso q hO_iso).adjoint z = WithLp.toLp 2 (fun row : Fin (q * m_i) =>
      let bc := finProdFinEquiv.symm row
      (O_iᵀ *ᵥ (z bc.1.1).ofLp) bc.2) := by
  refine ext_inner_left ℝ fun a => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range q)]
  · rw [← Fin.sum_univ_eq_sum_range, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    have hrhs : ∑ i : Fin (q * m_i),
        (O_iᵀ *ᵥ (z (finProdFinEquiv.symm i).1.1).ofLp) (finProdFinEquiv.symm i).2 * a.ofLp i =
        ∑ b : Fin q, ∑ c : Fin m_i,
          (O_iᵀ *ᵥ (z b.1).ofLp) c * a.ofLp (finProdFinEquiv (b, c)) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv finProdFinEquiv _ _ fun bc => ?_).symm
      simp [finProdFinEquiv.symm_apply_apply]
    rw [hrhs]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ⟪blockSheetIsoFun O_i a b.1, z b.1⟫_ℝ = _
    simp only [blockSheetIsoFun, b.2, ↓reduceDIte]
    rw [← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [matCLM_apply, WithLp.ofLp_toLp, star_trivial]
  · intro b hb
    have hnot : ¬ b < q := by simpa [Finset.mem_range] using hb
    change ⟪blockSheetIsoFun O_i a b, z b⟫_ℝ = 0; simp [blockSheetIsoFun, hnot]

/-- Helper for Theorem 6.2(i): bilateral near-orthogonality and per-sheet energy bounds. -/
private lemma block_sat_part_i {m N q m_i : ℕ} (hqm : q ≤ m)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin (q * m_i))) (b : ℕ), m ≤ b → Ψ_C x b = 0) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := O_i * O_iᵀ
    let W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ :=
      Matrix.of fun row ℓ =>
        let bc := finProdFinEquiv.symm row
        (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) bc.1.1).ofLp) bc.2
    let τ_q : ℝ := opFrobNorm (((sheetShift N) ^ q).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ : ℝ := ε_C ^ 2 + τ_q ^ 2
    matCLM W_C = (blockSheetIso q hO_iso).adjoint.comp Ψ_C ∧
    (∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ ^ 2 = ‖matCLM O_iᵀ y‖ ^ 2 + ‖matCLM (1 - P_i) y‖ ^ 2) ∧
    τ_q ^ 2 = ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.Ico q m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 ∧
    (1 - W_Cᵀ * W_C).PosSemidef ∧
    (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef ∧
    (1 - W_C * W_Cᵀ).PosSemidef ∧
    (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef ∧
    (∀ b : Fin q,
      (m_i : ℝ) - δ ≤ frobNormSq (P_i * sheetBlock Ψ_C b.1) ∧
      frobNormSq (P_i * sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) ∧
      (m_i : ℝ) - δ ≤ frobNormSq (sheetBlock Ψ_C b.1) ∧
      frobNormSq (sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) + δ) := by
  intro P_i W_C τ_q ε_C δ
  have hP_sym : P_iᵀ = P_i := by
    dsimp only [P_i]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P_i * P_i = P_i := by
    dsimp only [P_i]
    rw [Matrix.mul_assoc O_i O_iᵀ, ← Matrix.mul_assoc O_iᵀ O_i, hO_iso, Matrix.one_mul]
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin (q * m_i)), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hO_norm : ∀ u : EuclideanSpace ℝ (Fin m_i), ‖matCLM O_i u‖ = ‖u‖ := fun u => by
    have hsq : ‖matCLM O_i u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hO_iso,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hP_pyth : ∀ y : EuclideanSpace ℝ (Fin N),
      ‖y‖ ^ 2 = ‖matCLM O_iᵀ y‖ ^ 2 + ‖matCLM (1 - P_i) y‖ ^ 2 := fun y => by
    have hsplit : y = matCLM P_i y + matCLM (1 - P_i) y := by
      rw [← add_apply, ← matCLM_add, add_sub_cancel, matCLM_one, one_apply_eq_self]
    have horth : ⟪matCLM P_i y, matCLM (1 - P_i) y⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, matCLM_adjoint,
        ← ContinuousLinearMap.comp_apply, matCLM_comp, hP_sym, Matrix.mul_sub, Matrix.mul_one,
        hP_idem, sub_self, matCLM_zero, zero_apply, inner_zero_right]
    have hPy : ‖matCLM P_i y‖ = ‖matCLM O_iᵀ y‖ := by
      dsimp only [P_i]; rw [← matCLM_comp, ContinuousLinearMap.comp_apply, hO_norm]
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hPy]
  have hW_clm : matCLM W_C = (blockSheetIso q hO_iso).adjoint.comp Ψ_C := by
    ext1 x
    have hx := eq_sum_stdBasisVec x
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_smul, map_smul]; congr 1
    ext row
    rw [ContinuousLinearMap.comp_apply, blockSheetIso_adj]
    simp [matCLM_apply, stdBasisVec, Matrix.mulVec, dotProduct, W_C]
  have hW_norm : ‖W_C‖ ≤ 1 := by
    rw [← matCLM_norm, hW_clm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hPadj : ‖(blockSheetIso q hO_iso).adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
        rw [one_mul, blockSheetIso_norm]
    calc ‖(blockSheetIso q hO_iso).adjoint (Ψ_C x)‖
        ≤ ‖(blockSheetIso q hO_iso).adjoint‖ * ‖Ψ_C x‖ := (blockSheetIso q hO_iso).adjoint.le_opNorm _
      _ ≤ 1 * ‖x‖ := by rw [hΨ_norm]; exact mul_le_mul_of_nonneg_right hPadj (norm_nonneg x)
  have hWTW_psd : (1 - W_Cᵀ * W_C).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      ← dotProduct_mulVec_self]
    have hle := (l2_opNorm_le_iff_dotProduct zero_le_one).mp hW_norm x
    rw [one_pow, one_mul] at hle; linarith
  have hWWT_psd : (1 - W_C * W_Cᵀ).PosSemidef := by
    have hWt_norm : ‖W_Cᵀ‖ ≤ 1 := by rwa [l2_opNorm_transpose]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hle := (l2_opNorm_le_iff_dotProduct zero_le_one).mp hWt_norm x
    rw [one_pow, one_mul, dotProduct_mulVec_self, Matrix.transpose_transpose] at hle; linarith
  have hsheet_sum : ∀ ℓ : Fin (q * m_i),
      ∑ b ∈ Finset.range m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 = 1 := fun ℓ => by
    have h1 : ‖Ψ_C (stdBasisVec ℓ)‖ ^ 2 = 1 := by rw [hΨ_norm, stdBasisVec_norm, one_pow]
    rw [sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range m)] at h1
    · exact h1
    · intro b hb; rw [hΨ_supp _ b (not_lt.mp (by simpa [Finset.mem_range] using hb)), norm_zero,
        zero_pow two_ne_zero]
  have hτ_sq : τ_q ^ 2 = ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.Ico q m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 := by
    dsimp only [τ_q]; rw [opFrobNorm_sq]; unfold opFrobNormSq
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range (m - q))]
    · rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by rw [sheetShift_pow_apply, add_comm]
    · intro j hj
      have hge : m - q ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj)
      rw [sheetShift_pow_apply, hΨ_supp _ (j + q) (by omega), norm_zero, zero_pow two_ne_zero]
  have hε_sq : ε_C ^ 2 =
      ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.range m, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 := by
    dsimp only [ε_C]; rw [opFrobNorm_sq]; unfold opFrobNormSq
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ContinuousLinearMap.comp_apply, sheet_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      change ‖Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b‖ ^ 2 = _
      have hsub : Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b =
          matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b) := by
        rw [sheetMap_apply, matCLM_sub, matCLM_one, sub_apply, one_apply_eq_self]
      rw [hsub]
    · intro b hb
      have hge : m ≤ b := not_lt.mp (by simpa [Finset.mem_range] using hb)
      change ‖Ψ_C (stdBasisVec ℓ) b - sheetMap P_i (Ψ_C (stdBasisVec ℓ)) b‖ ^ 2 = 0
      rw [sheetMap_apply, hΨ_supp _ b hge, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
  have hfrob_W : frobNormSq W_C =
      ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.range q, ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 := by
    unfold frobNormSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h1 : ∑ x : Fin (q * m_i), (W_C x ℓ) ^ 2 =
        ∑ b : Fin q, ∑ c : Fin m_i, (W_C (finProdFinEquiv (b, c)) ℓ) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
    rw [h1, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbq : b < q := Finset.mem_range.mp hb
    simp only [hbq, ↓reduceDIte, matCLM_apply, norm_toLp_sq, dotProduct_self_eq_sum_sq]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [W_C, Matrix.of_apply]
    rw [finProdFinEquiv.symm_apply_apply]
  have htr_le : Matrix.trace (1 - W_Cᵀ * W_C) ≤ δ := by
    have htr_eq : Matrix.trace (1 - W_Cᵀ * W_C) = ((q * m_i : ℕ) : ℝ) - frobNormSq W_C := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, frobNormSq_eq_trace_transpose_mul]
    have hsplit_r : ((q * m_i : ℕ) : ℝ) =
        ∑ ℓ : Fin (q * m_i), (∑ b ∈ Finset.range q, ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 +
          ∑ b ∈ Finset.range q, ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 +
          ∑ b ∈ Finset.Ico q m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2) := by
      calc ((q * m_i : ℕ) : ℝ) = ∑ _ℓ : Fin (q * m_i), (1 : ℝ) := by simp
        _ = ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.range m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ => (hsheet_sum ℓ).symm
        _ = ∑ ℓ : Fin (q * m_i), (∑ b ∈ Finset.range q, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 +
              ∑ b ∈ Finset.Ico q m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2) :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_range_add_sum_Ico _ hqm).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            congr 1; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => hP_pyth (Ψ_C (stdBasisVec ℓ) b)
    have hrem_le : ∑ ℓ : Fin (q * m_i), ∑ b ∈ Finset.range q,
        ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 ≤ ε_C ^ 2 := by
      rw [hε_sq]
      refine Finset.sum_le_sum fun ℓ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqm) (fun _ _ _ => sq_nonneg _)
    rw [htr_eq, hfrob_W]
    simp only [Finset.sum_add_distrib] at hsplit_r
    dsimp only [δ]; linarith [hsplit_r, hrem_le, hτ_sq]
  have htr_same : Matrix.trace (1 - W_C * W_Cᵀ) = Matrix.trace (1 - W_Cᵀ * W_C) := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm W_C W_Cᵀ]
  have hWTW_ub : (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 := psd_quad_le_trace hWTW_psd x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h1
    have h2 : Matrix.trace (1 - W_Cᵀ * W_C) * (x ⬝ᵥ x) ≤ δ * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right htr_le (dotProduct_self_nonneg x)
    linarith [h1, h2]
  have hWWT_ub : (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 := psd_quad_le_trace hWWT_psd x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, htr_same] at h1
    have h2 : Matrix.trace (1 - W_Cᵀ * W_C) * (x ⬝ᵥ x) ≤ δ * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right htr_le (dotProduct_self_nonneg x)
    linarith [h1, h2]
  have hsheet_sat : ∀ b : Fin q,
      (m_i : ℝ) - δ ≤ frobNormSq (P_i * sheetBlock Ψ_C b.1) ∧
      frobNormSq (P_i * sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) ∧
      (m_i : ℝ) - δ ≤ frobNormSq (sheetBlock Ψ_C b.1) ∧
      frobNormSq (sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) + δ := by
    intro b
    have hdiag_nn : ∀ row : Fin (q * m_i), 0 ≤ (1 - W_C * W_Cᵀ) row row := fun row => by
      have h0 := hWWT_psd.dotProduct_mulVec_nonneg (Pi.single row 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hblk_tr_eq : ∑ c : Fin m_i, (1 - W_C * W_Cᵀ) (finProdFinEquiv (b, c)) (finProdFinEquiv (b, c)) =
        (m_i : ℝ) - frobNormSq (P_i * sheetBlock Ψ_C b.1) := by
      have hPfrob : frobNormSq (P_i * sheetBlock Ψ_C b.1) =
          ∑ c : Fin m_i, (W_C * W_Cᵀ) (finProdFinEquiv (b, c)) (finProdFinEquiv (b, c)) := by
        rw [← opFrobNormSq_matCLM]; unfold opFrobNormSq
        have hcol : ∀ ℓ : Fin (q * m_i),
            ‖matCLM (P_i * sheetBlock Ψ_C b.1) (stdBasisVec ℓ)‖ ^ 2 =
              ∑ c : Fin m_i, (W_C (finProdFinEquiv (b, c)) ℓ) ^ 2 := fun ℓ => by
          have hsb : matCLM (sheetBlock Ψ_C b.1) (stdBasisVec ℓ) = Ψ_C (stdBasisVec ℓ) b.1 := by
            ext a; simp [matCLM_apply, sheetBlock, stdBasisVec]
          have h1 : matCLM (P_i * sheetBlock Ψ_C b.1) (stdBasisVec ℓ) =
              matCLM O_i (matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b.1)) := by
            rw [← matCLM_comp, ContinuousLinearMap.comp_apply, hsb]
            dsimp only [P_i]
            rw [← matCLM_comp, ContinuousLinearMap.comp_apply]
          rw [h1, hO_norm, matCLM_apply, norm_toLp_sq, dotProduct_self_eq_sum_sq]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [W_C, Matrix.of_apply]
          rw [finProdFinEquiv.symm_apply_apply]
        simp_rw [hcol]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [Matrix.mul_apply, sq]
      rw [hPfrob]
      have h1 : (m_i : ℝ) = ∑ _c : Fin m_i, (1 : ℝ) := by simp
      conv_rhs => rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by simp [Matrix.sub_apply]
    have hblk_nn : 0 ≤ ∑ c : Fin m_i, (1 - W_C * W_Cᵀ) (finProdFinEquiv (b, c)) (finProdFinEquiv (b, c)) :=
      Finset.sum_nonneg fun c _ => hdiag_nn _
    have hblk_le : ∑ c : Fin m_i, (1 - W_C * W_Cᵀ) (finProdFinEquiv (b, c)) (finProdFinEquiv (b, c)) ≤
        Matrix.trace (1 - W_C * W_Cᵀ) := by
      have htr_prod : Matrix.trace (1 - W_C * W_Cᵀ) =
          ∑ b' : Fin q, ∑ c : Fin m_i,
            (1 - W_C * W_Cᵀ) (finProdFinEquiv (b', c)) (finProdFinEquiv (b', c)) := by
        unfold Matrix.trace Matrix.diag
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
      rw [htr_prod]
      exact Finset.single_le_sum
        (f := fun b' : Fin q => ∑ c : Fin m_i, (1 - W_C * W_Cᵀ) (finProdFinEquiv (b', c)) (finProdFinEquiv (b', c)))
        (fun b' _ => Finset.sum_nonneg fun c _ => hdiag_nn _) (Finset.mem_univ b)
    have hhi_b : frobNormSq (P_i * sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) := by linarith [hblk_tr_eq, hblk_nn]
    have hlo_b : (m_i : ℝ) - δ ≤ frobNormSq (P_i * sheetBlock Ψ_C b.1) := by
      linarith [hblk_tr_eq, hblk_le, htr_same, htr_le]
    have htot_b : frobNormSq (sheetBlock Ψ_C b.1) =
        frobNormSq (P_i * sheetBlock Ψ_C b.1) +
        ∑ ℓ : Fin (q * m_i), ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 := by
      rw [← opFrobNormSq_matCLM (sheetBlock Ψ_C b.1), ← opFrobNormSq_matCLM (P_i * sheetBlock Ψ_C b.1)]
      unfold opFrobNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hsb : matCLM (sheetBlock Ψ_C b.1) (stdBasisVec ℓ) = Ψ_C (stdBasisVec ℓ) b.1 := by
        ext a; simp [matCLM_apply, sheetBlock, stdBasisVec]
      have hPsb : ‖matCLM (P_i * sheetBlock Ψ_C b.1) (stdBasisVec ℓ)‖ =
          ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b.1)‖ := by
        rw [← matCLM_comp, ContinuousLinearMap.comp_apply, hsb]; dsimp only [P_i]
        rw [← matCLM_comp, ContinuousLinearMap.comp_apply, hO_norm]
      rw [hsb, hPsb]
      exact hP_pyth (Ψ_C (stdBasisVec ℓ) b.1)
    have hperp_nn : 0 ≤ ∑ ℓ : Fin (q * m_i), ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hperp_le : ∑ ℓ : Fin (q * m_i), ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b.1)‖ ^ 2 ≤ ε_C ^ 2 := by
      have hsingle : ∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x) → g b.1 ≤ ∑ x ∈ Finset.range m, g x :=
        fun g hg => Finset.single_le_sum (fun x _ => hg x)
          (Finset.mem_range.mpr (lt_of_lt_of_le b.2 hqm))
      rw [hε_sq]
      exact Finset.sum_le_sum fun ℓ _ =>
        hsingle (fun x => ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) x)‖ ^ 2)
          fun _ => sq_nonneg _
    exact ⟨hlo_b, hhi_b, by linarith [htot_b, hlo_b, hperp_nn],
      by dsimp only [δ]; linarith [htot_b, hhi_b, hperp_le, sq_nonneg τ_q]⟩
  exact ⟨hW_clm, hP_pyth, hτ_sq, hWTW_psd, hWTW_ub, hWWT_psd, hWWT_ub, hsheet_sat⟩

/-- Helper for Theorem 6.2(ii)–(iii): core matrix decomposition `P_i X_C = O_i (S_q W_C + T_tail)`
and singular-value sandwich on `C_core`. -/
private lemma block_sat_core_setup {m N q m_i : ℕ} (hq : 0 < q) (hqm : q ≤ m)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin (q * m_i))) (b : ℕ), m ≤ b → Ψ_C x b = 0)
    (X_C : Matrix (Fin N) (Fin (q * m_i)) ℝ)
    (hX_sum : ∀ (a : Fin N) (ℓ : Fin (q * m_i)),
      X_C a ℓ = ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := O_i * O_iᵀ
    let W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ :=
      Matrix.of fun row ℓ =>
        let bc := finProdFinEquiv.symm row
        (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) bc.1.1).ofLp) bc.2
    let τ_q : ℝ := opFrobNorm (((sheetShift N) ^ q).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ : ℝ := ε_C ^ 2 + τ_q ^ 2
    let ρ : ℝ := Real.sqrt q * δ + Real.sqrt ((m - q : ℕ) : ℝ) * τ_q
    let S_q : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
      Matrix.of fun c row => if (finProdFinEquiv.symm row).2 = c then 1 else 0
    let T_tail : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
      Matrix.of fun c ℓ => ∑ b ∈ Finset.Ico q m, (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c
    let C_core : Matrix (Fin m_i) (Fin (q * m_i)) ℝ := S_q * W_C + T_tail
    P_i * X_C = O_i * C_core ∧
    S_q * S_qᵀ = (q : ℝ) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ) ∧
    ‖T_tail‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q ∧
    (∀ (M : Matrix (Fin m_i) (Fin (q * m_i)) ℝ) (p : Fin (Fintype.card (Fin (q * m_i)))),
      singVal (O_i * M) p = singVal M p) ∧
    (δ < 1 → ∀ p : Fin m_i,
      |singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ -
        Real.sqrt q| ≤ ρ) := by
  intro P_i W_C τ_q ε_C δ ρ S_q T_tail C_core
  have hr_ge_mi : m_i ≤ q * m_i := Nat.le_mul_of_pos_left m_i hq
  obtain ⟨_, hP_pyth, hτ_sq, _, _, hWWT_psd, hWWT_ub, _⟩ :=
    block_sat_part_i hqm hO_iso Ψ_C hΨ_iso hΨ_supp
  have hX_core_eq : P_i * X_C = O_i * C_core := by
    dsimp only [P_i]; rw [Matrix.mul_assoc]; congr 1
    ext c ℓ
    simp only [C_core, Matrix.add_apply, Matrix.mul_apply, S_q, W_C, T_tail, Matrix.of_apply,
      hX_sum, Matrix.transpose_apply]
    have hlhs : ∑ a : Fin N, O_i a c * ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a =
        ∑ b ∈ Finset.range m, (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [Fin.sum_univ_eq_sum_range (fun b => ∑ a : Fin N, O_i a c * (Ψ_C (stdBasisVec ℓ) b).ofLp a) m]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.mulVec, dotProduct]
    have hrhs1 : ∑ row : Fin (q * m_i),
        (if (finProdFinEquiv.symm row).2 = c then (1 : ℝ) else 0) *
          (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) (finProdFinEquiv.symm row).1.1).ofLp) (finProdFinEquiv.symm row).2 =
        ∑ b ∈ Finset.range q, (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c := by
      have h1 : ∑ row : Fin (q * m_i),
          (if (finProdFinEquiv.symm row).2 = c then (1 : ℝ) else 0) *
            (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) (finProdFinEquiv.symm row).1.1).ofLp) (finProdFinEquiv.symm row).2 =
          ∑ b : Fin q, ∑ c' : Fin m_i,
            (if c' = c then (1 : ℝ) else 0) * (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b.1).ofLp) c' := by
        rw [← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv finProdFinEquiv _ _ fun bc => ?_).symm
        simp [finProdFinEquiv.symm_apply_apply]
      rw [h1, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbq : b < q := Finset.mem_range.mp hb
      simp only [hbq, ↓reduceDIte]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · simp
    rw [hlhs, hrhs1, ← Finset.sum_range_add_sum_Ico _ hqm]
  have hSq_SqT : S_q * S_qᵀ = (q : ℝ) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ) := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S_q, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have h1 : ∑ row : Fin (q * m_i),
        (if (finProdFinEquiv.symm row).2 = c₁ then (1 : ℝ) else 0) *
          (if (finProdFinEquiv.symm row).2 = c₂ then 1 else 0) =
        ∑ b : Fin q, ∑ c : Fin m_i, (if c = c₁ then (1 : ℝ) else 0) * (if c = c₂ then 1 else 0) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv finProdFinEquiv _ _ fun bc => ?_).symm
      simp [finProdFinEquiv.symm_apply_apply]
    rw [h1]
    by_cases h12 : c₁ = c₂
    · subst h12
      simp only [↓reduceIte, mul_one]
      have hinner : ∑ c : Fin m_i, (if c = c₁ then (1 : ℝ) else 0) * (if c = c₁ then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro c _ hc; simp [hc]
        · simp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner, mul_one]
    · simp only [h12, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c = c₁
      · subst hc; simp [h12]
      · simp [hc]
  have hT_tail_frob : frobNorm T_tail ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q := by
    have hsq : frobNormSq T_tail ≤ (Real.sqrt ((m - q : ℕ) : ℝ) * τ_q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hτ_sq, Finset.mul_sum]
      unfold frobNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      have hcol : ∑ c : Fin m_i, (T_tail c ℓ) ^ 2 ≤
          ((m - q : ℕ) : ℝ) * ∑ b ∈ Finset.Ico q m, ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 := by
        have hcs_each : ∀ c : Fin m_i, (T_tail c ℓ) ^ 2 ≤
            ((m - q : ℕ) : ℝ) * ∑ b ∈ Finset.Ico q m, ((O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c) ^ 2 := fun c => by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico q m) (fun _ => (1 : ℝ))
            (fun b => (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c)
          simpa [T_tail, Nat.card_Ico] using h
        calc ∑ c : Fin m_i, (T_tail c ℓ) ^ 2
            ≤ ∑ c : Fin m_i, (((m - q : ℕ) : ℝ) *
                ∑ b ∈ Finset.Ico q m, ((O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c) ^ 2) :=
              Finset.sum_le_sum fun c _ => hcs_each c
          _ = ((m - q : ℕ) : ℝ) * ∑ b ∈ Finset.Ico q m,
                ∑ c : Fin m_i, ((O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = ((m - q : ℕ) : ℝ) * ∑ b ∈ Finset.Ico q m, ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun b _ => ?_
              rw [matCLM_apply, norm_toLp_sq, dotProduct_self_eq_sum_sq]
      have hle_b : ∑ b ∈ Finset.Ico q m, ‖matCLM O_iᵀ (Ψ_C (stdBasisVec ℓ) b)‖ ^ 2 ≤
          ∑ b ∈ Finset.Ico q m, ‖Ψ_C (stdBasisVec ℓ) b‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        linarith [hP_pyth (Ψ_C (stdBasisVec ℓ) b), sq_nonneg ‖matCLM (1 - P_i) (Ψ_C (stdBasisVec ℓ) b)‖]
      exact hcol.trans (mul_le_mul_of_nonneg_left hle_b (Nat.cast_nonneg _))
    rw [frobNorm]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (opFrobNorm_nonneg _), hsq⟩
  have hT_tail_norm : ‖T_tail‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q :=
    (l2_opNorm_le_frobNorm T_tail).trans hT_tail_frob
  have hsingVal_O_mul : ∀ (M : Matrix (Fin m_i) (Fin (q * m_i)) ℝ) (p : Fin (Fintype.card (Fin (q * m_i)))),
      singVal (O_i * M) p = singVal M p := fun M p => by
    have hG : (O_i * M)ᴴ * (O_i * M) = Mᴴ * M := by
      simp only [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc O_iᵀ O_i, hO_iso, Matrix.one_mul]
    have hsq : (singVal (O_i * M) p) ^ 2 = (singVal M p) ^ 2 := by
      rw [singVal_sq, singVal_sq]
      have h1 := Matrix.posSemidef_conjTranspose_mul_self (O_i * M)
      have h2 := Matrix.posSemidef_conjTranspose_mul_self M
      have hle1 := weyl_sorted_eigenvalues h2.1 h1.1 p
      have hn0 : ‖(O_i * M)ᴴ * (O_i * M) - Mᴴ * M‖ = 0 := by rw [hG, sub_self, norm_zero]
      rw [hn0] at hle1
      linarith [(abs_nonpos_iff.mp hle1)]
    exact (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp hsq
  have hCcore_sv : δ < 1 → ∀ p : Fin m_i,
      |singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ -
        Real.sqrt q| ≤ ρ := by
    intro hδ_lt p
    have hδ_nn : 0 ≤ δ := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hquad_fn : ∀ y : Fin m_i → ℝ,
        y ⬝ᵥ (((S_q * W_C) * (S_q * W_C)ᵀ) *ᵥ y) =
          (S_qᵀ *ᵥ y) ⬝ᵥ ((W_C * W_Cᵀ) *ᵥ (S_qᵀ *ᵥ y)) := fun y => by
      rw [Matrix.transpose_mul, Matrix.mul_assoc S_q W_C, ← Matrix.mul_assoc W_C,
        ← Matrix.mulVec_mulVec y S_q, dotProduct_comm y, mulVec_dotProduct_transpose S_q,
        dotProduct_comm, ← Matrix.mulVec_mulVec y (W_C * W_Cᵀ) S_qᵀ]
    have hlo_row : ((S_q * W_C) * (S_q * W_C)ᵀ - ((q : ℝ) * (1 - δ)) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ)).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose],
        fun y => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      set z := S_qᵀ *ᵥ y
      have hz_sq : z ⬝ᵥ z = (q : ℝ) * (y ⬝ᵥ y) := by
        dsimp only [z]
        rw [dotProduct_mulVec_self, Matrix.transpose_transpose, hSq_SqT, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h0 := hWWT_ub.dotProduct_mulVec_nonneg z
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hz_sq] at h0
      rw [hquad_fn y]; linarith [h0]
    have hhi_row : ((q : ℝ) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ) - (S_q * W_C) * (S_q * W_C)ᵀ).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose],
        fun y => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      set z := S_qᵀ *ᵥ y
      have hz_sq : z ⬝ᵥ z = (q : ℝ) * (y ⬝ᵥ y) := by
        dsimp only [z]
        rw [dotProduct_mulVec_self, Matrix.transpose_transpose, hSq_SqT, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h0 := hWWT_psd.dotProduct_mulVec_nonneg z
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hz_sq] at h0
      rw [hquad_fn y]; linarith [h0]
    obtain ⟨hsw_lo, hsw_hi⟩ := singVal_bounds_of_rowGram hr_ge_mi (S_q * W_C)
      (mul_nonneg (Nat.cast_nonneg q) (by linarith)) (Nat.cast_nonneg q) hlo_row hhi_row p
    have hsw_lo' : Real.sqrt q * (1 - δ) ≤
        singVal (S_q * W_C) ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ := by
      have h1 : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith
      have h2 : Real.sqrt q * (1 - δ) ≤ Real.sqrt ((q : ℝ) * (1 - δ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg q)]
        exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h1) (Real.sqrt_nonneg q)
      exact h2.trans hsw_lo
    have hweyl := weyl_sorted_singVal (S_q * W_C) T_tail ⟨p.1, by simp only [Fintype.card_fin]; omega⟩
    have h1 := abs_le.mp (hweyl.trans hT_tail_norm)
    dsimp only [C_core, ρ]
    rw [abs_le]; constructor <;> linarith
  exact ⟨hX_core_eq, hSq_SqT, hT_tail_norm, hsingVal_O_mul, hCcore_sv⟩

/-- Helper for Theorem 6.2(ii): singular-value amplification, squared-norm conservation, and
no-total-cancellation floor. -/
private lemma block_sat_part_ii {m N q m_i : ℕ} (hq : 0 < q) (hqm : q ≤ m) (hmi : 0 < m_i)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin (q * m_i))) (b : ℕ), m ≤ b → Ψ_C x b = 0)
    (X_C : Matrix (Fin N) (Fin (q * m_i)) ℝ)
    (hX_sum : ∀ (a : Fin N) (ℓ : Fin (q * m_i)),
      X_C a ℓ = ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := O_i * O_iᵀ
    let ΔX_C : Matrix (Fin N) (Fin (q * m_i)) ℝ := (1 - P_i) * X_C
    let τ_q : ℝ := opFrobNorm (((sheetShift N) ^ q).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ : ℝ := ε_C ^ 2 + τ_q ^ 2
    let ρ : ℝ := Real.sqrt q * δ + Real.sqrt ((m - q : ℕ) : ℝ) * τ_q
    δ < 1 →
      (∀ p : Fin m_i,
        |singVal X_C ⟨p.1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ - Real.sqrt q| ≤
          ρ + ‖ΔX_C‖) ∧
      Real.sqrt q - ρ ≤ singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ ∧
      (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2 ≤ frobNormSq X_C ∧
      frobNormSq X_C ≤ (m_i : ℝ) * (Real.sqrt q + ρ) ^ 2 + frobNormSq ΔX_C ∧
      (∃ ℓ : Fin (q * m_i), 1 - ρ / Real.sqrt q ≤ ‖matCLM X_C (stdBasisVec ℓ)‖) := by
  intro P_i ΔX_C τ_q ε_C δ ρ hδ_lt
  have hr_ge_mi : m_i ≤ q * m_i := Nat.le_mul_of_pos_left m_i hq
  have hP_sym : P_iᵀ = P_i := by
    dsimp only [P_i]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P_i * P_i = P_i := by
    dsimp only [P_i]
    rw [Matrix.mul_assoc O_i O_iᵀ, ← Matrix.mul_assoc O_iᵀ O_i, hO_iso, Matrix.one_mul]
  set W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ :=
    Matrix.of fun row ℓ =>
      let bc := finProdFinEquiv.symm row
      (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) bc.1.1).ofLp) bc.2
  set S_q : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
    Matrix.of fun c row => if (finProdFinEquiv.symm row).2 = c then 1 else 0
  set T_tail : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
    Matrix.of fun c ℓ => ∑ b ∈ Finset.Ico q m, (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c
  set C_core : Matrix (Fin m_i) (Fin (q * m_i)) ℝ := S_q * W_C + T_tail
  obtain ⟨hX_core_eq, _, _, hsingVal_O_mul, hCcore_sv⟩ :=
    block_sat_core_setup hq hqm hO_iso Ψ_C hΨ_iso hΨ_supp X_C hX_sum
  have hX_split : X_C = P_i * X_C + ΔX_C := by
    dsimp only [ΔX_C]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have horth_X : (P_i * X_C)ᵀ * ΔX_C = 0 := by
    dsimp only [ΔX_C]
    rw [Matrix.transpose_mul, hP_sym, Matrix.mul_assoc, ← Matrix.mul_assoc P_i,
      Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have hfrob_split : frobNormSq X_C = frobNormSq C_core + frobNormSq ΔX_C := by
    have hhorth' : ΔX_Cᵀ * (P_i * X_C) = 0 := by
      have := congrArg Matrix.transpose horth_X; simpa [Matrix.transpose_mul] using this
    rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul,
      frobNormSq_eq_trace_transpose_mul]
    conv_lhs => rw [hX_split]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth_X, hhorth',
      add_zero, zero_add, Matrix.trace_add, hX_core_eq, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc O_iᵀ O_i, hO_iso, Matrix.one_mul]
  have hsv_X : ∀ p : Fin m_i,
      |singVal X_C ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ - Real.sqrt q| ≤
        ρ + ‖ΔX_C‖ := fun p => by
    have hcore_p := hCcore_sv hδ_lt p
    have horth_sv := singVal_orth_add_bounds horth_X ⟨p.1, by simp only [Fintype.card_fin]; omega⟩
    rw [← hX_split, hX_core_eq, hsingVal_O_mul] at horth_sv
    have h1 := abs_le.mp hcore_p
    rw [abs_le]; constructor <;> linarith [horth_sv.1, horth_sv.2, norm_nonneg ΔX_C]
  have hσ_mi_lb : Real.sqrt q - ρ ≤ singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ := by
    have hcore_last := hCcore_sv hδ_lt ⟨m_i - 1, Nat.sub_lt hmi Nat.zero_lt_one⟩
    have horth_sv := singVal_orth_add_bounds horth_X ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩
    rw [← hX_split, hX_core_eq, hsingVal_O_mul] at horth_sv
    linarith [(abs_le.mp hcore_last).1, horth_sv.1]
  have hCcore_frob_eq : frobNormSq C_core =
      ∑ p : Fin m_i, (singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩) ^ 2 := by
    rw [← sum_singVal_sq_eq_frobNormSq C_core]
    have hzero_ge : ∀ idx : Fin (Fintype.card (Fin (q * m_i))), m_i ≤ idx.1 →
        singVal C_core idx = 0 := fun idx hge => by
      have hrank : Module.finrank ℝ (LinearMap.range (matCLM C_core).toLinearMap) ≤ m_i := by
        calc Module.finrank ℝ (LinearMap.range (matCLM C_core).toLinearMap)
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m_i)) := Submodule.finrank_le _
          _ = m_i := by rw [finrank_euclideanSpace, Fintype.card_fin]
      have h0 : singVal (C_core + 0) idx ≤ ‖(0 : Matrix (Fin m_i) (Fin (q * m_i)) ℝ)‖ := by
        have h1 : singVal (C_core + 0) idx ≤ singVal (C_core + 0) ⟨m_i, lt_of_le_of_lt hge idx.2⟩ :=
          singVal_antitone _ hge
        exact h1.trans (singVal_le_l2_opNorm_of_rank_le (lt_of_le_of_lt hge idx.2) hrank)
      rw [add_zero, norm_zero] at h0
      exact le_antisymm h0 (singVal_nonneg _ _)
    symm
    calc ∑ p : Fin m_i, (singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩) ^ 2
        = ∑ idx ∈ Finset.univ.filter (fun idx : Fin (Fintype.card (Fin (q * m_i))) => idx.1 < m_i),
            (singVal C_core idx) ^ 2 := by
          refine Finset.sum_bij (fun p _ => ⟨p.1, by simp only [Fintype.card_fin]; omega⟩)
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
            (fun idx hidx => ⟨⟨idx.1, (Finset.mem_filter.mp hidx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
      _ = ∑ idx : Fin (Fintype.card (Fin (q * m_i))), (singVal C_core idx) ^ 2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot => ?_
          have hge : m_i ≤ idx.1 := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          rw [hzero_ge idx hge, zero_pow two_ne_zero]
  have hfrob_lb : (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2 ≤ frobNormSq X_C := by
    have h1 : (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2 ≤ frobNormSq C_core := by
      rw [hCcore_frob_eq]
      calc (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2
          = ∑ _p : Fin m_i, (max 0 (Real.sqrt q - ρ)) ^ 2 := by simp
        _ ≤ ∑ p : Fin m_i, (singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩) ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp_lb : max 0 (Real.sqrt q - ρ) ≤
                singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ :=
              max_le (singVal_nonneg _ _) (by linarith [(abs_le.mp (hCcore_sv hδ_lt p)).1])
            exact pow_le_pow_left₀ (le_max_left _ _) hp_lb 2
    linarith [hfrob_split, frobNormSq_nonneg ΔX_C]
  have hfrob_ub : frobNormSq X_C ≤ (m_i : ℝ) * (Real.sqrt q + ρ) ^ 2 + frobNormSq ΔX_C := by
    have h1 : frobNormSq C_core ≤ (m_i : ℝ) * (Real.sqrt q + ρ) ^ 2 := by
      rw [hCcore_frob_eq]
      calc ∑ p : Fin m_i, (singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩) ^ 2
          ≤ ∑ _p : Fin m_i, (Real.sqrt q + ρ) ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp_ub : singVal C_core ⟨p.1, by simp only [Fintype.card_fin]; omega⟩ ≤
                Real.sqrt q + ρ := by linarith [(abs_le.mp (hCcore_sv hδ_lt p)).2]
            exact pow_le_pow_left₀ (singVal_nonneg _ _) hp_ub 2
        _ = (m_i : ℝ) * (Real.sqrt q + ρ) ^ 2 := by simp
    linarith [hfrob_split]
  have hex_max : ∃ ℓ : Fin (q * m_i), 1 - ρ / Real.sqrt q ≤ ‖matCLM X_C (stdBasisVec ℓ)‖ := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hr_pos : 0 < q * m_i := Nat.mul_pos hq hmi
    by_contra hall; push Not at hall
    have hpos_m : 0 < 1 - ρ / Real.sqrt q := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (norm_nonneg _) ((hall ⟨0, hr_pos⟩).trans_le hle)
    have hsum_lt : ∑ ℓ : Fin (q * m_i), ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 <
        ((q * m_i : ℕ) : ℝ) * (1 - ρ / Real.sqrt q) ^ 2 := by
      calc ∑ ℓ : Fin (q * m_i), ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2
          < ∑ _ℓ : Fin (q * m_i), (1 - ρ / Real.sqrt q) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ fun ℓ _ =>
              sq_lt_sq' (by linarith [norm_nonneg (matCLM X_C (stdBasisVec ℓ))]) (hall ℓ)
        _ = ((q * m_i : ℕ) : ℝ) * (1 - ρ / Real.sqrt q) ^ 2 := by simp
    have hsum_eq : ∑ ℓ : Fin (q * m_i), ‖matCLM X_C (stdBasisVec ℓ)‖ ^ 2 = frobNormSq X_C := by
      rw [← opFrobNormSq_matCLM]; rfl
    have hrhs_eq : ((q * m_i : ℕ) : ℝ) * (1 - ρ / Real.sqrt q) ^ 2 =
        (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2 := by
      have hdiff_pos : 0 < Real.sqrt q - ρ := by
        have := mul_pos hsqrt_pos hpos_m
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hsqrt_pos.ne'] at this; exact this
      rw [max_eq_right hdiff_pos.le, Nat.cast_mul]
      have hf : Real.sqrt q * (1 - ρ / Real.sqrt q) = Real.sqrt q - ρ := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hsqrt_pos.ne']
      rw [← hf, mul_pow, Real.sq_sqrt hq_pos.le]; ring
    rw [hsum_eq, hrhs_eq] at hsum_lt
    linarith [hfrob_lb]
  exact ⟨hsv_X, hσ_mi_lb, hfrob_lb, hfrob_ub, hex_max⟩

/-- Uniqueness of orthogonal projection: if `p ∈ K` and `z - p ∈ Kᗮ`, then `K.starProjection z = p`. -/
private lemma starProjection_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (z p : H)
    (hp : p ∈ K) (hzp : z - p ∈ Kᗮ) : K.starProjection z = p := by
  have hmem : K.starProjection z - p ∈ K := K.sub_mem (Submodule.starProjection_apply_mem K z) hp
  have horth : K.starProjection z - p ∈ Kᗮ := by
    have heq : K.starProjection z - p = (z - p) - (z - K.starProjection z) := by abel
    rw [heq]; exact Kᗮ.sub_mem hzp (Submodule.sub_starProjection_mem_orthogonal z)
  have h0 : ⟪K.starProjection z - p, K.starProjection z - p⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Orthogonal projection onto the range of an isometry `F` (`F* F = 1`) equals `F (F* z)`. -/
private lemma starProjection_range_of_isometry {k_dim N : ℕ}
    (F : EuclideanSpace ℝ (Fin k_dim) →L[ℝ] SheetSpace N) (hF : F.adjoint.comp F = 1)
    [FiniteDimensional ℝ (LinearMap.range F.toLinearMap)]
    [(LinearMap.range F.toLinearMap).HasOrthogonalProjection] (z : SheetSpace N) :
    (LinearMap.range F.toLinearMap).starProjection z = F (F.adjoint z) := by
  have hmem : F (F.adjoint z) ∈ LinearMap.range F.toLinearMap := ⟨F.adjoint z, rfl⟩
  have horth : z - F (F.adjoint z) ∈ (LinearMap.range F.toLinearMap)ᗮ := by
    intro v hv; rcases hv with ⟨u, rfl⟩
    change ⟪F u, z - F (F.adjoint z)⟫_ℝ = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right F u (F (F.adjoint z)),
      ← ContinuousLinearMap.comp_apply, hF, one_apply_eq_self,
      ContinuousLinearMap.adjoint_inner_right, sub_self]
  exact starProjection_unique (LinearMap.range F.toLinearMap) z (F (F.adjoint z)) hmem horth

/-- Orthogonal Pythagorean identity for `A ⊓ Bᗮ` when `B ≤ A`:
`‖z - P_{A ⊓ Bᗮ} z‖² = ‖z - P_A z‖² + ‖P_B z‖²`. -/
private lemma starProjection_inf_orth_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : Submodule ℝ H)
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    [(A ⊓ Bᗮ).HasOrthogonalProjection] (hBA : B ≤ A) (z : H) :
    ‖z - (A ⊓ Bᗮ).starProjection z‖ ^ 2 = ‖z - A.starProjection z‖ ^ 2 + ‖B.starProjection z‖ ^ 2 := by
  have hmem_A : A.starProjection z - B.starProjection z ∈ A :=
    A.sub_mem (Submodule.starProjection_apply_mem A z) (hBA (Submodule.starProjection_apply_mem B z))
  have hmem_Bo : A.starProjection z - B.starProjection z ∈ Bᗮ := by
    intro v hv
    have h1 : ⟪v, A.starProjection z⟫_ℝ = ⟪v, z⟫_ℝ := by
      have h0 := Submodule.inner_right_of_mem_orthogonal (hBA hv)
        (Submodule.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm
    have h2 : ⟪v, B.starProjection z⟫_ℝ = ⟪v, z⟫_ℝ := by
      have h0 := Submodule.inner_right_of_mem_orthogonal hv
        (Submodule.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm
    rw [inner_sub_right, h1, h2, sub_self]
  have horth_AB : z - (A.starProjection z - B.starProjection z) ∈ (A ⊓ Bᗮ)ᗮ := by
    intro v hv
    have hsplit : z - (A.starProjection z - B.starProjection z) =
        (z - A.starProjection z) + B.starProjection z := by abel
    rw [hsplit, inner_add_right]
    have h1 : ⟪v, z - A.starProjection z⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hv.1 (Submodule.sub_starProjection_mem_orthogonal z)
    have h2 : ⟪v, B.starProjection z⟫_ℝ = 0 := by
      have := hv.2 (B.starProjection z) (Submodule.starProjection_apply_mem B z)
      rwa [real_inner_comm]
    rw [h1, h2, add_zero]
  have heq : (A ⊓ Bᗮ).starProjection z = A.starProjection z - B.starProjection z :=
    starProjection_unique (A ⊓ Bᗮ) z (A.starProjection z - B.starProjection z) ⟨hmem_A, hmem_Bo⟩ horth_AB
  rw [heq]
  have hsplit : z - (A.starProjection z - B.starProjection z) =
      (z - A.starProjection z) + B.starProjection z := by abel
  rw [hsplit, norm_add_sq_real]
  have horth : ⟪z - A.starProjection z, B.starProjection z⟫_ℝ = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal
      (hBA (Submodule.starProjection_apply_mem B z))
      (Submodule.sub_starProjection_mem_orthogonal z)
    rwa [real_inner_comm]
  rw [horth]; ring

/-- Helper for Theorem 6.2(iii): bright-subspace orthogonal-projection gap bound. -/
private lemma block_sat_bright_gap {m N q m_i : ℕ} (hq : 0 < q)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ)
    (S_q T_tail : Matrix (Fin m_i) (Fin (q * m_i)) ℝ)
    (τ_q ε_C δ : ℝ)
    (hτ_nn : 0 ≤ τ_q)
    (hcoeff : δ + (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 = ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2)
    (hW_clm : matCLM W_C = (blockSheetIso q hO_iso).adjoint.comp Ψ_C)
    (hWWT_ub : (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef)
    (hSq_SqT : S_q * S_qᵀ = (q : ℝ) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ))
    (hT_tail_norm : ‖T_tail‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q)
    (L_bright L_dark U_qi : Submodule ℝ (SheetSpace N))
    [FiniteDimensional ℝ L_bright] [FiniteDimensional ℝ L_dark] [FiniteDimensional ℝ U_qi]
    [L_bright.HasOrthogonalProjection] [U_qi.HasOrthogonalProjection]
    (hLdark_def : L_dark = (LinearMap.ker (matCLM (S_q * W_C + T_tail)).toLinearMap).map Ψ_C.toLinearMap)
    (hLbright_def : L_bright = LinearMap.range Ψ_C.toLinearMap ⊓ L_darkᗮ)
    (hUqi_def : U_qi = LinearMap.range ((blockSheetIso q hO_iso).comp (matCLM ((1 / Real.sqrt q) • S_qᵀ))).toLinearMap)
    (hUqi_dim : Module.finrank ℝ U_qi = m_i)
    (hLbright_dim : Module.finrank ℝ L_bright = m_i) :
    ‖L_bright.starProjection - U_qi.starProjection‖ ≤
      Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2) := by
  have : L_dark.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  set L_C : Submodule ℝ (SheetSpace N) := LinearMap.range Ψ_C.toLinearMap
  have hFD_LC : FiniteDimensional ℝ L_C := Module.Finite.range Ψ_C.toLinearMap
  have : L_C.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  set P_qi : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N := blockSheetIso q hO_iso
  set S_u : Matrix (Fin (q * m_i)) (Fin m_i) ℝ := (1 / Real.sqrt q) • S_qᵀ
  have hSu_iso : S_uᵀ * S_u = 1 := by
    dsimp only [S_u]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hSq_SqT, smul_smul]
    have hc : 1 / Real.sqrt q * (1 / Real.sqrt q) * (q : ℝ) = 1 := by
      field_simp [hsqrt_pos.ne']; exact (Real.sq_sqrt hq_pos.le).symm
    rw [hc, one_smul]
  set U_map : EuclideanSpace ℝ (Fin m_i) →L[ℝ] SheetSpace N := P_qi.comp (matCLM S_u)
  have hU_map_norm : ∀ u : EuclideanSpace ℝ (Fin m_i), ‖U_map u‖ = ‖u‖ := fun u => by
    dsimp only [U_map]; rw [ContinuousLinearMap.comp_apply, blockSheetIso_norm]
    have hsq : ‖matCLM S_u u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hSu_iso,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hU_map_iso : U_map.adjoint.comp U_map = 1 := by
    dsimp only [U_map]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc P_qi.adjoint, blockSheetIso_iso, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hSu_iso, matCLM_one]
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin (q * m_i)), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hP_LC : ∀ z, L_C.starProjection z = Ψ_C (Ψ_C.adjoint z) :=
    starProjection_range_of_isometry Ψ_C hΨ_iso
  have hP_Uqi : ∀ z, U_qi.starProjection z = U_map (U_map.adjoint z) := by
    subst hUqi_def; exact starProjection_range_of_isometry U_map hU_map_iso
  have hUqi_on_Ψ : ∀ w : EuclideanSpace ℝ (Fin (q * m_i)),
      ‖U_qi.starProjection (Ψ_C w)‖ = (1 / Real.sqrt q) * ‖matCLM (S_q * W_C) w‖ := fun w => by
    rw [hP_Uqi, hU_map_norm]
    dsimp only [U_map]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply P_qi.adjoint, ← hW_clm, matCLM_adjoint,
      ← ContinuousLinearMap.comp_apply, matCLM_comp]
    dsimp only [S_u]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, matCLM_smul,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hLd_le_LC : L_dark ≤ L_C := by
    rw [hLdark_def]; exact fun _ ⟨w, _, hw⟩ => ⟨w, hw⟩
  set bound := Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2)
  have hbound_nn : 0 ≤ bound := Real.sqrt_nonneg _
  rw [show L_bright.starProjection - U_qi.starProjection = -(U_qi.starProjection - L_bright.starProjection) by abel,
    norm_neg]
  refine equal_dim_orthProj_gap_le U_qi L_bright (by rw [hUqi_dim, hLbright_dim]) hbound_nn fun v hv => ?_
  rw [hUqi_def] at hv
  rcases hv with ⟨u, rfl⟩
  have hv_norm : ‖U_map u‖ = ‖u‖ := hU_map_norm u
  have hterm1 : ‖U_map u - L_C.starProjection (U_map u)‖ ^ 2 ≤ δ * ‖u‖ ^ 2 := by
    have hpyth : ‖U_map u - L_C.starProjection (U_map u)‖ ^ 2 + ‖L_C.starProjection (U_map u)‖ ^ 2 =
        ‖U_map u‖ ^ 2 := by
      have horth : ⟪U_map u - L_C.starProjection (U_map u), L_C.starProjection (U_map u)⟫_ℝ = 0 := by
        have := Submodule.inner_right_of_mem_orthogonal (K := L_C)
          (Submodule.starProjection_apply_mem L_C (U_map u))
          (Submodule.sub_starProjection_mem_orthogonal (U_map u))
        rwa [real_inner_comm]
      have hsplit : U_map u = (U_map u - L_C.starProjection (U_map u)) + L_C.starProjection (U_map u) := by abel
      conv_rhs => rw [hsplit]
      rw [norm_add_sq_real, horth]; ring
    set η : EuclideanSpace ℝ (Fin (q * m_i)) := matCLM S_u u
    have hη_norm : ‖η‖ = ‖u‖ := by
      have hsq : ‖η‖ ^ 2 = ‖u‖ ^ 2 := by
        dsimp only [η]
        rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hSu_iso,
          Matrix.one_mulVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hLC_norm : ‖L_C.starProjection (U_map u)‖ ^ 2 = (W_Cᵀ *ᵥ η.ofLp) ⬝ᵥ (W_Cᵀ *ᵥ η.ofLp) := by
      rw [hP_LC, hΨ_norm]
      have hΨadj : Ψ_C.adjoint (U_map u) = matCLM W_Cᵀ η := by
        dsimp only [U_map, η]
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply Ψ_C.adjoint,
          ← matCLM_adjoint, hW_clm, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      rw [hΨadj, matCLM_apply, norm_toLp_sq]
    have h0 := hWWT_ub.dotProduct_mulVec_nonneg η.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dotProduct, hη_norm] at h0
    rw [dotProduct_mulVec_self, Matrix.transpose_transpose] at hLC_norm
    rw [hv_norm] at hpyth
    linarith [hpyth, hLC_norm, h0]
  have hterm2 : ‖L_dark.starProjection (U_map u)‖ ^ 2 ≤
      (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 * ‖u‖ ^ 2 := by
    set d_vec := L_dark.starProjection (U_map u)
    have hd_mem : d_vec ∈ L_dark := Submodule.starProjection_apply_mem L_dark (U_map u)
    rw [hLdark_def] at hd_mem
    rcases hd_mem with ⟨w, hw_ker, hd_eq⟩
    have h1 : ‖d_vec‖ ^ 2 = ⟪d_vec, U_map u⟫_ℝ := by
      have horth : ⟪d_vec, U_map u - d_vec⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem L_dark (U_map u))
          (Submodule.sub_starProjection_mem_orthogonal (U_map u))
      rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at horth
      exact horth.symm
    have h2 : ⟪d_vec, U_map u⟫_ℝ = ⟪U_qi.starProjection (Ψ_C w), U_map u⟫_ℝ := by
      rw [← hd_eq]
      have horth : ⟪Ψ_C w - U_qi.starProjection (Ψ_C w), U_map u⟫_ℝ = 0 := by
        have hmem : U_map u ∈ U_qi := by rw [hUqi_def]; exact ⟨u, rfl⟩
        have := Submodule.inner_right_of_mem_orthogonal (K := U_qi) hmem
          (Submodule.sub_starProjection_mem_orthogonal (Ψ_C w))
        rwa [real_inner_comm]
      rw [inner_sub_left, sub_eq_zero] at horth; exact horth
    have h3 : ‖U_qi.starProjection (Ψ_C w)‖ ≤ Real.sqrt (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q * ‖d_vec‖ := by
      rw [hUqi_on_Ψ w]
      have hSW_eq : matCLM (S_q * W_C) w = -(matCLM T_tail w) := by
        have h0 : matCLM (S_q * W_C + T_tail) w = 0 := hw_ker
        rw [matCLM_add, add_apply] at h0
        exact eq_neg_of_add_eq_zero_left h0
      rw [hSW_eq, norm_neg]
      have hwn : ‖w‖ = ‖d_vec‖ := by rw [← hd_eq]; exact (hΨ_norm w).symm
      have hT : ‖matCLM T_tail w‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q * ‖d_vec‖ := by
        rw [← hwn]
        have h := (matCLM T_tail).le_opNorm w
        rw [matCLM_norm] at h
        exact h.trans (mul_le_mul_of_nonneg_right hT_tail_norm (norm_nonneg w))
      calc (1 / Real.sqrt q) * ‖matCLM T_tail w‖
          ≤ (1 / Real.sqrt q) * (Real.sqrt ((m - q : ℕ) : ℝ) * τ_q * ‖d_vec‖) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ = Real.sqrt (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q * ‖d_vec‖ := by
            rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
    have h4 : ‖d_vec‖ ^ 2 ≤ (Real.sqrt (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q * ‖d_vec‖) * ‖u‖ := by
      rw [h1, h2]
      calc ⟪U_qi.starProjection (Ψ_C w), U_map u⟫_ℝ
          ≤ ‖U_qi.starProjection (Ψ_C w)‖ * ‖U_map u‖ := real_inner_le_norm _ _
        _ = ‖U_qi.starProjection (Ψ_C w)‖ * ‖u‖ := by rw [hv_norm]
        _ ≤ (Real.sqrt (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q * ‖d_vec‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg u)
    have h5 : ‖d_vec‖ ≤ Real.sqrt (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q * ‖u‖ := by
      by_cases hd0 : ‖d_vec‖ = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < ‖d_vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        nlinarith
    have h6 := pow_le_pow_left₀ (norm_nonneg d_vec) h5 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hq_pos.le)] at h6
  have hsq : ‖U_map u - L_bright.starProjection (U_map u)‖ ^ 2 ≤ (bound * ‖U_map u‖) ^ 2 := by
    have hLb_eq : L_bright = L_C ⊓ L_darkᗮ := hLbright_def
    have hproj_eq : ‖U_map u - L_bright.starProjection (U_map u)‖ ^ 2 =
        ‖U_map u - L_C.starProjection (U_map u)‖ ^ 2 + ‖L_dark.starProjection (U_map u)‖ ^ 2 := by
      subst hLb_eq; exact starProjection_inf_orth_norm_sq L_C L_dark hLd_le_LC (U_map u)
    rw [hproj_eq, hv_norm, mul_pow, Real.sq_sqrt (by positivity)]
    have hsum := add_le_add hterm1 hterm2
    have hrhs : δ * ‖u‖ ^ 2 + (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 * ‖u‖ ^ 2 =
        (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2) * ‖u‖ ^ 2 := by rw [← hcoeff]; ring
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hbound_nn (norm_nonneg _))

/-- Helper for Theorem 6.2(iii): exact subspace dimensions and simultaneous projection gap eq. (6.7). -/
private lemma block_sat_part_iii_subspaces {m N q m_i : ℕ} (hq : 0 < q) (hqm : q ≤ m) (hmi : 0 < m_i)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (X_C : Matrix (Fin N) (Fin (q * m_i)) ℝ)
    (W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ)
    (S_q T_tail : Matrix (Fin m_i) (Fin (q * m_i)) ℝ)
    (τ_q ε_C δ : ℝ)
    (hτ_nn : 0 ≤ τ_q)
    (hδ_def : δ = ε_C ^ 2 + τ_q ^ 2)
    (hW_clm : matCLM W_C = (blockSheetIso q hO_iso).adjoint.comp Ψ_C)
    (hWTW_ub : (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef)
    (hWWT_ub : (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef)
    (hX_core_eq : (O_i * O_iᵀ) * X_C = O_i * (S_q * W_C + T_tail))
    (hSq_def : S_q = Matrix.of fun c row => if (finProdFinEquiv.symm row).2 = c then 1 else 0)
    (hSq_SqT : S_q * S_qᵀ = (q : ℝ) • (1 : Matrix (Fin m_i) (Fin m_i) ℝ))
    (hT_tail_norm : ‖T_tail‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q)
    (hCcore_last_pos : 0 < singVal (S_q * W_C + T_tail)
      ⟨m_i - 1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩) :
    ∃ (L_bright L_dark U_qi Z_qi : Submodule ℝ (SheetSpace N)),
      FiniteDimensional ℝ L_bright ∧ FiniteDimensional ℝ L_dark ∧
      FiniteDimensional ℝ U_qi ∧ FiniteDimensional ℝ Z_qi ∧
      (∀ ψ : SheetSpace N, ψ ∈ L_dark ↔
        ∃ w : EuclideanSpace ℝ (Fin (q * m_i)), ψ = Ψ_C w ∧ matCLM ((O_i * O_iᵀ) * X_C) w = 0) ∧
      L_bright = LinearMap.range Ψ_C.toLinearMap ⊓ L_darkᗮ ∧
      (∀ ψ : SheetSpace N, ψ ∈ U_qi ↔
        ∃ u : EuclideanSpace ℝ (Fin m_i),
          ∀ b : ℕ, ψ b = if b < q then (1 / Real.sqrt q) • matCLM O_i u else 0) ∧
      (∀ ψ : SheetSpace N, ψ ∈ Z_qi ↔
        (∀ b : ℕ, q ≤ b → ψ b = 0) ∧
        (∀ b : Fin q, ∃ u : EuclideanSpace ℝ (Fin m_i), ψ b.1 = matCLM O_i u) ∧
        (∑ b : Fin q, ψ b.1) = 0) ∧
      Module.finrank ℝ L_bright = m_i ∧
      Module.finrank ℝ U_qi = m_i ∧
      Module.finrank ℝ L_dark = (q - 1) * m_i ∧
      Module.finrank ℝ Z_qi = (q - 1) * m_i ∧
      (∀ [FiniteDimensional ℝ L_bright] [FiniteDimensional ℝ L_dark]
         [FiniteDimensional ℝ U_qi] [FiniteDimensional ℝ Z_qi],
        have : L_bright.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
        have : L_dark.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
        have : U_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
        have : Z_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
        max ‖L_bright.starProjection - U_qi.starProjection‖
            ‖L_dark.starProjection - Z_qi.starProjection‖ ≤
          Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2)) := by
  have hr_ge_mi : m_i ≤ q * m_i := Nat.le_mul_of_pos_left m_i hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hΨ_norm : ∀ x : EuclideanSpace ℝ (Fin (q * m_i)), ‖Ψ_C x‖ = ‖x‖ := fun x => by
    have hsq : ‖Ψ_C x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
        one_apply_eq_self]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hΨ_inner : ∀ x y : EuclideanSpace ℝ (Fin (q * m_i)), ⟪Ψ_C x, Ψ_C y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΨ_iso,
      one_apply_eq_self]
  have hΨ_inj : Function.Injective Ψ_C.toLinearMap := fun x y hxy => by
    have h0 : ‖Ψ_C (x - y)‖ = 0 := by rw [map_sub, show Ψ_C x = Ψ_C y from hxy, sub_self, norm_zero]
    rw [hΨ_norm] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hO_norm : ∀ u : EuclideanSpace ℝ (Fin m_i), ‖matCLM O_i u‖ = ‖u‖ := fun u => by
    have hsq : ‖matCLM O_i u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hO_iso,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  set P_qi : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N := blockSheetIso q hO_iso
  have hPqi_norm : ∀ a, ‖P_qi a‖ = ‖a‖ := blockSheetIso_norm q hO_iso
  have hPqi_iso : P_qi.adjoint.comp P_qi = 1 := blockSheetIso_iso q hO_iso
  set C_core : Matrix (Fin m_i) (Fin (q * m_i)) ℝ := S_q * W_C + T_tail
  set K_w : Submodule ℝ (EuclideanSpace ℝ (Fin (q * m_i))) := LinearMap.ker (matCLM C_core).toLinearMap
  set L_C : Submodule ℝ (SheetSpace N) := LinearMap.range Ψ_C.toLinearMap
  set L_dark : Submodule ℝ (SheetSpace N) := K_w.map Ψ_C.toLinearMap
  set L_bright : Submodule ℝ (SheetSpace N) := L_C ⊓ L_darkᗮ
  set S_u : Matrix (Fin (q * m_i)) (Fin m_i) ℝ := (1 / Real.sqrt q) • S_qᵀ
  have hSu_iso : S_uᵀ * S_u = 1 := by
    dsimp only [S_u]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hSq_SqT, smul_smul]
    have hc : 1 / Real.sqrt q * (1 / Real.sqrt q) * (q : ℝ) = 1 := by
      field_simp [hsqrt_pos.ne']; exact (Real.sq_sqrt hq_pos.le).symm
    rw [hc, one_smul]
  set U_map : EuclideanSpace ℝ (Fin m_i) →L[ℝ] SheetSpace N := P_qi.comp (matCLM S_u)
  have hU_map_norm : ∀ u : EuclideanSpace ℝ (Fin m_i), ‖U_map u‖ = ‖u‖ := fun u => by
    dsimp only [U_map]; rw [ContinuousLinearMap.comp_apply, hPqi_norm]
    have hsq : ‖matCLM S_u u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [matCLM_apply, norm_toLp_sq, norm_sq_eq_dotProduct, dotProduct_mulVec_self, hSu_iso,
        Matrix.one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hU_map_iso : U_map.adjoint.comp U_map = 1 := by
    dsimp only [U_map]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc P_qi.adjoint, hPqi_iso, clm_one_comp,
      matCLM_adjoint, matCLM_comp, hSu_iso, matCLM_one]
  have hU_map_inj : Function.Injective U_map.toLinearMap := fun u₁ u₂ hu => by
    have h0 : ‖U_map (u₁ - u₂)‖ = 0 := by rw [map_sub, show U_map u₁ = U_map u₂ from hu, sub_self, norm_zero]
    rw [hU_map_norm] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  set H_qi : Submodule ℝ (SheetSpace N) := LinearMap.range P_qi.toLinearMap
  set U_qi : Submodule ℝ (SheetSpace N) := LinearMap.range U_map.toLinearMap
  set Z_qi : Submodule ℝ (SheetSpace N) := H_qi ⊓ U_qiᗮ
  have hCcore_rank : Module.finrank ℝ (LinearMap.range (matCLM C_core).toLinearMap) = m_i := by
    apply le_antisymm
    · calc Module.finrank ℝ (LinearMap.range (matCLM C_core).toLinearMap)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m_i)) := Submodule.finrank_le _
        _ = m_i := by rw [finrank_euclideanSpace, Fintype.card_fin]
    · by_contra hlt; push Not at hlt
      set h_rk := Module.finrank ℝ (LinearMap.range (matCLM C_core).toLinearMap)
      have hcol : singVal (C_core + 0) ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ ≤
          ‖(0 : Matrix (Fin m_i) (Fin (q * m_i)) ℝ)‖ := by
        have h1 : singVal (C_core + 0) ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ ≤
            singVal (C_core + 0) ⟨h_rk, by simp only [Fintype.card_fin]; omega⟩ :=
          singVal_antitone _ (by change h_rk ≤ m_i - 1; omega)
        exact h1.trans (singVal_le_l2_opNorm_of_rank_le (by simp only [Fintype.card_fin]; omega) le_rfl)
      rw [add_zero, norm_zero] at hcol
      linarith [hCcore_last_pos]
  have hKw_dim : Module.finrank ℝ K_w = (q - 1) * m_i := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (matCLM C_core).toLinearMap
    rw [finrank_euclideanSpace, Fintype.card_fin, hCcore_rank] at hrn
    have hmul : (q - 1) * m_i + m_i = q * m_i := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hr_ge_mi]
    change Module.finrank ℝ (LinearMap.ker (matCLM C_core).toLinearMap) = (q - 1) * m_i
    omega
  have hLdark_dim : Module.finrank ℝ L_dark = (q - 1) * m_i := by
    dsimp only [L_dark]
    rw [(Submodule.equivMapOfInjective Ψ_C.toLinearMap hΨ_inj K_w).finrank_eq.symm, hKw_dim]
  have hLbright_eq : L_bright = K_wᗮ.map Ψ_C.toLinearMap := by
    ext ψ
    simp only [L_bright, L_C, Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map,
      ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨⟨w, rfl⟩, horth⟩
      refine ⟨w, fun u hu => ?_, rfl⟩
      have h0 : ⟪Ψ_C u, Ψ_C w⟫_ℝ = 0 := horth (Ψ_C u) ⟨u, hu, rfl⟩
      rwa [hΨ_inner] at h0
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, fun v hv => ?_⟩
      rcases hv with ⟨u, hu, rfl⟩
      have hv_eq : Ψ_C.toLinearMap u = Ψ_C u := rfl
      rw [hv_eq, hΨ_inner]; exact hw u hu
  have hLbright_dim : Module.finrank ℝ L_bright = m_i := by
    rw [hLbright_eq, (Submodule.equivMapOfInjective Ψ_C.toLinearMap hΨ_inj K_wᗮ).finrank_eq.symm]
    have hsum := Submodule.finrank_add_finrank_orthogonal K_w
    rw [finrank_euclideanSpace, Fintype.card_fin, hKw_dim] at hsum
    have hmul : (q - 1) * m_i + m_i = q * m_i := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hr_ge_mi]
    omega
  have hPqi_inj : Function.Injective P_qi.toLinearMap := fun x y h => by
    have h0 : ‖P_qi (x - y)‖ = 0 := by rw [map_sub, show P_qi x = P_qi y from h, sub_self, norm_zero]
    rw [hPqi_norm] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hPqi_inner : ∀ x y, ⟪P_qi x, P_qi y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hPqi_iso,
      one_apply_eq_self]
  have hUqi_dim : Module.finrank ℝ U_qi = m_i := by
    have := LinearMap.finrank_range_of_inj hU_map_inj
    simpa [U_qi, finrank_euclideanSpace] using this
  set K_u : Submodule ℝ (EuclideanSpace ℝ (Fin (q * m_i))) := LinearMap.range (matCLM S_u).toLinearMap
  have hKu_dim : Module.finrank ℝ K_u = m_i := by
    have hSu_inj : Function.Injective (matCLM S_u).toLinearMap := fun u₁ u₂ hu => by
      have h1 : matCLM (S_uᵀ * S_u) u₁ = matCLM (S_uᵀ * S_u) u₂ := by
        rw [← matCLM_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          show matCLM S_u u₁ = matCLM S_u u₂ from hu]
      simpa [hSu_iso, matCLM_one] using h1
    have := LinearMap.finrank_range_of_inj hSu_inj
    simpa [K_u, finrank_euclideanSpace] using this
  have hZqi_eq : Z_qi = K_uᗮ.map P_qi.toLinearMap := by
    ext z
    simp only [Z_qi, H_qi, U_qi, Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map,
      ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨⟨a, rfl⟩, horth⟩
      refine ⟨a, fun b hb => ?_, rfl⟩
      rcases hb with ⟨u, rfl⟩
      have h0 : ⟪P_qi (matCLM S_u u), P_qi a⟫_ℝ = 0 := horth _ ⟨u, rfl⟩
      rwa [hPqi_inner] at h0
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, rfl⟩, fun v hv => ?_⟩
      rcases hv with ⟨u, rfl⟩
      have hv_eq : U_map u = P_qi (matCLM S_u u) := rfl
      rw [hv_eq, hPqi_inner]; exact ha _ ⟨u, rfl⟩
  have hZqi_dim : Module.finrank ℝ Z_qi = (q - 1) * m_i := by
    rw [hZqi_eq, (Submodule.equivMapOfInjective P_qi.toLinearMap hPqi_inj K_uᗮ).finrank_eq.symm]
    have hsum := Submodule.finrank_add_finrank_orthogonal K_u
    rw [finrank_euclideanSpace, Fintype.card_fin, hKu_dim] at hsum
    have hmul : (q - 1) * m_i + m_i = q * m_i := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hr_ge_mi]
    omega
  have hFD_Ldark : FiniteDimensional ℝ L_dark := Module.Finite.map K_w Ψ_C.toLinearMap
  have hFD_Lbright : FiniteDimensional ℝ L_bright := by
    rw [hLbright_eq]; exact Module.Finite.map K_wᗮ Ψ_C.toLinearMap
  have hFD_Uqi : FiniteDimensional ℝ U_qi := Module.Finite.range U_map.toLinearMap
  have hFD_Zqi : FiniteDimensional ℝ Z_qi := by
    rw [hZqi_eq]; exact Module.Finite.map K_uᗮ P_qi.toLinearMap
  have hLdark_char : ∀ ψ : SheetSpace N, ψ ∈ L_dark ↔
      ∃ w : EuclideanSpace ℝ (Fin (q * m_i)), ψ = Ψ_C w ∧ matCLM ((O_i * O_iᵀ) * X_C) w = 0 := fun ψ => by
    simp only [L_dark, K_w, Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, rfl, ?_⟩
      rw [hX_core_eq, ← matCLM_comp, ContinuousLinearMap.comp_apply, hw, map_zero]
    · rintro ⟨w, rfl, hw⟩
      refine ⟨w, ?_, rfl⟩
      rw [hX_core_eq, ← matCLM_comp, ContinuousLinearMap.comp_apply] at hw
      have h0 : ‖matCLM C_core w‖ = 0 := by rw [← hO_norm, hw, norm_zero]
      exact norm_eq_zero.mp h0
  have hU_map_apply : ∀ (u : EuclideanSpace ℝ (Fin m_i)) (b : ℕ),
      U_map u b = if b < q then (1 / Real.sqrt q) • matCLM O_i u else 0 := fun u b => by
    dsimp only [U_map, P_qi]
    change blockSheetIsoFun O_i (matCLM S_u u) b = _
    dsimp only [blockSheetIsoFun]
    split_ifs with hb
    · rw [← map_smul]; congr 1; ext c
      simp only [WithLp.ofLp_toLp, matCLM_apply, Matrix.mulVec, dotProduct, S_u, hSq_def,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [Ne.symm hne]
      · simp
    · rfl
  have hUqi_char : ∀ ψ : SheetSpace N, ψ ∈ U_qi ↔
      ∃ u : EuclideanSpace ℝ (Fin m_i),
        ∀ b : ℕ, ψ b = if b < q then (1 / Real.sqrt q) • matCLM O_i u else 0 := fun ψ => by
    simp only [U_qi, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, fun b => hU_map_apply u b⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, lp.ext (funext fun b => ?_)⟩
      rw [hU_map_apply u b, hu b]
  have hHqi_char : ∀ ψ : SheetSpace N, ψ ∈ H_qi ↔
      (∀ b : ℕ, q ≤ b → ψ b = 0) ∧
      (∀ b : Fin q, ∃ u : EuclideanSpace ℝ (Fin m_i), ψ b.1 = matCLM O_i u) := fun ψ => by
    simp only [H_qi, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun b hb => ?_, fun b => ?_⟩
      · change blockSheetIsoFun O_i a b = 0
        have hnot : ¬ b < q := by omega
        simp [blockSheetIsoFun, hnot]
      · refine ⟨WithLp.toLp 2 (fun c : Fin m_i => a.ofLp (finProdFinEquiv (b, c))), ?_⟩
        change blockSheetIsoFun O_i a b.1 = _
        simp [blockSheetIsoFun, b.2]
    · rintro ⟨hsupp, hsheets⟩
      choose u hu using hsheets
      refine ⟨WithLp.toLp 2 (fun row : Fin (q * m_i) =>
        let bc := finProdFinEquiv.symm row
        (u bc.1).ofLp bc.2), lp.ext (funext fun b => ?_)⟩
      change blockSheetIsoFun O_i _ b = ψ b
      dsimp only [blockSheetIsoFun]
      split_ifs with hb
      · rw [hu ⟨b, hb⟩]; congr 1; ext c
        simp [finProdFinEquiv.symm_apply_apply]
      · exact (hsupp b (by omega)).symm
  have hZqi_char : ∀ ψ : SheetSpace N, ψ ∈ Z_qi ↔
      (∀ b : ℕ, q ≤ b → ψ b = 0) ∧
      (∀ b : Fin q, ∃ u : EuclideanSpace ℝ (Fin m_i), ψ b.1 = matCLM O_i u) ∧
      (∑ b : Fin q, ψ b.1) = 0 := fun ψ => by
    rw [show Z_qi = H_qi ⊓ U_qiᗮ from rfl, Submodule.mem_inf, hHqi_char ψ]
    constructor
    · rintro ⟨⟨hsupp, hsheets⟩, horth⟩
      refine ⟨hsupp, hsheets, ?_⟩
      choose u hu using hsheets
      have hsum_eq : ∑ b : Fin q, ψ b.1 = matCLM O_i (∑ b : Fin q, u b) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun b _ => hu b
      have hinner0 : ⟪U_map (∑ b : Fin q, u b), ψ⟫_ℝ = 0 :=
        horth (U_map (∑ b : Fin q, u b)) ⟨∑ b : Fin q, u b, rfl⟩
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range q)] at hinner0
      · rw [← Fin.sum_univ_eq_sum_range] at hinner0
        have hterm : ∑ b : Fin q, ⟪U_map (∑ b' : Fin q, u b') b.1, ψ b.1⟫_ℝ =
            (1 / Real.sqrt q) * ⟪matCLM O_i (∑ b' : Fin q, u b'), ∑ b : Fin q, ψ b.1⟫_ℝ := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU_map_apply _ b.1]
          simp only [b.2, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
        rw [hterm, ← hsum_eq, real_inner_self_eq_norm_sq] at hinner0
        have hc : (1 / Real.sqrt q : ℝ) ≠ 0 := by positivity
        have hnorm0 : ‖∑ b : Fin q, ψ b.1‖ ^ 2 = 0 := (mul_eq_zero.mp hinner0).resolve_left hc
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      · intro b hb
        have hnot : ¬ b < q := by simpa [Finset.mem_range] using hb
        rw [hU_map_apply _ b]
        simp only [hnot, ↓reduceIte, inner_zero_left]
    · rintro ⟨hsupp, hsheets, hsum0⟩
      refine ⟨⟨hsupp, hsheets⟩, ?_⟩
      rw [Submodule.mem_orthogonal]
      rintro v ⟨u, rfl⟩
      change ⟪U_map u, ψ⟫_ℝ = 0
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range q)]
      · rw [← Fin.sum_univ_eq_sum_range]
        have hterm : ∑ b : Fin q, ⟪U_map u b.1, ψ b.1⟫_ℝ =
            (1 / Real.sqrt q) * ⟪matCLM O_i u, ∑ b : Fin q, ψ b.1⟫_ℝ := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU_map_apply u b.1]
          simp only [b.2, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
        rw [hterm, hsum0, inner_zero_right, mul_zero]
      · intro b hb
        have hnot : ¬ b < q := by simpa [Finset.mem_range] using hb
        rw [hU_map_apply u b]
        simp only [hnot, ↓reduceIte, inner_zero_left]
  refine ⟨L_bright, L_dark, U_qi, Z_qi, hFD_Lbright, hFD_Ldark, hFD_Uqi, hFD_Zqi,
    hLdark_char, rfl, hUqi_char, hZqi_char, hLbright_dim, hUqi_dim, hLdark_dim, hZqi_dim, ?_⟩
  intro _ _ _ _
  have : L_bright.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : L_dark.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : U_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : Z_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : H_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : L_C.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  set bound := Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2)
  have hbound_nn : 0 ≤ bound := Real.sqrt_nonneg _
  have hcoeff : δ + (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 = ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2 := by
    rw [hδ_def, Nat.cast_sub hqm]; field_simp [hq_pos.ne']; ring
  have hP_Hqi : ∀ z, H_qi.starProjection z = P_qi (P_qi.adjoint z) :=
    starProjection_range_of_isometry P_qi hPqi_iso
  have hP_Uqi : ∀ z, U_qi.starProjection z = U_map (U_map.adjoint z) :=
    starProjection_range_of_isometry U_map hU_map_iso
  have hP_LC : ∀ z, L_C.starProjection z = Ψ_C (Ψ_C.adjoint z) :=
    starProjection_range_of_isometry Ψ_C hΨ_iso
  have hUqi_on_Ψ : ∀ w : EuclideanSpace ℝ (Fin (q * m_i)),
      ‖U_qi.starProjection (Ψ_C w)‖ = (1 / Real.sqrt q) * ‖matCLM (S_q * W_C) w‖ := fun w => by
    rw [hP_Uqi, hU_map_norm]
    dsimp only [U_map]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply P_qi.adjoint, ← hW_clm, matCLM_adjoint,
      ← ContinuousLinearMap.comp_apply, matCLM_comp]
    dsimp only [S_u]
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, matCLM_smul,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hU_le_H : U_qi ≤ H_qi := fun _ ⟨u, hu⟩ => ⟨matCLM S_u u, hu⟩
  have hLd_le_LC : L_dark ≤ L_C := fun _ ⟨w, _, hw⟩ => ⟨w, hw⟩
  -- Bound 1: `‖L_dark.starProjection - Z_qi.starProjection‖ ≤ bound`
  have hdark_gap : ‖L_dark.starProjection - Z_qi.starProjection‖ ≤ bound := by
    refine equal_dim_orthProj_gap_le L_dark Z_qi (by rw [hLdark_dim, hZqi_dim]) hbound_nn fun ψ hψ => ?_
    rcases hψ with ⟨w, hw_ker, rfl⟩
    have hψ_norm : ‖Ψ_C w‖ = ‖w‖ := hΨ_norm w
    have hterm1 : ‖Ψ_C w - H_qi.starProjection (Ψ_C w)‖ ^ 2 ≤ δ * ‖w‖ ^ 2 := by
      have hpyth : ‖Ψ_C w - H_qi.starProjection (Ψ_C w)‖ ^ 2 + ‖H_qi.starProjection (Ψ_C w)‖ ^ 2 =
          ‖Ψ_C w‖ ^ 2 := by
        have horth : ⟪Ψ_C w - H_qi.starProjection (Ψ_C w), H_qi.starProjection (Ψ_C w)⟫_ℝ = 0 := by
          have := Submodule.inner_right_of_mem_orthogonal (K := H_qi)
            (Submodule.starProjection_apply_mem H_qi (Ψ_C w))
            (Submodule.sub_starProjection_mem_orthogonal (Ψ_C w))
          rwa [real_inner_comm]
        have hsplit : Ψ_C w = (Ψ_C w - H_qi.starProjection (Ψ_C w)) + H_qi.starProjection (Ψ_C w) := by abel
        conv_rhs => rw [hsplit]
        rw [norm_add_sq_real, horth]; ring
      have hHnorm : ‖H_qi.starProjection (Ψ_C w)‖ ^ 2 = (W_C *ᵥ w.ofLp) ⬝ᵥ (W_C *ᵥ w.ofLp) := by
        rw [hP_Hqi, hPqi_norm, ← ContinuousLinearMap.comp_apply, ← hW_clm, matCLM_apply,
          norm_toLp_sq]
      have h0 := hWTW_ub.dotProduct_mulVec_nonneg w.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, ← dotProduct_mulVec_self,
        ← norm_sq_eq_dotProduct] at h0
      rw [hψ_norm] at hpyth
      linarith [hpyth, hHnorm, h0]
    have hterm2 : ‖U_qi.starProjection (Ψ_C w)‖ ^ 2 ≤ (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 * ‖w‖ ^ 2 := by
      rw [hUqi_on_Ψ w, mul_pow, one_div, inv_pow, Real.sq_sqrt hq_pos.le]
      have hSW_eq : matCLM (S_q * W_C) w = -(matCLM T_tail w) := by
        have h0 : matCLM C_core w = 0 := hw_ker
        dsimp only [C_core] at h0
        rw [matCLM_add, add_apply] at h0
        exact eq_neg_of_add_eq_zero_left h0
      rw [hSW_eq, norm_neg]
      have hT_le : ‖matCLM T_tail w‖ ^ 2 ≤ ((m - q : ℕ) : ℝ) * τ_q ^ 2 * ‖w‖ ^ 2 := by
        have h1 := (matCLM T_tail).le_opNorm w
        rw [matCLM_norm] at h1
        have h2 : ‖matCLM T_tail w‖ ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q * ‖w‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hT_tail_norm (norm_nonneg w))
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h3
      calc (q : ℝ)⁻¹ * ‖matCLM T_tail w‖ ^ 2
          ≤ (q : ℝ)⁻¹ * (((m - q : ℕ) : ℝ) * τ_q ^ 2 * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hq_pos.le)
        _ = (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 * ‖w‖ ^ 2 := by ring
    have hsq : ‖Ψ_C w - Z_qi.starProjection (Ψ_C w)‖ ^ 2 ≤ (bound * ‖Ψ_C w‖) ^ 2 := by
      rw [starProjection_inf_orth_norm_sq H_qi U_qi hU_le_H, hψ_norm, mul_pow,
        Real.sq_sqrt (by positivity)]
      have hsum := add_le_add hterm1 hterm2
      have hrhs : δ * ‖w‖ ^ 2 + (((m - q : ℕ) : ℝ) / (q : ℝ)) * τ_q ^ 2 * ‖w‖ ^ 2 =
          (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2) * ‖w‖ ^ 2 := by rw [← hcoeff]; ring
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hbound_nn (norm_nonneg _))
  -- Bound 2: `‖L_bright.starProjection - U_qi.starProjection‖ ≤ bound`
  have hbright_gap : ‖L_bright.starProjection - U_qi.starProjection‖ ≤ bound :=
    block_sat_bright_gap hq hO_iso Ψ_C hΨ_iso W_C S_q T_tail τ_q ε_C δ hτ_nn hcoeff hW_clm hWWT_ub
      hSq_SqT hT_tail_norm L_bright L_dark U_qi rfl rfl rfl hUqi_dim hLbright_dim
  exact max_le hbright_gap hdark_gap

/-- **Theorem 6.2 (`thm:block-saturation`, eqs. (6.4)–(6.7))**:
Balanced `q`-sheet saturation for arbitrary eigenvalue multiplicity `m_i ≥ 1` and cluster size
`r = q * m_i` (`1 ≤ q ≤ m`), with orthonormal eigenspace basis `O_i : Matrix (Fin N) (Fin m_i) ℝ`
(`O_iᵀ * O_i = 1`, `P_i = O_i * O_iᵀ`), `m`-sheet supported isometric lifted cluster
`Ψ_C : ℝ^{q m_i} →L SheetSpace N`, and physical cluster `X_C = ∑_{b < m} Ψ_C^{(b)}`:
- **(i)** Bilateral near-orthogonality `0 ⪯ I_r - W_Cᵀ W_C ⪯ δ I_r`, `0 ⪯ I_r - W_C W_Cᵀ ⪯ δ I_r`,
  and per-sheet energies `m_i - δ ≤ frobNormSq (P_i * Ψ_C^{(b)}) ≤ m_i` and
  `m_i - δ ≤ frobNormSq Ψ_C^{(b)} ≤ m_i + δ` for every `b : Fin q`.
- **(ii)** When `δ < 1`: for every `p : Fin m_i`, `|σ_p(X_C) - √q| ≤ ρ + ‖ΔX_C‖` and
  `σ_{m_i - 1}(X_C) ≥ √q - ρ` (eq. (6.5)); `m_i (max 0 (√q - ρ))² ≤ frobNormSq X_C ≤ m_i (√q + ρ)² + frobNormSq ΔX_C`
  (eq. (6.6)); and `∃ ℓ, 1 - ρ / √q ≤ ‖x_ℓ‖`.
- **(iii)** When `ρ < √q`: leading `m_i` left singular vectors obey `‖(1 - P_i) U_{m_i}‖ ≤ ‖ΔX_C‖ / (√q - ρ)`,
  exact dimensions `dim L_bright = m_i = dim U_{q,i}` and `dim L_dark = (q - 1) m_i = dim Z_{q,i}`,
  and simultaneous orthogonal-projection gap eq. (6.7):
  `max ‖P_{L_bright} - P_{U_{q,i}}‖ ‖P_{L_dark} - P_{Z_{q,i}}‖ ≤ √(ε_C² + (m / q) τ_q²)`. -/
theorem theorem_block_saturation {m N q m_i : ℕ} (hq : 0 < q) (hqm : q ≤ m) (hmi : 0 < m_i)
    {O_i : Matrix (Fin N) (Fin m_i) ℝ} (hO_iso : O_iᵀ * O_i = 1)
    (Ψ_C : EuclideanSpace ℝ (Fin (q * m_i)) →L[ℝ] SheetSpace N)
    (hΨ_iso : Ψ_C.adjoint.comp Ψ_C = 1)
    (hΨ_supp : ∀ (x : EuclideanSpace ℝ (Fin (q * m_i))) (b : ℕ), m ≤ b → Ψ_C x b = 0)
    (X_C : Matrix (Fin N) (Fin (q * m_i)) ℝ)
    (hX_sum : ∀ (a : Fin N) (ℓ : Fin (q * m_i)),
      X_C a ℓ = ∑ b : Fin m, (Ψ_C (stdBasisVec ℓ) b.1).ofLp a) :
    let P_i : Matrix (Fin N) (Fin N) ℝ := O_i * O_iᵀ
    let ΔX_C : Matrix (Fin N) (Fin (q * m_i)) ℝ := (1 - P_i) * X_C
    let W_C : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ :=
      Matrix.of fun row ℓ =>
        let bc := finProdFinEquiv.symm row
        (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) bc.1.1).ofLp) bc.2
    let τ_q : ℝ := opFrobNorm (((sheetShift N) ^ q).comp Ψ_C)
    let ε_C : ℝ := opFrobNorm ((1 - sheetMap P_i).comp Ψ_C)
    let δ : ℝ := ε_C ^ 2 + τ_q ^ 2
    let ρ : ℝ := Real.sqrt q * δ + Real.sqrt ((m - q : ℕ) : ℝ) * τ_q
    -- Part (i): bilateral near-orthogonality and per-sheet energies
    (1 - W_Cᵀ * W_C).PosSemidef ∧
    (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_Cᵀ * W_C)).PosSemidef ∧
    (1 - W_C * W_Cᵀ).PosSemidef ∧
    (δ • (1 : Matrix (Fin (q * m_i)) (Fin (q * m_i)) ℝ) - (1 - W_C * W_Cᵀ)).PosSemidef ∧
    (∀ b : Fin q,
      (m_i : ℝ) - δ ≤ frobNormSq (P_i * sheetBlock Ψ_C b.1) ∧
      frobNormSq (P_i * sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) ∧
      (m_i : ℝ) - δ ≤ frobNormSq (sheetBlock Ψ_C b.1) ∧
      frobNormSq (sheetBlock Ψ_C b.1) ≤ (m_i : ℝ) + δ) ∧
    -- Part (ii): `√q` singular-value amplification & energy conservation (eqs. (6.5)–(6.6))
    (δ < 1 →
      (∀ p : Fin m_i,
        |singVal X_C ⟨p.1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ - Real.sqrt q| ≤
          ρ + ‖ΔX_C‖) ∧
      Real.sqrt q - ρ ≤ singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ ∧
      (m_i : ℝ) * (max 0 (Real.sqrt q - ρ)) ^ 2 ≤ frobNormSq X_C ∧
      frobNormSq X_C ≤ (m_i : ℝ) * (Real.sqrt q + ρ) ^ 2 + frobNormSq ΔX_C ∧
      (∃ ℓ : Fin (q * m_i), 1 - ρ / Real.sqrt q ≤ ‖matCLM X_C (stdBasisVec ℓ)‖)) ∧
    -- Part (iii): SVD error, exact dimensions, and simultaneous projection gap (eq. (6.7))
    (ρ < Real.sqrt q →
      -- Leading `m_i` SVD error bound
      (∀ (U : Matrix (Fin N) (Fin m_i) ℝ) (W : Matrix (Fin (q * m_i)) (Fin m_i) ℝ)
         (σ : Fin m_i → ℝ),
        Wᵀ * W = 1 →
        (∀ p : Fin m_i, singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; have := Nat.le_mul_of_pos_left m_i hq; omega⟩ ≤ σ p) →
        X_C * W = U * Matrix.diagonal σ →
        ‖(1 - P_i) * U‖ ≤ ‖ΔX_C‖ / (Real.sqrt q - ρ)) ∧
      -- Constructive subspace alignment on `L_bright`, `L_dark`, `U_{q,i}`, `Z_{q,i}` (eq. (6.7))
      (∃ (L_bright L_dark U_qi Z_qi : Submodule ℝ (SheetSpace N)),
        FiniteDimensional ℝ L_bright ∧ FiniteDimensional ℝ L_dark ∧
        FiniteDimensional ℝ U_qi ∧ FiniteDimensional ℝ Z_qi ∧
        (∀ ψ : SheetSpace N, ψ ∈ L_dark ↔
          ∃ w : EuclideanSpace ℝ (Fin (q * m_i)), ψ = Ψ_C w ∧ matCLM (P_i * X_C) w = 0) ∧
        L_bright = LinearMap.range Ψ_C.toLinearMap ⊓ L_darkᗮ ∧
        (∀ ψ : SheetSpace N, ψ ∈ U_qi ↔
          ∃ u : EuclideanSpace ℝ (Fin m_i),
            ∀ b : ℕ, ψ b = if b < q then (1 / Real.sqrt q) • matCLM O_i u else 0) ∧
        (∀ ψ : SheetSpace N, ψ ∈ Z_qi ↔
          (∀ b : ℕ, q ≤ b → ψ b = 0) ∧
          (∀ b : Fin q, ∃ u : EuclideanSpace ℝ (Fin m_i), ψ b.1 = matCLM O_i u) ∧
          (∑ b : Fin q, ψ b.1) = 0) ∧
        Module.finrank ℝ L_bright = m_i ∧
        Module.finrank ℝ U_qi = m_i ∧
        Module.finrank ℝ L_dark = (q - 1) * m_i ∧
        Module.finrank ℝ Z_qi = (q - 1) * m_i ∧
        (∀ [FiniteDimensional ℝ L_bright] [FiniteDimensional ℝ L_dark]
           [FiniteDimensional ℝ U_qi] [FiniteDimensional ℝ Z_qi],
          have : L_bright.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
          have : L_dark.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
          have : U_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
          have : Z_qi.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
          max ‖L_bright.starProjection - U_qi.starProjection‖
              ‖L_dark.starProjection - Z_qi.starProjection‖ ≤
            Real.sqrt (ε_C ^ 2 + ((m : ℝ) / (q : ℝ)) * τ_q ^ 2)))) := by
  intro P_i ΔX_C W_C τ_q ε_C δ ρ
  have hr_ge_mi : m_i ≤ q * m_i := Nat.le_mul_of_pos_left m_i hq
  have hP_sym : P_iᵀ = P_i := by
    dsimp only [P_i]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P_i * P_i = P_i := by
    dsimp only [P_i]
    rw [Matrix.mul_assoc O_i O_iᵀ, ← Matrix.mul_assoc O_iᵀ O_i, hO_iso, Matrix.one_mul]
  obtain ⟨hW_clm, _, _, hWTW_psd, hWTW_ub, hWWT_psd, hWWT_ub, hsheet_sat⟩ :=
    block_sat_part_i hqm hO_iso Ψ_C hΨ_iso hΨ_supp
  set S_q : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
    Matrix.of fun c row => if (finProdFinEquiv.symm row).2 = c then 1 else 0
  set T_tail : Matrix (Fin m_i) (Fin (q * m_i)) ℝ :=
    Matrix.of fun c ℓ => ∑ b ∈ Finset.Ico q m, (O_iᵀ *ᵥ (Ψ_C (stdBasisVec ℓ) b).ofLp) c
  set C_core : Matrix (Fin m_i) (Fin (q * m_i)) ℝ := S_q * W_C + T_tail
  obtain ⟨hX_core_eq, hSq_SqT, hT_tail_norm, hsingVal_O_mul, hCcore_sv⟩ :=
    block_sat_core_setup hq hqm hO_iso Ψ_C hΨ_iso hΨ_supp X_C hX_sum
  have hX_split : X_C = P_i * X_C + ΔX_C := by
    dsimp only [ΔX_C]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have horth_X : (P_i * X_C)ᵀ * ΔX_C = 0 := by
    dsimp only [ΔX_C]
    rw [Matrix.transpose_mul, hP_sym, Matrix.mul_assoc, ← Matrix.mul_assoc P_i,
      Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  -- Assemble Parts (i), (ii), (iii)
  refine ⟨hWTW_psd, hWTW_ub, hWWT_psd, hWWT_ub, hsheet_sat,
    block_sat_part_ii hq hqm hmi hO_iso Ψ_C hΨ_iso hΨ_supp X_C hX_sum, ?_⟩
  · -- Part (iii): `ρ < √q`
    intro hρ_lt
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hδ_lt : δ < 1 := by
      have hτ_nn : 0 ≤ Real.sqrt ((m - q : ℕ) : ℝ) * τ_q :=
        mul_nonneg (Real.sqrt_nonneg _) (opFrobNorm_nonneg _)
      have h1 : Real.sqrt q * δ < Real.sqrt q := by dsimp only [ρ] at hρ_lt; linarith
      nlinarith
    have hdiff_pos : 0 < Real.sqrt q - ρ := by linarith
    have hCcore_last_lb : Real.sqrt q - ρ ≤
        singVal C_core ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ := by
      linarith [(abs_le.mp (hCcore_sv hδ_lt ⟨m_i - 1, Nat.sub_lt hmi Nat.zero_lt_one⟩)).1]
    have hσ_mi_lb : Real.sqrt q - ρ ≤
        singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ := by
      have horth_sv := singVal_orth_add_bounds horth_X ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩
      rw [← hX_split, hX_core_eq, hsingVal_O_mul] at horth_sv
      linarith [hCcore_last_lb, horth_sv.1]
    have hsv_ext : ∀ (U : Matrix (Fin N) (Fin m_i) ℝ) (W : Matrix (Fin (q * m_i)) (Fin m_i) ℝ)
        (σ : Fin m_i → ℝ),
        Wᵀ * W = 1 →
        (∀ p : Fin m_i, singVal X_C ⟨m_i - 1, by simp only [Fintype.card_fin]; omega⟩ ≤ σ p) →
        X_C * W = U * Matrix.diagonal σ →
        ‖(1 - P_i) * U‖ ≤ ‖ΔX_C‖ / (Real.sqrt q - ρ) := fun U W σ hW hσ hSVD =>
      (corollary_svd_extract_general hP_idem X_C).1 W U σ
        (Real.sqrt q - ρ) hW hdiff_pos (fun p => hσ_mi_lb.trans (hσ p)) hSVD
    exact ⟨hsv_ext, block_sat_part_iii_subspaces hq hqm hmi hO_iso Ψ_C hΨ_iso X_C W_C S_q T_tail
      τ_q ε_C δ (opFrobNorm_nonneg _) rfl hW_clm hWTW_ub hWWT_ub hX_core_eq rfl hSq_SqT hT_tail_norm
      (lt_of_lt_of_le hdiff_pos hCcore_last_lb)⟩

end TheoremBlockSaturation

end

end BackwardError
