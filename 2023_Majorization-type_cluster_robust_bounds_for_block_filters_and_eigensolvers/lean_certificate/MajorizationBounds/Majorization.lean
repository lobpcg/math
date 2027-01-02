module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Majorization

Core majorization theory for Section 2.3 and Lemma 2.2 of:
M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
*Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*,
SIAM J. Matrix Anal. Appl. 44(4), 1852–1878 (2023), doi:10.1137/23M1551729
(arXiv:2201.04517).
-/

@[expose] public section

open scoped BigOperators

namespace MajorizationBounds

section SortDesc

/-- Permutation that arranges `a : Fin d → ℝ` in nonincreasing order (`a^↓`). -/
noncomputable def sortDescPerm {d : ℕ} (a : Fin d → ℝ) : Equiv.Perm (Fin d) :=
  Fin.revPerm.trans (Tuple.sort a)

/-- Nonincreasing rearrangement `a^↓` of a real tuple `a : Fin d → ℝ`. -/
noncomputable def sortDesc {d : ℕ} (a : Fin d → ℝ) : Fin d → ℝ :=
  a ∘ sortDescPerm a

lemma sortDesc_antitone {d : ℕ} (a : Fin d → ℝ) : Antitone (sortDesc a) := by
  intro i j hij
  have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
  exact Tuple.monotone_sort a hrev

lemma sortDesc_eq_comp_perm {d : ℕ} (a : Fin d → ℝ) :
    sortDesc a = a ∘ sortDescPerm a := rfl

lemma sortDesc_nonneg {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (i : Fin d) :
    0 ≤ sortDesc a i :=
  ha (sortDescPerm a i)

lemma sortDesc_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (i : Fin d) :
    0 < sortDesc a i :=
  ha (sortDescPerm a i)

lemma sortDesc_mem_range {d : ℕ} (a : Fin d → ℝ) (i : Fin d) :
    ∃ j : Fin d, sortDesc a i = a j :=
  ⟨sortDescPerm a i, rfl⟩

/-- Two antitone tuples related by a permutation are equal. -/
lemma eq_of_antitone_comp_perm {d : ℕ} {a b : Fin d → ℝ} (ha : Antitone a) (hb : Antitone b)
    (σ : Equiv.Perm (Fin d)) (h : a = b ∘ σ) : a = b := by
  have hmono_b : Monotone ((b ∘ Fin.revPerm) ∘ Equiv.refl (Fin d)) :=
    fun i j hij => hb (Fin.rev_le_rev.mpr hij)
  let τ : Equiv.Perm (Fin d) := Fin.revPerm.trans (σ.trans Fin.revPerm)
  have hcomp : a ∘ Fin.revPerm = (b ∘ Fin.revPerm) ∘ τ := by
    ext i
    simp [h, τ]
  have hmono_τ : Monotone ((b ∘ Fin.revPerm) ∘ τ) := by
    rw [← hcomp]
    intro i j hij
    exact ha (Fin.rev_le_rev.mpr hij)
  have hEq := Tuple.unique_monotone hmono_τ hmono_b
  ext i
  have := congrFun hEq (Fin.rev i)
  have h1 : (a ∘ Fin.revPerm) (Fin.rev i) = (b ∘ Fin.revPerm) (Fin.rev i) := by
    rw [hcomp]; simpa using this
  simpa using h1

lemma sortDesc_eq_self_of_antitone {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a) :
    sortDesc a = a :=
  eq_of_antitone_comp_perm (sortDesc_antitone a) ha (sortDescPerm a) rfl

lemma sortDesc_comp_perm {d : ℕ} (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    sortDesc (a ∘ σ) = sortDesc a := by
  refine eq_of_antitone_comp_perm (sortDesc_antitone (a ∘ σ)) (sortDesc_antitone a)
    ((sortDescPerm (a ∘ σ)).trans (σ.trans (sortDescPerm a).symm)) ?_
  ext i
  simp [sortDesc]

lemma sum_sortDesc_eq {d : ℕ} (a : Fin d → ℝ) :
    ∑ i : Fin d, sortDesc a i = ∑ i : Fin d, a i := by
  simpa [sortDesc] using Equiv.sum_comp (sortDescPerm a) a

lemma prod_sortDesc_eq {d : ℕ} (a : Fin d → ℝ) :
    ∏ i : Fin d, sortDesc a i = ∏ i : Fin d, a i := by
  simpa [sortDesc] using Equiv.prod_comp (sortDescPerm a) a

lemma sortDesc_comp_monotone {d : ℕ} (a : Fin d → ℝ) {f : ℝ → ℝ} (hf : Monotone f) :
    sortDesc (f ∘ a) = f ∘ sortDesc a := by
  have hanti : Antitone (f ∘ sortDesc a) := fun i j hij => hf (sortDesc_antitone a hij)
  refine eq_of_antitone_comp_perm (sortDesc_antitone (f ∘ a)) hanti
    ((sortDescPerm (f ∘ a)).trans (sortDescPerm a).symm) ?_
  ext i
  simp [sortDesc]

lemma sortDesc_comp_monotoneOn {d : ℕ} {a : Fin d → ℝ} {S : Set ℝ}
    (haS : ∀ i, a i ∈ S) {f : ℝ → ℝ} (hf : MonotoneOn f S) :
    sortDesc (f ∘ a) = f ∘ sortDesc a := by
  have hanti : Antitone (f ∘ sortDesc a) := fun i j hij =>
    hf (haS _) (haS _) (sortDesc_antitone a hij)
  refine eq_of_antitone_comp_perm (sortDesc_antitone (f ∘ a)) hanti
    ((sortDescPerm (f ∘ a)).trans (sortDescPerm a).symm) ?_
  ext i
  simp [sortDesc]

lemma sortDesc_mono {d : ℕ} {a b : Fin d → ℝ} (h : ∀ i, a i ≤ b i) :
    ∀ k : Fin d, sortDesc a k ≤ sortDesc b k := by
  intro k
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin d) := (Finset.Iic k).image (sortDescPerm a)
  let T : Finset (Fin d) := (Finset.Ici k).image (sortDescPerm b)
  have hS_card : S.card = k.1 + 1 := by
    rw [Finset.card_image_of_injective _ (sortDescPerm a).injective, Fin.card_Iic]
  have hT_card : T.card = d - k.1 := by
    rw [Finset.card_image_of_injective _ (sortDescPerm b).injective, Fin.card_Ici]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨j, hj, hEq⟩
    have hi' : sortDesc a k ≤ sortDesc a i := sortDesc_antitone a (Finset.mem_Iic.mp hi)
    have hj' : sortDesc b j ≤ sortDesc b k := sortDesc_antitone b (Finset.mem_Ici.mp hj)
    have hab : sortDesc a i ≤ sortDesc b j := by
      simpa [sortDesc, hEq] using h (sortDescPerm a i)
    linarith
  have hcard_le : (S ∪ T).card ≤ d := by
    have := Finset.card_le_univ (S ∪ T)
    simpa using this
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hT_card] at hcard_le
  omega

/-- For an antitone tuple `u`, any `(k+1)`-element subset sum is at most the top `(k+1)` prefix sum. -/
lemma sum_subset_le_sum_Iic_of_antitone {d : ℕ} {u : Fin d → ℝ} (hu : Antitone u)
    (s : Finset (Fin d)) (k : Fin d) (hs : s.card = k.1 + 1) :
    ∑ i ∈ s, u i ≤ ∑ i ∈ Finset.Iic k, u i := by
  have hIic_card : (Finset.Iic k).card = k.1 + 1 := Fin.card_Iic k
  have hdiff_card : (s \ Finset.Iic k).card = (Finset.Iic k \ s).card := by
    have h1 := Finset.card_sdiff_add_card_inter s (Finset.Iic k)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.Iic k) s
    rw [Finset.inter_comm] at h2
    omega
  have hsplit_s : ∑ i ∈ s, u i = ∑ i ∈ s \ Finset.Iic k, u i + ∑ i ∈ s ∩ Finset.Iic k, u i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s (Finset.Iic k)), Finset.sdiff_union_inter]
  have hsplit_I : ∑ i ∈ Finset.Iic k, u i =
      ∑ i ∈ Finset.Iic k \ s, u i + ∑ i ∈ Finset.Iic k ∩ s, u i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (Finset.Iic k) s), Finset.sdiff_union_inter]
  rw [hsplit_s, hsplit_I, Finset.inter_comm s (Finset.Iic k)]
  have h1 : ∑ i ∈ s \ Finset.Iic k, u i ≤ (s \ Finset.Iic k).card • u k := by
    refine Finset.sum_le_card_nsmul _ _ (u k) fun i hi => ?_
    have hnot : ¬ i ≤ k := by
      have := (Finset.mem_sdiff.mp hi).2
      simpa using this
    exact hu (le_of_not_ge hnot)
  have h2 : (Finset.Iic k \ s).card • u k ≤ ∑ i ∈ Finset.Iic k \ s, u i := by
    refine Finset.card_nsmul_le_sum _ _ (u k) fun i hi => ?_
    have hle : i ≤ k := Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1
    exact hu hle
  rw [hdiff_card] at h1
  linarith

/-- Ky Fan / top-`k` subset-sum bound: every `(k+1)`-element subset sum of `a` is bounded by
the leading `(k+1)`-prefix sum of `a^↓`. -/
lemma sum_subset_le_sum_sortDesc {d : ℕ} (a : Fin d → ℝ) (s : Finset (Fin d)) (k : Fin d)
    (hs : s.card = k.1 + 1) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ Finset.Iic k, sortDesc a i := by
  let s' : Finset (Fin d) := s.image (sortDescPerm a).symm
  have hs'_card : s'.card = k.1 + 1 := by
    rw [Finset.card_image_of_injective _ (sortDescPerm a).symm.injective, hs]
  have hsum : ∑ i ∈ s', sortDesc a i = ∑ i ∈ s, a i := by
    rw [Finset.sum_image (fun x _ y _ h => (sortDescPerm a).symm.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sortDesc]
  rw [← hsum]
  exact sum_subset_le_sum_Iic_of_antitone (sortDesc_antitone a) s' k hs'_card

/-- Product analogue of `sum_subset_le_sum_Iic_of_antitone` for nonnegative antitone tuples. -/
lemma prod_subset_le_prod_Iic_of_antitone {d : ℕ} {u : Fin d → ℝ} (hu : Antitone u)
    (hnn : ∀ i, 0 ≤ u i) (s : Finset (Fin d)) (k : Fin d) (hs : s.card = k.1 + 1) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ Finset.Iic k, u i := by
  have hIic_card : (Finset.Iic k).card = k.1 + 1 := Fin.card_Iic k
  have hdiff_card : (s \ Finset.Iic k).card = (Finset.Iic k \ s).card := by
    have h1 := Finset.card_sdiff_add_card_inter s (Finset.Iic k)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.Iic k) s
    rw [Finset.inter_comm] at h2
    omega
  have hsplit_s : ∏ i ∈ s, u i = (∏ i ∈ s \ Finset.Iic k, u i) * (∏ i ∈ s ∩ Finset.Iic k, u i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s (Finset.Iic k)), Finset.sdiff_union_inter]
  have hsplit_I : ∏ i ∈ Finset.Iic k, u i =
      (∏ i ∈ Finset.Iic k \ s, u i) * (∏ i ∈ Finset.Iic k ∩ s, u i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter (Finset.Iic k) s), Finset.sdiff_union_inter]
  rw [hsplit_s, hsplit_I, Finset.inter_comm s (Finset.Iic k)]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hnn i)
  have h1 : ∏ i ∈ s \ Finset.Iic k, u i ≤ u k ^ (s \ Finset.Iic k).card := by
    calc ∏ i ∈ s \ Finset.Iic k, u i
        ≤ ∏ _i ∈ s \ Finset.Iic k, u k := by
          refine Finset.prod_le_prod₀ (fun i _ => hnn i) fun i hi => ?_
          have hnot : ¬ i ≤ k := by
            have := (Finset.mem_sdiff.mp hi).2
            simpa using this
          exact hu (le_of_not_ge hnot)
      _ = u k ^ (s \ Finset.Iic k).card := by simp
  have h2 : u k ^ (Finset.Iic k \ s).card ≤ ∏ i ∈ Finset.Iic k \ s, u i := by
    calc u k ^ (Finset.Iic k \ s).card
        = ∏ _i ∈ Finset.Iic k \ s, u k := by simp
      _ ≤ ∏ i ∈ Finset.Iic k \ s, u i := by
          refine Finset.prod_le_prod₀ (fun _ _ => hnn k) fun i hi => ?_
          exact hu (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1)
  rw [hdiff_card] at h1
  exact h1.trans h2

/-- Every `(k+1)`-element subset product of a nonnegative tuple `a` is bounded by the leading
`(k+1)`-prefix product of `a^↓`. -/
lemma prod_subset_le_prod_sortDesc {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : Finset (Fin d)) (k : Fin d) (hs : s.card = k.1 + 1) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ Finset.Iic k, sortDesc a i := by
  let s' : Finset (Fin d) := s.image (sortDescPerm a).symm
  have hs'_card : s'.card = k.1 + 1 := by
    rw [Finset.card_image_of_injective _ (sortDescPerm a).symm.injective, hs]
  have hprod : ∏ i ∈ s', sortDesc a i = ∏ i ∈ s, a i := by
    rw [Finset.prod_image (fun x _ y _ h => (sortDescPerm a).symm.injective h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sortDesc]
  rw [← hprod]
  exact prod_subset_le_prod_Iic_of_antitone (sortDesc_antitone a) (sortDesc_nonneg ha) s' k hs'_card

end SortDesc

section MajorizationDefs

/-- Weak additive majorization `a ≺_w b` (submajorization):
`∑_{i ≤ k} a_i^↓ ≤ ∑_{i ≤ k} b_i^↓` for all `k : Fin d`. -/
def WeakMajorizes {d : ℕ} (a b : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, ∑ i ∈ Finset.Iic k, sortDesc a i ≤ ∑ i ∈ Finset.Iic k, sortDesc b i

/-- Strong additive majorization `a ≺ b`: `a ≺_w b` with equal total sums. -/
def StrongMajorizes {d : ℕ} (a b : Fin d → ℝ) : Prop :=
  WeakMajorizes a b ∧ ∑ i : Fin d, a i = ∑ i : Fin d, b i

/-- Weak multiplicative majorization `log a ≺_w log b` for nonnegative tuples:
`∏_{i ≤ k} a_i^↓ ≤ ∏_{i ≤ k} b_i^↓` for all `k : Fin d`. -/
def WeakLogMajorizes {d : ℕ} (a b : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    ∀ k : Fin d, ∏ i ∈ Finset.Iic k, sortDesc a i ≤ ∏ i ∈ Finset.Iic k, sortDesc b i

scoped infix:50 " ≺_w " => WeakMajorizes
scoped infix:50 " ≺_s " => StrongMajorizes

lemma weakMajorizes_refl {d : ℕ} (a : Fin d → ℝ) : a ≺_w a :=
  fun _ => le_rfl

lemma weakMajorizes_trans {d : ℕ} {a b c : Fin d → ℝ} (hab : a ≺_w b) (hbc : b ≺_w c) :
    a ≺_w c :=
  fun k => (hab k).trans (hbc k)

lemma weakMajorizes_of_le {d : ℕ} {a b : Fin d → ℝ} (h : ∀ i, a i ≤ b i) : a ≺_w b :=
  fun _ => Finset.sum_le_sum fun i _ => sortDesc_mono h i

lemma weakMajorizes_of_sortDesc_le {d : ℕ} {a b : Fin d → ℝ}
    (h : ∀ i, sortDesc a i ≤ sortDesc b i) : a ≺_w b :=
  fun _ => Finset.sum_le_sum fun i _ => h i

lemma weakMajorizes_perm_left {d : ℕ} {a b : Fin d → ℝ} (σ : Equiv.Perm (Fin d)) :
    (a ∘ σ) ≺_w b ↔ a ≺_w b := by
  simp [WeakMajorizes, sortDesc_comp_perm]

lemma weakMajorizes_perm_right {d : ℕ} {a b : Fin d → ℝ} (σ : Equiv.Perm (Fin d)) :
    a ≺_w (b ∘ σ) ↔ a ≺_w b := by
  simp [WeakMajorizes, sortDesc_comp_perm]

lemma weakMajorizes_iff_forall_subset {d : ℕ} (a b : Fin d → ℝ) :
    a ≺_w b ↔ ∀ (s : Finset (Fin d)) (k : Fin d), s.card = k.1 + 1 →
      ∑ i ∈ s, a i ≤ ∑ i ∈ Finset.Iic k, sortDesc b i := by
  constructor
  · intro hab s k hs
    exact (sum_subset_le_sum_sortDesc a s k hs).trans (hab k)
  · intro h k
    let s : Finset (Fin d) := (Finset.Iic k).image (sortDescPerm a)
    have hs : s.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ (sortDescPerm a).injective, Fin.card_Iic]
    have hsum : ∑ i ∈ Finset.Iic k, sortDesc a i = ∑ i ∈ s, a i := by
      rw [Finset.sum_image (fun x _ y _ hEq => (sortDescPerm a).injective hEq)]
      rfl
    rw [hsum]
    exact h s k hs

lemma weakLogMajorizes_iff_forall_subset {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    WeakLogMajorizes a b ↔ ∀ (s : Finset (Fin d)) (k : Fin d), s.card = k.1 + 1 →
      ∏ i ∈ s, a i ≤ ∏ i ∈ Finset.Iic k, sortDesc b i := by
  constructor
  · rintro ⟨_, _, hprod⟩ s k hs
    exact (prod_subset_le_prod_sortDesc ha s k hs).trans (hprod k)
  · intro h
    refine ⟨ha, hb, fun k => ?_⟩
    let s : Finset (Fin d) := (Finset.Iic k).image (sortDescPerm a)
    have hs : s.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ (sortDescPerm a).injective, Fin.card_Iic]
    have hprod : ∏ i ∈ Finset.Iic k, sortDesc a i = ∏ i ∈ s, a i := by
      rw [Finset.prod_image (fun x _ y _ hEq => (sortDescPerm a).injective hEq)]
      rfl
    rw [hprod]
    exact h s k hs

lemma weakMajorizes_sub_const {d : ℕ} {a b : Fin d → ℝ} (c : ℝ) (hab : a ≺_w b) :
    (fun i => a i - c) ≺_w (fun i => b i - c) := by
  intro k
  have ha : sortDesc (fun i => a i - c) = fun i => sortDesc a i - c :=
    sortDesc_comp_monotone a (f := fun x => x - c) (fun x y hxy => sub_le_sub_right hxy c)
  have hb : sortDesc (fun i => b i - c) = fun i => sortDesc b i - c :=
    sortDesc_comp_monotone b (f := fun x => x - c) (fun x y hxy => sub_le_sub_right hxy c)
  rw [ha, hb, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith [hab k]

lemma weakMajorizes_add_const {d : ℕ} {a b : Fin d → ℝ} (c : ℝ) (hab : a ≺_w b) :
    (fun i => a i + c) ≺_w (fun i => b i + c) := by
  simpa [sub_neg_eq_add] using weakMajorizes_sub_const (-c) hab

lemma weakMajorizes_smul {d : ℕ} {a b : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (hab : a ≺_w b) :
    (fun i => c * a i) ≺_w (fun i => c * b i) := by
  intro k
  have ha : sortDesc (fun i => c * a i) = fun i => c * sortDesc a i :=
    sortDesc_comp_monotone a (f := fun x => c * x) (fun x y hxy => mul_le_mul_of_nonneg_left hxy hc)
  have hb : sortDesc (fun i => c * b i) = fun i => c * sortDesc b i :=
    sortDesc_comp_monotone b (f := fun x => c * x) (fun x y hxy => mul_le_mul_of_nonneg_left hxy hc)
  rw [ha, hb, ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hab k) hc

lemma antitone_mul_of_nonneg {d : ℕ} {a b : Fin d → ℝ}
    (ha : Antitone a) (hb : Antitone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) :
    Antitone (fun i => a i * b i) :=
  fun i j hij => mul_le_mul (ha hij) (hb hij) (hb0 j) (ha0 i)

lemma weakLogMajorizes_pow {d : ℕ} {a b : Fin d → ℝ} (hab : WeakLogMajorizes a b) (c : ℕ) :
    WeakLogMajorizes (fun i => (a i) ^ c) (fun i => (b i) ^ c) := by
  rcases hab with ⟨ha0, hb0, hprod⟩
  refine ⟨fun i => pow_nonneg (ha0 i) c, fun i => pow_nonneg (hb0 i) c, fun k => ?_⟩
  have hmono : MonotoneOn (fun x : ℝ => x ^ c) (Set.Ici 0) :=
    fun x hx y _ hxy => pow_le_pow_left₀ hx hxy c
  have ha : sortDesc (fun i => (a i) ^ c) = fun i => (sortDesc a i) ^ c :=
    sortDesc_comp_monotoneOn (fun i => ha0 i) hmono
  have hb : sortDesc (fun i => (b i) ^ c) = fun i => (sortDesc b i) ^ c :=
    sortDesc_comp_monotoneOn (fun i => hb0 i) hmono
  rw [ha, hb]
  simp_rw [Finset.prod_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => sortDesc_nonneg ha0 i) (hprod k) c

end MajorizationDefs

section KaramataWeyl

/-- Discrete Abel summation by parts: if `c` is antitone and nonnegative on `Fin n`,
and every prefix sum of `δ` is nonpositive, then `∑ i, c i * δ i ≤ 0`. -/
lemma abel_sum_nonpos :
    ∀ {n : ℕ} (c δ : Fin n → ℝ),
      Antitone c → (∀ i, 0 ≤ c i) → (∀ k : Fin n, ∑ i ∈ Finset.Iic k, δ i ≤ 0) →
      ∑ i : Fin n, c i * δ i ≤ 0
  | 0, _, _, _, _, _ => by simp
  | 1, c, δ, _, hc0, hδ => by
    have h0 := hδ ⟨0, by omega⟩
    simp only [Fin.sum_univ_one]
    have hIic : (Finset.Iic (⟨0, by omega⟩ : Fin 1)) = {⟨0, by omega⟩} := by
      ext x; simp [Fin.ext_iff]
    rw [hIic, Finset.sum_singleton] at h0
    exact mul_nonpos_of_nonneg_of_nonpos (hc0 _) h0
  | n + 2, c, δ, hc, hc0, hδ => by
    let last : Fin (n + 2) := Fin.last (n + 1)
    let c' : Fin (n + 1) → ℝ := fun i => c i.castSucc - c last
    let δ' : Fin (n + 1) → ℝ := fun i => δ i.castSucc
    have hc'_anti : Antitone c' := fun i j hij =>
      sub_le_sub_right (hc (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hc'_nn : ∀ i, 0 ≤ c' i := fun i =>
      sub_nonneg.mpr (hc (Fin.le_last i.castSucc))
    have hδ' : ∀ k : Fin (n + 1), ∑ i ∈ Finset.Iic k, δ' i ≤ 0 := by
      intro k
      have hk := hδ k.castSucc
      have hEq : ∑ i ∈ Finset.Iic k, δ' i = ∑ i ∈ Finset.Iic k.castSucc, δ i := by
        refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hi))
        · intro i₁ _ i₂ _ hEq
          exact Fin.castSucc_injective _ hEq
        · intro j hj
          have hjle : j.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hj)
          have hjlt : j.1 < n + 1 := lt_of_le_of_lt hjle k.2
          exact ⟨⟨j.1, hjlt⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hjle), Fin.ext rfl⟩
        · intro _ _
          rfl
      rw [hEq]
      exact hk
    have hIH := abel_sum_nonpos c' δ' hc'_anti hc'_nn hδ'
    have htot : ∑ i : Fin (n + 2), δ i ≤ 0 := by
      have h := hδ last
      have hIic : Finset.Iic last = Finset.univ := by
        ext x; simp [last, Fin.le_last]
      rwa [hIic] at h
    have hsplit : ∑ i : Fin (n + 2), c i * δ i =
        (∑ i : Fin (n + 1), c' i * δ' i) + c last * (∑ i : Fin (n + 2), δ i) := by
      rw [Fin.sum_univ_castSucc (f := fun i => c i * δ i),
        Fin.sum_univ_castSucc (f := δ)]
      simp only [c', δ', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, last]
      ring
    rw [hsplit]
    have hterm2 : c last * ∑ i : Fin (n + 2), δ i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hc0 last) htot
    linarith

/-- Karamata / Tomić–Weyl convex-increasing transfer theorem. -/
theorem weakMajorizes_comp_of_convex_monotone {d : ℕ} {a b : Fin d → ℝ} {S : Set ℝ}
    (haS : ∀ i, a i ∈ S) (hbS : ∀ i, b i ∈ S)
    {f f' : ℝ → ℝ} (hf_mono : MonotoneOn f S)
    (hf'_mono : MonotoneOn f' S) (hf'_nn : ∀ x ∈ S, 0 ≤ f' x)
    (hconv : ∀ x ∈ S, ∀ y ∈ S, f x - f y ≤ f' x * (x - y))
    (hab : a ≺_w b) :
    (f ∘ a) ≺_w (f ∘ b) := by
  intro k
  rw [sortDesc_comp_monotoneOn haS hf_mono, sortDesc_comp_monotoneOn hbS hf_mono]
  let m := k.1 + 1
  have hm : m ≤ d := k.2
  let idx : Fin m → Fin d := fun i => ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  let u : Fin m → ℝ := fun i => sortDesc a (idx i)
  let v : Fin m → ℝ := fun i => sortDesc b (idx i)
  have hsum_eq : ∀ g : Fin d → ℝ, ∑ i ∈ Finset.Iic k, g i = ∑ i : Fin m, g (idx i) := by
    intro g
    refine Finset.sum_bij
      (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro j _
      exact ⟨idx j, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.2)), Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hsum_eq (f ∘ sortDesc a), hsum_eq (f ∘ sortDesc b)]
  have hdiff : ∑ i : Fin m, (f (u i) - f (v i)) ≤ ∑ i : Fin m, f' (u i) * (u i - v i) :=
    Finset.sum_le_sum fun i _ => hconv (u i) (haS _) (v i) (hbS _)
  have hc_anti : Antitone (fun i : Fin m => f' (u i)) := fun i j hij =>
    hf'_mono (haS _) (haS _) (sortDesc_antitone a hij)
  have hc_nn : ∀ i : Fin m, 0 ≤ f' (u i) := fun i => hf'_nn _ (haS _)
  have hδ : ∀ j : Fin m, ∑ i ∈ Finset.Iic j, (u i - v i) ≤ 0 := by
    intro j
    rw [Finset.sum_sub_distrib, sub_nonpos]
    have hEq : ∀ g : Fin d → ℝ, ∑ i ∈ Finset.Iic j, g (idx i) = ∑ i ∈ Finset.Iic (idx j), g i := by
      intro g
      refine Finset.sum_bij (fun i _ => idx i) ?_ ?_ ?_ ?_
      · intro i hi
        have hle : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hi)
        exact Finset.mem_Iic.mpr (Fin.le_def.mpr hle)
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (by simpa [idx] using congrArg Fin.val hEq)
      · intro r hr
        have hrle : r.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hr)
        have hrlt : r.1 < m := lt_of_le_of_lt hrle j.2
        exact ⟨⟨r.1, hrlt⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hrle), Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hEq (sortDesc a), hEq (sortDesc b)]
    exact hab (idx j)
  have habel := abel_sum_nonpos (fun i => f' (u i)) (fun i => u i - v i) hc_anti hc_nn hδ
  have hsub : ∑ i : Fin m, (f (u i) - f (v i)) ≤ 0 := hdiff.trans habel
  rw [Finset.sum_sub_distrib, sub_nonpos] at hsub
  exact hsub

/-- Helper for Weyl's theorem on a positive prefix of length `r`. -/
private lemma sum_le_of_pos_prod_le {d r : ℕ} {a b : Fin d → ℝ}
    (hr : r ≤ d) (ha_pos : ∀ i : Fin r, 0 < sortDesc a ⟨i.1, lt_of_lt_of_le i.2 hr⟩)
    (hb0 : ∀ i, 0 ≤ b i)
    (hprod : ∀ k : Fin d, ∏ i ∈ Finset.Iic k, sortDesc a i ≤ ∏ i ∈ Finset.Iic k, sortDesc b i) :
    ∑ i : Fin r, sortDesc a ⟨i.1, lt_of_lt_of_le i.2 hr⟩ ≤
      ∑ i : Fin r, sortDesc b ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := by
  cases r with
  | zero => simp
  | succ r' =>
    let idxR : Fin (r' + 1) → Fin d := fun i => ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    have hb_pos : ∀ i : Fin (r' + 1), 0 < sortDesc b (idxR i) := by
      intro i
      have hpa : 0 < ∏ j ∈ Finset.Iic (idxR i), sortDesc a j := by
        refine Finset.prod_pos fun j hj => ?_
        have hjlt : j.1 < r' + 1 := lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Iic.mp hj)) i.2
        exact ha_pos ⟨j.1, hjlt⟩
      have hpb : 0 < ∏ j ∈ Finset.Iic (idxR i), sortDesc b j := lt_of_lt_of_le hpa (hprod (idxR i))
      by_contra hnot
      have hzero : sortDesc b (idxR i) = 0 := le_antisymm (not_lt.mp hnot) (sortDesc_nonneg hb0 _)
      have hmem : idxR i ∈ Finset.Iic (idxR i) := Finset.mem_Iic.mpr le_rfl
      have hprod0 : ∏ j ∈ Finset.Iic (idxR i), sortDesc b j = 0 :=
        Finset.prod_eq_zero hmem hzero
      linarith
    let u : Fin (r' + 1) → ℝ := fun i => Real.log (sortDesc a (idxR i))
    let v : Fin (r' + 1) → ℝ := fun i => Real.log (sortDesc b (idxR i))
    have hu_anti : Antitone u := fun i j hij =>
      Real.log_le_log (ha_pos j) (sortDesc_antitone a hij)
    have hv_anti : Antitone v := fun i j hij =>
      Real.log_le_log (hb_pos j) (sortDesc_antitone b hij)
    have huv : u ≺_w v := by
      intro j
      rw [sortDesc_eq_self_of_antitone hu_anti, sortDesc_eq_self_of_antitone hv_anti]
      have hpa : ∀ i ∈ Finset.Iic j, sortDesc a (idxR i) ≠ 0 := fun i _ => ne_of_gt (ha_pos i)
      have hpb : ∀ i ∈ Finset.Iic j, sortDesc b (idxR i) ≠ 0 := fun i _ => ne_of_gt (hb_pos i)
      rw [← Real.log_prod hpa, ← Real.log_prod hpb]
      have hEq : ∀ g : Fin d → ℝ, ∏ i ∈ Finset.Iic j, g (idxR i) =
          ∏ i ∈ Finset.Iic (idxR j), g i := by
        intro g
        refine Finset.prod_bij (fun i _ => idxR i) ?_ ?_ ?_ ?_
        · intro i hi
          have hle : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hi)
          exact Finset.mem_Iic.mpr (Fin.le_def.mpr hle)
        · intro i₁ _ i₂ _ hEq
          exact Fin.ext (by simpa [idxR] using congrArg Fin.val hEq)
        · intro q hq
          have hqle : q.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hq)
          have hqlt : q.1 < r' + 1 := lt_of_le_of_lt hqle j.2
          exact ⟨⟨q.1, hqlt⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hqle), Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hEq (sortDesc a), hEq (sortDesc b)]
      refine Real.log_le_log ?_ (hprod (idxR j))
      refine Finset.prod_pos fun q hq => ?_
      have hqlt : q.1 < r' + 1 := lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Iic.mp hq)) j.2
      exact ha_pos ⟨q.1, hqlt⟩
    have hexp := weakMajorizes_comp_of_convex_monotone (S := Set.univ)
      (fun _ => trivial) (fun _ => trivial)
      (f := Real.exp) (f' := Real.exp)
      (fun _ _ _ _ hxy => Real.exp_le_exp.mpr hxy)
      (fun _ _ _ _ hxy => Real.exp_le_exp.mpr hxy)
      (fun x _ => le_of_lt (Real.exp_pos x))
      (fun x _ y _ => by
        have h1 : (y - x) + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp (y - x)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos x))
        rw [← Real.exp_add] at h2
        have h3 : x + (y - x) = y := by ring
        rw [h3] at h2
        linarith)
      huv (Fin.last r')
    have hIic_all : Finset.Iic (Fin.last r') = Finset.univ := by
      ext x; simp [Fin.le_last]
    have hcomp_a : Real.exp ∘ u = fun i => sortDesc a (idxR i) := by
      ext i; exact Real.exp_log (ha_pos i)
    have hcomp_b : Real.exp ∘ v = fun i => sortDesc b (idxR i) := by
      ext i; exact Real.exp_log (hb_pos i)
    rw [hcomp_a, hcomp_b,
      sortDesc_eq_self_of_antitone (a := fun i => sortDesc a (idxR i))
        (fun i j hij => sortDesc_antitone a hij),
      sortDesc_eq_self_of_antitone (a := fun i => sortDesc b (idxR i))
        (fun i j hij => sortDesc_antitone b hij),
      hIic_all] at hexp
    exact hexp

/-- Weyl's multiplicative-to-additive majorization theorem (Horn–Johnson Corollary 3.3.10,
Bhatia Example II.3.5, Marshall–Olkin–Arnold Proposition 4.B.2):
`log a ≺_w log b` implies `a ≺_w b` for arbitrary nonnegative tuples (handling zero entries). -/
theorem weakMajorizes_of_weakLogMajorizes {d : ℕ} {a b : Fin d → ℝ}
    (hab : WeakLogMajorizes a b) : a ≺_w b := by
  rcases hab with ⟨ha0, hb0, hprod⟩
  intro k
  let m := k.1 + 1
  have hm : m ≤ d := k.2
  let idx : Fin m → Fin d := fun i => ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hsum_eq : ∀ g : Fin d → ℝ, ∑ i ∈ Finset.Iic k, g i = ∑ i : Fin m, g (idx i) := by
    intro g
    refine Finset.sum_bij
      (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro j _
      exact ⟨idx j, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.2)), Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hsum_eq (sortDesc a), hsum_eq (sortDesc b)]
  let posSet : Finset (Fin m) := Finset.univ.filter fun i => 0 < sortDesc a (idx i)
  let r : ℕ := posSet.card
  have hr_le : r ≤ m := by
    have := Finset.card_le_univ posSet
    simpa [r] using this
  have hpos_iff : ∀ i : Fin m, 0 < sortDesc a (idx i) ↔ i.1 < r := by
    intro i
    have hdown : ∀ x y : Fin m, x ≤ y → 0 < sortDesc a (idx y) → 0 < sortDesc a (idx x) :=
      fun x y hxy hy => lt_of_lt_of_le hy (sortDesc_antitone a hxy)
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ posSet := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j i (Finset.mem_Iic.mp hj) hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      omega
    · intro hi
      by_contra hnot
      have hsub : posSet ⊆ Finset.Iio i := by
        intro j hj
        have hjpos : 0 < sortDesc a (idx j) := (Finset.mem_filter.mp hj).2
        refine Finset.mem_Iio.mpr ?_
        by_contra hge
        exact hnot (hdown i j (le_of_not_gt hge) hjpos)
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      omega
  let idxR : Fin r → Fin d := fun i => ⟨i.1, lt_of_lt_of_le (lt_of_lt_of_le i.2 hr_le) hm⟩
  have hlhs : ∑ i : Fin m, sortDesc a (idx i) = ∑ i : Fin r, sortDesc a (idxR i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => 0 < sortDesc a (idx i))]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ 0 < sortDesc a (idx i)),
        sortDesc a (idx i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hle : sortDesc a (idx i) ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact le_antisymm hle (sortDesc_nonneg ha0 _)
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (hpos_iff i).mp (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro j _
      let j' : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩
      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos_iff j').mpr j.2⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  have hrhs_ge : ∑ i : Fin r, sortDesc b (idxR i) ≤ ∑ i : Fin m, sortDesc b (idx i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < r)]
    have hpart : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), sortDesc b (idx i) =
        ∑ i : Fin r, sortDesc b (idxR i) := by
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro j _
        let j' : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩
        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hpart]
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < r), sortDesc b (idx i) :=
      Finset.sum_nonneg fun i _ => sortDesc_nonneg hb0 _
    linarith
  rw [hlhs]
  refine le_trans ?_ hrhs_ge
  exact sum_le_of_pos_prod_le (le_trans hr_le hm)
    (fun i => (hpos_iff ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩).mpr i.2) hb0 hprod

/-- Power version of Weyl's multiplicative-to-additive majorization (used directly in Lemma 2.2):
`log a ≺_w log b` implies `a^c ≺_w b^c` for every `c : ℕ`. -/
theorem weakMajorizes_pow_of_weakLogMajorizes {d : ℕ} {a b : Fin d → ℝ}
    (hab : WeakLogMajorizes a b) (c : ℕ) :
    (fun i => (a i) ^ c) ≺_w (fun i => (b i) ^ c) :=
  weakMajorizes_of_weakLogMajorizes (weakLogMajorizes_pow hab c)

/-- Convex-increasing rational transfer `α ↦ α / (1 - α)` on `[0, 1)`, used in Remark 3.2
(eq. (3.13)) to convert sine-squared majorization into tangent-squared majorization. -/
theorem weakMajorizes_div_one_sub {d : ℕ} {u v : Fin d → ℝ}
    (hu : ∀ i, u i ∈ Set.Ico (0 : ℝ) 1) (hv : ∀ i, v i ∈ Set.Ico (0 : ℝ) 1)
    (huv : u ≺_w v) :
    (fun i => u i / (1 - u i)) ≺_w (fun i => v i / (1 - v i)) := by
  refine weakMajorizes_comp_of_convex_monotone (S := Set.Ico (0 : ℝ) 1) hu hv
    (f := fun x => x / (1 - x)) (f' := fun x => 1 / (1 - x) ^ 2) ?_ ?_ ?_ ?_ huv
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hsq : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hy1) hsq
  · intro x _
    exact div_nonneg zero_le_one (sq_nonneg _)
  · intro x hx y hy
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hdiff : 1 / (1 - x) ^ 2 * (x - y) - (x / (1 - x) - y / (1 - y)) =
        (x - y) ^ 2 / ((1 - x) ^ 2 * (1 - y)) := by
      field_simp
      ring
    have hnn : 0 ≤ (x - y) ^ 2 / ((1 - x) ^ 2 * (1 - y)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_of_lt hy1))
    linarith

end KaramataWeyl

end MajorizationBounds
