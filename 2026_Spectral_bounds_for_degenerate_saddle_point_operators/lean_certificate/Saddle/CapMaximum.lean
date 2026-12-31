import Saddle.Scalar
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

namespace Saddle

/-- Continuity up to the possible multiple root at the edge. The proof uses the compact
root interval and polynomial graph, and therefore needs no simplicity hypothesis. -/
theorem root_continuous_family {X : Type*} [TopologicalSpace X] {b : ℝ}
    (hb : 0 < b) (t c : X → ℝ) (ht : Continuous t) (hc : Continuous c)
    (hpos : ∀ x, 0 < c x) (hct : ∀ x, c x ≤ t x) :
    Continuous (fun x => root b (t x) (c x)) := by
  let Y := Set.Icc (0 : ℝ) b
  let f : X → Y := fun x =>
    ⟨root b (t x) (c x), (root_spec hb (hpos x) (hct x)).1.1.le,
      (root_spec hb (hpos x) (hct x)).1.2.trans (min_le_right ..)⟩
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    have cs : Continuous (fun p : X × Y => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have ct : Continuous (fun p : X × Y => t p.1) := ht.comp continuous_fst
    have cc : Continuous (fun p : X × Y => c p.1) := hc.comp continuous_fst
    have cpoly : Continuous (fun p : X × Y => cubic b (t p.1) (c p.1) p.2) := by
      unfold cubic
      exact (((cs.pow 3).sub (ct.mul (cs.pow 2))).sub (continuous_const.mul cs)).add (continuous_const.mul cc)
    have equality : Function.graph f =
        {p : X × Y | (p.2 : ℝ) ≤ t p.1} ∩ {p : X × Y | cubic b (t p.1) (c p.1) p.2 = 0} := by
      ext ⟨x,y⟩
      rw [Function.mem_graph]
      constructor
      · rintro rfl
        exact ⟨(root_spec hb (hpos x) (hct x)).1.2.trans (min_le_left ..), (root_spec hb (hpos x) (hct x)).2⟩
      · rintro ⟨hyt, hy0⟩
        have hposy : 0 < (y : ℝ) := by
          apply lt_of_le_of_ne y.2.1
          intro h
          have eqy : (y : ℝ)=0 := h.symm
          change cubic b (t x) (c x) (y : ℝ) = 0 at hy0
          rw [eqy] at hy0
          simp only [cubic, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
            mul_zero, sub_zero, zero_add] at hy0
          exact (mul_pos (sq_pos_of_pos hb) (hpos x)).ne' hy0
        have hs := root_spec hb (hpos x) (hct x)
        have unique := cubic_unique_root hb (hpos x) (hct x)
        apply Subtype.ext
        exact unique.unique hs ⟨⟨hposy, le_min hyt y.2.2⟩,hy0⟩
    rw [equality]
    exact (isClosed_le cs ct).inter (isClosed_eq cpoly continuous_const)
  exact continuous_subtype_val.comp hf

/-- Attainment in (5.2) for any continuous coercivity profile on the cap interval. -/
theorem cap_maximum_exists {b m M : ℝ} (hb : 0<b) (hmM : m≤M) (c : ℝ → ℝ)
    (hc : ContinuousOn c (Set.Icc m M))
    (hpos : ∀ x ∈ Set.Icc m M, 0<c x) (hct : ∀ x ∈ Set.Icc m M, c x≤x) :
    ∃ t ∈ Set.Icc m M, ∀ x ∈ Set.Icc m M, root b x (c x) ≤ root b t (c t) := by
  have h : ContinuousOn (fun x => root b x (c x)) (Set.Icc m M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact root_continuous_family hb (fun x : Set.Icc m M => x.val)
      (fun x => c x.val) continuous_subtype_val (continuousOn_iff_continuous_domRestrict.mp hc)
      (fun x => hpos x x.property) (fun x => hct x x.property)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m,le_rfl,hmM⟩ h
  exact ⟨x,hx,fun y hy => hmax hy⟩


theorem root_strict_in_coercivity {b t c d : ℝ} (hb : 0<b) (hc : 0<c)
    (hcd : c<d) (hdt : d≤t) : root b t c < root b t d := by
  have h := root_spec hb hc (hcd.le.trans hdt)
  apply (root_test hb (hc.trans hcd) hdt h.1.1.le h.1.2).2.mpr
  unfold cubic at *
  nlinarith only [h.2,mul_pos (sq_pos_of_pos hb) (sub_pos.mpr hcd)]

theorem cap_family_feasibility {b m M s : ℝ} (hb : 0<b) (hs : 0<s) (hsb : s<b)
    (c : ℝ → ℝ) (hp : ∀ t ∈ Set.Icc m M, 0<c t) (hle : ∀ t ∈ Set.Icc m M, c t≤t) :
    (∃ t ∈ Set.Icc m M, s≤root b t (c t)) ↔
    ∃ t ∈ Set.Icc (max m s) M, s-s^3/b^2 ≤ c t - (s^2/b^2)*t := by
  constructor
  · rintro ⟨t,ht,hr⟩
    have hst := hr.trans (root_spec hb (hp t ht) (hle t ht)).1.2
    exact ⟨t,⟨max_le ht.1 (hst.trans (min_le_left ..)),ht.2⟩,
      (cap_feasibility hb (hp t ht) (hle t ht) hs.le hst).mp hr⟩
  · rintro ⟨t,ht,hs'⟩
    have h := max_le_iff.mp ht.1
    have hi : t ∈ Set.Icc m M := ⟨h.1,ht.2⟩
    exact ⟨t,hi,(cap_feasibility hb (hp t hi) (hle t hi) hs.le (le_min h.2 hsb.le)).mpr hs'⟩
end Saddle
