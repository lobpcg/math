import Saddle.Coercivity
import Mathlib.Algebra.Algebra.Spectrum.Basic

namespace Saddle
open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def block (A : H →L[ℝ] H) (B : H →L[ℝ] V) : (H × V) →L[ℝ] (H × V) :=
  ((A.comp (fst ℝ H V)) + (B.adjoint.comp (snd ℝ H V))).prod (B.comp (fst ℝ H V))

noncomputable def pencilMap (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) : H →L[ℝ] H :=
  s • A + B.adjoint.comp B - s^2 • (ContinuousLinearMap.id ℝ H)

theorem spectrum_iff_pencil (A : H →L[ℝ] H) (B : H →L[ℝ] V) {s : ℝ} (hs : s ≠ 0) :
    s ∉ spectrum ℝ (block A B) ↔ Function.Bijective (pencil A B s) := by
  rw [← schur_bijective A B hs,spectrum.notMem_iff]
  have eq : Function.Bijective (shifted A B s) ↔ IsUnit (block A B - algebraMap ℝ _ s) := by
    rw [isUnit_iff_bijective]; rfl
  rw [eq]
  exact ⟨fun h => by simpa only [neg_sub] using h.neg, fun h => by simpa only [neg_sub] using h.neg⟩

theorem positive_exclusion (A C : H →L[ℝ] H) (B : H →L[ℝ] V) {t c b s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hct : c ≤ t) (hs : 0 < s) (hsr : s < root b t c)
    (hC : C.IsPositive) (hCA : ∀ x, inner ℝ (C x) x ≤ inner ℝ (A x) x)
    (hCt : ∀ x, inner ℝ (C x) x ≤ t*inner ℝ x x)
    (hN : ∀ n, B n = 0 → c*inner ℝ n n ≤ inner ℝ (C n) n)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) : s ∉ spectrum ℝ (block A B) := by
  obtain ⟨e,he,h⟩ := positive_pencil A C B hb hc hct hs hsr hC hCA hCt hN hB
  apply (spectrum_iff_pencil A B hs.ne').mpr
  exact coercive_bijective (pencilMap A B s) he h

/-- At a real shift the real and imaginary equations of a complexified real operator
are independent. This is the coordinatewise bijectivity bridge. -/
theorem complex_parts_bijective {E : Type*} [Zero E] (f : E → E) :
    Function.Bijective (fun z : E × E => (f z.1, f z.2)) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y h
      exact congrArg Prod.fst (@hi (x,0) (y,0) (Prod.ext h rfl))
    · intro y
      obtain ⟨p,hp⟩ := hs (y,y)
      exact ⟨p.1,congrArg Prod.fst hp⟩
  · rintro ⟨hi,hs⟩
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
    · rintro ⟨x,y⟩
      obtain ⟨a,ha⟩ := hs x
      obtain ⟨b,hb⟩ := hs y
      exact ⟨(a,b),Prod.ext ha hb⟩

end Saddle
