import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

namespace Saddle
open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem zero_energy_iff (A : H →L[ℝ] H) (hA : A.IsPositive) (x : H) :
    inner ℝ (A x) x = 0 ↔ A x = 0 := by
  constructor
  · intro hx
    let z := A x
    have hs : inner ℝ (A z) x = inner ℝ (A x) z :=
      (hA.isSymmetric z x).trans (real_inner_comm _ _)
    have hq (r : ℝ) : 0 ≤ inner ℝ (A z) z * (r*r) + (2*inner ℝ (A x) z)*r + 0 := by
      have h := hA.inner_nonneg_left (x + r • z)
      simp only [map_add,map_smul,inner_add_left,inner_add_right, real_inner_smul_left,
        real_inner_smul_right,hx,hs] at h
      linarith
    have hd := discrim_le_zero hq
    simp [discrim] at hd
    have hz : inner ℝ z z = 0 := by change inner ℝ (A x) z = 0; nlinarith [sq_nonneg (inner ℝ (A x) z)]
    exact (inner_self_eq_zero.mp hz : z = 0)
  · rintro h; simp [h]

theorem saddle_kernel (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive) (x : H) (y : V) :
    (A x + B.adjoint y = 0 ∧ B x = 0) ↔ (A x = 0 ∧ B x = 0 ∧ B.adjoint y = 0) := by
  constructor
  · rintro ⟨h,hb⟩
    have he := congrArg (fun z => inner ℝ z x) h
    simp [inner_add_left,adjoint_inner_left,hb] at he
    have ha := (zero_energy_iff A hA x).mp he
    exact ⟨ha,hb,by simpa [ha] using h⟩
  · rintro ⟨ha,hb,hd⟩
    simp [ha,hb,hd]

noncomputable def shifted (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) (p : H × V) : H × V :=
  (A p.1 + B.adjoint p.2 - s • p.1, B p.1 - s • p.2)

noncomputable def pencil (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) (x : H) : H :=
  s • A x + B.adjoint (B x) - (s^2) • x

theorem eliminate (A : H →L[ℝ] H) (B : H →L[ℝ] V) {s : ℝ} (hs : s ≠ 0)
    (x : H) (y : V) (f : H) (g : V) :
    shifted A B s (x,y) = (f,g) ↔
      pencil A B s x = s • f + B.adjoint g ∧ y = s⁻¹ • (B x - g) := by
  change (A x + B.adjoint y - s • x, B x - s • y) = (f,g) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hf,hg⟩
    subst f; subst g
    constructor
    · simp [pencil,smul_add,smul_sub,map_sub,map_smul,smul_smul,pow_two]
      abel
    · simp [smul_smul,hs]
  · rintro ⟨hf,hy⟩
    subst y
    have h := congrArg (fun w : H => s⁻¹ • w) hf
    simp [pencil,smul_add,smul_sub,smul_smul,pow_two,hs] at h
    simp [map_smul,map_sub,smul_sub,smul_smul,hs]
    calc
      _ = (A x + s⁻¹ • B.adjoint (B x) - s • x) - s⁻¹ • B.adjoint g := by abel
      _ = f := by rw [h]; abel

theorem schur_bijective (A : H →L[ℝ] H) (B : H →L[ℝ] V) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (shifted A B s) ↔ Function.Bijective (pencil A B s) := by
  rw [Function.bijective_iff_existsUnique, Function.bijective_iff_existsUnique]
  constructor
  · intro h q
    obtain ⟨⟨x,y⟩,hxy,uniq⟩ := h (s⁻¹ • q,0)
    have key (z : H) (v : V) :
        shifted A B s (z,v) = (s⁻¹ • q,0) ↔
        pencil A B s z = q ∧ v = s⁻¹ • B z := by
      simpa [smul_smul,hs] using eliminate A B hs z v (s⁻¹ • q) 0
    refine ⟨x,((key x y).mp hxy).1,?_⟩
    intro z hz
    exact congrArg Prod.fst (uniq (z,s⁻¹ • B z) ((key ..).mpr ⟨hz,rfl⟩))
  · rintro h ⟨f,g⟩
    obtain ⟨x,hx,uniq⟩ := h (s • f + B.adjoint g)
    refine ⟨(x,s⁻¹ • (B x-g)),(eliminate A B hs ..).mpr ⟨hx,rfl⟩,?_⟩
    rintro ⟨z,w⟩ hzw
    obtain ⟨hz,hw⟩ := (eliminate A B hs ..).mp hzw
    have hzx := uniq z hz
    cases hzx
    exact Prod.ext rfl hw

end Saddle
