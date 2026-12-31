import Saddle.Applications
namespace Saddle
open ContinuousLinearMap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def flatten (B : H →L[ℝ] V) (b : ℝ) : H →L[ℝ] B.kerᗮ := b • B.kerᗮ.orthogonalProjectionOnto

omit [CompleteSpace V] in
theorem flat_kernel (B : H →L[ℝ] V) {b : ℝ} (hb : 0 < b) : (flatten B b).ker = B.ker := by
  ext x
  change b • B.kerᗮ.orthogonalProjectionOnto x = 0 ↔ x ∈ B.ker
  rw [smul_eq_zero,or_iff_right hb.ne']
  have h : B.kerᗮ.orthogonalProjectionOnto x=0 ↔ B.kerᗮ.starProjection x=0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [h,Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]

omit [CompleteSpace V] in
theorem flat_norm (B : H →L[ℝ] V) {b : ℝ} (hb : 0 ≤ b) (x : H) :
    ‖flatten B b x‖ = b*‖B.kerᗮ.starProjection x‖ := by
  change ‖b • B.kerᗮ.orthogonalProjectionOnto x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  rfl

theorem flat_benchmark (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsPositive)
    {b c M : ℝ} (hb : 0 < b) (hc : 0 < c) (hct : c ≤ M)
    (hM : ∀ x, inner ℝ (A x) x ≤ M*inner ℝ x x)
    (hN : ∀ n, B n=0 → c*inner ℝ n n ≤ inner ℝ (A n) n)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) {x₀ : H} (hx : ‖x₀‖=1) :
    let L := bound A (flatten B b)
    IsGreatest {s : ℝ | 0<s ∧ ∀ x, 0 ≤ s*inner ℝ (A x) x + b^2*‖B.kerᗮ.starProjection x‖^2 -s^2*‖x‖^2} L ∧
      L ∈ spectrum ℝ (block A (flatten B b)) ∧ ∀ s : ℝ, 0<s → s<L → s ∉ spectrum ℝ (block A B) := by
  let F := flatten B b
  have hf := flat_kernel B hb
  have hF (x : H) (h : x ∈ F.kerᗮ) : b*‖x‖ ≤ ‖F x‖ := by
    change x ∈ (flatten B b).kerᗮ at h
    rw [hf] at h
    rw [flat_norm B hb.le,Submodule.starProjection_eq_self_iff.mpr h]
  have hNF (n : H) (hn : F n=0) := hN n (show B n=0 by
    change n ∈ B.ker; rw [← hf]; exact hn)
  have hr := (root_spec hb hc hct).1.1
  let s₀ := root b M c / 2
  have hp : 0<s₀ := by dsimp [s₀]; linarith
  have hlt : s₀<root b M c := by dsimp [s₀]; linarith
  obtain ⟨e,he,hpencil⟩ := positive_pencil A A F hb hc hct hp hlt hA (fun _ => le_rfl) hM hNF hF
  have feasible (x : H) : 0 ≤ energy A F s₀ x := by
    rw [← pencil_energy]
    exact (mul_nonneg he.le (sq_nonneg ‖x‖)).trans (hpencil x)
  have hcmp (x : H) : ‖F x‖^2 ≤ ‖B x‖^2 := by
    let z := B.kerᗮ.starProjection x
    have hpz := hB z (B.kerᗮ.orthogonalProjectionOnto x).property
    have hz := Submodule.sub_starProjection_mem_orthogonal (K:=B.kerᗮ) x
    rw [Submodule.orthogonal_orthogonal] at hz
    change B (x-z)=0 at hz
    have hbz : B x=B z := by simpa [sub_eq_zero] using hz
    rw [← hbz] at hpz
    rw [flat_norm B hb.le]
    exact sq_le_sq' (by linarith [norm_nonneg (B x),mul_nonneg hb.le (norm_nonneg z)]) hpz
  refine ⟨?_,benchmark_spectral A F B hA hx hp feasible hcmp⟩
  simpa only [energy,F,flat_norm B hb.le,mul_pow] using benchmark_max A F hx hp feasible
end Saddle
