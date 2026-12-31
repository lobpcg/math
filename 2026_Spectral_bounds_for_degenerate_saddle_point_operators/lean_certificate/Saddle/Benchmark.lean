import Saddle.Reduction
import Mathlib.Topology.Order.Monotone

namespace Saddle

open ContinuousLinearMap
variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def energy (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) (x : H) :=
  s*inner ℝ (A x) x + ‖B x‖^2 - s^2*‖x‖^2

theorem pencil_energy (A : H →L[ℝ] H) (B : H →L[ℝ] V) (s : ℝ) (x : H) :
    inner ℝ (pencilMap A B s x) x = energy A B s x := by
  change inner ℝ (s • A x + B.adjoint (B x) - s^2 • x) x = _
  simp [energy,inner_add_left,inner_sub_left,real_inner_smul_left,B.adjoint_inner_left]

theorem pencil_symmetric (A : H →L[ℝ] H) (B : H →L[ℝ] V) (hA : A.IsSymmetric) (s : ℝ) :
    (pencilMap A B s).IsSymmetric := by
  intro x y
  change inner ℝ (s • A x+B.adjoint (B x)-s^2 • x) y = inner ℝ x (s • A y+B.adjoint (B y)-s^2 • y)
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,adjoint_inner_left,adjoint_inner_right]
  rw [show inner ℝ (A x) y=inner ℝ x (A y) from hA x y]

/-- Largest feasible pencil shift, allowing zero for closedness. -/
noncomputable def bound (A : H →L[ℝ] H) (B : H →L[ℝ] V) :=
  sSup {s : ℝ | 0 ≤ s ∧ ∀ x, 0 ≤ energy A B s x}

omit [CompleteSpace H] [CompleteSpace V] in
theorem benchmark_max (A : H →L[ℝ] H) (B : H →L[ℝ] V) {x₀ : H} (hx : ‖x₀‖=1)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (he : ∀ x, 0 ≤ energy A B s₀ x) :
    IsGreatest {s : ℝ | 0<s ∧ ∀ x, 0 ≤ energy A B s x} (bound A B) := by
  let S := {s : ℝ | 0 ≤ s ∧ ∀ x, 0 ≤ energy A B s x}
  have hmem : s₀ ∈ S := ⟨hs₀.le,he⟩
  have hbd : BddAbove S := by
    let a := inner ℝ (A x₀) x₀
    let p := ‖B x₀‖^2
    refine ⟨1+|a|+p,?_⟩
    intro s h
    obtain ⟨hpos,hq⟩ := h
    have h₁ := hq x₀
    simp only [energy,hx,one_pow,mul_one] at h₁
    change 0 ≤ s*a+p-s^2 at h₁
    have hpn : 0 ≤ p := sq_nonneg _
    by_contra! hl
    have hs1 : 1<s := by linarith [abs_nonneg a]
    nlinarith only [hpos,h₁,mul_nonneg hpos (sub_nonneg.mpr (le_abs_self a)),
      mul_pos (sub_pos.mpr hl) (lt_trans zero_lt_one hs1),
      mul_nonneg (sub_nonneg.mpr hs1.le) hpn]
  have hclosed : IsClosed S := by
    change IsClosed ({s : ℝ | 0 ≤ s} ∩ {s : ℝ | ∀ x, 0 ≤ energy A B s x})
    apply IsClosed.inter isClosed_Ici
    rw [Set.ofPred_forall]
    apply isClosed_iInter; intro x
    exact isClosed_le continuous_const (by unfold energy; fun_prop)
  obtain ⟨_,hE⟩ := hclosed.csSup_mem ⟨_,hmem⟩ hbd
  have hpos := hs₀.trans_le (le_csSup hbd hmem)
  exact ⟨⟨hpos,hE⟩,fun _ h => le_csSup hbd ⟨h.1.le,h.2⟩⟩

theorem benchmark_spectral (A : H →L[ℝ] H) (B₀ : H →L[ℝ] W) (B : H →L[ℝ] V)
    (hA : A.IsPositive) {x₀ : H} (hx : ‖x₀‖=1) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (he : ∀ x, 0 ≤ energy A B₀ s₀ x) (hcmp : ∀ x, ‖B₀ x‖^2 ≤ ‖B x‖^2) :
    bound A B₀ ∈ spectrum ℝ (block A B₀) ∧
      ∀ s : ℝ, 0<s → s<bound A B₀ → s ∉ spectrum ℝ (block A B) := by
  let L := bound A B₀
  have hG := benchmark_max A B₀ hx hs₀ he
  have hL : 0<L := hG.1.1
  have hLenergy : ∀ x, 0 ≤ energy A B₀ L x := hG.1.2
  constructor
  · by_contra hn
    have hbi := (spectrum_iff_pencil A B₀ hL.ne').mp hn
    have hp : (pencilMap A B₀ L).IsPositive := ((pencilMap A B₀ L).isPositive_iff).mpr
      ⟨pencil_symmetric A B₀ hA.isSymmetric L,fun x => by rw [pencil_energy]; exact hLenergy x⟩
    obtain ⟨e,hepos,hec⟩ := (positive_bijective_iff_coercive _ hp).mp hbi
    let δ := min 1 (e/(2*L+1))
    have hden : 0 < 2*L+1 := by linarith
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hepos hden)
    have hδ1 : δ ≤ 1 := min_le_left .. 
    have hδe : δ*(2*L+1) ≤ e := (le_div_iff₀ hden).mp (min_le_right ..)
    have hfac : 2*L*δ+δ^2 ≤ e := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have hlarger : L+δ ∈ {s : ℝ | 0<s ∧ ∀ x, 0 ≤ energy A B₀ s x} := by
      refine ⟨add_pos hL hδ,?_⟩
      intro x
      have hbound := hec x
      rw [pencil_energy] at hbound; unfold energy at hbound ⊢
      nlinarith only [hbound,mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖x‖),
        mul_nonneg hδ.le (hA.inner_nonneg_left x)]
    have hle : L+δ ≤ L := hG.2 hlarger
    linarith
  · intro s hs hsmall
    change s<L at hsmall
    apply (spectrum_iff_pencil A B hs.ne').mpr
    apply coercive_bijective (pencilMap A B s) (e:=s*(L-s)) (mul_pos hs (sub_pos.mpr hsmall))
    intro x
    rw [pencil_energy]
    have hh := hLenergy x
    unfold energy at hh ⊢
    apply le_of_mul_le_mul_left _ hL
    nlinarith only [mul_nonneg hs.le hh,mul_nonneg (sub_nonneg.mpr hsmall.le) (sq_nonneg ‖B₀ x‖),
      mul_le_mul_of_nonneg_left (hcmp x) hL.le]

end Saddle
