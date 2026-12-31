import Saddle.Original

namespace Saddle
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Infimum in (5.1) for an arbitrary orthogonal projection. -/
noncomputable def projectionGap (N E : Submodule ℝ H) [E.HasOrthogonalProjection] :=
  sInf {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖E.starProjection (x:H)‖=v}

theorem gap_properties (N E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (x₀ : N) (hx₀ : ‖x₀‖=1) :
    0 ≤ projectionGap N E ∧ projectionGap N E ≤ 1 ∧
    ∀ x : N, projectionGap N E * ‖x‖ ≤ ‖E.starProjection (x:H)‖ := by
  let vals := {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖E.starProjection (x:H)‖=v}
  have hnon : vals.Nonempty := ⟨_,x₀,hx₀,rfl⟩
  have bd : ∀ v ∈ vals, 0≤v := by rintro _ ⟨x,_,rfl⟩; exact norm_nonneg _
  have unit (x : N) (hx : ‖x‖=1) :
      projectionGap N E ≤ ‖E.starProjection (x:H)‖ := csInf_le (show BddBelow vals from ⟨0,bd⟩) ⟨x,hx,rfl⟩
  have h₁ := E.norm_starProjection_apply_le (x₀:H)
  change _ ≤ ‖x₀‖ at h₁
  refine ⟨le_csInf hnon bd,(unit x₀ hx₀).trans (h₁.trans hx₀.le),?_⟩
  intro x
  by_cases hx : x=0
  · simp [hx]
  have hp : 0<‖x‖ := norm_pos_iff.mpr hx
  let z := ‖x‖⁻¹ • x
  have hz : ‖z‖=1 := by
    have hh : ‖(x:H)‖ ≠ 0 := hp.ne'
    simp [z,norm_smul,hh]
  have hh := unit z hz
  change _ ≤ ‖E.starProjection (‖x‖⁻¹ • (x:H))‖ at hh
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at hh
  exact (le_div_iff₀ hp).mp hh

/-- The exact identity (5.4), including a nonattained infimum and operator norm. -/
theorem low_norm_identity (N E : Submodule ℝ H) [E.HasOrthogonalProjection] (x₀ : N) (hx₀ : ‖x₀‖=1) :
    (projectionGap N E)^2 = 1 - ‖(ContinuousLinearMap.id ℝ H-E.starProjection).comp N.subtypeL‖^2 := by
  let L := (ContinuousLinearMap.id ℝ H-E.starProjection).comp N.subtypeL
  let k := projectionGap N E
  have hk := gap_properties N E x₀ hx₀
  have energy (x : N) : ‖L x‖^2+‖E.starProjection (x:H)‖^2=‖x‖^2 := by
    have hv := split_inner E (x:H) (x:H)
    simpa [L,real_inner_self_eq_norm_sq] using hv
  have c_non : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2.1) (show 0 ≤ 1+k by linarith [hk.1])]
  let c := Real.sqrt (1-k^2)
  have c_sq : c^2=1-k^2 := Real.sq_sqrt c_non
  have cpos : 0 ≤ c := Real.sqrt_nonneg _
  have hL : ‖L‖ ≤ c := by
    apply L.opNorm_le_bound cpos
    intro x
    have low := sq_le_sq' (show -‖E.starProjection (x:H)‖ ≤ k*‖x‖ by
      linarith [norm_nonneg (E.starProjection (x:H)),mul_nonneg hk.1 (norm_nonneg x)]) (hk.2.2 x)
    apply le_of_sq_le_sq _ (mul_nonneg cpos (norm_nonneg x))
    nlinarith only [low,energy x,congrArg (· * ‖x‖^2) c_sq]
  have hLs := sq_le_sq' (by linarith [norm_nonneg L] : -c ≤ ‖L‖) hL
  have hn : 0 ≤ 1-‖L‖^2 := by nlinarith only [hLs,c_sq,sq_nonneg k]
  let e := Real.sqrt (1-‖L‖^2)
  have he : e^2=1-‖L‖^2 := Real.sq_sqrt hn
  have hle : e ≤ k := by
    apply le_csInf (show {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖E.starProjection (x:H)‖=v}.Nonempty from ⟨_,x₀,hx₀,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    have hu := L.le_opNorm x
    rw [hx,mul_one] at hu
    have hu2 := sq_le_sq' (by linarith [norm_nonneg L,norm_nonneg (L x)] : -‖L‖ ≤ ‖L x‖) hu
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [he,hu2,energy x,congrArg (·^2) hx]
  have he2 := sq_le_sq' (show -k≤e by linarith [hk.1,Real.sqrt_nonneg (1-‖L‖^2)]) hle
  change k^2=1-‖L‖^2
  linarith only [he2,hLs,c_sq,he]

theorem gap_mono [CompleteSpace H] (N D E : Submodule ℝ H) [D.HasOrthogonalProjection] [E.HasOrthogonalProjection]
    (h : E≤D) (x₀ : N) (hx : ‖x₀‖=1) : projectionGap N E ≤ projectionGap N D := by
  apply le_csInf (show {v : ℝ | ∃ x : N, ‖x‖=1 ∧ ‖D.starProjection (x:H)‖=v}.Nonempty from ⟨_,x₀,hx,rfl⟩)
  rintro _ ⟨x,hx',rfl⟩
  have hh := (gap_properties N E x₀ hx).2.2 x
  rw [hx',mul_one] at hh
  exact hh.trans (projection_norm_mono E D h x)

theorem cutoff_gap_exclusion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace H]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive) (E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (hed : E≤A.kerᗮ) (x₀ : B.ker) (hx : ‖x₀‖=1) {m t b s : ℝ} (hm : 0<m) (hmt : m≤t) (hb : 0<b)
    (hk : 0<projectionGap B.ker A.kerᗮ)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0<s) (hsm : s<edge b m t (projectionGap B.ker A.kerᗮ) (projectionGap B.ker E)) :
    s ∉ spectrum ℝ (block A B) := by
  have hd := gap_properties B.ker A.kerᗮ x₀ hx
  have he := gap_properties B.ker E x₀ hx
  exact invariant_threshold_exclusion A B ha E hed hm hmt hb hk hd.2.1 he.1
    (gap_mono B.ker A.kerᗮ E hed x₀ hx) hD hE hI
    (fun n hn => hd.2.2 ⟨n,hn⟩) (fun n hn => he.2.2 ⟨n,hn⟩) hB hs hsm

theorem approximate_low_projector (N E : Submodule ℝ H) [E.HasOrthogonalProjection]
    (x₀ : N) (hx : ‖x₀‖=1) (F : H →L[ℝ] H) {e q : ℝ}
    (he : ‖F-(ContinuousLinearMap.id ℝ H-E.starProjection)‖ ≤ e)
    (hq : ‖F.comp N.subtypeL‖ ≤ q) :
    1-(min 1 (q+e))^2 ≤ (projectionGap N E)^2 := by
  let T := ContinuousLinearMap.id ℝ H-E.starProjection
  let L := T.comp N.subtypeL
  have gap := low_norm_identity N E x₀ hx
  have g := gap_properties N E x₀ hx
  have hl1 : ‖L‖ ≤ 1 := by
    change _=1-‖L‖^2 at gap
    nlinarith [sq_nonneg (projectionGap N E),norm_nonneg L]
  have hqe : 0 ≤ q+e := add_nonneg ((F.comp N.subtypeL).opNorm_nonneg.trans hq) ((F-T).opNorm_nonneg.trans he)
  apply projector_error (norm_nonneg L) hl1 _ gap
  apply L.opNorm_le_bound hqe
  intro x
  have h1 := (F.comp N.subtypeL).le_opNorm x
  have h2 := (F-T).le_opNorm (x:H)
  have h3 := norm_sub_le (F (x:H)) ((F-T) (x:H))
  change ‖F (x:H)-(F (x:H)-T (x:H))‖ ≤ _ at h3
  rw [sub_sub_cancel] at h3
  change ‖T (x:H)‖ ≤ _
  rw [add_mul]
  exact h3.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg x)))
    (h2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg (x:H)))))

end Saddle
