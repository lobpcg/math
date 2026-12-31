import Saddle.Resolvent
import Saddle.Witness

namespace Saddle
open BigOperators ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem square_bound {d : ℝ} (hd : 0 < d) (q : ℝ) (x n : H) :
    2*q*inner ℝ x n - q^2/d*‖n‖^2 ≤ d*‖x‖^2 := by
  have hw := sq_nonneg ‖x - (q/d) • n‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hw
  field_simp at hw ⊢
  nlinarith only [hw]

/-- The three bands are specified by their Parseval identity, their lower energy,
and the two angle inequalities on the actual constraint kernel. -/
theorem two_band_exclusion (A : H →L[ℝ] H) (B : H →L[ℝ] V)
    (U : Fin 3 → H → H) {m t b k j s : ℝ} (hs : 0 < s) (hsb : s < b)
    (hm : 0 ≤ m) (hmt : m ≤ t)
    (hiso : ∀ x n, ∑ i, inner ℝ (U i x) (U i n) = inner ℝ x n)
    (hA : ∀ x, ∑ i, levels m t i * ‖U i x‖^2 ≤ inner ℝ (A x) x)
    (hK : ∀ n, B n = 0 → k^2*‖n‖^2 ≤ ‖U 1 n‖^2+‖U 2 n‖^2)
    (hJ : ∀ n, B n = 0 → j^2*‖n‖^2 ≤ ‖U 2 n‖^2)
    (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖) (hF : envelope b m t k j s < 1) :
    s ∉ spectrum ℝ (block A B) := by
  let d := b^2-s^2
  let D (i : Fin 3) := d+s*levels m t i
  have hb := hs.trans hsb
  have ht := hm.trans hmt
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hsb) (show 0 < b+s by linarith)]
  have hD (i : Fin 3) : 0 < D i := by
    have hn : 0 ≤ levels m t i := by fin_cases i <;> simp [levels,hm,ht]
    dsimp [D]; positivity
  have hinv1 : (D 1)⁻¹ ≤ (D 0)⁻¹ := by
    apply inv_anti₀ (hD 0)
    simp [D,levels]; positivity
  have hinv2 : (D 2)⁻¹ ≤ (D 1)⁻¹ := by
    apply inv_anti₀ (hD 1)
    simp [D,levels]; exact mul_le_mul_of_nonneg_left hmt hs.le
  let g := b^2*(1-envelope b m t k j s)
  have hg : 0 < g := mul_pos (sq_pos_of_pos hb) (sub_pos.mpr hF)
  have hgb : 0 < g+b^2 := by positivity
  have hnrm (x : H) : ∑ i, ‖U i x‖^2 = ‖x‖^2 := by simpa only [real_inner_self_eq_norm_sq] using hiso x x
  apply (spectrum_iff_pencil A B hs.ne').mpr
  apply coercive_bijective (pencilMap A B s) (e:=g*d/(g+b^2)) (by positivity)
  intro x
  let n : H := B.ker.starProjection x
  have hn : B n=0 := (B.ker.orthogonalProjectionOnto x).property
  have ho := B.ker.starProjection_inner_eq_zero x n (show n ∈ B.ker from hn)
  change inner ℝ (x-n) n = 0 at ho
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at ho
  have hxn := sub_eq_zero.mp ho
  have hbn := hB (x-n) (Submodule.sub_starProjection_mem_orthogonal (K:=B.ker) x)
  rw [map_sub,hn,sub_zero] at hbn
  have normdiff : ‖x-n‖^2 = ‖x‖^2-‖n‖^2 := by rw [norm_sub_sq_real,hxn]; ring
  have hb2 : b^2*(‖x‖^2-‖n‖^2) ≤ ‖B x‖^2 := by
    rw [← normdiff]; nlinarith [sq_le_sq' (show -(‖B x‖) ≤ b*‖x-n‖ by
      linarith [norm_nonneg (B x),mul_nonneg hb.le (norm_nonneg (x-n))]) hbn]
  have hw := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => square_bound (hD i) (b^2) (U i x) (U i n))
  have sumD : ∑ i, D i*‖U i x‖^2 = d*‖x‖^2 + s*(∑ i, levels m t i*‖U i x‖^2) := by
    rw [← hnrm x,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp [D]; ring
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hiso x n,hxn,sumD] at hw
  have hmass := hnrm n
  rw [Fin.sum_univ_three] at hmass
  have hkbound := mul_nonneg (sub_nonneg.mpr hinv1) (sub_nonneg.mpr (hK n hn))
  have hjbound := mul_nonneg (sub_nonneg.mpr hinv2) (sub_nonneg.mpr (hJ n hn))
  let W := (1-k^2)*(D 0)⁻¹+(k^2-j^2)*(D 1)⁻¹+j^2*(D 2)⁻¹
  have hsum : ∑ i, (D i)⁻¹*‖U i n‖^2 ≤ W*‖n‖^2 := by
    rw [Fin.sum_univ_three]
    dsimp only [W]
    nlinarith only [hkbound,hjbound,congrArg ((D 0)⁻¹ * ·) hmass]
  have hid : envelope b m t k j s = b^2*W := by
    simp [envelope,W,D,d,levels,div_eq_mul_inv]; ring_nf; simp
  have hco := mul_le_mul_of_nonneg_left hsum (sq_nonneg (b^2))
  rw [Finset.mul_sum] at hco
  have hl : g*‖n‖^2 ≤ d*‖x‖^2+s*inner ℝ (A x) x-b^2*‖n‖^2 := by
    dsimp only [g]; rw [hid]
    simp only [div_eq_mul_inv,mul_assoc] at hw hco
    nlinarith only [hw,hco,mul_le_mul_of_nonneg_left (hA x) hs.le]
  have hap : 0 ≤ inner ℝ (A x) x := by
    apply le_trans _ (hA x)
    apply Finset.sum_nonneg; intro i _
    apply mul_nonneg _ (sq_nonneg _)
    fin_cases i <;> simp [levels,hm,ht]
  have hraw : d*‖x‖^2-b^2*‖n‖^2 ≤ d*‖x‖^2+s*inner ℝ (A x) x-b^2*‖n‖^2 :=
    by nlinarith [mul_nonneg hs.le hap]
  have hw2 := add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg b))
    (mul_le_mul_of_nonneg_left hraw hg.le)
  have hfin : g*d/(g+b^2)*‖x‖^2 ≤ d*‖x‖^2+s*inner ℝ (A x) x-b^2*‖n‖^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hgb]; linarith only [hw2]
  change _ ≤ inner ℝ (pencil A B s x) x
  simp only [pencil,inner_sub_left,inner_add_left,real_inner_smul_left,adjoint_inner_left,real_inner_self_eq_norm_sq]
  dsimp only [d] at hfin
  linarith only [hfin,hb2]

end Saddle
