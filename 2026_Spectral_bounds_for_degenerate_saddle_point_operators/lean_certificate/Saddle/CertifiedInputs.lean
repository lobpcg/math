import Saddle.Angle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Saddle

/-- Data-only cutoff bound with zero returned when neither input certifies a positive angle. -/
noncomputable def certifiedInputEdge (b m t k j : ℝ) : ℝ :=
  let a := max 0 (max k j)
  if 0 < a then edge b m t a (max 0 j) else 0

theorem clipped_angle_bounds {K J k j : ℝ} (hJ : 0 ≤ J) (hJK : J ≤ K) (hK : K ≤ 1)
    (hk : k ≤ K) (hj : j ≤ J) :
    0 ≤ max 0 j ∧ max 0 j ≤ J ∧ max 0 j ≤ max 0 (max k j) ∧
      max 0 (max k j) ≤ K ∧ max 0 (max k j) ≤ 1 := by
  have ha : max 0 (max k j) ≤ K := max_le (hJ.trans hJK) (max_le hk (hj.trans hJK))
  exact ⟨le_max_left .., max_le hJ hj, max_le_max_left 0 (le_max_right k j), ha, ha.trans hK⟩

theorem certified_edge_zero {b m t k j : ℝ} (hk : k ≤ 0) (hj : j ≤ 0) :
    certifiedInputEdge b m t k j = 0 := by
  simp [certifiedInputEdge, max_eq_left (max_le hk hj)]

/-- Outside its positive-angle hypotheses the raw endpoint takes the fallback
value b on two zero inputs. The data certificate must take its own zero branch. -/
theorem raw_edge_at_zero_inputs {b : ℝ} (_hb : 0<b) (m t : ℝ) : edge b m t 0 0 = b := by
  classical
  have hnone : ¬ ∃ s : ℝ, (0<s ∧ s<b) ∧ envelope b m t 0 0 s=1 := by
    rintro ⟨s,⟨hs,hsb⟩,h⟩
    have hd : 0<b^2-s^2 := by simpa using denom_pos hs.le hsb (a:=0) (by norm_num)
    have hstate : b^2/(b^2-s^2)=1 := by simpa [envelope,div_eq_mul_inv] using h
    rw [div_eq_iff hd.ne'] at hstate
    nlinarith [sq_pos_of_pos hs]
  exact dite_eq_right hnone

theorem envelope_antitone_inputs {b m t s k j K J : ℝ} (_hb : 0 < b) (hm : 0 ≤ m)
    (hmt : m ≤ t) (hs : 0 ≤ s) (hsb : s < b) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (hkK : k ≤ K) (hjJ : j ≤ J) :
    envelope b m t K J s ≤ envelope b m t k j s := by
  let u : ℝ := 1/(b^2-s^2)
  let v : ℝ := 1/(b^2+s*m-s^2)
  let w : ℝ := 1/(b^2+s*t-s^2)
  have hp : 0 < b^2-s^2 := by simpa using denom_pos hs hsb (a:=0) (by norm_num)
  have hm' := denom_pos hs hsb hm
  have ht' := denom_pos hs hsb (hm.trans hmt)
  have huv : v ≤ u := one_div_le_one_div_of_le hp (by linarith [mul_nonneg hs hm])
  have hvw : w ≤ v := one_div_le_one_div_of_le hm' (by linarith [mul_le_mul_of_nonneg_left hmt hs])
  have h := tail_bound huv hvw (sq_le_sq' (by linarith) hkK) (sq_le_sq' (by linarith) hjJ)
  calc
    envelope b m t K J s = b^2 * (u - (u-v)*K^2-(v-w)*J^2) := by
      unfold envelope u v w; ring
    _ ≤ b^2 * ((1-k^2)*u+(k^2-j^2)*v+j^2*w) := mul_le_mul_of_nonneg_left h (sq_nonneg b)
    _ = envelope b m t k j s := by unfold envelope u v w; ring

theorem edge_monotone_inputs {b m t k j K J : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmt : m ≤ t) (hk : 0 < k) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hkK : k ≤ K) (hjJ : j ≤ J) (hK : K ≤ 1) :
    edge b m t k j ≤ edge b m t K J := by
  by_contra! h
  let s := edge b m t K J
  have hs : 0 < s := (edge_positive hb).1
  have hsb : s < b := h.trans_le (edge_positive hb).2
  have hr : envelope b m t K J s = 1 := by
    classical
    dsimp [s,edge] at *
    split_ifs at hsb ⊢ with e
    · exact e.choose_spec.2
    · exact False.elim (lt_irrefl _ hsb)
  have small := below_edge hm hmt hk (hkK.trans hK) hj hjk hs h hb
  have cmp := envelope_antitone_inputs hb hm.le hmt hs.le hsb hk.le hj hkK hjJ
  linarith

theorem certified_edge_spec {b m t k j K J : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmt : m ≤ t) (hJ : 0 ≤ J) (hJK : J ≤ K) (hK : K ≤ 1) (hk : k ≤ K) (hj : j ≤ J) :
    0 ≤ certifiedInputEdge b m t k j ∧ certifiedInputEdge b m t k j ≤ edge b m t K J ∧
      (0 < certifiedInputEdge b m t k j ↔ 0 < max 0 (max k j)) := by
  obtain ⟨hj0,hjJ,hja,haK,_⟩ := clipped_angle_bounds hJ hJK hK hk hj
  unfold certifiedInputEdge
  dsimp only
  split_ifs with h
  · have he := (edge_positive (m:=m) (t:=t) (k:=max 0 (max k j)) (j:=max 0 j) hb).1
    exact ⟨he.le,edge_monotone_inputs hb hm hmt h hj0 hja haK hjJ hK,iff_of_true he h⟩
  · exact ⟨le_rfl,(edge_positive hb).1.le,iff_of_false (lt_irrefl _) h⟩

/-- The positive certified scalar bound is also sound at every real shift
on the reduced spaces using the invariant-subspace hypotheses of the spectral theorem. -/
theorem certified_input_exclusion {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : H →L[ℝ] H) (B : H →L[ℝ] V) (ha : A.IsPositive) (E : Submodule ℝ H)
    [E.HasOrthogonalProjection] (hed : E ≤ A.kerᗮ) (x₀ : B.ker) (hx : ‖x₀‖=1)
    {m t b s k j : ℝ} (hm : 0<m) (hmt : m≤t) (hb : 0<b)
    (hk : k ≤ projectionGap B.ker A.kerᗮ) (hj : j ≤ projectionGap B.ker E)
    (hD : ∀ z ∈ A.kerᗮ, m*‖z‖^2 ≤ inner ℝ (A z) z)
    (hE : ∀ z ∈ E, t*‖z‖^2 ≤ inner ℝ (A z) z)
    (hI : ∀ z ∈ E, A z ∈ E) (hB : ∀ z ∈ B.kerᗮ, b*‖z‖ ≤ ‖B z‖)
    (hs : 0<s) (hsmall : s<certifiedInputEdge b m t k j) :
    s ∉ spectrum ℝ (block A B) := by
  have d := gap_properties B.ker A.kerᗮ x₀ hx
  have e := gap_properties B.ker E x₀ hx
  have nested := gap_mono B.ker A.kerᗮ E hed x₀ hx
  have cs := certified_edge_spec hb hm hmt e.1 nested d.2.1 hk hj
  have pos := cs.2.2.mp (hs.trans hsmall)
  have exactpos := pos.trans_le (clipped_angle_bounds e.1 nested d.2.1 hk hj).2.2.2.1
  exact cutoff_gap_exclusion A B ha E hed x₀ hx hm hmt hb exactpos hD hE hI hB hs (hsmall.trans_le cs.2.1)

/-- Arbitrarily small positive edges are attained by actual three-level witnesses
at fixed b,m,t, compatible with any two nonpositive reported lower inputs. -/
theorem no_positive_bound_from_zero_inputs {b m t k j ε : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmt : m < t) (hk : k ≤ 0) (hj : j ≤ 0) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ K ≤ 1 ∧ k ≤ K ∧ j ≤ 0 ∧ edge b m t K 0 < ε ∧
      (dot (direction K 0) (direction K 0)=1 ∧
        ∀ i, normalComponent (direction K 0) (direction K 0) i=0) ∧
      (∀ x : Fin 3 → ℝ, dot x x=1 → (∀ i, normalComponent (direction K 0) x i=0) →
        x 1^2+x 2^2=K^2 ∧ x 2^2=0) ∧
      IsLeast {s : ℝ | 0<s ∧ planeEigen (levels m t) (direction K 0) b s} (edge b m t K 0) := by
  let s : ℝ := min b ε/2
  have hs : 0 < s := half_pos (lt_min hb hε)
  have hsb : s < b := by dsimp [s]; linarith [min_le_left b ε]
  have hse : s < ε := by dsimp [s]; linarith [min_le_right b ε]
  let K := s/(2*b)
  have hK : 0 < K := div_pos hs (by positivity)
  have hK1 : K ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hid : b*K=s/2 := by dsimp [K]; field_simp
  have hp : 0 < b^2-s^2 := by simpa using denom_pos hs.le hsb (a:=0) (by norm_num)
  have hmain : 1 < b^2*((1-K^2)/(b^2-s^2)) := by
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    nlinarith [sq_pos_of_pos hs,congrArg (fun a : ℝ => a^2) hid]
  have hnon : 0 ≤ b^2*(K^2/(b^2+s*m-s^2)) := mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (denom_pos hs.le hsb hm.le).le)
  have hf : 1 < envelope b m t K 0 s := by
    simp only [envelope,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_div,add_zero,mul_add]
    linarith
  have hle : edge b m t K 0 ≤ s := by
    by_contra! h
    exact (lt_asymm hf (below_edge hm hmt.le hK hK1 le_rfl hK.le hs h hb))
  refine ⟨K,hK,hK1,hk.trans hK.le,hj,hle.trans_lt hse,
    ⟨(direction_facts (j:=0) le_rfl hK.le hK1).1,direction_attains (j:=0) le_rfl hK.le hK1⟩,?_,
    edge_attained hb hm hmt.le hK hK1 le_rfl hK.le⟩
  intro x hx hker
  simpa using witness_unit_tails (j:=0) le_rfl hK.le hK1 hx hker

/-- At any positive feasible shift, the weighted spectral mean also limits the
certificate. This gives a precise interpretation of the angular contribution. -/
theorem edge_le_weighted_coercivity {m t b k j : ℝ} (hm : 0<m) (hmt : m≤t)
    (hb : 0<b) (hk : 0<k) (hk1 : k≤1) (hj : 0≤j) (hjk : j≤k) :
    edge b m t k j ≤ m*k^2+(t-m)*j^2 := by
  let c := m*k^2+(t-m)*j^2
  have hc : 0<c := by dsimp [c]; nlinarith [mul_pos hm (sq_pos_of_pos hk),mul_nonneg (sub_nonneg.mpr hmt) (sq_nonneg j)]
  by_contra! he
  change c < edge b m t k j at he
  have hcb := he.trans_le (edge_positive hb).2
  have q (x : ℝ) (hx : 0≤x) : c-x ≤ b^2 * slopeTerm b x c := by
    unfold slopeTerm
    rw [←mul_div_assoc,le_div_iff₀ (denom_pos hc.le hcb hx)]
    nlinarith [mul_nonneg hc.le (sq_nonneg (c-x))]
  have hw := weights_valid hj hjk hk1
  have a := mul_le_mul_of_nonneg_left (q 0 le_rfl) hw.1
  have v := mul_le_mul_of_nonneg_left (q m hm.le) hw.2
  have w := mul_le_mul_of_nonneg_left (q t (hm.le.trans hmt)) (sq_nonneg j)
  have hsum : 0 ≤ b^2*slope b m t k j c := by
    unfold slope
    calc
      0 = (1-k^2)*(c-0)+(k^2-j^2)*(c-m)+j^2*(c-t) := by dsimp [c];ring
      _ ≤ (1-k^2)*(b^2*slopeTerm b 0 c)+(k^2-j^2)*(b^2*slopeTerm b m c)+j^2*(b^2*slopeTerm b t c) :=
        add_le_add (add_le_add a v) w
      _ = _ := by ring
  have hs := nonneg_of_mul_nonneg_right hsum (sq_pos_of_pos hb)
  have hF := below_edge hm hmt hk hk1 hj hjk hc he hb
  rw [envelope_identity k j hc.le hcb hm.le (hm.le.trans hmt)] at hF
  linarith [mul_nonneg hc.le hs]

theorem uniform_certificate_necessary_bounds {ι : Type*} {b m t k j : ι → ℝ} {c : ℝ}
    (hm : ∀ i, 0<m i) (hmt : ∀ i, m i≤t i) (hb : ∀ i, 0<b i)
    (hk : ∀ i, 0<k i) (hk1 : ∀ i, k i ≤ 1) (hj : ∀ i, 0≤j i) (hjk : ∀ i, j i≤k i)
    (hc : ∀ i, c ≤ edge (b i) (m i) (t i) (k i) (j i)) :
    ∀ i, c ≤ b i ∧ c ≤ m i*(k i)^2+(t i-m i)*(j i)^2 :=
  fun i => ⟨(hc i).trans (edge_positive (hb i)).2,
    (hc i).trans (edge_le_weighted_coercivity (hm i) (hmt i) (hb i) (hk i) (hk1 i) (hj i) (hjk i))⟩

/-- Explicit saddle matrix with A=diag(1,2) and one multiplier. -/
noncomputable def constantPositiveMatrix (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,2,δ; 0,δ,0]

/-- The constraint B is the lower left block of the very same matrix. -/
noncomputable def constantPositiveConstraint (δ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  (constantPositiveMatrix δ).submatrix (fun _ => 2) Fin.castSucc

theorem constant_positive_constraint_action (δ : ℝ) (x : Fin 2 → ℝ) :
    ((constantPositiveConstraint δ).mulVec x) 0 = δ*x 1 := by
  simp [constantPositiveConstraint,constantPositiveMatrix,Matrix.mulVec,dotProduct,
    Matrix.submatrix,Fin.sum_univ_two,Fin.castSucc]

theorem constant_positive_constraint_gap {δ : ℝ} (hd : 0 < δ) :
    IsLeast {r : ℝ | ∃ x : Fin 2 → ℝ, dot x x = 1 ∧
      (∀ y : Fin 2 → ℝ, ((constantPositiveConstraint δ).mulVec y) 0=0 → dot x y=0) ∧
      |((constantPositiveConstraint δ).mulVec x) 0| = r} δ := by
  constructor
  · refine ⟨![0,1],?_,?_,?_⟩
    · norm_num [dot,Fin.sum_univ_two]
    · intro y hy; rw [constant_positive_constraint_action] at hy
      have hy1 := (mul_eq_zero.mp hy).resolve_left hd.ne'
      simp [dot,Fin.sum_univ_two,hy1]
    · simp [constant_positive_constraint_action,abs_of_pos hd]
  · rintro r ⟨x,hx,ho,rfl⟩
    have ha := ho ![1,0] (by simp [constant_positive_constraint_action])
    have hx0 : x 0=0 := by simpa [dot,Fin.sum_univ_two] using ha
    have hx1 : x 1 ^ 2=1 := by simpa [dot,Fin.sum_univ_two,hx0,pow_two] using hx
    have habs : |x 1|=1 := by
      rw [← Real.sqrt_sq_eq_abs,hx1,Real.sqrt_one]
    rw [constant_positive_constraint_action,abs_mul,abs_of_pos hd,habs,mul_one]

theorem constant_positive_spectrum (δ s : ℝ) :
    s ∈ spectrum ℝ (constantPositiveMatrix δ) ↔ (s-1)*((s-1)^2-(1+δ^2))=0 := by
  have determinant :
    Matrix.det (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) s - constantPositiveMatrix δ)
        =(s-1)*((s-1)^2-(1+δ^2)) := by
    rw [Matrix.det_fin_three]
    simp [constantPositiveMatrix,Matrix.algebraMap_eq_diagonal,Matrix.diagonal]
    ring
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,determinant,isUnit_iff_ne_zero,not_ne_iff]

theorem constant_positive_spectral_values (δ s : ℝ) :
    s ∈ spectrum ℝ (constantPositiveMatrix δ) ↔
      s=1 ∨ s=1-Real.sqrt (1+δ^2) ∨ s=1+Real.sqrt (1+δ^2) := by
  have sq := Real.sq_sqrt (show 0≤1+δ^2 by positivity)
  have f : (s-1)^2-(1+δ^2) = (s-(1-Real.sqrt (1+δ^2)))*(s-(1+Real.sqrt (1+δ^2))) := by
    nlinarith only [sq]
  rw [constant_positive_spectrum,f,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]

theorem constant_positive_least (δ : ℝ) :
    IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ (constantPositiveMatrix δ)} 1 := by
  constructor
  · exact ⟨zero_lt_one,(constant_positive_spectrum δ 1).mpr (by ring)⟩
  · rintro s ⟨hs,hm⟩
    have h := (constant_positive_spectrum δ s).mp hm
    rcases mul_eq_zero.mp h with h|h
    · linarith
    · by_contra! hsmall
      nlinarith [mul_pos hs (show 0<2-s by linarith),sq_nonneg δ]

theorem actual_edge_without_uniform_constraint {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ δ<ε ∧
      IsLeast {s : ℝ | 0<s ∧ s ∈ spectrum ℝ (constantPositiveMatrix δ)} 1 ∧
      IsLeast {r : ℝ | ∃ x : Fin 2 → ℝ, dot x x=1 ∧
        (∀ y : Fin 2 → ℝ, ((constantPositiveConstraint δ).mulVec y) 0=0 → dot x y=0) ∧
        |((constantPositiveConstraint δ).mulVec x) 0|=r} δ := by
  let δ : ℝ := min 1 ε/2
  have hd : 0<δ := half_pos (lt_min zero_lt_one he)
  have hd1 : δ≤1 := by dsimp [δ]; linarith [min_le_left 1 ε]
  have hde : δ<ε := by dsimp [δ]; linarith [min_le_right 1 ε]
  exact ⟨δ,hd,hd1,hde,constant_positive_least δ,constant_positive_constraint_gap hd⟩

end Saddle
