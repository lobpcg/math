import Saddle.SpectralBridge
import Saddle.SplitCap
import Saddle.LoadResponse

namespace Saddle
open ContinuousLinearMap Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem positive_resolvent_exterior (A : H →L[ℝ] H) (hA : A.IsPositive)
    (c : ℝ) (hc : c ∉ Set.Icc 0 ‖A‖) : IsUnit (A-c • (1 : H →L[ℝ] H)) := by
  rcases lt_or_ge c 0 with hn|hp
  · apply isUnit_iff_bijective.mpr
    apply coercive_bijective _ (e:=-c) (by linarith)
    intro x
    change -c*‖x‖^2 ≤ inner ℝ (A x-c • x) x
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [hA.inner_nonneg_left x]
  · have hM : ‖A‖<c := lt_of_not_ge (fun h => hc ⟨hp,h⟩)
    have hu : IsUnit (c • (1 : H →L[ℝ] H)-A) := by
      apply isUnit_iff_bijective.mpr
      apply coercive_bijective _ (e:=c-‖A‖) (sub_pos.mpr hM)
      intro x
      change (c-‖A‖)*‖x‖^2 ≤ inner ℝ (c • x-A x) x
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      linarith only [form_global_upper A x]
    simpa only [neg_sub] using hu.neg

/-- The positive square root, constructed in operator norm over a real Hilbert space. -/
theorem chord_positive_root_exists (A : H →L[ℝ] H) (hA : A.IsPositive) :
    ∃ S : H →L[ℝ] H, S.IsPositive ∧ S.comp S=A ∧ ∀ U : H →L[ℝ] H, Commute U A → Commute U S := by
  let I := Set.Icc (0:ℝ) ‖A‖
  let K := Real.sqrt ‖A‖
  have hK : 0≤K := Real.sqrt_nonneg _
  let ε (n : ℕ) : ℝ := 1/(n+1)
  have hε (n : ℕ) : 0≤ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by dsimp [ε]; apply (div_le_iff₀ (by positivity)).mpr; simp
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsa (x y : H) : inner ℝ (A x) y=inner ℝ x (A y) := hA.isSymmetric x y
  have hne : I.Nonempty := ⟨0,le_rfl,norm_nonneg _⟩
  have hres := positive_resolvent_exterior A hA
  obtain ⟨p,S,hp,hS⟩ := exists_real_cfc_limit hsa hne hres (Set.Subset.rfl (s:=I)) Real.sqrt Real.continuous_sqrt
  have hs : S.IsSymmetric := by
    intro x y
    have ev (x : H) : Tendsto (fun n => Polynomial.aeval A (p n) x) atTop (𝓝 (S x)) :=
      ((ContinuousLinearMap.apply ℝ H x).continuous.continuousAt.tendsto).comp hS
    have hl := (ev x).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y))
    have hr := (tendsto_const_nhds (x:=x)).inner (𝕜:=ℝ) (ev y)
    exact tendsto_nhds_unique (hl.congr (fun n => selfAdj_poly_isSelfAdj hsa (p n) x y)) hr
  have shift : ‖K • (1 : H →L[ℝ] H)-S‖ ≤ K := by
    have lim : Tendsto (fun n => Polynomial.aeval A (Polynomial.C K-p n)) atTop (𝓝 (K • 1-S)) := by
      simpa only [map_sub,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one] using
        (tendsto_const_nhds (x:=K • (1 : H →L[ℝ] H))).sub hS
    apply le_of_tendsto_of_tendsto lim.norm
      (show Tendsto (fun n => K+ε n) atTop (𝓝 K) by simpa using (tendsto_const_nhds (x:=K)).add hlimε)
    refine Eventually.of_forall fun n => selfAdj_poly_opNorm_le hsa hne hres _ (add_nonneg hK (hε n)) ?_
    intro a ha
    rw [Polynomial.eval_sub,Polynomial.eval_C]
    have hh := (hp n a ha).le
    have hk : √a≤K := Real.sqrt_le_sqrt ha.2
    have d : |K-√a|≤K := by rw [abs_of_nonneg (sub_nonneg.mpr hk)]; linarith [Real.sqrt_nonneg a]
    have he := abs_sub_comm ((p n).eval a) (√a)
    calc
      |K-(p n).eval a| = |(K-√a)+(√a-(p n).eval a)| := by ring_nf
      _ ≤ |K-√a|+|√a-(p n).eval a| := abs_add_le _ _
      _ ≤ K+ε n := add_le_add d (he ▸ hh)
  have hpos : S.IsPositive := by
    apply S.isPositive_iff.mpr
    refine ⟨hs,?_⟩
    intro x
    have hb := (form_global_upper (K • (1 : H →L[ℝ] H)-S) x).trans (mul_le_mul_of_nonneg_right shift (sq_nonneg _))
    change inner ℝ (K • x-S x) x≤_ at hb
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hb
    linarith
  refine ⟨S,hpos,?_,?_⟩
  · have lim : Tendsto (fun n => Polynomial.aeval A ((p n)^2-Polynomial.X)) atTop (𝓝 (S^2-A)) := by
      simpa only [map_sub,map_pow,Polynomial.aeval_X] using (hS.pow 2).sub (tendsto_const_nhds (x:=A))
    have hn : ‖S^2-A‖ ≤ 0 := by
      apply le_of_tendsto_of_tendsto lim.norm (show Tendsto (fun n => ε n*(2*K+1)) atTop (𝓝 0) by
        simpa using hlimε.mul (tendsto_const_nhds (x:=2*K+1)))
      refine Eventually.of_forall fun n => selfAdj_poly_opNorm_le hsa hne hres _ (mul_nonneg (hε n) (by linarith)) ?_
      intro a ha
      rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X]
      let z := (p n).eval a
      let f := Real.sqrt a
      have hf : 0≤f := Real.sqrt_nonneg _
      have hfK : f≤K := Real.sqrt_le_sqrt ha.2
      have he : |z-f| ≤ ε n := (hp n a ha).le
      have hpz : |z+f|≤2*K+1 := by
        apply abs_le.mpr
        have hh := abs_le.mp he
        constructor <;> linarith only [hh.1,hh.2,hε1 n,hfK,hf,hK]
      have hff : f^2=a := Real.sq_sqrt ha.1
      change |z^2-a|≤_
      rw [show z^2-a=(z-f)*(z+f) by nlinarith only [hff],abs_mul]
      exact mul_le_mul he hpz (abs_nonneg _) (hε n)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  · intro U hU
    have hpcomm (q : Polynomial ℝ) : Commute U (Polynomial.aeval A q) := by
      induction q using Polynomial.induction_on' with
      | add p q h1 h2 => rw [map_add]; exact h1.add_right h2
      | monomial n c => rw [Polynomial.aeval_monomial]; exact (Algebra.commute_algebraMap_right c U).mul_right (hU.pow_right n)
    have h := (tendsto_const_nhds (x:=U)).mul hS
    exact tendsto_nhds_unique (h.congr fun n => (hpcomm (p n)).eq) (hS.mul tendsto_const_nhds)

/-- Uniqueness of the positive root, including operators with nontrivial kernel. -/
theorem chord_positive_root_unique (A : H →L[ℝ] H) (hA : A.IsPositive) :
    ∃! S : H →L[ℝ] H, S.IsPositive ∧ S.comp S=A := by
  obtain ⟨S,hs,hs2,hc⟩ := chord_positive_root_exists A hA
  refine ⟨S,⟨hs,hs2⟩,?_⟩
  rintro Z ⟨hz,hz2⟩
  have comm : Commute Z S := hc Z (by
    change Z*A=A*Z
    rw [show A=Z*Z from hz2.symm,mul_assoc])
  have commv (x : H) : Z (S x)=S (Z x) := congrArg (fun T : H →L[ℝ] H => T x) comm.eq
  have hsx (x : H) : S (S x)=A x := DFunLike.congr_fun hs2 x
  have hzx (x : H) : Z (Z x)=A x := DFunLike.congr_fun hz2 x
  ext x
  let w := Z x-S x
  have hzw : Z w+S w=0 := by dsimp [w]; rw [map_sub,map_sub,hzx,hsx,commv]; abel
  have hq := congrArg (fun y => inner ℝ y w) hzw
  simp only [inner_add_left,inner_zero_left] at hq
  have z0 := (zero_energy_iff Z hz w).mp (by linarith only [hq,hz.inner_nonneg_left w,hs.inner_nonneg_left w])
  have s0 := (zero_energy_iff S hs w).mp (by linarith only [hq,hz.inner_nonneg_left w,hs.inner_nonneg_left w])
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  change inner ℝ w (Z x-S x)=0
  rw [inner_sub_right,←show inner ℝ (Z w) x=inner ℝ w (Z x) from hz.isSymmetric w x,
    ←show inner ℝ (S w) x=inner ℝ w (S x) from hs.isSymmetric w x,z0,s0,sub_self]

omit [CompleteSpace H] in
/-- The ambient compression and the compression acting from N to N have precisely the same norm. -/
theorem chord_compression_norm (R : H →L[ℝ] H) (N : Submodule ℝ H) [N.HasOrthogonalProjection] :
    ‖N.starProjection ∘L R ∘L N.starProjection‖=‖loadCompression R N‖ := by
  let Z := (loadCompression R N).comp N.orthogonalProjectionOnto
  let W := N.starProjection ∘L R ∘L N.starProjection
  have h (x : H) : ‖W x‖=‖Z x‖ := rfl
  have hn : ‖W‖=‖Z‖ := by
    apply le_antisymm
    · apply W.opNorm_le_bound (norm_nonneg Z)
      intro x; rw [h]; exact Z.le_opNorm x
    · apply Z.opNorm_le_bound (norm_nonneg W)
      intro x; rw [←h]; exact W.le_opNorm x
  exact hn.trans (load_proj_norm N _)

/-- The two norm identities hold for each actual orthogonal projection. -/
theorem chord_root_norm (R S : H →L[ℝ] H) (hS : S.IsPositive) (hSS : S.comp S=R)
    (N : Submodule ℝ H) [N.HasOrthogonalProjection] :
    ‖S ∘L N.starProjection‖^2=‖N.starProjection ∘L R ∘L N.starProjection‖ ∧
      ‖N.starProjection ∘L S‖^2=‖loadCompression R N‖ := by
  let P := N.starProjection
  have hs : S.adjoint=S := hS.isSymmetric.isSelfAdjoint
  have hp : P.adjoint=P := isSelfAdjoint_starProjection N
  have adj : (S ∘L P).adjoint=P ∘L S := by rw [adjoint_comp,hs,hp]
  have h : ‖S ∘L P‖^2=‖P ∘L R ∘L P‖ := by
    rw [pow_two,←norm_adjoint_comp_self,adj]
    congr 1
    apply ContinuousLinearMap.ext; intro x
    change P (S (S (P x)))=P (R (P x))
    rw [show S (S (P x))=R (P x) from DFunLike.congr_fun hSS _]
  refine ⟨h,?_⟩
  change ‖P ∘L S‖^2=_
  rw [←adj,LinearIsometryEquiv.norm_map,h]
  exact chord_compression_norm R N

omit [CompleteSpace H] in
private theorem strict_norm_test (Z : H →L[ℝ] H) {b : ℝ} (hb : 0<b) :
    (∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2≤‖x‖^2-b^2*‖Z x‖^2) ↔ b^2*‖Z‖^2<1 := by
  constructor
  · rintro ⟨e,he,h⟩
    let a := max (1-e) 0
    have ha : 0≤a := le_max_right _ _
    have ha1 : a<1 := max_lt (by linarith) zero_lt_one
    let k := Real.sqrt a
    have hk : 0≤k := Real.sqrt_nonneg _
    have hk2 : k^2=a := Real.sq_sqrt ha
    have hn : ‖b • Z‖≤k := by
      apply (b • Z).opNorm_le_bound hk
      intro x
      apply le_of_sq_le_sq _ (mul_nonneg hk (norm_nonneg _))
      rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,mul_pow,hk2]
      have hle := mul_le_mul_of_nonneg_right (le_max_left (1-e) 0) (sq_nonneg ‖x‖)
      change _ ≤ a*‖x‖^2 at hle
      linarith only [h x,hle]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb] at hn
    have hx := pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg Z)) hn 2
    rw [mul_pow,hk2] at hx
    exact hx.trans_lt ha1
  · intro h
    refine ⟨1-b^2*‖Z‖^2,sub_pos.mpr h,?_⟩
    intro x
    have hnorm := pow_le_pow_left₀ (norm_nonneg (Z x)) (Z.le_opNorm x) 2
    rw [mul_pow] at hnorm
    linarith only [mul_le_mul_of_nonneg_left hnorm (sq_nonneg b)]

omit [CompleteSpace H] in
private theorem coercive_pullback (q : H → ℝ) (L G : H →L[ℝ] H) (hGL : ∀ x, G (L x)=x)
    (h : ∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2≤q x) :
    ∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2≤q (L x) := by
  obtain ⟨e,he,h⟩ := h
  let D := ‖G‖+1
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨e/D^2,div_pos he (sq_pos_of_pos hD),?_⟩
  intro x
  have hb : ‖x‖ ≤ D*‖L x‖ := calc
    _ = ‖G (L x)‖ := by rw [hGL]
    _ ≤ ‖G‖*‖L x‖ := G.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hb 2
  rw [mul_pow] at hsq
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hD)]
  linarith only [mul_le_mul_of_nonneg_left hsq he.le,
    mul_le_mul_of_nonneg_right (h (L x)) (sq_nonneg D)]

omit [CompleteSpace H] in
private theorem inverse_positive (T R : H →L[ℝ] H) (hT : T.IsPositive) (hTR : ∀ x, T (R x)=x) :
    R.IsPositive := by
  apply R.isPositive_iff.mpr
  constructor
  · intro x y
    change inner ℝ (R x) y=inner ℝ x (R y)
    calc
      _ = inner ℝ (R x) (T (R y)) := by rw [hTR]
      _ = inner ℝ (T (R x)) (R y) := (hT.isSymmetric _ _).symm
      _ = _ := by rw [hTR]
  · intro x
    exact (hT.inner_nonneg_left (R x)).trans_eq (by rw [hTR,real_inner_comm])

/-- The printed factorization with the actual positive roots. Uniform positivity is exactly
the strict restriction-norm condition, even for spectra with unattained endpoints. -/
theorem chord_shift_factorization (C : H →L[ℝ] H) (hC : C.IsPositive) {d s b : ℝ}
    (hd : 0<d) (hs : 0≤s) (hb : 0<b) :
    let T : H →L[ℝ] H := d • ContinuousLinearMap.id ℝ H + s • C
    ∃ R S G : H →L[ℝ] H, (∀ x,T (R x)=x) ∧ (∀ x,R (T x)=x) ∧
      R.IsPositive ∧ S.IsPositive ∧ S.comp S=R ∧ G.IsPositive ∧ G.comp G=T ∧
      (∀ x,S (G x)=x) ∧ (∀ x,G (S x)=x) ∧
      ∀ (N : Submodule ℝ H) [N.HasOrthogonalProjection],
        ‖S ∘L N.starProjection‖^2=‖N.starProjection ∘L R ∘L N.starProjection‖ ∧
        ‖N.starProjection ∘L R ∘L N.starProjection‖=‖loadCompression R N‖ ∧
        ((∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2≤ inner ℝ ((T-b^2 • N.starProjection) x) x) ↔
          b^2*‖loadCompression R N‖<1) := by
  let T : H →L[ℝ] H := d • ContinuousLinearMap.id ℝ H+s • C
  obtain ⟨R,hTR,hRT⟩ := shifted_positive_inverse C hC hd hs
  have ht (x) : T (R x)=x := hTR x
  have hr (x) : R (T x)=x := hRT x
  have hT : T.IsPositive := by
    apply T.isPositive_iff.mpr
    constructor
    · exact (LinearMap.IsSymmetric.id.smul (show (starRingEnd ℝ) d=d from rfl)).add
        (hC.isSymmetric.smul (show (starRingEnd ℝ) s=s from rfl))
    · intro x
      change 0 ≤ inner ℝ (d • x+s • C x) x
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      exact add_nonneg (mul_nonneg hd.le real_inner_self_nonneg) (mul_nonneg hs (hC.inner_nonneg_left _))
  have hR := inverse_positive T R hT ht
  obtain ⟨S,hS,hS2,hcomm⟩ := chord_positive_root_exists R hR
  have htR : Commute T R := by
    apply ContinuousLinearMap.ext; intro x; exact (ht x).trans (hr x).symm
  have hST := hcomm T htR
  have comm (x : H) : T (S x)=S (T x) := congrArg (fun P : H →L[ℝ] H => P x) hST.eq
  have ss (x : H) : S (S x)=R x := DFunLike.congr_fun hS2 x
  let G := T.comp S
  have gs (x : H) : G (S x)=x := by change T (S (S x))=x; rw [ss,ht]
  have sg (x : H) : S (G x)=x := by change S (T (S x))=x; rw [←comm,ss,ht]
  have g2 : G.comp G=T := by
    apply ContinuousLinearMap.ext; intro x
    change T (S (G x))=T x; rw [sg]
  refine ⟨R,S,G,ht,hr,hR,hS,hS2,inverse_positive S G hS sg,g2,sg,gs,?_⟩
  intro N _
  let Q := N.starProjection
  let Z := Q.comp S
  let q (x : H) := inner ℝ ((T-b^2 • Q) x) x
  have hq (x : H) : q (S x)=‖x‖^2-b^2*‖Z x‖^2 := by
    have eq : inner ℝ (T (S x)) (S x)=‖x‖^2 := calc
      _ = inner ℝ (S (G x)) x := (hS.isSymmetric _ _).symm
      _ = _ := by rw [sg,real_inner_self_eq_norm_sq]
    dsimp only [q]
    rw [sub_apply,smul_apply,inner_sub_left,real_inner_smul_left,proj_energy,eq]
    rfl
  have hn := chord_root_norm R S hS hS2 N
  refine ⟨hn.1,chord_compression_norm R N,?_⟩
  rw [←hn.2,←strict_norm_test (b:=b) (N.starProjection ∘L S) hb]
  constructor
  · intro h
    obtain ⟨e,he,hh⟩ := coercive_pullback q S G gs h
    exact ⟨e,he,fun x => (hh x).trans_eq (hq x)⟩
  · rintro ⟨e,he,hh⟩
    have h : ∃ e : ℝ, 0<e ∧ ∀ x, e*‖x‖^2≤q (S x) := ⟨e,he,fun x => (hh x).trans_eq (hq x).symm⟩
    obtain ⟨e',he',hu⟩ := coercive_pullback (fun x => q (S x)) G S sg h
    exact ⟨e',he',fun x => (hu x).trans_eq (congrArg q (sg x))⟩

omit [CompleteSpace H] in
/-- Reassemble the original operator on both sides with its positive square root. -/
theorem chord_operator_factorization (T S G : H →L[ℝ] H) (g2 : G.comp G=T)
    (sg : ∀ x,S (G x)=x) (gs : ∀ x,G (S x)=x) (N : Submodule ℝ H) [N.HasOrthogonalProjection]
    (b : ℝ) :
    G ∘L (ContinuousLinearMap.id ℝ H-b^2 • (S ∘L N.starProjection ∘L S)) ∘L G=T-b^2 • N.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  change G (G x-b^2 • S (N.starProjection (S (G x))))=T x-b^2 • N.starProjection x
  rw [map_sub,map_smul,sg,gs,show G (G x)=T x from DFunLike.congr_fun g2 _]

end Saddle
