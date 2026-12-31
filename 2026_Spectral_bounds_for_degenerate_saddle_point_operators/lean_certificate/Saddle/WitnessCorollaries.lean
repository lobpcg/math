import Saddle.JointWitness
import Saddle.LoadResponse

namespace Saddle

/-- The fourth-degree polynomial in Herzog--Mach, Remark 3.5, equation (3.9),
in the fixed norms with α=c, β=b and ‖A‖=t. -/
def herzogMachQuartic (b t c s : ℝ) : ℝ :=
  t^2*s^2+2*s^3*(c-s)+(s^2-b^2)*(c-s)^2

theorem herzog_mach_strict {b t c s : ℝ} (hb : 0<b) (hc : 0<c) (hct : c≤t)
    (hs : 0<s) (hsc : s<c) (hroot : herzogMachQuartic b t c s=0) : s<root b t c := by
  have ht := hc.trans_le hct
  have hst := hsc.trans_le hct
  have hsb : s<b := by
    by_contra! h
    have hsq : 0≤s^2-b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs.le hb.le)]
    unfold herzogMachQuartic at hroot
    nlinarith only [hroot,mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hs),
      mul_nonneg (by positivity : 0≤2*s^3) (sub_nonneg.mpr hsc.le),mul_nonneg hsq (sq_nonneg (c-s))]
  have idn : herzogMachQuartic b t c s = (s-c)*cubic b t c s+
      s^2*(t*(t-c)+c^2+s*(c-s)+s*(t-s)) := by unfold herzogMachQuartic cubic; ring
  have hq : 0<t*(t-c)+c^2+s*(c-s)+s*(t-s) := by
    linarith only [mul_nonneg ht.le (sub_nonneg.mpr hct),sq_pos_of_pos hc,
      mul_nonneg hs.le (sub_nonneg.mpr hsc.le),mul_nonneg hs.le (sub_nonneg.mpr hst.le)]
  have hp : 0<cubic b t c s := by
    apply pos_of_mul_pos_right (a:=c-s) _ (sub_nonneg.mpr hsc.le)
    nlinarith only [idn,hroot,mul_pos (sq_pos_of_pos hs) hq]
  exact (root_test hb hc hct hs.le (le_min hst.le hsb.le)).2.mpr hp

/-- The three-dimensional saddle matrix of the zero-penalty example. The leading
block is diag(t,0), and its last row on the two primal variables is the constraint. -/
noncomputable def penaltyWitness (t b k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t,0,b*Real.sqrt (1-k^2);0,0,b*k;b*Real.sqrt (1-k^2),b*k,0]

theorem penalty_witness_spectrum {k : ℝ} (hk : 0≤k) (hk1 : k≤1) (t b s : ℝ) :
    s∈spectrum ℝ (penaltyWitness t b k) ↔ cubic b t (t*k^2) s=0 := by
  have h : s • (1 : Matrix (Fin 3) (Fin 3) ℝ)-penaltyWitness t b k =
      !![s-t,0,-b*Real.sqrt (1-k^2);0,s,-b*k;-b*Real.sqrt (1-k^2),-b*k,s] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [penaltyWitness]
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Algebra.algebraMap_eq_smul_one,h,one_angle_determinant hk hk1]
  simp

theorem penalty_witness_exact {b t c : ℝ} (hb : 0<b) (hc : 0<c) (hct : c≤t) :
    let k := Real.sqrt (c/t)
    let W := penaltyWitness t b k
    let row := fun i : Fin 2 => W 2 (Fin.castSucc i)
    -- Exact squared constraint singular value and every unit-kernel Rayleigh quotient.
    dot row row=b^2 ∧
    {q : ℝ | ∃ x : Fin 2 → ℝ, dot row x=0 ∧ dot x x=1 ∧ t*x 0^2=q}={c} ∧
    IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ W} (root b t c) := by
  let k := Real.sqrt (c/t)
  let h := Real.sqrt (1-k^2)
  have ht := hc.trans_le hct
  have hk : 0<k := Real.sqrt_pos_of_pos (div_pos hc ht)
  have hsq : k^2=c/t := Real.sq_sqrt (div_nonneg hc.le ht.le)
  have hk1 : k≤1 := by
    apply (Real.sqrt_le_one).2 ((div_le_one ht).2 hct)
  have hsq' : h^2=1-k^2 := Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (by linarith : 0≤1+k)])
  have idk : t*k^2=c := by rw [hsq]; field_simp
  let row := fun i : Fin 2 => penaltyWitness t b k 2 (Fin.castSucc i)
  have form (x : Fin 2 → ℝ) : dot row x = b*h*x 0+b*k*x 1 := by
    simp [dot,Fin.sum_univ_succ,row,penaltyWitness,k,h]
  have row0 : row 0=b*h := rfl
  have row1 : row 1=b*k := rfl
  refine ⟨?_,?_,?_⟩
  · change dot row row=_
    rw [form,row0,row1]
    nlinarith only [congrArg (b^2*·) hsq']
  · ext q
    constructor
    · rintro ⟨x,hB,hn,rfl⟩
      rw [form] at hB
      have eq : h*x 0= -(k*x 1) := by
        apply (mul_left_cancel₀ hb.ne' : ∀ {a d : ℝ}, b*a=b*d → a=d)
        nlinarith only [hB]
      have unit : x 0^2+x 1^2=1 := by simp [dot,Fin.sum_univ_succ] at hn; nlinarith only [hn]
      have hkx : x 0^2=k^2 := by
        nlinarith only [congrArg (fun z : ℝ => z^2) eq,congrArg (·*x 0^2) hsq',congrArg (k^2*·) unit]
      exact (Set.mem_singleton_iff.mpr (by rw [hkx,idk]))
    · rintro (rfl : q=c)
      refine ⟨![k,-h],?_,?_,?_⟩
      · rw [form]; simp; ring
      · simp [dot,Fin.sum_univ_succ]; nlinarith only [hsq']
      · exact idk
  · obtain ⟨⟨hr,hmax⟩,hz⟩ := root_spec hb hc hct
    refine ⟨⟨hr,(penalty_witness_spectrum hk.le hk1 _ _ _).2 (idk.symm ▸ hz)⟩,?_⟩
    rintro s ⟨hs,hm⟩
    have he := (penalty_witness_spectrum hk.le hk1 _ _ _).1 hm
    rw [idk] at he
    by_contra! hsr
    exact ((root_test hb hc hct hs.le (hsr.le.trans hmax)).2.mp hsr).ne' he

/-- Every lower bound that includes this zero-penalty instance is bounded by
the cubic with the same norm, reduced coercivity and constraint gap. -/
theorem penalty_universal_upper {b t c L : ℝ} (hb : 0<b) (hc : 0<c) (hct : c≤t)
    (hL : ∀ s : ℝ, 0<s → s∈spectrum ℝ (penaltyWitness t b (Real.sqrt (c/t))) → L≤s) :
    L≤root b t c :=
  hL _ (penalty_witness_exact hb hc hct).2.2.1.1 (penalty_witness_exact hb hc hct).2.2.1.2

open scoped Matrix.Norms.L2Operator in
/-- The zero-extension of the inverse of a rank-one kernel compression, with
both inverse identities on its range and its full induced Euclidean norm. -/
theorem rank_one_load_inverse {n : ℕ} (a v : Fin n → ℝ) {c : ℝ} (hc : 0<c)
    (hv : dot v v=1) (hform : ∑ i, a i*v i^2=c) :
    let P := Matrix.vecMulVec v v
    let K := P * Matrix.diagonal a * P
    let L := c⁻¹ • P
    K=c • P ∧ K*L=P ∧ L*K=P ∧ ‖L‖=1/c := by
  let P := Matrix.vecMulVec v v
  have nz : v≠0 := by rintro rfl; simp [dot] at hv
  have pz : P≠0 := by simpa [P,Matrix.vecMulVec_eq_zero] using nz
  have pp : P*P=P := by
    change Matrix.vecMulVec v v * Matrix.vecMulVec v v = _
    rw [Matrix.vecMulVec_mul_vecMulVec]
    change Matrix.vecMulVec v (dot v v • v)=_
    rw [hv,one_smul]
  have starP : star P=P := by
    ext i j; change v j*v i=v i*v j; ring
  have pnorm : ‖P‖=1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self P
    change ‖star P*P‖=_ at h
    rw [starP,pp] at h
    nlinarith only [h,norm_pos_iff.mpr pz]
  have form : P * Matrix.diagonal a * P = c • P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    rw [← hform,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    change v i*v l*a l*(v l*v j) = a l*v l^2*(v i*v j)
    ring
  refine ⟨form,?_,?_,?_⟩
  · change P*Matrix.diagonal a*P * (c⁻¹ • P)=P
    rw [form,smul_mul_smul_comm,pp,mul_inv_cancel₀ hc.ne',one_smul]
  · change (c⁻¹ • P)*(P*Matrix.diagonal a*P)=P
    rw [form,smul_mul_smul_comm,pp,inv_mul_cancel₀ hc.ne',one_smul]
  · change ‖c⁻¹ • P‖=1/c
    simp [norm_smul,pnorm,Real.norm_eq_abs,abs_of_pos hc,one_div]

open scoped Matrix.Norms.L2Operator in
/-- For the actual leading block m times its positive-support projection, the
one-angle coefficient is attained on its one-dimensional constraint kernel. -/
theorem one_angle_exact_load {m k : ℝ} (hm : 0<m) (hk : 0<k) (hk1 : k≤1) :
    let v := direction k 0
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0,1,1]
    let P := Matrix.vecMulVec v v
    let K := P*(m • D)*P
    let L := (m*k^2)⁻¹ • P
    v 1^2+v 2^2=k^2 ∧ K=(m*k^2) • P ∧ K*L=P ∧ L*K=P ∧ ‖L‖=1/(m*k^2) := by
  let v := direction k 0
  obtain ⟨hv,htail,_⟩ := direction_facts (j:=0) le_rfl hk.le hk1
  have hform : ∑ i, levels m m i*v i^2=m*k^2 := by
    simp [levels,Fin.sum_univ_three]
    change v 1^2+v 2^2=k^2 at htail
    nlinarith only [congrArg (m*·) htail]
  have hmat : Matrix.diagonal (levels m m) = m • Matrix.diagonal (![0,1,1] : Fin 3 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [levels,Matrix.diagonal]
  have h := rank_one_load_inverse (levels m m) v (mul_pos hm (sq_pos_of_pos hk)) hv hform
  rw [hmat] at h
  exact ⟨htail,h⟩

open scoped Matrix.Norms.L2Operator in
/-- The actual (0,1,4) matrix has one-angle coefficient 3/2; the response of
its compressed inverse has norm 3/5 and attains the two-angle coefficient. -/
theorem numerical_load_sensitivities :
    let v := uniformDir
    let P := Matrix.vecMulVec v v
    let K := P*Matrix.diagonal (levels 1 4)*P
    let L := (3/5 : ℝ) • P
    1/(v 1^2+v 2^2)=3/2 ∧
    1/((v 1^2+v 2^2)+(4-1)*v 2^2)=3/5 ∧
    K=(5/3 : ℝ) • P ∧ K*L=P ∧ L*K=P ∧ ‖L‖=3/5 := by
  have hv : dot uniformDir uniformDir=1 := by simp [dot,←sq,uniform_direction_square]
  have he : ∑ i, levels 1 4 i*uniformDir i^2=5/3 := by
    simp [levels,Fin.sum_univ_three,uniform_direction_square]; norm_num
  have h := rank_one_load_inverse (levels 1 4) uniformDir (c:=5/3) (by norm_num) hv he
  norm_num [uniform_direction_square] at h ⊢
  exact h

theorem herzog_mach_equation_strict {b t c s : ℝ} (hb : 0<b) (hc : 0<c) (hct : c≤t)
    (hs : 0<s) (hsc : s<c)
    (he : s=b/Real.sqrt ((Real.sqrt (2*s*(c-s)+t^2)/(c-s))^2+1)) : s<root b t c := by
  let C := Real.sqrt (2*s*(c-s)+t^2)/(c-s)
  have hpos : 0<c-s := sub_pos.mpr hsc
  have hn : 0≤2*s*(c-s)+t^2 := by positivity
  have hCsq : C^2*(c-s)^2 = 2*s*(c-s)+t^2 := by
    simp [C,div_pow,hpos.ne',Real.sq_sqrt hn]
  have hd : 0<C^2+1 := by positivity
  have hid : s*Real.sqrt (C^2+1)=b := (eq_div_iff (Real.sqrt_pos_of_pos hd).ne').mp he
  have hs2 : s^2*(C^2+1)=b^2 := by
    have hh := congrArg (fun z : ℝ => z^2) hid
    change (s*Real.sqrt (C^2+1))^2=b^2 at hh
    rwa [mul_pow,Real.sq_sqrt hd.le] at hh
  apply herzog_mach_strict hb hc hct hs hsc
  unfold herzogMachQuartic
  nlinarith only [congrArg (·*(c-s)^2) hs2,congrArg (s^2*·) hCsq]

open scoped Matrix.Norms.L2Operator in
theorem penalty_leading_norm {b t k : ℝ} (ht : 0≤t) :
    let C := (penaltyWitness t b k).submatrix Fin.castSucc Fin.castSucc
    C=Matrix.diagonal (![t,0] : Fin 2 → ℝ) ∧ ‖C‖=t := by
  have he : (penaltyWitness t b k).submatrix Fin.castSucc Fin.castSucc =
      Matrix.diagonal (![t,0] : Fin 2 → ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨he,?_⟩
  rw [he,Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ht).2
    intro i; fin_cases i <;> simp [Real.norm_eq_abs,abs_of_nonneg ht,ht]
  · simpa [Real.norm_eq_abs,abs_of_nonneg ht] using norm_le_pi_norm (![t,0] : Fin 2 → ℝ) 0

/-- The complete penalty comparison: the cubic excludes the open interval for
every positive comparison base below A, and one exact fixed-data zero-penalty
instance has the cubic as its actual first positive spectral value. -/
theorem optimal_penalty_independent {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (A C : H →L[ℝ] H) (B : H →L[ℝ] V) {b t c : ℝ}
    (hb : 0<b) (hc : 0<c) (hct : c≤t) (hC : C.IsPositive)
    (hCA : ∀ x, inner ℝ (C x) x ≤ inner ℝ (A x) x) (ht : ∀ x, inner ℝ (C x) x≤t*inner ℝ x x)
    (hN : ∀ n, B n=0 → c*inner ℝ n n ≤ inner ℝ (C n) n)
    (hB : ∀ z∈B.kerᗮ, b*‖z‖≤‖B z‖) :
    (∀ s : ℝ, 0<s → s<root b t c → s∉spectrum ℝ (block A B)) ∧
      IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ (penaltyWitness t b (Real.sqrt (c/t)))} (root b t c) :=
  ⟨fun _ hs hsr => positive_exclusion A C B hb hc hct hs hsr hC hCA ht hN hB,
    (penalty_witness_exact hb hc hct).2.2⟩

end Saddle
