import Saddle.ProductInverse
import Saddle.WitnessData
import Saddle.Edge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

namespace Saddle
open BigOperators

/-- Leading matrix and constraint of the joint four-data witness. -/
noncomputable def jointA (m M : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![m,0,M]

noncomputable def jointB (b k : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![b*Real.sqrt (1-k^2),b*k,0; 0,0,b]

noncomputable def jointMatrix (m M b k : ℝ) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (jointA m M) (jointB b k).transpose (jointB b k) 0

def jointReindex : (Fin 3 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 2) where
  toFun := fun
    | .inl i => ![Sum.inl 0,Sum.inl 1,Sum.inr 0] i
    | .inr i => ![Sum.inl 2,Sum.inr 1] i
  invFun := fun
    | .inl i => ![Sum.inl 0,Sum.inl 1,Sum.inr 0] i
    | .inr i => ![Sum.inl 2,Sum.inr 1] i
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i|i) <;> fin_cases i <;> rfl

theorem joint_shift (m M b k s : ℝ) :
    Matrix.reindex jointReindex jointReindex
      (s • (1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)-jointMatrix m M b k) =
    Matrix.fromBlocks
      (!![s-m,0,-b*Real.sqrt (1-k^2);0,s,-b*k;-b*Real.sqrt (1-k^2),-b*k,s] :
        Matrix (Fin 3) (Fin 3) ℝ) 0 0 (!![s-M,-b;-b,s] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply,jointReindex,jointMatrix,jointA,jointB,
      Matrix.fromBlocks,Matrix.one_apply,Matrix.diagonal,Matrix.submatrix,Matrix.transpose_apply]

theorem joint_spectrum {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (m M b s : ℝ) :
    s ∈ spectrum ℝ (jointMatrix m M b k) ↔ cubic b m (m*k^2) s * (s*(s-M)-b^2)=0 := by
  have hq : Matrix.det (!![s-M,-b;-b,s] : Matrix (Fin 2) (Fin 2) ℝ) = s*(s-M)-b^2 := by
    rw [Matrix.det_fin_two]; simp; ring
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Algebra.algebraMap_eq_smul_one,
    ← Matrix.det_reindex_self jointReindex,joint_shift,Matrix.det_fromBlocks_zero₂₁,
    one_angle_determinant hk hk1 s,hq]
  simp only [isUnit_iff_ne_zero,not_ne_iff]

/-- Both least signed spectral distances belong to the same real five-dimensional matrix. -/
theorem joint_endpoints {m M b k : ℝ} (hm : 0<m) (hmM : m≤M) (hb : 0<b)
    (hk : 0<k) (hk1 : k≤1) :
    let S := spectrum ℝ (jointMatrix m M b k)
    let r := root b m (m*k^2)
    let d := 2*b^2/(Real.sqrt (M^2+4*b^2)+M)
    IsLeast {s : ℝ | 0<s ∧ s∈S} r ∧ IsLeast {s : ℝ | 0<s ∧ -s∈S} d := by
  have hc : 0<m*k^2 := by positivity
  have hcm : m*k^2 ≤ m := by
    nlinarith only [mul_nonneg hm.le (mul_nonneg (sub_nonneg.mpr hk1) (by linarith : 0≤1+k))]
  obtain ⟨⟨hr,hrb⟩,hz⟩ := root_spec hb hc hcm
  obtain ⟨hd,hdz,hsmall⟩ := negative_endpoint hb (hm.le.trans hmM)
  simp only
  constructor
  · refine ⟨⟨hr,(joint_spectrum hk.le hk1 _ _ _ _).2 (mul_eq_zero.mpr (.inl hz))⟩,?_⟩
    rintro s ⟨hs,h⟩
    by_contra! hsr
    rcases mul_eq_zero.mp ((joint_spectrum hk.le hk1 _ _ _ _).1 h) with he|he
    · exact ((root_test hb hc hcm hs.le (hsr.le.trans hrb)).2.mp hsr).ne' he
    · have hsM := hsr.le.trans ((hrb.trans (min_le_left ..)).trans hmM)
      nlinarith only [he,mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hsM),sq_pos_of_pos hb]
  · refine ⟨⟨hd,(joint_spectrum hk.le hk1 _ _ _ _).2 (mul_eq_zero.mpr (.inr (by nlinarith only [hdz])))⟩,?_⟩
    rintro s ⟨hs,h⟩
    by_contra! hsd
    have ht := hsmall s hs hsd
    rcases mul_eq_zero.mp ((joint_spectrum hk.le hk1 _ _ _ _).1 h) with he|he
    · have hsm : s*(m+s)<b^2 := by nlinarith only [ht,mul_nonneg hs.le (sub_nonneg.mpr hmM)]
      unfold cubic at he
      nlinarith only [he,mul_pos hs (sub_pos.mpr hsm),mul_pos (sq_pos_of_pos hb) hc]
    · nlinarith only [he,ht]

theorem joint_leading_extrema {m M : ℝ} (hm : 0<m) (hmM : m≤M) :
    (∀ x : Fin 3 → ℝ, (jointA m M).mulVec x=0 ↔ x 0=0 ∧ x 2=0) ∧
    let Q := {r : ℝ | ∃ x : Fin 3 → ℝ, x 1=0 ∧ dot x x=1 ∧ dot ((jointA m M).mulVec x) x=r}
    IsLeast Q m ∧ IsGreatest Q M := by
  have hM := hm.trans_le hmM
  constructor
  · intro x
    constructor
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [jointA,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hm.ne',hM.ne'] at h0 h2
      exact ⟨h0,h2⟩
    · rintro ⟨h₀,h₂⟩
      funext i; fin_cases i <;> simp [jointA,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h₀,h₂]
  · have forms (x : Fin 3 → ℝ) (hx : x 1=0) :
        dot x x=x 0^2+x 2^2 ∧ dot ((jointA m M).mulVec x) x=m*x 0^2+M*x 2^2 := by
      constructor <;> simp [dot,jointA,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hx] <;> ring
    constructor
    · refine ⟨⟨![1,0,0],rfl,?_,?_⟩,?_⟩
      · rw [(forms _ rfl).1]; norm_num
      · rw [(forms _ rfl).2]; norm_num
      · rintro r ⟨x,hx,hn,rfl⟩
        rw [(forms _ hx).1] at hn; rw [(forms _ hx).2]
        nlinarith only [congrArg (m*·) hn,mul_nonneg (sub_nonneg.mpr hmM) (sq_nonneg (x 2))]
    · refine ⟨⟨![0,0,1],rfl,?_,?_⟩,?_⟩
      · rw [(forms _ rfl).1]; norm_num
      · rw [(forms _ rfl).2]; norm_num
      · rintro r ⟨x,hx,hn,rfl⟩
        rw [(forms _ hx).1] at hn; rw [(forms _ hx).2]
        nlinarith only [congrArg (M*·) hn,mul_nonneg (sub_nonneg.mpr hmM) (sq_nonneg (x 0))]

/-- Every unit kernel vector has exactly the prescribed positive-support mass.
The Gram identity gives both singular values of the two-row constraint. -/
theorem joint_constraint_data {b k : ℝ} (hb : 0<b) (hk : 0≤k) (hk1 : k≤1) :
    jointB b k * (jointB b k).transpose=b^2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    {r : ℝ | ∃ x : Fin 3 → ℝ, (jointB b k).mulVec x=0 ∧ dot x x=1 ∧ x 0^2+x 2^2=r}={k^2} := by
  let h := Real.sqrt (1-k^2)
  have hsq : h^2=1-k^2 := Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (by linarith : 0≤1+k)])
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jointB,Matrix.mul_apply,Fin.sum_univ_succ,← show h=Real.sqrt (1-k^2) from rfl] <;>
      nlinarith only [congrArg (b^2*·) hsq]
  · ext r
    constructor
    · rintro ⟨x,hB,hn,rfl⟩
      have h₀ := congrFun hB 0
      have h₂ := congrFun hB 1
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,jointB,← show h=Real.sqrt (1-k^2) from rfl] at h₀ h₂
      have hx₂ := h₂.resolve_left hb.ne'
      have heq : h*x 0 = -(k*x 1) := by
        apply (mul_left_cancel₀ hb.ne' : ∀ {a c : ℝ}, b*a=b*c → a=c)
        nlinarith only [h₀]
      have hr : x 0^2+x 1^2=1 := by simp [dot,Fin.sum_univ_succ,hx₂] at hn; nlinarith only [hn]
      simp only [Set.mem_singleton_iff,hx₂]; norm_num
      nlinarith only [congrArg (fun a : ℝ => a^2) heq,congrArg (·*x 0^2) hsq,congrArg (k^2*·) hr]
    · rintro (rfl : r=k^2)
      refine ⟨![k,-h,0],?_,?_,?_⟩
      · funext i; fin_cases i <;> simp [jointB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,←show h=Real.sqrt (1-k^2) from rfl]; ring
      · simp [dot,Fin.sum_univ_succ]; nlinarith only [hsq]
      · simp

/-- For a self-adjoint isomorphism both attained inner endpoints determine its exact
Hilbert inverse norm. -/
theorem inverse_norm_of_exact_gaps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (u : (E →L[ℝ] E)ˣ) (hu : (u : E →L[ℝ] E).IsSymmetric) {r d : ℝ}
    (hp : IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ (u : E →L[ℝ] E)} r)
    (hn : IsLeast {s : ℝ | 0<s ∧ -s∈spectrum ℝ (u : E →L[ℝ] E)} d) :
    ‖(↑u⁻¹ : E →L[ℝ] E)‖ = max r⁻¹ d⁻¹ := by
  have hr := hp.1.1
  have hd := hn.1.1
  apply le_antisymm (inverse_norm_of_spectral_gaps u hu hr hd
    (fun _ hs hh h => hh.not_ge (hp.2 ⟨hs,h⟩)) (fun _ hs hh h => hh.not_ge (hn.2 ⟨hs,h⟩)))
  have hposInv := (spectrum.inv_mem_iff (r:=Units.mk0 r hr.ne') (a:=u)).mp hp.1.2
  have hnegInv := (spectrum.inv_mem_iff (r:=Units.mk0 (-d) (neg_ne_zero.mpr hd.ne')) (a:=u)).mp hn.1.2
  have gpos := spectrum.norm_le_norm_of_mem hposInv
  have gneg := spectrum.norm_le_norm_of_mem hnegInv
  apply max_le
  · simpa [Real.norm_eq_abs,abs_of_pos hr] using gpos
  · simpa [Real.norm_eq_abs,abs_of_pos hd] using gneg

theorem joint_inverse_norm {m M b k : ℝ} (hm : 0<m) (hmM : m≤M) (hb : 0<b)
    (hk : 0<k) (hk1 : k≤1) :
    let T := Matrix.toEuclideanCLM (n:=Fin 3 ⊕ Fin 2) (𝕜:=ℝ) (jointMatrix m M b k)
    ∃ u : (EuclideanSpace ℝ (Fin 3 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin 2))ˣ,
      ↑u=T ∧ ‖(↑u⁻¹ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin 2))‖ =
      max (root b m (m*k^2))⁻¹ (2*b^2/(Real.sqrt (M^2+4*b^2)+M))⁻¹ := by
  let W := jointMatrix m M b k
  let T := Matrix.toEuclideanCLM (n:=Fin 3 ⊕ Fin 2) (𝕜:=ℝ) W
  have spec : spectrum ℝ T = spectrum ℝ W := AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n:=Fin 3 ⊕ Fin 2) (𝕜:=ℝ)).toAlgEquiv W
  have zero : 0∉spectrum ℝ T := by
    rw [spec,joint_spectrum hk.le hk1]
    simp [cubic,hb.ne',hm.ne',hk.ne']
  obtain ⟨u,hu⟩ : IsUnit T := by simpa using (spectrum.notMem_iff.mp zero).neg
  have sym : IsSelfAdjoint W := by
    change (jointMatrix m M b k).conjTranspose = _
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      rfl
  have symT : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (sym.map (Matrix.toEuclideanCLM (n:=Fin 3 ⊕ Fin 2) (𝕜:=ℝ)))
  obtain ⟨hp,hn⟩ := joint_endpoints hm hmM hb hk hk1
  refine ⟨u,hu,inverse_norm_of_exact_gaps u (hu.symm ▸ symT) ?_ ?_⟩
  · simpa only [hu,spec] using hp
  · simpa only [hu,spec] using hn

noncomputable def planeConstraint {n : ℕ} (v : Fin n → ℝ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  b • (1-Matrix.vecMulVec v v)

noncomputable def planeMatrix {n : ℕ} (a v : Fin n → ℝ) (b : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal a) (planeConstraint v b) (planeConstraint v b) 0

theorem plane_constraint_action {n : ℕ} (v x : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    (planeConstraint v b).mulVec x i=b*normalComponent v x i := by
  rw [planeConstraint,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  rfl

theorem matrix_spectrum_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (s : ℝ) :
    s∈spectrum ℝ W ↔ ∃ x : ι → ℝ, x≠0 ∧ W.mulVec x=s • x := by
  rw [←AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' W,←Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    exact ⟨x,hx.2,hx.apply_eq_smul⟩
  · rintro ⟨x,hx,h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=x) ⟨Module.End.mem_eigenspace_iff.mpr h,hx⟩

theorem plane_matrix_spectrum {n : ℕ} (a v : Fin n → ℝ) (b s : ℝ)
    (hv : dot v v=1) (hs : s≠0) : s∈spectrum ℝ (planeMatrix a v b) ↔ planeEigen a v b s := by
  rw [matrix_spectrum_eigenvector]
  have act (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
      (planeMatrix a v b).mulVec z (.inl i) = a i*z (.inl i)+b*normalComponent v (z ∘ Sum.inr) i ∧
      (planeMatrix a v b).mulVec z (.inr i) = b*normalComponent v (z ∘ Sum.inl) i := by
    simp [planeMatrix,Matrix.fromBlocks_mulVec,plane_constraint_action,Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨z,hz,h⟩
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have h₁ (i) : a i*x i+b*normalComponent v y i=s*x i := (act z i).1.symm.trans (congrFun h (.inl i))
    have h₂ (i) : b*normalComponent v x i=s*y i := (act z i).2.symm.trans (congrFun h (.inr i))
    have ho : dot v y=0 := by
      have hh : b*dot v (normalComponent v x)=s*dot v y := by
        unfold dot; rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        linear_combination v i * h₂ i
      rw [component_orthogonal hv,mul_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hs
    refine ⟨x,y,?_,ho,?_,h₂⟩
    · intro hx; apply hz; funext z'
      rcases z' with i|i
      · exact congrFun hx i
      · have hxi := h₂ i
        simp [hx,normalComponent,dot] at hxi
        exact (hxi.resolve_left hs)
    · intro i; simpa [normalComponent,ho] using h₁ i
  · rintro ⟨x,y,hx,ho,h₁,h₂⟩
    refine ⟨Sum.elim x y,?_,?_⟩
    · intro hz; apply hx; funext i; exact congrFun hz (.inl i)
    · funext i; rcases i with i|i
      · rw [(act _ i).1]; simpa [normalComponent,Function.comp_def,ho] using h₁ i
      · rw [(act _ i).2]; exact h₂ i

/-- The projected witness also obeys the negative exclusion down to the sharp
two-by-two endpoint, for any number of diagonal levels between zero and M. -/
theorem plane_negative_exclusion {n : ℕ} {a v : Fin n → ℝ} {s b M : ℝ}
    (ha : ∀ i, 0≤a i) (haM : ∀ i, a i≤M) (hs : 0<s)
    (hsmall : s*(M+s)<b^2) : ¬planeEigen a v b (-s) := by
  rintro ⟨x,y,hx,ho,h₁,h₂⟩
  have hv : ∃ i, y i≠0 := by
    by_contra! h
    apply hx; funext i
    have pos : 0<a i+s := add_pos_of_nonneg_of_pos (ha i) hs
    have he : (a i+s)*x i=0 := by nlinarith only [h₁ i,congrArg (b*·) (h i)]
    exact (mul_eq_zero.mp he).resolve_left pos.ne'
  have hnorm : 0<dot y y := by
    unfold dot
    obtain ⟨i,hi⟩ := hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (y j)) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  have orth : s*dot y y = -b*dot x y := by
    have eq : s*dot y y + b*dot x y = b*dot v x*dot v y := by
      unfold dot; rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [dot] at h₂
      linear_combination (y i)*(h₂ i)
    rw [ho,mul_zero] at eq; linarith
  have each (i) : b^2*(y i*y i)≤(M+s)*(-b)*(x i*y i) := by
    have h : b*y i = -(a i+s)*x i := by nlinarith only [h₁ i]
    nlinarith only [congrArg (fun q : ℝ => q^2) h,congrArg (fun q : ℝ => (M+s)*x i*q) h,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (haM i)) (add_nonneg (ha i) hs.le)) (sq_nonneg (x i))]
  have hsum : b^2*dot y y ≤ (M+s)*(-b)*dot x y := by
    unfold dot; rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => each i)
  rw [mul_assoc,← orth] at hsum
  nlinarith only [hsum,mul_pos (sub_pos.mpr hsmall) hnorm]

/-- The separated 2×2 saddle pair in the same matrix as the projected three-level core. -/
noncomputable def jointTwoMatrix (m t M b k j : ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 2) ((Fin 3 ⊕ Fin 3) ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (planeMatrix (levels m t) (direction k j) b) 0 0 (!![M,b;b,0])

theorem joint_two_spectrum {m t M b k j s : ℝ} (hj : 0≤j) (hjk : j≤k) (hk1 : k≤1)
    (hs : s≠0) :
    s∈spectrum ℝ (jointTwoMatrix m t M b k j) ↔
      planeEigen (levels m t) (direction k j) b s ∨ s*(s-M)=b^2 := by
  let A := planeMatrix (levels m t) (direction k j) b
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![M,b;b,0]
  have shift : s • (1 : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 2) ((Fin 3 ⊕ Fin 3) ⊕ Fin 2) ℝ) -
      jointTwoMatrix m t M b k j =
      Matrix.fromBlocks (s • 1-A) 0 0 (s • 1-D) := by
    rw [jointTwoMatrix,← Matrix.fromBlocks_one,Matrix.fromBlocks_smul,sub_eq_add_neg,
      Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
    simp [sub_eq_add_neg,A,D]
  have hD : (s • 1-D).det=s*(s-M)-b^2 := by
    rw [Matrix.det_fin_two]; simp [D]; ring
  have hA := plane_matrix_spectrum (levels m t) (direction k j) b s (direction_facts hj hjk hk1).1 hs
  change s∈spectrum ℝ A ↔ _ at hA
  rw [←hA]
  simp only [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Algebra.algebraMap_eq_smul_one,shift,
    Matrix.det_fromBlocks_zero₂₁,hD,isUnit_iff_ne_zero,not_ne_iff,mul_eq_zero,sub_eq_zero]

/-- Both inner endpoints, including the boundary case where the positive edge equals b. -/
theorem joint_two_endpoints {m t M b k j : ℝ} (hm : 0<m) (hmt : m≤t) (htM : t≤M) (hb : 0<b)
    (hk : 0<k) (hk1 : k≤1) (hj : 0≤j) (hjk : j≤k) :
    let S := spectrum ℝ (jointTwoMatrix m t M b k j)
    let d := 2*b^2/(Real.sqrt (M^2+4*b^2)+M)
    IsLeast {s : ℝ | 0<s ∧ s∈S} (edge b m t k j) ∧ IsLeast {s : ℝ | 0<s ∧ -s∈S} d := by
  have e := edge_attained hb hm hmt hk hk1 hj hjk
  have he := (edge_positive (m:=m) (t:=t) (k:=k) (j:=j) hb).2
  have hM := (hm.le.trans hmt).trans htM
  obtain ⟨hd,hdz,hsmall⟩ := negative_endpoint hb hM
  constructor
  · refine ⟨⟨e.1.1,(joint_two_spectrum hj hjk hk1 e.1.1.ne').2 (.inl e.1.2)⟩,?_⟩
    rintro s ⟨hs,hh⟩
    rcases (joint_two_spectrum hj hjk hk1 hs.ne').1 hh with h|h
    · exact e.2 ⟨hs,h⟩
    · by_contra! hse
      have hsb := hse.trans_le he
      nlinarith only [h,mul_nonneg hs.le hM,mul_pos (sub_pos.mpr hsb) (add_pos hb hs)]
  · refine ⟨⟨hd,(joint_two_spectrum hj hjk hk1 (neg_ne_zero.mpr hd.ne')).2 (.inr (by nlinarith only [hdz]))⟩,?_⟩
    rintro s ⟨hs,hh⟩
    by_contra! hsd
    have hsmall' := hsmall s hs hsd
    rcases (joint_two_spectrum hj hjk hk1 (neg_ne_zero.mpr hs.ne')).1 hh with h|h
    · apply (plane_negative_exclusion (M:=M) (fun i => ?_) (fun i => ?_) hs hsmall') h
      · fin_cases i <;> simp [levels,hm.le,hm.le.trans hmt]
      · fin_cases i <;> simp [levels,hM,hmt.trans htM,htM]
    · nlinarith only [h,hsmall']

open scoped Matrix.Norms.L2Operator in
/-- Four Penrose equations and the exact induced Euclidean norm, including when zero
is an eigenvalue. The reciprocal of the zero eigenvalue in Lean is zero. -/
theorem finite_penrose_norm_of_edges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : W.IsHermitian) {r d : ℝ}
    (hp : IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ W} r)
    (hn : IsLeast {s : ℝ | 0<s ∧ -s∈spectrum ℝ W} d) :
    ∃ G : Matrix ι ι ℝ, W*G*W=W ∧ G*W*G=G ∧ (W*G).IsHermitian ∧
      (G*W).IsHermitian ∧ ‖G‖=max r⁻¹ d⁻¹ := by
  let f := hW.eigenvalues
  let e := Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
  let D := Matrix.diagonal f
  let C := Matrix.diagonal fun i => (f i)⁻¹
  have hdiag : W=e D := by simpa [e,D,f,Function.comp_def] using hW.spectral_theorem
  have hprod : D*C*D=D := by
    simp only [D,C,Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : f i=0 <;> simp [h]
  have hprod' : C*D*C=C := by
    simp only [D,C,Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : f i=0 <;> simp [h]
  have sym₁ : IsSelfAdjoint (D*C) := by
    simp only [D,C,Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_diagonal _
  have sym₂ : IsSelfAdjoint (C*D) := by
    simp only [D,C,Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_diagonal _
  refine ⟨e C,?_,?_,?_,?_,?_⟩
  · rw [hdiag,←map_mul,←map_mul,hprod]
  · rw [hdiag,←map_mul,←map_mul,hprod']
  · rw [hdiag,←map_mul]; exact sym₁.map e
  · rw [hdiag,←map_mul]; exact sym₂.map e
  have heq : ‖e C‖=‖fun i => (f i)⁻¹‖ := by
    change ‖(hW.eigenvectorUnitary : Matrix ι ι ℝ)*C*star (hW.eigenvectorUnitary : Matrix ι ι ℝ)‖=_
    rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  rw [heq]
  have hr := hp.1.1
  have hd := hn.1.1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (inv_nonneg.mpr hr.le))).mpr
    intro i
    have hsp := hW.eigenvalues_mem_spectrum_real i
    change f i∈spectrum ℝ W at hsp
    rcases lt_trichotomy (f i) 0 with hi|hi|hi
    · have h := hn.2 (show 0< -(f i) ∧ - -(f i)∈spectrum ℝ W from ⟨neg_pos.mpr hi,by simpa using hsp⟩)
      simpa [Real.norm_eq_abs,abs_of_neg hi] using (inv_anti₀ hd h).trans (le_max_right r⁻¹ d⁻¹)
    · simp [hi,le_max_of_le_left (inv_nonneg.mpr hr.le)]
    · have h := hp.2 ⟨hi,hsp⟩
      simpa [Real.norm_eq_abs,abs_of_pos hi] using (inv_anti₀ hr h).trans (le_max_left r⁻¹ d⁻¹)
  · have hpos := hp.1.2
    have hneg := hn.1.2
    rw [hW.spectrum_real_eq_range_eigenvalues] at hpos hneg
    obtain ⟨i,hi⟩ := hpos
    obtain ⟨j,hj⟩ := hneg
    change f i=r at hi
    change f j= -d at hj
    apply max_le
    · simpa [Real.norm_eq_abs,hi,abs_of_pos hr] using norm_le_pi_norm (fun a => (f a)⁻¹) i
    · simpa [Real.norm_eq_abs,hj,abs_of_pos hd] using norm_le_pi_norm (fun a => (f a)⁻¹) j

theorem plane_constraint_hermitian {n : ℕ} (v : Fin n → ℝ) (b : ℝ) :
    (planeConstraint v b).IsHermitian := by
  ext i j
  simp [planeConstraint,Matrix.vecMulVec,Matrix.one_apply,eq_comm,mul_comm]

open scoped Matrix.Norms.L2Operator in
theorem joint_two_pseudoinverse {m t M b k j : ℝ} (hm : 0<m) (hmt : m≤t) (htM : t≤M)
    (hb : 0<b) (hk : 0<k) (hk1 : k≤1) (hj : 0≤j) (hjk : j≤k) :
    let W := jointTwoMatrix m t M b k j
    ∃ G, W*G*W=W ∧ G*W*G=G ∧ (W*G).IsHermitian ∧ (G*W).IsHermitian ∧
      ‖G‖=max (edge b m t k j)⁻¹ (2*b^2/(Real.sqrt (M^2+4*b^2)+M))⁻¹ := by
  have hc := plane_constraint_hermitian (direction k j) b
  have sym : (jointTwoMatrix m t M b k j).IsHermitian := by
    ext p q
    rcases p with (i|i)|i <;> rcases q with (j'|j')|j'
    all_goals first | exact congrFun (congrFun hc _) _ | rfl | fin_cases i <;> fin_cases j' <;> rfl
  obtain ⟨hp,hn⟩ := joint_two_endpoints hm hmt htM hb hk hk1 hj hjk
  exact finite_penrose_norm_of_edges _ sym hp hn

/-- In the ordered direct sum, these indices pick out all primal, respectively all
multiplier coordinates. The scalar mode has primal index 0 and multiplier index 1. -/
def jointTwoIndex (dual : Bool) : Fin 3 ⊕ Unit → (Fin 3 ⊕ Fin 3) ⊕ Fin 2
  | .inl i => .inl (if dual then .inr i else .inl i)
  | .inr _ => .inr (if dual then 1 else 0)

/-- The appended constraint sends (x,z) to (b P x,b z); the leading matrix has
the four diagonal entries 0,m,t,M. Both blocks are extracted from the actual witness. -/
theorem joint_two_action (m t M b k j : ℝ) (x : Fin 3 → ℝ) (z : ℝ) :
    let W := jointTwoMatrix m t M b k j
    let u := Sum.elim x (fun _ : Unit => z)
    (W.submatrix (jointTwoIndex false) (jointTwoIndex false)).mulVec u =
      Sum.elim (fun i => levels m t i * x i) (fun _ => M*z) ∧
    (W.submatrix (jointTwoIndex true) (jointTwoIndex false)).mulVec u =
      Sum.elim (fun i => b*normalComponent (direction k j) x i) (fun _ => b*z) := by
  let W := jointTwoMatrix m t M b k j
  have hA : W.submatrix (jointTwoIndex false) (jointTwoIndex false) =
      Matrix.fromBlocks (Matrix.diagonal (levels m t)) 0 0 (Matrix.of fun _ _ : Unit => M) := by
    ext (i|i) (j'|j') <;> rfl
  have hB : W.submatrix (jointTwoIndex true) (jointTwoIndex false) =
      Matrix.fromBlocks (planeConstraint (direction k j) b) 0 0 (Matrix.of fun _ _ : Unit => b) := by
    ext (i|i) (j'|j') <;> rfl
  constructor
  · rw [hA,Matrix.fromBlocks_mulVec]
    funext i; rcases i with i|i
    · simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec,dotProduct]
  · rw [hB,Matrix.fromBlocks_mulVec]
    funext i; rcases i with i|i
    · simp [plane_constraint_action,Function.comp_def]
    · simp [Matrix.mulVec,dotProduct]

/-- Appending the scalar pair preserves both unit-kernel projection masses.
On the perpendicular complement the actual constraint scales every vector by b. -/
theorem joint_two_constraint_data {m t M b k j : ℝ} (hb : 0<b)
    (hj : 0≤j) (hjk : j≤k) (hk1 : k≤1) :
    let W := jointTwoMatrix m t M b k j
    let B := W.submatrix (jointTwoIndex true) (jointTwoIndex false)
    let v := direction k j
    (∀ (x : Fin 3 → ℝ) (z : ℝ), B.mulVec (Sum.elim x (fun _ => z))=0 ↔
      z=0 ∧ ∀ i, normalComponent v x i=0) ∧
    (∀ (x : Fin 3 → ℝ) (z : ℝ), dot v x=0 →
      B.mulVec (Sum.elim x (fun _ => z))= b • Sum.elim x (fun _ => z)) ∧
    {q : ℝ × ℝ | ∃ (x : Fin 3 → ℝ) (z : ℝ), B.mulVec (Sum.elim x (fun _ => z))=0 ∧
      dot x x+z^2=1 ∧ (x 1^2+x 2^2+z^2,x 2^2+z^2)=q}={(k^2,j^2)} := by
  let v := direction k j
  let B := (jointTwoMatrix m t M b k j).submatrix (jointTwoIndex true) (jointTwoIndex false)
  have ker (x : Fin 3 → ℝ) (z : ℝ) :
      B.mulVec (Sum.elim x (fun _ => z))=0 ↔ z=0 ∧ ∀ i, normalComponent v x i=0 := by
    rw [(joint_two_action m t M b k j x z).2]
    constructor
    · intro h
      exact ⟨(mul_eq_zero.mp (congrFun h (.inr ()))).resolve_left hb.ne',
        fun i => (mul_eq_zero.mp (congrFun h (.inl i))).resolve_left hb.ne'⟩
    · rintro ⟨rfl,h⟩
      funext i; rcases i with i|i <;> simp [show direction k j=v from rfl,h]
  refine ⟨ker,?_,?_⟩
  · intro x z ho
    rw [(joint_two_action m t M b k j x z).2]
    funext i; rcases i with i|i <;> simp [normalComponent,ho]
  · ext q
    constructor
    · rintro ⟨x,z,h,hn,rfl⟩
      obtain ⟨rfl,hh⟩ := (ker _ _).mp h
      have hu : dot x x=1 := by simpa using hn
      obtain ⟨h₁,h₂⟩ := witness_unit_tails hj hjk hk1 hu hh
      simp [h₂]; linarith only [h₁,h₂]
    · rintro (rfl : q=(k^2,j^2))
      have h := direction_facts hj hjk hk1
      refine ⟨v,0,(ker _ _).2 ⟨rfl,direction_attains hj hjk hk1⟩,?_,?_⟩
      · simpa using h.1
      · simp [v,h.2.2]; linarith only [h.2.1,h.2.2]

theorem joint_two_singular {m t M b k j : ℝ} (hj : 0≤j) (hjk : j≤k) (hk1 : k≤1) :
    (0 : ℝ)∈spectrum ℝ (jointTwoMatrix m t M b k j) := by
  let v := direction k j
  let w := Sum.elim (Sum.elim (0 : Fin 3 → ℝ) v) (0 : Fin 2 → ℝ)
  apply (matrix_spectrum_eigenvector _ _).2
  refine ⟨w,?_,?_⟩
  · intro hh
    have hz : v=0 := by funext i; exact congrFun hh (.inl (.inr i))
    have hu := (direction_facts hj hjk hk1).1
    change dot v v=1 at hu
    simp [hz,dot] at hu
  · simp [jointTwoMatrix,planeMatrix,w,Matrix.fromBlocks_mulVec,Function.comp_def]
    funext i
    rcases i with (i|i)|i
    · simp [plane_constraint_action,v,direction_attains hj hjk hk1,Matrix.mulVec_diagonal]
    · simp [plane_constraint_action,normalComponent,dot]
    · fin_cases i <;> rfl

end Saddle
