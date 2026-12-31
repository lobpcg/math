import Saddle.JointWitness
import Saddle.Applications
import Mathlib.Algebra.Order.Star.Real

namespace Saddle

noncomputable def bgExampleA (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1,a,0]
noncomputable def bgExampleB : Matrix (Fin 2) (Fin 3) ℝ := !![0,0,1;1,0,0]

/-- The matrix as ordered in Bradley--Greif, journal equation (14). -/
noncomputable def bgExampleMatrix (a : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (bgExampleA a) bgExampleB.transpose bgExampleB 0

def bgReindex : (Fin 3 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 2) where
  toFun := fun
    | .inl i => .inl (![1,2,0] i)
    | .inr j => .inr j
  invFun := fun
    | .inl i => .inl (![2,0,1] i)
    | .inr j => .inr j
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i|i) <;> fin_cases i <;> rfl

theorem bg_example_reindex (a : ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ bgReindex (jointMatrix a 1 1 1) = bgExampleMatrix a := by
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,bgReindex,bgExampleMatrix,
      bgExampleA,bgExampleB,jointMatrix,jointA,jointB,Matrix.diagonal,Matrix.fromBlocks,Matrix.submatrix]

theorem bg_example_spectrum (a s : ℝ) :
    s∈spectrum ℝ (bgExampleMatrix a) ↔ (s-a)*(s^2-1)*(s^2-s-1)=0 := by
  rw [←bg_example_reindex,AlgEquiv.spectrum_eq,joint_spectrum (by norm_num) (by norm_num)]
  unfold cubic
  ring_nf

theorem bg_example_edge {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    IsUnit (bgExampleMatrix a) ∧ root 1 a a=a ∧
      IsLeast {s : ℝ | 0<s ∧ s∈spectrum ℝ (bgExampleMatrix a)} a := by
  have nz : 0∉spectrum ℝ (bgExampleMatrix a) := by rw [bg_example_spectrum]; simp [ha.ne']
  have root_eq : root 1 a a=a := by rw [saturated_root ha (by norm_num),min_eq_left ha1.le]
  refine ⟨by simpa using (spectrum.notMem_iff.mp nz).neg,root_eq,?_⟩
  have h := (joint_endpoints ha ha1.le (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)<1 by norm_num) (show (1:ℝ)≤1 by rfl)).1
  rw [←bg_example_reindex,AlgEquiv.spectrum_eq]
  simpa [root_eq] using h

/-- The rows are orthonormal. The kernel is the second axis. On this axis the
positive-support projection D acts as the identity, so D N=N and κ=1. -/
theorem bg_example_data {a : ℝ} (_ha : 0<a) (ha1 : a<1) :
    let D := Matrix.diagonal (![1,1,0] : Fin 3 → ℝ)
    let e := (![0,1,0] : Fin 3 → ℝ)
    bgExampleB*bgExampleB.transpose=1 ∧
    (∀ x : Fin 3 → ℝ, bgExampleB.mulVec x=0 ↔ x=x 1 • e) ∧
    (∀ x : Fin 3 → ℝ, bgExampleB.mulVec x=0 → D.mulVec x=x) ∧
    IsLeast {r : ℝ | ∃ x : Fin 3 → ℝ, x 2=0 ∧ dot x x=1 ∧ dot ((bgExampleA a).mulVec x) x=r} a ∧
    IsGreatest {r : ℝ | ∃ x : Fin 3 → ℝ, x 2=0 ∧ dot x x=1 ∧ dot ((bgExampleA a).mulVec x) x=r} 1 := by
  have ker (x : Fin 3 → ℝ) : bgExampleB.mulVec x=0 ↔ x 0=0 ∧ x 2=0 := by
    constructor
    · intro h
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      simp [bgExampleB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h₀ h₁
      exact ⟨h₁,h₀⟩
    · rintro ⟨h₀,h₂⟩
      funext i; fin_cases i <;> simp [bgExampleB,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h₀,h₂]
  have forms (x : Fin 3 → ℝ) (h₂ : x 2=0) :
      dot x x=x 0^2+x 1^2 ∧ dot ((bgExampleA a).mulVec x) x=x 0^2+a*x 1^2 := by
    constructor <;> simp [dot,Fin.sum_univ_succ,bgExampleA,Matrix.mulVec_diagonal,h₂] <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [bgExampleB,Matrix.mul_apply,Fin.sum_univ_succ]
  · intro x; rw [ker]
    constructor
    · rintro ⟨h₀,h₂⟩; funext i; fin_cases i <;> simp [h₀,h₂]
    · intro h; exact ⟨by simpa using congrFun h 0,by simpa using congrFun h 2⟩
  · intro x h; obtain ⟨_,h₂⟩ := (ker x).1 h
    funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal,h₂]
  · refine ⟨⟨![0,1,0],rfl,?_,?_⟩,?_⟩
    · rw [(forms _ rfl).1]; norm_num
    · rw [(forms _ rfl).2]; norm_num
    · rintro r ⟨x,h₂,hu,rfl⟩
      rw [(forms _ h₂).1] at hu; rw [(forms _ h₂).2]
      nlinarith only [congrArg (a*·) hu,mul_nonneg (sub_nonneg.mpr ha1.le) (sq_nonneg (x 0))]
  · refine ⟨⟨![1,0,0],rfl,?_,?_⟩,?_⟩
    · rw [(forms _ rfl).1]; norm_num
    · rw [(forms _ rfl).2]; norm_num
    · rintro r ⟨x,h₂,hu,rfl⟩
      rw [(forms _ h₂).1] at hu; rw [(forms _ h₂).2]
      nlinarith only [hu,mul_nonneg (sub_nonneg.mpr ha1.le) (sq_nonneg (x 1))]

/-- Both admissible rank-one summands, their principal cosines with the actual
row space, and the values returned by the published angular bound. -/
theorem bg_example_splittings {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    let e := (![1,0,0] : Fin 3 → ℝ)
    let f := (![0,1,0] : Fin 3 → ℝ)
    let U := Matrix.vecMulVec e e
    let V := a • Matrix.vecMulVec f f
    let cosines := fun z : Fin 3 → ℝ =>
      {c : ℝ | ∃ y : Fin 2 → ℝ, dot y y=1 ∧ |dot z (bgExampleB.transpose.mulVec y)|=c}
    bgExampleA a=U+V ∧ U.PosSemidef ∧ V.PosSemidef ∧ U.rank=1 ∧ V.rank=1 ∧
    IsGreatest (cosines e) 1 ∧ IsGreatest (cosines f) 0 ∧
    min (1*(1-1)) (1*Real.sqrt (1-1))=0 ∧ min (a*(1-0)) (1*Real.sqrt (1-0))=a := by
  let e := (![1,0,0] : Fin 3 → ℝ)
  let f := (![0,1,0] : Fin 3 → ℝ)
  let U := Matrix.vecMulVec e e
  let V := a • Matrix.vecMulVec f f
  have hU : U=Matrix.diagonal (![1,0,0] : Fin 3 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U,e,Matrix.diagonal]
  have hV : V=Matrix.diagonal (![0,a,0] : Fin 3 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V,f,Matrix.vecMulVec,Matrix.diagonal]
  have hcos (y : Fin 2 → ℝ) :
      dot e (bgExampleB.transpose.mulVec y)=y 1 ∧ dot f (bgExampleB.transpose.mulVec y)=0 := by
    simp [e,f,dot,Fin.sum_univ_succ,Matrix.mulVec,dotProduct,bgExampleB]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change bgExampleA a=U+V
    rw [hU,hV]
    ext i j; fin_cases i <;> fin_cases j <;> simp [bgExampleA,Matrix.diagonal]
  · change U.PosSemidef; rw [hU]
    apply Matrix.PosSemidef.diagonal; intro i; fin_cases i <;> norm_num
  · change V.PosSemidef; rw [hV]
    apply Matrix.PosSemidef.diagonal; intro i; fin_cases i <;> simp [ha.le]
  · change U.rank=1
    have hs : Finset.univ.filter (fun i : Fin 3 => (![1,0,0] : Fin 3 → ℝ) i≠0) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hU,Matrix.rank_diagonal,Fintype.card_subtype,hs]; rfl
  · change V.rank=1
    have hs : Finset.univ.filter (fun i : Fin 3 => (![0,a,0] : Fin 3 → ℝ) i≠0) = {1} := by
      ext i; fin_cases i <;> simp [ha.ne']
    rw [hV,Matrix.rank_diagonal,Fintype.card_subtype,hs]; rfl
  · refine ⟨⟨![0,1],?_,?_⟩,?_⟩
    · norm_num [dot,Fin.sum_univ_succ]
    · rw [(hcos _).1]; norm_num
    · rintro r ⟨y,hu,rfl⟩
      rw [(hcos _).1]
      simp [dot,Fin.sum_univ_succ] at hu
      apply abs_le.mpr
      constructor <;> nlinarith only [hu,sq_nonneg (y 0)]
  · refine ⟨⟨![0,1],?_,?_⟩,?_⟩
    · norm_num [dot,Fin.sum_univ_succ]
    · rw [(hcos _).2]; norm_num
    · rintro r ⟨y,_,rfl⟩; rw [(hcos _).2]; simp
  · norm_num
  · simp [min_eq_left ha1.le]

/-- Kernel of the leading block, its actual support projection, and the
two eigenvectors retained by the respective splittings. -/
theorem bg_example_support {a : ℝ} (ha : 0<a) :
    let A := bgExampleA a
    let D := Matrix.diagonal (![1,1,0] : Fin 3 → ℝ)
    (∀ x : Fin 3 → ℝ, A.mulVec x=0 ↔ x 0=0 ∧ x 1=0) ∧
    (∀ x : Fin 3 → ℝ, D.mulVec x=![x 0,x 1,0]) ∧
    A.mulVec ![1,0,0]=![1,0,0] ∧ A.mulVec ![0,1,0]=a • ![0,1,0] := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      simp [bgExampleA,Matrix.mulVec_diagonal,ha.ne'] at h₀ h₁
      exact ⟨h₀,h₁⟩
    · rintro ⟨h₀,h₁⟩
      funext i; fin_cases i <;> simp [bgExampleA,Matrix.mulVec_diagonal,h₀,h₁]
  · intro x; funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · funext i; fin_cases i <;> simp [bgExampleA,Matrix.mulVec_diagonal]
  · funext i; fin_cases i <;> simp [bgExampleA,Matrix.mulVec_diagonal]

end Saddle
