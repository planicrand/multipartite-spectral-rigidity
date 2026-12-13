import UnifiedSpectralRigidityLean.V05.JointAlignment


/-! Algebra and scalar bounds for the aligned core. The big rank-one term is
transported exactly, so no factor of n/r appears in these estimates. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem aligned_vector_transpose (U : Matrix I I ℝ) (e u : Column I)
    (hU : Uᵀ*U=1) (he : U*e=u) : Uᵀ*u=e := by
  rw [← he,← Matrix.mul_assoc,hU,Matrix.one_mul]

/-- Exact conjugation of the rank-one part and the dense incidence term. -/
theorem aligned_core_blocks (d e u : Column I) (U A D : Matrix I I ℝ)
    (l : Matrix (Fin 1) J ℝ) (V : Matrix I J ℝ) (H : Matrix J J ℝ) (s n : ℝ)
    (hU : Uᵀ*U=1) (he : U*e=u) (hd : d=s • u) :
    diagonalBlocks Uᵀ (1 : Matrix J J ℝ) *
      Matrix.fromBlocks (d*dᵀ-n • 1-A) (d*l+D*V) (d*l+D*V)ᵀ H *
      diagonalBlocks U (1 : Matrix J J ℝ) =
    Matrix.fromBlocks (s^2 • (e*eᵀ)-n • 1-Uᵀ*A*U)
      (s • (e*l)+Uᵀ*D*V) (s • (e*l)+Uᵀ*D*V)ᵀ H := by
  have hu : Uᵀ*d=s • e := by rw [hd,Matrix.mul_smul,aligned_vector_transpose U e u hU he]
  have ht : dᵀ*U=s • eᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul] using
      congrArg Matrix.transpose hu
  have hr : Uᵀ*(d*dᵀ)*U=s^2 • (e*eᵀ) := by
    calc
      _ = (Uᵀ*d)*(dᵀ*U) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hu,ht,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have hc : Uᵀ*(d*l+D*V)=s • (e*l)+Uᵀ*D*V := by
    rw [Matrix.mul_add,← Matrix.mul_assoc,hu,Matrix.smul_mul,← Matrix.mul_assoc]
  have hd' : Uᵀ*(d*dᵀ-n • 1-A)*U=s^2 • (e*eᵀ)-n • 1-Uᵀ*A*U := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,hr,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hU]
  have hc' : (d*l+D*V)ᵀ*U=(s • (e*l)+Uᵀ*D*V)ᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose hc
  simp only [diagonalBlocks,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,hd',hc,hc']

/-- The explicit alignment matrix on the active coordinates and one aggregate
coordinate. These entries do not depend on the unnormalized core size. -/
def aggregateColumn (I : Type) : Column (I ⊕ Unit) := fun i _ => Sum.elim (fun _ => 0) (fun _ => 1) i

theorem aggregateColumn_norm (I : Type) [Fintype I] [DecidableEq I] :
    (aggregateColumn I)ᵀ*aggregateColumn I=1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [aggregateColumn,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]

theorem aggregateColumn_inner (u : Column (I ⊕ Unit)) :
    (aggregateColumn I)ᵀ*u = u (.inr ()) 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [aggregateColumn,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,
    Matrix.smul_apply,smul_eq_mul]

def aggregateAlign (u : Column (I ⊕ Unit)) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  alignCore (aggregateColumn I) u (u (.inr ()) 0)

theorem aggregateAlign_orthogonal (u : Column (I ⊕ Unit)) (hu : uᵀ*u=1)
    (hc : 0≤u (.inr ()) 0) : (aggregateAlign u)ᵀ*aggregateAlign u=1 :=
  alignCore_orthogonal _ _ _ (aggregateColumn_norm I) hu (aggregateColumn_inner u) (by linarith)

theorem aggregateAlign_apply (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0) :
    aggregateAlign u * aggregateColumn I=u :=
  alignCore_apply _ _ _ (aggregateColumn_norm I) (aggregateColumn_inner u) (by linarith)

theorem aggregateAlign_active_active (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0) (i j : I) :
    aggregateAlign u (.inl i) (.inl j) = (1 : Matrix I I ℝ) i j -
      u (.inl i) 0*u (.inl j) 0/(1+u (.inr ()) 0) := by
  rw [aggregateAlign,alignCore_explicit _ _ _ (aggregateColumn_norm I) (aggregateColumn_inner u) (by linarith)]
  simp [aggregateColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_one] <;> ring

theorem aggregateAlign_active_aggregate (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0) (i : I) :
    aggregateAlign u (.inl i) (.inr ())=u (.inl i) 0 := by
  rw [aggregateAlign,alignCore_explicit _ _ _ (aggregateColumn_norm I) (aggregateColumn_inner u) (by linarith)]
  simp [aggregateColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_one]
  field_simp [show 1+u (.inr ()) 0≠0 by linarith] <;> ring

theorem aggregateAlign_aggregate_active (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0) (i : I) :
    aggregateAlign u (.inr ()) (.inl i)= -u (.inl i) 0 := by
  rw [aggregateAlign,alignCore_explicit _ _ _ (aggregateColumn_norm I) (aggregateColumn_inner u) (by linarith)]
  simp [aggregateColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_one]
  field_simp [show 1+u (.inr ()) 0≠0 by linarith] <;> ring

theorem aggregateAlign_aggregate_aggregate (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0) :
    aggregateAlign u (.inr ()) (.inr ())=u (.inr ()) 0 := by
  rw [aggregateAlign,alignCore_explicit _ _ _ (aggregateColumn_norm I) (aggregateColumn_inner u) (by linarith)]
  simp [aggregateColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_one]
  field_simp [show 1+u (.inr ()) 0≠0 by linarith] <;> ring

/-- The active-active entry error is quadratic, not linear, in the small
active coordinates. The bound is independent of the size of the core. -/
theorem aggregateAlign_active_error (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0)
    (δ : ℝ) (hδ : 0≤δ) (h : ∀ i : I, |u (.inl i) 0|≤δ) (i j : I) :
    |aggregateAlign u (.inl i) (.inl j)-(1 : Matrix I I ℝ) i j|≤δ^2 := by
  rw [aggregateAlign_active_active u hc i j]
  rw [show (1 : Matrix I I ℝ) i j-u (.inl i) 0*u (.inl j) 0/(1+u (.inr ()) 0)-
      (1 : Matrix I I ℝ) i j = -(u (.inl i) 0*u (.inl j) 0/(1+u (.inr ()) 0)) by ring]
  rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (show 0≤1+u (.inr ()) 0 by linarith)]
  apply (div_le_iff₀ (show 0<1+u (.inr ()) 0 by linarith)).mpr
  have hb := mul_le_mul (h i) (h j) (abs_nonneg _) hδ
  nlinarith only [hb,mul_nonneg (sq_nonneg δ) hc]

/-- A normalized aggregate coordinate differs from 1 by at most the total
squared mass in the active coordinates. -/
theorem aggregate_coordinate_error (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0)
    (hu : uᵀ*u=1) : |u (.inr ()) 0-1|≤∑ i : I, (u (.inl i) 0)^2 := by
  have hs := congrFun (congrFun hu (0:Fin 1)) (0:Fin 1)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,
    Matrix.one_apply,if_pos rfl] at hs
  simp [← pow_two] at hs
  have hnon : 0≤∑ i : I, (u (.inl i) 0)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1 : u (.inr ()) 0≤1 := by nlinarith only [hs,hnon,hc]
  rw [abs_of_nonpos (by linarith : u (.inr ()) 0-1≤0)]
  nlinarith only [hs,mul_nonneg hc (sub_nonneg.mpr hc1)]

end
end UnifiedSpectralRigidityLean.V05
