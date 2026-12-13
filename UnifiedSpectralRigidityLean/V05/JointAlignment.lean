import UnifiedSpectralRigidityLean.V05.JointBlockElimination
import UnifiedSpectralRigidityLean.V05.JointZeroPadding

/-! Exact alignment of the compressed core's size vector. Two Householder
reflections avoid dividing by 1-c, which vanishes as the inactive aggregate
becomes dominant. All identities are exact; no bounded r/n is assumed. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Column (I : Type) := Matrix I (Fin 1) ℝ

def reflector (v : Column I) (a : ℝ) : Matrix I I ℝ :=
  1-a • (v*vᵀ)

theorem reflector_transpose (v : Column I) (a : ℝ) :
    (reflector v a)ᵀ = reflector v a := by
  simp [reflector,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_mul]

theorem reflector_square (v : Column I) (a b : ℝ)
    (hv : vᵀ*v=b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (hab : a*b=2) :
    reflector v a * reflector v a = 1 := by
  have h : (v*vᵀ)*(v*vᵀ)=b • (v*vᵀ) := by
    calc
      _ = v*(vᵀ*v)*vᵀ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hv,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  unfold reflector
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,h]
  have he : a*(a*b)=2*a := by rw [hab]; ring
  -- Both quadratic terms have the common rank-one matrix as their factor.
  have hcoef : a*(a*b)=a+a := by rw [he]; ring
  have hcoef' : a*a*b=a+a := by rw [mul_assoc, hcoef]
  simp only [hcoef,hcoef',add_smul]
  abel

theorem reflector_apply (v w : Column I) (a b : ℝ)
    (h : vᵀ*w=b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    reflector v a * w = w-(a*b) • v := by
  unfold reflector
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,h,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]

def alignCore (e u : Column I) (c : ℝ) : Matrix I I ℝ :=
  reflector (e+u) (1+c)⁻¹ * reflector e 2

private theorem reverse_inner (e u : Column I) (c : ℝ)
    (heu : eᵀ*u=c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    uᵀ*e=c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
    Matrix.transpose_one] using congrArg Matrix.transpose heu

private theorem sum_inner (e u : Column I) (c : ℝ)
    (hee : eᵀ*e=1) (huu : uᵀ*u=1)
    (heu : eᵀ*u=c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    (e+u)ᵀ*(e+u)=(2*(1+c)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hue := reverse_inner e u c heu
  rw [Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hee,huu,heu,hue]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] <;> ring

theorem alignCore_orthogonal (e u : Column I) (c : ℝ)
    (hee : eᵀ*e=1) (huu : uᵀ*u=1)
    (heu : eᵀ*u=c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (hc : 1+c≠0) :
    (alignCore e u c)ᵀ*alignCore e u c=1 := by
  have he := reflector_square e 2 1 (by simpa using hee) (by norm_num)
  have hu := reflector_square (e+u) (1+c)⁻¹ (2*(1+c)) (sum_inner e u c hee huu heu)
    (by field_simp [hc])
  unfold alignCore
  rw [Matrix.transpose_mul,reflector_transpose,reflector_transpose]
  calc
    _ = reflector e 2 * (reflector (e+u) (1+c)⁻¹ * reflector (e+u) (1+c)⁻¹) * reflector e 2 := by noncomm_ring
    _ = 1 := by rw [hu,Matrix.mul_one,he]

theorem alignCore_apply (e u : Column I) (c : ℝ)
    (hee : eᵀ*e=1) (heu : eᵀ*u=c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (hc : 1+c≠0) :
    alignCore e u c * e=u := by
  have he : reflector e 2 * e = -e := by
    rw [reflector_apply e e 2 1 (by simpa using hee)]
    norm_num <;> module
  have hue := reverse_inner e u c heu
  have hwe : (e+u)ᵀ*e=(1+c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.transpose_add,Matrix.add_mul,hee,hue,add_smul,one_smul]
  unfold alignCore
  rw [Matrix.mul_assoc,he,Matrix.mul_neg,reflector_apply _ _ _ _ hwe,inv_mul_cancel₀ hc,one_smul]
  abel

/-- A form which is continuous at u=e, c=1. -/
theorem alignCore_explicit (e u : Column I) (c : ℝ)
    (hee : eᵀ*e=1) (heu : eᵀ*u=c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (hc : 1+c≠0) :
    alignCore e u c = 1 + (2:ℝ) • (u*eᵀ) - (1+c)⁻¹ • ((e+u)*(e+u)ᵀ) := by
  have hue := reverse_inner e u c heu
  have hwe : (e+u)ᵀ*e=(1+c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.transpose_add,Matrix.add_mul,hee,hue,add_smul,one_smul]
  have hh : ((e+u)*(e+u)ᵀ)*(e*eᵀ)=(1+c) • ((e+u)*eᵀ) := by
    calc
      _ = (e+u)*((e+u)ᵀ*e)*eᵀ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hwe,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  let W := (e+u)*(e+u)ᵀ
  let E := e*eᵀ
  change (1-(1+c)⁻¹ • W)*(1-(2:ℝ) • E) = _
  have hWE : W*E=(1+c) • ((e+u)*eᵀ) := hh
  have he : (1-(1+c)⁻¹ • W)*(1-(2:ℝ) • E) =
      1-(2:ℝ) • E-(1+c)⁻¹ • W+((1+c)⁻¹*2) • (W*E) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    module
  rw [he,hWE,smul_smul]
  have hscalar : (1+c)⁻¹*2*(1+c)=2 := by field_simp [hc]
  rw [hscalar]
  dsimp [E,W]
  rw [Matrix.add_mul e u eᵀ,smul_add (2 : ℝ) (e*eᵀ) (u*eᵀ)]
  abel

end
end UnifiedSpectralRigidityLean.V05
