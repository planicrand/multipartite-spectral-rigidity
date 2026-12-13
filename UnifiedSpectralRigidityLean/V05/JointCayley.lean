import UnifiedSpectralRigidityLean.V05.JointCompression
import MultipartiteRigidityLean.MatrixPerturbation

/-! A rational rotation for the two-scale block elimination. Unlike an
exponential expansion, its residual depends only on the off-diagonal block
and the small generator, even when the leading block is unbounded. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix
noncomputable section

section Algebra
variable {R : Type} [Ring R] [Algebra ℝ R]

def commutator (X K : R) : R := X*K-K*X

def cayleyA (K : R) : R := 1+(1/2:ℝ) • K
def cayleyB (K : R) : R := 1-(1/2:ℝ) • K

def cayleyTarget (X₀ X₁ K : R) : R := X₀+(1/2:ℝ) • commutator X₁ K

def cayleyError (X₁ K : R) : R :=
  (1/4:ℝ) • commutator (commutator X₁ K) K - (1/4:ℝ) • (K*X₁*K) +
    (1/8:ℝ) • (K*commutator X₁ K*K)

theorem commutator_add (X Y K : R) :
    commutator (X+Y) K = commutator X K+commutator Y K := by
  unfold commutator
  simp only [add_mul,mul_add]
  abel

theorem commutator_smul (c : ℝ) (X K : R) :
    commutator (c • X) K = c • commutator X K := by
  simp [commutator,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]

theorem cayley_commute (K : R) : cayleyA K*cayleyB K = cayleyB K*cayleyA K := by
  unfold cayleyA cayleyB
  simp only [mul_sub,sub_mul,add_mul,mul_add,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
  module

theorem cayley_BXA (X K : R) :
    cayleyB K*X*cayleyA K = X+(1/2:ℝ) • commutator X K-(1/4:ℝ) • (K*X*K) := by
  unfold cayleyA cayleyB commutator
  simp only [sub_mul,mul_add,add_mul,mul_sub,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub,smul_smul]
  module

theorem cayley_AXB (X K : R) :
    cayleyA K*X*cayleyB K = X-(1/2:ℝ) • commutator X K-(1/4:ℝ) • (K*X*K) := by
  unfold cayleyA cayleyB commutator
  simp only [sub_mul,mul_add,add_mul,mul_sub,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub,smul_smul]
  module

/-- Exact cancellation identity. The large diagonal block X₀ disappears
from the residual. No Taylor approximation or boundedness assumption. -/
theorem cayley_residual_identity (X₀ X₁ K : R)
    (hcancel : commutator X₀ K = -X₁) :
    cayleyB K*(X₀+X₁)*cayleyA K - cayleyA K*cayleyTarget X₀ X₁ K*cayleyB K =
      cayleyError X₁ K := by
  rw [cayley_BXA,cayley_AXB]
  unfold cayleyTarget cayleyError
  simp only [commutator_add,commutator_smul,hcancel,smul_neg,smul_add,smul_smul,
    mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
  module

/-- Exact conjugation using explicit inverses. This form avoids depending
on a choice of a matrix inverse implementation. -/
theorem cayley_conjugation_identity (X₀ X₁ K AI BI : R)
    (hcancel : commutator X₀ K = -X₁)
    (hA : AI*cayleyA K = 1) (hB : cayleyB K*BI = 1) :
    (AI*cayleyB K)*(X₀+X₁)*(cayleyA K*BI)-cayleyTarget X₀ X₁ K =
      AI*cayleyError X₁ K*BI := by
  rw [← cayley_residual_identity X₀ X₁ K hcancel]
  calc
    _ = AI*(cayleyB K*(X₀+X₁)*cayleyA K)*BI -
        (AI*cayleyA K)*cayleyTarget X₀ X₁ K*(cayleyB K*BI) := by
      rw [hA,hB,one_mul,mul_one]
      noncomm_ring
    _ = _ := by noncomm_ring
/-- With an approximate commutator cancellation the only additional
residual is the commutator defect itself. This permits the second rotation
using only its leading scalar gap. -/
theorem cayley_residual_with_defect (X₀ X₁ K : R) :
    cayleyB K*(X₀+X₁)*cayleyA K - cayleyA K*cayleyTarget X₀ X₁ K*cayleyB K =
      (commutator X₀ K+X₁)+cayleyError X₁ K := by
  rw [cayley_BXA,cayley_AXB]
  unfold cayleyTarget cayleyError
  simp only [commutator_add,commutator_smul,smul_add,smul_smul,
    mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
  module
end Algebra

section Norm
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

theorem commutator_norm (X K : R) : ‖commutator X K‖ ≤ 2*‖X‖*‖K‖ := by
  calc
    _ ≤ ‖X*K‖+‖K*X‖ := norm_sub_le _ _
    _ ≤ ‖X‖*‖K‖+‖K‖*‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem cayley_error_norm (X K : R) (hk : ‖K‖ ≤ 1) :
    ‖cayleyError X K‖ ≤ (3/2:ℝ)*‖X‖*‖K‖^2 := by
  have hx := norm_nonneg X
  have hk0 := norm_nonneg K
  have h1 : ‖commutator (commutator X K) K‖ ≤ 4*‖X‖*‖K‖^2 := by
    calc
      _ ≤ 2*‖commutator X K‖*‖K‖ := commutator_norm _ _
      _ ≤ 2*(2*‖X‖*‖K‖)*‖K‖ := by gcongr <;> exact commutator_norm _ _
      _ = _ := by ring
  have h2 : ‖K*X*K‖ ≤ ‖X‖*‖K‖^2 := by
    calc
      _ ≤ ‖K*X‖*‖K‖ := norm_mul_le _ _
      _ ≤ (‖K‖*‖X‖)*‖K‖ := by gcongr <;> exact norm_mul_le _ _
      _ = _ := by ring
  have h3 : ‖K*commutator X K*K‖ ≤ 2*‖X‖*‖K‖^2 := by
    calc
      _ ≤ ‖K*commutator X K‖*‖K‖ := norm_mul_le _ _
      _ ≤ (‖K‖*‖commutator X K‖)*‖K‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ (‖K‖*(2*‖X‖*‖K‖))*‖K‖ := by gcongr <;> exact commutator_norm _ _
      _ = (2*‖X‖*‖K‖^2)*‖K‖ := by ring
      _ ≤ (2*‖X‖*‖K‖^2)*1 := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := mul_one _
  unfold cayleyError
  calc
    _ ≤ ‖(1/4:ℝ) • commutator (commutator X K) K-(1/4:ℝ) • (K*X*K)‖+
        ‖(1/8:ℝ) • (K*commutator X K*K)‖ := norm_add_le _ _
    _ ≤ ‖(1/4:ℝ) • commutator (commutator X K) K‖+
        ‖(1/4:ℝ) • (K*X*K)‖+‖(1/8:ℝ) • (K*commutator X K*K)‖ :=
      add_le_add_right (norm_sub_le _ _) _
    _ = (1/4:ℝ)*‖commutator (commutator X K) K‖+
        (1/4:ℝ)*‖K*X*K‖+(1/8:ℝ)*‖K*commutator X K*K‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
    _ ≤ _ := by linarith only [h1,h2,h3]

/-- Inverse bound derived directly from the inverse equation. -/
theorem cayley_inverseA_norm (K AI : R) (hk : ‖K‖ ≤ 1)
    (hA : cayleyA K*AI = 1) : ‖AI‖ ≤ 2*‖(1:R)‖ := by
  have he : AI = 1-(1/2:ℝ) • (K*AI) := by
    unfold cayleyA at hA
    rw [add_mul,one_mul,Algebra.smul_mul_assoc] at hA
    rw [← hA]
    abel
  have hh : ‖AI‖ ≤ ‖(1:R)‖+(1/2:ℝ)*‖K‖*‖AI‖ := by
    calc
      _ = ‖1-(1/2:ℝ) • (K*AI)‖ := congrArg norm he
      _ ≤ ‖(1:R)‖+‖(1/2:ℝ) • (K*AI)‖ := norm_sub_le _ _
      _ = ‖(1:R)‖+(1/2:ℝ)*‖K*AI‖ := by simp [norm_smul,Real.norm_eq_abs]
      _ ≤ ‖(1:R)‖+(1/2:ℝ)*(‖K‖*‖AI‖) := by gcongr <;> exact norm_mul_le _ _
      _ = _ := by ring
  nlinarith only [hh,mul_le_mul_of_nonneg_right hk (norm_nonneg AI)]

theorem cayley_inverseB_norm (K BI : R) (hk : ‖K‖ ≤ 1)
    (hB : cayleyB K*BI = 1) : ‖BI‖ ≤ 2*‖(1:R)‖ := by
  apply cayley_inverseA_norm (-K) BI (by simpa using hk)
  simpa [cayleyA,cayleyB,smul_neg,sub_eq_add_neg] using hB

/-- Uniform quantitative remainder: the RHS contains no norm of X₀. -/
theorem cayley_conjugation_bound (X₀ X₁ K AI BI : R)
    (hk : ‖K‖ ≤ 1) (hcancel : commutator X₀ K = -X₁)
    (hA : AI*cayleyA K = 1) (hA' : cayleyA K*AI = 1)
    (hB : cayleyB K*BI = 1) :
    ‖(AI*cayleyB K)*(X₀+X₁)*(cayleyA K*BI)-cayleyTarget X₀ X₁ K‖ ≤
      6*‖(1:R)‖^2*‖X₁‖*‖K‖^2 := by
  rw [cayley_conjugation_identity X₀ X₁ K AI BI hcancel hA hB]
  have hi := cayley_inverseA_norm K AI hk hA'
  have hj := cayley_inverseB_norm K BI hk hB
  have he := cayley_error_norm X₁ K hk
  calc
    _ ≤ ‖AI*cayleyError X₁ K‖*‖BI‖ := norm_mul_le _ _
    _ ≤ (‖AI‖*‖cayleyError X₁ K‖)*‖BI‖ := by gcongr <;> exact norm_mul_le _ _
    _ ≤ ((2*‖(1:R)‖)*((3/2:ℝ)*‖X₁‖*‖K‖^2))*(2*‖(1:R)‖) := by gcongr
    _ = _ := by ring
end Norm

/-- For real skew-symmetric K, the Cayley transform built from a two-sided
inverse of B is orthogonal. Aᵀ=B is the only transpose calculation. -/
theorem cayley_orthogonal {I : Type} [Fintype I] [DecidableEq I]
    (K BI : Matrix I I ℝ) (hk : Kᵀ = -K)
    (hB : cayleyB K*BI = 1) (hB' : BI*cayleyB K = 1) :
    (cayleyA K*BI)ᵀ*(cayleyA K*BI) = 1 := by
  have ht : (cayleyA K)ᵀ = cayleyB K := by
    simp [cayleyA,cayleyB,Matrix.transpose_add,Matrix.transpose_smul,hk,smul_neg,sub_eq_add_neg]
  have hbt : (cayleyB K)ᵀ = cayleyA K := by
    simp [cayleyA,cayleyB,Matrix.transpose_sub,Matrix.transpose_smul,hk,smul_neg]
  have hA : BIᵀ*cayleyA K = 1 := by
    simpa only [Matrix.transpose_mul,hbt,Matrix.transpose_one] using congrArg Matrix.transpose hB
  rw [Matrix.transpose_mul,ht]
  calc
    _ = BIᵀ*(cayleyB K*cayleyA K)*BI := by noncomm_ring
    _ = BIᵀ*(cayleyA K*cayleyB K)*BI := by rw [cayley_commute]
    _ = (BIᵀ*cayleyA K)*(cayleyB K*BI) := by noncomm_ring
    _ = 1 := by rw [hA,hB,Matrix.one_mul]

end
end UnifiedSpectralRigidityLean.V05
