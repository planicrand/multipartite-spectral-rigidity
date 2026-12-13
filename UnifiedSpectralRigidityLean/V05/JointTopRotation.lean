import UnifiedSpectralRigidityLean.V05.JointCayleyInverse

/-! The first elimination need not invert the full negative/exception block.
Its generator only couples the top coordinate to the exceptions. Hence
its Sylvester defect never contains the large negative scalar block. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def rightRow (b : Matrix I K ℝ) : Matrix I (J ⊕ K) ℝ :=
  fun i j => Sum.elim (fun _ => 0) (b i) j

def joinRow (a : Matrix I J ℝ) (b : Matrix I K ℝ) : Matrix I (J ⊕ K) ℝ :=
  fun i j => Sum.elim (a i) (b i) j

theorem rightRow_mul_blocks (b : Matrix I K ℝ) (P : Matrix J J ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) :
    rightRow (J:=J) b * Matrix.fromBlocks P R Rᵀ H = joinRow (b*Rᵀ) (b*H) := by
  ext i j
  cases j <;> simp [rightRow,joinRow,Matrix.mul_apply,Fintype.sum_sum_type]

theorem rightRow_gram (b : Matrix I K ℝ) :
    rightRow (J:=J) b * (rightRow (J:=J) b)ᵀ=b*bᵀ := by
  ext i j
  simp [rightRow,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]

theorem rightRow_transpose_gram (b : Matrix I K ℝ) :
    (rightRow (J:=J) b)ᵀ * rightRow (J:=J) b =
      Matrix.fromBlocks (0 : Matrix J J ℝ) 0 0 (bᵀ*b) := by
  ext i j
  cases i <;> cases j <;> simp [rightRow,Matrix.mul_apply,Matrix.transpose_apply]

/-- The defect of using b/L rather than a full resolvent. In particular P
may diverge arbitrarily fast and does not enter the result. -/
theorem top_sparse_sylvester_defect (L : ℝ) (hL : L≠0)
    (b : Matrix I K ℝ) (P : Matrix J J ℝ) (R : Matrix J K ℝ) (H : Matrix K K ℝ) :
    (L • (1 : Matrix I I ℝ))*(L⁻¹ • rightRow (J:=J) b)-
      (L⁻¹ • rightRow (J:=J) b)*Matrix.fromBlocks P R Rᵀ H-rightRow (J:=J) b =
      -(L⁻¹ • joinRow (b*Rᵀ) (b*H)) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hL,one_smul,
    Matrix.smul_mul,rightRow_mul_blocks]
  abel

/-- The corresponding two diagonal corrections, also independent of P. -/
theorem top_sparse_correction (L : ℝ) (b : Matrix I K ℝ)
    (P : Matrix J J ℝ) (R : Matrix J K ℝ) (H : Matrix K K ℝ) :
    cayleyTarget (diagonalBlocks (L • (1 : Matrix I I ℝ)) (Matrix.fromBlocks P R Rᵀ H))
      (offDiagonalBlocks (rightRow (J:=J) b))
      (sylvesterGenerator (L⁻¹ • rightRow (J:=J) b)) =
      diagonalBlocks (L • (1 : Matrix I I ℝ)+L⁻¹ • (b*bᵀ))
        (Matrix.fromBlocks P R Rᵀ (H-L⁻¹ • (bᵀ*b))) := by
  rw [sylvester_target,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,rightRow_gram,rightRow_transpose_gram]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [diagonalBlocks,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
  · simp [diagonalBlocks]
  · simp [diagonalBlocks]
  · cases i <;> cases j <;>
      simp [diagonalBlocks,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

end
end UnifiedSpectralRigidityLean.V05
