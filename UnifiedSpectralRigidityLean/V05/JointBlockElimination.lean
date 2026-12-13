import UnifiedSpectralRigidityLean.V05.JointCayley

/-! Explicit algebra for the two eliminations. The first solves its
Sylvester equation exactly; the second uses a scalar gap with a controlled
defect. The correction blocks below are the matrices needed in §9. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def diagonalBlocks (P : Matrix I I ℝ) (W : Matrix J J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks P 0 0 W

def offDiagonalBlocks (C : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks 0 C Cᵀ 0

def sylvesterGenerator (B : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks 0 (-B) Bᵀ 0

theorem sylvesterGenerator_skew (B : Matrix I J ℝ) : (sylvesterGenerator B)ᵀ = -sylvesterGenerator B := by
  simp [sylvesterGenerator,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg]

private theorem fromBlocks_sub_real (A A' : Matrix I I ℝ) (B B' : Matrix I J ℝ)
    (C C' : Matrix J I ℝ) (D D' : Matrix J J ℝ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  simp only [sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]

theorem sylvester_commutator (P : Matrix I I ℝ) (W : Matrix J J ℝ)
    (B : Matrix I J ℝ) (hP : Pᵀ = P) (hW : Wᵀ = W) :
    commutator (diagonalBlocks P W) (sylvesterGenerator B) =
      -offDiagonalBlocks (P*B-B*W) := by
  have ht : (P*B-B*W)ᵀ = Bᵀ*P-W*Bᵀ := by simp [Matrix.transpose_sub,Matrix.transpose_mul,hP,hW]
  simp only [commutator,diagonalBlocks,sylvesterGenerator,offDiagonalBlocks,
    Matrix.fromBlocks_multiply,fromBlocks_sub_real,Matrix.fromBlocks_neg,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_neg,Matrix.neg_mul,zero_add,add_zero,sub_zero,
    neg_zero,sub_neg_eq_add,ht]
  congr 1 <;> abel

theorem sylvester_correction (C B : Matrix I J ℝ) :
    commutator (offDiagonalBlocks C) (sylvesterGenerator B) =
      diagonalBlocks (C*Bᵀ+B*Cᵀ) (-(Cᵀ*B+Bᵀ*C)) := by
  simp only [commutator,offDiagonalBlocks,sylvesterGenerator,diagonalBlocks,
    Matrix.fromBlocks_multiply,fromBlocks_sub_real,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_neg,Matrix.neg_mul,zero_add,add_zero,sub_neg_eq_add,sub_zero,sub_self]
  congr 1 <;> abel

theorem sylvester_target (P : Matrix I I ℝ) (W : Matrix J J ℝ) (C B : Matrix I J ℝ) :
    cayleyTarget (diagonalBlocks P W) (offDiagonalBlocks C) (sylvesterGenerator B) =
      diagonalBlocks (P+(1/2:ℝ) • (C*Bᵀ+B*Cᵀ))
        (W-(1/2:ℝ) • (Cᵀ*B+Bᵀ*C)) := by
  rw [cayleyTarget,sylvester_correction]
  ext i j
  cases i <;> cases j <;> simp [diagonalBlocks,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul] <;> ring

/-- Top scalar block: the right inverse solves the Sylvester equation
without an expansion in n/r. -/
theorem solve_top_sylvester (L : ℝ) (W AI : Matrix J J ℝ) (C : Matrix I J ℝ)
    (hAI : AI*(L • (1 : Matrix J J ℝ)-W)=1) :
    (L • (1 : Matrix I I ℝ))*(C*AI)-(C*AI)*W=C := by
  calc
    _ = (C*AI)*(L • (1 : Matrix J J ℝ)-W) := by
      simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub]
    _ = _ := by rw [Matrix.mul_assoc,hAI,Matrix.mul_one]

/-- Second scalar gap: only the bounded diagonal corrections contribute
to the commutator defect. -/
theorem scalar_gap_defect (p q : ℝ) (D : Matrix I I ℝ) (H : Matrix J J ℝ)
    (C : Matrix I J ℝ) (hpq : p ≠ q) :
    (p • (1 : Matrix I I ℝ)+D)*((p-q)⁻¹ • C)-
      ((p-q)⁻¹ • C)*(q • (1 : Matrix J J ℝ)+H)-C =
      (p-q)⁻¹ • (D*C-C*H) := by
  have hh : p*(p-q)⁻¹ - (p-q)⁻¹*q = 1 := by
    field_simp [sub_ne_zero.mpr hpq] <;> ring
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,smul_sub]
  have he : (p*(p-q)⁻¹) • C - ((p-q)⁻¹*q) • C = C := by
    rw [← sub_smul,hh,one_smul]
  calc
    _ = ((p*(p-q)⁻¹) • C - ((p-q)⁻¹*q) • C)-C+
        ((p-q)⁻¹ • (D*C)-(p-q)⁻¹ • (C*H)) := by module
    _ = _ := by rw [he,sub_self,zero_add]

end
end UnifiedSpectralRigidityLean.V05
