import MultipartiteRigidityLean.Quotient

/-! Exact first- and second-order commutators in the block perturbation proof.
These are the algebraic steps, separate from the analytic error bounds. -/
namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

abbrev Ambient (r h : ℕ) := Matrix (Fin r ⊕ Fin h) (Fin r ⊕ Fin h) ℝ

def bracket {I : Type} [Fintype I] (X Y : Matrix I I ℝ) :=
  X*Y-Y*X

def unperturbed (r h : ℕ) : Ambient r h := Matrix.fromBlocks (leading r) 0 0 0

def coupling {r h : ℕ} (C : Matrix (Fin r) (Fin h) ℝ) : Ambient r h :=
  Matrix.fromBlocks 0 C Cᵀ 0

noncomputable def generator {r h : ℕ} (C : Matrix (Fin r) (Fin h) ℝ) : Ambient r h :=
  Matrix.fromBlocks 0 (-(leadingInv r*C)) (Cᵀ*leadingInv r) 0

theorem bracket_cancel {r h : ℕ} (hr : 2 ≤ r) (C : Matrix (Fin r) (Fin h) ℝ) :
    bracket (unperturbed r h) (generator C) = -coupling C := by
  have hi : Cᵀ * leadingInv r * leading r = Cᵀ := by
    rw [Matrix.mul_assoc,inv_mul_leading hr,Matrix.mul_one]
  unfold bracket unperturbed generator coupling
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_neg,← Matrix.mul_assoc,leading_mul_inv hr,hi,
    Matrix.one_mul,Matrix.mul_one]
  ext i j
  cases i <;> cases j <;> simp

theorem bracket_second {r h : ℕ} (C : Matrix (Fin r) (Fin h) ℝ) :
    bracket (coupling C) (generator C) =
      Matrix.fromBlocks
        (C*Cᵀ*leadingInv r + leadingInv r*C*Cᵀ)
        0 0 (-(2:ℝ) • (Cᵀ*leadingInv r*C)) := by
  unfold bracket coupling generator
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,Matrix.add_apply] <;> ring

end MultipartiteRigidityLean
