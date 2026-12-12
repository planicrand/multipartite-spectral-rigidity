import Mathlib

namespace MultipartiteRigidityLean
open Polynomial Matrix
open scoped Matrix BigOperators

/-- Polynomial form of Sylvester's determinant identity, without dividing
by the spectral parameter. -/
theorem rectangular_det_shift {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (P : Matrix I J (Polynomial ℝ)) (Q : Matrix J I (Polynomial ℝ))
    (z : Polynomial ℝ) (hz : z ≠ 0) (hk : Fintype.card J ≤ Fintype.card I) :
    (Matrix.scalar I z - P*Q).det =
      z^(Fintype.card I-Fintype.card J) * (Matrix.scalar J z-Q*P).det := by
  classical
  let D : Matrix I I (Polynomial ℝ) := Matrix.scalar _ z
  let E : Matrix J J (Polynomial ℝ) := Matrix.scalar _ z
  have hDQ : Q * D = E * Q := by
    ext i j
    simp [D,E,Matrix.mul_apply,Matrix.scalar,Matrix.diagonal_apply,Finset.sum_ite_eq,
      Finset.sum_ite_eq',mul_comm]
  have hdetD : D.det = z^Fintype.card I := by simp [D, Matrix.scalar, Matrix.det_diagonal]
  have hdetE : E.det = z^Fintype.card J := by simp [E, Matrix.scalar, Matrix.det_diagonal]
  have hscale : Matrix.fromBlocks (1 : Matrix I I (Polynomial ℝ)) 0 0 E *
      Matrix.fromBlocks D P Q (1 : Matrix J J (Polynomial ℝ)) =
      Matrix.fromBlocks D P (E*Q) E := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hclear : Matrix.fromBlocks (1 : Matrix I I (Polynomial ℝ)) 0 (-Q) 1 *
      Matrix.fromBlocks D P (E*Q) E = Matrix.fromBlocks D P 0 (E-Q*P) := by
    rw [Matrix.fromBlocks_multiply]; simp [hDQ,sub_eq_add_neg,add_comm]
  have h := congrArg Matrix.det hscale
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,
    Matrix.det_fromBlocks_one₂₂,hdetE] at h
  have h' := congrArg Matrix.det hclear
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,
    one_mul,one_mul,Matrix.det_fromBlocks_zero₂₁,hdetD] at h'
  have hprod : z^Fintype.card J * (D-P*Q).det =
      z^Fintype.card I * (E-Q*P).det := h.trans h'
  have hpow : z^Fintype.card I = z^Fintype.card J * z^(Fintype.card I-Fintype.card J) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow,mul_assoc] at hprod
  exact mul_left_cancel₀ (pow_ne_zero _ hz) hprod

theorem rectangular_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (U : Matrix I J ℝ) (V : Matrix J I ℝ) (hk : Fintype.card J ≤ Fintype.card I) :
    (U*V).charpoly = X^(Fintype.card I-Fintype.card J) * (V*U).charpoly := by
  classical
  let P : Matrix I J (Polynomial ℝ) := U.map Polynomial.C
  let Q : Matrix J I (Polynomial ℝ) := V.map Polynomial.C
  have hL : (U*V).charmatrix = Matrix.scalar I X-P*Q := by
    simp [Matrix.charmatrix,P,Q,RingHom.mapMatrix_apply,Matrix.map_mul]
  have hR : (V*U).charmatrix = Matrix.scalar J X-Q*P := by
    simp [Matrix.charmatrix,P,Q,RingHom.mapMatrix_apply,Matrix.map_mul]
  simpa only [Matrix.charpoly,hL,hR] using rectangular_det_shift P Q X X_ne_zero hk

end MultipartiteRigidityLean
