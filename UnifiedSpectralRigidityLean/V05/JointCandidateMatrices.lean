import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace UnifiedSpectralRigidityLean.V05
open Matrix Polynomial
open scoped Matrix
noncomputable section

def candidatePolynomial_H (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^3 + C ((-1) * (r^1 * n^1) + (2) * (r^0 * n^1)) * X^2 + C ((-1) * (r^1 * n^2) + (1) * (r^1 * n^1) + (1) * (r^0 * n^2) + (-2) * (r^0 * n^1) + (1) * (r^0 * n^0)) * X^1 + C ((1) * (r^1 * n^2) + (-1) * (r^1 * n^1) + (-2) * (r^0 * n^2) + (2) * (r^0 * n^1)) * X^0

def candidatePolynomial_A (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^2 + C ((1) * (r^0 * n^1) + (-1) * (r^0 * n^0)) * X^1 + C ((-1) * (r^0 * n^1) + (1) * (r^0 * n^0)) * X^0

def candidatePolynomial_B (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^3 + C ((-1) * (r^1 * n^1) + (2) * (r^0 * n^1) + (1) * (r^0 * n^0)) * X^2 + C ((-1) * (r^1 * n^2) + (-1) * (r^1 * n^1) + (1) * (r^0 * n^2) + (2) * (r^0 * n^1) + (1) * (r^0 * n^0)) * X^1 + C ((-1) * (r^1 * n^2) + (1) * (r^1 * n^1) + (1) * (r^0 * n^2) + (-1) * (r^0 * n^1)) * X^0

def candidatePolynomial_Plus (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^3 + C ((-1) * (r^1 * n^1) + (2) * (r^0 * n^1) + (-1) * (r^0 * n^0)) * X^2 + C ((-1) * (r^1 * n^2) + (1) * (r^1 * n^1) + (1) * (r^0 * n^2) + (-2) * (r^0 * n^1)) * X^1 + C ((1) * (r^1 * n^2) + (-2) * (r^1 * n^1) + (-1) * (r^0 * n^2) + (2) * (r^0 * n^1)) * X^0

def candidatePolynomial_I (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^3 + C ((-1) * (r^1 * n^1) + (3) * (r^0 * n^1)) * X^2 + C ((-2) * (r^1 * n^2) + (3) * (r^0 * n^2) + (1) * (r^0 * n^0)) * X^1 + C ((-1) * (r^1 * n^3) + (1) * (r^1 * n^1) + (1) * (r^0 * n^3) + (-1) * (r^0 * n^1)) * X^0

def candidatePolynomial_Z (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^2 + C ((-1) * (r^1 * n^1) + (2) * (r^0 * n^1)) * X^1 + C ((-1) * (r^1 * n^2) + (1) * (r^1 * n^1) + (1) * (r^0 * n^2) + (-1) * (r^0 * n^1)) * X^0

def candidatePolynomial_U (r n : ℝ) : Polynomial ℝ := C ((1) * (r^0 * n^0)) * X^3 + C ((-1) * (r^1 * n^1) + (2) * (r^0 * n^1)) * X^2 + C ((-1) * (r^1 * n^2) + (1) * (r^0 * n^2) + (-1) * (r^0 * n^1) + (1) * (r^0 * n^0)) * X^1 + C ((-1) * (r^1 * n^2) + (1) * (r^1 * n^1)) * X^0

def candidateMatrix_H (r n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), (1) * (r^0 * n^0);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), 0;
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), 0, 0]
theorem candidateMatrix_charpoly_H (r n : ℝ) :
    (candidateMatrix_H r n).charpoly = candidatePolynomial_H r n := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_H,candidatePolynomial_H,map_add,map_mul,map_ofNat] <;> ring

def candidateMatrix_I (r n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (1) * (r^0 * n^1) + (1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), 0, (1) * (r^1 * n^1) + (-2) * (r^0 * n^1);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^0 * n^1) + (1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-3) * (r^0 * n^1)]
theorem candidateMatrix_charpoly_I (r n : ℝ) :
    (candidateMatrix_I r n).charpoly = candidatePolynomial_I r n := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_I,candidatePolynomial_I,map_add,map_mul,map_ofNat] <;> ring

def candidateMatrix_Z (r n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), 0;
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), 0;
    0, 0, 0]
theorem candidateMatrix_charpoly_Z (r n : ℝ) :
    (candidateMatrix_Z r n).charpoly = X * candidatePolynomial_Z r n := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_Z,candidatePolynomial_Z,map_add,map_mul,map_ofNat] <;> ring

def candidateMatrix_U (r n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), (1) * (r^0 * n^0);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), (1) * (r^0 * n^0);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), 0]
theorem candidateMatrix_charpoly_U (r n : ℝ) :
    (candidateMatrix_U r n).charpoly = candidatePolynomial_U r n := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_U,candidatePolynomial_U,map_add,map_mul,map_ofNat] <;> ring

/- Unroll only two rows of the Laplace expansion. Keeping the minors in
   factored form lets the simplifier first eliminate all the zero entries. -/
private def detBlock3 {R : Type*} [CommRing R]
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) : R :=
  b00*b11*b22-b00*b12*b21-b01*b10*b22+b01*b12*b20+b02*b10*b21-b02*b11*b20

private theorem detBlock3_eq {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.det = detBlock3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) := by
  exact Matrix.det_fin_three A

private def detBlock4 {R : Type*} [CommRing R]
    (b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : R) : R :=
  (-1)^0*b00*detBlock3 b11 b12 b13 b21 b22 b23 b31 b32 b33 +
  (-1)^1*b01*detBlock3 b10 b12 b13 b20 b22 b23 b30 b32 b33 +
  (-1)^2*b02*detBlock3 b10 b11 b13 b20 b21 b23 b30 b31 b33 +
  (-1)^3*b03*detBlock3 b10 b11 b12 b20 b21 b22 b30 b31 b32

private theorem detBlock4_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = detBlock4 (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [detBlock3_eq, Matrix.submatrix_apply] <;> rfl

private def detBlock5 {R : Type*} [CommRing R]
    (b00 b01 b02 b03 b04 b10 b11 b12 b13 b14 b20 b21 b22 b23 b24 b30 b31 b32 b33 b34 b40 b41 b42 b43 b44 : R) : R :=
  (-1)^0*b00*detBlock4 b11 b12 b13 b14 b21 b22 b23 b24 b31 b32 b33 b34 b41 b42 b43 b44 +
  (-1)^1*b01*detBlock4 b10 b12 b13 b14 b20 b22 b23 b24 b30 b32 b33 b34 b40 b42 b43 b44 +
  (-1)^2*b02*detBlock4 b10 b11 b13 b14 b20 b21 b23 b24 b30 b31 b33 b34 b40 b41 b43 b44 +
  (-1)^3*b03*detBlock4 b10 b11 b12 b14 b20 b21 b22 b24 b30 b31 b32 b34 b40 b41 b42 b44 +
  (-1)^4*b04*detBlock4 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 b40 b41 b42 b43

private theorem detBlock5_eq {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = detBlock5 (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [detBlock4_eq, Matrix.submatrix_apply] <;> rfl

def candidateMatrix_Minus (r n : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), 0, (1) * (r^0 * n^0);
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), 0, (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), (1) * (r^0 * n^0), 0;
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-3) * (r^0 * n^1), (1) * (r^0 * n^0), (1) * (r^0 * n^0);
    0, (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), 0, 0;
    (1) * (r^0 * n^1) + (-1) * (r^0 * n^0), 0, (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), 0, 0]
set_option maxHeartbeats 1600000 in
theorem candidateMatrix_charpoly_Minus (r n : ℝ) :
    (candidateMatrix_Minus r n).charpoly = candidatePolynomial_A r n * candidatePolynomial_B r n := by
  rw [Matrix.charpoly, detBlock5_eq]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_Minus,candidatePolynomial_A,candidatePolynomial_B,map_add,map_mul,map_ofNat]
  simp [detBlock5,detBlock4,detBlock3] <;> ring

def candidateMatrix_Plus (r n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), 0, 0;
    (1) * (r^0 * n^1) + (-2) * (r^0 * n^0), (1) * (r^1 * n^1) + (-2) * (r^0 * n^1), (1) * (r^0 * n^0), (1) * (r^0 * n^0);
    0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), 0, (1) * (r^0 * n^0);
    0, (1) * (r^1 * n^1) + (-1) * (r^0 * n^1), (1) * (r^0 * n^0), 0]
set_option maxHeartbeats 1600000 in
theorem candidateMatrix_charpoly_Plus (r n : ℝ) :
    (candidateMatrix_Plus r n).charpoly = (X+1) * candidatePolynomial_Plus r n := by
  rw [Matrix.charpoly, detBlock4_eq]
  simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,candidateMatrix_Plus,candidatePolynomial_Plus,map_add,map_mul,map_ofNat]
  simp [detBlock4,detBlock3] <;> ring

end
end UnifiedSpectralRigidityLean.V05
