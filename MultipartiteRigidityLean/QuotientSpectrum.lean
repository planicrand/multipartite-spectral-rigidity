import MultipartiteRigidityLean.ScaledQuotientJet
import MultipartiteRigidityLean.MatrixEigenlistBridge

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix
set_option maxHeartbeats 1000000

theorem real_isHermitian_iff_transpose {I : Type} (A : Matrix I I ℝ) :
    A.IsHermitian ↔ Aᵀ = A := by
  have h : A.conjTranspose = Aᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  change (A.conjTranspose = A) ↔ _
  rw [h]

theorem leading_transpose (r : ℕ) : (leading r)ᵀ = leading r := by
  ext i j
  simp [leading, allOnes, Matrix.one_apply, eq_comm]

theorem leadingInv_transpose (r : ℕ) : (leadingInv r)ᵀ = leadingInv r := by
  ext i j
  simp [leadingInv, allOnes, Matrix.one_apply, eq_comm]

theorem exactQuotient_hermitian {r : ℕ} (T : Template r) (n : ℕ) :
    (exactQuotient T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  have h (i j : Classes T) : quotientAdj T j i = quotientAdj T i j := by
    cases i <;> cases j <;> simp [quotientAdj, eq_comm, T.exceptional_simple.1]
  have hs : (matrix (quotientAdj T))ᵀ = matrix (quotientAdj T) := by
    ext i j
    simp [matrix, h i j]
  simp [exactQuotient, Matrix.transpose_mul, hs, Matrix.mul_assoc]

theorem largeCorrection_transpose {r : ℕ} (T : Template r) :
    (largeCorrection T)ᵀ = largeCorrection T := by
  simp [largeCorrection, offsetDiagonal, Matrix.transpose_mul,
    leading_transpose, leadingInv_transpose, Matrix.mul_assoc] <;> abel

theorem smallBlock_transpose {r : ℕ} (T : Template r) :
    (smallBlock T)ᵀ = smallBlock T := by
  have h : (matrix T.exceptional)ᵀ = matrix T.exceptional := by
    ext i j
    simp [matrix, T.exceptional_simple.1 j i]
  simp [smallBlock, h, Matrix.transpose_mul, leadingInv_transpose, Matrix.mul_assoc]

theorem transpose_matrix_exp_of_skew {I : Type} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : Kᵀ = -K) (t : ℝ) :
    (NormedSpace.exp ℝ (t • (-K)))ᵀ = NormedSpace.exp ℝ (t • K) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg, hK, neg_neg]

theorem transpose_conj_of_transpose {I : Type} [Fintype I] [DecidableEq I]
    (U A : Matrix I I ℝ) (hA : Aᵀ = A) :
    (U * A * Uᵀ)ᵀ = U * A * Uᵀ := by
  simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]

theorem rotatedExactQuotient_hermitian {r : ℕ} (T : Template r) (n : ℕ) :
    (rotatedExactQuotient T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  unfold rotatedExactQuotient
  rw [← transpose_matrix_exp_of_skew _ (generator_skew _) (templateParam n)]
  exact transpose_conj_of_transpose _ _ ((real_isHermitian_iff_transpose _).1
    (exactQuotient_hermitian T n))

theorem orderedMatrixEigenvalues_rotatedExactQuotient {r : ℕ} (T : Template r) (n : ℕ) :
    orderedMatrixEigenvalues (rotatedExactQuotient_hermitian T n) =
    orderedMatrixEigenvalues (exactQuotient_hermitian T n) := by
  let K := generator (incidenceReal T)
  let U := NormedSpace.exp ℝ (templateParam n • (-K))
  have hK : Kᵀ = -K := generator_skew _
  have hU : U * Uᵀ = 1 :=
    matrix_exp_orthogonal (-K) (by rw [Matrix.transpose_neg,hK]) _
  have h : rotatedExactQuotient T n = U * exactQuotient T n * Uᵀ := by
    unfold rotatedExactQuotient U K
    rw [transpose_matrix_exp_of_skew _ (generator_skew _)]
  exact orderedMatrixEigenvalues_eq_of_charpoly (rotatedExactQuotient_hermitian T n)
    (exactQuotient_hermitian T n) (by rw [h, charpoly_conjugate_finite _ _ _ hU])

theorem twoBlocks_hermitian {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  simp [Matrix.fromBlocks_transpose, hA,hB]

noncomputable abbrev largeModel {r : ℕ} (T : Template r) (n : ℕ) : Square r :=
  (n:ℝ) • leading r + largeCorrection T

theorem largeModel_transpose {r : ℕ} (T : Template r) (n : ℕ) :
    (largeModel T n)ᵀ = largeModel T n := by
  simp [largeModel, leading_transpose, largeCorrection_transpose]

theorem blockModel_hermitian {r : ℕ} (T : Template r) (n : ℕ) :
    (Matrix.fromBlocks (largeModel T n) 0 0 (smallBlock T)).IsHermitian :=
  twoBlocks_hermitian (largeModel_transpose T n) (smallBlock_transpose T)

/-- The actual n-dependent quotient and its first block model have asymptotically
equal ordered eigenvalues, including those whose magnitudes diverge. -/
theorem quotient_ordered_spectrum_first_model {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (k : ℕ) (hk : k < Fintype.card (Classes T)) :
    Tendsto (fun n : ℕ => (orderedMatrixEigenvalues (exactQuotient_hermitian T n))[k]! -
      (orderedMatrixEigenvalues (blockModel_hermitian T n))[k]!) atTop (𝓝 0) := by
  have h := rotatedExactQuotient_block_error hr T
  have he (i j : Classes T) : Tendsto (fun n : ℕ => rotatedExactQuotient T n i j -
      Matrix.fromBlocks (largeModel T n) 0 0 (smallBlock T) i j) atTop (𝓝 0) := by
    simpa only [Matrix.sub_apply, Matrix.zero_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j)
  simpa only [orderedMatrixEigenvalues_rotatedExactQuotient] using
    tendsto_orderedMatrixEigenvalue_sub atTop
      (fun n => Matrix.fromBlocks (largeModel T n) 0 0 (smallBlock T))
      (rotatedExactQuotient T) (blockModel_hermitian T) (rotatedExactQuotient_hermitian T)
      he k hk

end MultipartiteRigidityLean
