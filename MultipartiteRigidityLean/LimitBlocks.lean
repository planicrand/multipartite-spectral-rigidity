import MultipartiteRigidityLean.SecondRotation
import MultipartiteRigidityLean.TraceIdentity

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem leadingInv_eq_projection {r : ℕ} (hr : 2 ≤ r) :
    leadingInv r = -1 + ((r:ℝ)/((r:ℝ)-1)) • constantProjection r := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [leadingInv, constantProjection_eq, smul_smul]
  congr 2
  have h : (r:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith)
  field_simp <;> ring

theorem centered_largeCorrection {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    centering r * largeCorrection T * centering r = centeredBlock T := by
  have hr' : 0 < r := by omega
  obtain ⟨_,hUP,hPU⟩ := projection_products hr'
  have hPB : centering r * leading r = -centering r := by
    simp [leading_eq_projection hr', Matrix.mul_sub, Matrix.mul_smul,hPU]
  have hBP : leading r * centering r = -centering r := by
    simp [leading_eq_projection hr', Matrix.sub_mul, Matrix.smul_mul,hUP]
  have hPI : centering r * leadingInv r = -centering r := by
    simp [leadingInv_eq_projection hr,Matrix.mul_add,Matrix.mul_smul,hPU]
  have hIP : leadingInv r * centering r = -centering r := by
    simp [leadingInv_eq_projection hr,Matrix.add_mul,Matrix.smul_mul,hUP]
  let P := centering r
  let D := offsetDiagonal T
  let G := incidenceReal T * (incidenceReal T)ᵀ
  unfold largeCorrection
  rw [Matrix.mul_assoc (leadingInv r)]
  change P * ((1/2:ℝ) • (D * leading r + leading r * D) +
    (1/2:ℝ) • (G * leadingInv r + leadingInv r * G)) * P = -(P * (D+G)*P)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc P (D*leading r) P, Matrix.mul_assoc D (leading r) P, hBP,
    ← Matrix.mul_assoc P (leading r) D, hPB,
    Matrix.mul_assoc P (G*leadingInv r) P, Matrix.mul_assoc G (leadingInv r) P, hIP,
    ← Matrix.mul_assoc P (leadingInv r) G, hPI]
  simp only [Matrix.mul_neg, Matrix.neg_mul, smul_add, ← Matrix.mul_assoc]
  module

theorem ones_sandwich {r : ℕ} (A : Square r) :
    allOnes r * A * allOnes r = (A * allOnes r).trace • allOnes r := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    allOnes,smul_eq_mul,one_mul,mul_one]
  exact Finset.sum_comm

theorem projected_sandwich {r : ℕ} (A : Square r) :
    constantProjection r * A * constantProjection r =
      (A * constantProjection r).trace • constantProjection r := by
  rw [constantProjection_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, ones_sandwich, smul_smul]
  congr 1
  simp only [smul_eq_mul]
  ring

theorem constant_largeCorrection {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    constantProjection r * largeCorrection T * constantProjection r =
      topShift T • constantProjection r := by
  have hr' : 0 < r := by omega
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r:ℝ) ≠ 0 := by linarith
  have hr1 : (r:ℝ)-1 ≠ 0 := by linarith
  let U := constantProjection r
  let D := offsetDiagonal T
  let G := incidenceReal T * (incidenceReal T)ᵀ
  have hU : constantProjection r * constantProjection r = constantProjection r := (projection_products hr').1
  have hBU : leading r * U = ((r:ℝ)-1) • U := by
    simp only [leading_eq_projection hr',Matrix.sub_mul,Matrix.smul_mul,hU,Matrix.one_mul,sub_smul,one_smul,U]
  have hUB : U * leading r = ((r:ℝ)-1) • U := by
    simp only [leading_eq_projection hr',Matrix.mul_sub,Matrix.mul_smul,hU,Matrix.mul_one,sub_smul,one_smul,U]
  have hcoef : -(1:ℝ)+(r:ℝ)/((r:ℝ)-1) = 1/((r:ℝ)-1) := by field_simp
  have hIU : leadingInv r * U = (1/((r:ℝ)-1)) • U := by
    simp only [leadingInv_eq_projection hr,Matrix.add_mul,Matrix.smul_mul, Matrix.neg_mul,
      Matrix.one_mul,hU, ← neg_one_smul ℝ U, ← add_smul,hcoef,U]
  have hUI : U * leadingInv r = (1/((r:ℝ)-1)) • U := by
    simp only [leadingInv_eq_projection hr,Matrix.mul_add,Matrix.mul_smul, Matrix.mul_neg,
      Matrix.mul_one,hU, ← neg_one_smul ℝ U, ← add_smul,hcoef,U]
  unfold largeCorrection
  rw [Matrix.mul_assoc (leadingInv r)]
  change U * ((1/2:ℝ) • (D * leading r + leading r * D) +
    (1/2:ℝ) • (G * leadingInv r + leadingInv r * G)) * U = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc U (D*leading r) U, Matrix.mul_assoc D (leading r) U, hBU,
    ← Matrix.mul_assoc U (leading r) D, hUB,
    Matrix.mul_assoc U (G*leadingInv r) U, Matrix.mul_assoc G (leadingInv r) U, hIU,
    ← Matrix.mul_assoc U (leadingInv r) G, hUI]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add, ← Matrix.mul_assoc]
  have hs : ∀ A : Square r, U * A * U = (A * U).trace • U := projected_sandwich
  rw [hs D, hs G]
  simp only [smul_smul, ← add_smul]
  congr 1
  have hG : (G * allOnes r).trace = ∑ j, (columnWeight T j)^2 := by
    dsimp [G]
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.trace]
    exact Finset.sum_congr rfl (fun j _ => gram_ones_diagonal T j)
  simp only [U,constantProjection_eq,Matrix.mul_smul,Matrix.trace_smul, smul_eq_mul,D,
    offset_ones_trace,hG,topShift,topColumn,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> ring

theorem splitModel_core_transpose {r : ℕ} {A : Square r} (hA : Aᵀ = A) (n : ℕ) :
    ((n:ℝ) • leading r + (constantProjection r * A * constantProjection r +
      centering r * A * centering r))ᵀ =
    (n:ℝ) • leading r + (constantProjection r * A * constantProjection r +
      centering r * A * centering r) := by
  simp [Matrix.transpose_mul, leading_transpose, hA, constantProjection_transpose,
    centering_transpose, Matrix.mul_assoc]

theorem secondRotated_transpose {r : ℕ} {A : Square r} (hA : Aᵀ = A) (n : ℕ) :
    (secondRotated A n)ᵀ = secondRotated A n := by
  unfold secondRotated
  rw [← transpose_matrix_exp_of_skew _ (splitGenerator_skew hA) ((n:ℝ)⁻¹)]
  exact transpose_conj_of_transpose _ _ (by simp [leading_transpose,hA])

noncomputable abbrev splitModel {r : ℕ} (T : Template r) (n : ℕ) : Ambient r T.exc :=
  Matrix.fromBlocks ((n:ℝ) • leading r +
    (constantProjection r * largeCorrection T * constantProjection r +
      centering r * largeCorrection T * centering r)) 0 0 (smallBlock T)

noncomputable abbrev intermediateModel {r : ℕ} (T : Template r) (n : ℕ) : Ambient r T.exc :=
  Matrix.fromBlocks (secondRotated (largeCorrection T) n) 0 0 (smallBlock T)

theorem splitModel_hermitian {r : ℕ} (T : Template r) (n : ℕ) :
    (splitModel T n).IsHermitian :=
  twoBlocks_hermitian (splitModel_core_transpose (largeCorrection_transpose T) n)
    (smallBlock_transpose T)

theorem intermediateModel_hermitian {r : ℕ} (T : Template r) (n : ℕ) :
    (intermediateModel T n).IsHermitian :=
  twoBlocks_hermitian (secondRotated_transpose (largeCorrection_transpose T) n)
    (smallBlock_transpose T)

theorem intermediateModel_charpoly {r : ℕ} (T : Template r) (n : ℕ) :
    (intermediateModel T n).charpoly =
      (Matrix.fromBlocks (largeModel T n) 0 0 (smallBlock T)).charpoly := by
  let K := splitGenerator (largeCorrection T)
  let U := NormedSpace.exp ℝ ((n:ℝ)⁻¹ • (-K))
  have hK : Kᵀ = -K := splitGenerator_skew (largeCorrection_transpose T)
  have hU : U * Uᵀ = 1 := matrix_exp_orthogonal (-K) (by rw [Matrix.transpose_neg,hK]) _
  have h : secondRotated (largeCorrection T) n = U * largeModel T n * Uᵀ := by
    unfold secondRotated U K largeModel
    rw [transpose_matrix_exp_of_skew _ (splitGenerator_skew (largeCorrection_transpose T))]
  unfold intermediateModel
  rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁, h,
    charpoly_conjugate_finite _ _ _ hU]

/-- Both rotations and both perturbation estimates for the ordered spectrum
of the original normalized quotient. -/
theorem quotient_ordered_spectrum_split_model {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (k : ℕ) (hk : k < Fintype.card (Classes T)) :
    Tendsto (fun n : ℕ => (orderedMatrixEigenvalues (exactQuotient_hermitian T n))[k]! -
      (orderedMatrixEigenvalues (splitModel_hermitian T n))[k]!) atTop (𝓝 0) := by
  have hr' : 0 < r := by omega
  have h := secondRotation_matrix_error hr' (largeCorrection T)
  have he (i j : Classes T) :
      Tendsto (fun n : ℕ => intermediateModel T n i j - splitModel T n i j)
        atTop (𝓝 0) := by
    cases i <;> cases j
    case inl.inl i j =>
      simpa only [intermediateModel,splitModel, Matrix.fromBlocks_apply₁₁,
        Matrix.sub_apply,Matrix.zero_apply] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j)
    all_goals simpa [intermediateModel,splitModel] using (tendsto_const_nhds (x := (0:ℝ)))
  have ha := quotient_ordered_spectrum_first_model hr T k hk
  have hb := tendsto_orderedMatrixEigenvalue_sub atTop (splitModel T) (intermediateModel T)
    (splitModel_hermitian T) (intermediateModel_hermitian T) he k hk
  have eq (n : ℕ) : orderedMatrixEigenvalues (intermediateModel_hermitian T n) =
      orderedMatrixEigenvalues (blockModel_hermitian T n) :=
    orderedMatrixEigenvalues_eq_of_charpoly (intermediateModel_hermitian T n)
      (blockModel_hermitian T n) (intermediateModel_charpoly T n)
  simp only [eq] at hb
  have hc := ha.add hb
  rw [zero_add] at hc
  apply hc.congr'
  exact Filter.Eventually.of_forall fun n => by dsimp; ring

end MultipartiteRigidityLean
