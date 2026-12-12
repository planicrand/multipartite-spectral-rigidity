import MultipartiteRigidityLean.Model

/-! Exact matrix algebra for the large and bounded eigenvalue blocks. -/
namespace MultipartiteRigidityLean

open scoped BigOperators Matrix

abbrev Square (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def allOnes (r : ℕ) : Square r := fun _ _ => 1
def leading (r : ℕ) : Square r := allOnes r - 1
noncomputable def centering (r : ℕ) : Square r := 1 - (1/(r:ℝ)) • allOnes r
noncomputable def leadingInv (r : ℕ) : Square r := -1 + (1/((r:ℝ)-1)) • allOnes r

theorem allOnes_mul (r : ℕ) : allOnes r * allOnes r = (r : ℝ) • allOnes r := by
  ext i j
  simp [Matrix.mul_apply,allOnes]

theorem leading_mul_inv {r : ℕ} (hr : 2 ≤ r) : leading r * leadingInv r = 1 := by
  have hR : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hn : (r:ℝ)-1 ≠ 0 := by linarith
  unfold leading leadingInv
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, allOnes_mul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    allOnes, smul_eq_mul]
  field_simp [hn] <;> ring

theorem inv_mul_leading {r : ℕ} (hr : 2 ≤ r) : leadingInv r * leading r = 1 :=
  Matrix.mul_eq_one_comm.mp (leading_mul_inv hr)

theorem centering_idempotent {r : ℕ} (hr : 0 < r) : centering r * centering r = centering r := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold centering
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, allOnes_mul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, allOnes, smul_eq_mul]
  field_simp [hn] <;> ring

noncomputable def incidenceReal {r : ℕ} (T : Template r) : Matrix (Fin r) (Fin T.exc) ℝ :=
  fun i j => if T.incidence i j then 1 else 0

noncomputable def offsetDiagonal {r : ℕ} (T : Template r) : Square r :=
  Matrix.diagonal (fun i => (T.offset i : ℝ))

noncomputable def columnWeight {r : ℕ} (T : Template r) (j : Fin T.exc) : ℝ :=
  ∑ i, incidenceReal T i j

noncomputable def smallBlock {r : ℕ} (T : Template r) : Matrix (Fin T.exc) (Fin T.exc) ℝ :=
  matrix T.exceptional - (incidenceReal T)ᵀ * leadingInv r * incidenceReal T

noncomputable def centeredBlock {r : ℕ} (T : Template r) : Square r :=
  -(centering r * (offsetDiagonal T + incidenceReal T * (incidenceReal T)ᵀ) * centering r)

noncomputable def topShift {r : ℕ} (T : Template r) : ℝ :=
  ∑ j, topColumn (r : ℝ) (columnWeight T j)

def frobeniusSq {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

noncomputable def limitSqL2 {r : ℕ} (T : Template r) : ℝ :=
  (topShift T)^2 + frobeniusSq (centeredBlock T) + frobeniusSq (smallBlock T)

theorem frobeniusSq_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSq_zero_iff {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : (A i j)^2 ≤ ∑ k, (A i k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
    have h2 : ∑ k, (A i k)^2 ≤ frobeniusSq A :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun k _ => sq_nonneg (A a k))) (Finset.mem_univ i)
    rw [h] at h2
    have h3 : (A i j)^2 = 0 := le_antisymm (h1.trans h2) (sq_nonneg _)
    simpa using h3
  · rintro rfl
    simp [frobeniusSq]

theorem smallBlock_diagonal {r : ℕ} (T : Template r) (j : Fin T.exc) :
    smallBlock T j j = schurDiag (r : ℝ) (columnWeight T j) := by
  let C := incidenceReal T
  have h1 : (Cᵀ * C) j j = columnWeight T j := by
    unfold columnWeight
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : T.incidence i j <;> simp [incidenceReal,h]
  have h2 : (Cᵀ * allOnes r * C) j j = (columnWeight T j)^2 := by
    unfold columnWeight
    simp only [Matrix.mul_apply, Matrix.transpose_apply, allOnes, mul_one, C]
    rw [← Finset.mul_sum, pow_two]
  have h0 : matrix T.exceptional j j = 0 := by simp [matrix, T.exceptional_simple.2]
  unfold smallBlock leadingInv schurDiag
  change (matrix T.exceptional - Cᵀ * (-(1 : Square r) + (1/((r:ℝ)-1)) • allOnes r) * C) j j = _
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, h0, h1, h2]
  ring

theorem spare_centered_zero (r : ℕ) (i : Fin r) : centeredBlock (spare r i) = 0 := by
  have h : offsetDiagonal (spare r i) + incidenceReal (spare r i) * (incidenceReal (spare r i))ᵀ = 0 := by
    ext j k
    simp only [offsetDiagonal, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, spare, incidenceReal,
      Fin.sum_univ_one, decide_eq_true_eq]
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k; norm_num
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk,Ne.symm hk]
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk]
    · by_cases hjk : j=k <;> simp [hj,hk,hjk]
  simp [centeredBlock,h]

theorem spare_weight (r : ℕ) (i : Fin r) (j : Fin (spare r i).exc) :
    columnWeight (spare r i) j = 1 := by
  simp [columnWeight, incidenceReal, spare]

theorem spare_topShift {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    topShift (spare r i) = -gap (r : ℝ) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  unfold topShift
  simp only [spare_weight, topColumn_one hr']
  change (∑ _ : Fin 1, -gap (r:ℝ)) = _
  simp

theorem spare_limitSqL2 {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    limitSqL2 (spare r i) = 2*(gap (r : ℝ))^2 := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hS : smallBlock (spare r i) (0 : Fin 1) (0 : Fin 1) = gap (r : ℝ) := by
    rw [smallBlock_diagonal, spare_weight, schurDiag_one hr']
  unfold limitSqL2 frobeniusSq
  rw [spare_topShift hr i, spare_centered_zero]
  change (-gap (r : ℝ))^2 + (∑ a : Fin r, ∑ b : Fin r, (0 : Square r) a b ^ 2) +
    (∑ a : Fin 1, ∑ b : Fin 1, (smallBlock (spare r i) a b)^2) = _
  simp [Fin.sum_univ_one,hS]
  ring

end MultipartiteRigidityLean
