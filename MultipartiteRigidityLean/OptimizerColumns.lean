import MultipartiteRigidityLean.OptimizerCore

namespace MultipartiteRigidityLean
open scoped BigOperators

theorem diagonal_sq_le_frobenius {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (i : ι) :
    (M i i)^2 ≤ frobeniusSq M := by
  classical
  have h₁ : (M i i)^2 ≤ ∑ j, (M i j)^2 :=
    Finset.single_le_sum (f := fun j => (M i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₂ : (∑ j, (M i j)^2) ≤ frobeniusSq M :=
    Finset.single_le_sum (f := fun a => ∑ j, (M a j)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact h₁.trans h₂

theorem pair_diagonal_sq_le_frobenius {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    (M i i)^2 + (M j j)^2 ≤ frobeniusSq M := by
  classical
  have hi (i : ι) : (M i i)^2 ≤ ∑ j, (M i j)^2 :=
    Finset.single_le_sum (f := fun j => (M i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hp : (∑ a ∈ ({i,j} : Finset ι), ∑ b, (M a b)^2) ≤ frobeniusSq M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_pair hij] at hp
  exact (add_le_add (hi i) (hi j)).trans hp

theorem weight_nonneg {r : ℕ} (T : Template r) (j : Fin T.exc) : 0 ≤ columnWeight T j := by
  apply Finset.sum_nonneg
  intro i _
  unfold incidenceReal
  split <;> norm_num

theorem topColumn_neg_of_small {r k : ℝ} (hr : 3 ≤ r) (h0 : 0 ≤ k) (hhi : k ≤ r-2) :
    topColumn r k < 0 := by
  apply div_neg_of_neg_of_pos
  · have h : 0 < (r-1-k)*(r-1+k) := mul_pos (by linarith) (by linarith)
    nlinarith only [h]
  · exact mul_pos (by linarith) (by linarith)

theorem topShift_le_column {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin T.exc)
    (hk : ∀ j, columnWeight T j ≤ (r:ℝ)-2) :
    topShift T ≤ topColumn (r:ℝ) (columnWeight T i) := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  unfold topShift
  have h := Finset.single_le_sum (f := fun j => -topColumn (r:ℝ) (columnWeight T j))
    (fun j _ => neg_nonneg.mpr (topColumn_neg_of_small hrR (weight_nonneg T j) (hk j)).le)
    (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib] at h
  exact neg_le_neg_iff.mp h

theorem two_middle_columns_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hk : ∀ j, columnWeight T j ≤ (r:ℝ)-2) {i j : Fin T.exc}
    (hij : i ≠ j) (hi : 1 ≤ columnWeight T i) (hj : 1 ≤ columnWeight T j) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hS := pair_diagonal_sq_le_frobenius (smallBlock T) hij
  have hu (a : Fin T.exc) (ha : 1 ≤ columnWeight T a) :
      (gap (r:ℝ))^2 ≤ (smallBlock T a a)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR ha (hk a)) _
  have hN := frobeniusSq_nonneg (centeredBlock T)
  have hZ : topShift T < 0 := lt_of_le_of_lt (topShift_le_column hr T i hk)
    (topColumn_neg_of_small hrR (weight_nonneg T i) (hk i))
  unfold limitSqL2
  linarith only [(add_le_add (hu i hi) (hu j hj)).trans hS,hN,sq_pos_of_ne_zero hZ.ne]

theorem zero_and_middle_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hk : ∀ j, columnWeight T j ≤ (r:ℝ)-2) (i j : Fin T.exc)
    (hi : columnWeight T i = 0) (hj : 1 ≤ columnWeight T j) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hZ := topShift_le_column hr T i hk
  rw [hi,topColumn_zero hrR] at hZ
  have hZ' : (gap (r:ℝ))^2 < (topShift T)^2 := by
    rw [← neg_sq (topShift T)]
    exact pow_lt_pow_left₀ (lt_of_lt_of_le (gap_lt_baseline hrR) (by linarith only [hZ]))
      (gap_pos hrR).le (by decide)
  have hS' : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR hj (hk j)) _
  unfold limitSqL2
  linarith only [hZ',hS'.trans (diagonal_sq_le_frobenius (smallBlock T) j),
    frobeniusSq_nonneg (centeredBlock T)]

end MultipartiteRigidityLean
