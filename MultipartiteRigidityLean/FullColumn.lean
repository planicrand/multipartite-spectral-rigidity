import MultipartiteRigidityLean.OptimizerColumns
import MultipartiteRigidityLean.DistanceLimits

namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

def supportOfColumn {r : ℕ} (T : Template r) (j : Fin T.exc) : Finset (Fin r) :=
  Finset.univ.filter fun i => T.incidence i j = true

theorem columnWeight_eq_card {r : ℕ} (T : Template r) (j : Fin T.exc) :
    columnWeight T j = ((supportOfColumn T j).card : ℝ) := by
  simp [columnWeight,supportOfColumn,incidenceReal,Finset.sum_filter]

theorem columnWeight_le_r {r : ℕ} (T : Template r) (j : Fin T.exc) :
    columnWeight T j ≤ (r:ℝ) := by
  rw [columnWeight_eq_card]
  have hc : (supportOfColumn T j).card ≤ r := by simpa using Finset.card_le_univ (supportOfColumn T j)
  exact_mod_cast hc

theorem incidenceReal_of_zero_weight {r : ℕ} (T : Template r) {j : Fin T.exc}
    (h : columnWeight T j = 0) (i : Fin r) : incidenceReal T i j = 0 := by
  rw [columnWeight_eq_card] at h
  have he : supportOfColumn T j = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h)
  have hi : i ∉ supportOfColumn T j := by simp [he]
  simp only [supportOfColumn,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp [incidenceReal,hi]

theorem incidenceReal_of_full_weight {r : ℕ} (T : Template r) {j : Fin T.exc}
    (h : columnWeight T j = (r:ℝ)) (i : Fin r) : incidenceReal T i j = 1 := by
  rw [columnWeight_eq_card] at h
  have he : supportOfColumn T j = Finset.univ := Finset.eq_univ_of_card _ (by simpa using
    (show (supportOfColumn T j).card = r by exact_mod_cast h))
  have hi : i ∈ supportOfColumn T j := by simp [he]
  simp only [supportOfColumn,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp [incidenceReal,hi]

theorem projected_incidence_entry {r : ℕ} (T : Template r) (i : Fin r) (j : Fin T.exc) :
    (centering r * incidenceReal T) i j =
      incidenceReal T i j - (1/(r:ℝ)) * columnWeight T j := by
  rw [centering,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  simp [Matrix.mul_apply,allOnes,columnWeight]

theorem centered_gram_factor {r : ℕ} (T : Template r) :
    centering r * (incidenceReal T * (incidenceReal T)ᵀ) * centering r =
      (centering r * incidenceReal T) * (centering r * incidenceReal T)ᵀ := by
  simp [Matrix.transpose_mul, centering_transpose, Matrix.mul_assoc]

theorem centered_offset_lower {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hex : 0 < T.exc) (hG : centering r * incidenceReal T = 0) :
    (baseline (r:ℝ))^2 ≤ frobeniusSq (centeredBlock T) := by
  have hr0 : 0 < r := by omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hrR0 : (0:ℝ) < r := by exact_mod_cast hr0
  have hh1 : (1:ℝ) ≤ T.exc := by exact_mod_cast hex
  have hh2 : (1:ℝ) ≤ (T.exc:ℝ)^2 := by
    simpa using (pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hh1 2)
  have hs : ∑ i, (T.offset i : ℝ) = -(T.exc:ℝ) := by exact_mod_cast T.offset_sum
  have hf : frobeniusSq (centeredBlock T) =
      (1 - 2/(r:ℝ)) * (∑ i, (T.offset i:ℝ)^2) + (T.exc:ℝ)^2/(r:ℝ)^2 := by
    unfold centeredBlock
    rw [Matrix.mul_add,Matrix.add_mul,centered_gram_factor,hG,Matrix.zero_mul,add_zero]
    have hneg (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
    rw [hneg]
    unfold offsetDiagonal
    rw [centeredDiagonal_frobenius hr0,hs,neg_sq]
  have hc : 0 ≤ 1 - 2/(r:ℝ) := by
    have h := (div_le_iff₀ hrR0).mpr (show (2:ℝ) ≤ 1*r by linarith)
    linarith
  have hc' : (1 - 2/(r:ℝ)) + 1/(r:ℝ)^2 = (baseline (r:ℝ))^2 := by
    unfold baseline
    field_simp [hrR0.ne'] <;> ring
  have hx := mul_le_mul_of_nonneg_left (hh1.trans (offset_square_budget T)) hc
  have hy := div_le_div_of_nonneg_right hh2 (sq_nonneg (r:ℝ))
  rw [hf, ← hc']
  linarith only [hx,hy]

theorem full_weight_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hred : ∀ j, columnWeight T j ≠ (r:ℝ)-1)
    (i : Fin T.exc) (hi : columnWeight T i = (r:ℝ)) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hrr : 0 < ((r:ℝ)-1) := by linarith
  have hr0 : (r:ℝ) ≠ 0 := by linarith
  have hiS : (gap (r:ℝ))^2 < (smallBlock T i i)^2 := by
    rw [smallBlock_diagonal,hi,schurDiag_full hrR,neg_div,neg_sq]
    apply pow_lt_pow_left₀ _ (gap_pos hrR).le (by decide : 2 ≠ 0)
    unfold gap
    exact (div_lt_div_iff_of_pos_right hrr).2 (by linarith)
  by_cases h : ∃ j : Fin T.exc, j ≠ i ∧ columnWeight T j ≠ 0
  · obtain ⟨j,hji,hj⟩ := h
    have hjS : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
      have hcard : (supportOfColumn T j).card ≤ r := by simpa using Finset.card_le_univ (supportOfColumn T j)
      have hne1 : (supportOfColumn T j).card ≠ r-1 := by
        intro he
        apply hred j
        rw [columnWeight_eq_card,he,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
      have hne0 : (supportOfColumn T j).card ≠ 0 := by
        intro he
        apply hj
        simp [columnWeight_eq_card,he]
      by_cases hfull : (supportOfColumn T j).card = r
      · have hjr : columnWeight T j = (r:ℝ) := by rw [columnWeight_eq_card,hfull]
        rw [smallBlock_diagonal,hjr,schurDiag_full hrR,neg_div,neg_sq]
        apply pow_le_pow_left₀ (gap_pos hrR).le _ 2
        unfold gap
        exact (div_le_div_iff_of_pos_right hrr).2 (by linarith)
      · have hlow : 1 ≤ columnWeight T j := by
          rw [columnWeight_eq_card]; exact_mod_cast (show 1 ≤ (supportOfColumn T j).card by omega)
        have hup : columnWeight T j ≤ (r:ℝ)-2 := by
          rw [columnWeight_eq_card]
          have hh : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
          rw [← hh]
          exact_mod_cast (show (supportOfColumn T j).card ≤ r-2 by omega)
        rw [smallBlock_diagonal]
        exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR hlow hup) 2
    have hS := pair_diagonal_sq_le_frobenius (smallBlock T) hji.symm
    unfold limitSqL2
    linarith only [hiS,hjS,hS,sq_nonneg (topShift T),frobeniusSq_nonneg (centeredBlock T)]
  · push_neg at h
    have hG : centering r * incidenceReal T = 0 := by
      ext a j
      rw [projected_incidence_entry,Matrix.zero_apply]
      by_cases hj : j=i
      · subst j
        rw [incidenceReal_of_full_weight T hi a,hi]
        field_simp
      · rw [incidenceReal_of_zero_weight T (h j hj) a,h j hj,mul_zero,sub_zero]
    have hN := centered_offset_lower hr T (Nat.zero_lt_of_lt i.isLt) hG
    have hg : (gap (r:ℝ))^2 < (baseline (r:ℝ))^2 :=
      pow_lt_pow_left₀ (gap_lt_baseline hrR) (gap_pos hrR).le (by decide : 2 ≠ 0)
    have hS := diagonal_sq_le_frobenius (smallBlock T) i
    unfold limitSqL2
    linarith only [hiS,hg,hN,hS,sq_nonneg (topShift T)]

end MultipartiteRigidityLean
