import MultipartiteRigidityLean.Quotient

namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

theorem gram_diagonal {r : ℕ} (T : Template r) (j : Fin T.exc) :
    ((incidenceReal T)ᵀ * incidenceReal T) j j = columnWeight T j := by
  simp only [columnWeight,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : T.incidence i j <;> simp [incidenceReal,h]

theorem gram_ones_diagonal {r : ℕ} (T : Template r) (j : Fin T.exc) :
    ((incidenceReal T)ᵀ * allOnes r * incidenceReal T) j j = (columnWeight T j)^2 := by
  simp only [columnWeight,Matrix.mul_apply,Matrix.transpose_apply,allOnes,mul_one]
  rw [← Finset.mul_sum, pow_two]

theorem offset_trace {r : ℕ} (T : Template r) :
    (offsetDiagonal T).trace = -(T.exc:ℝ) := by
  simp only [Matrix.trace,Matrix.diag_apply,offsetDiagonal,Matrix.diagonal_apply_eq]
  exact_mod_cast T.offset_sum

theorem offset_ones_trace {r : ℕ} (T : Template r) :
    (offsetDiagonal T * allOnes r).trace = -(T.exc:ℝ) := by
  rw [← offset_trace T]
  simp [Matrix.trace,offsetDiagonal,Matrix.diagonal_mul,allOnes]

theorem centered_trace {r : ℕ} (hr : 0 < r) (T : Template r) :
    (centeredBlock T).trace =
      -(-(T.exc:ℝ) + (∑ j, columnWeight T j) -
        (1/(r:ℝ)) * (-(T.exc:ℝ) + ∑ j, (columnWeight T j)^2)) := by
  let C := incidenceReal T
  let A := offsetDiagonal T
  let P := centering r
  have hP : P*P=P := centering_idempotent hr
  have h₁ : (C * Cᵀ).trace = ∑ j, columnWeight T j := by
    rw [Matrix.trace_mul_comm,Matrix.trace]
    exact Finset.sum_congr rfl (fun j _ => gram_diagonal T j)
  have h₂ : (C * Cᵀ * allOnes r).trace = ∑ j, (columnWeight T j)^2 := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.trace]
    exact Finset.sum_congr rfl (fun j _ => gram_ones_diagonal T j)
  unfold centeredBlock
  change (-(P * (A + C * Cᵀ) * P)).trace = _
  rw [Matrix.trace_neg,Matrix.trace_mul_comm (P * (A + C * Cᵀ)),← Matrix.mul_assoc,hP,Matrix.trace_mul_comm P]
  change -((A + C * Cᵀ) * (1 - (1/(r:ℝ)) • allOnes r)).trace = _
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,h₁,h₂,A,
    offset_trace,offset_ones_trace]

/-- Trace balance of the three limiting correction blocks (paper §3). This
is an algebraic identity; no spectral convergence is used. -/
theorem correction_trace_zero {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    topShift T + (centeredBlock T).trace + (smallBlock T).trace = 0 := by
  have h0 : 0 < r := by omega
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  rw [centered_trace h0 T]
  unfold topShift Matrix.trace
  simp only [Matrix.diag_apply,smallBlock_diagonal,topColumn,schurDiag]
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (r:ℝ) ≠ 0 by linarith,show (r:ℝ)-1 ≠ 0 by linarith] <;> ring

end MultipartiteRigidityLean
