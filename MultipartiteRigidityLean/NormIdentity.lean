import MultipartiteRigidityLean.Quotient

namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

theorem frobenius_trace {r : ℕ} (A : Square r) :
    frobeniusSq A = Matrix.trace (A * Aᵀ) := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

theorem centering_transpose (r : ℕ) : (centering r)ᵀ = centering r := by
  unfold centering
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rfl

/-- The exact projected diagonal Frobenius identity (paper §4). -/
theorem centeredDiagonal_frobenius {r : ℕ} (hr : 0 < r) (α : Fin r → ℝ) :
    frobeniusSq (centering r * Matrix.diagonal α * centering r) =
      (1 - 2/(r:ℝ)) * (∑ i, (α i)^2) + (∑ i, α i)^2 / (r:ℝ)^2 := by
  let P := centering r
  let D := Matrix.diagonal α
  have hPP : P * P = P := centering_idempotent hr
  have hPT : Pᵀ = P := centering_transpose r
  have hDT : Dᵀ = D := by simp [D]
  change frobeniusSq (P * D * P) = _
  rw [frobenius_trace, Matrix.transpose_mul, Matrix.transpose_mul, hPT, hDT]
  have hA : P * D * P * (P * (D * P)) = P * ((D * P) * (D * P)) := by
    calc
      _ = P * D * (P * P) * D * P := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  rw [hA, Matrix.trace_mul_comm P]
  have hB : (D * P * (D * P)) * P = D * P * (D * P) := by
    calc
      _ = D * P * D * (P * P) := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  rw [hB]
  have hentry (i j : Fin r) : (D * P) i j * (D * P) j i =
      (if j = i then (1 - 2/(r:ℝ)) * (α i)^2 else 0) +
        (1/(r:ℝ)^2) * (α i * α j) := by
    simp only [D, Matrix.diagonal_mul, P, centering, Matrix.sub_apply,
      Matrix.smul_apply, allOnes, smul_eq_mul, mul_one, Matrix.one_apply]
    have hn : (r:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    by_cases h : j=i
    · subst j; simp; field_simp [hn] <;> ring
    · simp [h,Ne.symm h]; field_simp [hn] <;> ring <;> simp
  change (∑ i : Fin r, ∑ j : Fin r, (D*P) i j * (D*P) j i) = _
  simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum₁ : (∑ i : Fin r, (1 - 2/(r:ℝ)) * (α i)^2) =
      (1 - 2/(r:ℝ)) * (∑ i, (α i)^2) := by rw [Finset.mul_sum]
  have hsum₂ : (∑ i : Fin r, ∑ j : Fin r, 1/(r:ℝ)^2 * (α i * α j)) =
      (∑ i, α i)^2 / (r:ℝ)^2 := by
    simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hsum₁,hsum₂]

end MultipartiteRigidityLean
