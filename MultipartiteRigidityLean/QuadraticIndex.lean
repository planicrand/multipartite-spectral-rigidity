import MultipartiteRigidityLean.Compression

namespace MultipartiteRigidityLean.Compression
open Matrix
open scoped BigOperators Matrix

/-- A subspace on which a diagonal quadratic form is strictly positive
has dimension at most the number of strictly positive diagonal entries. -/
theorem positive_index_le_of_quadratic {I J : Type} [Fintype I] [Fintype J]
    (l : I → ℝ) (W : Matrix I J ℝ)
    (hW : ∀ x : J → ℝ, x ≠ 0 → 0 < ∑ i, l i * ((W *ᵥ x) i)^2) :
    Fintype.card J ≤ Nat.card {i : I // 0 < l i} := by
  classical
  rw [Nat.card_eq_fintype_card]
  let P : Matrix {i : I // 0 < l i} J ℝ := fun i j => W i.val j
  by_contra! hlt
  obtain ⟨x,hx,hPx⟩ := exists_kernel_of_card_lt P hlt
  have hz (i : I) (hi : 0 < l i) : (W *ᵥ x) i = 0 :=
    congrFun hPx (⟨i,hi⟩ : {i : I // 0 < l i})
  have hn : ∑ i, l i * ((W *ᵥ x) i)^2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < l i
    · simp [hz i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  exact (not_lt_of_ge hn) (hW x hx)
end MultipartiteRigidityLean.Compression
