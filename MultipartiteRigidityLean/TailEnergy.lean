import MultipartiteRigidityLean.OrderedInterlacing

namespace MultipartiteRigidityLean
open scoped BigOperators

/-- Squared positive mass after skipping the first k positions of a descending list. -/
noncomputable def positiveTail (k : ℕ) (xs : List ℝ) : ℝ :=
  ∑ i ∈ Finset.range xs.length, if k ≤ i then (max 0 xs[i]!)^2 else 0

/-- Tail energy E_r of a descending spectrum in the second paper. -/
noncomputable def exceptionalEnergy (r : ℕ) (xs : List ℝ) : ℝ :=
  positiveTail 1 xs + positiveTail (r-1) (reverseNeg xs)

theorem positiveTail_mono {xs ys : List ℝ} (hLen : ys.length ≤ xs.length)
    (h : ∀ i < ys.length, ys[i]! ≤ xs[i]!) (k : ℕ) :
    positiveTail k ys ≤ positiveTail k xs := by
  unfold positiveTail
  calc
    _ ≤ ∑ i ∈ Finset.range ys.length, if k ≤ i then (max 0 xs[i]!)^2 else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hk : k ≤ i
      · simp only [if_pos hk]
        exact pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl (h i (Finset.mem_range.mp hi))) 2
      · simp [hk]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hLen))
      (fun i _ _ => by split <;> positivity)

/-- The monotonicity of the exact tail energy under induced subgraphs. -/
theorem induced_exceptionalEnergy_le {N m : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    (f : Fin m → Fin N) (hf : Function.Injective f)
    {xs ys : List ℝ} (hx : IsSpectrum A xs) (hy : IsSpectrum (induced A f) ys) (r : ℕ) :
    exceptionalEnergy r ys ≤ exceptionalEnergy r xs := by
  have hN : m ≤ N := by simpa using Fintype.card_le_of_injective f hf
  have hxL : xs.length = N := by simpa using hx.1
  have hyL : ys.length = m := by simpa using hy.1
  have hlen : (reverseNeg ys).length ≤ (reverseNeg xs).length := by
    simpa [reverseNeg,hxL,hyL] using hN
  unfold exceptionalEnergy
  apply add_le_add
  · exact positiveTail_mono (by omega)
      (fun i hi => (induced_ordered_entries A hA f hf hx hy i (by omega)).1) _
  · apply positiveTail_mono hlen
    intro i hi
    have hm : i < m := by simpa [reverseNeg,hyL] using hi
    exact (induced_ordered_entries A hA f hf hx hy i hm).2

end MultipartiteRigidityLean
