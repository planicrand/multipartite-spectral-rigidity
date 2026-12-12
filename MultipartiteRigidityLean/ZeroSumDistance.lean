import MultipartiteRigidityLean.Model

namespace MultipartiteRigidityLean
open scoped BigOperators

theorem sum_sq_le_sum_sq_nonneg {I : Type} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (∑ i, f i ^ 2) ≤ (∑ i, f i)^2 := by
  classical
  calc
    (∑ i, f i ^ 2) ≤ ∑ i, f i * ∑ j, f j := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hf j) (Finset.mem_univ i)) (hf i)
    _ = (∑ i, f i)^2 := by rw [← Finset.sum_mul, pow_two]

/-- The positive and negative masses each equal half the total variation.
Consequently the squared Euclidean cost is at most half the squared taxicab cost. -/
theorem zero_sum_sq_bound {I : Type} [Fintype I] (x : I → ℝ)
    (hx : ∑ i, x i = 0) : 2 * (∑ i, x i ^ 2) ≤ (∑ i, |x i|)^2 := by
  let p : I → ℝ := fun i => max (x i) 0
  let q : I → ℝ := fun i => max (-x i) 0
  have hp (i : I) : 0 ≤ p i := le_max_right _ _
  have hq (i : I) : 0 ≤ q i := le_max_right _ _
  have hpoint (i : I) : x i = p i-q i ∧ |x i| = p i+q i ∧ x i^2=p i^2+q i^2 := by
    dsimp [p,q]
    by_cases h : 0 ≤ x i
    · rw [max_eq_left h, max_eq_right (by linarith : -x i ≤ 0), abs_of_nonneg h]
      constructor
      · ring
      constructor <;> ring
    · have h' : x i ≤ 0 := le_of_not_ge h
      rw [max_eq_right h', max_eq_left (by linarith : 0 ≤ -x i), abs_of_nonpos h']
      constructor
      · ring
      constructor <;> ring
  have heq : (∑ i, p i) = ∑ i, q i := by
    have hh : (∑ i, x i) = ∑ i, (p i-q i) :=
      Finset.sum_congr rfl (fun i _ => (hpoint i).1)
    rw [hh, Finset.sum_sub_distrib, sub_eq_zero] at hx
    exact hx
  have hAbs : (∑ i, |x i|) = (∑ i, p i) + ∑ i, q i := by
    simp only [(hpoint _).2.1, Finset.sum_add_distrib]
  have hSq : (∑ i, x i^2) = (∑ i, p i^2) + ∑ i, q i^2 := by
    simp only [(hpoint _).2.2, Finset.sum_add_distrib]
  rw [hAbs,hSq,← heq]
  have h1 := sum_sq_le_sum_sq_nonneg p hp
  have h2 := sum_sq_le_sum_sq_nonneg q hq
  rw [← heq] at h2
  nlinarith only [h1,h2]

end MultipartiteRigidityLean
