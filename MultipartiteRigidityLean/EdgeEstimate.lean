import MultipartiteRigidityLean.Spectrum

/-! The second spectral moment controls the number of ordered edges. -/
namespace MultipartiteRigidityLean
open scoped BigOperators Matrix

noncomputable def orderedEdges {V : Type} [Fintype V] (A : Adj V) : ℝ :=
  ∑ i, ∑ j, matrix A i j

theorem trace_sq_ordered_edges {V : Type} [Fintype V] [DecidableEq V]
    (A : Adj V) (hA : IsSimple A) :
    (matrix A * matrix A).trace = orderedEdges A := by
  unfold orderedEdges Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j
  · simp [matrix,h,hA.1 j i]
  · simp [matrix,h,hA.1 j i]

theorem ordered_edges_of_spectrum {n : ℕ} (A : Adj (Fin n)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) :
    orderedEdges A = (xs.map fun x => x^2).sum := by
  rw [← trace_sq_ordered_edges A hA, matrix_trace_sq_eq_spectrum_sum A hA hx]

theorem sum_sq_difference_le {I : Type} [Fintype I] (a b : I → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∑ i, (a i-b i)^2 ≤ D^2) :
    |(∑ i, (a i)^2) - ∑ i, (b i)^2| ≤
      2*D*Real.sqrt (∑ i, (b i)^2)+D^2 := by
  classical
  let d (i : I) := a i-b i
  have he : (∑ i, (a i)^2) - (∑ i, (b i)^2) =
      2*(∑ i, b i*d i)+(∑ i, (d i)^2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [d]; ring)
  have hsum : 0 ≤ ∑ i, (d i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |b i|) (fun i => |d i|)
  simp only [sq_abs] at hc
  have hb : |∑ i, b i*d i| ≤
      Real.sqrt (∑ i, (b i)^2) * Real.sqrt (∑ i, (d i)^2) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    simpa only [abs_mul] using hc
  have hroot : Real.sqrt (∑ i, (d i)^2) ≤ D := by
    change ∑ i, (d i)^2 ≤ D^2 at hd
    simpa only [Real.sqrt_sq hD] using Real.sqrt_le_sqrt hd
  have hb' : |∑ i, b i*d i| ≤ D*Real.sqrt (∑ i, (b i)^2) := by
    rw [mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
  calc
    _ = |2*(∑ i, b i*d i)+(∑ i, (d i)^2)| := by rw [he]
    _ ≤ |2*(∑ i, b i*d i)| + |∑ i, (d i)^2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hsum]
      simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2)) hd

end MultipartiteRigidityLean
