import MultipartiteRigidityLean.QuotientSpectrum
import MultipartiteRigidityLean.RankOneSwap

namespace MultipartiteRigidityLean
open Matrix Polynomial Filter Topology
open scoped Matrix

theorem rootProduct_replicate_zero (m : ℕ) :
    rootProduct (List.replicate m (0:ℝ)) = (Polynomial.X : Polynomial ℝ)^m := by
  induction m with
  | zero => simp [rootProduct]
  | succ m ih =>
    change rootProduct (0 :: List.replicate m (0:ℝ)) = _
    rw [show (0:ℝ) :: List.replicate m 0 = [0] ++ List.replicate m 0 by rfl,
      rootProduct_append,ih]
    simp [rootProduct,pow_succ,mul_comm]

theorem template_eventually_padded_spectrum {r : ℕ} (T : Template r) :
    ∀ᶠ n in atTop, ∀ xs : List ℝ, IsSpectrum (graph T n) xs →
      xs = ((orderedMatrixEigenvalues (exactQuotient_hermitian T n)) ++
        List.replicate (r*n-r-T.exc) 0).insertionSort (· ≥ ·) := by
  obtain ⟨n₀,hn₀⟩ := exactQuotient_eventually_charpoly T
  filter_upwards [eventually_ge_atTop n₀] with n hn xs hx
  apply ordered_roots_unique hx.2.1 (List.sorted_insertionSort _ _)
  rw [hx.2.2, hn₀ n hn]
  have p := List.perm_insertionSort (· ≥ ·)
    ((orderedMatrixEigenvalues (exactQuotient_hermitian T n)) ++ List.replicate (r*n-r-T.exc) 0)
  have h : rootProduct _ = rootProduct _ := (p.map _).prod_eq
  rw [h,rootProduct_append,rootProduct_replicate_zero,orderedMatrixEigenvalues_charpoly,mul_comm]

end MultipartiteRigidityLean
