import MultipartiteRigidityLean.Spectrum

namespace MultipartiteRigidityLean
open scoped BigOperators Matrix

theorem abs_eigenvalue_le_order {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) {x : ℝ} (hxmem : x ∈ xs) :
    |x| ≤ (N:ℝ) := by
  classical
  obtain ⟨U,l,hU,hUt,hM,hp⟩ := spectrum_diagonal A hA xs hx
  have hm : x ∈ List.ofFn l := hp.mem_iff.mpr hxmem
  obtain ⟨c,hc⟩ := List.mem_ofFn.mp hm
  subst x
  have hnz : ∃ i : Fin N, U i c ≠ 0 := by
    by_contra! hnz
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M c c) hUt
    simp [Matrix.mul_apply,Matrix.transpose_apply,hnz] at he
  obtain ⟨q,hq⟩ := hnz
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun j => |U j c|) ⟨q,Finset.mem_univ q⟩
  have hi : 0 < |U i c| := (abs_pos.mpr hq).trans_le (hmax q (Finset.mem_univ q))
  have he : matrix A * U = U * Matrix.diagonal l := by
    rw [hM]
    calc
      (U * Matrix.diagonal l * Uᵀ) * U = (U * Matrix.diagonal l) * (Uᵀ * U) := by
        rw [Matrix.mul_assoc]
      _ = _ := by rw [hUt,Matrix.mul_one]
  have hv : (∑ j, matrix A i j * U j c) = U i c * l c := by
    have hh := congrArg (fun B : Matrix (Fin N) (Fin N) ℝ => B i c) he
    change (matrix A * U) i c = (U * Matrix.diagonal l) i c at hh
    rw [Matrix.mul_diagonal] at hh
    exact hh
  have hsum : |∑ j, matrix A i j * U j c| ≤ (N:ℝ)*|U i c| := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      (∑ j, |matrix A i j * U j c|) ≤ ∑ _ : Fin N, |U i c| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have hb : |matrix A i j| ≤ (1:ℝ) := by
          by_cases h : A i j <;> simp [matrix,h]
        simpa only [one_mul] using mul_le_mul hb (hmax j (Finset.mem_univ j))
          (abs_nonneg _) (by norm_num)
      _ = _ := by simp [nsmul_eq_mul]
  rw [hv,abs_mul,mul_comm (|U i c|)] at hsum
  exact le_of_mul_le_mul_right hsum hi

end MultipartiteRigidityLean
