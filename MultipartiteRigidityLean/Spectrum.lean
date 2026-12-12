import MultipartiteRigidityLean.Interlacing

namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

theorem spectrum_exists {N : Nat} (A : Adj (Fin N)) (hA : IsSimple A) :
    ∃ xs, IsSpectrum A xs := by
  classical
  have hs : (matrix A).IsHermitian := by
    change (matrix A).conjTranspose = matrix A
    ext i j
    simp [Matrix.conjTranspose_apply, matrix, hA.1 j i]
  let U : Matrix (Fin N) (Fin N) ℝ := hs.eigenvectorUnitary
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal hs.eigenvalues
  have hUV : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hs.eigenvectorUnitary.2)
  have hdiag : matrix A = U * B * star U := by
    simpa [U, B, Function.comp_def] using hs.spectral_theorem
  have hc : (matrix A).charpoly = B.charpoly :=
    (congrArg Matrix.charpoly hdiag).trans (charpoly_conjugate U (star U) B hUV)
  let l : List ℝ := List.ofFn hs.eigenvalues
  let xs : List ℝ := l.insertionSort (· ≥ ·)
  have hp : xs.Perm l := List.perm_insertionSort (· ≥ ·) l
  refine ⟨xs, ?_, ?_, ?_⟩
  · rw [hp.length_eq]
    simp [l]
  · exact List.sorted_insertionSort (· ≥ ·) l
  · rw [hc]
    have hprod : rootProduct xs = rootProduct l := (hp.map _).prod_eq
    rw [hprod]
    have hm : B.charmatrix = Matrix.diagonal (fun i =>
        Polynomial.X - Polynomial.C (hs.eigenvalues i)) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.charmatrix_apply, B]
      · simp [Matrix.charmatrix_apply, B, Matrix.diagonal_apply, h]
    unfold Matrix.charpoly
    rw [hm, Matrix.det_diagonal]
    simp [rootProduct, l, List.map_ofFn, Fin.prod_ofFn]

noncomputable def spectrum {N : Nat} (A : Adj (Fin N)) (hA : IsSimple A) : List ℝ :=
  Classical.choose (spectrum_exists A hA)

theorem spectrum_spec {N : Nat} (A : Adj (Fin N)) (hA : IsSimple A) :
    IsSpectrum A (spectrum A hA) := Classical.choose_spec (spectrum_exists A hA)

theorem ordered_roots_unique {xs ys : List ℝ}
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·))
    (h : rootProduct xs = rootProduct ys) : xs = ys := by
  have hm : (xs : Multiset ℝ) = (ys : Multiset ℝ) := by
    simpa only [rootProduct_roots] using congrArg Polynomial.roots h
  have hp : xs.Perm ys := Multiset.coe_eq_coe.mp hm
  exact List.eq_of_perm_of_sorted hp hx hy

/-- Roots of a monic split polynomial are uniquely ordered. -/
theorem spectrum_unique {N : Nat} {A : Adj (Fin N)} {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum A ys) : xs = ys := by
  exact ordered_roots_unique hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)

/-- Permutation similarity preserves the characteristic polynomial. -/
theorem iso_spectrum {N : Nat} {A B : Adj (Fin N)} {xs ys : List ℝ}
    (h : Iso A B) (hx : IsSpectrum A xs) (hy : IsSpectrum B ys) : xs = ys := by
  obtain ⟨e, he⟩ := h
  have hm : Matrix.reindex e.symm e.symm (matrix B) = matrix A := by
    ext i j
    change (if B (e i) (e j) then (1 : ℝ) else 0) = (if A i j then 1 else 0)
    rw [he i j]
  have hc : (matrix A).charpoly = (matrix B).charpoly := by
    rw [← hm]
    exact Matrix.charpoly_reindex e.symm (matrix B)
  exact ordered_roots_unique hx.2.1 hy.2.1 (hx.2.2.trans (hc.trans hy.2.2.symm))

theorem spectrum_exists_finite {V : Type} [Fintype V] [DecidableEq V] (A : Adj V)
    (hA : IsSimple A) : ∃ xs, IsSpectrum A xs := by
  classical
  let e := Fintype.equivFin V
  let B : Adj (Fin (Fintype.card V)) := fun i j => A (e.symm i) (e.symm j)
  have hB : IsSimple B := ⟨fun i j => hA.1 _ _,fun i => hA.2 _⟩
  obtain ⟨xs,hxs⟩ := spectrum_exists B hB
  have hm : matrix B = Matrix.reindex e e (matrix A) := by ext <;> rfl
  use xs
  refine ⟨by simpa using hxs.1, hxs.2.1, ?_⟩
  exact hxs.2.2.trans (hm ▸ Matrix.charpoly_reindex e (matrix A))

theorem matrix_det_eq_spectrum_prod {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) : (matrix A).det = xs.prod := by
  obtain ⟨U,l,hU,_,hA',hp⟩ := spectrum_diagonal A hA xs hx
  have hu := congrArg Matrix.det hU
  rw [Matrix.det_mul,Matrix.det_one] at hu
  rw [hA',Matrix.det_mul,Matrix.det_mul, mul_right_comm,hu,one_mul,Matrix.det_diagonal]
  exact (Fin.prod_ofFn l).symm.trans hp.prod_eq

theorem matrix_trace_sq_eq_spectrum_sum {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) :
    (matrix A * matrix A).trace = (xs.map fun x => x^2).sum := by
  obtain ⟨U,l,hU,hUt,hA',hp⟩ := spectrum_diagonal A hA xs hx
  rw [hA']
  let D := Matrix.diagonal l
  have hmat : (U*D*Uᵀ)*(U*D*Uᵀ) = U*(D*D)*Uᵀ := by
    calc
      _ = U*D*(Uᵀ*U)*D*Uᵀ := by noncomm_ring
      _ = _ := by rw [hUt]; noncomm_ring
  change ((U*D*Uᵀ)*(U*D*Uᵀ)).trace = _
  rw [hmat,Matrix.trace_mul_comm (U*(D*D)),← Matrix.mul_assoc,hUt,Matrix.one_mul]
  have hh : (D*D).trace = ∑ i, (l i)^2 := by
    simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,pow_two]
  rw [hh,← Fin.sum_ofFn]
  simpa [List.map_ofFn] using (hp.map (fun x : ℝ => x^2)).sum_eq

end MultipartiteRigidityLean
