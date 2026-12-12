import MultipartiteRigidityLean.MatrixPerturbation
namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped BigOperators Matrix
theorem charpoly_conjugate_finite {I : Type} [Fintype I] [DecidableEq I]
    (U V B : Matrix I I ℝ) (hUV : U * V = 1) :
    (U * B * V).charpoly = B.charpoly := by
  let C := (Polynomial.C : ℝ →+* Polynomial ℝ)
  let P := C.mapMatrix U
  let Q := C.mapMatrix V
  let R := C.mapMatrix B
  let X := Matrix.scalar I (Polynomial.X : Polynomial ℝ)
  have hPQ : P * Q = 1 := by
    change C.mapMatrix U * C.mapMatrix V = 1
    rw [← map_mul, hUV, map_one]
  have hcomm : X * P = P * X := by
    exact (Matrix.scalar_commute _ Polynomial.commute_X P).eq
  have hmap : C.mapMatrix (U * B * V) = P * R * Q := by
    simp [P, R, Q, RingHom.mapMatrix_apply, Matrix.map_mul]
  change (X - C.mapMatrix (U * B * V)).det = (X - R).det
  rw [hmap]
  calc
    (X - P * R * Q).det = (X * P * Q - P * R * Q).det := by
      rw [Matrix.mul_assoc X, hPQ, Matrix.mul_one]
    _ = (P * (X - R) * Q).det := by
      rw [hcomm, Matrix.mul_sub, Matrix.sub_mul]
    _ = P.det * (X - R).det * Q.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (P.det * Q.det) * (X - R).det := by ring
    _ = (X - R).det := by rw [← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]



theorem orderedMatrixEigenvalues_charpoly {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    rootProduct (orderedMatrixEigenvalues hA) = A.charpoly := by
  classical
  obtain ⟨U,hU,_,hM⟩ := real_orthogonal_eigenbasis hA
  have hch : A.charpoly = (diagonal hA.eigenvalues).charpoly :=
    (congrArg Matrix.charpoly hM).trans (charpoly_conjugate_finite U Uᵀ _ hU)
  rw [hch]
  let e := Fintype.equivFin I
  let l : List ℝ := List.ofFn (fun i => hA.eigenvalues (e.symm i))
  have hp : (orderedMatrixEigenvalues hA).Perm l := List.perm_insertionSort _ _
  have hprod : rootProduct (orderedMatrixEigenvalues hA) = rootProduct l :=
    (hp.map _).prod_eq
  rw [hprod]
  have hm : (diagonal hA.eigenvalues).charmatrix =
      diagonal (fun i => X - C (hA.eigenvalues i)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.charmatrix_apply]
    · simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,h]
  rw [Matrix.charpoly,hm,Matrix.det_diagonal]
  simp only [rootProduct,l,List.map_ofFn,Fin.prod_ofFn,Function.comp_apply]
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

theorem orderedMatrixEigenvalues_eq_of_charpoly {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) :
    orderedMatrixEigenvalues hA = orderedMatrixEigenvalues hB := by
  apply ordered_roots_unique (orderedMatrixEigenvalues_sorted hA) (orderedMatrixEigenvalues_sorted hB)
  rw [orderedMatrixEigenvalues_charpoly,orderedMatrixEigenvalues_charpoly,h]

theorem orderedMatrixEigenvalues_orthogonal_conj {I : Type} [Fintype I] [DecidableEq I]
    {A U : Matrix I I ℝ} (hA : A.IsHermitian) (hU : U * Uᵀ = 1)
    (hB : (U * A * Uᵀ).IsHermitian) :
    orderedMatrixEigenvalues hB = orderedMatrixEigenvalues hA :=
  orderedMatrixEigenvalues_eq_of_charpoly hB hA (charpoly_conjugate_finite U Uᵀ A hU)

theorem orderedMatrixEigenvalues_blocks {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hM : (Matrix.fromBlocks A 0 0 B).IsHermitian) :
    orderedMatrixEigenvalues hM =
      ((orderedMatrixEigenvalues hA) ++ orderedMatrixEigenvalues hB).insertionSort (· ≥ ·) := by
  apply ordered_roots_unique (orderedMatrixEigenvalues_sorted hM) (List.sorted_insertionSort _ _)
  have hp := List.perm_insertionSort (· ≥ ·)
    ((orderedMatrixEigenvalues hA) ++ orderedMatrixEigenvalues hB)
  have hp' : rootProduct _ = rootProduct _ := (hp.map _).prod_eq
  change rootProduct (((orderedMatrixEigenvalues hA) ++ orderedMatrixEigenvalues hB).insertionSort (· ≥ ·)) =
    rootProduct ((orderedMatrixEigenvalues hA) ++ orderedMatrixEigenvalues hB) at hp'
  rw [orderedMatrixEigenvalues_charpoly, Matrix.charpoly_fromBlocks_zero₂₁,hp']
  change A.charpoly * B.charpoly = rootProduct (_ ++ _)
  simp only [rootProduct,List.map_append,List.prod_append]
  rw [← orderedMatrixEigenvalues_charpoly hA, ← orderedMatrixEigenvalues_charpoly hB]
  rfl

end MultipartiteRigidityLean
