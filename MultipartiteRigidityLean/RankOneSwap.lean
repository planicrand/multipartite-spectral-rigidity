import MultipartiteRigidityLean.MatrixEigenlistBridge

/-! An extra coordinate trades the known rank-one eigenvalue for one extra
copy of the scalar shift, without constructing a basis of the orthogonal complement. -/
namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix

theorem rankOneSwap_charpoly {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (V : Matrix I J ℝ) (W : Matrix J I ℝ)
    (N : Matrix I I ℝ) (hWV : W * V = 1)
    (hNV : N * V = 0) (hWN : W * N = 0) (t a : ℝ) :
    let U := V * W
    let P := 1 - U
    let M := N + t • P + a • U
    M.charpoly * (t • (1 : Matrix J J ℝ)).charpoly =
      (N + t • (1 : Matrix I I ℝ)).charpoly * (a • (1 : Matrix J J ℝ)).charpoly := by
  dsimp only
  let U := V * W
  let P := 1 - U
  let M := N + t • P + a • U
  let L : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks P V W 0
  have hUV : U * V = V := by simp [U, Matrix.mul_assoc,hWV]
  have hWU : W * U = W := by simp [U, ← Matrix.mul_assoc,hWV]
  have hUU : U * U = U := by
    change U * (V * W) = _
    rw [← Matrix.mul_assoc, hUV]
  have hPP : P * P = P := by
    simp [P, Matrix.sub_mul, Matrix.mul_sub, hUU]
  have hPV : P * V = 0 := by simp [P, Matrix.sub_mul,hUV]
  have hWP : W * P = 0 := by simp [P, Matrix.mul_sub,hWU]
  have hPU : P * U = 0 := by simp [P, Matrix.sub_mul,hUU]
  have hPN : P * N = N := by simp [P, U, Matrix.sub_mul, Matrix.mul_assoc,hWN]
  have hNP : N * P = N := by simp [P,U,Matrix.mul_sub, ← Matrix.mul_assoc,hNV]
  have hL : L * L = 1 := by
    unfold L
    simp only [Matrix.fromBlocks_multiply, hPP, hPV,hWP,hWV,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h : P + V * W = 1 := by unfold P U; abel
    rw [h]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  have hPM : P * M = N + t • P := by
    simp [M, Matrix.mul_add, Matrix.mul_smul,hPP,hPU,hPN]
  have hWM : W * M = a • W := by
    simp [M, Matrix.mul_add, Matrix.mul_smul,hWP,hWU,hWN]
  let A := Matrix.fromBlocks M 0 0 (t • (1 : Matrix J J ℝ))
  have hconj : L * A * L = Matrix.fromBlocks (N + t • (1 : Matrix I I ℝ)) 0 0 (a • (1 : Matrix J J ℝ)) := by
    unfold L A
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hPM,hWM, Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hPP,hPV,hNV,hWP,hWV,hNP,
      smul_zero,zero_add,add_zero]
    have h : P + V * W = 1 := by unfold P U; abel
    rw [add_assoc, ← smul_add, h]
  have hh := (congrArg Matrix.charpoly hconj).symm.trans (charpoly_conjugate_finite L L A hL)
  unfold A at hh
  rw [Matrix.charpoly_fromBlocks_zero₂₁,Matrix.charpoly_fromBlocks_zero₂₁] at hh
  exact hh.symm

theorem rootProduct_append (a b : List ℝ) :
    rootProduct (a ++ b) = rootProduct a * rootProduct b := by
  simp [rootProduct]

theorem zero_mem_of_rootProduct_eval_zero (xs : List ℝ)
    (h : (rootProduct xs).eval 0 = 0) : (0:ℝ) ∈ xs := by
  induction xs with
  | nil => simp [rootProduct] at h
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs by rfl, rootProduct_append] at h
    simp only [Polynomial.eval_mul, rootProduct, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, mul_eq_zero, neg_eq_zero] at h
    exact List.mem_cons.mpr (h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (ih h)))

theorem rootProduct_shift_matrix {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (t : ℝ) :
    rootProduct ((orderedMatrixEigenvalues hA).map (· + t)) =
      (A + t • (1 : Matrix I I ℝ)).charpoly := by
  classical
  obtain ⟨U,hU,_,hM⟩ := real_orthogonal_eigenbasis hA
  let d : I → ℝ := fun i => hA.eigenvalues i + t
  have hdiag : Matrix.diagonal d = Matrix.diagonal hA.eigenvalues + t • (1 : Matrix I I ℝ) := by
    ext i j
    by_cases h : i=j <;> simp [d, Matrix.diagonal_apply,Matrix.one_apply,h]
  have h₁ : A + t • (1 : Matrix I I ℝ) = U * Matrix.diagonal d * Uᵀ := by
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one,hU, ← hM]
  rw [h₁,charpoly_conjugate_finite _ _ _ hU]
  let e := Fintype.equivFin I
  let l : List ℝ := List.ofFn fun i => hA.eigenvalues (e.symm i)
  have hp : (orderedMatrixEigenvalues hA).Perm l := List.perm_insertionSort _ _
  have hprod : rootProduct ((orderedMatrixEigenvalues hA).map (· + t)) =
      rootProduct (l.map (· + t)) := ((hp.map _).map _).prod_eq
  rw [hprod]
  have hm : (Matrix.diagonal d).charmatrix =
      Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (d i)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.charmatrix_apply]
    · simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,h]
  rw [Matrix.charpoly,hm,Matrix.det_diagonal]
  simp only [rootProduct,l,List.map_ofFn,Fin.prod_ofFn,Function.comp_apply]
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

theorem charpoly_fin_one_smul (t : ℝ) :
    (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = Polynomial.X - Polynomial.C t := by
  rw [Matrix.charpoly,Matrix.det_fin_one]
  simp [Matrix.charmatrix_apply,Matrix.one_apply]

theorem rankOneSwap_zero_mem {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I (Fin 1) ℝ) (W : Matrix (Fin 1) I ℝ) {N : Matrix I I ℝ}
    (hN : N.IsHermitian) (hWV : W*V=1) (hNV : N*V=0) (hWN : W*N=0) :
    (0:ℝ) ∈ orderedMatrixEigenvalues hN := by
  apply zero_mem_of_rootProduct_eval_zero
  rw [orderedMatrixEigenvalues_charpoly]
  have h := rankOneSwap_charpoly V W N hWV hNV hWN 0 1
  change (N + (0:ℝ) • (1-V*W) + (1:ℝ) • (V*W)).charpoly *
      ((0:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly =
    (N + (0:ℝ) • (1 : Matrix I I ℝ)).charpoly *
      ((1:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly at h
  rw [charpoly_fin_one_smul,charpoly_fin_one_smul] at h
  simp only [zero_smul,one_smul,add_zero] at h
  have e := congrArg (Polynomial.eval (0:ℝ)) h
  simp at e
  exact e

theorem rankOneSwap_rootProduct {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I (Fin 1) ℝ) (W : Matrix (Fin 1) I ℝ) {N : Matrix I I ℝ}
    (hN : N.IsHermitian) (hWV : W*V=1) (hNV : N*V=0) (hWN : W*N=0)
    (t a : ℝ) :
    let U := V*W
    let P := 1-U
    let M := N+t • P+a • U
    rootProduct (a :: ((orderedMatrixEigenvalues hN).erase 0).map (· + t)) =
      M.charpoly := by
  classical
  dsimp only
  have hz := rankOneSwap_zero_mem V W hN hWV hNV hWN
  have hp := (List.perm_cons_erase hz).map (· + t)
  have hh : rootProduct ((orderedMatrixEigenvalues hN).map (· + t)) =
      rootProduct (t :: ((orderedMatrixEigenvalues hN).erase 0).map (· + t)) := by
    have := (hp.map fun x => Polynomial.X - Polynomial.C x).prod_eq
    simpa only [rootProduct, List.map_cons,zero_add] using this
  rw [rootProduct_shift_matrix hN] at hh
  have h := rankOneSwap_charpoly V W N hWV hNV hWN t a
  dsimp only at h
  rw [charpoly_fin_one_smul,charpoly_fin_one_smul,hh] at h
  have hfac : Polynomial.X - Polynomial.C t ≠ 0 := Polynomial.X_sub_C_ne_zero t
  apply mul_right_cancel₀ hfac
  rw [h]
  simp only [rootProduct,List.map_cons,List.prod_cons]
  ring

end MultipartiteRigidityLean
