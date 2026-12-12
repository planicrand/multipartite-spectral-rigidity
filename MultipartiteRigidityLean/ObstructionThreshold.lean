import MultipartiteRigidityLean.MultipartiteCriterion
import MultipartiteRigidityLean.Spectrum

namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

/-- A positive diagonal compression gives a lower bound on the number of
eigenvalues strictly above q. The columns do not need to be orthonormal. -/
theorem tally_lower_of_diag_compression {N m : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) (q : ℝ)
    (W : Matrix (Fin N) (Fin m) ℝ) (d : Fin m → ℝ)
    (hp : ∀ i, 0 < d i) (he : Wᵀ * (matrix A - q • 1) * W = Matrix.diagonal d) :
    m ≤ tally 1 q xs := by
  classical
  obtain ⟨U,l,hU,_,hM,hlist⟩ := spectrum_diagonal A hA xs hx
  have hdiag : Matrix.diagonal (fun i => l i-q) =
      Matrix.diagonal l - q • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  have hshift : matrix A - q • 1 = U * Matrix.diagonal (fun i => l i-q) * Uᵀ := by
    rw [hdiag,hM,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hU]
  rw [hshift] at he
  let V := Uᵀ * W
  have hV : Vᵀ * Matrix.diagonal (fun i => l i-q) * V = Matrix.diagonal d := by
    simpa only [V,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] using he
  have hc := Compression.positive_index_le _ _ V hV
  rw [show Fintype.card {i : Fin N // 0 < l i-q} = tally 1 q (List.ofFn l) by
    simpa only [one_mul] using card_tally l 1 q, tally_perm 1 q hlist] at hc
  let e : {i : Fin m // 0 < d i} ≃ Fin m :=
    ⟨Subtype.val,fun i => ⟨i,hp i⟩,fun i => Subtype.ext rfl,fun _ => rfl⟩
  rwa [Fintype.card_congr e,Fintype.card_fin] at hc

theorem obstruction_simple (a b : Bool) : IsSimple (obstruction a b) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

private def specBasis (a b : Bool) : Matrix (Fin 4) (Fin 2) ℝ :=
  let x : Fin 4 → ℝ := fun i => if i.val < 2 then 1 else 0
  let y : Fin 4 → ℝ := fun i => if i.val = 2 then 2 else if i.val = 3 then 1 else 0
  let s : ℝ := (if a then 1 else 0) + (if b then 1 else 0)
  fun i j => if j.val = 0 then x i else 63*y i - 32*s*x i

private noncomputable def specDiag (a b : Bool) : Fin 2 → ℝ :=
  let s : ℝ := (if a then 1 else 0) + (if b then 1 else 0)
  fun j => if j.val = 0 then 63/32 else 63^2*(251/64)-63*32*s^2

private theorem specDiag_pos (a b : Bool) (j : Fin 2) : 0 < specDiag a b j := by
  fin_cases j <;> cases a <;> cases b <;> norm_num [specDiag]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2200000 in
private theorem obstruction_compression (a b : Bool) :
    (specBasis a b)ᵀ * (matrix (obstruction a b) - (1/64:ℝ) • 1) * specBasis a b =
      Matrix.diagonal (specDiag a b) := by
  have hn02 : (2:Fin 4) ≠ 0 := by decide
  have hn12 : (2:Fin 4) ≠ 1 := by decide
  have hn03 : (3:Fin 4) ≠ 0 := by decide
  have hn13 : (3:Fin 4) ≠ 1 := by decide
  have hn23 : (3:Fin 4) ≠ 2 := by decide
  have hval3 : (3:Fin 4).val = 3 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [Matrix.mul_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_four,specBasis,specDiag,matrix,obstruction,
      hval3,hn02,hn12,hn03,hn13,hn23,Ne.symm hn02,Ne.symm hn12,Ne.symm hn03,Ne.symm hn13,Ne.symm hn23]

theorem obstruction_positive_threshold (a b : Bool) {xs : List ℝ}
    (hx : IsSpectrum (obstruction a b) xs) :
    2 ≤ tally 1 (1/64) xs :=
  tally_lower_of_diag_compression (obstruction a b) (obstruction_simple a b) hx
    (1/64) (specBasis a b) (specDiag a b) (specDiag_pos a b) (obstruction_compression a b)

def coord {N : ℕ} {J : Type} (f : J → Fin N) : Matrix (Fin N) J ℝ :=
  fun v j => if v=f j then 1 else 0

theorem coord_compress {N : ℕ} {J : Type} [Fintype J] (f : J → Fin N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (coord f)ᵀ*A*coord f = A.submatrix f f := by
  classical
  ext i j
  simp [coord,Matrix.mul_apply,Matrix.transpose_apply,ite_mul,mul_ite,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Matrix.submatrix_apply]

private def copies (m L : ℕ) : Matrix (Fin m × Fin L) (Fin m) ℝ :=
  fun x j => if x.1=j then 1 else 0

private theorem copies_orthogonal (m L : ℕ) :
    (copies m L)ᵀ * copies m L = (L:ℝ) • 1 := by
  classical
  ext i j
  simp only [copies,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : i=j
  · simp [h]
  · simp [h,Ne.symm h]

private def liftB {m L : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin L) (Fin m × Fin L) ℝ := Matrix.of fun i j => B i.1 j.1

private theorem copies_compress {m L : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (copies m L)ᵀ * liftB (L:=L) B * copies m L =
      ((L:ℝ)^2) • B := by
  classical
  let M := liftB (L:=L) B
  have h (i : Fin m × Fin L) (j : Fin m) :
      (M*copies m L) i j = (L:ℝ)*B i.1 j := by
    simp only [Matrix.mul_apply,M,liftB,Matrix.of_apply,copies,Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq', Finset.mem_univ,if_true]
  ext i j
  change (((copies m L)ᵀ*M)*copies m L) i j = _
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [h,copies,Matrix.transpose_apply,ite_mul,one_mul,zero_mul,
    Fintype.sum_prod_type,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- Selecting L copies of each vertex of one obstruction forces a second
positive eigenvalue strictly exceeding L/64 in the ambient graph. -/
theorem blowup_obstruction_threshold {N L : ℕ} (hl : 0 < L) (A : Adj (Fin N))
    (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs) (a b : Bool)
    (f : Fin 4 × Fin L → Fin N) (hf : Function.Injective f)
    (hfA : ∀ i j, A (f i) (f j) = obstruction a b i.1 j.1) :
    2 ≤ tally 1 ((L:ℝ)/64) xs := by
  let U := coord f
  let E := copies 4 L
  let B := matrix (obstruction a b)
  let q : ℝ := (L:ℝ)/64
  have hU : Uᵀ * U = 1 := by
    classical
    ext i j
    simp [U,coord,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
      hf.eq_iff,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  have hA' : Uᵀ * matrix A * U = liftB (L:=L) B := by
    rw [coord_compress]
    ext i j
    simp [matrix,B,liftB,Matrix.submatrix_apply,hfA]
  have hshift : Uᵀ * (matrix A-q • 1) * U =
      liftB (L:=L) B - q • 1 := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hA',hU]
  have hcomp : (U*E)ᵀ * (matrix A-q • 1) * (U*E) =
      ((L:ℝ)^2) • (B-(1/64:ℝ) • 1) := by
    calc
      _ = Eᵀ * (Uᵀ * (matrix A-q • 1) * U) * E := by simp [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [hshift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
        simp only [Matrix.mul_one,Matrix.one_mul]
        rw [copies_compress,copies_orthogonal]
        ext i j
        simp [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,q]
        ring
  let W := U*E*specBasis a b
  apply tally_lower_of_diag_compression A hA hx q W (fun i => (L:ℝ)^2*specDiag a b i)
  · intro i
    exact mul_pos (sq_pos_of_pos (by exact_mod_cast hl)) (specDiag_pos a b i)
  · calc
      _ = (specBasis a b)ᵀ * ((U*E)ᵀ * (matrix A-q • 1) * (U*E)) * specBasis a b := by
        simp [W,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [hcomp,Matrix.mul_smul,Matrix.smul_mul,obstruction_compression]
        ext i j
        by_cases h : i=j <;> simp [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,h]

end MultipartiteRigidityLean
