import MultipartiteRigidityLean.SchurThreshold

namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

abbrev MixedVertices (L : ℕ) := (Fin 3 × Fin L) ⊕ Unit

def mixedAdj {L : ℕ} (b : Bool) : Adj (MixedVertices L)
  | .inl i, .inl j => decide ((i.1.val = 2 ∧ j.1.val ≠ 2) ∨ (i.1.val ≠ 2 ∧ j.1.val = 2))
  | .inl i, .inr _ => if i.1.val = 0 then true else if i.1.val = 1 then false else b
  | .inr _, .inl i => if i.1.val = 0 then true else if i.1.val = 1 then false else b
  | .inr _, .inr _ => false

private def mixedBasis (L : ℕ) : Matrix (MixedVertices L) (Fin 3) ℝ
  | .inl i, j => if j.val = 0 then 1 else if j.val = 1 then
      (if i.1.val = 0 then 1 else if i.1.val = 1 then -1 else 0) else 0
  | .inr _, j => if j.val = 2 then 1 else 0

private def bitR (b : Bool) : ℝ := if b then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem mixed_gram (L : ℕ) :
    (mixedBasis L)ᵀ * mixedBasis L =
      (!![3*(L:ℝ),0,0; 0,2*(L:ℝ),0; 0,0,1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_three] <;>
    norm_num [mixedBasis,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,
      show (2:Fin 3).val = 2 by decide] <;> ring

set_option maxHeartbeats 2000000 in
private theorem mixed_form (L : ℕ) (b : Bool) :
    (mixedBasis L)ᵀ * matrix (@mixedAdj L b) * mixedBasis L =
      (!![4*(L:ℝ)^2,0,(1+bitR b)*(L:ℝ); 0,0,(L:ℝ); (1+bitR b)*(L:ℝ),(L:ℝ),0]
        : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fin.sum_univ_three] <;>
    norm_num [mixedBasis,mixedAdj,matrix,bitR,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,
      show (2:Fin 3).val = 2 by decide] <;> ring

/-- A singleton that distinguishes two size-L classes in the same part,
in the presence of any third size-L class in another part, forces a
second positive eigenvalue above D. The singleton may or may not join
the third class. -/
theorem mixed_part_tally {N L : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) {D : ℝ} (hD : 0 < D)
    (hL : 64*D < (L:ℝ)) (hbig : 2*D*(D+4) < (L:ℝ))
    (b : Bool) (f : MixedVertices L → Fin N) (hf : Function.Injective f)
    (ha : ∀ i j, A (f i) (f j) = mixedAdj b i j) :
    2 ≤ tally 1 D xs := by
  classical
  let U := coord f
  let E := mixedBasis L
  let p := 4*(L:ℝ)^2 - 3*D*(L:ℝ)
  let β := (1+bitR b)*(L:ℝ)
  have hl : 0 < (L:ℝ) := by linarith
  have hp1 : (L:ℝ)^2 ≤ p := by
    dsimp [p]
    nlinarith only [mul_nonneg (show 0 ≤ (L:ℝ)-D by linarith only [hL,hD]) hl.le]
  have hp : 0 < p := lt_of_lt_of_le (sq_pos_of_pos hl) hp1
  have hβ : β^2/p ≤ 4 := by
    apply (div_le_iff₀ hp).mpr
    cases b <;> dsimp [β,bitR] <;> nlinarith only [hp1,sq_nonneg (L:ℝ)]
  have hd : 0 < 2*D*(L:ℝ) := by positivity
  have hcrit : D+β^2/p < (L:ℝ)^2/(2*D*(L:ℝ)) := by
    apply (lt_div_iff₀ hd).mpr
    have hmul := mul_lt_mul_of_pos_right hbig hl
    have hmul' := mul_le_mul_of_nonneg_right (add_le_add_left hβ D) hd.le
    nlinarith only [hmul,hmul']
  have hU : Uᵀ * U = 1 := by
    ext i j
    simp [U,coord,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
      hf.eq_iff,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  have hA' : Uᵀ * matrix A * U = matrix (mixedAdj b) := by
    rw [coord_compress]
    ext i j
    simp [matrix,Matrix.submatrix_apply,ha]
  have hshift : Uᵀ * (matrix A-D • 1) * U = matrix (mixedAdj b) - D • 1 := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hA',hU]
  apply schur_tally A hA hx (U * E) hp hd hcrit
  calc
    _ = Eᵀ * (Uᵀ * (matrix A-D • 1) * U) * E := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hshift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
      simp only [Matrix.mul_one,Matrix.one_mul]
      rw [mixed_form,mixed_gram]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,p,β] <;> ring

end MultipartiteRigidityLean
