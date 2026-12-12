import Conjecture20.PrincipalSchur

/-! The dimension-theoretic core of one-sided eigenvalue interlacing.
This proof does not assume Cauchy's interlacing theorem. Its statement is
about a diagonal quadratic form and an arbitrary rectangular compression.
The separate bridge from graph spectra to this compression is still open.
Uncompiled proof script. -/
namespace Conjecture20.Compression
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 0

/-- A matrix with more columns than rows has a nonzero kernel vector. -/
theorem exists_kernel_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J ℝ) (h : Fintype.card I < Fintype.card J) :
    ∃ x : J → ℝ, x ≠ 0 ∧ P *ᵥ x = 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hi : Function.Injective P.mulVec := by
    intro x y he
    have hz : P.mulVecLin (x-y) = 0 := by
      rw [map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, he, sub_self]
    by_contra hne
    exact hn (x-y) (sub_ne_zero.mpr hne) (by simpa using hz)
  have hlin := Matrix.mulVec_injective_iff.mp hi
  have hdim := hlin.fintype_card_le_finrank
  have hh : Fintype.card J ≤ Fintype.card I := by simpa using hdim
  omega

private theorem quadratic_diag {I : Type*} [Fintype I] [DecidableEq I]
    (l : I → ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((Matrix.diagonal l) *ᵥ x) = ∑ i, l i * (x i)^2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Restricting a diagonal quadratic form to a subspace cannot increase
its positive index. This is the algebraic core of threshold interlacing. -/
theorem positive_index_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (l : I → ℝ) (m : J → ℝ) (W : Matrix I J ℝ)
    (hW : W.transpose * Matrix.diagonal l * W = Matrix.diagonal m) :
    Fintype.card {j : J // 0 < m j} ≤ Fintype.card {i : I // 0 < l i} := by
  classical
  let Ipos := {i : I // 0 < l i}
  let Jpos := {j : J // 0 < m j}
  let V : Matrix I Jpos ℝ := fun i j => W i j.val
  let P : Matrix Ipos Jpos ℝ := fun i j => V i.val j
  have hV : V.transpose * Matrix.diagonal l * V = Matrix.diagonal (fun j : Jpos => m j.val) := by
    ext j k
    have he := congrArg (fun B : Matrix J J ℝ => B j.val k.val) hW
    by_cases h : j = k
    · subst k
      simpa [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using he
    · have hn : j.val ≠ k.val := fun hh => h (Subtype.ext hh)
      simpa [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,h,hn] using he
  change Fintype.card Jpos ≤ Fintype.card Ipos
  apply le_of_not_gt
  intro hlt
  obtain ⟨x,hx,hPx⟩ := exists_kernel_of_card_lt P hlt
  let z := V *ᵥ x
  have hz (i : I) (hi : 0 < l i) : z i = 0 := by
    exact congrFun hPx (⟨i,hi⟩ : Ipos)
  have hleft : ∑ i : I, l i * (z i)^2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    by_cases hl : 0 < l i
    · simp [hz i hl]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hl) (sq_nonneg _)
  have hx' : ∃ j : Jpos, x j ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hx
    funext j
    exact hn j
  obtain ⟨j,hj⟩ := hx'
  have hright : 0 < ∑ j : Jpos, m j.val * (x j)^2 := by
    have hp : 0 < m j.val * (x j)^2 := mul_pos j.property (sq_pos_of_ne_zero hj)
    exact lt_of_lt_of_le hp (Finset.single_le_sum
      (fun k _ => mul_nonneg k.property.le (sq_nonneg (x k))) (Finset.mem_univ j))
  have hq : ∑ i : I, l i * (z i)^2 = ∑ j : Jpos, m j.val * (x j)^2 := by
    calc
      _ = z ⬝ᵥ (Matrix.diagonal l *ᵥ z) := (quadratic_diag l z).symm
      _ = x ⬝ᵥ ((V.transpose * Matrix.diagonal l * V) *ᵥ x) := by
        symm
        rw [← Matrix.mulVec_mulVec x (V.transpose * Matrix.diagonal l) V,
          ← Matrix.mulVec_mulVec (V *ᵥ x) V.transpose (Matrix.diagonal l),
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = _ := by rw [hV, quadratic_diag]
  linarith

end Conjecture20.Compression
