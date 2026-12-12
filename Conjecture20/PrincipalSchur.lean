import Conjecture20.ShapeQuotient
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Principal-minor extraction without a general matrix rank API.
Uncompiled proof scripts, intended for mathlib v4.19.0. -/
namespace Conjecture20.PrincipalSchur
open Matrix Polynomial
open scoped Matrix BigOperators
set_option maxHeartbeats 0

noncomputable def principal {N k : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) : Matrix (Fin k) (Fin k) ℝ := A.submatrix f f

noncomputable def residual {N k : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  A - (A.submatrix id f) * (principal A f)⁻¹ * (A.submatrix f id)

/-- Repeated vertices cannot produce a nonsingular principal matrix. -/
theorem injective_of_det_ne_zero {N k : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) (h : (principal A f).det ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra hn
  apply h
  apply Matrix.det_zero_of_row_eq hn
  funext l
  simp [principal, Matrix.submatrix_apply, hij]

/-- Symmetry is preserved by elimination of an invertible principal block. -/
theorem residual_symmetric {N k : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) (hA : A.transpose = A) :
    (residual A f).transpose = residual A f := by
  have hsym (i j : Fin N) : A j i = A i j := by
    exact congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) hA
  have hB : (principal A f).transpose = principal A f := by
    ext i j
    exact hsym (f i) (f j)
  have hC : (A.submatrix id f).transpose = A.submatrix f id := by
    ext i j
    exact hsym (f i) j
  have hR : (A.submatrix f id).transpose = A.submatrix id f := by
    ext i j
    exact hsym i (f j)
  unfold residual
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hB, hC, hR, hA, Matrix.mul_assoc]

/-- A 1- or 2-vertex extension can be tested on the residual itself.
The extension map is allowed to have repeats: such determinants vanish. -/
theorem extension_det {N k l : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) (g : Fin l → Fin N)
    (h : (principal A f).det ≠ 0) :
    (principal A (Sum.elim f g ∘ (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).symm)).det =
      (principal A f).det * ((residual A f).submatrix g g).det := by
  classical
  let B := principal A f
  let C := A.submatrix f g
  let R := A.submatrix g f
  let D := A.submatrix g g
  letI : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr h)
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have hm : (principal A (Sum.elim f g ∘ e.symm)).submatrix e e =
      Matrix.fromBlocks B C R D := by
    ext i j
    cases i <;> cases j <;>
      simp [principal, B, C, R, D, Matrix.submatrix_apply, Function.comp_apply]
  have hs : D - R * B⁻¹ * C = (residual A f).submatrix g g := by
    ext i j
    simp [D, R, C, B, residual, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.mul_apply]
  change (principal A (Sum.elim f g ∘ e.symm)).det = _
  rw [← Matrix.det_submatrix_equiv_self e (principal A (Sum.elim f g ∘ e.symm)),
    hm, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hs]

/-- Two consecutive orders of singular extensions force a zero residual.
This is the key Schur-complement step common to both remaining bridges. -/
theorem residual_zero {N k : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = A) (f : Fin k → Fin N)
    (h : (principal A f).det ≠ 0)
    (h1 : ∀ g : Fin (k+1) → Fin N, (principal A g).det = 0)
    (h2 : ∀ g : Fin (k+2) → Fin N, (principal A g).det = 0) :
    residual A f = 0 := by
  classical
  let S := residual A f
  have hd (i : Fin N) : S i i = 0 := by
    let g : Fin 1 → Fin N := fun _ => i
    have he := extension_det A f g h
    rw [h1, Matrix.det_fin_one] at he
    change 0 = (principal A f).det * S i i at he
    exact (mul_eq_zero.mp he.symm).resolve_left h
  have hs (i j : Fin N) : S j i = S i j := by
    exact congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j)
      (residual_symmetric A f hA)
  ext i j
  change S i j = 0
  let g : Fin 2 → Fin N := ![i,j]
  have he := extension_det A f g h
  rw [h2, Matrix.det_fin_two] at he
  change 0 = (principal A f).det *
    (S i i * S j j - S i j * S j i) at he
  have he' := (mul_eq_zero.mp he.symm).resolve_left h
  rw [hd i, hd j, hs i j, zero_mul, zero_sub, neg_eq_zero] at he'
  exact (mul_eq_zero.mp he').elim id id

/-- The residual identity gives an exact rectangular factorization. -/
theorem factor_of_residual_zero {N k : Nat}
    (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin k → Fin N)
    (h : residual A f = 0) :
    A = ((A.submatrix id f) * (principal A f)⁻¹) * (A.submatrix f id) := by
  exact sub_eq_zero.mp h

/-- A maximal nonsingular block of size at most four, when all order-five
and order-six blocks are singular. The empty block is always nonsingular. -/
theorem small_factor {N : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = A)
    (h5 : ∀ f : Fin 5 → Fin N, (principal A f).det = 0)
    (h6 : ∀ f : Fin 6 → Fin N, (principal A f).det = 0) :
    ∃ k : Nat, k ≤ 4 ∧ ∃ U : Matrix (Fin N) (Fin k) ℝ,
      ∃ V : Matrix (Fin k) (Fin N) ℝ, A = U*V := by
  classical
  let good (k : Nat) : Prop := ∃ f : Fin k → Fin N, (principal A f).det ≠ 0
  let T := (Finset.range 5).filter good
  have h0 : 0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨by decide, ?_⟩
    refine ⟨Fin.elim0, ?_⟩
    simp [Matrix.det_fin_zero]
  have hn : T.Nonempty := ⟨0,h0⟩
  let k := T.max' hn
  have hk := Finset.mem_filter.mp (Finset.max'_mem T hn)
  have hk4 : k ≤ 4 := by
    have := Finset.mem_range.mp hk.1
    omega
  obtain ⟨f,hf⟩ := hk.2
  have hz (l : Nat) (hkl : k < l) (hl : l ≤ 6) :
      ∀ g : Fin l → Fin N, (principal A g).det = 0 := by
    intro g
    by_cases hl4 : l ≤ 4
    · by_contra hg
      have hm : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨g,hg⟩⟩
      have hh : l ≤ k := Finset.le_max' T l hm
      omega
    · have he : l=5 ∨ l=6 := by omega
      rcases he with rfl | rfl
      · exact h5 g
      · exact h6 g
  have hS := residual_zero A hA f hf (hz (k+1) (by omega) (by omega))
    (hz (k+2) (by omega) (by omega))
  exact ⟨k,hk4,_,_,factor_of_residual_zero A f hS⟩

/-- Spectral rank of a rectangular factorization, using the characteristic
polynomial identity already provided by ShapeQuotient. -/
theorem rank_le_of_factor {N k : Nat} (A : Adj N) (xs : List ℝ)
    (hx : IsSpectrum A xs) (hk : k ≤ N)
    (U : Matrix (Fin N) (Fin k) ℝ) (V : Matrix (Fin k) (Fin N) ℝ)
    (hUV : adjMatrix A = U*V) : rankOfSpectrum xs ≤ k := by
  classical
  let rs := xs.filter fun x => decide (x ≠ 0)
  have hrl : rs.length ≤ N := by
    simpa [rs,hx.1] using (List.length_filter_le (p := fun x : ℝ => decide (x ≠ 0)) xs)
  have he := hx.2.2.trans (congrArg Matrix.charpoly hUV)
  rw [ShapeQuotient.strip_product, hx.1, ShapeQuotient.rectangular_charpoly U V hk] at he
  change X^(N-rs.length)*rootProduct rs = X^(N-k)*(V*U).charpoly at he
  change rs.length ≤ k
  by_contra hh
  have hlt : k < rs.length := by omega
  have hpow : N-k = (N-rs.length)+(rs.length-k) := by omega
  rw [hpow,pow_add,mul_assoc] at he
  have hp := mul_left_cancel₀ (pow_ne_zero (N-rs.length) X_ne_zero) he
  have hp0 := congrArg (Polynomial.eval 0) hp
  have hnon : (rootProduct rs).eval 0 ≠ 0 :=
    ShapeQuotient.nonzero_constant _ (by simp [rs])
  simp [zero_pow (show rs.length-k ≠ 0 by omega)] at hp0
  exact hnon hp0

/-- Contrapositive of the principal-minor selection statement needed for
close_rank. Unlike the spectral gap itself, this needs no interlacing. -/
theorem rank_small_of_singular_minors {N : Nat} (hN : 4 ≤ N)
    (A : Adj N) (hA : IsSimple A) (xs : List ℝ) (hx : IsSpectrum A xs)
    (h5 : ∀ f : Fin 5 → Fin N, (principal (adjMatrix A) f).det = 0)
    (h6 : ∀ f : Fin 6 → Fin N, (principal (adjMatrix A) f).det = 0) :
    rankOfSpectrum xs ≤ 4 := by
  have hsym : (adjMatrix A).transpose = adjMatrix A := by
    ext i j
    simp [Matrix.transpose_apply, adjMatrix, hA.1 j i]
  obtain ⟨k,hk,U,V,h⟩ := small_factor (adjMatrix A) hsym h5 h6
  exact (rank_le_of_factor A xs hx (hk.trans hN) U V h).trans hk

end Conjecture20.PrincipalSchur
