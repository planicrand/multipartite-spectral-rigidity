import Mathlib

/-! Real symmetric matrices have a nonsingular principal block of full
rank. Schur elimination proof, valid also for the zero matrix. -/
namespace MultipartiteRigidityLean.Principal
open Matrix
open scoped Matrix BigOperators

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

def select {N k : ℕ} (f : Fin k → Fin N) : Matrix (Fin N) (Fin k) ℝ :=
  fun i j => if i = f j then 1 else 0

theorem selection_compress {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin k → Fin N) : (select f)ᵀ * A * select f = principal A f := by
  classical
  ext i j
  simp [select,principal,Matrix.mul_apply,Matrix.transpose_apply,ite_mul,mul_ite,
    Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem principal_rank_le {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin k → Fin N) :
    (principal A f).rank ≤ A.rank := by
  rw [← selection_compress]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem exists_full_rank_principal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : Aᵀ = A) :
    ∃ f : Fin A.rank → Fin N, Function.Injective f ∧ (principal A f).det ≠ 0 := by
  classical
  let good (k : ℕ) : Prop := ∃ f : Fin k → Fin N, (principal A f).det ≠ 0
  let S := (Finset.range (N+1)).filter good
  have h0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Fin.elim0, ?_⟩
    simp [Matrix.det_fin_zero]
  have hn : S.Nonempty := ⟨0,h0⟩
  let k := S.max' hn
  have hk := Finset.mem_filter.mp (Finset.max'_mem S hn)
  obtain ⟨f,hf⟩ := hk.2
  have hz (l : ℕ) (hl : k < l) (g : Fin l → Fin N) : (principal A g).det = 0 := by
    by_contra h
    have hi := injective_of_det_ne_zero A g h
    have hlN : l ≤ N := by simpa using Fintype.card_le_of_injective g hi
    have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨g,h⟩⟩
    exact (not_lt_of_ge (Finset.le_max' S l hm)) hl
  have hr := residual_zero A hA f hf (hz (k+1) (by omega)) (hz (k+2) (by omega))
  let U := (A.submatrix id f) * (principal A f)⁻¹
  let V := A.submatrix f id
  have hfac : A = U*V := factor_of_residual_zero A f hr
  have hupper : A.rank ≤ k := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width U)
  have hu : IsUnit (principal A f) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf)
  have hlower : k ≤ A.rank := by
    have := principal_rank_le A f
    rwa [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at this
  have he : A.rank = k := le_antisymm hupper hlower
  rw [he]
  exact ⟨f,injective_of_det_ne_zero A f hf,hf⟩

end MultipartiteRigidityLean.Principal
