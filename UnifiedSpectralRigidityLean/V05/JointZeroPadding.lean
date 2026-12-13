import UnifiedSpectralRigidityLean.V05.JointCompression

/-! Removing zero rows of the limiting T block is exact, so growing r does
not multiply the spectral-cost error. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped Matrix BigOperators

section Support
variable {I : Type} [Fintype I] [DecidableEq I]

def supportEmbedding (s : Finset I) : Matrix I {i : I // i ∈ s} ℝ :=
  fun i j => if i = j.val then 1 else 0

theorem supportEmbedding_orthogonal (s : Finset I) :
    (supportEmbedding s)ᵀ * supportEmbedding s = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,supportEmbedding,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp [ite_mul,Finset.sum_ite_eq']
  · have hv : i.val ≠ j.val := fun he => h (Subtype.ext he)
    simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k=i.val
    · subst k
      simp [hv]
    · simp [hk]

def restrictMatrix (s : Finset I) (A : Matrix I I ℝ) :
    Matrix {i : I // i ∈ s} {i : I // i ∈ s} ℝ :=
  fun i j => A i.val j.val

private theorem supportEmbedding_mul_entry (s : Finset I)
    (B : Matrix {i : I // i ∈ s} {i : I // i ∈ s} ℝ) (i : I) (j : {i : I // i ∈ s}) :
    (supportEmbedding s * B) i j = if hi : i ∈ s then B ⟨i,hi⟩ j else 0 := by
  classical
  by_cases hi : i ∈ s
  · rw [dif_pos hi]
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i,hi⟩ : {i : I // i ∈ s})]
    · simp [supportEmbedding]
    · intro k _ hk
      have hv : i ≠ k.val := fun he => hk (Subtype.ext he.symm)
      simp [supportEmbedding,hv]
    · simp
  · rw [dif_neg hi,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hv : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
    simp [supportEmbedding,hv]

theorem supportEmbedding_factor (s : Finset I) (A : Matrix I I ℝ)
    (hr : ∀ i ∉ s, ∀ j, A i j = 0) (hc : ∀ j ∉ s, ∀ i, A i j = 0) :
    supportEmbedding s * restrictMatrix s A * (supportEmbedding s)ᵀ = A := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ s
  · simp only [supportEmbedding_mul_entry, dif_pos hi,Matrix.transpose_apply, supportEmbedding]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single (⟨j,hj⟩ : {i : I // i ∈ s})]
      · simp [restrictMatrix]
      · intro k _ hk
        have hv : j ≠ k.val := fun he => hk (Subtype.ext he.symm)
        simp [hv]
      · simp
    · rw [hc j hj i]
      apply Finset.sum_eq_zero
      intro k _
      have hv : j ≠ k.val := fun he => hj (he.symm ▸ k.property)
      simp [hv]
  · simp [supportEmbedding_mul_entry,hi,hr i hi j]

theorem restrictMatrix_charpoly (s : Finset I) (A : Matrix I I ℝ)
    (hr : ∀ i ∉ s, ∀ j, A i j = 0) (hc : ∀ j ∉ s, ∀ i, A i j = 0) :
    A.charpoly = X^(Fintype.card I-s.card) * (restrictMatrix s A).charpoly := by
  let E := supportEmbedding s
  let B := restrictMatrix s A
  have hk : Fintype.card {i : I // i ∈ s} ≤ Fintype.card I :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hA : E*B*Eᵀ = A := supportEmbedding_factor s A hr hc
  conv_lhs => rw [← hA]
  rw [rectangular_charpoly _ _ hk,← Matrix.mul_assoc,supportEmbedding_orthogonal,Matrix.one_mul,Fintype.card_coe]
end Support

def realJointT {r : ℕ} (T : Template r) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => (jointT T i j : ℝ)

theorem jointT_inactive_row {r : ℕ} (T : Template r) {i : Fin r}
    (hi : i ∉ activeParts T) (j : Fin r) : jointT T i j = 0 := by
  have h : T.offset i = 0 ∧ ∀ x, signedIncidence T i x = 0 := by
    simpa [activeParts,not_or,not_exists] using hi
  simp [jointT,Matrix.diagonal_apply,Matrix.mul_apply,Matrix.transpose_apply,h.1,h.2]

theorem jointT_restrict_charpoly {r : ℕ} (T : Template r) :
    (realJointT T).charpoly = X^(r-(activeParts T).card) *
      (restrictMatrix (activeParts T) (realJointT T)).charpoly := by
  have hr (i : Fin r) (hi : i ∉ activeParts T) (j : Fin r) : realJointT T i j = 0 := by
    simp [realJointT,jointT_inactive_row T hi j]
  have hc (j : Fin r) (hj : j ∉ activeParts T) (i : Fin r) : realJointT T i j = 0 := by
    rw [realJointT,jointT_symm T i j,jointT_inactive_row T hj i,Int.cast_zero]
  simpa using restrictMatrix_charpoly (activeParts T) (realJointT T) hr hc

end UnifiedSpectralRigidityLean.V05
