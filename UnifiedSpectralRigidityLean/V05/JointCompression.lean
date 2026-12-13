import UnifiedSpectralRigidityLean.V05.JointSupport
import MultipartiteRigidityLean.GroupedSpectrum

/-! Exact finite-dimensional compression for the joint limit. The only
large multiplicity is removed before any asymptotic perturbation estimates. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped BigOperators Matrix

section FiberCompression
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def fiberSize (g : I → J) (j : J) : ℕ :=
  (Finset.univ.filter fun i => g i = j).card

theorem fiberSize_pos (g : I → J) (hg : Function.Surjective g) (j : J) :
    0 < fiberSize g j := by
  obtain ⟨i,hi⟩ := hg j
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

noncomputable def fiberWeight (g : I → J) (i : I) : ℝ :=
  (Real.sqrt (fiberSize g (g i) : ℝ))⁻¹

noncomputable def fiberRep (g : I → J) (hg : Function.Surjective g) (j : J) : I :=
  Classical.choose (hg j)

theorem fiberRep_spec (g : I → J) (hg : Function.Surjective g) (j : J) :
    g (fiberRep g hg j) = j := Classical.choose_spec (hg j)

theorem fiberWeight_normalized (g : I → J) (hg : Function.Surjective g) (j : J) :
    (∑ i, if g i = j then (fiberWeight g i)^2 else 0) = 1 := by
  classical
  have hpos : 0 < (fiberSize g j : ℝ) := by exact_mod_cast fiberSize_pos g hg j
  have he (i : I) : (if g i = j then (fiberWeight g i)^2 else 0) =
      if g i = j then (fiberSize g j : ℝ)⁻¹ else 0 := by
    by_cases hi : g i = j
    · simp [fiberWeight,hi,inv_pow,Real.sq_sqrt hpos.le]
    · simp [hi]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (fiberSize g j : ℝ) * (fiberSize g j : ℝ)⁻¹ = 1
  exact mul_inv_cancel₀ hpos.ne'

/-- The compression is the symmetric quotient of a matrix constant on each
pair of fibres. This definition is valid even for unequal fibre sizes. -/
noncomputable def fiberCompress (g : I → J) (hg : Function.Surjective g)
    (A : Matrix I I ℝ) : Matrix J J ℝ :=
  fun j k => Real.sqrt (fiberSize g j : ℝ) *
    A (fiberRep g hg j) (fiberRep g hg k) * Real.sqrt (fiberSize g k : ℝ)

theorem fiberCompress_hermitian (g : I → J) (hg : Function.Surjective g)
    {A : Matrix I I ℝ} (hA : A.IsHermitian) : (fiberCompress g hg A).IsHermitian := by
  have ht := (real_isHermitian_iff_transpose _).1 hA
  apply (real_isHermitian_iff_transpose _).2
  ext j k
  have hs : A (fiberRep g hg k) (fiberRep g hg j) =
      A (fiberRep g hg j) (fiberRep g hg k) :=
    congrFun (congrFun ht (fiberRep g hg j)) (fiberRep g hg k)
  simp only [Matrix.transpose_apply,fiberCompress,hs]
  ring

theorem fiberCompress_factor (g : I → J) (hg : Function.Surjective g)
    (A : Matrix I I ℝ)
    (hc : ∀ i i' j j', g i = g i' → g j = g j' → A i j = A i' j') :
    A = Matrix.of (fun i j => fiberWeight g i * (fiberCompress g hg A) (g i) (g j) * fiberWeight g j) := by
  ext i j
  have hi : Real.sqrt (fiberSize g (g i) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast fiberSize_pos g hg (g i))).ne'
  have hj : Real.sqrt (fiberSize g (g j) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast fiberSize_pos g hg (g j))).ne'
  have he := hc i (fiberRep g hg (g i)) j (fiberRep g hg (g j))
    (fiberRep_spec g hg (g i)).symm (fiberRep_spec g hg (g j)).symm
  change A i j = _
  rw [he]
  unfold fiberWeight fiberCompress
  field_simp [hi,hj] <;> ring

theorem fiberCompress_charpoly (g : I → J) (hg : Function.Surjective g)
    (A : Matrix I I ℝ)
    (hc : ∀ i i' j j', g i = g i' → g j = g j' → A i j = A i' j') :
    A.charpoly = X^(Fintype.card I-Fintype.card J) * (fiberCompress g hg A).charpoly := by
  have hk := Fintype.card_le_of_surjective g hg
  have h := groupedSpectrum_charpoly g (fiberWeight g) (fiberCompress g hg A)
    (fiberWeight_normalized g hg) hk
  rw [← fiberCompress_factor g hg A hc] at h
  exact h
end FiberCompression

/-- Active parts, one aggregate of all inactive parts, and exceptional vertices. -/
abbrev JointIndex {r : ℕ} (T : Template r) :=
  ({i : Fin r // i ∈ activeParts T} ⊕ Unit) ⊕ Fin T.exc

noncomputable def jointGroup {r : ℕ} (T : Template r) : Classes T → JointIndex T := by
  classical
  exact fun i => match i with
    | .inl a => if h : a ∈ activeParts T then .inl (.inl ⟨a,h⟩) else .inl (.inr ())
    | .inr x => .inr x

theorem jointGroup_surjective {r : ℕ} (T : Template r)
    (h : ∃ a : Fin r, a ∉ activeParts T) : Function.Surjective (jointGroup T) := by
  classical
  rintro ((a|u)|x)
  · exact ⟨.inl a.val,by simp [jointGroup,a.property]⟩
  · obtain ⟨a,ha⟩ := h
    exact ⟨.inl a,by cases u; simp [jointGroup,ha]⟩
  · exact ⟨.inr x,rfl⟩

theorem jointGroup_equal_cases {r : ℕ} (T : Template r) {i j : Classes T}
    (h : jointGroup T i = jointGroup T j) :
    i = j ∨ ∃ a b : Fin r, i = .inl a ∧ j = .inl b ∧
      a ∉ activeParts T ∧ b ∉ activeParts T := by
  classical
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      by_cases ha : a ∈ activeParts T <;> by_cases hb : b ∈ activeParts T
      · left
        have he : a = b := by simpa [jointGroup,ha,hb] using h
        exact congrArg Sum.inl he
      · simp [jointGroup,ha,hb] at h
      · simp [jointGroup,ha,hb] at h
      · exact Or.inr ⟨a,b,rfl,rfl,ha,hb⟩
    | inr b =>
      by_cases ha : a ∈ activeParts T <;> simp [jointGroup,ha] at h
  | inr a =>
    cases j with
    | inl b => by_cases hb : b ∈ activeParts T <;> simp [jointGroup,hb] at h
    | inr b =>
      left
      simpa [jointGroup] using h

noncomputable def shiftedQ {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Classes T) (Classes T) ℝ :=
  exactQuotient T n + (n:ℝ) • 1

theorem shiftedQ_hermitian {r : ℕ} (T : Template r) (n : ℕ) : (shiftedQ T n).IsHermitian := by
  have ht := (real_isHermitian_iff_transpose _).1 (exactQuotient_hermitian T n)
  apply (real_isHermitian_iff_transpose _).2
  simp [shiftedQ,Matrix.transpose_add,Matrix.transpose_smul,ht]

/-- Every inactive column of the shifted quotient is identical. Crucially
this includes the diagonal entry, since the shift is exactly n. -/
theorem shiftedQ_inactive_column {r n : ℕ} (T : Template r) {a : Fin r}
    (ha : a ∉ activeParts T) (i : Classes T) :
    shiftedQ T n i (.inl a) =
      match i with
      | .inl b => Real.sqrt (partSize T n b : ℝ) * Real.sqrt (n:ℝ)
      | .inr x => (if dense T x then 1 else 0) * Real.sqrt (n:ℝ) := by
  classical
  cases i with
  | inl b =>
    by_cases hb : b = a
    · subst b
      simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
        multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,inactive_size T ha,
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
    · simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
        multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,hb,inactive_size T ha]
  | inr x =>
    simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
      multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,inactive_size T ha,
      (inactive_data T ha).2 x]

theorem shiftedQ_fiber_constant {r n : ℕ} (T : Template r) :
    ∀ i i' j j' : Classes T, jointGroup T i = jointGroup T i' →
      jointGroup T j = jointGroup T j' → shiftedQ T n i j = shiftedQ T n i' j' := by
  have hcol (i j j' : Classes T) (h : jointGroup T j = jointGroup T j') :
      shiftedQ T n i j = shiftedQ T n i j' := by
    rcases jointGroup_equal_cases T h with he | ⟨a,b,ha,hb,ha',hb'⟩
    · rw [he]
    · rw [ha,hb,shiftedQ_inactive_column T ha',shiftedQ_inactive_column T hb']
  have ht := (real_isHermitian_iff_transpose _).1 (shiftedQ_hermitian T n)
  have hs (i j : Classes T) : shiftedQ T n i j = shiftedQ T n j i :=
    (congrFun (congrFun ht i) j).symm
  intro i i' j j' hi hj
  calc
    _ = shiftedQ T n i j' := hcol i j j' hj
    _ = shiftedQ T n j' i := hs i j'
    _ = shiftedQ T n j' i' := hcol j' i i' hi
    _ = _ := hs j' i'

noncomputable def compressedQ {r : ℕ} (T : Template r) (n : ℕ)
    (h : ∃ a : Fin r, a ∉ activeParts T) : Matrix (JointIndex T) (JointIndex T) ℝ :=
  fiberCompress (jointGroup T) (jointGroup_surjective T h) (shiftedQ T n) - (n:ℝ) • 1

theorem compressedQ_hermitian {r : ℕ} (T : Template r) (n : ℕ)
    (h : ∃ a : Fin r, a ∉ activeParts T) : (compressedQ T n h).IsHermitian := by
  have ht := (real_isHermitian_iff_transpose _).1
    (fiberCompress_hermitian (jointGroup T) (jointGroup_surjective T h) (shiftedQ_hermitian T n))
  apply (real_isHermitian_iff_transpose _).2
  simp [compressedQ,Matrix.transpose_sub,Matrix.transpose_smul,ht]

/-- Exact removal of all r-m-1 inactive contrast eigenvalues at -n. -/
theorem compressedQ_charpoly {r : ℕ} (T : Template r) (n : ℕ)
    (h : ∃ a : Fin r, a ∉ activeParts T) :
    (exactQuotient T n).charpoly =
      (X-C (-(n:ℝ)))^(r-(activeParts T).card-1) * (compressedQ T n h).charpoly := by
  have hf := fiberCompress_charpoly (jointGroup T) (jointGroup_surjective T h)
    (shiftedQ T n) (shiftedQ_fiber_constant T)
  have hcard : Fintype.card (Classes T)-Fintype.card (JointIndex T) = r-(activeParts T).card-1 := by
    simp only [Classes,JointIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
      Fintype.card_coe]
    omega
  rw [hcard] at hf
  have he : compressedQ T n h + (n:ℝ) • 1 =
      fiberCompress (jointGroup T) (jointGroup_surjective T h) (shiftedQ T n) := by
    simp [compressedQ]
  apply groupedSpectrum_unshift (exactQuotient_hermitian T n) (compressedQ_hermitian T n h)
  rw [he]
  exact hf

theorem compressedQ_dim {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    Fintype.card (JointIndex T) ≤ C*C+2*C+1 := by
  have ha := activeParts_card_le T hb
  have he := hb.1
  simp only [JointIndex,Fintype.card_sum,Fintype.card_coe,Fintype.card_unit,Fintype.card_fin]
  omega

theorem inactive_exists_of_large_r {r C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hr : C+C*C < r) : ∃ a : Fin r, a ∉ activeParts T := by
  classical
  by_contra! h
  have he : activeParts T = Finset.univ := Finset.eq_univ_of_forall h
  have hc := activeParts_card_le T hb
  rw [he,Finset.card_univ,Fintype.card_fin] at hc
  omega

end UnifiedSpectralRigidityLean.V05
