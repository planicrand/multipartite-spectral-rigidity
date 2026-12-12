import MultipartiteRigidityLean.DistanceLimits
import MultipartiteRigidityLean.GroupedSpectrum
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped Matrix BigOperators

noncomputable abbrev rationalField : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

def RationalEntries {I J : Type} (A : Matrix I J ℝ) : Prop :=
  ∀ i j, A i j ∈ rationalField

theorem RationalEntries.mul {I J K : Type} [Fintype J]
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} (ha : RationalEntries A) (hb : RationalEntries B) :
    RationalEntries (A*B) := fun i k => by
      rw [Matrix.mul_apply]
      exact rationalField.sum_mem (fun j _ => rationalField.mul_mem (ha i j) (hb j k))

theorem RationalEntries.add {I J : Type} {A B : Matrix I J ℝ}
    (ha : RationalEntries A) (hb : RationalEntries B) : RationalEntries (A+B) :=
  fun i j => rationalField.add_mem (ha i j) (hb i j)

theorem RationalEntries.sub {I J : Type} {A B : Matrix I J ℝ}
    (ha : RationalEntries A) (hb : RationalEntries B) : RationalEntries (A-B) :=
  fun i j => rationalField.sub_mem (ha i j) (hb i j)

theorem RationalEntries.neg {I J : Type} {A : Matrix I J ℝ}
    (ha : RationalEntries A) : RationalEntries (-A) := fun i j => rationalField.neg_mem (ha i j)

theorem RationalEntries.transpose {I J : Type} {A : Matrix I J ℝ}
    (ha : RationalEntries A) : RationalEntries Aᵀ := fun i j => ha j i

theorem RationalEntries.smul {I J : Type} {A : Matrix I J ℝ} {t : ℝ}
    (ht : t ∈ rationalField) (ha : RationalEntries A) : RationalEntries (t • A) :=
  fun i j => rationalField.mul_mem ht (ha i j)

theorem rationalEntries_one {I : Type} [DecidableEq I] :
    RationalEntries (1 : Matrix I I ℝ) := by
  intro i j
  by_cases h : i=j
  · simp [Matrix.one_apply,h,rationalField.one_mem]
  · simp [Matrix.one_apply,h,rationalField.zero_mem]

theorem rationalEntries_offset {r : ℕ} (T : Template r) : RationalEntries (offsetDiagonal T) := by
  intro i j
  by_cases h : i=j
  · subst j
    rw [offsetDiagonal,Matrix.diagonal_apply_eq]
    exact rationalField.intCast_mem _
  · rw [offsetDiagonal,Matrix.diagonal_apply_ne _ h]
    exact rationalField.zero_mem

theorem rationalEntries_incidence {r : ℕ} (T : Template r) : RationalEntries (incidenceReal T) := by
  intro i j
  unfold incidenceReal
  split
  · exact rationalField.one_mem
  · exact rationalField.zero_mem

theorem rationalEntries_adjacency {I : Type} (A : Adj I) : RationalEntries (matrix A) := by
  intro i j
  unfold matrix
  split
  · exact rationalField.one_mem
  · exact rationalField.zero_mem

theorem rationalEntries_centering (r : ℕ) : RationalEntries (centering r) :=
  rationalEntries_one.sub (.smul (rationalField.div_mem rationalField.one_mem (natCast_mem rationalField r))
    (fun _ _ => rationalField.one_mem))

theorem rationalEntries_leadingInv (r : ℕ) : RationalEntries (leadingInv r) :=
  rationalEntries_one.neg.add (.smul
    (rationalField.div_mem rationalField.one_mem
      (rationalField.sub_mem (natCast_mem rationalField r) rationalField.one_mem))
    (fun _ _ => rationalField.one_mem))

theorem rationalEntries_smallBlock {r : ℕ} (T : Template r) : RationalEntries (smallBlock T) :=
  (rationalEntries_adjacency T.exceptional).sub
    (((rationalEntries_incidence T).transpose.mul (rationalEntries_leadingInv r)).mul
      (rationalEntries_incidence T))

theorem rationalEntries_centeredBlock {r : ℕ} (T : Template r) : RationalEntries (centeredBlock T) :=
  (((rationalEntries_centering r).mul ((rationalEntries_offset T).add
    ((rationalEntries_incidence T).mul (rationalEntries_incidence T).transpose))).mul
      (rationalEntries_centering r)).neg

theorem topShift_rational {r : ℕ} (T : Template r) : topShift T ∈ rationalField := by
  have hr : (r:ℝ) ∈ rationalField := natCast_mem rationalField r
  have hr' := rationalField.sub_mem hr rationalField.one_mem
  unfold topShift
  apply rationalField.sum_mem
  intro j _
  have hc : columnWeight T j ∈ rationalField := rationalField.sum_mem
    (fun i _ => rationalEntries_incidence T i j)
  exact rationalField.div_mem (rationalField.sub_mem (rationalField.pow_mem hc 2)
    (rationalField.pow_mem hr' 2)) (rationalField.mul_mem hr hr')

theorem rationalEntries_root_integral {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (h : RationalEntries A) {a : ℝ} (ha : A.charpoly.eval a = 0) :
    IsIntegral ℚ a := by
  classical
  have hx (i j : I) := RingHom.mem_fieldRange.1 (h i j)
  let Q : Matrix I I ℚ := fun i j => Classical.choose (hx i j)
  have hm : Q.map (algebraMap ℚ ℝ) = A := Matrix.ext (fun i j => Classical.choose_spec (hx i j))
  refine ⟨Q.charpoly,Matrix.charpoly_monic Q,?_⟩
  rw [eval₂_eq_eval_map,← Matrix.charpoly_map,hm,ha]

theorem rationalEntries_nuclear_integral {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (h : RationalEntries A) :
    IsIntegral ℚ (nuclearSum hA) := by
  unfold nuclearSum
  rw [sum_matrix_eigenvalue_map]
  apply IsIntegral.sum
  intro i _
  have he : hA.eigenvalues i ∈ orderedMatrixEigenvalues hA := by
    let e := Fintype.equivFin I
    let l := List.ofFn (fun j => hA.eigenvalues (e.symm j))
    have hp : (orderedMatrixEigenvalues hA).Perm l := List.perm_insertionSort _ _
    apply hp.mem_iff.mpr
    simp [l]
    exact ⟨e i,by simp⟩
  have he' : A.charpoly.eval (hA.eigenvalues i) = 0 := by
    rw [← orderedMatrixEigenvalues_charpoly hA,rootProduct_eval_eq_zero_iff]
    exact he
  have hi := rationalEntries_root_integral h he'
  rcases le_total (0:ℝ) (hA.eigenvalues i) with hp | hn
  · simpa [abs_of_nonneg hp] using hi
  · rw [abs_of_nonpos hn]
    exact hi.neg

theorem template_limits_algebraic {r : ℕ} (T : Template r) :
    IsIntegral ℚ (limitL1 T) ∧ IsIntegral ℚ (limitSqL2 T) := by
  obtain ⟨q,hq⟩ := RingHom.mem_fieldRange.1 (topShift_rational T)
  have hz : IsIntegral ℚ (topShift T) := hq ▸ isIntegral_algebraMap
  have hzabs : IsIntegral ℚ |topShift T| := by
    rcases le_total (0:ℝ) (topShift T) with hp | hn
    · simpa [abs_of_nonneg hp] using hz
    · simpa [abs_of_nonpos hn] using hz.neg
  constructor
  · exact (hzabs.add (rationalEntries_nuclear_integral _ (rationalEntries_centeredBlock T))).add
      (rationalEntries_nuclear_integral _ (rationalEntries_smallBlock T))
  · have hf {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ)
        (h : RationalEntries A) : IsIntegral ℚ (frobeniusSq A) := by
      unfold frobeniusSq
      apply IsIntegral.sum
      intro i _
      apply IsIntegral.sum
      intro j _
      obtain ⟨q,hq⟩ := RingHom.mem_fieldRange.1 (h i j)
      have hz : IsIntegral ℚ (A i j) := hq ▸ isIntegral_algebraMap
      exact hz.pow 2
    exact ((hz.pow 2).add (hf _ (rationalEntries_centeredBlock T))).add
      (hf _ (rationalEntries_smallBlock T))

end MultipartiteRigidityLean
