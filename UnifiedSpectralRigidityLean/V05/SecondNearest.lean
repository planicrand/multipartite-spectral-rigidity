import UnifiedSpectralRigidityLean.V05.Models
import UnifiedSpectralRigidityLean.V05.Scalar

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix

/-- Exact fixed-r cost for the zero-exception case. -/
theorem noExceptions_limit_formula {r : ℕ} (hr : 0 < r) (T : Template r)
    (he : T.exc = 0) : limitSqL2 T = (1-2/(r:ℝ)) * ∑ i, (T.offset i : ℝ)^2 := by
  haveI : IsEmpty (Fin T.exc) := by rw [he]; infer_instance
  have hs : ∑ i, T.offset i = 0 := by simpa [he] using T.offset_sum
  have hsR : ∑ i, (T.offset i : ℝ) = 0 := by exact_mod_cast hs
  have hm : incidenceReal T * (incidenceReal T)ᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  unfold limitSqL2 topShift centeredBlock
  rw [hm, add_zero]
  have hneg (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
  rw [hneg]
  unfold offsetDiagonal
  rw [centeredDiagonal_frobenius hr, hsR]
  simp [frobeniusSq, Finset.univ_eq_empty]

theorem noExceptions_ge_second {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (he : T.exc = 0) (hne : ∃ i, T.offset i ≠ 0) : secondValue (r:ℝ) ≤ limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hs : ∑ i, T.offset i = 0 := by simpa [he] using T.offset_sum
  have hsq : (2:ℝ) ≤ ∑ i, (T.offset i : ℝ)^2 := by exact_mod_cast (sum_int_sq_ge_two T.offset hs hne)
  have hcoef : 1-2/(r:ℝ) = ((r:ℝ)-2)/r := by field_simp [hp.ne'] <;> ring
  rw [noExceptions_limit_formula (by omega : 0 < r) T he, hcoef]
  unfold secondValue
  have h := mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith : 0 ≤ (r:ℝ)-2) hp.le)
  rw [mul_div_assoc, mul_comm (2 : ℝ)]
  exact h

theorem imbalanced_offset_sq_sum {r : ℕ} (i j : Fin r) (hij : i ≠ j) :
    ∑ a, ((imbalanced r i j).offset a)^2 = 2 := by
  have h (a : Fin r) : ((imbalanced r i j).offset a)^2 =
      (if a = j then (1:ℤ) else 0) + (if a = i then 1 else 0) := by
    by_cases hi : a = i <;> by_cases hj : a = j
    · exact False.elim (hij (hi.symm.trans hj))
    · simp [imbalanced, hi, hij]
    · simp [imbalanced, hj, hij.symm]
    · simp [imbalanced, hi, hj]
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem imbalanced_limitSqL2 {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) (hij : i ≠ j) :
    limitSqL2 (imbalanced r i j) = secondValue (r:ℝ) := by
  have hs : ∑ a, ((imbalanced r i j).offset a : ℝ)^2 = 2 := by
    exact_mod_cast imbalanced_offset_sq_sum i j hij
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [noExceptions_limit_formula (by omega : 0 < r) (imbalanced r i j) rfl, hs]
  unfold secondValue
  field_simp [hp.ne'] <;> ring

end UnifiedSpectralRigidityLean.V05
