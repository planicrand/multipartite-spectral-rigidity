import Mathlib

/-! Scalar inequalities for the limiting optimizer and the stability argument. -/
namespace MultipartiteRigidityLean

open scoped BigOperators

noncomputable def gap (r : ℝ) : ℝ := (r - 2) / (r - 1)
noncomputable def baseline (r : ℝ) : ℝ := (r - 1) / r
noncomputable def schurDiag (r k : ℝ) : ℝ := k - k^2 / (r - 1)
noncomputable def topColumn (r k : ℝ) : ℝ := (k^2 - (r-1)^2) / (r*(r-1))

theorem gap_pos {r : ℝ} (hr : 3 ≤ r) : 0 < gap r :=
  div_pos (by linarith) (by linarith)

theorem gap_lt_baseline {r : ℝ} (hr : 3 ≤ r) : gap r < baseline r := by
  unfold gap baseline
  apply (div_lt_div_iff₀ (by linarith : 0 < r-1) (by linarith : 0 < r)).mpr
  nlinarith

theorem baseline_lt_one {r : ℝ} (hr : 3 ≤ r) : baseline r < 1 := by
  unfold baseline
  apply (div_lt_iff₀ (by linarith : 0 < r)).mpr
  linarith

theorem gap_sq_lt_centered {r : ℝ} (hr : 3 ≤ r) :
    (gap r)^2 < (r-2)/r := by
  unfold gap
  rw [div_pow]
  apply (div_lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < r-1))
    (by linarith : 0 < r)).mpr
  have h : 0 < r-2 := by linarith
  nlinarith only [h]

theorem schurDiag_zero (r : ℝ) : schurDiag r 0 = 0 := by simp [schurDiag]

theorem schurDiag_one {r : ℝ} (hr : 3 ≤ r) :
    schurDiag r 1 = gap r := by
  unfold schurDiag gap
  field_simp [show r-1 ≠ 0 by linarith] <;> ring

theorem schurDiag_middle {r k : ℝ} (hr : 3 ≤ r) (hlo : 1 ≤ k)
    (hhi : k ≤ r - 2) : gap r ≤ schurDiag r k := by
  have hr' : 0 < r-1 := by linarith
  have hp : 0 ≤ (k-1)*(r-2-k) := mul_nonneg (by linarith) (by linarith)
  have h : schurDiag r k - gap r = ((k-1)*(r-2-k))/(r-1) := by
    unfold gap schurDiag
    field_simp [show r-1 ≠ 0 by linarith] <;> ring
  linarith only [h, div_nonneg hp hr'.le]

theorem schurDiag_middle_eq_iff {r k : ℝ} (hr : 3 ≤ r) :
    schurDiag r k = gap r ↔ k = 1 ∨ k = r-2 := by
  have hr' : r-1 ≠ 0 := by linarith
  have h : schurDiag r k - gap r = ((k-1)*(r-2-k))/(r-1) := by
    unfold gap schurDiag
    field_simp [show r-1 ≠ 0 by linarith] <;> ring
  rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left hr', mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

theorem schurDiag_full {r : ℝ} (hr : 3 ≤ r) :
    schurDiag r r = -r/(r-1) := by
  unfold schurDiag
  field_simp [show r-1 ≠ 0 by linarith] <;> ring

theorem topColumn_zero {r : ℝ} (hr : 3 ≤ r) :
    topColumn r 0 = -baseline r := by
  unfold topColumn baseline
  field_simp [show r-1 ≠ 0 by linarith, show r ≠ 0 by linarith] <;> ring

theorem topColumn_one {r : ℝ} (hr : 3 ≤ r) :
    topColumn r 1 = -gap r := by
  unfold topColumn gap
  field_simp [show r-1 ≠ 0 by linarith, show r ≠ 0 by linarith] <;> ring

theorem topColumn_middle_neg {r k : ℝ} (hr : 3 ≤ r)
    (hlo : 1 ≤ k) (hhi : k ≤ r-2) : topColumn r k < 0 := by
  apply div_neg_of_neg_of_pos
  · have hp : 0 < (r-1-k)*(r-1+k) := mul_pos (by linarith) (by linarith)
    nlinarith only [hp]
  · exact mul_pos (by linarith) (by linarith)

theorem minority_bound {D q u a : ℝ} (ha : 0 < a)
    (hu : 0 ≤ u) (hua : u ≤ a) (hm : u*(a-u)/a ≤ D*(D+q)) :
    min u (a-u) ≤ 2*D*(D+q) := by
  have hh : min u (a-u) ≤ 2*(u*(a-u)/a) := by
    by_cases h : u ≤ a-u
    · rw [min_eq_left h, ← mul_div_assoc]
      apply (le_div_iff₀ ha).mpr
      nlinarith only [mul_nonneg hu (show 0 ≤ a-2*u by linarith)]
    · rw [min_eq_right (le_of_not_ge h), ← mul_div_assoc]
      apply (le_div_iff₀ ha).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hua) (show 0 ≤ 2*u-a by linarith)]
  linarith only [hh, hm]

end MultipartiteRigidityLean
