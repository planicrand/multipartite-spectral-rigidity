import MultipartiteRigidityLean.OptimizerCore

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators Matrix

noncomputable def secondValue (r : ℝ) : ℝ := 2*(r-2)/r
noncomputable def sharpGap (r : ℝ) : ℝ := 2*(r-2)/(r*(r-1)^2)
noncomputable def partialDrop (r : ℝ) : ℝ := (2*r-3)/(r*(r-1))

theorem sharpGap_identity {r : ℝ} (hr : 3 ≤ r) :
    secondValue r - 2*(gap r)^2 = sharpGap r := by
  unfold secondValue gap sharpGap
  field_simp [show r ≠ 0 by linarith, show r-1 ≠ 0 by linarith] <;> ring

theorem sharpGap_pos {r : ℝ} (hr : 3 ≤ r) : 0 < sharpGap r := by
  unfold sharpGap
  exact div_pos (by linarith) (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))

theorem first_lt_second {r : ℝ} (hr : 3 ≤ r) : 2*(gap r)^2 < secondValue r := by
  linarith only [sharpGap_identity hr, sharpGap_pos hr]

theorem second_lt_two {r : ℝ} (hr : 3 ≤ r) : secondValue r < 2 := by
  unfold secondValue
  apply (div_lt_iff₀ (show 0 < r by linarith)).mpr
  linarith

theorem baseline_gap_second_identity {r : ℝ} (hr : 3 ≤ r) :
    (baseline r)^2 + (gap r)^2 - secondValue r = 1/(r^2*(r-1)^2) := by
  unfold baseline gap secondValue
  field_simp [show r ≠ 0 by linarith, show r-1 ≠ 0 by linarith] <;> ring

theorem twice_baseline_second_identity {r : ℝ} (hr : 3 ≤ r) :
    2*(baseline r)^2 - secondValue r = 2/r^2 := by
  unfold baseline secondValue
  field_simp [show r ≠ 0 by linarith] <;> ring

theorem two_partial_second_identity {r : ℝ} (hr : 3 ≤ r) :
    2*(gap r)^2 + 4*(partialDrop r)^2 - secondValue r =
      2*(7*r^2-22*r+18)/(r^2*(r-1)^2) := by
  unfold gap partialDrop secondValue
  field_simp [show r ≠ 0 by linarith, show r-1 ≠ 0 by linarith] <;> ring

theorem two_partial_gt_second {r : ℝ} (hr : 3 ≤ r) :
    secondValue r < 2*(gap r)^2 + 4*(partialDrop r)^2 := by
  have hp : 0 < 7*r^2-22*r+18 := by
    nlinarith only [sq_nonneg (r-3), show 0 ≤ r-3 by linarith]
  have h : 0 < 2*(7*r^2-22*r+18)/(r^2*(r-1)^2) :=
    div_pos (mul_pos (by norm_num) hp)
      (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))
  linarith only [h, two_partial_second_identity hr]

theorem gap_improvement_ratio {r : ℝ} (hr : 3 ≤ r) :
    sharpGap r / (2/(r^2*(r-1)^2)) = r*(r-2) := by
  unfold sharpGap
  field_simp [show r ≠ 0 by linarith, show r-1 ≠ 0 by linarith] <;> ring

/-- The bound on the number of disjoint induced complement P3s, with a
simpler polynomial constant than the quadratic-root expression in the paper. -/
theorem packing_bound {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q)
    (h : q/3 ≤ 2*D+D*Real.sqrt q) : q ≤ 12*D+9*D^2 := by
  have hs := Real.sq_sqrt hq
  nlinarith only [h, hs, sq_nonneg (Real.sqrt q-3*D)]

/-- A deterministic comparison in the transition strip. The analytic error
must be bounded by 1/10 in the normalized expression n²(d_H-d_-). -/
theorem boundary_negative {a j e : ℝ} (ha : 3/2 ≤ a) (ha' : a ≤ 5/2)
    (hj : j ≤ -4) (he : |e| ≤ 1/10) : (2*j+8)/a-2/a^2+e < 0 := by
  have hp : 0 < a := by linarith
  have hp2 : 0 < a^2 := sq_pos_of_pos hp
  have hupper : a^2 ≤ 25/4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 5/2-a by linarith) (show 0 ≤ 5/2+a by linarith)]
  have herr := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hp2.le
  have hlead : (2*j+8)*a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  apply (mul_lt_mul_left hp2).mp
  have hid : a^2*((2*j+8)/a-2/a^2+e) = (2*j+8)*a-2+a^2*e := by
    field_simp [hp.ne'] <;> ring
  rw [hid, mul_zero]
  linarith only [herr,hupper,hlead]

theorem boundary_positive {a j e : ℝ} (ha : 3/2 ≤ a) (ha' : a ≤ 5/2)
    (hj : -3 ≤ j) (he : |e| ≤ 1/10) : 0 < (2*j+8)/a-2/a^2+e := by
  have hp : 0 < a := by linarith
  have hp2 : 0 < a^2 := sq_pos_of_pos hp
  have hupper : a^2 ≤ 25/4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 5/2-a by linarith) (show 0 ≤ 5/2+a by linarith)]
  have herr := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hp2.le
  have hlead : 2*a ≤ (2*j+8)*a := by
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  apply (mul_lt_mul_left hp2).mp
  have hid : a^2*((2*j+8)/a-2/a^2+e) = (2*j+8)*a-2+a^2*e := by
    field_simp [hp.ne'] <;> ring
  rw [hid, mul_zero]
  linarith only [herr,hupper,hlead,ha]

/-- The integer boundary is exact, independently of the spectral argument. -/
theorem threshold_region (r n : ℕ) : r+4 ≤ 2*n ↔ (r+3)/2+1 ≤ n := by omega

theorem threshold_previous_loses (r : ℕ) : 2*((r+3)/2) ≤ r+3 := by omega

/-- If W is the winning predicate throughout a cofinal rectangle, this is
its least eventual threshold; no monotonicity hypothesis on W is assumed. -/
theorem exactThreshold_of_region (W : ℕ → ℕ → Prop) (r₀ n₀ r : ℕ)
    (hr : r₀ ≤ r) (hn : n₀ ≤ (r+3)/2) (h2 : 2 ≤ (r+3)/2+1)
    (hregion : ∀ a ≥ r₀, ∀ b ≥ n₀, W a b ↔ a+4 ≤ 2*b) :
    IsLeast {N : ℕ | 2 ≤ N ∧ ∀ n ≥ N, W r n} ((r+3)/2+1) := by
  constructor
  · refine ⟨h2, ?_⟩
    intro n h
    exact (hregion r hr n (by omega)).mpr ((threshold_region r n).mpr h)
  · intro N hN
    change 2 ≤ N ∧ ∀ n ≥ N, W r n at hN
    by_contra! h
    have hw := hN.2 ((r+3)/2) (by omega)
    have hh := (hregion r hr ((r+3)/2) hn).mp hw
    omega

end UnifiedSpectralRigidityLean.V05
