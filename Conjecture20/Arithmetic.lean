import Mathlib

namespace Conjecture20

/-- Trace-zero four-coordinate bound for the L1 metric. -/
theorem four_l1 (a b c d : ℝ) (h : a+b+c+d=0) :
    2*|a| ≤ |a|+|b|+|c|+|d| := by
  have hb := le_abs_self b
  have hc := le_abs_self c
  have hd := le_abs_self d
  have hb' := neg_le_abs b
  have hc' := neg_le_abs c
  have hd' := neg_le_abs d
  have ha : |a| ≤ |b|+|c|+|d| := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

/-- Trace-zero four-coordinate bound for the squared L2 metric. -/
theorem four_l2 (a b c d : ℝ) (h : a+b+c+d=0) :
    4*a^2 ≤ 3*(a^2+b^2+c^2+d^2) := by
  have hsq : 3*(b^2+c^2+d^2) - (b+c+d)^2 ≥ 0 := by
    nlinarith [sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
  have ha : a = -(b+c+d) := by linarith
  have he : a^2 = (b+c+d)^2 := by rw [ha]; ring
  nlinarith

theorem four_l1_deviation (a b c d : ℝ) (h : a+b+c+d=0)
    (hclose : |a|+|b|+|c|+|d| < 11/9) : |a| < 2/3 := by
  linarith [four_l1 a b c d h]

theorem four_l2_deviation (a b c d : ℝ) (h : a+b+c+d=0)
    (hclose : a^2+b^2+c^2+d^2 < 7/12) : |a| < 2/3 := by
  have hsq : a^2 < (2/3 : ℝ)^2 := by
    nlinarith [four_l2 a b c d h]
  by_contra hn
  have ha : (2/3 : ℝ) ≤ |a| := le_of_not_gt hn
  have habs : |a|^2 = a^2 := sq_abs a
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ |a|+2/3 by positivity)]

/-- Algebraic bound used for the balanced-paw candidate when n >= 5. -/
theorem H_bounds_rectangle (x y : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 17/30) (hy : 2/5 ≤ y) (hy' : y ≤ 1/2) :
    2*x < 11/9 ∧ x^2+y^2+(x-y)^2 < 7/12 := by
  constructor
  · linarith
  · have h1 := mul_nonneg (sub_nonneg.mpr hx')
      (show 0 ≤ 17/30+x-y by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr hy')
      (show 0 ≤ 1/2+y-17/30 by linarith)
    nlinarith

/-- Strict endpoint inequality for the bounded-offset argument. -/
theorem offset_product_gap (n k : ℝ) (hn : 30 ≤ n) (hk : 5 ≤ k)
    (hk' : k ≤ n/2) :
    n^2+n*(k-1)/2-k*(k+1)/2 > (n+2/3)^2 := by
  have hmul := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ n-k-6 by linarith)
  nlinarith

/-- Ratio occurring for the unbalanced complete tripartite family. -/
theorem tripartite_ratio (n x : ℝ) (hn : 3 ≤ n) (hx : 0 ≤ x)
    (hx' : x ≤ 2/3) :
    2/3 ≤ 2*(3*n^2+3*n*x-x^2)/(3*n-x)^2 := by
  have hd0 : 0 < 3*n-x := by linarith
  have hd : 0 < (3*n-x)^2 := by positivity
  apply (le_div_iff₀ hd).2
  have hm := mul_nonneg hx (show 0 ≤ 15*n-4*x by linarith)
  nlinarith

end Conjecture20
