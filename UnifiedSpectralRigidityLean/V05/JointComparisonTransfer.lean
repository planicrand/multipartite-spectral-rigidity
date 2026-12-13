import UnifiedSpectralRigidityLean.V05.JointPolynomialCertificates
import UnifiedSpectralRigidityLean.V05.JointCostTransfer
import UnifiedSpectralRigidityLean.V05.Statements

/-! The analytic sign comparisons now reduce to a finite list of polynomial
root brackets. This file proves the uniform comparison from certified cost
intervals; it does not assert the graph-to-root identification. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
noncomputable section

structure SixCostIntervals (s t H I Z U M P : ℝ) : Prop where
  hH : |H - approxCostH s t| ≤ approxErrorH s t
  hI : |I - approxCostI s t| ≤ approxErrorI s t
  hZ : |Z - approxCostZ s t| ≤ approxErrorZ s t
  hU : |U - approxCostU s t| ≤ approxErrorU s t
  hM : |M - approxCostMinus s t| ≤ approxErrorMinus s t
  hP : |P - approxCostPlus s t| ≤ approxErrorPlus s t

theorem certified_transition_error {s t H I Z U M P : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h : SixCostIntervals s t H I Z U M P) :
    |H-M-(2*t-4*s+8*s*t-2*s^2)| < 2000*(s+t)^3 := by
  apply abs_lt.mpr
  constructor
  · have h₁ := (abs_le.mp h.hH).1
    have h₂ := (abs_le.mp h.hM).2
    have h₃ := cost_certificate_transition_1 hs ht hS hT
    linarith only [h₁,h₂,h₃]
  · have h₁ := (abs_le.mp h.hH).2
    have h₂ := (abs_le.mp h.hM).1
    have h₃ := cost_certificate_transition_neg1 hs ht hS hT
    linarith only [h₁,h₂,h₃]

/-- Uniform sign in the upper-n region, including the shrinking transition
strip. No restriction on the ratio r/n is used. -/
theorem certified_transition_H {s t d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hregion : t+4*s*t ≤ 2*s)
    (herr : |d-(2*t-4*s+8*s*t-2*s^2)| < 2000*(s+t)^3) : d < 0 := by
  have hst : 0 ≤ s*t := mul_nonneg hs.le ht.le
  have hts : t ≤ 2*s := by linarith only [hst,hregion]
  have hp := pow_le_pow_left₀ (show 0 ≤ s+t by positivity)
    (show s+t ≤ 3*s by linarith) 3
  have hS' : s ≤ (1:ℝ)/1000000 := hS
  have hsmall : 2000*(3*s)^3 ≤ s^2 := by
    nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-54000*s by linarith)]
  have hh := (abs_lt.mp herr).2
  nlinarith only [hregion,hp,hsmall,hh,sq_pos_of_pos hs]

/-- Uniform sign in the deletion region. The two cases cover extreme
ratios as well as the strip adjacent to the integer transition. -/
theorem certified_transition_M {s t d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) (hregion : 2*s ≤ t+3*s*t)
    (herr : |d-(2*t-4*s+8*s*t-2*s^2)| < 2000*(s+t)^3) : 0 < d := by
  have hS' : s ≤ (1:ℝ)/1000000 := hS
  have hT' : t ≤ (1:ℝ)/1000000 := hT
  have hst : 3*s*t ≤ t/3 := by
    nlinarith only [mul_nonneg ht.le (show 0 ≤ (1:ℝ)/3-3*s by linarith)]
  have hts : 3*s ≤ 2*t := by linarith only [hst,hregion]
  have hh := (abs_lt.mp herr).1
  by_cases h : t ≤ 3*s
  · have hp := pow_le_pow_left₀ (show 0 ≤ s+t by positivity)
      (show s+t ≤ 4*s by linarith) 3
    have hsmall : 2000*(4*s)^3 ≤ s^2 := by
      nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-128000*s by linarith)]
    have hprod := mul_nonneg hs.le (sub_nonneg.mpr hts)
    nlinarith only [hregion,hp,hsmall,hh,hprod]
  · have h' : 3*s < t := lt_of_not_ge h
    have hp := pow_le_pow_left₀ (show 0 ≤ s+t by positivity)
      (show s+t ≤ 2*t by linarith) 3
    have hsmall : 2000*(2*t)^3 ≤ t/3 := by
      have hh' : 16000*t^2 ≤ (1:ℝ)/3 := by
        have hp' := pow_le_pow_left₀ ht.le hT' 2
        nlinarith only [hp']
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hh')]
    have hprod := mul_nonneg hs.le (show 0 ≤ 8*t-2*s by linarith)
    nlinarith only [h',hp,hsmall,hh,hprod,ht]

theorem certified_six_cost_order {s t H I Z U M P : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h : SixCostIntervals s t H I Z U M P) :
    H < I ∧ H < Z ∧ H < U ∧ M < P ∧
      (t+4*s*t ≤ 2*s → H < M) ∧ (2*s ≤ t+3*s*t → M < H) := by
  have hI := cost_certificate_I_H hs ht hS hT
  have hZ := cost_certificate_Z_H hs ht hS hT
  have hU := cost_certificate_U_H hs ht hS hT
  have hP := cost_certificate_plus_minus hs ht hS hT
  have hd := certified_transition_error hs ht hS hT h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [(abs_le.mp h.hH).2,(abs_le.mp h.hI).1,hI]
  · linarith only [(abs_le.mp h.hH).2,(abs_le.mp h.hZ).1,hZ]
  · linarith only [(abs_le.mp h.hH).2,(abs_le.mp h.hU).1,hU]
  · linarith only [(abs_le.mp h.hM).2,(abs_le.mp h.hP).1,hP]
  · intro hreg
    have hh := certified_transition_H hs ht hS hreg hd
    linarith only [hh]
  · intro hreg
    have hh := certified_transition_M hs ht hS hT hreg hd
    linarith only [hh]

/-- Reciprocal variables turn the exact integer boundary into the two
polynomial inequalities above. -/
theorem reciprocal_region_H {r n : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : r+4 ≤ 2*n) : n⁻¹+4*r⁻¹*n⁻¹ ≤ 2*r⁻¹ := by
  apply (mul_le_mul_right (mul_pos hr hn)).mp
  have ha : (n⁻¹+4*r⁻¹*n⁻¹)*(r*n) = r+4 := by
    field_simp [hr.ne',hn.ne'] <;> ring
  have hb : (2*r⁻¹)*(r*n) = 2*n := by field_simp [hr.ne'] <;> ring
  rw [ha,hb]
  exact h

theorem reciprocal_region_M {r n : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : 2*n ≤ r+3) : 2*r⁻¹ ≤ n⁻¹+3*r⁻¹*n⁻¹ := by
  apply (mul_le_mul_right (mul_pos hr hn)).mp
  have ha : (n⁻¹+3*r⁻¹*n⁻¹)*(r*n) = r+3 := by
    field_simp [hr.ne',hn.ne'] <;> ring
  have hb : (2*r⁻¹)*(r*n) = 2*n := by field_simp [hr.ne'] <;> ring
  rw [ha,hb]
  exact h

end
end UnifiedSpectralRigidityLean.V05
