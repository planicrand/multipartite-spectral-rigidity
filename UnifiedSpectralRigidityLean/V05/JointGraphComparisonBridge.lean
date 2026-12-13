import UnifiedSpectralRigidityLean.V05.JointComparisonTransfer

/-! The sole remaining graph interface for the comparison theorem. The
interval assertion below is a proposition, not a new axiom. Once each
candidate spectrum is identified with its bounded polynomial branches,
the existing JointComparisonStatement follows at an explicit threshold. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
noncomputable section

def CandidateCostIntervalsStatement : Prop :=
  ∀ r n : ℕ, 1000000 ≤ r → 1000000 ≤ n → ∀ ys,
    IsSpectrum (balanced r n) ys →
    let s : ℝ := (r:ℝ)⁻¹
    let t : ℝ := (n:ℝ)⁻¹
    (∀ i : Fin r, ∀ zs, IsSpectrum (graph (spare r i) n) zs →
      |sqL2 zs ys-approxCostH s t| ≤ approxErrorH s t) ∧
    (∀ i j : Fin r, i ≠ j → ∀ zs, IsSpectrum (graph (imbalanced r i j) n) zs →
      |sqL2 zs ys-approxCostI s t| ≤ approxErrorI s t) ∧
    (∀ i : Fin r, ∀ zs, IsSpectrum (graph (isolated r i) n) zs →
      |sqL2 zs ys-approxCostZ s t| ≤ approxErrorZ s t) ∧
    (∀ i : Fin r, ∀ zs, IsSpectrum (graph (universal r i) n) zs →
      |sqL2 zs ys-approxCostU s t| ≤ approxErrorU s t) ∧
    (∀ p q : Fin r × Fin n, p.1 ≠ q.1 → ∀ zs, IsSpectrum (edgeMinus r n p q) zs →
      |sqL2 zs ys-approxCostMinus s t| ≤ approxErrorMinus s t) ∧
    (∀ p q : Fin r × Fin n, p.1 = q.1 → p ≠ q → ∀ zs, IsSpectrum (edgePlus r n p q) zs →
      |sqL2 zs ys-approxCostPlus s t| ≤ approxErrorPlus s t)

theorem joint_comparison_from_certified_intervals (h : CandidateCostIntervalsStatement) :
    JointComparisonStatement := by
  refine ⟨1000000,1000000,?_⟩
  intro r hr n hn ys hy i hs hhs
  let s : ℝ := (r:ℝ)⁻¹
  let t : ℝ := (n:ℝ)⁻¹
  have hrR : (1000000:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hrp : 0 < (r:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  have hsp : 0 < s := inv_pos.mpr hrp
  have htp : 0 < t := inv_pos.mpr hnp
  have hS : s ≤ jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1000000) hrR)
  have hT : t ≤ jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1000000) hnR)
  have hdata := h r n hr hn ys hy
  dsimp only at hdata
  have hH := hdata.1 i hs hhs
  change |sqL2 hs ys-approxCostH s t| ≤ approxErrorH s t at hH
  refine ⟨?_,?_,?_,?_⟩
  · intro j k hjk zs hz
    have hi := hdata.2.1 j k hjk zs hz
    change |sqL2 zs ys-approxCostI s t| ≤ approxErrorI s t at hi
    have hh := cost_certificate_I_H hsp htp hS hT
    linarith only [(abs_le.mp hH).2,(abs_le.mp hi).1,hh]
  · intro j zs hz
    have hi := hdata.2.2.1 j zs hz
    change |sqL2 zs ys-approxCostZ s t| ≤ approxErrorZ s t at hi
    have hh := cost_certificate_Z_H hsp htp hS hT
    linarith only [(abs_le.mp hH).2,(abs_le.mp hi).1,hh]
  · intro j zs hz
    have hi := hdata.2.2.2.1 j zs hz
    change |sqL2 zs ys-approxCostU s t| ≤ approxErrorU s t at hi
    have hh := cost_certificate_U_H hsp htp hS hT
    linarith only [(abs_le.mp hH).2,(abs_le.mp hi).1,hh]
  · intro p q hpq es he
    have hM := hdata.2.2.2.2.1 p q hpq es he
    change |sqL2 es ys-approxCostMinus s t| ≤ approxErrorMinus s t at hM
    have hdiff : |sqL2 hs ys-sqL2 es ys-(2*t-4*s+8*s*t-2*s^2)| < 2000*(s+t)^3 := by
      apply abs_lt.mpr
      constructor
      · have hh := cost_certificate_transition_1 hsp htp hS hT
        linarith only [(abs_le.mp hH).1,(abs_le.mp hM).2,hh]
      · have hh := cost_certificate_transition_neg1 hsp htp hS hT
        linarith only [(abs_le.mp hH).2,(abs_le.mp hM).1,hh]
    refine ⟨?_,?_,?_⟩
    · intro a b hab hab' zs hz
      have hP := hdata.2.2.2.2.2 a b hab hab' zs hz
      change |sqL2 zs ys-approxCostPlus s t| ≤ approxErrorPlus s t at hP
      have hh := cost_certificate_plus_minus hsp htp hS hT
      linarith only [(abs_le.mp hM).2,(abs_le.mp hP).1,hh]
    · intro hreg
      have hregR : (r:ℝ)+4 ≤ 2*(n:ℝ) := by exact_mod_cast hreg
      have hh := certified_transition_H hsp htp hS (reciprocal_region_H hrp hnp hregR) hdiff
      linarith only [hh]
    · intro hreg
      have hregR : 2*(n:ℝ) ≤ (r:ℝ)+3 := by exact_mod_cast hreg
      have hh := certified_transition_M hsp htp hS hT (reciprocal_region_M hrp hnp hregR) hdiff
      linarith only [hh]

end
end UnifiedSpectralRigidityLean.V05
