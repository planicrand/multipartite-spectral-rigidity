import UnifiedSpectralRigidityLean.V05.JointAlignment

/-! Exact existence of the Cayley inverses for every real skew-symmetric
matrix, and the residual estimate allowing an imperfect Sylvester solve. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem skew_quadratic_zero (K : Matrix I I ℝ) (hk : Kᵀ = -K) (v : I → ℝ) :
    (∑ i, ∑ j, v i * (K i j * v j)) = 0 := by
  have hs (i j : I) : K j i = -K i j := congrFun (congrFun hk i) j
  let z := ∑ i, ∑ j, v i * (K i j * v j)
  have hz : z = -z := by
    dsimp [z]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hs i j]
    ring
  linarith

/-- I+K/2 has no kernel even without a smallness assumption on K. -/
theorem cayleyA_det_ne_zero (K : Matrix I I ℝ) (hk : Kᵀ = -K) :
    (cayleyA K).det ≠ 0 := by
  classical
  intro hd
  obtain ⟨v,hv,hzero⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := cayleyA K)).mpr hd
  have he (i : I) : v i + (1/2:ℝ)*(∑ j, K i j*v j)=0 := by
    have h := congrFun hzero i
    change (∑ j, (cayleyA K) i j*v j)=0 at h
    simpa [cayleyA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,Matrix.one_apply,ite_mul,mul_assoc,Finset.mul_sum] using h
  have hs : (∑ i, v i^2) = 0 := by
    have hsum : (∑ i, v i*(v i+(1/2:ℝ)*(∑ j, K i j*v j)))=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [he,mul_zero]
    have hz := skew_quadratic_zero K hk v
    simp only [mul_add,Finset.sum_add_distrib,← pow_two,← mul_assoc] at hsum
    have heq : (∑ i, v i*(1/2:ℝ)*(∑ j, K i j*v j)) =
        (1/2:ℝ)*(∑ i, ∑ j, v i*(K i j*v j)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq,hz,mul_zero,add_zero] at hsum
    exact hsum
  apply hv
  funext i
  have hi : v i^2 ≤ ∑ j, v j^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  rw [hs] at hi
  have hz : v i^2=0 := le_antisymm hi (sq_nonneg _)
  simpa using hz

theorem cayleyB_det_ne_zero (K : Matrix I I ℝ) (hk : Kᵀ = -K) :
    (cayleyB K).det ≠ 0 := by
  have hn : (-K)ᵀ = -(-K) := by rw [Matrix.transpose_neg,hk]
  simpa [cayleyA,cayleyB,smul_neg,sub_eq_add_neg] using cayleyA_det_ne_zero (-K) hn

theorem cayley_inverses (K : Matrix I I ℝ) (hk : Kᵀ = -K) :
    ∃ AI BI : Matrix I I ℝ, AI*cayleyA K=1 ∧ cayleyA K*AI=1 ∧
      BI*cayleyB K=1 ∧ cayleyB K*BI=1 := by
  have hA : IsUnit (cayleyA K) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (cayleyA_det_ne_zero K hk))
  have hB : IsUnit (cayleyB K) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (cayleyB_det_ne_zero K hk))
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  exact ⟨↑(a⁻¹),↑(b⁻¹),a.inv_mul_of_eq ha,a.mul_inv_of_eq ha,b.inv_mul_of_eq hb,b.mul_inv_of_eq hb⟩

theorem cayley_transpose_inverse (K AI BI : Matrix I I ℝ) (hk : Kᵀ = -K)
    (hA : AI*cayleyA K=1) (hB : BI*cayleyB K=1) :
    (cayleyA K*BI)ᵀ=AI*cayleyB K := by
  have ht : (cayleyB K)ᵀ=cayleyA K := by
    simp [cayleyB,cayleyA,Matrix.transpose_sub,Matrix.transpose_smul,hk,smul_neg]
  have ht' : (cayleyA K)ᵀ=cayleyB K := by
    simp [cayleyB,cayleyA,Matrix.transpose_add,Matrix.transpose_smul,hk,smul_neg,sub_eq_add_neg]
  have hi : cayleyA K*BIᵀ=1 := by
    simpa only [Matrix.transpose_mul,ht,Matrix.transpose_one] using congrArg Matrix.transpose hB
  have he : BIᵀ=AI := by
    calc
      _ = (AI*cayleyA K)*BIᵀ := by rw [hA,Matrix.one_mul]
      _ = AI := by rw [Matrix.mul_assoc,hi,Matrix.mul_one]
  rw [Matrix.transpose_mul,ht',he]

section Algebra
variable {R : Type} [Ring R] [Algebra ℝ R]

theorem cayley_conjugation_with_defect (X₀ X₁ K AI BI : R)
    (hA : AI*cayleyA K=1) (hB : cayleyB K*BI=1) :
    (AI*cayleyB K)*(X₀+X₁)*(cayleyA K*BI)-cayleyTarget X₀ X₁ K =
      AI*((commutator X₀ K+X₁)+cayleyError X₁ K)*BI := by
  rw [← cayley_residual_with_defect X₀ X₁ K]
  calc
    _ = AI*(cayleyB K*(X₀+X₁)*cayleyA K)*BI-
        (AI*cayleyA K)*cayleyTarget X₀ X₁ K*(cayleyB K*BI) := by
      rw [hA,hB,one_mul,mul_one]
      noncomm_ring
    _ = _ := by noncomm_ring
end Algebra

section Norm
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

theorem cayley_defect_bound (X₀ X₁ K AI BI : R)
    (hk : ‖K‖≤1) (hA : AI*cayleyA K=1) (hA' : cayleyA K*AI=1)
    (hB : cayleyB K*BI=1) :
    ‖(AI*cayleyB K)*(X₀+X₁)*(cayleyA K*BI)-cayleyTarget X₀ X₁ K‖ ≤
      4*‖(1:R)‖^2*(‖commutator X₀ K+X₁‖+(3/2:ℝ)*‖X₁‖*‖K‖^2) := by
  rw [cayley_conjugation_with_defect X₀ X₁ K AI BI hA hB]
  have ha := cayley_inverseA_norm K AI hk hA'
  have hb := cayley_inverseB_norm K BI hk hB
  have he := cayley_error_norm X₁ K hk
  let E := commutator X₀ K+X₁
  have hd : ‖E+cayleyError X₁ K‖ ≤ ‖E‖+(3/2:ℝ)*‖X₁‖*‖K‖^2 :=
    (norm_add_le _ _).trans (add_le_add_left he _)
  change ‖AI*(E+cayleyError X₁ K)*BI‖ ≤ _
  calc
    _ ≤ ‖AI*(E+cayleyError X₁ K)‖*‖BI‖ := norm_mul_le _ _
    _ ≤ (‖AI‖*‖E+cayleyError X₁ K‖)*‖BI‖ := by gcongr <;> exact norm_mul_le _ _
    _ ≤ ((2*‖(1:R)‖)*(‖E‖+(3/2:ℝ)*‖X₁‖*‖K‖^2))*(2*‖(1:R)‖) := by gcongr
    _ = _ := by dsimp [E]; ring
end Norm

end
end UnifiedSpectralRigidityLean.V05
