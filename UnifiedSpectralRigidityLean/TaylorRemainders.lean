import MultipartiteRigidityLean.ExponentialJet

namespace UnifiedSpectralRigidityLean
open Filter Asymptotics NormedSpace
open scoped Topology

/-- Quantitative third-order remainder for the rotations of §4. -/
theorem exp_rotation_cubic_remainder {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (S : R) :
    (fun t : ℝ => exp ℝ (t • S) - (1 + t • S + t^2 • ((1/2:ℝ) • S^2)))
      =O[𝓝 0] (fun t : ℝ => t^3) := by
  let c : R := (1/2:ℝ) • S^2
  let e (t : ℝ) := exp ℝ (t • S) - (1 + t • S + t^2 • c)
  have hp (t : ℝ) :
      (expSeries ℝ R).partialSum 3 (t • S) = 1 + t • S + t^2 • c := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, expSeries_apply_eq, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one]
    dsimp [c]
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    rw [mul_comm, one_div]
  have ht : Tendsto (fun t : ℝ => t • S) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0:ℝ)).smul (tendsto_const_nhds (x := S))
  have ho := ((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 3).comp_tendsto ht
  have ho' : e =O[𝓝 0] fun t : ℝ => ‖t • S‖^3 := by
    simpa only [Function.comp_def, zero_add, hp, e] using ho
  obtain ⟨K,hK⟩ := isBigO_iff.mp ho'
  apply isBigO_iff.mpr
  refine ⟨K*‖S‖^3, ?_⟩
  filter_upwards [hK] with t h
  change ‖e t‖ ≤ (K*‖S‖^3)*‖t^3‖
  rw [Real.norm_of_nonneg (show 0 ≤ ‖t • S‖^3 by positivity), norm_smul, mul_pow] at h
  rw [norm_pow]
  calc
    ‖e t‖ ≤ K*(‖t‖^3*‖S‖^3) := h
    _ = _ := by ring

/-- Quartic remainder for the square roots of shifted part sizes. -/
theorem sqrt_part_quartic_remainder (α : ℝ) :
    (fun t : ℝ => Real.sqrt (1+α*t^2) - (1+(α/2)*t^2))
      =O[𝓝 0] (fun t : ℝ => t^4) := by
  have ht : Tendsto (fun t : ℝ => 1+α*t^2) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := α)).mul ((continuous_id.tendsto (0:ℝ)).pow 2))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+α*t^2 :=
    (tendsto_const_nhds (x := (0:ℝ))).eventually_lt ht (by norm_num)
  refine isBigO_iff.mpr ⟨α^2/2, ?_⟩
  filter_upwards [he] with t ht
  let s := Real.sqrt (1+α*t^2)
  have hs : s^2 = 1+α*t^2 := Real.sq_sqrt ht.le
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : 1 ≤ s+1 := by linarith
  have hE : s - (1+(α/2)*t^2) = -(s-1)^2/2 := by nlinarith only [hs]
  have hprod : (s-1)*(s+1) = α*t^2 := by nlinarith only [hs]
  have hA : |s-1| ≤ |α| *t^2 := by
    have hh := congrArg abs hprod
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s+1), abs_mul, abs_of_nonneg (sq_nonneg t)] at hh
    exact (le_mul_of_one_le_right (abs_nonneg _) h1).trans_eq hh
  have hB := pow_le_pow_left₀ (abs_nonneg _) hA 2
  change ‖s-(1+(α/2)*t^2)‖ ≤ α^2/2*‖t^4‖
  rw [hE, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (s-1)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Real.norm_of_nonneg (by positivity : 0 ≤ t^4)]
  rw [mul_pow, sq_abs, sq_abs] at hB
  nlinarith only [hB]

end UnifiedSpectralRigidityLean
