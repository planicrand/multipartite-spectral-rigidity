import MultipartiteRigidityLean.QuadraticJet

namespace MultipartiteRigidityLean
open Filter Asymptotics NormedSpace
open scoped Topology

/-- The real one-parameter exponential has its usual quadratic expansion,
with a coefficient limit in the norm topology. -/
theorem exp_quadraticJet {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (S : R) : QuadraticJet (𝓝 (0:ℝ)) id (fun t => exp ℝ (t • S)) 1 S ((1/2:ℝ) • S^2) := by
  let c : R := (1/2:ℝ) • S^2
  let err (t : ℝ) := exp ℝ (t • S) - (1 + t • S + t^2 • c)
  have hp (t : ℝ) :
      (expSeries ℝ R).partialSum 3 (t • S) = 1 + t • S + t^2 • c := by
    simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,expSeries_apply_eq,Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,
      Nat.cast_one,Nat.cast_ofNat,inv_one,one_smul,pow_zero,pow_one]
    dsimp [c]
    rw [smul_pow,smul_smul,smul_smul]
    congr 1
    rw [mul_comm]
    rw [one_div]
  have ht : Tendsto (fun t : ℝ => t • S) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0:ℝ)).smul (tendsto_const_nhds (x := S))
  have ho := ((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 3).comp_tendsto ht
  have ho' : err =O[𝓝 0] fun t : ℝ => ‖t • S‖^3 := by
    simpa only [Function.comp_def,zero_add,hp,err] using ho
  obtain ⟨K,hK⟩ := isBigO_iff.mp ho'
  let v (t : ℝ) := (t^2)⁻¹ • err t
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ t : ℝ in 𝓝 0, ‖v t‖ ≤ (K*‖S‖^3)*‖t‖ := by
      filter_upwards [hK] with t h
      by_cases ht0 : t = 0
      · simp [v,ht0]
      · have htN : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
        have ht2 : 0 < ‖t‖^2 := sq_pos_of_ne_zero htN
        have hh : ‖err t‖ ≤ K*(‖t‖*‖S‖)^3 := by
          rw [Real.norm_of_nonneg (show 0 ≤ ‖t • S‖^3 by positivity),norm_smul] at h
          exact h
        dsimp [v]
        rw [norm_smul,norm_inv,norm_pow,inv_mul_eq_div]
        apply (div_le_iff₀ ht2).mpr
        rw [Real.norm_eq_abs] at hh ⊢
        nlinarith only [hh]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    simpa using (tendsto_const_nhds (x := K*‖S‖^3)).mul (continuous_norm.tendsto (0:ℝ))
  refine ⟨fun t => c+v t, by simpa [c] using (tendsto_const_nhds (x := c)).add hv,?_⟩
  apply Eventually.of_forall
  intro t
  change exp ℝ (t • S) = 1 + t • S + t^2 • (c + v t)
  by_cases ht0 : t = 0
  · simp [ht0]
  · rw [smul_add]
    have hv' : t^2 • v t = err t := by
      change t^2 • ((t^2)⁻¹ • err t) = err t
      rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 ht0),one_smul]
    rw [hv']
    dsimp only [err]
    abel


/-- Square roots of affine functions in the squared parameter, including
negative offsets, have an exact continuous divided difference. -/
theorem sqrt_quadraticJet (α : ℝ) :
    QuadraticJet (𝓝 (0:ℝ)) id (fun t => Real.sqrt (1+α*t^2)) 1 0 (α/2) := by
  let k (t : ℝ) := α/(Real.sqrt (1+α*t^2)+1)
  have ht : Tendsto (fun t : ℝ => 1+α*t^2) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := α)).mul ((continuous_id.tendsto (0:ℝ)).pow 2))
  have hs : Tendsto (fun t : ℝ => Real.sqrt (1+α*t^2)) (𝓝 0) (𝓝 1) := by
    simpa only [Real.sqrt_one,Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp ht
  refine ⟨k,?_,?_⟩
  · have hh := (tendsto_const_nhds (x := α)).div
      (hs.add (tendsto_const_nhds (x := (1:ℝ)))) (show (1:ℝ)+1 ≠ 0 by norm_num)
    simpa [k,show (1:ℝ)+1=2 by norm_num] using hh
  · have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+α*t^2 :=
      (tendsto_const_nhds (x := (0:ℝ))).eventually_lt ht (by norm_num)
    filter_upwards [he] with t ht
    simp only [id_eq,smul_zero,add_zero,smul_eq_mul]
    dsimp [k]
    have hn : Real.sqrt (1+α*t^2)+1 ≠ 0 := by positivity
    field_simp [hn]
    nlinarith only [Real.sq_sqrt ht.le]


open scoped Matrix

theorem matrix_exp_orthogonal {I : Type} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : Kᵀ = -K) (t : ℝ) :
    exp ℝ (t • K) * (exp ℝ (t • K))ᵀ = 1 := by
  have hskew : (t • K)ᵀ = -(t • K) := by
    rw [Matrix.transpose_smul,hK,smul_neg]
  rw [← Matrix.exp_transpose,hskew,← Matrix.exp_add_of_commute ℝ _ _ (Commute.refl _).neg_right,
    add_neg_cancel,exp_zero]

theorem matrix_exp_quadraticJet {I : Type} [Fintype I] [DecidableEq I] (K : Matrix I I ℝ) :
    QuadraticJet (𝓝 (0:ℝ)) id (fun t => exp ℝ (t • K)) 1 K ((1/2:ℝ) • K^2) := by
  letI : SeminormedRing (Matrix I I ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix I I ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix I I ℝ) := Matrix.linftyOpNormedAlgebra
  exact exp_quadraticJet K

theorem matrix_exp_conj_quadraticJet {I : Type} [Fintype I] [DecidableEq I]
    (K A B C : Matrix I I ℝ) (f : ℝ → Matrix I I ℝ)
    (hf : QuadraticJet (𝓝 (0:ℝ)) id f A B C) :
    QuadraticJet (𝓝 (0:ℝ)) id (fun t => exp ℝ (t • (-K)) * f t * exp ℝ (t • K))
      A (A*K+(B-K*A))
      (A*((1/2:ℝ) • K^2)+(B-K*A)*K+(C-K*B+((1/2:ℝ) • K^2)*A)) := by
  have ht : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
  have h := ((matrix_exp_quadraticJet (-K)).mul hf ht).mul (matrix_exp_quadraticJet K) ht
  simpa only [one_mul,mul_one, neg_mul, ← sub_eq_add_neg, neg_sq] using h

end MultipartiteRigidityLean
