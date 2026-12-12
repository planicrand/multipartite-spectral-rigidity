import MultipartiteRigidityLean.QuotientSpectrum

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix
set_option maxHeartbeats 1000000

noncomputable def constantProjection (r : ℕ) : Square r := 1 - centering r

theorem centering_transpose (r : ℕ) : (centering r)ᵀ = centering r := by
  ext i j
  simp [centering, allOnes, Matrix.one_apply, eq_comm]

theorem constantProjection_transpose (r : ℕ) :
    (constantProjection r)ᵀ = constantProjection r := by
  simp [constantProjection, centering_transpose]

theorem constantProjection_eq (r : ℕ) :
    constantProjection r = (1/(r:ℝ)) • allOnes r := by
  unfold constantProjection centering
  abel

theorem leading_eq_projection {r : ℕ} (hr : 0 < r) :
    leading r = (r:ℝ) • constantProjection r - 1 := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [leading, constantProjection_eq, smul_smul, mul_one_div, div_self hn, one_smul]

theorem projection_products {r : ℕ} (hr : 0 < r) :
    constantProjection r * constantProjection r = constantProjection r ∧
      constantProjection r * centering r = 0 ∧ centering r * constantProjection r = 0 := by
  have hP := centering_idempotent hr
  unfold constantProjection
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP] <;> abel

noncomputable def splitGenerator {r : ℕ} (A : Square r) : Square r :=
  (1/(r:ℝ)) • (centering r * A * constantProjection r -
    constantProjection r * A * centering r)

theorem splitGenerator_skew {r : ℕ} {A : Square r} (hA : Aᵀ = A) :
    (splitGenerator A)ᵀ = -splitGenerator A := by
  simp only [splitGenerator, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    centering_transpose, constantProjection_transpose, hA, ← Matrix.mul_assoc,
    ← smul_neg, neg_sub]

theorem split_first_coefficient {r : ℕ} (hr : 0 < r) (A : Square r) :
    leading r * splitGenerator A + (A - splitGenerator A * leading r) =
      constantProjection r * A * constantProjection r + centering r * A * centering r := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let P := centering r
  let U := constantProjection r
  let K := splitGenerator A
  obtain ⟨hUU,hUP,hPU⟩ := projection_products hr
  change U*U=U at hUU
  change U*P=0 at hUP
  change P*U=0 at hPU
  have hUK : U*K = (1/(r:ℝ)) • (-(U*A*P)) := by
    change U * ((1/(r:ℝ)) • (P*A*U-U*A*P)) = _
    simp [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hUP,hUU]
  have hKU : K*U = (1/(r:ℝ)) • (P*A*U) := by
    change ((1/(r:ℝ)) • (P*A*U-U*A*P))*U = _
    simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, hUU,hPU,
      Matrix.mul_zero, sub_zero]
  have hdecomp : A = U*A*U + U*A*P + P*A*U + P*A*P := by
    have h : U + P = 1 := by unfold U P constantProjection; abel
    calc
      A = (U+P)*A*(U+P) := by rw [h, Matrix.one_mul,Matrix.mul_one]
      _ = _ := by noncomm_ring
  rw [leading_eq_projection hr]
  change ((r:ℝ) • U - 1)*K+(A-K*((r:ℝ) • U-1)) = _
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, hUK,hKU,smul_smul,mul_one_div,div_self hn,one_smul]
  calc
    _ = A - U*A*P - P*A*U := by abel
    _ = _ := by nth_rw 1 [hdecomp]; abel

theorem QuadraticJet.first_residual {J R : Type} [AddCommGroup R] [Module ℝ R]
    [TopologicalSpace R] [ContinuousSMul ℝ R] {l : Filter J}
    {t : J → ℝ} {f : J → R} {a b c : R} (h : QuadraticJet l t f a b c)
    (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ j in l, t j ≠ 0) :
    Tendsto (fun j => (t j)⁻¹ • (f j - a) - b) l (𝓝 0) := by
  obtain ⟨k,hk,he⟩ := h
  have hv := ht.smul hk
  rw [zero_smul] at hv
  apply hv.congr'
  filter_upwards [he,hne] with j hj hn
  rw [hj, show a+t j • b+(t j)^2 • k j-a=t j • b+(t j)^2 • k j by abel,
    smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
    pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  abel

noncomputable def secondRotated {r : ℕ} (A : Square r) (n : ℕ) : Square r :=
  NormedSpace.exp ℝ ((n:ℝ)⁻¹ • (-splitGenerator A)) *
    ((n:ℝ) • leading r + A) *
    NormedSpace.exp ℝ ((n:ℝ)⁻¹ • splitGenerator A)

theorem secondRotation_matrix_error {r : ℕ} (hr : 0 < r) (A : Square r) :
    Tendsto (fun n : ℕ => secondRotated A n -
      ((n:ℝ) • leading r + (constantProjection r * A * constantProjection r +
        centering r * A * centering r))) atTop (𝓝 0) := by
  let K := splitGenerator A
  let b := constantProjection r * A * constantProjection r + centering r * A * centering r
  have hf : QuadraticJet (𝓝 (0:ℝ)) id (fun t => leading r+t • A) (leading r) A 0 :=
    ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall (by simp)⟩
  have hj := matrix_exp_conj_quadraticJet K (leading r) A 0
    (fun t => leading r+t • A) hf
  change QuadraticJet _ _ _ _ (leading r * splitGenerator A + (A - splitGenerator A * leading r)) _ at hj
  rw [split_first_coefficient hr] at hj
  have ht : Tendsto (id : ℝ → ℝ) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, id t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨k,hk,hk'⟩ := hj
  have hq : QuadraticJet (𝓝[≠] (0:ℝ)) id
      (fun t => NormedSpace.exp ℝ (t • (-K)) * (leading r+t • A) *
        NormedSpace.exp ℝ (t • K)) (leading r) b _ :=
    ⟨k, hk.mono_left nhdsWithin_le_nhds, hk'.filter_mono nhdsWithin_le_nhds⟩
  have hh := hq.first_residual ht he
  have hparam : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_inf.2
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact inv_ne_zero (by exact_mod_cast hn.ne')
  apply (hh.comp hparam).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((n:ℝ)⁻¹)⁻¹ •
      (NormedSpace.exp ℝ ((n:ℝ)⁻¹ • (-K)) * (leading r+(n:ℝ)⁻¹ • A) *
        NormedSpace.exp ℝ ((n:ℝ)⁻¹ • K) - leading r) - b = _
  rw [inv_inv, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_add, smul_smul,
    mul_inv_cancel₀ hn',one_smul]
  change secondRotated A n - (n:ℝ) • leading r - b = secondRotated A n - ((n:ℝ) • leading r + b)
  abel

end MultipartiteRigidityLean
