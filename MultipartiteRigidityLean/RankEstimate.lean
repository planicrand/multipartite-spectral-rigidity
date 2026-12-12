import MultipartiteRigidityLean.Scalar

/-! The quantitative last step of the bounded-rank proof. -/
namespace MultipartiteRigidityLean

open Filter
open scoped Topology

theorem eventually_det_envelope_lt_one (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, (2*(k:ℝ))^(2*r) * (1/2:ℝ)^k < 1 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (2*r)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h' := (tendsto_const_nhds (x := (2:ℝ)^(2*r))).mul h
  have hl : Tendsto (fun k : ℕ => (2*(k:ℝ))^(2*r) * (1/2:ℝ)^k)
      atTop (𝓝 0) := by simpa only [mul_pow, mul_assoc, mul_zero] using h'
  exact hl.eventually_lt tendsto_const_nhds (by norm_num)

theorem rank_bound_from_det_inequality (r : ℕ) (D : ℝ) :
    ∃ R : ℕ, ∀ m : ℕ, r < m →
    1 ≤ (m:ℝ)^(2*r) * (D^2/((m-r:ℕ):ℝ))^(m-r) → m ≤ R := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (eventually_det_envelope_lt_one r)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*D^2)
  refine ⟨r + max r (max K M), ?_⟩
  intro m hm hdet
  by_contra! hbad
  let k := m-r
  have hkr : r ≤ k := by dsimp [k]; omega
  have hkK : K ≤ k := by dsimp [k]; omega
  have hkM : M ≤ k := by dsimp [k]; omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0<k by dsimp [k]; omega)
  have hcast : (M : ℝ) ≤ k := by exact_mod_cast hkM
  have hratio : D^2/(k:ℝ) ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
  have hmk : (m:ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show m ≤ 2*k by dsimp [k] at *; omega)
  have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) hmk (2*r))
    (pow_le_pow_left₀ (by positivity : 0 ≤ D^2/(k:ℝ)) hratio k) (by positivity) (by positivity)
  exact (not_lt_of_ge (hdet.trans hb)) (hK k hkK)

end MultipartiteRigidityLean
