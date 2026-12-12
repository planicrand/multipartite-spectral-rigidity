import MultipartiteRigidityLean.RankEstimate

/-! AM–GM part of the rank bound. The two families are the discarded
eigenvalues and the remaining eigenvalues of the full-rank principal minor. -/
namespace MultipartiteRigidityLean

open scoped BigOperators

theorem product_sq_le_mean_pow {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    (∏ i, (a i)^2) ≤ ((∑ i, (a i)^2)/(k:ℝ))^k := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hW : (∑ _ : Fin k, 1/(k:ℝ)) = 1 := by
    simp [nsmul_eq_mul, hkr.ne']
  have h := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin k)))
    (fun _ => 1/(k:ℝ)) (fun i => (a i)^2)
    (fun _ _ => by positivity) hW (fun _ _ => sq_nonneg _)
  have h' := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ =>
    Real.rpow_nonneg (sq_nonneg (a i)) _)) h k
  rw [← Finset.prod_pow] at h'
  have he (i : Fin k) : (((a i)^2)^(1/(k:ℝ)))^k = (a i)^2 := by
    rw [← Real.rpow_mul_natCast (sq_nonneg (a i)), one_div_mul_cancel hkr.ne', Real.rpow_one]
  simp_rw [he] at h'
  rw [← Finset.mul_sum] at h'
  simp only [one_div] at h'
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using h'

theorem determinant_envelope {r k : ℕ} (hk : 0 < k) {D : ℝ}
    (large : Fin r → ℝ) (tail : Fin k → ℝ)
    (hl : ∀ i, |large i| ≤ (r+k:ℝ))
    (ht : ∑ i, (tail i)^2 ≤ D^2)
    (hd : 1 ≤ (∏ i, (large i)^2) * ∏ i, (tail i)^2) :
    1 ≤ (r+k:ℝ)^(2*r)*(D^2/(k:ℝ))^k := by
  have h0 : (0:ℝ) ≤ r+k := by positivity
  have ha (i : Fin r) : (large i)^2 ≤ (r+k:ℝ)^2 := by
    rw [← sq_abs (large i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hl i) _
  have hua : (∏ i, (large i)^2) ≤ (r+k:ℝ)^(2*r) := by
    calc
      _ ≤ ∏ _ : Fin r, (r+k:ℝ)^2 := Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => ha i)
      _ = _ := by simp [pow_mul]
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hub : (∏ i, (tail i)^2) ≤ (D^2/(k:ℝ))^k :=
    (product_sq_le_mean_pow hk tail).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht hkr.le) k)
  exact hd.trans (mul_le_mul hua hub (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

end MultipartiteRigidityLean
