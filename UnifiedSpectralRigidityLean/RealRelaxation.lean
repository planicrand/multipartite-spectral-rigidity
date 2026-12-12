import MultipartiteRigidityLean.MiddleColumn

namespace UnifiedSpectralRigidityLean
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators

noncomputable def meanSq {r : ℕ} (v : Fin r → ℝ) : ℝ :=
  (∑ i, (v i)^2)/(r:ℝ)

noncomputable def relaxedOffset {r : ℕ} (v : Fin r → ℝ) (i : Fin r) : ℝ :=
  -1/(r:ℝ) - ((v i)^2-meanSq v)/(1-2/(r:ℝ))

noncomputable def realRelaxedValue {r : ℕ} (v : Fin r → ℝ) : ℝ :=
  ((r:ℝ)-1)/(r:ℝ)^2 - 2*meanSq v + (∑ i, (v i)^2)^2 -
    (∑ i, ((v i)^2-meanSq v)^2)/(1-2/(r:ℝ))

noncomputable def projectedOffsetCost {r : ℕ} (q β : Fin r → ℝ) : ℝ :=
  frobeniusSq (centering r * (Matrix.diagonal β + Matrix.vecMulVec q q) * centering r)

private theorem centered_mulVec_idempotent {r : ℕ} (hr : 0 < r) (q : Fin r → ℝ) :
    centering r *ᵥ (centering r *ᵥ q) = centering r *ᵥ q := by
  rw [Matrix.mulVec_mulVec, centering_idempotent hr]

private theorem projected_outer_eq {r : ℕ} (q : Fin r → ℝ) :
    centering r * Matrix.vecMulVec q q * centering r =
      Matrix.vecMulVec (centering r *ᵥ q) (centering r *ᵥ q) := by
  let P := centering r
  have hpt : Pᵀ = P := centering_transpose r
  have h (a b : Fin r) : (P * Matrix.vecMulVec q q) a b = (P *ᵥ q) a * q b := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  ext i j
  change (P * Matrix.vecMulVec q q * P) i j = Matrix.vecMulVec (P *ᵥ q) (P *ᵥ q) i j
  rw [Matrix.mul_apply]
  simp only [h, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  exact congrArg (fun A : Square r => A j k * q k) hpt

/-- The exact completed square behind v0.2, valid even for nonbinary q. -/
theorem projectedCost_completeSquare {r : ℕ} (hr : 3 ≤ r) (q β : Fin r → ℝ)
    (hβ : ∑ i, β i = -1) :
    let v := centering r *ᵥ q
    projectedOffsetCost q β =
      realRelaxedValue v + (1-2/(r:ℝ)) * ∑ i, (β i - relaxedOffset v i)^2 := by
  let R := (r:ℝ)
  let v := centering r *ᵥ q
  let w : Fin r → ℝ := fun i => (v i)^2
  let a := 1-2/R
  let b := meanSq v
  have hR : (3:ℝ) ≤ R := by change (3:ℝ) ≤ (r:ℝ); exact_mod_cast hr
  have hR0 : R ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by
    have hh : 2/R < (1:ℝ) := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    dsimp [a]
    linarith
  have hv := centered_mulVec_idempotent (by omega : 0 < r) q
  change projectedOffsetCost q β = realRelaxedValue v + a * ∑ i, (β i-relaxedOffset v i)^2
  unfold projectedOffsetCost
  rw [Matrix.mul_add, Matrix.add_mul, projected_outer_eq, frobenius_projected_outer (by omega) β v hv, hβ]
  let t : Fin r → ℝ := fun i => β i+1/R
  let u : Fin r → ℝ := fun i => w i-b
  have ht : (∑ i, t i) = 0 := by
    simp only [t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hβ]
    change -1 + R*(1/R) = 0
    rw [mul_one_div_cancel hR0]; ring
  have hu : (∑ i, u i) = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change (∑ i, w i) - R*((∑ i, w i)/R) = 0
    rw [mul_div_cancel₀ _ hR0, sub_self]
  have hβ2 : (∑ i, (β i)^2) = (∑ i, (t i)^2)+1/R := by
    have he (i : Fin r) : (β i)^2 = (t i)^2-(2/R)*t i+(1/R)^2 := by
      dsimp only [t]; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht, mul_zero, sub_zero]
    change (∑ i, (t i)^2) + R*(1/R)^2 = _
    congr 1
    field_simp [hR0] <;> ring
  have hβw : (∑ i, β i*w i) = (∑ i, t i*u i)-b := by
    have he (i : Fin r) : β i*w i = t i*u i+b*β i-(1/R)*u i := by
      dsimp only [t,u]; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hβ, hu, mul_zero, sub_zero]
    ring
  have hsq : (∑ i, (β i-relaxedOffset v i)^2) =
      (∑ i, (t i)^2)+(2/a)*(∑ i, t i*u i)+(∑ i, (u i)^2)/a^2 := by
    have he (i : Fin r) : (β i-relaxedOffset v i)^2 =
        (t i)^2+(2/a)*(t i*u i)+(u i)^2/a^2 := by
      change (β i-(-1/R-u i/a))^2 = _
      dsimp only [t]; ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  change a * (∑ i, (β i)^2) + (-1:ℝ)^2/R^2 + 2*(∑ i, β i*w i) + (∑ i, w i)^2 =
    ((R-1)/R^2-2*b+(∑ i,w i)^2-(∑ i,(u i)^2)/a) + a*(∑ i,(β i-relaxedOffset v i)^2)
  rw [hβ2,hβw,hsq]
  have hc : a*(1/R) + (-1:ℝ)^2/R^2 = (R-1)/R^2 := by
    dsimp only [a]
    field_simp [hR0] <;> ring
  calc
    _ = a*(∑ i, (t i)^2) + (a*(1/R)+(-1:ℝ)^2/R^2) +
      2*((∑ i, t i*u i)-b) + (∑ i,w i)^2 := by ring
    _ = _ := by
      rw [hc]
      field_simp [hR0,ha0] <;> ring

theorem relaxedOffset_sum {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) :
    ∑ i, relaxedOffset v i = -1 := by
  have hR : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold relaxedOffset meanSq
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ (-1:ℝ) hR, mul_div_cancel_left₀ (∑ i, (v i)^2) hR,
    sub_self, zero_div, sub_zero]

/-- The minimum is attained at exactly one real offset vector on the affine hyperplane. -/
theorem projectedCost_real_minimum {r : ℕ} (hr : 3 ≤ r) (q : Fin r → ℝ) :
    let v := centering r *ᵥ q
    (∑ i, relaxedOffset v i) = -1 ∧
    ∀ β : Fin r → ℝ, (∑ i, β i) = -1 →
      realRelaxedValue v ≤ projectedOffsetCost q β ∧
      (projectedOffsetCost q β = realRelaxedValue v ↔ β = relaxedOffset v) := by
  let v := centering r *ᵥ q
  let a := 1-2/(r:ℝ)
  have hR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ha : 0 < a := by
    have hh : 2/(r:ℝ) < (1:ℝ) := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    dsimp [a]; linarith
  refine ⟨relaxedOffset_sum (by omega) v, ?_⟩
  intro β hβ
  have hw := projectedCost_completeSquare hr q β hβ
  change projectedOffsetCost q β = realRelaxedValue v + a * ∑ i, (β i-relaxedOffset v i)^2 at hw
  rw [hw]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  constructor
  · intro he
    have hz : (∑ i, (β i-relaxedOffset v i)^2) = 0 := by
      have hm : a * (∑ i, (β i-relaxedOffset v i)^2) = 0 := by linarith only [he]
      exact (mul_eq_zero.mp hm).resolve_left ha.ne'
    funext j
    have hj := Finset.single_le_sum (f := fun i => (β i-relaxedOffset v i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hz] at hj
    have hsq : (β j-relaxedOffset v j)^2 = 0 := le_antisymm hj (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero hsq)
  · intro h
    change β = relaxedOffset v at h
    change realRelaxedValue v + a*(∑ i,(β i-relaxedOffset v i)^2) = realRelaxedValue v
    simp [h]

private theorem sum_apply_binary {r : ℕ} (q : Fin r → ℝ)
    (hq : ∀ i, q i = 0 ∨ q i = 1) (f : ℝ → ℝ) :
    (∑ i, f (q i)) = ((r:ℝ)-(∑ i, q i))*f 0+(∑ i,q i)*f 1 := by
  have h (i : Fin r) : f (q i) = f 0+q i*(f 1-f 0) := by
    rcases hq i with e | e <;> rw [e] <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The value for the endpoint support size j=r-2. -/
theorem projectedCost_real_endpoint {r : ℕ} (hr : 4 ≤ r) (q : Fin r → ℝ)
    (hq : ∀ i, q i = 0 ∨ q i = 1) (hs : ∑ i, q i = (r:ℝ)-2) :
    realRelaxedValue (centering r *ᵥ q) = 2-3/(r:ℝ)-9/(r:ℝ)^2 := by
  let R := (r:ℝ)
  let k := R-2
  let v := centering r *ᵥ q
  have hR : (4:ℝ) ≤ R := by change (4:ℝ) ≤ (r:ℝ); exact_mod_cast hr
  have hR0 : R ≠ 0 := by linarith
  have hk0 : k ≠ 0 := by dsimp [k]; linarith
  have ha0 : 1-2/R ≠ 0 := by
    have hh : 2/R < (1:ℝ) := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hv (i : Fin r) : v i = q i - k/R := by
    simp [v, centering, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      Matrix.mulVec, dotProduct, allOnes, hs, k, R, div_eq_mul_inv, mul_comm]
  have H (f : ℝ → ℝ) : (∑ i, f (v i)) = (R-k)*f (-k/R)+k*f (1-k/R) := by
    simp_rw [hv]
    exact (sum_apply_binary q hq (fun t => f (t-k/R))).trans (by rw [hs]; simp [R,k]; ring)
  have hw : (∑ i, (v i)^2) = (R-k)*(-k/R)^2+k*(1-k/R)^2 := H (fun t => t^2)
  have hvar : (∑ i, ((v i)^2-meanSq v)^2) =
      (R-k)*((-k/R)^2-meanSq v)^2+k*((1-k/R)^2-meanSq v)^2 :=
    H (fun t => (t^2-meanSq v)^2)
  change realRelaxedValue v = 2-3/R-9/R^2
  unfold realRelaxedValue
  rw [hvar]
  unfold meanSq
  rw [hw]
  change (R-1)/R^2 - 2*(_ / R) + _ - _/(1-2/R) = _
  rw [show 1-2/R=k/R by dsimp [k]; field_simp]
  dsimp only [k]
  field_simp [hR0, show R-2 ≠ 0 by linarith] <;> ring


theorem real_endpoint_gt_candidate {r : ℕ} (hr : 4 ≤ r) :
    (gap (r:ℝ))^2 < 2-3/(r:ℝ)-9/(r:ℝ)^2 := by
  by_cases h : r = 4
  · subst r
    norm_num [gap]
  · have h5 : (5:ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
    have hpos : (0:ℝ) < r := by linarith
    have h1 : 3/(r:ℝ) ≤ (3:ℝ)/5 :=
      (div_le_iff₀ hpos).mpr (by nlinarith only [h5])
    have h2 : 9/(r:ℝ)^2 ≤ (9:ℝ)/25 := by
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) h5 2
      nlinarith only [hh]
    have h3 : 0 < gap (r:ℝ) := gap_pos (by linarith)
    have h4 : gap (r:ℝ) < 1 := by
      unfold gap
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
    nlinarith only [h1,h2,mul_pos h3 (show 0 < 1-gap (r:ℝ) by linarith),h4]

end UnifiedSpectralRigidityLean
