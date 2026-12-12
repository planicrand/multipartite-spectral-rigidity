import MultipartiteRigidityLean.FullColumn
namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

theorem frobenius_rankOne_add {r : ℕ} (A : Square r) (v : Fin r → ℝ) :
    frobeniusSq (A + Matrix.vecMulVec v v) =
      frobeniusSq A + 2*(v ⬝ᵥ (A *ᵥ v)) + (∑ i, (v i)^2)^2 := by
  unfold frobeniusSq
  have he (i j : Fin r) : ((A + Matrix.vecMulVec v v) i j)^2 =
      (A i j)^2 + 2*(v i*(A i j*v j)) + (v i)^2*(v j)^2 := by
    simp [Matrix.add_apply,Matrix.vecMulVec_apply]; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Matrix.mulVec,dotProduct]
  rw [← Finset.sum_mul,pow_two]

theorem frobenius_projected_outer {r : ℕ} (hr : 0 < r) (α v : Fin r → ℝ)
    (hv : centering r *ᵥ v = v) :
    frobeniusSq (centering r * Matrix.diagonal α * centering r + Matrix.vecMulVec v v) =
      (1-2/(r:ℝ))*(∑ i, (α i)^2) + (∑ i, α i)^2/(r:ℝ)^2 +
        2*(∑ i, α i*(v i)^2) + (∑ i, (v i)^2)^2 := by
  let P := centering r
  let D := diagonal α
  have hdot : v ⬝ᵥ ((P*D*P) *ᵥ v) = ∑ i, α i*(v i)^2 := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,real_transpose_dot]
    simp only [P,centering_transpose,hv]
    exact real_dot_mulVec_diagonal α v
  rw [frobenius_rankOne_add,centeredDiagonal_frobenius hr,hdot]

theorem integer_weight_budget (c w wmax : ℝ) (x : ℤ)
    (hc : 0 ≤ c) (hlo : wmax-c ≤ w) (hhi : w ≤ wmax) :
    -c*(x:ℝ) ≤ c*(x:ℝ)^2 + 2*(x:ℝ)*(w-wmax) := by
  have hn' : -(x:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast int_neg_le_sq x
  have hp' : (x:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast (by simpa using int_neg_le_sq (-x) : x ≤ x^2)
  by_cases hx : 0 ≤ (x:ℝ)
  · nlinarith only [mul_nonneg hc (sub_nonneg.mpr hp'),mul_nonneg hx (show 0 ≤ w-wmax+c by linarith)]
  · nlinarith only [mul_nonneg hc (show 0 ≤ (x:ℝ)^2+(x:ℝ) by linarith),
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (sub_nonpos.mpr hhi)]

theorem offset_sum_singleton {r : ℕ} (T : Template r) (hex : T.exc = 1) :
    ∑ i, (T.offset i:ℝ) = -1 := by
  have hh := T.offset_sum
  rw [hex] at hh
  exact_mod_cast hh

theorem centered_budget_sum {r : ℕ} (T : Template r) (hex : T.exc = 1)
    (c wmax : ℝ) (v : Fin r → ℝ) (hc : 0 ≤ c)
    (hlo : ∀ i, wmax-c ≤ (v i)^2) (hhi : ∀ i, (v i)^2 ≤ wmax) :
    c-2*wmax ≤ c*(∑ i, (T.offset i:ℝ)^2) + 2*(∑ i, (T.offset i:ℝ)*(v i)^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => integer_weight_budget c ((v i)^2) wmax (T.offset i) hc (hlo i) (hhi i))
  have hS := offset_sum_singleton T hex
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hS] at h
  simp only [mul_assoc, ← Finset.mul_sum] at h
  linarith only [h]

theorem column_vec_sq_sum {r : ℕ} (hr : 0 < r) (T : Template r) (j : Fin T.exc) :
    ∑ i, ((centering r * incidenceReal T) i j)^2 =
      columnWeight T j * ((r:ℝ)-columnWeight T j)/(r:ℝ) := by
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let k := columnWeight T j
  have hsum : ∑ i, incidenceReal T i j = k := rfl
  have he (i : Fin r) : ((centering r * incidenceReal T) i j)^2 =
      incidenceReal T i j - (2*k/(r:ℝ))*incidenceReal T i j + (k/(r:ℝ))^2 := by
    rw [projected_incidence_entry]
    change (incidenceReal T i j - (1/(r:ℝ))*k)^2 = _
    by_cases hi : T.incidence i j = true <;> simp [incidenceReal,hi] <;> ring
  change ∑ i, ((centering r * incidenceReal T) i j)^2 = k*((r:ℝ)-k)/(r:ℝ)
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> ring

theorem singleton_middle_norm {r : ℕ} (hr : 3 ≤ r) (T : Template r) (hex : T.exc = 1)
    (j : Fin T.exc) (hk : 2 ≤ columnWeight T j) (hkr : columnWeight T j ≤ (r:ℝ)-2) :
    (baseline (r:ℝ))^2 ≤ frobeniusSq (centeredBlock T) := by
  have hr0 : 0 < r := by omega
  have hR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0:ℝ) < r := by linarith
  have hn : (r:ℝ) ≠ 0 := hR0.ne'
  let P := centering r
  let D := offsetDiagonal T
  let C := incidenceReal T
  let k := columnWeight T j
  let v : Fin r → ℝ := fun i => (P*C) i j
  let c := 1-2/(r:ℝ)
  let a := k/(r:ℝ)
  let b := 1-a
  let w := max (a^2) (b^2)
  have hk' : (2:ℝ) ≤ k := hk
  have hkr' : k ≤ (r:ℝ)-2 := hkr
  have hca : (2:ℝ)/(r:ℝ) ≤ a := div_le_div_of_nonneg_right hk' hR0.le
  have hb_eq : b = ((r:ℝ)-k)/(r:ℝ) := by dsimp [b,a]; field_simp
  have hcb : (2:ℝ)/(r:ℝ) ≤ b := by
    rw [hb_eq]
    exact div_le_div_of_nonneg_right (show (2:ℝ) ≤ (r:ℝ)-k by linarith) hR0.le
  have hc : 0 ≤ c := by
    dsimp [c]
    rw [sub_nonneg]
    exact (div_le_iff₀ hR0).mpr (by linarith)
  have he (i : Fin r) : (v i)^2 = a^2 ∨ (v i)^2 = b^2 := by
    dsimp only [v,P,C]
    rw [projected_incidence_entry]
    change (incidenceReal T i j - (1/(r:ℝ))*k)^2 = a^2 ∨ (incidenceReal T i j - (1/(r:ℝ))*k)^2 = b^2
    by_cases hi : T.incidence i j = true
    · right; simp [incidenceReal,hi,b,a]; ring
    · left; simp [incidenceReal,hi,a]; ring
  have hdiff : a^2-b^2 = 2*a-1 := by dsimp [b]; ring
  have hlo (i : Fin r) : w-c ≤ (v i)^2 := by
    have hz : (0:ℝ) ≤ 2/(r:ℝ) := by positivity
    have hcb' : (2:ℝ)/(r:ℝ) ≤ 1-a := hcb
    have h₁ : a^2-b^2 ≤ c := by rw [hdiff]; dsimp [c]; linarith only [hcb',hz]
    have h₂ : b^2-a^2 ≤ c := by
      rw [show b^2-a^2 = -(a^2-b^2) by ring,hdiff]
      dsimp [c]
      linarith only [hca,hz]
    dsimp [w]
    rcases he i with hi | hi
    · rw [hi,sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith
    · rw [hi,sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith
  have hhi (i : Fin r) : (v i)^2 ≤ w := by
    rcases he i with hi | hi <;> rw [hi] <;> dsimp [w]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv : P*ᵥ v = v := by
    ext i
    have hp : P*(P*C)=P*C := by rw [← Matrix.mul_assoc,centering_idempotent hr0]
    exact congrFun (congrFun hp i) j
  have hG : (P*C)*(P*C)ᵀ = Matrix.vecMulVec v v := by
    haveI : Unique (Fin T.exc) := by rw [hex]; infer_instance
    ext a b
    rw [Matrix.mul_apply,Fintype.sum_unique (f := fun x => (P*C) a x * (P*C)ᵀ x b)]
    simp only [Matrix.vecMulVec_apply, Matrix.transpose_apply,v]
    rw [Subsingleton.elim (default : Fin T.exc) j]
  have hnrm : frobeniusSq (centeredBlock T) =
      c*(∑ i, (T.offset i:ℝ)^2) + 1/(r:ℝ)^2 +
        2*(∑ i, (T.offset i:ℝ)*(v i)^2) + (∑ i, (v i)^2)^2 := by
    unfold centeredBlock
    have hneg (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
    rw [hneg,Matrix.mul_add,Matrix.add_mul,centered_gram_factor]
    change frobeniusSq (P*D*P+(P*C)*(P*C)ᵀ) = _
    rw [hG]
    unfold P D offsetDiagonal
    rw [frobenius_projected_outer hr0 _ v hv,offset_sum_singleton T hex]
    norm_num [c]
  have hvsum : (∑ i, (v i)^2) = k*b := by
    change (∑ i, ((centering r * incidenceReal T) i j)^2) = _
    rw [column_vec_sq_sum hr0 T j]
    change k*((r:ℝ)-k)/(r:ℝ) = k*b
    rw [hb_eq]
    ring
  have hvsum' : (∑ i, (v i)^2) = ((r:ℝ)-k)*a := by
    rw [hvsum,hb_eq]
    dsimp [a]
    ring
  have ha : 0 ≤ a := le_trans (by positivity) hca
  have hb : 0 ≤ b := le_trans (by positivity) hcb
  have hw : 4*w ≤ (∑ i, (v i)^2)^2 := by
    rw [show 4*w = max (4*a^2) (4*b^2) by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]]
    apply max_le
    · rw [hvsum']
      have hh := pow_le_pow_left₀ (show 0 ≤ 2*a by positivity)
        (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ (r:ℝ)-k by linarith) ha) 2
      nlinarith only [hh]
    · rw [hvsum]
      have hh := pow_le_pow_left₀ (show 0 ≤ 2*b by positivity)
        (mul_le_mul_of_nonneg_right hk' hb) 2
      nlinarith only [hh]
  have hcbase : c+1/(r:ℝ)^2 = (baseline (r:ℝ))^2 := by
    dsimp [c,baseline]
    field_simp <;> ring
  rw [hnrm,← hcbase]
  have hx := centered_budget_sum T hex c w v hc hlo hhi
  have hw0 : 0 ≤ w := (sq_nonneg _).trans (le_max_left _ _)
  calc
    _ ≤ ((c-2*w)+4*w)+1/(r:ℝ)^2 := by linarith only [hw0]
    _ ≤ (c*(∑ i, (T.offset i:ℝ)^2) + 2*(∑ i, (T.offset i:ℝ)*(v i)^2) +
      (∑ i, (v i)^2)^2)+1/(r:ℝ)^2 := add_le_add_right (add_le_add hx hw) _
    _ = _ := by ring

end MultipartiteRigidityLean
