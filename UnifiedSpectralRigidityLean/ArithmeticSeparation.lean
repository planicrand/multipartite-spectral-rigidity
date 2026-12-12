import UnifiedSpectralRigidityLean.TraceParity
import MultipartiteRigidityLean.NormIdentity
import MultipartiteRigidityLean.FiniteComparison

namespace UnifiedSpectralRigidityLean
open MultipartiteRigidityLean Matrix Filter
open scoped Matrix BigOperators

noncomputable abbrev integerReals : Subring ℝ := (Int.castRingHom ℝ).range

private theorem int_mem (z : ℤ) : (z : ℝ) ∈ integerReals := ⟨z, rfl⟩
private theorem nat_mem (n : ℕ) : (n : ℝ) ∈ integerReals := by
  exact ⟨(n : ℤ), by simp⟩

private def IntEntries {I J : Type} (A : Matrix I J ℝ) : Prop :=
  ∀ i j, A i j ∈ integerReals

private theorem IntEntries.mul {I J K : Type} [Fintype J]
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} (ha : IntEntries A) (hb : IntEntries B) :
    IntEntries (A*B) := fun i k => by
      rw [Matrix.mul_apply]
      exact integerReals.sum_mem fun j _ => integerReals.mul_mem (ha i j) (hb j k)

private theorem IntEntries.sub {I J : Type} {A B : Matrix I J ℝ}
    (ha : IntEntries A) (hb : IntEntries B) : IntEntries (A-B) :=
  fun i j => integerReals.sub_mem (ha i j) (hb i j)

private theorem IntEntries.add {I J : Type} {A B : Matrix I J ℝ}
    (ha : IntEntries A) (hb : IntEntries B) : IntEntries (A+B) :=
  fun i j => integerReals.add_mem (ha i j) (hb i j)

private theorem IntEntries.smul {I J : Type} {A : Matrix I J ℝ} {t : ℝ}
    (ht : t ∈ integerReals) (ha : IntEntries A) : IntEntries (t • A) :=
  fun i j => integerReals.mul_mem ht (ha i j)

private theorem IntEntries.one {I : Type} [DecidableEq I] :
    IntEntries (1 : Matrix I I ℝ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem int_ones (r : ℕ) : IntEntries (allOnes r) :=
  fun _ _ => integerReals.one_mem

private theorem int_incidence {r : ℕ} (T : Template r) : IntEntries (incidenceReal T) := by
  intro i j
  cases h : T.incidence i j <;> simp [incidenceReal, h]

private theorem int_offset {r : ℕ} (T : Template r) : IntEntries (offsetDiagonal T) := by
  intro i j
  by_cases h : i = j
  · subst j
    simpa [offsetDiagonal] using int_mem (T.offset i)
  · simp [offsetDiagonal, Matrix.diagonal_apply_ne _ h]

private theorem int_adj {I : Type} (G : Adj I) : IntEntries (matrix G) := by
  intro i j
  cases h : G i j <;> simp [matrix, h]

private theorem int_frob {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} (ha : IntEntries A) : frobeniusSq A ∈ integerReals :=
  integerReals.sum_mem fun i _ => integerReals.sum_mem fun j _ =>
    integerReals.pow_mem (ha i j) 2

private theorem frob_smul {I J : Type} [Fintype I] [Fintype J]
    (t : ℝ) (A : Matrix I J ℝ) : frobeniusSq (t • A) = t^2 * frobeniusSq A := by
  unfold frobeniusSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Clearing the scalar denominator in the leading correction. -/
theorem topShift_integral_scaled {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    ((r:ℝ)*((r:ℝ)-1)) * topShift T ∈ integerReals := by
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hD : (r:ℝ)*((r:ℝ)-1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  unfold topShift
  rw [Finset.mul_sum]
  apply integerReals.sum_mem
  intro j _
  unfold topColumn
  rw [mul_div_cancel₀ _ hD]
  apply integerReals.sub_mem
  · exact integerReals.pow_mem
      (integerReals.sum_mem fun i _ => int_incidence T i j) 2
  · exact integerReals.pow_mem (integerReals.sub_mem (nat_mem r) integerReals.one_mem) 2

/-- Clearing the denominator of the exceptional block entry by entry. -/
theorem smallBlock_integral_scaled {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    IntEntries (((r:ℝ)-1) • smallBlock T) := by
  let C := incidenceReal T
  let a := (r:ℝ)-1
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have ha : a ≠ 0 := by dsimp [a]; linarith
  have haZ : a ∈ integerReals := integerReals.sub_mem (nat_mem r) integerReals.one_mem
  have hM : a • leadingInv r = (-a) • (1 : Square r) + allOnes r := by
    unfold leadingInv
    change a • (-(1 : Square r) + (1/a) • allOnes r) = _
    rw [smul_add, smul_neg, neg_smul, smul_smul, mul_one_div_cancel ha, one_smul]
  have hA : IntEntries (a • leadingInv r) := by
    rw [hM]
    exact ((IntEntries.one (I := Fin r)).smul (integerReals.neg_mem haZ)).add (int_ones r)
  have hC : IntEntries C := int_incidence T
  change IntEntries (a • (matrix T.exceptional - Cᵀ * leadingInv r * C))
  rw [smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  have hCt : IntEntries Cᵀ := fun i j => hC j i
  exact ((int_adj T.exceptional).smul haZ).sub ((hCt.mul hA).mul hC)

/-- The trace identity uses idempotence to lose two powers of the denominator
relative to entrywise squaring of the doubly projected matrix. -/
theorem projected_frobenius_trace {r : ℕ} (hr : 0 < r)
    (V : Square r) (hs : Vᵀ = V) :
    frobeniusSq (-(centering r * V * centering r)) =
      Matrix.trace ((V * centering r) * (V * centering r)) := by
  let P := centering r
  have hPP : P * P = P := centering_idempotent hr
  have hPT : Pᵀ = P := centering_transpose r
  have hn (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
  change frobeniusSq (-(P*V*P)) = Matrix.trace ((V*P)*(V*P))
  rw [hn, frobenius_trace, Matrix.transpose_mul, Matrix.transpose_mul, hPT, hs]
  have h1 : P*V*P*(P*(V*P)) = P*((V*P)*(V*P)) := by
    calc
      _ = P*V*(P*P)*V*P := by noncomm_ring
      _ = _ := by rw [hPP]; noncomm_ring
  rw [h1, Matrix.trace_mul_comm P]
  congr 1
  calc
    _ = V*P*V*(P*P) := by noncomm_ring
    _ = _ := by rw [hPP]; noncomm_ring

theorem centeredBlock_integral_scaled {r : ℕ} (hr : 0 < r) (T : Template r) :
    (r:ℝ)^2 * frobeniusSq (centeredBlock T) ∈ integerReals := by
  let V := offsetDiagonal T + incidenceReal T * (incidenceReal T)ᵀ
  let P := centering r
  have hV : IntEntries V :=
    (int_offset T).add ((int_incidence T).mul (fun i j => int_incidence T j i))
  have hs : Vᵀ = V := by simp [V, offsetDiagonal, Matrix.transpose_mul]
  have hR : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hP : IntEntries ((r:ℝ) • P) := by
    change IntEntries ((r:ℝ) • (1 - (1/(r:ℝ)) • allOnes r))
    rw [smul_sub, smul_smul, mul_one_div_cancel hR, one_smul]
    exact (IntEntries.one.smul (nat_mem r)).sub (int_ones r)
  have hQ := hV.mul hP
  have hTr : Matrix.trace ((V*((r:ℝ) • P)) * (V*((r:ℝ) • P))) ∈ integerReals :=
    integerReals.sum_mem fun i _ => hQ.mul hQ i i
  change (r:ℝ)^2 * frobeniusSq (-(P*V*P)) ∈ integerReals
  rw [projected_frobenius_trace hr V hs]
  have hscale : (V*((r:ℝ) • P)) * (V*((r:ℝ) • P)) =
      (r:ℝ)^2 • ((V*P)*(V*P)) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two]
  rw [hscale, Matrix.trace_smul, smul_eq_mul] at hTr
  exact hTr

/-- The v0.2 denominator bound with a nonnegative integer witness. -/
theorem limitSqL2_lattice {r : ℕ} (hr : 3 ≤ r) (T : Template r) :
    ∃ z : ℤ, 0 ≤ z ∧ (r:ℝ)^2 * ((r:ℝ)-1)^2 * limitSqL2 T = z := by
  let R := (r:ℝ)
  let a := R-1
  have hR : R ∈ integerReals := nat_mem r
  have ha : a ∈ integerReals := integerReals.sub_mem hR integerReals.one_mem
  have h1 := integerReals.pow_mem (topShift_integral_scaled (by omega : 2 ≤ r) T) 2
  simp only [mul_pow] at h1
  have h2 := integerReals.mul_mem (integerReals.pow_mem ha 2)
    (centeredBlock_integral_scaled (by omega : 0 < r) T)
  have h3 := int_frob (smallBlock_integral_scaled (by omega : 2 ≤ r) T)
  rw [frob_smul] at h3
  have h := integerReals.add_mem (integerReals.add_mem h1 h2)
    (integerReals.mul_mem (integerReals.pow_mem hR 2) h3)
  have hE : (R^2*a^2) * limitSqL2 T ∈ integerReals := by
    convert h using 1
    unfold limitSqL2
    change (R^2*a^2) * _ = _
    ring
  obtain ⟨z, hz⟩ := hE
  change (z:ℝ) = _ at hz
  refine ⟨z, ?_, hz.symm⟩
  have h0 : 0 ≤ (R^2*a^2) * limitSqL2 T := by
    unfold limitSqL2
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (add_nonneg (sq_nonneg _) (frobeniusSq_nonneg _)) (frobeniusSq_nonneg _))
  rw [← hz] at h0
  exact_mod_cast h0

private theorem real_trace_sq_pair {n : ℕ} {A : Square n} (hA : IntEntries A) :
    ∃ m k : ℤ, A.trace = (m:ℝ) ∧ (A*A).trace = (m:ℝ)+2*(k:ℝ) := by
  classical
  have h (i j : Fin n) : ∃ z : ℤ, (z:ℝ) = A i j := hA i j
  choose f hf using h
  let B : Matrix (Fin n) (Fin n) ℤ := f
  have hB (i j : Fin n) : ((B i j : ℤ):ℝ) = A i j := hf i j
  obtain ⟨k,hk⟩ := trace_square_sub_trace_two_mul B
  refine ⟨B.trace,k,?_,?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum, hB]
  · have he : (A*A).trace = ((B*B).trace:ℤ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hB]
    rw [he, hk]
    push_cast <;> ring

private theorem trace_scaled_square {n : ℕ} (d : ℝ) (A : Square n) :
    ((d • A)*(d • A)).trace = d^2*(A*A).trace := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Matrix.trace_smul, smul_eq_mul]

/-- v0.3: the scaled limit lies in the nonnegative even integers. -/
theorem limitSqL2_even_lattice {r : ℕ} (hr : 3 ≤ r) (T : Template r) :
    ∃ z : ℤ, 0 ≤ z ∧ (r:ℝ)^2 * ((r:ℝ)-1)^2 * limitSqL2 T = 2*(z:ℝ) := by
  let R := (r:ℝ)
  let a := R-1
  let d := R*a
  let V := offsetDiagonal T + incidenceReal T * (incidenceReal T)ᵀ
  let P := centering r
  let M := d • (V*P)
  let U := d • smallBlock T
  have hR0 : R ≠ 0 := by
    change (r:ℝ) ≠ 0
    exact_mod_cast (show r ≠ 0 by omega)
  have ha : a ∈ integerReals := integerReals.sub_mem (nat_mem r) integerReals.one_mem
  have hV : IntEntries V :=
    (int_offset T).add ((int_incidence T).mul (fun i j => int_incidence T j i))
  have hs : Vᵀ = V := by simp [V, offsetDiagonal, Matrix.transpose_mul]
  have hP : IntEntries (R • P) := by
    change IntEntries (R • (1-(1/R) • allOnes r))
    rw [smul_sub,smul_smul,mul_one_div_cancel hR0,one_smul]
    exact (IntEntries.one.smul (nat_mem r)).sub (int_ones r)
  have hM : IntEntries M := by
    change IntEntries ((R*a) • (V*P))
    rw [mul_comm R a, ← smul_smul, ← Matrix.mul_smul]
    exact (hV.mul hP).smul ha
  have hU : IntEntries U := by
    change IntEntries ((R*a) • smallBlock T)
    rw [← smul_smul]
    exact (smallBlock_integral_scaled (by omega : 2 ≤ r) T).smul (nat_mem r)
  have hc : d*topShift T ∈ integerReals :=
    topShift_integral_scaled (by omega : 2 ≤ r) T
  obtain ⟨z,hz⟩ := hc
  change (z:ℝ) = d*topShift T at hz
  obtain ⟨m,k,hMt,hMs⟩ := real_trace_sq_pair hM
  obtain ⟨u,l,hUt,hUs⟩ := real_trace_sq_pair hU
  have hTM : M.trace = -(d*(centeredBlock T).trace) := by
    change (d • (V*P)).trace = -(d*(-(P*V*P)).trace)
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_neg, mul_neg, neg_neg]
    congr 1
    symm
    calc
      (P*V*P).trace = (P*(P*V)).trace := Matrix.trace_mul_comm (P*V) P
      _ = (P*V).trace := by rw [← Matrix.mul_assoc, show P*P=P from centering_idempotent (by omega : 0 < r)]
      _ = (V*P).trace := Matrix.trace_mul_comm P V
  have hTU : U.trace = d*(smallBlock T).trace := by
    change (d • smallBlock T).trace = _
    rw [Matrix.trace_smul, smul_eq_mul]
  have hbalR : (z:ℝ)-(m:ℝ)+(u:ℝ)=0 := by
    rw [hz, ← hMt, ← hUt, hTM, hTU]
    have he := congrArg (d * ·) (correction_trace_zero (by omega : 2 ≤ r) T)
    simp only [mul_add, mul_zero] at he
    linarith only [he]
  have hbal : z-m+u=0 := by exact_mod_cast hbalR
  have hFM : (M*M).trace = d^2*frobeniusSq (centeredBlock T) := by
    change ((d • (V*P))*(d • (V*P))).trace = d^2*frobeniusSq (-(P*V*P))
    rw [trace_scaled_square, projected_frobenius_trace (by omega : 0 < r) V hs]
  have hFU : (U*U).trace = d^2*frobeniusSq (smallBlock T) := by
    change ((d • smallBlock T)*(d • smallBlock T)).trace = _
    rw [trace_scaled_square, frobenius_trace,smallBlock_transpose]
  obtain ⟨v,hv⟩ := square_sub_self_two_mul z
  have hsum : z^2+(m+2*k)+(u+2*l)=2*(m+v+k+l) := by
    rw [hv]
    omega
  have hE : R^2*a^2*limitSqL2 T = 2*((m+v+k+l:ℤ):ℝ) := by
    have hcast : (z:ℝ)^2+((m:ℝ)+2*(k:ℝ))+((u:ℝ)+2*(l:ℝ))=
        2*((m+v+k+l:ℤ):ℝ) := by exact_mod_cast hsum
    rw [← hMs, ← hUs, hFM, hFU, hz] at hcast
    convert hcast using 1
    unfold limitSqL2 d
    ring
  refine ⟨m+v+k+l, ?_, hE⟩
  have h0 : 0 ≤ R^2*a^2*limitSqL2 T := by
    unfold limitSqL2
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (add_nonneg (sq_nonneg _) (frobeniusSq_nonneg _)) (frobeniusSq_nonneg _))
  rw [hE] at h0
  exact_mod_cast (show (0:ℝ) ≤ ((m+v+k+l:ℤ):ℝ) by linarith only [h0])

/-- Arithmetic separation in the manuscript, without effective finite-n claims. -/
theorem limiting_arithmetic_separation {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (hnB : ¬ (∀ᶠ n in atTop, Iso (graph T n) (balanced r n)))
    (hnH : ¬ (∀ᶠ n in atTop, Iso (graph T n) (graph (spare r i) n))) :
    let g := 2/((r:ℝ)^2*((r:ℝ)-1)^2)
    2*(gap (r:ℝ))^2 + g ≤ limitSqL2 T ∧
    Real.sqrt (4*(gap (r:ℝ))^2+2*g) ≤ limitL1 T ∧
    2*gap (r:ℝ) < Real.sqrt (4*(gap (r:ℝ))^2+2*g) := by
  let R := (r:ℝ)
  let D := R^2*(R-1)^2
  let s := gap R
  have hR : (3:ℝ) ≤ R := by change (3:ℝ) ≤ (r:ℝ); exact_mod_cast hr
  have hD : 0 < D := mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
  have hs : 0 < s := gap_pos hR
  have hstrict : 2*s^2 < limitSqL2 T := by
    apply lt_of_not_ge
    intro hh
    have hshape := template_small_limit_has_shape hr T i (Or.inl hh)
    have hB := (template_balanced_dichotomy hr T).resolve_left hnB
    apply hnH
    filter_upwards [hshape,hB] with n h h'
    exact h.resolve_left h'
  obtain ⟨z,_,hz⟩ := limitSqL2_even_lattice hr T
  obtain ⟨w,_,hw⟩ := limitSqL2_even_lattice hr (spare r i)
  rw [spare_limitSqL2 hr i] at hw
  change D * limitSqL2 T = 2*(z:ℝ) at hz
  change D * (2*s^2) = 2*(w:ℝ) at hw
  have hWZ : w < z := by
    have hh := mul_lt_mul_of_pos_left hstrict hD
    rw [hw,hz] at hh
    exact_mod_cast (show (w:ℝ) < (z:ℝ) by linarith only [hh])
  have hplus : 2*(w:ℝ)+2 ≤ 2*(z:ℝ) := by exact_mod_cast (show 2*w+2 ≤ 2*z by omega)
  rw [← hz, ← hw] at hplus
  have hgap : 2*s^2 + 2/D ≤ limitSqL2 T := by
    have he : D*(2*s^2+2/D) = D*(2*s^2)+2 := by field_simp [hD.ne'] <;> ring
    exact (mul_le_mul_left hD).mp (by rw [he]; exact hplus)
  change 2*s^2 + 2/D ≤ limitSqL2 T ∧
    Real.sqrt (4*s^2+2*(2/D)) ≤ limitL1 T ∧
    2*s < Real.sqrt (4*s^2+2*(2/D))
  refine ⟨hgap, Real.sqrt_le_iff.mpr ⟨limitL1_nonneg (by omega) T, ?_⟩, ?_⟩
  · have hc := limit_two_distance_inequality (by omega : 2 ≤ r) T
    linarith only [hc, hgap]
  · have hg : 0 < 2/D := by positivity
    have hz : (2*s)^2 < 4*s^2+2*(2/D) := by nlinarith only [hg]
    have hh := Real.sqrt_lt_sqrt (sq_nonneg (2*s)) hz
    rwa [Real.sqrt_sq (by positivity)] at hh


/-- For an individual nonoptimal template, half the explicit limiting gap
separates its squared distance from the candidate at all sufficiently large n. -/
theorem eventually_sqL2_margin {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (hnB : ¬ (∀ᶠ n in atTop, Iso (graph T n) (balanced r n)))
    (hnH : ¬ (∀ᶠ n in atTop, Iso (graph T n) (graph (spare r i) n))) :
    ∀ᶠ n in atTop,
      sqL2 (templateRoots (spare r i) n) (balancedRoots r n) +
          1/((r:ℝ)^2*((r:ℝ)-1)^2) <
      sqL2 (templateRoots T n) (balancedRoots r n) := by
  let D := (r:ℝ)^2*((r:ℝ)-1)^2
  let g := 1/D
  have hR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hD : 0 < D := mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
  have hg : g < 2/D := by
    change 1/D < 2/D
    exact (div_lt_div_iff_of_pos_right hD).mpr (by norm_num)
  have hlim := (template_sqL2_limit (by omega : 2 ≤ r) (spare r i)).add
    (tendsto_const_nhds (x := g))
  apply hlim.eventually_lt (template_sqL2_limit (by omega : 2 ≤ r) T)
  rw [spare_limitSqL2 hr i]
  exact (add_lt_add_left hg _).trans_le (limiting_arithmetic_separation hr T i hnB hnH).1


/-- The same eventual margin holds simultaneously for a finite family. -/
theorem eventually_sqL2_margin_finset {r : ℕ} (hr : 3 ≤ r) (F : Finset (Template r)) (i : Fin r)
    (hnB : ∀ T ∈ F, ¬ (∀ᶠ n in atTop, Iso (graph T n) (balanced r n)))
    (hnH : ∀ T ∈ F, ¬ (∀ᶠ n in atTop, Iso (graph T n) (graph (spare r i) n))) :
    ∀ᶠ n in atTop, ∀ T ∈ F,
      sqL2 (templateRoots (spare r i) n) (balancedRoots r n) +
          1/((r:ℝ)^2*((r:ℝ)-1)^2) <
      sqL2 (templateRoots T n) (balancedRoots r n) :=
  (F.eventually_all).mpr fun T hT => eventually_sqL2_margin hr T i (hnB T hT) (hnH T hT)


theorem eventually_l1_margin {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (hnB : ¬ (∀ᶠ n in atTop, Iso (graph T n) (balanced r n)))
    (hnH : ¬ (∀ᶠ n in atTop, Iso (graph T n) (graph (spare r i) n))) :
    let s := gap (r:ℝ)
    let g := 2/((r:ℝ)^2*((r:ℝ)-1)^2)
    let m := (Real.sqrt (4*s^2+2*g)-2*s)/2
    0 < m ∧ ∀ᶠ n in atTop,
      l1 (templateRoots (spare r i) n) (balancedRoots r n) + m <
      l1 (templateRoots T n) (balancedRoots r n) := by
  let s := gap (r:ℝ)
  let g := 2/((r:ℝ)^2*((r:ℝ)-1)^2)
  let b := Real.sqrt (4*s^2 + 2*g)
  let m := (b-2*s)/2
  change 0 < m ∧ ∀ᶠ n in atTop, _ + m < _
  obtain ⟨_, hL, hP⟩ := limiting_arithmetic_separation hr T i hnB hnH
  change b ≤ limitL1 T at hL
  change 2*s < b at hP
  have hm : 0 < m := by dsimp only [m]; linarith
  refine ⟨hm, ?_⟩
  have ht := (template_l1_limit (by omega : 2 ≤ r) (spare r i)).add
    (tendsto_const_nhds (x := m))
  apply ht.eventually_lt (template_l1_limit (by omega : 2 ≤ r) T)
  rw [(spare_limit_values hr i).1]
  change 2*s+m < limitL1 T
  dsimp only [m]
  linarith only [hL,hP]

end UnifiedSpectralRigidityLean
