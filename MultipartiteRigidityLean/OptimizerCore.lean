import MultipartiteRigidityLean.NormIdentity

/-! One full case of the limiting squared-distance optimizer: no exceptions. -/
namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

theorem sum_int_sq_ge_two {ι : Type} [Fintype ι]
    (a : ι → ℤ) (hsum : ∑ i, a i = 0) (hne : ∃ i, a i ≠ 0) :
    2 ≤ ∑ i, (a i)^2 := by
  classical
  obtain ⟨i,hi⟩ := hne
  have hother : ∃ j, j ≠ i ∧ a j ≠ 0 := by
    by_contra! h
    have he : ∑ j, a j = a i :=
      Finset.sum_eq_single i (fun j _ hji => h j hji) (fun hni => (hni (Finset.mem_univ i)).elim)
    exact hi (he.symm.trans hsum)
  obtain ⟨j,hji,hj⟩ := hother
  have hone (k : ι) (hk : a k ≠ 0) : 1 ≤ (a k)^2 := by
    rcases lt_or_gt_of_ne hk with h | h
    · have h' : a k ≤ -1 := by omega
      nlinarith only [mul_nonneg (show 0 ≤ -1-a k by omega) (show 0 ≤ 1-a k by omega)]
    · have h' : 1 ≤ a k := by omega
      nlinarith only [mul_nonneg (show 0 ≤ a k-1 by omega) (show 0 ≤ a k+1 by omega)]
  have hh : (∑ k ∈ ({i,j} : Finset ι), (a k)^2) ≤ ∑ k, (a k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
  rw [Finset.sum_pair (Ne.symm hji)] at hh
  linarith only [hone i hi,hone j hj,hh]

theorem nonzero_balanced_offsets_strict {r : ℕ} (hr : 3 ≤ r) (α : Fin r → ℤ)
    (hsum : ∑ i, α i = 0) (hne : ∃ i, α i ≠ 0) :
    2*(gap (r:ℝ))^2 < frobeniusSq (centering r *
      Matrix.diagonal (fun i => (α i : ℝ)) * centering r) := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < r := by omega
  have hrR0 : (0:ℝ) < r := by exact_mod_cast hr0
  have hs : ∑ i, (α i : ℝ) = 0 := by exact_mod_cast hsum
  have h2 : (2:ℝ) ≤ ∑ i, (α i : ℝ)^2 := by exact_mod_cast (sum_int_sq_ge_two α hsum hne)
  have hcoef : 1 - 2/(r:ℝ) = ((r:ℝ)-2)/r := by
    field_simp [hrR0.ne'] <;> ring
  have hpos : 0 ≤ 1 - 2/(r:ℝ) := by rw [hcoef]; exact div_nonneg (by linarith) hrR0.le
  have hm := mul_le_mul_of_nonneg_left h2 hpos
  have hg := gap_sq_lt_centered hrR
  rw [centeredDiagonal_frobenius hr0, hs]
  rw [← hcoef] at hg
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  linarith only [hm,hg]

theorem no_exceptions_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (he : T.exc = 0) (hne : ∃ i, T.offset i ≠ 0) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  haveI : IsEmpty (Fin T.exc) := by rw [he]; infer_instance
  have hs : ∑ i, T.offset i = 0 := by simpa [he] using T.offset_sum
  have hm : incidenceReal T * (incidenceReal T)ᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  have hf := nonzero_balanced_offsets_strict hr T.offset hs hne
  unfold limitSqL2 topShift centeredBlock
  rw [hm, add_zero]
  unfold frobeniusSq offsetDiagonal at *
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
    zero_add, add_zero, Matrix.neg_apply, neg_sq]
  exact hf

theorem int_neg_le_sq (x : ℤ) : -x ≤ x^2 := by
  by_cases h : 0 ≤ x
  · nlinarith only [mul_nonneg h (show 0 ≤ x+1 by omega)]
  · have hm : x ≤ -1 := by omega
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) (show x+1 ≤ 0 by omega)]

theorem offset_square_budget {r : ℕ} (T : Template r) :
    (T.exc : ℝ) ≤ ∑ i, (T.offset i : ℝ)^2 := by
  have h : (∑ i, -(T.offset i)) ≤ ∑ i, (T.offset i)^2 :=
    Finset.sum_le_sum (fun i _ => int_neg_le_sq (T.offset i))
  rw [Finset.sum_neg_distrib,T.offset_sum,neg_neg] at h
  exact_mod_cast h

theorem all_zero_columns_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hex : 0 < T.exc) (hzero : ∀ i j, T.incidence i j = false) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  have hr0 : 0 < r := by omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hrR0 : (0:ℝ) < r := by exact_mod_cast hr0
  have hh1 : (1:ℝ) ≤ T.exc := by exact_mod_cast hex
  have hh2 : (1:ℝ) ≤ (T.exc:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (T.exc:ℝ)-1 by linarith)
      (show 0 ≤ (T.exc:ℝ)+1 by linarith)]
  have hC : incidenceReal T = 0 := by ext i j; simp [incidenceReal,hzero]
  have hz : topShift T = -(T.exc:ℝ) * baseline (r:ℝ) := by
    simp [topShift,columnWeight,hC,topColumn_zero hrR,nsmul_eq_mul]
  have hs : ∑ i, (T.offset i : ℝ) = -(T.exc:ℝ) := by exact_mod_cast T.offset_sum
  have hf : frobeniusSq (centeredBlock T) =
      (1 - 2/(r:ℝ)) * (∑ i, (T.offset i:ℝ)^2) + (T.exc:ℝ)^2/(r:ℝ)^2 := by
    unfold centeredBlock
    simp only [hC,Matrix.zero_mul,add_zero]
    have hneg (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
    rw [hneg]
    unfold offsetDiagonal
    rw [centeredDiagonal_frobenius hr0,hs,neg_sq]
  have hc : 0 ≤ 1 - 2/(r:ℝ) := by
    have h := (div_le_iff₀ hrR0).mpr (show (2:ℝ) ≤ 1*r by linarith)
    linarith
  have hc' : (1 - 2/(r:ℝ)) + 1/(r:ℝ)^2 = (baseline (r:ℝ))^2 := by
    unfold baseline
    field_simp [hrR0.ne'] <;> ring
  have hx := mul_le_mul_of_nonneg_left (hh1.trans (offset_square_budget T)) hc
  have hy := div_le_div_of_nonneg_right hh2 (sq_nonneg (r:ℝ))
  have hN : (baseline (r:ℝ))^2 ≤ frobeniusSq (centeredBlock T) := by
    rw [hf, ← hc']; linarith only [hx,hy]
  have hZ : (baseline (r:ℝ))^2 ≤ (topShift T)^2 := by
    rw [hz,mul_pow,neg_sq]
    have h := mul_le_mul_of_nonneg_right hh2 (sq_nonneg (baseline (r:ℝ)))
    simpa only [one_mul] using h
  have hg : (gap (r:ℝ))^2 < (baseline (r:ℝ))^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (gap_lt_baseline hrR))
      (show 0 < baseline (r:ℝ)+gap (r:ℝ) by linarith [gap_pos hrR, gap_lt_baseline hrR])]
  unfold limitSqL2
  linarith only [hN,hZ,hg,frobeniusSq_nonneg (smallBlock T)]

end MultipartiteRigidityLean
