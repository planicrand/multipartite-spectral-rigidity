import MultipartiteRigidityLean.FullColumn
namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

theorem ordinary_column_missing {r : ℕ} (hr : 0 < r) (T : Template r)
    (j : Fin T.exc) (hj : columnWeight T j = (r:ℝ)-1) :
    ∃ i : Fin r, ∀ a, T.incidence a j = decide (a≠i) := by
  classical
  have hc : (supportOfColumn T j).card = r-1 := by
    rw [columnWeight_eq_card,← Nat.cast_one (R := ℝ),← Nat.cast_sub (Nat.succ_le_of_lt hr)] at hj
    exact_mod_cast hj
  have hcomp : (supportOfColumn T j)ᶜ.card = 1 := by
    rw [Finset.card_compl,hc,Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcomp
  refine ⟨i,fun a => ?_⟩
  have ha : ¬ T.incidence a j = true ↔ a=i := by
    calc
      _ ↔ a ∈ (supportOfColumn T j)ᶜ := by simp [supportOfColumn]
      _ ↔ _ := by simp [hi]
  by_cases h : a=i
  · have hn := ha.2 h
    cases hh : T.incidence a j <;> simp_all
  · have hn : T.incidence a j = true := by
      by_contra hh
      exact h (ha.1 hh)
    simp [hn,h]

theorem ordinary_column_gram_row {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (j : Fin T.exc) (i : Fin r) (h : ∀ a, T.incidence a j = decide (a≠i))
    (l : Fin T.exc) :
    ((incidenceReal T)ᵀ * leadingInv r * incidenceReal T) j l = incidenceReal T i l := by
  let C := incidenceReal T
  have hC (a : Fin r) : C a j = leading r i a := by
    by_cases ha : a=i <;>
      simp [C,incidenceReal,h,leading,allOnes,Matrix.one_apply,ha,Ne.symm]
  have hrow (a : Fin r) : (Cᵀ * leadingInv r) j a = (1:Square r) i a := by
    rw [← leading_mul_inv hr]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hC]
  change (Cᵀ * leadingInv r * C) j l = _
  rw [Matrix.mul_apply]
  simp only [hrow]
  rw [← Matrix.mul_apply,Matrix.one_mul]

theorem offdiag_sq_le_frobenius {I : Type} [Fintype I] (A : Matrix I I ℝ)
    {j l : I} (hjl : j ≠ l) :
    (A j l)^2+(A l j)^2 ≤ frobeniusSq A := by
  classical
  have h₁ (i a : I) : (A i a)^2 ≤ ∑ b, (A i b)^2 :=
    Finset.single_le_sum (f := fun b => (A i b)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h₂ : (∑ a ∈ ({j,l} : Finset I), ∑ b, (A a b)^2) ≤ frobeniusSq A :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Finset.sum_pair hjl] at h₂
  exact (add_le_add (h₁ j l) (h₁ l j)).trans h₂

/-- Under the small cost bound an ordinary column represents a genuine twin of
vertices in its missing part, including all edges to the other exceptions. -/
theorem ordinary_absorption_witness {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hval : limitSqL2 T ≤ 2*(gap (r:ℝ))^2) (j : Fin T.exc)
    (hj : columnWeight T j = (r:ℝ)-1) :
    ∃ i : Fin r, (∀ a, T.incidence a j = decide (a≠i)) ∧
      ∀ l : Fin T.exc, T.exceptional j l = T.incidence i l := by
  obtain ⟨i,hi⟩ := ordinary_column_missing (by omega : 0 < r) T j hj
  refine ⟨i,hi,fun l => ?_⟩
  by_cases h : j=l
  · subst l
    rw [T.exceptional_simple.2,hi]
    simp
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hsmall : frobeniusSq (smallBlock T) < 2 := by
    have hgap : gap (r:ℝ) < 1 := lt_trans (gap_lt_baseline hrR) (baseline_lt_one hrR)
    have hgapSq := pow_lt_pow_left₀ hgap (gap_pos hrR).le (by decide : 2 ≠ 0)
    unfold limitSqL2 at hval
    linarith only [hgapSq,hval, frobeniusSq_nonneg (centeredBlock T),sq_nonneg (topShift T)]
  have hs : smallBlock T l j = smallBlock T j l :=
    congrFun (congrFun (smallBlock_transpose T) j) l
  have hb := offdiag_sq_le_frobenius (smallBlock T) h
  rw [hs] at hb
  have hentry : smallBlock T j l = matrix T.exceptional j l - incidenceReal T i l := by
    simp only [smallBlock, Matrix.sub_apply]
    rw [ordinary_column_gram_row (by omega : 2 ≤ r) T j i hi l]
  rw [hentry] at hb
  cases he : T.exceptional j l <;> cases hc : T.incidence i l <;>
    simp_all [matrix,incidenceReal] <;> linarith only [hb,hsmall]

end MultipartiteRigidityLean
