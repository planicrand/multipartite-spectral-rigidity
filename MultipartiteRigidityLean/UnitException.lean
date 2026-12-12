import MultipartiteRigidityLean.OptimizerCore

namespace MultipartiteRigidityLean
open scoped Matrix BigOperators

theorem singleton_unit_limitSqL2 {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (he : T.exc = 1)
    (hinc : ∀ j l, T.incidence j l = decide (j = i)) :
    limitSqL2 T = 2*(gap (r:ℝ))^2 + frobeniusSq (centeredBlock T) := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hk (l : Fin T.exc) : columnWeight T l = 1 := by
    simp [columnWeight,incidenceReal,hinc]
  have hz : topShift T = -gap (r : ℝ) := by
    simp [topShift,hk,topColumn_one hrR,he]
  let l : Fin T.exc := ⟨0,by omega⟩
  haveI : Subsingleton (Fin T.exc) := by rw [he]; infer_instance
  have hS (a b : Fin T.exc) : smallBlock T a b = gap (r:ℝ) := by
    rw [Subsingleton.elim b a,smallBlock_diagonal,hk,schurDiag_one hrR]
  unfold limitSqL2
  rw [hz,neg_sq]
  have hs : frobeniusSq (smallBlock T) = (gap (r:ℝ))^2 := by
    simp [frobeniusSq,hS,he]
  rw [hs]
  ring

theorem singleton_unit_offsets_of_le {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (he : T.exc = 1)
    (hinc : ∀ j l, T.incidence j l = decide (j = i))
    (hval : limitSqL2 T ≤ 2*(gap (r:ℝ))^2) :
    ∀ j, T.offset j = if j=i then -1 else 0 := by
  rw [singleton_unit_limitSqL2 hr T i he hinc] at hval
  have hnorm : frobeniusSq (centeredBlock T) = 0 := by
    linarith [frobeniusSq_nonneg (centeredBlock T)]
  let α (j : Fin r) : ℝ := (T.offset j : ℝ) + if j=i then 1 else 0
  have hgram : offsetDiagonal T + incidenceReal T * (incidenceReal T)ᵀ = Matrix.diagonal α := by
    ext j k
    simp only [offsetDiagonal,Matrix.add_apply,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.transpose_apply,incidenceReal,hinc,decide_eq_true_eq,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,he,one_nsmul,α]
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k; simp
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk,Ne.symm hk]
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk]
    · by_cases hjk : j=k <;> simp [hj,hk,hjk]
  have h0 : 0 < r := by omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by exact_mod_cast h0
  have hcoeff : (0:ℝ) < 1-2/(r:ℝ) := by
    have h' := (div_lt_iff₀ hr0).mpr (show (2:ℝ) < 1*r by linarith)
    linarith
  have hz : frobeniusSq (centering r * Matrix.diagonal α * centering r) = 0 := by
    unfold centeredBlock at hnorm
    rw [hgram] at hnorm
    simpa only [frobeniusSq,Matrix.neg_apply,neg_sq] using hnorm
  rw [centeredDiagonal_frobenius h0] at hz
  have hn : 0 ≤ (∑ j, α j)^2/(r:ℝ)^2 := by positivity
  have hs : 0 ≤ ∑ j, (α j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have ht : ∑ j, (α j)^2 = 0 := by
    by_contra! h
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hcoeff (lt_of_le_of_ne hs (Ne.symm h))) hn)) hz
  intro j
  have hle : (α j)^2 ≤ ∑ k, (α k)^2 :=
    Finset.single_le_sum (f := fun k => (α k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [ht] at hle
  have hj : α j = 0 := by simpa using le_antisymm hle (sq_nonneg _)
  by_cases h : j=i
  · subst j
    have hh : (T.offset i:ℝ) = -1 := by simp [α] at hj; linarith only [hj]
    simp only [if_pos rfl]
    exact_mod_cast hh
  · simp [α,h] at hj
    simp only [if_neg h]
    exact_mod_cast hj

end MultipartiteRigidityLean
