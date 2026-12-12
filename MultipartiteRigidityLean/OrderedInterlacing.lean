import MultipartiteRigidityLean.Interlacing

namespace MultipartiteRigidityLean

/-- A descending list's i-th entry is above q exactly when at least
 i+1 entries are above q. Strict comparison also handles repeated roots. -/
theorem filter_gt_index (rs : List ℝ) (h : rs.Pairwise (· ≥ ·))
    (q : ℝ) (i : Nat) (hi : i < rs.length) :
    i+1 ≤ (rs.filter fun r => decide (r > q)).length ↔ q < rs[i]! := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons a rs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases hqa : q < a
    · cases i with
      | zero => simp [List.filter_cons, hqa, List.getElem!_cons_zero]
      | succ i =>
        have hi' : i < rs.length := by simpa using hi
        have hh := ih ht i hi'
        simpa [List.filter_cons, hqa, List.getElem!_cons_succ] using hh
    · have hf : (rs.filter fun r => decide (r > q)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hm
        have hr : r ≤ q := (ha r hm).trans (le_of_not_gt hqa)
        simp [not_lt_of_ge hr]
      have hh : (a::rs)[i]! ≤ q := by
        have hm : (a::rs)[i]! ∈ a::rs := by
          rw [getElem!_pos (a::rs) i hi]
          exact List.getElem_mem hi
        rcases List.mem_cons.mp hm with he | he
        · rw [he]
          exact le_of_not_gt hqa
        · exact (ha _ he).trans (le_of_not_gt hqa)
      have hf' : ((a::rs).filter fun r => decide (r > q)) = [] := by
        simp [List.filter_cons,hqa,hf]
      rw [hf']
      exact iff_of_false (by simp) (not_lt_of_ge hh)

theorem entry_le_of_counts {xs ys : List ℝ} (hx : xs.Pairwise (· ≥ ·))
    (hy : ys.Pairwise (· ≥ ·)) (h : ∀ q, tally 1 q ys ≤ tally 1 q xs)
    (i : ℕ) (hi : i < ys.length) (hj : i < xs.length) : ys[i]! ≤ xs[i]! := by
  classical
  by_contra! hbad
  have hw := (filter_gt_index ys hy xs[i]! i hi).mpr hbad
  have hg := h xs[i]!
  simp only [tally,one_mul] at hg
  exact (lt_irrefl _) ((filter_gt_index xs hx xs[i]! i hj).mp (hw.trans hg))

def reverseNeg (xs : List ℝ) : List ℝ := (xs.map Neg.neg).reverse

theorem reverseNeg_sort {xs : List ℝ} (hx : xs.Pairwise (· ≥ ·)) :
    (reverseNeg xs).Pairwise (· ≥ ·) := by
  unfold reverseNeg
  rw [List.pairwise_reverse, List.pairwise_map]
  exact hx.imp (fun {_ _} h => neg_le_neg h)

theorem reverseNeg_count (xs : List ℝ) (q : ℝ) :
    tally 1 q (reverseNeg xs) = tally (-1) q xs := by
  classical
  simp [reverseNeg,tally,List.filter_reverse,List.filter_map,Function.comp_def]

theorem induced_ordered_entries {N m : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    (f : Fin m → Fin N) (hf : Function.Injective f)
    {xs ys : List ℝ} (hx : IsSpectrum A xs) (hy : IsSpectrum (induced A f) ys)
    (i : ℕ) (hi : i < m) :
    ys[i]! ≤ xs[i]! ∧ (reverseNeg ys)[i]! ≤ (reverseNeg xs)[i]! := by
  have hN : m ≤ N := by simpa using Fintype.card_le_of_injective f hf
  have hxL : xs.length = N := by simpa using hx.1
  have hyL : ys.length = m := by simpa using hy.1
  constructor
  · exact entry_le_of_counts hx.2.1 hy.2.1
      (fun q => induced_tally_le A hA f hf xs ys hx hy 1 q) i (by omega) (by omega)
  · apply entry_le_of_counts (reverseNeg_sort hx.2.1) (reverseNeg_sort hy.2.1)
    · intro q
      rw [reverseNeg_count,reverseNeg_count]
      exact induced_tally_le A hA f hf xs ys hx hy (-1) q
    · simpa [reverseNeg,hyL] using hi
    · simpa [reverseNeg,hxL] using hi.trans_le hN

end MultipartiteRigidityLean
