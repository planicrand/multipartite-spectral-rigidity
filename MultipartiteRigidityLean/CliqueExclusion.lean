import MultipartiteRigidityLean.DistanceEnergy

namespace MultipartiteRigidityLean
open scoped BigOperators

theorem negative_energy_gt_of_tally {r : ℕ} (hr : 0 < r) {xs : List ℝ}
    (hxs : xs.Pairwise (· ≥ ·)) {D q : ℝ} (hD : 0 ≤ D) (hq : D < q)
    (ht : r ≤ tally (-1) q xs) : D^2 < exceptionalEnergy r xs := by
  rw [← reverseNeg_count xs q] at ht
  simp only [tally,one_mul] at ht
  have hlen := ht.trans (List.length_filter_le (p:=fun x : ℝ => decide (q < x)) (reverseNeg xs))
  have hj : r-1 < (reverseNeg xs).length := by omega
  have hs : q < (reverseNeg xs)[r-1]! := by
    apply (filter_gt_index _ (reverseNeg_sort hxs) q (r-1) hj).mp
    simpa [Nat.sub_add_cancel hr] using ht
  have hsmall : (max (0:ℝ) (reverseNeg xs)[r-1]!)^2 ≤ positiveTail (r-1) (reverseNeg xs) := by
    unfold positiveTail
    have hi := Finset.single_le_sum
      (f := fun i => if r-1 ≤ i then (max (0:ℝ) (reverseNeg xs)[i]!)^2 else 0)
      (fun i _ => by dsimp only; split <;> positivity) (Finset.mem_range.mpr hj)
    simpa using hi
  have hlt : D^2 < (max (0:ℝ) (reverseNeg xs)[r-1]!)^2 :=
    pow_lt_pow_left₀ ((hq.trans hs).trans_le (le_max_right 0 _)) hD (by decide)
  have hn : 0 ≤ positiveTail 1 xs := by
    apply Finset.sum_nonneg
    intro i _; split <;> positivity
  unfold exceptionalEnergy
  linarith only [hsmall,hlt,hn]

theorem balanced_negative_tally {r L : ℕ} {q : ℝ} (hq : q < L) :
    r ≤ tally (-1) q (balancedRoots (r+1) L) := by
  classical
  unfold tally balancedRoots
  rw [List.filter_append,List.length_append]
  have h : (List.replicate r (-(L:ℝ))).filter (fun x => decide (q < (-1:ℝ)*x)) =
      List.replicate r (-(L:ℝ)) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [List.mem_replicate] at hx
    simp [hx.2,hq]
  have hc : (r+1-1 : ℕ) = r := by omega
  simp only [hc,h,List.length_replicate]
  omega

/-- If r+1 classes each have L representatives and are joined completely
to one another, the induced balanced clique blow-up violates the tail bound. -/
theorem no_large_balanced_clique {N L r : ℕ} (hr : 0 < r) (hl : 0 < L)
    (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 ≤ D) (hL : D < (L:ℝ))
    (hE : exceptionalEnergy r xs ≤ D^2)
    (f : Fin (r+1) × Fin L → Fin N) (hf : Function.Injective f) :
    ¬ (∀ i j, A (f i) (f j) = balanced (r+1) L i j) := by
  intro h
  let e := Fintype.equivFin (Fin (r+1) × Fin L)
  let g := f ∘ e.symm
  let ys := balancedRoots (r+1) L
  have he := balanced_spectrum (show 0 < r+1 by omega) hl
  have hmat : matrix (induced A g) = Matrix.reindex e e (matrix (balanced (r+1) L)) := by
    ext i j
    simp [matrix,induced,g,h,Matrix.reindex_apply,Matrix.submatrix_apply]
  have hy : IsSpectrum (induced A g) ys := by
    refine ⟨?_,he.2.1,?_⟩
    · rw [he.1, Fintype.card_fin]
    · rw [hmat,Matrix.charpoly_reindex]
      exact he.2.2
  let q : ℝ := (D+(L:ℝ))/2
  have hq : D < q := by dsimp [q]; linarith
  have hq' : q < (L:ℝ) := by dsimp [q]; linarith
  have ht := induced_tally_le A hA g (hf.comp e.symm.injective) xs ys hx hy (-1) q
  exact (not_lt_of_ge hE) (negative_energy_gt_of_tally hr hx.2.1 hD hq
    ((balanced_negative_tally hq').trans ht))

end MultipartiteRigidityLean
