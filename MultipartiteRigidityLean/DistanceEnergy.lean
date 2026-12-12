import MultipartiteRigidityLean.TailEnergy
import MultipartiteRigidityLean.RankTail
import MultipartiteRigidityLean.BalancedSpectrum

namespace MultipartiteRigidityLean
open scoped BigOperators

theorem sqL2_indexed (xs ys : List ℝ) (h : xs.length = ys.length) :
    sqL2 xs ys = ∑ i ∈ Finset.range xs.length, (xs[i]!-ys[i]!)^2 := by
  induction xs generalizing ys with
  | nil => simp [sqL2]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [sqL2,List.zipWith_cons_cons,List.sum_cons,List.getElem!_cons_succ,
        List.getElem!_cons_zero]
      change (x-y)^2 + sqL2 xs ys = _
      rw [ih ys h',add_comm]

/-- The tail energy is bounded by squared distance to a comparison list
whose positive entries can occur only at the head and whose negative
entries can occur only in the last r-1 positions. -/
theorem energy_le_distance_of_signs {r : ℕ} {xs ys : List ℝ} (hLen : xs.length = ys.length)
    (hPos : ∀ i, i < xs.length → 1 ≤ i → ys[i]! ≤ 0)
    (hNeg : ∀ i, i < xs.length → r-1 ≤ xs.length-1-i → 0 ≤ ys[i]!) :
    exceptionalEnergy r xs ≤ sqL2 xs ys := by
  classical
  let f (j : ℕ) := if r-1 ≤ j then (max 0 (reverseNeg xs)[j]!)^2 else 0
  have hrev : positiveTail (r-1) (reverseNeg xs) =
      ∑ i ∈ Finset.range xs.length,
        if r-1 ≤ xs.length-1-i then (max 0 (-xs[i]!))^2 else 0 := by
    unfold positiveTail
    rw [show (reverseNeg xs).length = xs.length by simp [reverseNeg]]
    change (∑ i ∈ Finset.range xs.length, f i) = _
    rw [← Finset.sum_range_reflect f xs.length]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [f]
    rw [reverseNeg_get (Finset.mem_range.mp hi)]
  unfold exceptionalEnergy
  rw [hrev,sqL2_indexed xs ys hLen]
  unfold positiveTail
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hx : 0 ≤ xs[i]!
  · simp only [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),zero_pow (by decide : 2 ≠ 0),
      ite_self,add_zero]
    by_cases ht : 1 ≤ i
    · simp only [if_pos ht]
      have hy := hPos i hi' ht
      exact pow_le_pow_left₀ hx (show xs[i]! ≤ xs[i]!-ys[i]! by linarith only [hy]) 2
    · simp [ht,sq_nonneg]
  · have hx' : xs[i]! ≤ 0 := le_of_not_ge hx
    simp only [max_eq_left hx',max_eq_right (neg_nonneg.mpr hx'),zero_pow (by decide : 2 ≠ 0),
      ite_self,zero_add]
    by_cases ht : r-1 ≤ xs.length-1-i
    · simp only [if_pos ht]
      have hy := hNeg i hi' ht
      have hh : -xs[i]! ≤ -(xs[i]!-ys[i]!) := by linarith only [hy]
      simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hx') hh 2
    · simp [ht,sq_nonneg]

theorem balancedRoots_index_pos {r n i : ℕ} (hi : i < (balancedRoots r n).length)
    (h1 : 1 ≤ i) : (balancedRoots r n)[i]! ≤ 0 := by
  cases i with
  | zero => omega
  | succ i =>
    simp only [balancedRoots,List.cons_append,List.nil_append,List.getElem!_cons_succ]
    have hh : i < (List.replicate (r*n-r) (0:ℝ) ++ List.replicate (r-1) (-(n:ℝ))).length := by
      simpa [balancedRoots] using hi
    rw [getElem!_pos (List.replicate (r*n-r) (0:ℝ) ++ List.replicate (r-1) (-(n:ℝ))) i hh]
    have hm := List.getElem_mem hh
    rcases List.mem_append.mp hm with ho | ho
    · simp only [List.mem_replicate] at ho
      rw [ho.2]
    · simp only [List.mem_replicate] at ho
      rw [ho.2]
      exact neg_nonpos.mpr (Nat.cast_nonneg n)

theorem balancedRoots_index_neg {r n i : ℕ} (hr : 0 < r)
    (hi : i < (balancedRoots r n).length)
    (hcut : r-1 ≤ (balancedRoots r n).length-1-i) : 0 ≤ (balancedRoots r n)[i]! := by
  cases i with
  | zero =>
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    simp only [balancedRoots,List.cons_append,List.nil_append,List.getElem!_cons_zero]
    exact mul_nonneg (by linarith) (by positivity)
  | succ i =>
    have hm : i < r*n-r := by simp [balancedRoots] at hi hcut; omega
    have hm' : i < (List.replicate (r*n-r) (0:ℝ)).length := by simpa
    simp only [balancedRoots,List.cons_append,List.nil_append,List.getElem!_cons_succ]
    have hi' : i < (List.replicate (r*n-r) (0:ℝ) ++ List.replicate (r-1) (-(n:ℝ))).length := by
      simpa [balancedRoots] using hi
    rw [getElem!_pos (List.replicate (r*n-r) (0:ℝ) ++ List.replicate (r-1) (-(n:ℝ))) i hi',
      List.getElem_append_left hm',List.getElem_replicate]

theorem energy_le_balanced_distance {r n : ℕ} (hr : 0 < r) (xs : List ℝ)
    (hLen : xs.length = (balancedRoots r n).length) :
    exceptionalEnergy r xs ≤ sqL2 xs (balancedRoots r n) := by
  apply energy_le_distance_of_signs hLen
  · intro i hi hh
    exact balancedRoots_index_pos (hLen ▸ hi) hh
  · intro i hi hc
    exact balancedRoots_index_neg hr (hLen ▸ hi) (hLen ▸ hc)

/-- Bounded squared distance from the balanced multipartite graph forces
uniformly bounded adjacency rank, with no auxiliary spectral assumptions. -/
theorem rank_of_balanced_distance (r : ℕ) (hr : 3 ≤ r) (D : ℝ) :
    ∃ R : ℕ, ∀ {n : ℕ} (hn : 0 < n) (A : Adj (Fin (r*n))) (hA : IsSimple A) {xs ys : List ℝ},
      IsSpectrum A xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 → (matrix A).rank ≤ R := by
  have hr0 : 0 < r := by omega
  obtain ⟨R,hR⟩ := uniform_rank_of_energy (r-1) D
  refine ⟨R,?_⟩
  intro n hn A hA xs ys hx hy hd
  have hz := balanced_spectrum hr0 hn
  have hEq : ys = balancedRoots r n := ordered_roots_unique hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
  rw [hEq] at hd
  have hLen : xs.length = (balancedRoots r n).length := by
    simpa [Fintype.card_prod] using hx.1.trans (by simpa using hz.1.symm)
  have ha := (energy_le_balanced_distance hr0 xs hLen).trans hd
  have hre : r-1+1=r := by omega
  apply hR A hA hx
  rwa [hre]

end MultipartiteRigidityLean
