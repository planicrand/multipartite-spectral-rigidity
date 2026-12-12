import MultipartiteRigidityLean.RankReduction
import MultipartiteRigidityLean.TailEnergy
import MultipartiteRigidityLean.EigenvalueBound

namespace MultipartiteRigidityLean
open scoped BigOperators Matrix

theorem reverseNeg_get {xs : List ℝ} {i : ℕ} (hi : i < xs.length) :
    (reverseNeg xs)[xs.length-1-i]! = -xs[i]! := by
  have hj : xs.length-1-i < (reverseNeg xs).length := by
    simp [reverseNeg]; omega
  rw [getElem!_pos (reverseNeg xs) (xs.length-1-i) hj, getElem!_pos xs i hi]
  simp only [reverseNeg, List.getElem_reverse, List.length_map, List.getElem_map,
    show xs.length - 1 - (xs.length - 1 - i) = i by omega]

theorem middle_sq_le_energy (xs : List ℝ) (r : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ Finset.range (xs.length-r), (xs[i+1]!)^2) ≤ exceptionalEnergy r xs := by
  classical
  let s := Finset.range (xs.length-r)
  have hpos : (∑ i ∈ s, (max 0 xs[i+1]!)^2) ≤ positiveTail 1 xs := by
    have himg : (s.image (·+1)) ⊆ Finset.range xs.length := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have hi' : i < xs.length-r := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    let w (j : ℕ) := if 1 ≤ j then (max 0 xs[j]!)^2 else 0
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) himg
      (fun j _ _ => by dsimp [w]; split <;> positivity)
    rw [Finset.sum_image (fun _ _ _ _ he => by omega)] at h
    simpa [w,positiveTail] using h
  have hneg : (∑ i ∈ s, (max 0 (-xs[i+1]!))^2) ≤ positiveTail (r-1) (reverseNeg xs) := by
    let f (i : ℕ) := xs.length-1-(i+1)
    have hmem (i : ℕ) (hi : i ∈ s) : i < xs.length-r := Finset.mem_range.mp hi
    have himg : (s.image f) ⊆ Finset.range (reverseNeg xs).length := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have h := hmem i hi
      apply Finset.mem_range.mpr
      simp [reverseNeg,f]; omega
    let w (j : ℕ) := if r-1 ≤ j then (max 0 (reverseNeg xs)[j]!)^2 else 0
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) himg
      (fun j _ _ => by dsimp [w]; split <;> positivity)
    have hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := by
      intro x hx y hy he
      have hx' := hmem x hx
      have hy' := hmem y hy
      dsimp [f] at he; omega
    rw [Finset.sum_image hinj] at h
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro i hi
    have hi' := hmem i hi
    have hj : r-1 ≤ f i := by dsimp [f]; omega
    simp only [w,hj,if_true, f,reverseNeg_get (show i+1<xs.length by omega)]
    exact le_rfl
  have hsplit (x : ℝ) : x^2 = (max 0 x)^2 + (max 0 (-x))^2 := by
    by_cases h : 0 ≤ x
    · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left (le_of_not_ge h),max_eq_right (by linarith : 0 ≤ -x)]
  change (∑ i ∈ s, (xs[i+1]!)^2) ≤ _
  calc
    _ = ∑ i ∈ s, ((max 0 xs[i+1]!)^2 + (max 0 (-xs[i+1]!))^2) := by
      exact Finset.sum_congr rfl (fun i _ => hsplit _)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hpos hneg

theorem prod_indexed (xs : List ℝ) : xs.prod = ∏ i ∈ Finset.range xs.length, xs[i]! := by
  have h : (List.ofFn fun i : Fin xs.length => xs[i.val]!) = xs := by
    have hfun : (fun i : Fin xs.length => xs[i.val]!) = (fun i : Fin xs.length => xs[i.val]) := by
      funext i
      exact getElem!_pos xs i.val i.isLt
    rw [hfun, List.ofFn_getElem]
  calc
    xs.prod = (List.ofFn fun i : Fin xs.length => xs[i.val]!).prod := congrArg List.prod h.symm
    _ = _ := by rw [Fin.prod_ofFn,Fin.prod_univ_eq_prod_range]

theorem prod_extreme_middle {xs : List ℝ} {r k : ℕ} (h : xs.length = k+r+1) :
    xs.prod = (∏ i : Fin (r+1), Fin.cases xs[0]! (fun i : Fin r => xs[k+i.val+1]!) i) *
      ∏ i : Fin k, xs[i.val+1]! := by
  rw [prod_indexed xs, h, Finset.prod_range_succ', Finset.prod_range_add (fun i => xs[i+1]!) k r,
    Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [Fin.prod_univ_eq_prod_range (fun i => xs[k+i+1]!), Fin.prod_univ_eq_prod_range (fun i => xs[i+1]!)]
  ac_rfl

/-- Uniform adjacency rank from the paper's exceptional spectral energy. -/
theorem uniform_rank_of_energy (r : ℕ) (D : ℝ) :
    ∃ R : ℕ, ∀ {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ},
      IsSpectrum A xs → exceptionalEnergy (r+1) xs ≤ D^2 → (matrix A).rank ≤ R := by
  obtain ⟨R,hR⟩ := rank_bound_from_det_inequality (r+1) D
  refine ⟨max (r+1) R, ?_⟩
  intro N A hA xs hx henergy
  let m := (matrix A).rank
  by_cases hm : r+1 < m
  · let k := m-(r+1)
    have hk : 0 < k := by dsimp [k]; omega
    obtain ⟨f,hf,hd⟩ := Principal.exists_full_rank_principal (matrix A) (matrix_symmetric A hA)
    let B := induced A f
    have hB : IsSimple B := induced_simple A hA f
    let ys := spectrum B hB
    have hy : IsSpectrum B ys := spectrum_spec B hB
    have hLen : ys.length = m := by simpa [m] using hy.1
    have hSize : ys.length = k+r+1 := by dsimp [k]; omega
    let large : Fin (r+1) → ℝ := Fin.cases ys[0]! (fun i : Fin r => ys[k+i.val+1]!)
    let tail : Fin k → ℝ := fun i => ys[i.val+1]!
    have hprod : ys.prod = (∏ i, large i) * ∏ i, tail i := prod_extreme_middle hSize
    have hE := (induced_exceptionalEnergy_le A hA f hf hx hy (r+1)).trans henergy
    have hTail : ∑ i, (tail i)^2 ≤ D^2 := by
      change (∑ i : Fin k, (ys[i.val+1]!)^2) ≤ D^2
      rw [Fin.sum_univ_eq_sum_range (fun i => (ys[i+1]!)^2)]
      have h := (middle_sq_le_energy ys (r+1) (by omega)).trans hE
      simpa [tail,hLen,k] using h
    have hsum : ((r+1:ℕ):ℝ)+(k:ℝ) = (m:ℝ) := by
      exact_mod_cast (show r+1+k = m by dsimp [k]; omega)
    have hLarge (i : Fin (r+1)) : |large i| ≤ ((r+1:ℕ):ℝ)+(k:ℝ) := by
      rw [hsum]
      refine Fin.cases ?_ (fun j => ?_) i
      · change |ys[0]!| ≤ (m:ℝ)
        apply abs_eigenvalue_le_order B hB hy
        rw [getElem!_pos _ _ (by omega)]
        exact List.getElem_mem _
      · change |ys[k+j.val+1]!| ≤ (m:ℝ)
        apply abs_eigenvalue_le_order B hB hy
        have hj := j.isLt
        rw [getElem!_pos _ _ (by omega)]
        exact List.getElem_mem _
    have hd' : (matrix B).det ≠ 0 := hd
    have ha := one_le_abs_det_adjacency B hd'
    have hsq : (1:ℝ) ≤ (matrix B).det^2 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha 2
    rw [matrix_det_eq_spectrum_prod B hB hy,hprod,mul_pow,← Finset.prod_pow,← Finset.prod_pow] at hsq
    have hl (i : Fin (r+1)) : |large i| ≤ ((r+1:ℕ):ℝ)+(k:ℝ) := hLarge i
    have hc := determinant_envelope hk large tail hl hTail hsq
    have hc' : 1 ≤ (m:ℝ)^(2*(r+1))*(D^2/(k:ℝ))^k := by
      change 1 ≤ (((r+1:ℕ):ℝ)+(k:ℝ))^(2*(r+1))*(D^2/(k:ℝ))^k at hc
      rwa [hsum] at hc
    exact (hR m hm hc').trans (le_max_right _ _)
  · exact (le_of_not_gt hm).trans (le_max_left _ _)

end MultipartiteRigidityLean
