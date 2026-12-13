import MultipartiteRigidityLean.CoreMass

/-! Quantitative size bookkeeping after the two interlacing inequalities.
Indices are zero-based, with b padded by zero. The actual spectral
interlacing/part labelling bridge is kept separate from this arithmetic. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators

/-- A sum on an interval is at least its length if each entry is at least one. -/
theorem interval_count_of_sq_budget (f : ℕ → ℝ) (a b N : ℕ) (K : ℝ)
    (hb : b≤N) (h : ∑ i∈Finset.range N, (f i)^2≤K)
    (hunit : ∀ i, a ≤ i → i<b → 1≤(f i)^2) : ((b-a:ℕ):ℝ)≤K := by
  calc
    ((b-a:ℕ):ℝ) = ∑ _i∈Finset.Ico a b, (1:ℝ) := by simp
    _ ≤ ∑ i∈Finset.Ico a b, (f i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact hunit i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
    _ ≤ ∑ i∈Finset.range N, (f i)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb)
      · intro i _ _; positivity
    _ ≤ K := h

/-- The exact interval of normal-sized parts obtained from interlacing. -/
theorem normal_part_interval {r k e n K : ℕ} (a : ℕ→ℕ) (b b0 : ℕ→ℝ)
    (hn : K<n) (hk : r≤k+e) (hsort : Antitone a)
    (hdev : ∑ i∈Finset.range (r-1), (b i-(n:ℝ))^2≤K)
    (htail : ∀ i≥r-1, b i≤K)
    (hcore : ∀ i, i+1<k → (a (i+1):ℝ)≤b0 i ∧ b0 i≤a i)
    (hint : ∀ i, i+1<k → b0 i≤b i ∧ b (i+e)≤b0 i) :
    ∀ i, K+1 ≤ i → i<r-1-e-K → a i=n := by
  intro i hi hil
  have hik : i<k := by omega
  apply le_antisymm
  · by_contra! hbig
    have hrank : i≤r-1 := by
      by_contra! h
      have h1 := (hcore (r-1) (by omega : r-1+1<k)).1
      have h2 := (hint (r-1) (by omega : r-1+1<k)).1
      have h3 := hsort (show r-1+1 ≤ i by omega)
      have h4 := htail (r-1) le_rfl
      have h5 : (n:ℝ)+1≤a i := by exact_mod_cast hbig
      have h6 : (a i:ℝ)≤a (r-1+1) := by exact_mod_cast h3
      have h7 : (K:ℝ)<n := by exact_mod_cast hn
      linarith
    have hunit (j : ℕ) (_ : 0≤j) (hj : j < i) : 1≤(b j-(n:ℝ))^2 := by
      have h1 := (hcore j (by omega)).1
      have h2 := (hint j (by omega)).1
      have h3 : (a i:ℝ)≤a (j+1) := by exact_mod_cast hsort (show j+1 ≤ i by omega)
      have h4 : (n:ℝ)+1≤a i := by exact_mod_cast hbig
      have h5 : 1≤b j-(n:ℝ) := by linarith
      nlinarith only [mul_nonneg (show 0≤b j-(n:ℝ)-1 by linarith) (show 0≤b j-(n:ℝ)+1 by linarith)]
    have hh := interval_count_of_sq_budget (fun j => b j-(n:ℝ)) 0 i (r-1) (K:ℝ) hrank hdev hunit
    simp only [Nat.sub_zero] at hh
    have hh' : i≤K := by exact_mod_cast hh
    omega
  · by_contra! hsmall
    have hunit (j : ℕ) (hj : i+e≤j) (hj' : j<r-1) : 1≤(b j-(n:ℝ))^2 := by
      let l := j-e
      have hl : l+e=j := by dsimp [l]; omega
      have hl' : l+1<k := by dsimp [l]; omega
      have h1 := (hcore l hl').2
      have h2 := (hint l hl').2
      have h3 : (a l:ℝ)≤a i := by exact_mod_cast hsort (show i≤l by dsimp [l]; omega)
      have h4 : (a i:ℝ)+1≤n := by exact_mod_cast hsmall
      rw [hl] at h2
      have h5 : b j-(n:ℝ)≤-1 := by linarith
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show b j-(n:ℝ)-1≤0 by linarith) (show b j-(n:ℝ)+1≤0 by linarith)]
    have hh := interval_count_of_sq_budget (fun j => b j-(n:ℝ)) (i+e) (r-1) (r-1) (K:ℝ) le_rfl hdev hunit
    have hh' : r-1-(i+e)≤K := by exact_mod_cast hh
    omega

/-- Every part beyond position K is at most n. Unlike the normal interval
lemma, this statement also covers the rightmost end of the list. -/
theorem no_large_part_after_prefix {r k n K : ℕ} (a : ℕ→ℕ) (b b0 : ℕ→ℝ)
    (hn : K<n) (hsort : Antitone a)
    (hdev : ∑ i∈Finset.range (r-1), (b i-(n:ℝ))^2≤K)
    (htail : ∀ i≥r-1, b i≤K)
    (hcore : ∀ i, i+1<k → (a (i+1):ℝ)≤b0 i)
    (hint : ∀ i, i+1<k → b0 i≤b i) :
    ∀ i, K+1 ≤ i → i<k → a i≤n := by
  intro i hi hik
  by_contra! hbig
  have hbound (j : ℕ) (hj : j < i) : (n:ℝ)+1≤b j := by
    have h1 := hcore j (by omega)
    have h2 := hint j (by omega)
    have h3 : (a i:ℝ)≤a (j+1) := by exact_mod_cast hsort (show j+1 ≤ i by omega)
    have h4 : (n:ℝ)+1≤a i := by exact_mod_cast hbig
    linarith
  have hrank : i≤r-1 := by
    by_contra! h
    have h1 := hbound (r-1) (by omega)
    have h2 := htail (r-1) le_rfl
    have h3 : (K:ℝ)<n := by exact_mod_cast hn
    linarith
  have hunit (j : ℕ) (_ : 0≤j) (hj : j < i) : 1≤(b j-(n:ℝ))^2 := by
    have hh := hbound j hj
    nlinarith only [mul_nonneg (show 0≤b j-(n:ℝ)-1 by linarith) (show 0≤b j-(n:ℝ)+1 by linarith)]
  have hh := interval_count_of_sq_budget (fun j => b j-(n:ℝ)) 0 i (r-1) (K:ℝ) hrank hdev hunit
  simp only [Nat.sub_zero] at hh
  have hh' : i≤K := by exact_mod_cast hh
  omega

/-- A real scalar bound obtained by testing the largest part against a
collection of at least r/2 normal parts. -/
theorem largest_part_excess {a n m r D : ℝ} (hn : 0<n) (hr : 0<r)
    (hm : r/2 ≤ m) (ha : n≤a) (ha' : a≤r*n) (hD : 0≤D)
    (hRayleigh : (a-n)*(m*n)/(a+m*n)≤D) : a-n≤3*D := by
  have hm' : 0 < m*n := mul_pos (by linarith) hn
  have hmn : r*n≤2*(m*n) := by nlinarith only [mul_nonneg (show 0≤2*m-r by linarith) hn.le]
  have hden : 0<a+m*n := by linarith
  have hh := (div_le_iff₀ hden).mp hRayleigh
  have hsum : a+m*n≤3*(m*n) := by linarith
  have hh' := mul_le_mul_of_nonneg_left hsum hD
  apply le_of_mul_le_mul_right _ hm'
  nlinarith only [hh,hh']

/-- The number and total size of surplus parts is bounded by the negative
spectral tail. The shifted tail function is indexed from zero. -/
theorem extra_part_budget {r k K : ℕ} (a : ℕ→ℕ) (b : ℕ→ℝ)
    (hpos : ∀ i<k, 0<a i)
    (hinter : ∀ i, i+1<k → (a (i+1):ℝ)≤b i)
    (htail : ∑ j∈Finset.range (k-r), (b (r-1+j))^2≤K)
    (htailpoint : ∀ i≥r-1, b i≤K) (hr : 0<r) :
    k-r≤K ∧ ∀ i, r ≤ i → i<k → a i≤K := by
  have hunit (j : ℕ) (_ : 0≤j) (hj : j<k-r) : 1≤(b (r-1+j))^2 := by
    have h1 := hinter (r-1+j) (by omega)
    have h2 : (1:ℝ)≤a (r-1+j+1) := by exact_mod_cast hpos _ (by omega)
    have h3 : 1≤b (r-1+j) := h2.trans h1
    nlinarith only [mul_nonneg (show 0≤b (r-1+j)-1 by linarith) (show 0≤b (r-1+j)+1 by linarith)]
  have hcount := interval_count_of_sq_budget (fun j => b (r-1+j)) 0 (k-r) (k-r) (K:ℝ) le_rfl htail hunit
  simp only [Nat.sub_zero] at hcount
  constructor
  · exact_mod_cast hcount
  · intro i hi hik
    have h1 := hinter (i-1) (by omega)
    have h2 := htailpoint (i-1) (by omega)
    rw [show i-1+1=i by omega] at h1
    exact_mod_cast h1.trans h2

/-- Finite summation bound for the total positive excess: only the first
K+1 entries can contribute and their excess is at most 3K. -/
theorem positive_excess_budget {n k K : ℕ} (a : ℕ→ℕ)
    (hmax : ∀ i<k, a i≤n+3*K)
    (hprefix : ∀ i, K+1 ≤ i → i<k → a i≤n) :
    ∑ i∈Finset.range k, (a i-n)≤(K+1)*(3*K) := by
  calc
    _ ≤ ∑ i∈Finset.range k, if i<K+1 then 3*K else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      have hik := Finset.mem_range.mp hi
      split
      · have h := hmax i hik; omega
      · rename_i hh
        have h := hprefix i (by omega) hik
        omega
    _ = ∑ i∈(Finset.range k).filter (fun i => i<K+1), 3*K := by rw [Finset.sum_filter]
    _ ≤ ∑ _i∈Finset.range (K+1), 3*K := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ _; omega
    _ = _ := by simp

/-- The total mass forces at least r parts once n is large; no r-dependent
edge-density argument is used. -/
theorem part_count_lower_from_excess {r k n e P : ℕ} (a : ℕ→ℕ)
    (hmass : (∑ i∈Finset.range k, a i)+e=r*n)
    (hex : ∑ i∈Finset.range k, (a i-n)≤P) (hn : e+P<n) : r≤k := by
  have hs : ∑ i∈Finset.range k, a i≤k*n+P := by
    calc
      _ ≤ ∑ i∈Finset.range k, (n+(a i-n)) := by
        apply Finset.sum_le_sum; intro i _; omega
      _ ≤ _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]; exact Nat.add_le_add_left hex _
  by_contra! h
  have hmul := Nat.mul_le_mul_right n (show k+1≤r by omega)
  rw [Nat.add_mul,one_mul] at hmul
  omega

/-- Absolute deviations are controlled by positive excess and total deficit. -/
theorem absolute_offset_budget {I : Type} [Fintype I] (a : I→ℤ) (e P : ℕ)
    (hs : ∑ i, a i=-(e:ℤ)) (hp : ∑ i, max 0 (a i)≤(P:ℤ)) :
    ∑ i, (a i).natAbs≤e+2*P := by
  have hpoint (i : I) : ((a i).natAbs:ℤ)=2*max 0 (a i)-a i := by
    by_cases hi : 0≤a i
    · rw [max_eq_right hi]; omega
    · rw [max_eq_left (by omega : a i≤0)]; omega
  have he : (∑ i, ((a i).natAbs:ℤ))=2*(∑ i, max 0 (a i))+(e:ℤ) := by
    simp_rw [hpoint,Finset.sum_sub_distrib,← Finset.mul_sum,hs]; ring
  have hh : (∑ i, ((a i).natAbs:ℤ))≤(e+2*P:ℕ) := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith only [he,hp]
  exact_mod_cast hh

end UnifiedSpectralRigidityLean.V05
