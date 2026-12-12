import MultipartiteRigidityLean.CoreMass

namespace MultipartiteRigidityLean
open scoped BigOperators Matrix

theorem balanced_distance_eig_lower {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (A : Adj (Fin (r*n))) {xs ys : List ℝ} (hx : IsSpectrum A xs)
    (hy : IsSpectrum (balanced r n) ys) {D : ℝ} (hD : 0 ≤ D) (hd : sqL2 xs ys ≤ D^2) :
    ∀ x ∈ xs, -(n:ℝ)-D ≤ x := by
  have hz := balanced_spectrum hr hn
  have hEq : ys = balancedRoots r n := ordered_roots_unique hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
  have hLen : xs.length = ys.length := by
    simpa [Fintype.card_prod] using hx.1.trans (by simpa [Fintype.card_prod] using hy.1.symm)
  rw [sqL2_indexed xs ys hLen] at hd
  intro x hx'
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx'
  have hiy : i < ys.length := by omega
  have hterm : (xs[i]!-ys[i]!)^2 ≤ D^2 :=
    (Finset.single_le_sum (f := fun j => (xs[j]!-ys[j]!)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)).trans hd
  have hdev : -D ≤ xs[i]!-ys[i]! := by
    have hp := (sq_le_sq.mp hterm)
    rw [abs_of_nonneg hD] at hp
    exact (abs_le.mp hp).1
  have hys : -(n:ℝ) ≤ ys[i]! := by
    rw [getElem!_pos ys i hiy]
    have hyi : ys[i] ∈ balancedRoots r n := hEq ▸ List.getElem_mem hiy
    simp only [balancedRoots,List.cons_append,List.nil_append,List.mem_cons,List.mem_append,
      List.mem_replicate] at hyi
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    have htop : 0 ≤ ((r:ℝ)-1)*(n:ℝ) := mul_nonneg (sub_nonneg.mpr hrR) (Nat.cast_nonneg n)
    rcases hyi with htop' | hzero | hnegative
    · rw [htop']
      exact (neg_nonpos.mpr (Nat.cast_nonneg n)).trans htop
    · rw [hzero.2]
      exact neg_nonpos.mpr (Nat.cast_nonneg n)
    · rw [hnegative.2]
  rw [getElem!_pos xs i hi] at hdev
  linarith only [hdev,hys]

theorem spectrum_quadratic_lower {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    {xs : List ℝ} (hx : IsSpectrum A xs) {q : ℝ} (hl : ∀ x ∈ xs, q ≤ x) (v : Fin N → ℝ) :
    q*(v ⬝ᵥ v) ≤ v ⬝ᵥ (matrix A *ᵥ v) := by
  classical
  obtain ⟨U,l,hU,_,hM,hlist⟩ := spectrum_diagonal A hA xs hx
  let z := Uᵀ *ᵥ v
  have hc (i : Fin N) : q ≤ l i := hl _ (hlist.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hv : v = U *ᵥ z := by simp [z, Matrix.mulVec_mulVec,hU]
  have hz : v ᵥ* U = z := by
    simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose (A := Uᵀ) (x := v))
  have hn : v ⬝ᵥ v = z ⬝ᵥ z := by
    conv_lhs => rhs; rw [hv]
    rw [Matrix.dotProduct_mulVec, hz]
  have hq : v ⬝ᵥ (matrix A *ᵥ v) = z ⬝ᵥ (Matrix.diagonal l *ᵥ z) := by
    rw [hM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,hz]
  rw [hn,hq]
  simp only [dotProduct,Matrix.mulVec_diagonal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (z i))
  nlinarith only [hh]


theorem partMass_pos {V : Type} [Fintype V] {r : ℕ}
    {c : V → Option (Fin r)} {i : Fin r} (h : ∃ v, c v = some i) : 0 < partMass c i := by
  classical
  obtain ⟨v,hv⟩ := h
  have he := Finset.single_le_sum (f := fun w : V => if c w = some i then (1:ℝ) else 0)
    (fun w _ => by dsimp only; split <;> norm_num) (Finset.mem_univ v)
  have h1 : (1:ℝ) ≤ partMass c i := by simpa [hv,partMass] using he
  linarith only [h1]

/-- Two nonempty parts give a negative test vector; their size product
is bounded by the square of the magnitude bound on negative eigenvalues. -/
theorem core_pair_product_le {N r : ℕ} (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ}
    (hx : IsSpectrum A xs) {D : ℝ} (hD : 0 ≤ D) (hl : ∀ x ∈ xs, -D ≤ x)
    (c : Fin N → Option (Fin r))
    (ha : ∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j))
    {i j : Fin r} (hij : i ≠ j) (hi : ∃ v, c v = some i) (hj : ∃ v, c v = some j) :
    partMass c i * partMass c j ≤ D^2 := by
  classical
  let a := partMass c i
  let b := partMass c j
  let z (k : Fin r) (v : Fin N) : ℝ := if c v = some k then 1 else 0
  let f (v : Fin N) : ℝ := Real.sqrt b * z i v - Real.sqrt a * z j v
  have hap : 0 < a := partMass_pos hi
  have hbp : 0 < b := partMass_pos hj
  have hz (k : Fin r) : (∑ v, z k v) = partMass c k := rfl
  have hn (v : Fin N) : f v * f v = b*z i v + a*z j v := by
    by_cases hvi : c v = some i
    · have hvj : c v ≠ some j := by rw [hvi]; simpa using hij
      simp [f,z,hvi,hvj,hij,Ne.symm hij,← pow_two,Real.sq_sqrt hbp.le]
    · by_cases hvj : c v = some j
      · simp [f,z,hvi,hvj,hij,Ne.symm hij,← pow_two,Real.sq_sqrt hap.le]
      · simp [f,z,hvi,hvj]
  have hn' : f ⬝ᵥ f = 2*a*b := by
    simp only [dotProduct,hn,Finset.sum_add_distrib,← Finset.mul_sum,hz]
    change b*a+a*b = 2*a*b
    ring
  have ht (v w : Fin N) :
      f v * (matrix A v w * f w) =
        -(Real.sqrt b * Real.sqrt a) * (z i v * z j w + z j v * z i w) := by
    cases hv : c v with
    | none => simp [f,z,hv]
    | some p =>
      cases hw : c w with
      | none => simp [f,z,hw]
      | some q =>
        rw [show matrix A v w = if p = q then 0 else 1 by
          by_cases h : p=q <;> simp [matrix,ha v w p q hv hw,h]]
        by_cases hp : p=i
        · subst p
          by_cases hq : q=i
          · simp [f,z,hv,hw,hq,hij]
          · by_cases hq' : q=j
            · simp [f,z,hv,hw,hq',hij,Ne.symm hij]
            · simp [f,z,hv,hw,hq,hq',hij]
        · by_cases hp' : p=j
          · subst p
            by_cases hq : q=i
            · simp [f,z,hv,hw,hq,hij,Ne.symm hij,mul_comm]
            · by_cases hq' : q=j
              · simp [f,z,hv,hw,hq',hij,Ne.symm hij]
              · simp [f,z,hv,hw,hq,hq',Ne.symm hij]
          · simp [f,z,hv,hw,hp,hp']
  have ht' : f ⬝ᵥ (matrix A *ᵥ f) = -(Real.sqrt b * Real.sqrt a)*(2*a*b) := by
    simp only [dotProduct,Matrix.mulVec,← Finset.mul_sum,ht,Finset.mul_sum]
    -- Expand and then collect each of the two products over its two indices.
    have he : (∑ v : Fin N, ∑ w : Fin N,
        -(Real.sqrt b * Real.sqrt a) * (z i v * z j w + z j v * z i w)) =
          -(Real.sqrt b * Real.sqrt a)*(2*a*b) := by
      simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hz,← Finset.sum_mul,hz]
      change -(Real.sqrt b * Real.sqrt a) * (a*b + b*a) = _
      ring
    exact he
  have hql := spectrum_quadratic_lower A hA hx hl f
  rw [hn',ht'] at hql
  have hp := le_of_mul_le_mul_right hql (show 0 < 2*a*b by positivity)
  have hs : Real.sqrt b * Real.sqrt a ≤ D := by linarith only [hp]
  have hh := pow_le_pow_left₀ (show 0 ≤ Real.sqrt b * Real.sqrt a by positivity) hs 2
  rwa [mul_pow,Real.sq_sqrt hbp.le,Real.sq_sqrt hap.le,mul_comm b a] at hh


/-- Sum the two-part product bound over all other parts, avoiding any
choice of a second-largest part. This yields uniform bounds on every offset. -/
theorem uniform_offsets_of_pair_bound {r : ℕ} (hr : 3 ≤ r) {n D H K : ℝ}
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (a : Fin r → ℝ)
    (hmass : 0 ≤ (r:ℝ)*n - ∑ i, a i) (hmiss : (r:ℝ)*n - ∑ i, a i ≤ H)
    (hsum : ∑ i, (a i-n)^2 ≤ 2*K*n)
    (hpair : ∀ i j, i ≠ j → a i*a j ≤ (n+D)^2) :
    let C := H+((r:ℝ)-1)*(2*D+D^2)+2*K+H*(2*K+1)
    ∀ i, |a i-n| ≤ H+((r:ℝ)-1)*C := by
  classical
  dsimp only
  let C := H+((r:ℝ)-1)*(2*D+D^2)+2*K+H*(2*K+1)
  change ∀ i, |a i-n| ≤ H+((r:ℝ)-1)*C
  let h := (r:ℝ)*n - ∑ i, a i
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r:ℝ)-1 := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hupper (i : Fin r) : a i-n ≤ C := by
    by_cases hi : a i ≤ n
    · linarith only [hi,hC]
    let k := a i-n
    have hk : 0 ≤ k := sub_nonneg.mpr (le_of_not_ge hi)
    let s := (Finset.univ : Finset (Fin r)).erase i
    have hs : (∑ j ∈ s, a j) + a i = ∑ j, a j :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have hcard : (s.card : ℝ) = (r:ℝ)-1 := by
      simp [s,Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ r by omega)]
    have hp : a i*(∑ j ∈ s, a j) ≤ ((r:ℝ)-1)*(n+D)^2 := by
      rw [Finset.mul_sum,← hcard,← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm)
    have hv : n-(h+k)/((r:ℝ)-1) = (∑ j ∈ s, a j)/((r:ℝ)-1) := by
      field_simp [hr1.ne']
      dsimp [h,k]
      linarith only [hs]
    have hp' : (n+k)*((∑ j ∈ s, a j)/((r:ℝ)-1)) ≤ (n+D)^2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hr1).mpr
      have hki : n+k = a i := by dsimp [k]; ring
      simpa only [hki,mul_comm ((n+D)^2)] using hp
    have hk2 : k^2 ≤ 2*K*n := by
      apply le_trans _ hsum
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j-n)) (Finset.mem_univ i)
    have hprod := second_part_product_bound (r := (r:ℝ)) (n := n)
      (v := (∑ j ∈ s, a j)/((r:ℝ)-1)) (k := k) (h := h) (D := D)
      (by linarith only [hr']) (by linarith only [hn]) hk hv.le hp'
    exact bounded_largest_excess hr' hn hk hmass hmiss hD hK hk2 hprod
  intro i
  rw [abs_le]
  constructor
  · let s := (Finset.univ : Finset (Fin r)).erase i
    have hs : (∑ j ∈ s, (a j-n)) + (a i-n) = ∑ j, (a j-n) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have hcard : (s.card : ℝ) = (r:ℝ)-1 := by
      simp [s,Finset.card_erase_of_mem,Nat.cast_sub (show 1 ≤ r by omega)]
    have hu := Finset.sum_le_sum (s := s) (fun j _ => hupper j)
    rw [Finset.sum_const,nsmul_eq_mul,hcard] at hu
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs hu
    linarith only [hs,hu,hmiss]
  · have ht := mul_nonneg (show 0 ≤ (r:ℝ)-2 by linarith only [hr']) hC
    nlinarith only [hupper i,hH,ht]


/-- The entire core-recovery and bounded-offset conclusion, prior to
making adjacency from the exceptional vertices uniform along each part. -/
theorem uniform_core_offsets_of_distance (r : ℕ) (hr : 3 ≤ r) (D : ℝ) (hD : 0 ≤ D) :
    ∃ H C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Adj (Fin (r*n))), IsSimple A →
      ∀ xs ys, IsSpectrum A xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 →
      ∃ c : Fin (r*n) → Option (Fin r),
        (∀ i, ∃ v, c v = some i) ∧
        (∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j)) ∧
        (Nat.card {v // c v = none} : ℝ) ≤ H ∧
        ∀ i, |partMass c i - (n:ℝ)| ≤ C := by
  obtain ⟨H₀,K₀,n₀,h⟩ := uniform_core_mass_of_distance r hr D hD
  let H := max 0 H₀
  let K := max 0 K₀
  let C := H+((r:ℝ)-1)*(2*D+D^2)+2*K+H*(2*K+1)
  refine ⟨H,H+((r:ℝ)-1)*C,max 1 n₀,?_⟩
  intro n hn A hA xs ys hx hy hd
  have hn0 := (le_max_right 1 n₀).trans hn
  have hn1 := (le_max_left 1 n₀).trans hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨c,hc,ha,hE,hSq⟩ := h n hn0 A hA xs ys hx hy hd
  have hE' : (Nat.card {v // c v = none} : ℝ) ≤ H := hE.trans (le_max_right _ _)
  refine ⟨c,hc,ha,hE',?_⟩
  rw [outsideCount_eq,Fintype.card_fin,Nat.cast_mul] at hE'
  have hl' := balanced_distance_eig_lower (show 0 < r by omega) (show 0 < n by omega) A hx hy hD hd
  have hl : ∀ x ∈ xs, -((n:ℝ)+D) ≤ x := by
    intro x hx'
    linarith only [hl' x hx']
  have hcM := (coreMass_le c).2
  rw [Fintype.card_fin,Nat.cast_mul] at hcM
  apply uniform_offsets_of_pair_bound hr hnR hD (le_max_left _ _) (le_max_left _ _) (partMass c)
    (sub_nonneg.mpr hcM) hE'
  · exact hSq.trans (by gcongr; exact le_max_right _ _)
  · intro i j hij
    apply core_pair_product_le A hA hx (show 0 ≤ (n:ℝ)+D by positivity) hl c ha hij (hc i) (hc j)

end MultipartiteRigidityLean
