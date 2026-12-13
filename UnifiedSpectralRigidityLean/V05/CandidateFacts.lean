import UnifiedSpectralRigidityLean.V05.Transfer

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Polynomial
open scoped BigOperators

/-- Simultaneously match two distinct labels by a permutation. -/
theorem pair_perm {V : Type} [DecidableEq V] (i j a b : V)
    (hij : i ≠ j) (hab : a ≠ b) : ∃ e : V ≃ V, e i = a ∧ e j = b := by
  let e₁ := Equiv.swap i a
  have hi : e₁ i = a := Equiv.swap_apply_left _ _
  have hj : e₁ j ≠ a := by
    intro h
    exact hij (e₁.injective (hi.trans h.symm))
  let e₂ := Equiv.swap (e₁ j) b
  have hfix : e₂ a = a := by
    simp [e₂, Equiv.swap_apply_def, Ne.symm hj, hab]
  exact ⟨e₁.trans e₂, by simp [hi,hfix], by simp [e₂]⟩

theorem imbalanced_iso {r n : ℕ} {i j a b : Fin r} (hij : i ≠ j) (hab : a ≠ b) :
    Iso (graph (imbalanced r i j) n) (graph (imbalanced r a b) n) := by
  obtain ⟨e,hi,hj⟩ := pair_perm i j a b hij hab
  have hi' (x : Fin r) : e x = a ↔ x = i := by rw [← hi]; exact e.injective.eq_iff
  have hj' (x : Fin r) : e x = b ↔ x = j := by rw [← hj]; exact e.injective.eq_iff
  have hs (x : Fin r) : partSize (imbalanced r i j) n x = partSize (imbalanced r a b) n (e x) := by
    simp only [partSize, imbalanced, hi', hj']
  let g : (Σ x : Fin r, Fin (partSize (imbalanced r i j) n x)) ≃
      (Σ x : Fin r, Fin (partSize (imbalanced r a b) n x)) :=
    Equiv.sigmaCongr e (fun x => finCongr (hs x))
  let f : Vertices (imbalanced r i j) n ≃ Vertices (imbalanced r a b) n :=
    Equiv.sumCongr g (Equiv.refl (Fin 0))
  refine ⟨f, ?_⟩
  rintro (⟨x,u⟩|u) (⟨y,v⟩|v)
  · change decide (x ≠ y) = decide (e x ≠ e y)
    simp [e.injective.eq_iff]
  · exact Fin.elim0 v
  · exact Fin.elim0 u
  · exact Fin.elim0 u

theorem edgeMinus_iso {r n : ℕ} {p q a b : Fin r × Fin n}
    (hpq : p.1 ≠ q.1) (hab : a.1 ≠ b.1) :
    Iso (edgeMinus r n p q) (edgeMinus r n a b) := by
  obtain ⟨e,hep,heq⟩ := pair_perm p.1 q.1 a.1 b.1 hpq hab
  let f (i : Fin r) : Fin n ≃ Fin n :=
    if i = p.1 then Equiv.swap p.2 a.2 else
      if i = q.1 then Equiv.swap q.2 b.2 else Equiv.refl _
  let E : (Fin r × Fin n) ≃ (Fin r × Fin n) :=
    { toFun := fun x => (e x.1, f x.1 x.2)
      invFun := fun y => (e.symm y.1, (f (e.symm y.1)).symm y.2)
      left_inv := by rintro ⟨i,j⟩; simp
      right_inv := by rintro ⟨i,j⟩; simp }
  have hp : E p = a := by
    apply Prod.ext
    · exact hep
    · simp [E,f]
  have hq : E q = b := by
    apply Prod.ext
    · exact heq
    · simp [E,f,Ne.symm hpq]
  have hpart (x y : Fin r × Fin n) : (E x).1 = (E y).1 ↔ x.1 = y.1 := e.injective.eq_iff
  have hpa (x : Fin r × Fin n) : E x = a ↔ x = p := by rw [← hp]; exact E.injective.eq_iff
  have hqb (x : Fin r × Fin n) : E x = b ↔ x = q := by rw [← hq]; exact E.injective.eq_iff
  exact ⟨E, fun x y => by simp [edgeMinus,edit,balanced,hpa,hqb,hpart]⟩

/-- Use a third vertex in p's original part: the edit produces an induced
K2 plus an isolated vertex, impossible in a complete multipartite graph. -/
theorem edgeMinus_not_balanced {r n : ℕ} (hn : 2 ≤ n)
    {p q : Fin r × Fin n} (hpq : p.1 ≠ q.1) :
    ¬ Iso (edgeMinus r n p q) (balanced r n) := by
  have hex : ∃ t : Fin n, t ≠ p.2 := by
    by_contra! h
    have h0 := congrArg Fin.val (h ⟨0,by omega⟩)
    have h1 := congrArg Fin.val (h ⟨1,by omega⟩)
    simp at h0 h1
    omega
  obtain ⟨t,ht⟩ := hex
  let v : Fin r × Fin n := (p.1,t)
  have hvp : v ≠ p := fun h => ht (congrArg Prod.snd h)
  have hvq : v ≠ q := fun h => hpq (show v.1 = q.1 from congrArg Prod.fst h)
  have hpq' : p ≠ q := fun h => hpq (congrArg Prod.fst h)
  have h1 : edgeMinus r n p q p v = false := by
    simp [edgeMinus,edit,balanced,Ne.symm hvq,hpq', show p.1 = v.1 from rfl]
  have h2 : edgeMinus r n p q p q = false := by simp [edgeMinus,edit]
  have h3 : edgeMinus r n p q v q = true := by
    simp [edgeMinus,edit,balanced,hvp,hvq,hpq, show v.1 ≠ q.1 from hpq]
  rintro ⟨e,he⟩
  have h₁ := he p v
  have h₂ := he p q
  have h₃ := he v q
  rw [h1] at h₁
  rw [h2] at h₂
  rw [h3] at h₃
  have e₁ : (e p).1 = (e v).1 := by simpa [balanced] using h₁.symm
  have e₂ : (e p).1 = (e q).1 := by simpa [balanced] using h₂.symm
  have e₃ : (e v).1 ≠ (e q).1 := by simpa [balanced] using h₃.symm
  exact e₃ (e₁.symm.trans e₂)

set_option maxHeartbeats 500000 in
/-- The exact cubic provides a uniform, finite-n upper bound for H. -/
theorem spare_sq_cost_lt_two {r n : ℕ} (hr : 3 ≤ r) (hn : 2 ≤ n) (i : Fin r)
    (hs ys : List ℝ) (hhs : IsSpectrum (graph (spare r i) n) hs)
    (hy : IsSpectrum (balanced r n) ys) : sqL2 hs ys < 2 := by
  let R : ℝ := ((r:ℝ)-1)*(n:ℝ)
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 < R := by dsimp [R]; nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)-3 by linarith) (show 0 ≤ (n:ℝ)-2 by linarith)]
  obtain ⟨a,b,c,hc,hc0,hb,hab,hpoly,hcost⟩ :=
    spare_cubic_exact_cost hr hn i (fun x => x^2) (by norm_num)
  have heval (x : ℝ) : (spareCubic r n).eval x = (x-a)*(x-b)*(x-c) := by
    rw [← hpoly]
    simp [rootProduct] <;> ring
  have hsign₁ : (spareCubic r n).eval 1 < 0 := by
    have he : (spareCubic r n).eval 1 = -((n:ℝ)^2)-(n:ℝ)*r+2*n+2 := by
      simp [spareCubic]; ring
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (show 0 ≤ (r:ℝ)-3 by linarith)]
  have hsign₂ : (spareCubic r n).eval (R-1) < 0 := by
    have he : (spareCubic r n).eval (R-1) = -((n:ℝ)-1)*((n:ℝ)*r-2) := by
      simp [spareCubic,R]; ring
    rw [he]
    apply mul_neg_of_neg_of_pos <;> nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (show 0 ≤ (r:ℝ)-3 by linarith)]
  have hsign₃ : 0 < (spareCubic r n).eval R := (spareCubic_signs hrR hnR).2.2.2
  rw [heval] at hsign₁ hsign₂ hsign₃
  have hb1 : b < 1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith : 1-a ≤ 0)
      (by linarith : 1-b ≤ 0)) (by linarith : 0 ≤ 1-c))) hsign₁
  have haL : R-1 < a := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (mul_nonneg (by linarith : 0 ≤ R-1-a)
      (by linarith : 0 ≤ R-1-b)) (by linarith : 0 ≤ R-1-c))) hsign₂
  have haU : a < R := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith : R-a ≤ 0) (by linarith : 0 ≤ R-b)) (by linarith : 0 ≤ R-c))) hsign₃
  have hv : a+b+c = ((r:ℝ)-2)*n := by
    have hexp : rootProduct [a,b,c] =
        X^3 - C (a+b+c)*X^2 + C (a*b+a*c+b*c)*X - C (a*b*c) := by
      simp [rootProduct, map_add, map_mul] <;> ring
    rw [hexp] at hpoly
    have h := congrArg (fun p : Polynomial ℝ => p.coeff 2) hpoly
    simp only [spareCubic, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C] at h
    simp at h
    linarith only [h]
  have hdev : b+(c+(n:ℝ)) = R-a := by dsimp [R]; linarith only [hv]
  have hpos : 0 < c+(n:ℝ) := by linarith only [hc]
  have hsum : b^2+(c+(n:ℝ))^2 ≤ (R-a)^2 := by
    rw [← hdev]
    linarith only [mul_nonneg hb.le hpos.le]
  have hsq : (R-a)^2 < 1 := by
    linarith only [mul_pos (show 0 < 1-(R-a) by linarith only [haL])
      (show 0 < 1+(R-a) by linarith only [haU])]
  have hpart (j : Fin r) : 0 < partSize (spare r i) n j := by
    rw [spare_partSize i j (by omega : 0 < n)]
    split <;> omega
  -- The explicit cubic-cost lemma uses templateRoots, and this spectrum is
  -- obtained from the exact quotient with the actual zero padding.
  have ht : IsSpectrum (graph (spare r i) n) (templateRoots (spare r i) n) := by
    have hnon (j : Fin r) : 0 ≤ (n:ℤ)+(spare r i).offset j := by
      have hh := hpart j
      unfold partSize at hh
      omega
    have hcard := card_vertices (spare r i) hnon
    have hq := exactQuotient_charpoly (spare r i) hpart
    rw [hcard] at hq
    have hlen := quotientRoots_length (spare r i) n
    have hsize : r+1 ≤ r*n := by
      have hh := Nat.mul_le_mul_left r hn
      simp only [Nat.mul_two] at hh
      omega
    unfold templateRoots
    have hp := List.perm_insertionSort (· ≥ ·) (quotientRoots (spare r i) n ++ List.replicate (r*n-r-(spare r i).exc) 0)
    refine ⟨?_, List.sorted_insertionSort _ _, ?_⟩
    · rw [hp.length_eq, List.length_append, List.length_replicate, hlen, hcard]
      simp only [spare]
      omega
    · have hprod : rootProduct (templateRoots (spare r i) n) =
          rootProduct (quotientRoots (spare r i) n ++ List.replicate (r*n-r-(spare r i).exc) 0) :=
        (hp.map _).prod_eq
      have hcardQ : Fintype.card (Classes (spare r i)) = r+1 := by simp [spare,Fintype.card_sum]
      rw [hcardQ, ← Nat.sub_sub] at hq
      change rootProduct (templateRoots (spare r i) n) = _
      rw [hprod, rootProduct_append, rootProduct_replicate_zero, quotientRoots,
        orderedMatrixEigenvalues_charpoly, hq, mul_comm]
      rfl
  have hx : hs = templateRoots (spare r i) n := ordered_roots_unique hhs.2.1 ht.2.1 (hhs.2.2.trans ht.2.2.symm)
  have hy' : ys = balancedRoots r n := ordered_roots_unique hy.2.1
    (balanced_spectrum (by omega : 0 < r) (by omega : 0 < n)).2.1
    (hy.2.2.trans (balanced_spectrum (by omega : 0 < r) (by omega : 0 < n)).2.2.symm)
  rw [hx,hy']
  change spectralCost (fun x => x^2) _ _ < 2
  rw [hcost]
  change (a-R)^2+b^2+(c+(n:ℝ))^2 < 2
  have he : (a-R)^2 = (R-a)^2 := by ring
  rw [he]
  linarith only [hsum,hsq]

theorem candidate_facts_proof : CandidateFactsStatement := by
  refine ⟨3,2,?_⟩
  intro r hr n hn
  exact ⟨fun i hs ys hhs hy => spare_sq_cost_lt_two hr hn i hs ys hhs hy,
    fun p q hpq => edgeMinus_not_balanced hn hpq,
    fun p q a b hpq hab => edgeMinus_iso hpq hab⟩

end UnifiedSpectralRigidityLean.V05
