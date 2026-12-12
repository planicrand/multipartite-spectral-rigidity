import MultipartiteRigidityLean.PartCount
import MultipartiteRigidityLean.EdgeEstimate

namespace MultipartiteRigidityLean
open scoped BigOperators

/-- Any colouring of the vertices off a set E by k colours bounds
the number of ordered edges, regardless of how vertices in E are joined. -/
theorem orderedEdges_le_of_coloring {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (A : Adj V) (E : Finset V) (c : V → Fin k)
    (hc : ∀ v w, v ∉ E → w ∉ E → c v = c w → A v w = false) :
    orderedEdges A ≤ (Fintype.card V : ℝ)^2 -
      (Fintype.card V : ℝ)^2 / k + 2*(E.card : ℝ)*(Fintype.card V : ℝ) := by
  classical
  let N : ℝ := Fintype.card V
  let z (i : Fin k) (v : V) : ℝ := if c v = i then 1 else 0
  let m (i : Fin k) : ℝ := ∑ v, z i v
  let del (v : V) : ℝ := if v ∈ E then 1 else 0
  have hz (v : V) : ∑ i, z i v = 1 := by simp [z]
  have hm : ∑ i, m i = N := by simp only [m]; rw [Finset.sum_comm]; simp [hz,N]
  have hdel : ∑ v, del v = (E.card : ℝ) := by
    simp [del, Finset.sum_ite]
  have hcs : N^2 ≤ (k : ℝ) * ∑ i, (m i)^2 := by
    simpa [hm] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) m)
  have hcs' : N^2 / k ≤ ∑ i, (m i)^2 := by
    apply (div_le_iff₀ (show (0:ℝ) < k by exact_mod_cast hk)).mpr
    simpa [mul_comm] using hcs
  let same (v w : V) : ℝ := if c v = c w then 1 else 0
  have hs (v w : V) : same v w = ∑ i, z i v * z i w := by
    classical
    simp [same,z,ite_mul,eq_comm]
  have hinner (v : V) : (∑ w, ∑ i, z i v * z i w) = ∑ i, z i v * m i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rfl
  have hss : ∑ v, ∑ w, same v w = ∑ i, (m i)^2 := by
    simp_rw [hs,hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← show m i = ∑ v, z i v from rfl, pow_two]
  have hpoint (v w : V) : matrix A v w ≤ 1 - same v w + del v + del w := by
    by_cases hv : v ∈ E
    · by_cases hw : w ∈ E <;> by_cases he : c v = c w <;>
        cases ha : A v w <;> norm_num [matrix,del,same,hv,hw,he,ha]
    · by_cases hw : w ∈ E
      · by_cases he : c v = c w <;> cases ha : A v w <;>
          norm_num [matrix,del,same,hv,hw,he,ha]
      · by_cases he : c v = c w
        · simp [matrix,del,same,hv,hw,he,hc v w hv hw he]
        · cases ha : A v w <;> norm_num [matrix,del,same,hv,hw,he,ha]
  unfold orderedEdges
  calc
    _ ≤ ∑ v, ∑ w, (1 - same v w + del v + del w) :=
      Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hpoint v w))
    _ = N^2 - (∑ i, (m i)^2) + 2*(E.card : ℝ)*N := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,hss,hdel]
      change N * (N * 1) - (∑ i, (m i)^2) + (∑ v, N * del v) +
        N * (E.card : ℝ) = _
      rw [← Finset.mul_sum,hdel]
      ring
    _ ≤ _ := by dsimp only [N] at *; linarith only [hcs']


/-- An upper bound on the number of active quotient parts gives a genuine
colouring of all retained vertices; isolated classes may use any colour. -/
theorem orderedEdges_le_of_parts {N L r k : ℕ} (hl : 0 < L) (hk : 0 < k)
    (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ)) (hE : exceptionalEnergy r xs ≤ D^2)
    (hK : Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA)
      (largeAdj_no_obstruction hl A hA hx hD hL hE))) ≤ k) :
    orderedEdges A ≤ (N:ℝ)^2 - (N:ℝ)^2/k + 2*((smallVertices A L).card : ℝ)*N := by
  classical
  let B := largeAdj A L
  have hB := largeAdj_simple A L hA
  have hfB := largeAdj_no_obstruction hl A hA hx hD hL hE
  let S := activeParts B hB hfB
  change Nat.card (Quotient S) ≤ k at hK
  haveI : Finite (LargeRow A L) := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Quotient S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hK
  let cQ : Quotient S → Fin k := fun q => Fin.castLE hK (Fintype.equivFin _ q)
  have hcQ : Function.Injective cQ :=
    by
      intro i j h
      have hv := congrArg Fin.val h
      exact (Fintype.equivFin _).injective (Fin.ext hv)
  let cb (i : LargeRow A L) : Fin k :=
    if h : Active B i then cQ (Quotient.mk S ⟨i,h⟩) else ⟨0,hk⟩
  let c (v : Fin N) : Fin k := (largeLab A L v).elim ⟨0,hk⟩ cb
  have hc (v w : Fin N) (hv : v ∉ smallVertices A L) (hw : w ∉ smallVertices A L)
      (h : c v = c w) : A v w = false := by
    have hv' := mt (largeLab_is_removed A L v).mp hv
    have hw' := mt (largeLab_is_removed A L w).mp hw
    cases hvi : largeLab A L v with
    | none => exact (hv' hvi).elim
    | some i =>
      cases hwj : largeLab A L w with
      | none => exact (hw' hwj).elim
      | some j =>
        rw [largeLab_factor A hA _ _ _ _ hvi hwj]
        change B i j = false
        by_cases hi : Active B i
        · by_cases hj : Active B j
          · have h' : cb i = cb j := by simpa [c,hvi,hwj] using h
            have hq : Quotient.mk S ⟨i,hi⟩ = Quotient.mk S ⟨j,hj⟩ := by
              apply hcQ
              simpa only [cb, dif_pos hi, dif_pos hj] using h'
            exact Quotient.exact hq
          · exact (hB.1 i j).trans (inactive_isolated B hj i)
        · exact inactive_isolated B hi j
  simpa only [Fintype.card_fin] using orderedEdges_le_of_coloring hk A _ c hc

theorem spectral_square_sum_eq_indexed (xs : List ℝ) :
    (∑ i : Fin xs.length, xs[i.val]!^2) = (xs.map fun x => x^2).sum := by
  rw [← Fin.sum_univ_fun_getElem xs (fun x : ℝ => x^2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_pos xs i.val i.isLt]

theorem orderedEdges_lower_of_distance {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (A : Adj (Fin (r*n))) (hA : IsSimple A) {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum (balanced r n) ys)
    {D : ℝ} (hD : 0 ≤ D) (hd : sqL2 xs ys ≤ D^2) :
    (r:ℝ)*((r:ℝ)-1)*n^2 - 2*D*(r:ℝ)*n - D^2 ≤ orderedEdges A := by
  have hye := balanced_spectrum hr hn
  have hEq : ys = balancedRoots r n := ordered_roots_unique hy.2.1 hye.2.1 (hy.2.2.trans hye.2.2.symm)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (ys.map fun y => y^2).sum = (r:ℝ)*((r:ℝ)-1)*n^2 := by
    rw [hEq]
    simp [balancedRoots, Nat.cast_sub hr]
    ring
  have hlen : xs.length = ys.length := by
    rw [hx.1,hy.1,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have hsum (l : List ℝ) (he : xs.length = l.length) :
      (∑ i : Fin xs.length, l[i.val]!^2) = (l.map fun x => x^2).sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => l[i]!^2) xs.length, he,
      ← Fin.sum_univ_eq_sum_range (fun i => l[i]!^2) l.length]
    exact spectral_square_sum_eq_indexed l
  rw [sqL2_indexed xs ys hlen, ← Fin.sum_univ_eq_sum_range] at hd
  have hcomp := sum_sq_difference_le (fun i : Fin xs.length => xs[i.val]!)
    (fun i : Fin xs.length => ys[i.val]!) hD hd
  rw [hsum xs rfl, hsum ys hlen, ← ordered_edges_of_spectrum A hA hx, hs] at hcomp
  have hroot : Real.sqrt ((r:ℝ)*((r:ℝ)-1)*n^2) ≤ (r:ℝ)*n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hp : 0 ≤ (r:ℝ)*(n:ℝ)^2 := by positivity
    nlinarith only [hp]
  have hroot' := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2*D by positivity)
  linarith only [(abs_le.mp hcomp).1,hroot']


/-- The strict edge-density gap separates r−1 parts from r parts once
the spectral edge error and discarded-vertex error are only linear. -/
theorem density_gap {r n e D : ℝ} (hr : 1 < r) (hn : 1 ≤ n)
    (hbig : (r-1)*(2*D + 2*e + D^2) < n) :
    ¬ (r*(r-1)*n^2 - 2*D*r*n - D^2 ≤
      (r*n)^2 - (r*n)^2/(r-1) + 2*e*r*n) := by
  intro h
  have hp : 0 < r-1 := sub_pos.mpr hr
  have hn' : 0 < r*n := mul_pos (by linarith) (by linarith)
  have hgap : r*(r-1)*n^2 - ((r*n)^2 - (r*n)^2/(r-1)) =
      r*n*n/(r-1) := by field_simp [hp.ne']; ring
  have hupper : r*n*n/(r-1) ≤ (2*D + 2*e)*(r*n)+D^2 := by
    rw [← hgap]
    nlinarith only [h]
  have hunit : 1 ≤ r*n := by
    have hnpos : 0 ≤ n-1 := sub_nonneg.mpr hn
    nlinarith only [mul_nonneg hp.le hnpos,hr,hn]
  have hbig' : 2*D + 2*e + D^2 < n/(r-1) := (lt_div_iff₀ hp).mpr (by simpa [mul_comm] using hbig)
  have hh := mul_lt_mul_of_pos_right hbig' hn'
  have hdd := mul_le_mul_of_nonneg_left hunit (sq_nonneg D)
  rw [div_mul_eq_mul_div] at hh
  rw [show n*(r*n) = r*n*n by ring] at hh
  nlinarith only [hupper,hh,hdd]

/-- The nonisolated large-row quotient has exactly r parts at bounded
distance, for all sufficiently large orders rn. No perturbation theorem
is needed for this part of the structural stability proof. -/
theorem activeParts_eventually_exact {r L : ℕ} (hr : 3 ≤ r) (hl : 0 < L)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ)) :
    ∃ R n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Adj (Fin (r*n))) (hA : IsSimple A) (xs ys : List ℝ)
      (hx : IsSpectrum A xs) (hy : IsSpectrum (balanced r n) ys)
      (hd : sqL2 xs ys ≤ D^2),
      ∀ hE : exceptionalEnergy r xs ≤ D^2,
      (smallVertices A L).card ≤ 2^R*(L-1) ∧
      Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA)
        (largeAdj_no_obstruction hl A hA hx hD hL hE))) = r := by
  obtain ⟨R,hR⟩ := rank_of_balanced_distance r hr D
  let e : ℕ := 2^R*(L-1)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (((r:ℝ)-1)*(2*D+2*(e:ℝ)+D^2))
  refine ⟨R,max 1 n₀,?_⟩
  intro n hn A hA xs ys hx hy hd hE
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hR0 := hR (show 0 < n by omega) A hA hx hy hd
  have hrem : (smallVertices A L).card ≤ e :=
    (smallVertices_card_le A L).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hR0))
  refine ⟨hrem,?_⟩
  have hcount := activeParts_card_le (show 0 < r by omega) hl A hA hx hD hL hE
  refine le_antisymm hcount ?_
  by_contra! hlt
  have hprev : Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA)
      (largeAdj_no_obstruction hl A hA hx hD hL hE))) ≤ r-1 := by omega
  have hu := orderedEdges_le_of_parts hl (show 0 < r-1 by omega) A hA hx hD hL hE hprev
  have hlow := orderedEdges_lower_of_distance (show 0 < r by omega) (show 0 < n by omega) A hA hx hy hD hd
  have heR : ((smallVertices A L).card : ℝ) ≤ e := by exact_mod_cast hrem
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heR (show (0:ℝ) ≤ 2 by norm_num))
    (show (0:ℝ) ≤ (r:ℝ)*n by positivity)
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at hu
  have hrR : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hb := hn₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast ((le_max_right 1 n₀).trans hn))
  exact density_gap hrR hnR hb (by linarith only [hu,hlow,hmul])


theorem balanced_distance_energy {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (A : Adj (Fin (r*n))) {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum (balanced r n) ys)
    {D : ℝ} (hd : sqL2 xs ys ≤ D^2) : exceptionalEnergy r xs ≤ D^2 := by
  have hz := balanced_spectrum hr hn
  have hEq : ys = balancedRoots r n := ordered_roots_unique hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
  rw [hEq] at hd
  have hLen : xs.length = (balancedRoots r n).length := by
    simpa [Fintype.card_prod] using hx.1.trans (by simpa using hz.1.symm)
  exact (energy_le_balanced_distance hr xs hLen).trans hd

/-- The exact part count holds with just the paper's spectral-distance
assumption, without requiring a separate hypothesis on the tail. -/
theorem exact_core_count_of_distance {r L : ℕ} (hr : 3 ≤ r) (hl : 0 < L)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ)) :
    ∃ R n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Adj (Fin (r*n))) (hA : IsSimple A) (xs ys : List ℝ)
      (hx : IsSpectrum A xs) (hy : IsSpectrum (balanced r n) ys)
      (hd : sqL2 xs ys ≤ D^2),
      ∃ hfree : ¬ HasObstruction (largeAdj A L),
        (smallVertices A L).card ≤ 2^R*(L-1) ∧
        Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA) hfree)) = r := by
  obtain ⟨R,n₀,h⟩ := activeParts_eventually_exact hr hl hD hL
  refine ⟨R,max 1 n₀,?_⟩
  intro n hn A hA xs ys hx hy hd
  have hn1 := (le_max_left 1 n₀).trans hn
  have hE := balanced_distance_energy (show 0 < r by omega) (show 0 < n by omega) A hx hy hd
  exact ⟨largeAdj_no_obstruction hl A hA hx hD hL hE,
    h n ((le_max_right 1 n₀).trans hn) A hA xs ys hx hy hd hE⟩


/-- Vertex-level form of the exact core theorem, suitable for counting
the sizes of the actual parts and forming the graph template. -/
theorem exact_core_labels_of_distance {r L : ℕ} (hr : 3 ≤ r) (hl : 0 < L)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ)) :
    ∃ R n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Adj (Fin (r*n))) (hA : IsSimple A) (xs ys : List ℝ),
      IsSpectrum A xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 →
      (smallVertices A L).card ≤ 2^R*(L-1) ∧
      ∃ c : Fin (r*n) → Option (Fin r),
        (∀ i, ∃ v, c v = some i) ∧
        (∀ v i, c v = some i → v ∉ smallVertices A L) ∧
        (∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j)) ∧
        (∀ v w, v ∉ smallVertices A L → w ∉ smallVertices A L → c v = none → A v w = false) := by
  obtain ⟨R,n₀,h⟩ := exact_core_count_of_distance hr hl hD hL
  refine ⟨R,n₀,?_⟩
  intro n hn A hA xs ys hx hy hd
  obtain ⟨hf,he,hc⟩ := h n hn A hA xs ys hx hy hd
  exact ⟨he,core_labels A hA hf hc⟩

end MultipartiteRigidityLean
