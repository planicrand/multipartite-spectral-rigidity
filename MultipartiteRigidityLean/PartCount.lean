import MultipartiteRigidityLean.LargeClasses
import MultipartiteRigidityLean.CliqueExclusion

namespace MultipartiteRigidityLean

/-- Too many pairwise adjacent retained classes give an induced balanced
clique blow-up, not merely a noninduced copy of a clique. -/
theorem no_clique_largeAdj {N L r : ℕ} (hr : 0 < r) (hl : 0 < L)
    (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 ≤ D) (hL : D < (L:ℝ)) (hE : exceptionalEnergy r xs ≤ D^2)
    (f : Fin (r+1) → LargeRow A L) :
    ¬ (∀ i j, i ≠ j → largeAdj A L (f i) (f j) = true) := by
  classical
  intro h
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hh := h i j hn
    rw [hij,(largeAdj_simple A L hA).2] at hh
    contradiction
  obtain ⟨g,hg,hlab⟩ := lift_large_labels (largeLab A L) (largeLab_card A) f hf
  apply no_large_balanced_clique hr hl A hA hx hD hL hE g hg
  intro i j
  rw [largeLab_factor A hA _ _ _ _ (hlab i) (hlab j)]
  by_cases hij : i.1 = j.1
  · simp [balanced,hij,(largeAdj_simple A L hA).2]
  · simp [balanced,hij,h _ _ hij]

/-- Every obstruction-free large quotient with the specified energy
bound has at most r nonisolated multipartite parts. -/
theorem activeParts_card_le {N L r : ℕ} (hr : 0 < r) (hl : 0 < L)
    (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64 * D < (L:ℝ)) (hE : exceptionalEnergy r xs ≤ D^2) :
    Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA)
      (largeAdj_no_obstruction hl A hA hx hD hL hE))) ≤ r := by
  classical
  let B := largeAdj A L
  have hB := largeAdj_simple A L hA
  have hfB := largeAdj_no_obstruction hl A hA hx hD hL hE
  let S := activeParts B hB hfB
  change Nat.card (Quotient S) ≤ r
  haveI : Finite (LargeRow A L) := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Quotient S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_contra! hn
  have hsz : r+1 ≤ Fintype.card (Quotient S) := by omega
  let e := Fintype.equivFin (Quotient S)
  let q (i : Fin (r+1)) : Quotient S := e.symm (Fin.castLE hsz i)
  have hq : Function.Injective q := by
    intro i j hij
    have hv := congrArg Fin.val (e.symm.injective hij)
    exact Fin.ext hv
  let f (i : Fin (r+1)) := (q i).out
  apply no_clique_largeAdj hr hl A hA hx hD (by linarith) hE (fun i => (f i).val)
  intro i j hij
  apply (active_adj_iff_part_ne B hB hfB (f i) (f j)).2
  change Quotient.mk S (q i).out ≠ Quotient.mk S (q j).out
  intro hh
  exact hij (hq ((Quotient.out_eq (q i)).symm.trans (hh.trans (Quotient.out_eq (q j)))))


/-- Label vertices in the nonisolated core by their part, and every other
vertex by none. Every represented part is nonempty. -/
theorem core_labels_saturated {N L r : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    (hf : ¬ HasObstruction (largeAdj A L))
    (hr : Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA) hf)) = r) :
    ∃ c : Fin N → Option (Fin r),
      (∀ i, ∃ v, c v = some i) ∧
      (∀ v i, c v = some i → v ∉ smallVertices A L) ∧
      (∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j)) ∧
      (∀ v w, v ∉ smallVertices A L → w ∉ smallVertices A L → c v = none → A v w = false) ∧
      (∀ v w, Twins A v w → c v = c w) := by
  classical
  let B := largeAdj A L
  have hB := largeAdj_simple A L hA
  let S := activeParts B hB hf
  haveI : Finite (LargeRow A L) := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Quotient S) := Fintype.ofFinite _
  have hs : Fintype.card (Quotient S) = r := by
    change Nat.card (Quotient S) = r at hr
    simpa only [Nat.card_eq_fintype_card] using hr
  let e : Quotient S ≃ Fin r := (Fintype.equivFin _).trans (finCongr hs)
  let cb (i : LargeRow A L) : Option (Fin r) :=
    if h : Active B i then some (e (Quotient.mk S ⟨i,h⟩)) else none
  let c (v : Fin N) := (largeLab A L v).bind cb
  have hsur (i : Fin r) : ∃ v, c v = some i := by
    let v := (e.symm i).out
    have hv : largeLab A L (largeRep v.val) = some v.val :=
      (largeLab_iff A L _ _).mpr (largeRep_row v.val)
    refine ⟨largeRep v.val,?_⟩
    change (largeLab A L (largeRep v.val)).bind cb = _
    rw [hv]
    change cb v.val = _
    have hq : Quotient.mk S v = e.symm i := Quotient.out_eq _
    simp [cb,v.property,hq]
  have hmem (v : Fin N) (i : Fin r) (hv : c v = some i) :
      ∃ w : {x : LargeRow A L // Active B x}, largeLab A L v = some w.val ∧
        e (Quotient.mk S w) = i := by
    cases hw : largeLab A L v with
    | none => simp [c,hw] at hv
    | some j =>
      by_cases hj : Active B j
      · exact ⟨⟨j,hj⟩,rfl,by simpa [c,hw,cb,hj] using hv⟩
      · simp [c,hw,cb,hj] at hv
  refine ⟨c,hsur,?_,?_,?_,?_⟩
  · intro v i hv hz
    obtain ⟨j,hj,_⟩ := hmem v i hv
    rw [(largeLab_is_removed A L v).mpr hz] at hj
    contradiction
  · intro v w i j hv hw
    obtain ⟨vi,hvi,hqi⟩ := hmem v i hv
    obtain ⟨wj,hwj,hqj⟩ := hmem w j hw
    rw [largeLab_factor A hA _ _ _ _ hvi hwj]
    change B vi.val wj.val = _
    have hiff : (B vi.val wj.val = true) ↔ i ≠ j := by
      rw [active_adj_iff_part_ne B hB hf vi wj, ← hqi, ← hqj, e.injective.ne_iff]
    cases hB' : B vi.val wj.val <;> simp_all
  · intro v w hv hw hNone
    have hv' := mt (largeLab_is_removed A L v).mp hv
    have hw' := mt (largeLab_is_removed A L w).mp hw
    cases hvi : largeLab A L v with
    | none => exact (hv' hvi).elim
    | some i =>
      cases hwj : largeLab A L w with
      | none => exact (hw' hwj).elim
      | some j =>
        rw [largeLab_factor A hA _ _ _ _ hvi hwj]
        apply inactive_isolated B (x := i)
        intro hai
        simp [c,hvi,cb,hai] at hNone

  · intro v w hvw
    simp only [c,largeLab_eq_of_twins A v w hvw]

theorem core_labels {N L r : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    (hf : ¬ HasObstruction (largeAdj A L))
    (hr : Nat.card (Quotient (activeParts (largeAdj A L) (largeAdj_simple A L hA) hf)) = r) :
    ∃ c : Fin N → Option (Fin r),
      (∀ i, ∃ v, c v = some i) ∧
      (∀ v i, c v = some i → v ∉ smallVertices A L) ∧
      (∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j)) ∧
      (∀ v w, v ∉ smallVertices A L → w ∉ smallVertices A L → c v = none → A v w = false) := by
  obtain ⟨c,h1,h2,h3,h4,_⟩ := core_labels_saturated A hA hf hr
  exact ⟨c,h1,h2,h3,h4⟩

end MultipartiteRigidityLean
