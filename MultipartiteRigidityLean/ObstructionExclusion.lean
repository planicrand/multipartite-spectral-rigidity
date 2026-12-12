import MultipartiteRigidityLean.ObstructionThreshold
import MultipartiteRigidityLean.TailEnergy

namespace MultipartiteRigidityLean
open scoped BigOperators

theorem second_positive_energy_gt {r : ℕ} {xs : List ℝ}
    (hs : xs.Pairwise (· ≥ ·)) {q D : ℝ} (hD : 0 ≤ D) (hq : D < q)
    (hc : 2 ≤ tally 1 q xs) : D^2 < exceptionalEnergy r xs := by
  classical
  simp only [tally,one_mul] at hc
  have hn : 1 < xs.length := by
    have h := hc.trans (List.length_filter_le (p := fun x : ℝ => decide (q < x)) xs)
    omega
  have h1 : q < xs[1]! := (filter_gt_index xs hs q 1 hn).mp hc
  have haux : (max (0:ℝ) xs[1]!)^2 ≤ positiveTail 1 xs := by
    unfold positiveTail
    have hb := Finset.single_le_sum
      (f := fun i => if 1 ≤ i then (max (0:ℝ) xs[i]!)^2 else 0)
      (fun i _ => by dsimp only; split <;> positivity) (Finset.mem_range.mpr hn)
    simpa using hb
  have hlt : D^2 < (max (0:ℝ) xs[1]!)^2 :=
    pow_lt_pow_left₀ ((hq.trans h1).trans_le (le_max_right 0 _)) hD (by decide)
  have hn' : 0 ≤ positiveTail (r-1) (reverseNeg xs) := by
    apply Finset.sum_nonneg
    intro i hi
    split <;> positivity
  unfold exceptionalEnergy
  linarith only [haux,hlt,hn']

theorem no_large_obstruction {N L r : ℕ} (hl : 0 < L) (A : Adj (Fin N))
    (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs) {D : ℝ}
    (hD : 0 ≤ D) (hL : 64*D < (L:ℝ))
    (hE : exceptionalEnergy r xs ≤ D^2)
    (a b : Bool) (f : Fin 4 × Fin L → Fin N) (hf : Function.Injective f) :
    ¬ (∀ i j, A (f i) (f j) = obstruction a b i.1 j.1) := by
  intro hobs
  have ht := blowup_obstruction_threshold hl A hA hx a b f hf hobs
  have hq : D < (L:ℝ)/64 := by linarith only [hL]
  exact (not_lt_of_ge hE) (second_positive_energy_gt hx.2.1 hD hq ht)

/-- An injective list of labels, each with at least L representatives,
lifts to an injective grid of vertices of the original graph. -/
theorem lift_large_labels {N L k : ℕ} {Q : Type} [DecidableEq Q]
    (lab : Fin N → Option Q)
    (hcard : ∀ i : Q, L ≤ Fintype.card {v : Fin N // lab v = some i})
    (f : Fin k → Q) (hf : Function.Injective f) :
    ∃ g : Fin k × Fin L → Fin N, Function.Injective g ∧
      ∀ x, lab (g x) = some (f x.1) := by
  classical
  let e (i : Fin k) := Fintype.equivFin {v : Fin N // lab v = some (f i)}
  let take (i : Fin k) (j : Fin L) : {v : Fin N // lab v = some (f i)} :=
    (e i).symm (Fin.castLE (hcard (f i)) j)
  let g (x : Fin k × Fin L) : Fin N := (take x.1 x.2).val
  have hg (x : Fin k × Fin L) : lab (g x) = some (f x.1) := (take x.1 x.2).property
  have hinj : Function.Injective g := by
    rintro ⟨i,s⟩ ⟨j,t⟩ hh
    have hd : i = j := hf (Option.some.inj ((hg (i,s)).symm.trans
      ((congrArg lab hh).trans (hg (j,t)))))
    subst j
    have hsub : take i s = take i t := Subtype.ext hh
    have hcast := (e i).symm.injective hsub
    have hval := congrArg Fin.val hcast
    exact Prod.ext rfl (Fin.ext hval)
  exact ⟨g,hinj,hg⟩

/-- Every large retained class may supply L representatives. Hence their
quotient is obstruction-free, even when other vertices were discarded. -/
theorem no_obstruction_large_classes {N L r : ℕ} {Q : Type} [DecidableEq Q]
    (hl : 0 < L) (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    (B : Adj Q) (lab : Fin N → Option Q)
    (hcard : ∀ i : Q, L ≤ Fintype.card {v : Fin N // lab v = some i})
    (hfactor : ∀ v w i j, lab v = some i → lab w = some j → A v w = B i j)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ))
    (hE : exceptionalEnergy r xs ≤ D^2) :
    ¬ HasObstruction B := by
  classical
  intro hb
  obtain ⟨a,b,f,hf,he⟩ := hb
  obtain ⟨g,hinj,hg⟩ := lift_large_labels lab hcard f hf
  apply no_large_obstruction hl A hA hx hD hL hE a b g hinj
  intro i j
  exact (hfactor _ _ _ _ (hg i) (hg j)).trans (he _ _)

end MultipartiteRigidityLean
