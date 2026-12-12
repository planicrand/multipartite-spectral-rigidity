import Conjecture20.Bridges

namespace Conjecture20

set_option maxHeartbeats 0

private theorem all_true_of_mem {α : Type} (f : α → Bool) {xs : List α}
    {x : α} (h : xs.all f = true) (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have hh : f a = true ∧ xs.all f = true := by simpa using h
    rcases List.mem_cons.mp hx with ha | ht
    · subst x
      exact hh.1
    · exact ih hh.2 ht

/-- Finite arithmetic certificates are used, not reasserted as assumptions. -/
theorem finiteBounds_compare (n : Nat) (hn : 3 ≤ n) (hn' : n < 30)
    (q : List Int) (hq : q ∈ Cert.finiteCandidates n) :
    let g := Cert.distanceBounds q n
    let h := Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n
    g.lo1 > h.hi1 ∧ g.lo2 > h.hi2 := by
  have hnmem : n ∈ (List.range 27).map (·+3) := by
    apply List.mem_map.mpr
    exact ⟨n-3, List.mem_range.mpr (by omega), by omega⟩
  have hAll := Cert.finite_all
  change ((List.range 27).map (·+3)).all Cert.finiteCheck = true at hAll
  have hCheck := all_true_of_mem Cert.finiteCheck hAll hnmem
  let test (w : List Int) : Bool :=
    let g := Cert.distanceBounds w n
    let h := Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n
    decide (g.lo1 > h.hi1 ∧ g.lo2 > h.hi2)
  change (Cert.finiteCandidates n).all test = true at hCheck
  have hqChecked : test q = true := all_true_of_mem test hCheck hq
  exact of_decide_eq_true hqChecked

theorem H_shape_valid (n : Nat) (hn : 3 ≤ n) :
    (Shape.paw (n-1) n n 1).valid n := by
  simp only [Shape.valid]
  omega

theorem iso_refl {N : Nat} (A : Adj N) : Iso A A :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem H_shape_iso (n : Nat) : Iso (H n) ((Shape.paw (n-1) n n 1).graph (3*n)) :=
  iso_refl (H n)

/-- Finite comparison from certified rational intervals and the spectral
model. Both metrics are proved simultaneously by the same certificate. -/
theorem finite_shape_strict (n : Nat) (hn : 3 ≤ n) (hn' : n < 30)
    (A : Adj (3*n)) (xs hs : List ℝ) (hx : IsSpectrum A xs)
    (hh : IsSpectrum (H n) hs) (s : Shape) (hv : s.valid n)
    (hr : s.reduced n) (hi : Iso A (s.graph (3*n))) (p : Metric) :
    dist n p hs < dist n p xs := by
  obtain ⟨rs, hrs, hlen, hmax, hd⟩ := shape_spectral_model n s hv A xs hx hi
  obtain ⟨ts, hts, htlen, htmax, htd⟩ := shape_spectral_model n
    (.paw (n-1) n n 1) (H_shape_valid n hn) (H n) hs hh (H_shape_iso n)
  have hmember := finiteCandidates_complete n s hv hr
  have hc := finiteBounds_compare n hn hn' s.poly hmember
  have hg := distanceBounds_sound s.poly rs n hrs hmax hlen
  have ht := distanceBounds_sound (Shape.paw (n-1) n n 1).poly ts n hts htmax htlen
  have hpaw : (Shape.paw (n-1) n n 1).poly = Cert.paw (Int.ofNat n-1) n n 1 := by
    simp only [Shape.poly]
    rw [Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
  rw [hpaw] at ht
  dsimp only at hc hg ht
  cases p with
  | l1 =>
    rw [hd .l1, htd .l1]
    have hcast : ((Cert.distanceBounds s.poly n).lo1 : ℝ) >
        ((Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi1 : ℝ) := by
      exact_mod_cast hc.1
    linarith [hg.1, ht.2.2.1]
  | sqL2 =>
    rw [hd .sqL2, htd .sqL2]
    have hcast : ((Cert.distanceBounds s.poly n).lo2 : ℝ) >
        ((Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi2 : ℝ) := by
      exact_mod_cast hc.2
    linarith [hg.2.1, ht.2.2.2]

/-- Strict comparison for graphs isomorphic to neither K nor H.
This is the actual target, not a finite-n approximation. -/
theorem strict_of_noniso (n : Nat) (hn : 3 ≤ n) (p : Metric)
    (A : Adj (3*n)) (hA : IsSimple A) (xs hs : List ℝ)
    (hx : IsSpectrum A xs) (hh : IsSpectrum (H n) hs)
    (hnotK : ¬ Iso A (balanced n)) (hnotH : ¬ Iso A (H n)) :
    dist n p hs < dist n p xs := by
  by_contra h
  have hbetter : dist n p xs ≤ dist n p hs := le_of_not_gt h
  have hc : dist n p xs < cutoff p := lt_of_le_of_lt hbetter (H_cutoff n hn hs hh p)
  have hr := close_rank n hn A hA xs hx p hc
  have hnear := close_deviations n hn A hA xs hx p hr hc
  obtain ⟨s, hv, hi⟩ := classify_close n hn A hA xs hx hr hnear
  have hred := reduce_shape n hn A hA xs hs hx hh p hbetter hnear hnotK hnotH s hv hi
  by_cases hsmall : n < 30
  · exact h (finite_shape_strict n hn hsmall A xs hs hx hh s hv hred hi p)
  · have hn30 : 30 ≤ n := by omega
    have hb := bound_offsets n hn30 A hA xs hx p hc hnear s hv hred hi
    exact uniform_exclusion n hn30 A xs hx p s hv hred hb hi Cert.uniform_all ⟨hnear,hc⟩

/-- Conjecture 20: minimum and uniqueness, for every n >= 3 and p = 1,2.
The proof uses the analytic lemmas in Bridges/Model. -/
theorem conjecture20 (n : Nat) (hn : 3 ≤ n) (p : Metric)
    (A : Adj (3*n)) (hA : IsSimple A) (xs hs : List ℝ)
    (hx : IsSpectrum A xs) (hh : IsSpectrum (H n) hs)
    (hnotK : ¬ Iso A (balanced n)) :
    dist n p hs ≤ dist n p xs ∧
    (dist n p hs = dist n p xs ↔ Iso A (H n)) := by
  by_cases hi : Iso A (H n)
  · have he := iso_spectrum hi hx hh
    subst xs
    exact ⟨le_rfl, ⟨fun _ => hi, fun _ => rfl⟩⟩
  · have hlt := strict_of_noniso n hn p A hA xs hs hx hh hnotK hi
    exact ⟨le_of_lt hlt, ⟨fun he => False.elim ((ne_of_lt hlt) he),
      fun hiso => False.elim (hi hiso)⟩⟩

/-- Statement without explicit spectrum arguments. -/
theorem conjecture20_canonical (n : Nat) (hn : 3 ≤ n) (p : Metric)
    (A : Adj (3*n)) (hA : IsSimple A) (hnotK : ¬ Iso A (balanced n)) :
    distance p (spectrum (balanced n) (balanced_simple n)) (spectrum (H n) (H_simple n)) ≤
      distance p (spectrum (balanced n) (balanced_simple n)) (spectrum A hA) ∧
    (distance p (spectrum (balanced n) (balanced_simple n)) (spectrum (H n) (H_simple n)) =
      distance p (spectrum (balanced n) (balanced_simple n)) (spectrum A hA) ↔ Iso A (H n)) := by
  have hK := spectrum_unique (spectrum_spec (balanced n) (balanced_simple n)) (balanced_spectrum n hn)
  rw [hK]
  exact conjecture20 n hn p A hA _ _ (spectrum_spec A hA)
    (spectrum_spec (H n) (H_simple n)) hnotK

#print axioms conjecture20_canonical

end Conjecture20
