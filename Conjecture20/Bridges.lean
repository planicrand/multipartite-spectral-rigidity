import Conjecture20.Model
import Conjecture20.UniformProof
import Conjecture20.DirectCharpoly
import Conjecture20.RootCount
import Conjecture20.ShapeQuotient
import Conjecture20.Compression
import Conjecture20.PatternTable
import Conjecture20.RankProfile
import Conjecture20.FiberBlocks
import Conjecture20.Classification

/-! Analytic proof scripts. Source-complete checkpoint; elaboration and
kernel checking remain to be performed. -/
namespace Conjecture20

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- A real-rooted polynomial has exactly the indicated number of roots above
k/d, with multiplicities; the proof needs the exact form of Descartes' rule. -/
theorem countGT_sound (p : List Int) (rs : List ℝ) (k d : Int)
    (hr : RootsOf p rs) (hd : 0 < d) :
    Cert.countGT p k d = (rs.filter fun r => decide (r > (k : ℝ)/(d : ℝ))).length :=
  RootCount.countGT_sound p rs k d hr hd

/-- Division-free, exhaustive replacement for the Newton/bit-mask interface.
The direct certificate consumes the very coefficient list whose meaning has
been established, not the old unchecked implementation. -/
theorem charCoeffs_sound (m : Nat) (A : Adj m) (hA : IsSimple A) :
    ∃ e : Direct.Edge m → Bool,
      (Direct.coeffs (Direct.graph e)).length = m+1 ∧
      intPoly (Direct.coeffs (Direct.graph e)) = (adjMatrix A).charpoly :=
  Direct.charCoeffs_sound m A hA

/-- A descending list's i-th entry is above q exactly when at least
 i+1 entries are above q. Strict comparison also handles repeated roots. -/
private theorem filter_gt_index (rs : List ℝ) (h : rs.Pairwise (· ≥ ·))
    (q : ℝ) (i : Nat) (hi : i < rs.length) :
    i+1 ≤ (rs.filter fun r => decide (r > q)).length ↔ q < rs[i]! := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons a rs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases hqa : q < a
    · cases i with
      | zero => simp [List.filter_cons, hqa, List.getElem!_cons_zero]
      | succ i =>
        have hi' : i < rs.length := by simpa using hi
        have hh := ih ht i hi'
        simpa [List.filter_cons, hqa, List.getElem!_cons_succ] using hh
    · have hf : (rs.filter fun r => decide (r > q)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hm
        have hr : r ≤ q := (ha r hm).trans (le_of_not_gt hqa)
        simp [not_lt_of_ge hr]
      have hh : (a::rs)[i]! ≤ q := by
        have hm : (a::rs)[i]! ∈ a::rs := by
          rw [getElem!_pos (a::rs) i hi]
          exact List.getElem_mem hi
        rcases List.mem_cons.mp hm with he | he
        · rw [he]
          exact le_of_not_gt hqa
        · exact (ha _ he).trans (le_of_not_gt hqa)
      have hf' : ((a::rs).filter fun r => decide (r > q)) = [] := by
        simp [List.filter_cons,hqa,hf]
      rw [hf']
      exact iff_of_false (by simp) (not_lt_of_ge hh)

/-- Bisection preserves containment, regardless of the number of steps.
 The proof relies only on the root-count oracle at the query points. -/
private theorem bisect_contains (p : List Int) (j : Nat) (r : ℝ)
    (hc : ∀ k : Int, j ≤ Cert.countGT p k Cert.D ↔ (k : ℝ)/1000 < r)
    (fuel : Nat) (lo hi : Int) (hl : (lo : ℝ)/1000 ≤ r)
    (hu : r ≤ (hi : ℝ)/1000) :
    ((Cert.bisect p j fuel lo hi).1 : ℝ)/1000 ≤ r ∧
      r ≤ ((Cert.bisect p j fuel lo hi).2 : ℝ)/1000 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hl, hu⟩
  | succ fuel ih =>
    rw [Cert.bisect]
    split
    · exact ⟨hl, hu⟩
    · dsimp only
      split
      · rename_i hk
        exact ih _ _ (le_of_lt ((hc _).mp hk)) hu
      · rename_i hk
        exact ih _ _ hl (le_of_not_gt (fun hr => hk ((hc _).mpr hr)))

/-- Each computed root bracket contains the corresponding ordered real root. -/
theorem bracket_sound (p : List Int) (rs : List ℝ) (j M : Nat)
    (hr : RootsOf p rs) (hj : 0 < j) (hj' : j ≤ rs.length)
    (hM : ∀ r ∈ rs, |r| ≤ (M : ℝ)) :
    let b := Cert.bracket p j M
    (b.1 : ℝ)/1000 ≤ rs[j-1]! ∧ rs[j-1]! ≤ (b.2 : ℝ)/1000 := by
  have hi : j-1 < rs.length := by omega
  have hjEq : j-1+1 = j := by omega
  have hc : ∀ k : Int, j ≤ Cert.countGT p k Cert.D ↔ (k : ℝ)/1000 < rs[j-1]! := by
    intro k
    rw [countGT_sound p rs k Cert.D hr (by decide)]
    have h := filter_gt_index rs hr.2.1 ((k : ℝ)/1000) (j-1) hi
    rw [hjEq] at h
    simpa [Cert.D] using h
  have hm : rs[j-1]! ∈ rs := by
    rw [getElem!_pos rs (j-1) hi]
    exact List.getElem_mem hi
  have hab := abs_le.mp (hM _ hm)
  unfold Cert.bracket
  apply bisect_contains p j rs[j-1]! hc
  · push_cast
    norm_num [Cert.D] at hab ⊢
    linarith [hab.1]
  · push_cast
    norm_num [Cert.D] at hab ⊢
    linarith [hab.2]

noncomputable def shortTarget (n m : Nat) : List ℝ :=
  (Cert.target n m).map (fun x => (x : ℝ))

noncomputable def shortDist (n : Nat) (p : Metric) (rs : List ℝ) : ℝ :=
  distance p (shortTarget n rs.length) rs

private def BoundsOK (b : Cert.Bounds) (x y : ℝ) : Prop :=
  (b.lo1 : ℝ) ≤ x ∧ (b.lo2 : ℝ) ≤ y ∧ x ≤ (b.hi1 : ℝ) ∧ y ≤ (b.hi2 : ℝ)

private theorem absI_cast (z : Int) : (Cert.absI z : ℝ) = |(z : ℝ)| := by
  unfold Cert.absI
  by_cases hz : 0 ≤ z
  · have hzr : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    rw [max_eq_left (by omega), abs_of_nonneg hzr]
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
    rw [max_eq_right (by omega), abs_of_nonpos hzr]
    push_cast <;> rfl

private theorem intervalBounds_sound (l u : Int) (x : ℝ)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    BoundsOK (Cert.intervalBounds l u) |x| (x^2) := by
  let h := max (Cert.absI l) (Cert.absI u)
  let b := if l ≤ 0 ∧ 0 ≤ u then 0 else min (Cert.absI l) (Cert.absI u)
  have hah : (Cert.absI l : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (show Cert.absI l ≤ h from le_max_left _ _)
  have hbh : (Cert.absI u : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (show Cert.absI u ≤ h from le_max_right _ _)
  rw [absI_cast] at hah hbh
  have hupper : |x| ≤ (h : ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (l : ℝ)]
    · linarith [le_abs_self (u : ℝ)]
  have hnabs (z : Int) : 0 ≤ Cert.absI z := by
    unfold Cert.absI
    omega
  have hb0 : 0 ≤ (b : ℝ) := by
    have hb0i : 0 ≤ b := by
      dsimp only [b]
      split
      · omega
      · exact le_min (hnabs _) (hnabs _)
    exact_mod_cast hb0i
  have hlower : (b : ℝ) ≤ |x| := by
    by_cases hs : l ≤ 0 ∧ 0 ≤ u
    · simp [b, hs, abs_nonneg]
    · have hbl : (b : ℝ) ≤ (Cert.absI l : ℝ) := by
        exact_mod_cast (show b ≤ Cert.absI l by
          simpa only [b, if_neg hs] using min_le_left (Cert.absI l) (Cert.absI u))
      have hbu : (b : ℝ) ≤ (Cert.absI u : ℝ) := by
        exact_mod_cast (show b ≤ Cert.absI u by
          simpa only [b, if_neg hs] using min_le_right (Cert.absI l) (Cert.absI u))
      rw [absI_cast] at hbl hbu
      by_cases hpos : 0 < l
      · have hposr : 0 ≤ (l : ℝ) := by exact_mod_cast (le_of_lt hpos)
        rw [abs_of_nonneg hposr] at hbl
        exact hbl.trans (hl.trans (le_abs_self x))
      · have hneg : u < 0 := by omega
        have hnegr : (u : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hneg)
        rw [abs_of_nonpos hnegr] at hbu
        linarith [neg_le_abs x]
  have hh0 : 0 ≤ (h : ℝ) := (abs_nonneg x).trans hupper
  have hlsq : (b : ℝ)^2 ≤ x^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hlower) (add_nonneg (abs_nonneg x) hb0)
    nlinarith [sq_abs x]
  have husq : x^2 ≤ (h : ℝ)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hupper) (add_nonneg hh0 (abs_nonneg x))
    nlinarith [sq_abs x]
  change (b : ℝ) ≤ |x| ∧ ((b*b : Int) : ℝ) ≤ x^2 ∧
    |x| ≤ (h : ℝ) ∧ x^2 ≤ ((h*h : Int) : ℝ)
  push_cast
  exact ⟨hlower, by simpa [pow_two] using hlsq, hupper, by simpa [pow_two] using husq⟩

private theorem coordBounds_sound (p : List Int) (M j : Nat) (q : Int) (r : ℝ)
    (hl : ((Cert.bracket p j M).1 : ℝ)/1000 ≤ r)
    (hu : r ≤ ((Cert.bracket p j M).2 : ℝ)/1000) :
    BoundsOK (Cert.coordBounds p M j q) (1000*|(q : ℝ)-r|)
      (1000000*((q : ℝ)-r)^2) := by
  have h := intervalBounds_sound ((Cert.bracket p j M).1-q*Cert.D)
    ((Cert.bracket p j M).2-q*Cert.D) (1000*(r-(q : ℝ)))
    (by push_cast; norm_num [Cert.D] <;> linarith)
    (by push_cast; norm_num [Cert.D] <;> linarith)
  have ha : |1000*(r-(q : ℝ))| = 1000*|(q : ℝ)-r| := by
    rw [abs_mul, abs_sub_comm r (q : ℝ)] <;> norm_num
  have hb : (1000*(r-(q : ℝ)))^2 = 1000000*((q : ℝ)-r)^2 := by ring
  rw [ha,hb] at h
  exact h

private theorem addBounds_sound {a b : Cert.Bounds} {x y z w : ℝ}
    (ha : BoundsOK a x y) (hb : BoundsOK b z w) :
    BoundsOK (Cert.addBounds a b) (x+z) (y+w) := by
  rcases ha with ⟨ha1,ha2,ha3,ha4⟩
  rcases hb with ⟨hb1,hb2,hb3,hb4⟩
  unfold BoundsOK Cert.addBounds
  dsimp only
  push_cast
  exact ⟨add_le_add ha1 hb1,add_le_add ha2 hb2,add_le_add ha3 hb3,add_le_add ha4 hb4⟩

private theorem boundsFrom_sound (p : List Int) (M : Nat) (qs : List Int)
    (rs : List ℝ) (j : Nat) (hlen : qs.length = rs.length)
    (h : ∀ i, i < rs.length →
      ((Cert.bracket p (j+i+1) M).1 : ℝ)/1000 ≤ rs[i]! ∧
      rs[i]! ≤ ((Cert.bracket p (j+i+1) M).2 : ℝ)/1000) :
    BoundsOK (Cert.boundsFrom p M j qs)
      (1000*distance .l1 (qs.map fun q => (q : ℝ)) rs)
      (1000000*distance .sqL2 (qs.map fun q => (q : ℝ)) rs) := by
  induction qs generalizing rs j with
  | nil =>
    cases rs with
    | nil => simp [Cert.boundsFrom, BoundsOK, distance]
    | cons r rs => simp at hlen
  | cons q qs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hhead := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem!_cons_zero] at hhead
      have htail : ∀ i, i < rs.length →
          ((Cert.bracket p (j+1+i+1) M).1 : ℝ)/1000 ≤ rs[i]! ∧
          rs[i]! ≤ ((Cert.bracket p (j+1+i+1) M).2 : ℝ)/1000 := by
        intro i hi
        have hh := h (i+1) (by simpa using hi)
        simpa [List.getElem!_cons_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
      have hlen' : qs.length = rs.length := by simpa using hlen
      have hc := coordBounds_sound p M (j+1) q r hhead.1 hhead.2
      have ht := ih rs (j+1) hlen' htail
      have hh := addBounds_sound hc ht
      simpa [Cert.boundsFrom, distance, mul_add] using hh

/-- Exact integer bounds on the two real distances. -/
theorem distanceBounds_sound (p : List Int) (rs : List ℝ) (n : Nat)
    (hr : RootsOf p rs) (hM : ∀ r ∈ rs, |r| ≤ (3*n : Nat))
    (hsize : 3 ≤ rs.length) :
    let b := Cert.distanceBounds p n
    (b.lo1 : ℝ) ≤ 1000*shortDist n .l1 rs ∧
    (b.lo2 : ℝ) ≤ 1000000*shortDist n .sqL2 rs ∧
    1000*shortDist n .l1 rs ≤ (b.hi1 : ℝ) ∧
    1000000*shortDist n .sqL2 rs ≤ (b.hi2 : ℝ) := by
  have hm : p.length-1 = rs.length := by have := hr.1; omega
  have hlen : (Cert.target n (p.length-1)).length = rs.length := by
    simp [hm, Cert.target] <;> omega
  have hh := boundsFrom_sound p (3*n) (Cert.target n (p.length-1)) rs 0 hlen (by
    intro i hi
    have hb := bracket_sound p rs (i+1) (3*n) hr (by omega) (by omega) hM
    simpa using hb)
  simpa [BoundsOK, Cert.distanceBounds, shortDist, shortTarget, hm] using hh

/-- The quotient-matrix reduction: the nonzero spectrum of a blow-up is the
spectrum of its symmetrized weighted quotient, with the extra zero in Bull
removed. The distance equality needs the inertia of these three templates. -/
theorem shape_spectral_model (n : Nat) (s : Shape) (hs : s.valid n)
    (A : Adj (3*n)) (xs : List ℝ) (hx : IsSpectrum A xs)
    (hiso : Iso A (s.graph (3*n))) :
    ∃ rs : List ℝ, RootsOf s.poly rs ∧ 3 ≤ rs.length ∧
      (∀ r ∈ rs, |r| ≤ (3*n : Nat)) ∧
      ∀ p, dist n p xs = shortDist n p rs := by
  obtain ⟨rs,hrs,hlen,hbound,hpad⟩ := ShapeQuotient.shape_roots n s hs A xs hx hiso
  refine ⟨rs,hrs,hlen,hbound,?_⟩
  intro p
  have dcons (x y : ℝ) (as bs : List ℝ) :
      distance p (x::as) (y::bs) = (match p with | .l1 => |x-y| | .sqL2 => (x-y)^2) + distance p as bs := by
    cases p <;> rfl
  have hz (as bs : List ℝ) : ∀ k : Nat,
      distance p (List.replicate k 0 ++ as) (List.replicate k 0 ++ bs) = distance p as bs := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ,List.cons_append,dcons,ih]; cases p <;> simp
  rcases hpad with ⟨r,t,u,hr,hxpad⟩ | ⟨r,v,t,u,hr,hxpad⟩
  · rw [hr,hxpad]
    have ht : shortTarget n 3 = [2*(n:ℝ),-(n:ℝ),-(n:ℝ)] := by simp [shortTarget,Cert.target]
    unfold dist targetSpectrum shortDist
    change distance p ((2*(n:ℝ))::(List.replicate (3*n-3) 0 ++ [-(n:ℝ),-(n:ℝ)]))
      (r::(List.replicate (3*n-3) 0 ++ [t,u])) = distance p (shortTarget n 3) [r,t,u]
    rw [ht,dcons,dcons,hz]
  · rw [hr,hxpad]
    have hN : 4≤3*n := by
      have hh := hx.1
      rw [hxpad] at hh
      simp at hh; omega
    have he : 3*n-3=(3*n-4)+1 := by omega
    have ht : shortTarget n 4 = [2*(n:ℝ),0,-(n:ℝ),-(n:ℝ)] := by simp [shortTarget,Cert.target]
    unfold dist targetSpectrum shortDist
    rw [he,List.replicate_succ]
    change distance p ((2*(n:ℝ))::0::(List.replicate (3*n-4) 0 ++ [-(n:ℝ),-(n:ℝ)]))
      (r::v::(List.replicate (3*n-4) 0 ++ [t,u])) = distance p (shortTarget n 4) [r,v,t,u]
    rw [ht,dcons,dcons,dcons,dcons,hz]

private theorem distance_nonneg (p : Metric) (xs ys : List ℝ) : 0 ≤ distance p xs ys := by
  induction xs generalizing ys with
  | nil => simp [distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      cases p with
      | l1 =>
        change 0 ≤ |x-y| + distance .l1 xs ys
        exact add_nonneg (abs_nonneg _) (ih ys)
      | sqL2 =>
        change 0 ≤ (x-y)^2 + distance .sqL2 xs ys
        exact add_nonneg (sq_nonneg _) (ih ys)

/-- Zero spectral distance identifies equal lists, provided their lengths agree. -/
private theorem distance_l1_zero_eq (xs ys : List ℝ) (hlen : xs.length = ys.length)
    (hz : distance .l1 xs ys = 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hnon := distance_nonneg .l1 xs ys
      change |x-y| + distance .l1 xs ys = 0 at hz
      have hxy : |x-y| = 0 := by linarith [abs_nonneg (x-y)]
      have htail : distance .l1 xs ys = 0 := by linarith
      have he : x = y := sub_eq_zero.mp (abs_eq_zero.mp hxy)
      have he' := ih ys (by simpa using hlen) htail
      rw [he, he']

/-- Spectrum of the balanced tripartite graph, by the quotient reduction
and the zero-distance characterization. No new spectral assumption is used. -/
theorem balanced_spectrum (n : Nat) (hn : 3 ≤ n) :
    IsSpectrum (balanced n) (targetSpectrum n) := by
  let xs := spectrum (balanced n) (balanced_simple n)
  have hx := spectrum_spec (balanced n) (balanced_simple n)
  have hv : (Shape.tri n n n).valid n := by simp [Shape.valid]; omega
  have hi : Iso (balanced n) ((Shape.tri n n n).graph (3*n)) :=
    ⟨Equiv.refl _, fun _ _ => rfl⟩
  obtain ⟨rs, hrs, _, _, hd⟩ := shape_spectral_model n (.tri n n n) hv _ xs hx hi
  have hpoly : rootProduct [2*(n : ℝ), -(n : ℝ), -(n : ℝ)] =
      intPoly (Shape.tri n n n).poly := by
    norm_num [rootProduct, intPoly, Shape.poly, Cert.tri, List.zipIdx, map_mul, map_add] <;>
      push_cast <;> (try simp [map_mul, map_add, map_neg, map_ofNat]) <;> ring
  have hs : rs = [2*(n : ℝ), -(n : ℝ), -(n : ℝ)] := by
    apply ordered_roots_unique hrs.2.1
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      simp [List.pairwise_cons] <;> linarith
    · exact hrs.2.2.trans hpoly.symm
  have hz : dist n .l1 xs = 0 := by
    rw [hd .l1, hs]
    norm_num [shortDist, shortTarget, Cert.target, distance]
  have hlen : (targetSpectrum n).length = xs.length := by
    rw [hx.1]
    simp [targetSpectrum] <;> omega
  have he := distance_l1_zero_eq (targetSpectrum n) xs hlen hz
  rw [he]
  exact hx

private theorem H_quotient (n : Nat) (hn : 3 ≤ n) (xs : List ℝ)
    (hx : IsSpectrum (H n) xs) :
    ∃ rs : List ℝ, RootsOf (Cert.paw (Int.ofNat n-1) n n 1) rs ∧
      3 ≤ rs.length ∧ (∀ r ∈ rs, |r| ≤ (3*n : Nat)) ∧
      ∀ p, dist n p xs = shortDist n p rs := by
  have hv : (Shape.paw (n-1) n n 1).valid n := by
    simp only [Shape.valid]; omega
  obtain ⟨rs, hr, hl, hm, hd⟩ := shape_spectral_model n (.paw (n-1) n n 1) hv
    (H n) xs hx ⟨Equiv.refl _, fun _ _ => rfl⟩
  have hp : (Shape.paw (n-1) n n 1).poly = Cert.paw (Int.ofNat n-1) n n 1 := by
    simp only [Shape.poly]
    rw [Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
  rw [hp] at hr
  exact ⟨rs, hr, hl, hm, hd⟩

private noncomputable def hCubic (N x : ℝ) : ℝ :=
  x^3-N*x^2-(2*N^2-N-1)*x+N^2-N

private theorem hCubic_cont (N : ℝ) : Continuous (hCubic N) := by
  unfold hCubic
  fun_prop

private theorem zero_between (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha,hb⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hab hf.continuousOn hmem
  exact ⟨r, hr.1, hr.2, he⟩

private theorem zero_between' (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ)
    (hab : a ≤ b) (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ f r = 0 := by
  obtain ⟨r, hr, hs, he⟩ := zero_between (fun x => -f x) hf.neg a b hab
    (by simpa using ha) (by simpa using hb)
  exact ⟨r, hr, hs, by simpa using he⟩

private theorem eval_rootProduct_zero (rs : List ℝ) (r : ℝ) :
    (rootProduct rs).eval r = 0 ↔ r ∈ rs := by
  induction rs with
  | nil => simp [rootProduct]
  | cons a rs ih =>
    have h : rootProduct (a::rs) = (Polynomial.X-Polynomial.C a)*rootProduct rs := by
      simp [rootProduct]
    rw [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, ih]
    simp [eq_comm]

private theorem H_poly_eval (n : Nat) (z : ℝ) :
    (intPoly (Cert.paw (Int.ofNat n-1) n n 1)).eval z =
      (z+(n : ℝ))*hCubic (n : ℝ) z := by
  norm_num [intPoly, Cert.paw, List.zipIdx, hCubic] <;> push_cast <;> ring

/-- Four distinct known roots exhaust a four-element ordered root list. -/
private theorem ordered_four (rs : List ℝ) (hlen : rs.length = 4)
    (hord : rs.Pairwise (· ≥ ·)) (r s t u : ℝ)
    (hrs : s < r) (hst : t < s) (htu : u < t)
    (hr : r ∈ rs) (hs : s ∈ rs) (ht : t ∈ rs) (hu : u ∈ rs) :
    rs = [r,s,t,u] := by
  cases rs with
  | nil => simp at hlen
  | cons a rs =>
    cases rs with
    | nil => simp at hlen
    | cons b rs =>
      cases rs with
      | nil => simp at hlen
      | cons c rs =>
        cases rs with
        | nil => simp at hlen
        | cons d rs =>
          cases rs with
          | cons e es => simp at hlen
          | nil =>
            have hab : b ≤ a := (List.pairwise_cons.mp hord).1 b (by simp)
            have htail := (List.pairwise_cons.mp hord).2
            have hbc : c ≤ b := (List.pairwise_cons.mp htail).1 c (by simp)
            have hcd : d ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp htail).2).1 d (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs ht hu
            rcases hr with hr|hr|hr|hr <;>
              rcases hs with hs|hs|hs|hs <;>
              rcases ht with ht|ht|ht|ht <;>
              rcases hu with hu|hu|hu|hu <;>
              first | (simpa only [← hr, ← hs, ← ht, ← hu]) | (exfalso; linarith)

/-- Roots of the cubic factor, for every real N >= 5, with rational bounds. -/
private theorem H_cubic_roots (N : ℝ) (hN : 5 ≤ N) :
    ∃ r s t : ℝ, 2*N-17/30 < r ∧ r < 2*N-1/2 ∧
      2/5 < s ∧ s < 1/2 ∧ -N < t ∧ t < 0 ∧
      hCubic N r = 0 ∧ hCubic N s = 0 ∧ hCubic N t = 0 ∧ r+s+t=N := by
  have hf := hCubic_cont N
  have h1 : hCubic N (2*N-17/30) < 0 := by
    unfold hCubic
    nlinarith [sq_nonneg (N-5)]
  have h2 : 0 < hCubic N (2*N-1/2) := by unfold hCubic; nlinarith
  have h3 : 0 < hCubic N (2/5) := by unfold hCubic; nlinarith [sq_nonneg (N-5)]
  have h4 : hCubic N (1/2) < 0 := by unfold hCubic; nlinarith
  have h5 : hCubic N (-N) < 0 := by unfold hCubic; nlinarith
  have h6 : 0 < hCubic N 0 := by unfold hCubic; nlinarith [sq_nonneg (N-5)]
  obtain ⟨r, hr1, hr2, hr⟩ := zero_between _ hf _ _ (by linarith) h1.le h2.le
  obtain ⟨s, hs1, hs2, hs⟩ := zero_between' _ hf _ _ (by norm_num) h3.le h4.le
  obtain ⟨t, ht1, ht2, ht⟩ := zero_between _ hf _ _ (by linarith) h5.le h6.le
  have strictL (a x : ℝ) (ha : hCubic N a ≠ 0) (hx : hCubic N x = 0)
      (hax : a ≤ x) : a < x := lt_of_le_of_ne hax (fun h => ha (by rw [h]; exact hx))
  have strictR (x b : ℝ) (hb : hCubic N b ≠ 0) (hx : hCubic N x = 0)
      (hxb : x ≤ b) : x < b := lt_of_le_of_ne hxb (fun h => hb (by rw [← h]; exact hx))
  have hrs : r ≠ s := by linarith
  have hst : s ≠ t := by linarith
  have hrt : r ≠ t := by linarith
  have hA : (r-s)*(r^2+r*s+s^2-N*(r+s)-(2*N^2-N-1)) = 0 := by
    unfold hCubic at hr hs
    linear_combination hr-hs
  have hB : (s-t)*(s^2+s*t+t^2-N*(s+t)-(2*N^2-N-1)) = 0 := by
    unfold hCubic at hs ht
    linear_combination hs-ht
  have hA' := (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr hrs)
  have hB' := (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hst)
  have hC : (r-t)*(r+s+t-N) = 0 := by linear_combination hA'-hB'
  have hsum : r+s+t=N := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left (sub_ne_zero.mpr hrt))
  exact ⟨r,s,t, strictL _ _ h1.ne hr hr1, strictR _ _ (ne_of_gt h2) hr hr2,
    strictL _ _ (ne_of_gt h3) hs hs1, strictR _ _ h4.ne hs hs2,
    strictL _ _ h5.ne ht ht1, strictR _ _ (ne_of_gt h6) ht ht2, hr,hs,ht,hsum⟩

private theorem H_large_formula (n : Nat) (hn : 5 ≤ n) (xs : List ℝ)
    (hx : IsSpectrum (H n) xs) :
    ∃ x y : ℝ, 1/2 < x ∧ x < 17/30 ∧ 2/5 < y ∧ y < 1/2 ∧
      dist n .l1 xs = 2*x ∧ dist n .sqL2 xs = x^2+y^2+(x-y)^2 := by
  obtain ⟨rs, hrs, _, _, hd⟩ := H_quotient n (by omega) xs hx
  let N : ℝ := n
  have hN : 5 ≤ N := by dsimp [N]; exact_mod_cast hn
  obtain ⟨r,s,t,hr1,hr2,hs1,hs2,ht1,ht2,hr,hs,ht,hsum⟩ := H_cubic_roots N hN
  have memRoot (z : ℝ) (hz : hCubic N z = 0) : z ∈ rs := by
    apply (eval_rootProduct_zero rs z).mp
    rw [hrs.2.2, H_poly_eval]
    change (z+N)*hCubic N z = 0
    rw [hz, mul_zero]
  have hu : -N ∈ rs := by
    apply (eval_rootProduct_zero rs (-N)).mp
    rw [hrs.2.2, H_poly_eval]
    change (-N+N)*hCubic N (-N) = 0
    simp
  have hlen : rs.length = 4 := by
    have h := hrs.1
    simp [Cert.paw] at h
    omega
  have he := ordered_four rs hlen hrs.2.1 r s t (-N)
    (by linarith) (by linarith) ht1 (memRoot r hr) (memRoot s hs) (memRoot t ht) hu
  refine ⟨2*N-r,s,by linarith,by linarith,hs1,hs2,?_,?_⟩
  · rw [hd .l1, he]
    have heval : shortDist n .l1 [r,s,t,-N] = |2*N-r| + |-s| + |-N-t| := by
      norm_num [shortDist, shortTarget, Cert.target, distance, N] <;> ring
    rw [heval, abs_of_nonneg (by linarith : 0 ≤ 2*N-r),
      abs_of_nonpos (by linarith : -s ≤ 0), abs_of_nonpos (by linarith : -N-t ≤ 0)]
    linarith
  · rw [hd .sqL2, he]
    have heval : shortDist n .sqL2 [r,s,t,-N] = (2*N-r)^2+s^2+(-N-t)^2 := by
      norm_num [shortDist, shortTarget, Cert.target, distance, N] <;> ring
    rw [heval]
    have hrel : t = N-r-s := by linarith
    rw [hrel]
    ring

/-- Bounds for H: finite certificate for n=3,4 and the cubic for n>=5. -/
theorem H_cutoff (n : Nat) (hn : 3 ≤ n) (xs : List ℝ)
    (hx : IsSpectrum (H n) xs) (p : Metric) : dist n p xs < cutoff p := by
  by_cases hlarge : 5 ≤ n
  · obtain ⟨x,y,hx1,hx2,hy1,hy2,hl,hq⟩ := H_large_formula n hlarge xs hx
    have h := H_bounds_rectangle x y (by linarith) hx2.le hy1.le hy2.le
    cases p with
    | l1 => rw [hl]; exact h.1
    | sqL2 => rw [hq]; exact h.2
  · obtain ⟨rs,hrs,hl,hm,hd⟩ := H_quotient n hn xs hx
    have hb := distanceBounds_sound _ rs n hrs hm hl
    have hsmall : 9*(Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi1 < 11000 ∧
        12*(Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi2 < 7000000 := by
      have hn4 : n ≤ 4 := by omega
      interval_cases n <;> native_decide
    dsimp only at hb
    cases p with
    | l1 =>
      rw [hd .l1]
      have h : (9 : ℝ)*(Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi1 < 11000 := by exact_mod_cast hsmall.1
      unfold cutoff
      linarith [hb.2.2.1]
    | sqL2 =>
      rw [hd .sqL2]
      have h : (12 : ℝ)*(Cert.distanceBounds (Cert.paw (Int.ofNat n-1) n n 1) n).hi2 < 7000000 := by exact_mod_cast hsmall.2
      unfold cutoff
      linarith [hb.2.2.2]

theorem H_tight_l1 (n : Nat) (hn : 5 ≤ n) (xs : List ℝ)
    (hx : IsSpectrum (H n) xs) : dist n .l1 xs < 17/15 := by
  obtain ⟨x,y,_,hx2,_,_,hl,_⟩ := H_large_formula n hn xs hx
  rw [hl]
  linarith

noncomputable def Near (n : Nat) (xs : List ℝ) : Prop :=
  ∀ j : Nat, j < 3*n → |xs[j]! - (targetSpectrum n)[j]!| < 2/3

private theorem rootProduct_splits (xs : List ℝ) :
    (rootProduct xs).Splits (RingHom.id ℝ) := by
  induction xs with
  | nil => simpa [rootProduct] using (Polynomial.splits_one (RingHom.id ℝ))
  | cons a xs ih =>
    have he : rootProduct (a::xs) = (Polynomial.X-Polynomial.C a)*rootProduct xs := by
      simp [rootProduct]
    rw [he]
    exact Polynomial.splits_mul _ (Polynomial.splits_X_sub_C _) ih

private theorem spectrum_sum_zero {N : Nat} (A : Adj N) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) : xs.sum = 0 := by
  have hsplit := rootProduct_splits xs
  rw [hx.2.2] at hsplit
  have ht := Matrix.trace_eq_sum_roots_charpoly_of_splits hsplit
  rw [← hx.2.2, rootProduct_roots] at ht
  have hz : (adjMatrix A).trace = 0 := by
    simp [Matrix.trace, adjMatrix, hA.2]
  rw [hz] at ht
  simpa using ht.symm

private noncomputable def diffs (xs ts : List ℝ) : List ℝ :=
  xs.zipWith (· - ·) ts

private noncomputable def cost (p : Metric) (x : ℝ) : ℝ :=
  match p with | .l1 => |x| | .sqL2 => x^2

private theorem cost_nonneg (p : Metric) (x : ℝ) : 0 ≤ cost p x := by
  cases p <;> simp [cost, abs_nonneg, sq_nonneg]

private theorem cost_zero (p : Metric) : cost p 0 = 0 := by cases p <;> simp [cost]

private theorem distance_cons' (p : Metric) (x t : ℝ) (xs ts : List ℝ) :
    distance p (t::ts) (x::xs) = cost p (x-t) + distance p ts xs := by
  cases p with
  | l1 => simp [distance, cost, abs_sub_comm]
  | sqL2 =>
    change (t-x)^2 + distance .sqL2 ts xs = (x-t)^2 + distance .sqL2 ts xs
    ring

private theorem diffs_sum (xs ts : List ℝ) (h : xs.length = ts.length) :
    (diffs xs ts).sum = xs.sum-ts.sum := by
  induction xs generalizing ts with
  | nil => cases ts with | nil => simp [diffs] | cons t ts => simp at h
  | cons x xs ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      have he := ih ts (by simpa using h)
      change x-t+(diffs xs ts).sum = x+xs.sum-(t+ts.sum)
      rw [he]; ring

private theorem diffs_cost (p : Metric) (xs ts : List ℝ) :
    ((diffs xs ts).map (cost p)).sum = distance p ts xs := by
  induction xs generalizing ts with
  | nil => simp [diffs, distance]
  | cons x xs ih =>
    cases ts with
    | nil => simp [diffs, distance]
    | cons t ts =>
      rw [distance_cons']
      change cost p (x-t) + ((diffs xs ts).map (cost p)).sum = _
      rw [ih ts]

private theorem rank_cons (x : ℝ) (xs : List ℝ) :
    rankOfSpectrum (x::xs) = (if x=0 then 0 else 1) + rankOfSpectrum xs := by
  classical
  by_cases h : x=0 <;> simp [rankOfSpectrum, h] <;> omega

/-- A zero entry of the original list cannot contribute to a nonzero
 deviation when the nonzero target entries have magnitude at least three. -/
private theorem diffs_rank (p : Metric) (xs ts : List ℝ)
    (ht : ∀ t ∈ ts, t = 0 ∨ 3 ≤ |t|)
    (hc : distance p ts xs < cutoff p) :
    rankOfSpectrum (diffs xs ts) ≤ rankOfSpectrum xs := by
  induction xs generalizing ts with
  | nil => simp [diffs, rankOfSpectrum]
  | cons x xs ih =>
    cases ts with
    | nil => simp [diffs, rankOfSpectrum]
    | cons t ts =>
      rw [distance_cons'] at hc
      have htail := ih ts (fun z hz => ht z (by simp [hz]))
        (by linarith [cost_nonneg p (x-t)])
      have hzero : x = 0 → x-t = 0 := by
        intro hx
        rcases ht t (by simp) with h | h
        · simp [hx,h]
        · exfalso
          have hn := distance_nonneg p ts xs
          cases p with
          | l1 =>
            simp [hx, cost, cutoff] at hc
            linarith
          | sqL2 =>
            simp [hx, cost, cutoff] at hc
            have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |t|+3 by positivity)
            nlinarith [sq_abs t]
      change rankOfSpectrum ((x-t)::diffs xs ts) ≤ rankOfSpectrum (x::xs)
      rw [rank_cons, rank_cons]
      by_cases hx : x=0
      · have htz : t = 0 := by have h := hzero hx; linarith
        simp [hx, htz, htail]
      · by_cases hd : x-t=0 <;> simp [hx,hd] <;> omega

private noncomputable def nonzeros (xs : List ℝ) : List ℝ := by
  classical
  exact xs.filter fun x => decide (x ≠ 0)

private theorem nonzeros_sum (xs : List ℝ) : (nonzeros xs).sum = xs.sum := by
  classical
  induction xs with
  | nil => simp [nonzeros]
  | cons x xs ih =>
    by_cases h : x=0
    · subst x
      simpa [nonzeros] using ih
    · simpa [nonzeros, h] using congrArg (fun z : ℝ => x+z) ih

private theorem nonzeros_cost (p : Metric) (xs : List ℝ) :
    ((nonzeros xs).map (cost p)).sum = (xs.map (cost p)).sum := by
  classical
  induction xs with
  | nil => simp [nonzeros]
  | cons x xs ih =>
    by_cases h : x=0
    · subst x
      simpa [nonzeros, cost_zero] using ih
    · simpa [nonzeros, h] using congrArg (fun z : ℝ => cost p x+z) ih

private theorem target_len (n : Nat) (hn : 3 ≤ n) : (targetSpectrum n).length = 3*n := by
  simp [targetSpectrum] <;> omega

private theorem target_sum (n : Nat) : (targetSpectrum n).sum = 0 := by
  simp [targetSpectrum] <;> ring

/-- An excess eigenvalue can fail to be an excess deviation only at a target
coordinate with the same sign. No ordering assumptions are needed. -/
private theorem tally_diffs (s q : ℝ) (xs ts : List ℝ) (hl : xs.length = ts.length) :
    tally s q xs ≤ tally s q (diffs xs ts) + tally s 0 ts := by
  induction xs generalizing ts with
  | nil => simp [tally]
  | cons x xs ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      have hi := ih ts (by simpa using hl)
      change tally s q (x::xs) ≤ tally s q ((x-t)::diffs xs ts) + tally s 0 (t::ts)
      rw [RankProfile.tally_cons,RankProfile.tally_cons,RankProfile.tally_cons]
      have hstep : q < s*x → ¬ 0 < s*t → q < s*(x-t) := by
        intro h1 h2
        rw [mul_sub]
        linarith
      by_cases h1 : q < s*x <;> by_cases h2 : 0 < s*t <;>
        by_cases h3 : q < s*(x-t) <;> simp [h1,h2,h3] <;>
        first | omega | exact False.elim (h3 (hstep h1 h2))

private theorem tally_target (n : Nat) (hn : 3 ≤ n) :
    tally 1 0 (targetSpectrum n) = 1 ∧ tally (-1) 0 (targetSpectrum n) = 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0< n by omega)
  have h2 : (0:ℝ) < 2*(n:ℝ) := by positivity
  have h3 : ¬ (0:ℝ) < -(n:ℝ) := by linarith
  have h4 : ¬ (0:ℝ) < -(2*(n:ℝ)) := by linarith
  simp [tally,targetSpectrum,hnr,h2,h3,h4,show ¬ (n:ℝ) < 0 by linarith]

/-- One-sided absolute-value mass is bounded by half the total for trace-zero
lists. This inequality itself does not assume trace zero. -/
private theorem tally_abs_mass (s q : ℝ) (hs : s=1 ∨ s= -1) (ds : List ℝ) :
    2*q*(tally s q ds : ℝ) ≤ (ds.map (cost .l1)).sum + s*ds.sum := by
  induction ds with
  | nil => simp [tally,cost]
  | cons x ds ih =>
    have h0 : s*x ≤ |x| := by
      rcases hs with rfl | rfl
      · simpa using le_abs_self x
      · simpa using neg_le_abs x
    have h1 : 0 ≤ |x|+s*x := by
      rcases hs with rfl | rfl
      · linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    rw [RankProfile.tally_cons]
    simp only [List.map_cons,List.sum_cons,cost]
    by_cases h : q < s*x
    · simp [h]; push_cast; nlinarith
    · simp [h]; nlinarith

/-- Positive and negative counts contribute on disjoint coordinates. -/
private theorem tally_square_mass (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (ds : List ℝ) :
    q^2*(tally 1 q ds : ℝ) + r^2*(tally (-1) r ds : ℝ) ≤
      (ds.map (cost .sqL2)).sum := by
  induction ds with
  | nil => simp [tally,cost]
  | cons x ds ih =>
    rw [RankProfile.tally_cons,RankProfile.tally_cons]
    simp only [List.map_cons,List.sum_cons,cost]
    by_cases hp : q < 1*x <;> by_cases hm : r < (-1)*x
    · exfalso; linarith
    · have he : q^2 ≤ x^2 := by
        have ht : 0 ≤ (x-q)*(x+q) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      simp only [if_pos hp, if_neg hm, zero_add, Nat.cast_add, Nat.cast_one]
      nlinarith
    · have he : r^2 ≤ x^2 := by
        have ht : 0 ≤ (-x-r)*(-x+r) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      simp only [if_neg hp, if_pos hm, zero_add, Nat.cast_add, Nat.cast_one]
      nlinarith
    · simp only [if_neg hp, if_neg hm, zero_add]
      nlinarith [sq_nonneg x]

/-- The four threshold profiles are incompatible with either cutoff. -/
private theorem obstruction_not_close (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n))
    (hA : IsSimple A) (xs : List ℝ) (hx : IsSpectrum A xs) (p : Metric)
    (hc : dist n p xs < cutoff p) : ¬ RankProfile.obstruction xs := by
  let ds := diffs xs (targetSpectrum n)
  have hlen := hx.1.trans (target_len n hn).symm
  have hs : ds.sum = 0 := by
    dsimp [ds]
    rw [diffs_sum _ _ hlen,spectrum_sum_zero A hA xs hx,target_sum,sub_zero]
  have hd : (ds.map (cost p)).sum < cutoff p := by
    change ((diffs xs (targetSpectrum n)).map (cost p)).sum < cutoff p
    rw [diffs_cost]; exact hc
  obtain ⟨htp,htm⟩ := tally_target n hn
  have hp (q : ℝ) (j : Nat) (h : j+1 ≤ tally 1 q xs) : j ≤ tally 1 q ds := by
    have hh := tally_diffs 1 q xs (targetSpectrum n) hlen
    rw [htp] at hh
    change j ≤ tally 1 q (diffs xs (targetSpectrum n))
    omega
  have hm (q : ℝ) (j : Nat) (h : j+2 ≤ tally (-1) q xs) : j ≤ tally (-1) q ds := by
    have hh := tally_diffs (-1) q xs (targetSpectrum n) hlen
    rw [htm] at hh
    change j ≤ tally (-1) q (diffs xs (targetSpectrum n))
    omega
  intro ho
  rcases ho with h | h | h | ⟨h1,h2⟩
  · have hc' := hp (765/1000) 1 h
    have hcr : (1:ℝ) ≤ tally 1 (765/1000) ds := by exact_mod_cast hc'
    cases p with
    | l1 =>
      have he := tally_abs_mass 1 (765/1000) (Or.inl rfl) ds
      rw [hs] at he
      norm_num [cutoff] at hd he
      linarith
    | sqL2 =>
      have he := tally_square_mass (765/1000) 0 (by norm_num) le_rfl ds
      norm_num [cutoff] at hd he
      linarith
  · have hc' := hm (765/1000) 1 h
    have hcr : (1:ℝ) ≤ tally (-1) (765/1000) ds := by exact_mod_cast hc'
    cases p with
    | l1 =>
      have he := tally_abs_mass (-1) (765/1000) (Or.inr rfl) ds
      rw [hs] at he
      norm_num [cutoff] at hd he
      linarith
    | sqL2 =>
      have he := tally_square_mass 0 (765/1000) le_rfl (by norm_num) ds
      norm_num [cutoff] at hd he
      linarith
  · have hc' := hp (615/1000) 2 h
    have hcr : (2:ℝ) ≤ tally 1 (615/1000) ds := by exact_mod_cast hc'
    cases p with
    | l1 =>
      have he := tally_abs_mass 1 (615/1000) (Or.inl rfl) ds
      rw [hs] at he
      norm_num [cutoff] at hd he
      linarith
    | sqL2 =>
      have he := tally_square_mass (615/1000) 0 (by norm_num) le_rfl ds
      norm_num [cutoff] at hd he
      linarith
  · have hc1 := hp (615/1000) 1 h1
    have hc2 := hm (460/1000) 1 h2
    have hcr1 : (1:ℝ) ≤ tally 1 (615/1000) ds := by exact_mod_cast hc1
    have hcr2 : (1:ℝ) ≤ tally (-1) (460/1000) ds := by exact_mod_cast hc2
    cases p with
    | l1 =>
      have he := tally_abs_mass 1 (615/1000) (Or.inl rfl) ds
      rw [hs] at he
      norm_num [cutoff] at hd he
      linarith
    | sqL2 =>
      have he := tally_square_mass (615/1000) (460/1000) (by norm_num) (by norm_num) ds
      norm_num [cutoff] at hd he
      linarith

/-- Rank bound via four integer profiles, interlacing and Schur selection. -/
theorem close_rank (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (p : Metric)
    (hclose : dist n p xs < cutoff p) : rankOfSpectrum xs ≤ 4 := by
  have hsing (k : Nat) (hk : k=5 ∨ k=6) (f : Fin k → Fin (3*n)) :
      (PrincipalSchur.principal (adjMatrix A) f).det = 0 := by
    by_contra hd
    have hf := PrincipalSchur.injective_of_det_ne_zero (adjMatrix A) f hd
    let B := induced A f
    have hB : IsSimple B := induced_simple A hA f
    have hdB : (adjMatrix B).det ≠ 0 := hd
    let ys := spectrum B hB
    have hy := spectrum_spec B hB
    have hprof := RankProfile.nonsingular_profile hk B hB hdB
    have hrs : RootsOf (Direct.coeffs B) ys := by
      refine ⟨by rw [hy.1,Direct.coeffs_length],hy.2.1,?_⟩
      rw [Direct.polynomial_sound B hB]; exact hy.2.2
    have hob := RankProfile.profile_sound (Direct.coeffs B) ys hrs (by rw [hy.1]; omega) hprof
    have hi (s q : ℝ) := induced_tally_le A hA f hf xs ys hx hy s q
    have ho : RankProfile.obstruction xs := by
      rcases hob with h | h | h | ⟨h1,h2⟩
      · exact Or.inl (h.trans (hi 1 _))
      · exact Or.inr (Or.inl (h.trans (hi (-1) _)))
      · exact Or.inr (Or.inr (Or.inl (h.trans (hi 1 _))))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.trans (hi 1 _), h2.trans (hi (-1) _)⟩))
    exact obstruction_not_close n hn A hA xs hx p hclose ho
  exact PrincipalSchur.rank_small_of_singular_minors (by omega) A hA xs hx
    (hsing 5 (Or.inl rfl)) (hsing 6 (Or.inr rfl))

private theorem target_large (n : Nat) (hn : 3 ≤ n) :
    ∀ t ∈ targetSpectrum n, t=0 ∨ 3 ≤ |t| := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  intro t ht
  change t ∈ [2*(n : ℝ)] ++ (List.replicate (3*n-3) 0 ++ [-(n : ℝ),-(n : ℝ)]) at ht
  rcases List.mem_append.mp ht with h | h
  · have he : t=2*(n : ℝ) := by simpa using h
    rw [he]
    right
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(n : ℝ))]
    linarith
  · rcases List.mem_append.mp h with h | h
    · left
      exact List.eq_of_mem_replicate h
    · have he : t=-(n : ℝ) := by simpa using h
      rw [he]
      right
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
      exact hn'

private theorem diff_at_mem (xs ts : List ℝ) (j : Nat)
    (hx : j < xs.length) (ht : j < ts.length) : xs[j]! - ts[j]! ∈ diffs xs ts := by
  induction xs generalizing ts j with
  | nil => simp at hx
  | cons x xs ih =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      cases j with
      | zero => simp [diffs]
      | succ j =>
        have hm := ih ts j (by simpa using hx) (by simpa using ht)
        simp only [List.getElem!_cons_succ, diffs, List.zipWith_cons_cons, List.mem_cons] at *
        exact Or.inr hm

/-- Bring any selected nonzero deviation to the head and pad the other
 at most three entries by zero. This avoids a numerical Cauchy bound. -/
private theorem four_list_deviation (p : Metric) (zs : List ℝ) (a : ℝ)
    (hm : a ∈ zs) (hl : zs.length ≤ 4) (hs : zs.sum = 0)
    (hc : (zs.map (cost p)).sum < cutoff p) : |a| < 2/3 := by
  classical
  have hp : (a::zs.erase a).Perm zs := (List.perm_cons_erase hm).symm
  have hlen := hp.length_eq
  have hsum := hp.sum_eq
  have hcost := (hp.map (cost p)).sum_eq
  rw [hs] at hsum
  have hlt : ((a::zs.erase a).map (cost p)).sum < cutoff p := by rwa [hcost]
  generalize he : zs.erase a = ws at hlen hsum hlt
  have hw : ws.length ≤ 3 := by simp at hlen; omega
  -- Handle the four possible lengths explicitly, padding by zero.
  cases ws with
  | nil =>
    simp at hsum
    rw [hsum]; norm_num
  | cons b ws =>
    cases ws with
    | nil =>
      cases p with
      | l1 =>
        apply four_l1_deviation a b 0 0
        · simpa using hsum
        · simpa [cost, cutoff] using hlt
      | sqL2 =>
        apply four_l2_deviation a b 0 0
        · simpa using hsum
        · simpa [cost, cutoff] using hlt
    | cons c ws =>
      cases ws with
      | nil =>
        cases p with
        | l1 =>
          apply four_l1_deviation a b c 0
          · simpa [add_assoc] using hsum
          · simpa [cost, cutoff, add_assoc] using hlt
        | sqL2 =>
          apply four_l2_deviation a b c 0
          · simpa [add_assoc] using hsum
          · simpa [cost, cutoff, add_assoc] using hlt
      | cons d ws =>
        cases ws with
        | nil =>
          cases p with
          | l1 =>
            apply four_l1_deviation a b c d
            · simpa [add_assoc] using hsum
            · simpa [cost, cutoff, add_assoc] using hlt
          | sqL2 =>
            apply four_l2_deviation a b c d
            · simpa [add_assoc] using hsum
            · simpa [cost, cutoff, add_assoc] using hlt
        | cons e ws => simp at hw

/-- Trace zero and at most four nonzero deviations imply the uniform bound. -/
theorem close_deviations (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (p : Metric)
    (hr : rankOfSpectrum xs ≤ 4) (hc : dist n p xs < cutoff p) : Near n xs := by
  classical
  let ds := diffs xs (targetSpectrum n)
  let zs := nonzeros ds
  have hlen : zs.length ≤ 4 :=
    (diffs_rank p xs (targetSpectrum n) (target_large n hn) hc).trans hr
  have hsum : zs.sum = 0 := by
    change (nonzeros ds).sum = 0
    rw [nonzeros_sum]
    change (diffs xs (targetSpectrum n)).sum = 0
    rw [diffs_sum _ _ (hx.1.trans (target_len n hn).symm),
      spectrum_sum_zero A hA xs hx, target_sum, sub_zero]
  have hcost : (zs.map (cost p)).sum < cutoff p := by
    change ((nonzeros ds).map (cost p)).sum < cutoff p
    rw [nonzeros_cost]
    change ((diffs xs (targetSpectrum n)).map (cost p)).sum < cutoff p
    rw [diffs_cost]
    exact hc
  intro j hj
  let a := xs[j]! - (targetSpectrum n)[j]!
  by_cases ha : a=0
  · change |a| < 2/3
    rw [ha]; norm_num
  · have hm : a ∈ ds := diff_at_mem xs (targetSpectrum n) j
      (by rwa [hx.1]) (by rwa [target_len n hn])
    have hm' : a ∈ zs := by
      change a ∈ nonzeros ds
      simp [nonzeros, hm, ha]
    exact four_list_deviation p zs a hm' hlen hsum hcost

/-- Every element in the deviation list has a genuine aligned index. -/
private theorem diff_mem_at (xs ts : List ℝ) (d : ℝ) (hd : d ∈ diffs xs ts) :
    ∃ j : Nat, j < xs.length ∧ j < ts.length ∧ d = xs[j]! - ts[j]! := by
  induction xs generalizing ts with
  | nil => simp [diffs] at hd
  | cons x xs ih =>
    cases ts with
    | nil => simp [diffs] at hd
    | cons t ts =>
      change d ∈ (x-t)::diffs xs ts at hd
      rcases List.mem_cons.mp hd with he | ht
      · exact ⟨0,by simp,by simp,by simpa using he⟩
      · obtain ⟨j,hj,hk,he⟩ := ih ts ht
        exact ⟨j+1,by simpa using hj,by simpa using hk,by simpa [List.getElem!_cons_succ] using he⟩

private theorem tally_zero_of_small (s : ℝ) (hs : s=1 ∨ s= -1) (ds : List ℝ)
    (hd : ∀ d∈ds, |d| < 2/3) : tally s (2/3) ds = 0 := by
  induction ds with
  | nil => simp [tally]
  | cons x ds ih =>
    have hx := hd x (by simp)
    have hn : ¬ 2/3 < s*x := by
      rcases hs with rfl | rfl <;> linarith [le_abs_self x,neg_le_abs x]
    rw [RankProfile.tally_cons,if_neg hn,zero_add]
    exact ih (fun d hm => hd d (List.mem_cons_of_mem _ hm))

/-- A near spectrum has at most one large positive and two large negative
roots. In particular the bound applies to every induced restriction. -/
theorem near_tallies (n : Nat) (hn : 3 ≤ n) (xs : List ℝ)
    (hlen : xs.length = 3*n) (hnear : Near n xs) :
    tally 1 (2/3) xs ≤ 1 ∧ tally (-1) (2/3) xs ≤ 2 := by
  have hd : ∀ d ∈ diffs xs (targetSpectrum n), |d| < 2/3 := by
    intro d hm
    obtain ⟨j,hj,hk,he⟩ := diff_mem_at xs (targetSpectrum n) d hm
    rw [he]
    exact hnear j (by rwa [hlen] at hj)
  have hp := tally_diffs 1 (2/3) xs (targetSpectrum n) (hlen.trans (target_len n hn).symm)
  have hm := tally_diffs (-1) (2/3) xs (targetSpectrum n) (hlen.trans (target_len n hn).symm)
  obtain ⟨htp,htm⟩ := tally_target n hn
  rw [tally_zero_of_small 1 (Or.inl rfl) _ hd,htp,zero_add] at hp
  rw [tally_zero_of_small (-1) (Or.inr rfl) _ hd,htm,zero_add] at hm
  exact ⟨hp,hm⟩

theorem spectral_rank_tallies (xs : List ℝ) :
    rankOfSpectrum xs = tally 1 0 xs + tally (-1) 0 xs := by
  induction xs with
  | nil => simp [rankOfSpectrum,tally]
  | cons x xs ih =>
    rw [rank_cons,RankProfile.tally_cons,RankProfile.tally_cons,ih]
    rcases lt_trichotomy x 0 with h | h | h
    · have hn : 0 < (-1:ℝ)*x := by linarith
      rw [if_neg (ne_of_lt h), if_neg (show ¬ 0 < 1*x by linarith), if_pos hn]; omega
    · subst x; simp
    · have hn : ¬ 0 < (-1:ℝ)*x := by linarith
      rw [if_neg (ne_of_gt h), if_pos (show 0 < 1*x by linarith), if_neg hn]; omega

theorem induced_rank_le {N k : Nat} (A : Adj N) (hA : IsSimple A)
    (f : Fin k → Fin N) (hf : Function.Injective f) (xs ys : List ℝ)
    (hx : IsSpectrum A xs) (hy : IsSpectrum (induced A f) ys) :
    rankOfSpectrum ys ≤ rankOfSpectrum xs := by
  rw [spectral_rank_tallies,spectral_rank_tallies]
  exact add_le_add (induced_tally_le A hA f hf xs ys hx hy 1 0)
    (induced_tally_le A hA f hf xs ys hx hy (-1) 0)

private theorem root_eval_zero_of_mem (xs : List ℝ) (h : 0 ∈ xs) :
    (rootProduct xs).eval 0 = 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    have he : rootProduct (a::xs) = (Polynomial.X-Polynomial.C a)*rootProduct xs := by simp [rootProduct]
    rw [he,Polynomial.eval_mul]
    rcases List.mem_cons.mp h with hh | hh
    · rw [← hh]; simp
    · rw [ih hh,mul_zero]

/-- If a principal restriction is nonsingular, its entire order is bounded
by the spectral rank of the original graph. -/
theorem principal_order_le_rank {N k : Nat} (A : Adj N) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (f : Fin k → Fin N)
    (h : (PrincipalSchur.principal (adjMatrix A) f).det ≠ 0) : k ≤ rankOfSpectrum xs := by
  classical
  have hf := PrincipalSchur.injective_of_det_ne_zero (adjMatrix A) f h
  let B := induced A f
  have hB := induced_simple A hA f
  let ys := spectrum B hB
  have hy := spectrum_spec B hB
  have hz : 0 ∉ ys := by
    intro hm
    have he := root_eval_zero_of_mem ys hm
    rw [hy.2.2] at he
    have hb : (adjMatrix B).det = 0 := by
      simpa [Matrix.eval_charpoly,Matrix.det_neg] using he
    exact h hb
  have hr : rankOfSpectrum ys = k := by
    unfold rankOfSpectrum
    have hfilter : (ys.filter fun x => decide (x ≠ 0)) = ys := by
      apply List.filter_eq_self.mpr
      intro x hx
      have hn : x ≠ 0 := by intro he; subst x; exact hz hx
      simp [hn]
    rw [hfilter,hy.1]
  rw [← hr]
  exact induced_rank_le A hA f hf xs ys hx hy

theorem principal_singular_above_rank {N k : Nat} (A : Adj N) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (hr : rankOfSpectrum xs < k)
    (f : Fin k → Fin N) : (PrincipalSchur.principal (adjMatrix A) f).det = 0 := by
  by_contra h
  exact (not_le_of_gt hr) (principal_order_le_rank A hA xs hx f h)

/-- Transfer an exact positive or negative root-count certificate for a
specific forbidden template to an arbitrary induced subgraph. -/
theorem exclude_template {N k : Nat} (A : Adj N) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (B : Adj k) (hB : IsSimple B)
    (s q : ℝ) (l : Nat) (hfull : tally s q xs < l)
    (hsmall : l ≤ tally s q (spectrum B hB))
    (f : Fin k → Fin N) (hf : Function.Injective f) : induced A f ≠ B := by
  intro he
  have hy : IsSpectrum (induced A f) (spectrum B hB) := by
    rw [he]
    exact spectrum_spec B hB
  have hle := induced_tally_le A hA f hf xs (spectrum B hB) hx hy s q
  omega

private theorem positive_template_count {k : Nat} (B : Adj k) (hB : IsSimple B)
    (h : 2 ≤ Cert.countGT (Direct.coeffs B) 2 3) :
    2 ≤ tally 1 (2/3) (spectrum B hB) := by
  have hs := spectrum_spec B hB
  have hr : RootsOf (Direct.coeffs B) (spectrum B hB) := by
    refine ⟨by rw [hs.1,Direct.coeffs_length],hs.2.1,?_⟩
    rw [Direct.polynomial_sound B hB]; exact hs.2.2
  rw [countGT_sound _ _ _ _ hr (by decide)] at h
  simpa [tally] using h

/-- The three local paw extensions and the induced 2K2 are ruled out by
near_tallies alone. The certificates use actual adjacency matrices. -/
theorem exclude_positive_templates (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n))
    (hA : IsSimple A) (xs : List ℝ) (hx : IsSpectrum A xs) (hnear : Near n xs) :
    (∀ (f : Fin 4 → Fin (3*n)), Function.Injective f → induced A f ≠ PatternTable.twoK2) ∧
    (∀ (f : Fin 5 → Fin (3*n)), Function.Injective f → induced A f ≠ PatternTable.badSingle₁) ∧
    (∀ (f : Fin 5 → Fin (3*n)), Function.Injective f → induced A f ≠ PatternTable.badSingle₂) ∧
    (∀ (f : Fin 6 → Fin (3*n)), Function.Injective f → induced A f ≠ PatternTable.badDouble) := by
  have ht := (near_tallies n hn xs hx.1 hnear).1
  have hb : tally 1 (2/3) xs < 2 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · exact exclude_template A hA xs hx _ PatternTable.twoK2_simple 1 (2/3) 2 hb
      (positive_template_count _ _ (by rw [PatternTable.twoK2_count]))
  · exact exclude_template A hA xs hx _ PatternTable.bad_single_one_simple 1 (2/3) 2 hb
      (positive_template_count _ _ (by rw [PatternTable.forbidden_counts.1]))
  · exact exclude_template A hA xs hx _ PatternTable.bad_single_two_simple 1 (2/3) 2 hb
      (positive_template_count _ _ (by rw [PatternTable.forbidden_counts.2.1]))
  · exact exclude_template A hA xs hx _ PatternTable.bad_double_simple 1 (2/3) 2 hb
      (positive_template_count _ _ (by rw [PatternTable.forbidden_counts.2.2]))

/-- K4 has at least three roots strictly below -2/3. Count roots above the
slightly smaller negative threshold -3/4 to avoid any equality issue. -/
theorem exclude_K4 (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (hnear : Near n xs) :
    ∀ (f : Fin 4 → Fin (3*n)), Function.Injective f → induced A f ≠ PatternTable.k4 := by
  let ys := spectrum PatternTable.k4 PatternTable.k4_simple
  have hy : IsSpectrum PatternTable.k4 ys := spectrum_spec _ _
  have hr : RootsOf (Direct.coeffs PatternTable.k4) ys := by
    refine ⟨by rw [hy.1,Direct.coeffs_length],hy.2.1,?_⟩
    rw [Direct.polynomial_sound _ PatternTable.k4_simple]; exact hy.2.2
  have hc : Cert.countGT (Direct.coeffs PatternTable.k4) (-3) 4 = 1 := by native_decide
  rw [countGT_sound _ _ _ _ hr (by decide)] at hc
  have hc' : tally 1 (-3/4) ys = 1 := by simpa [tally] using hc
  have hc'' := RankProfile.cover_counts ys (-3/4) (2/3) (by norm_num)
  have hsmall : 3 ≤ tally (-1) (2/3) ys := by rw [hy.1,hc'] at hc''; omega
  have hfull : tally (-1) (2/3) xs < 3 := by
    have := (near_tallies n hn xs hx.1 hnear).2; omega
  exact exclude_template A hA xs hx _ PatternTable.k4_simple (-1) (2/3) 3 hfull hsmall

/-- Motzkin–Straus, exclusion of K4 and 2K2, and the triangle/paw Schur
complement analysis. The finite forbidden-pattern spectra are checked in
Cert.structure_exclusions. -/
theorem classify_close (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (hr : rankOfSpectrum xs ≤ 4)
    (hnear : Near n xs) :
    ∃ s : Shape, s.valid n ∧ Iso A (s.graph (3*n)) := by
  have hcounts := near_tallies n hn xs hx.1 hnear
  have hpositive := exclude_positive_templates n hn A hA xs hx hnear
  have hK4 := exclude_K4 n hn A hA xs hx hnear
  have h5 (f : Fin 5 → Fin (3*n)) : (PrincipalSchur.principal (adjMatrix A) f).det = 0 :=
    principal_singular_above_rank A hA xs hx (by omega) f
  have h6 (f : Fin 6 → Fin (3*n)) : (PrincipalSchur.principal (adjMatrix A) f).det = 0 :=
    principal_singular_above_rank A hA xs hx (by omega) f
  classical
  have hlmem : xs[0]! ∈ xs := by
    cases xs with
    | nil => have hh := hx.1; simp at hh; omega
    | cons a as => simp
  have hlarge : 2*(n:ℝ)-2/3 < xs[0]! := by
    have he := hnear 0 (by omega)
    have he' : |xs[0]! - 2*(n:ℝ)| < 2/3 := by simpa [targetSpectrum] using he
    linarith [(abs_lt.mp he').1]
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hlpos : (0 : ℝ) < xs[0]! := by linarith
  have hcl3 (s : Finset (Fin (3*n))) (hs : CliqueBound.Clique A s) : s.card≤3 := by
    apply Classification.clique_card A hA (k:=4) (by decide) _ s hs
    intro f hf
    exact hK4 f hf
  have hnoisol (i : Fin (3*n)) : ¬ ∀ j,A i j=false := by
    intro hi
    have he := CliqueBound.eigen_bound A hA xs hx xs[0]! hlmem hlpos 3 (by decide)
      hcl3 (3*n-1) (Classification.count_nonisolated_lt A i hi)
    have hm : ((3*n-1 : Nat):ℝ) = 3*(n:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1≤3*n)]; push_cast; ring
    rw [hm] at he
    norm_num at he hlarge
    linarith only [he,hlarge]
  have htri : ∃ f : Fin 3 → Fin (3*n), induced A f=Classification.tri := by
    by_cases ht : ∃ f : Fin 3 → Fin (3*n), induced A f=Classification.tri
    · exact ht
    exfalso
    have hcl2 (s : Finset (Fin (3*n))) (hs : CliqueBound.Clique A s) : s.card≤2 := by
      apply Classification.clique_card A hA (k:=3) (by decide) _ s hs
      intro f hf he
      exact ht ⟨f,he⟩
    have he := CliqueBound.eigen_bound A hA xs hx xs[0]! hlmem hlpos 2 (by decide)
      hcl2 (3*n) (Classification.count_nonisolated_le A)
    push_cast at he
    norm_num at he hlarge
    linarith only [he,hlarge,hnR]
  obtain ⟨f,hf⟩ := htri
  let v (x : Fin (3*n)) := Classification.neighborPattern A f x
  by_cases hcase : ∀ x, Direct.coefficient (Classification.one Classification.tri (v x)) 0=0
  · -- All one-vertex extensions of the triangle are singular.
    have hex (x : Fin (3*n)) : ∃ j : Fin 4, v x=PatternTable.triPat j :=
      (Classification.tri_single (v x)).mp (hcase x)
    choose g hg using hex
    have ha (x y : Fin (3*n)) : A x y=PatternTable.triEdge (g x) (g y) := by
      have h := Classification.coeff_zero_of_singular A hA
        (Classification.appendOne (Classification.appendOne f x) y)
        (h5 (Classification.appendOne (Classification.appendOne f x) y))
      have he : induced A (Classification.appendOne (Classification.appendOne f x) y) =
          Classification.two Classification.tri (v x) (v y) (A x y) :=
        (Classification.induced_two A hA f x y).trans
          (congrArg (fun B => Classification.two B (v x) (v y) (A x y)) hf)
      rw [he] at h
      rw [hg x,hg y] at h
      exact Classification.tri_pair (g x) (g y) (A x y) h
    have hnonzero (x : Fin (3*n)) : g x≠3 := by
      intro he
      apply hnoisol x
      intro y
      rw [ha,he,Classification.tri_isol]
    have hcover (x : Fin (3*n)) : g x=0 ∨ g x=1 ∨ g x=2 := by
      exact Classification.tri_nonzero_labels (g x) (hnonzero x)
    have hanch (j : Fin 3) : g (f j) = ⟨j.val,by omega⟩ := by
      apply PatternTable.tri_patterns_unique
      rw [← hg (f j),← Classification.tri_rows j]
      funext i
      change A (f i) (f j)=Classification.tri j i
      rw [hA.1]
      exact congrFun (congrFun hf j) i
    have hfull : ∀ j : Fin 4, (j=0 ∨ j=1 ∨ j=2) → ∃ x,g x=j := by
      intro j hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨f 0,hanch 0⟩
      · exact ⟨f 1,hanch 1⟩
      · exact ⟨f 2,hanch 2⟩
    exact Classification.build_tri n A g ha hcover hfull
  · -- An invertible one-vertex extension is a paw or K4.
    push_neg at hcase
    obtain ⟨x,hx0⟩ := hcase
    let f4 := Classification.appendOne f x
    have h4e : induced A f4=Classification.one Classification.tri (v x) := by
      change induced A (Classification.appendOne f x)=_
      rw [Classification.induced_one A hA,hf]
    obtain hbad | ⟨e,he⟩ := Classification.pivot (v x) hx0
    · have h := h4e.trans hbad
      exact False.elim (hK4 f4 (Classification.injective_of_rows A f4 _ h Classification.k4_inj) h)
    let p : Fin 4 → Fin (3*n) := f4 ∘ e
    have hp : induced A p=Classification.paw := by
      funext i j
      change induced A f4 (e i) (e j)=Classification.paw i j
      rw [h4e]
      exact he i j
    let w (z : Fin (3*n)) := Classification.neighborPattern A p z
    have hsingle (z : Fin (3*n)) : Direct.coefficient (Classification.one Classification.paw (w z)) 0=0 := by
      have h := Classification.coeff_zero_of_singular A hA (Classification.appendOne p z)
        (h5 (Classification.appendOne p z))
      have he : induced A (Classification.appendOne p z) =
          Classification.one Classification.paw (w z) :=
        (Classification.induced_one A hA p z).trans
          (congrArg (fun B => Classification.one B (w z)) hp)
      rw [← he]
      exact h
    have hex (z : Fin (3*n)) : ∃ j : Fin 9,w z=PatternTable.pawPat j :=
      (Classification.paw_single (w z)).mp (hsingle z)
    choose g hg using hex
    have h6not (z : Fin (3*n)) : g z≠6 := by
      intro hz
      have h : induced A (Classification.appendOne p z)=PatternTable.badSingle₁ := by
        rw [Classification.induced_one A hA,hp]
        change Classification.one Classification.paw (w z)=_
        rw [hg z,hz,Classification.bad1]
      exact hpositive.2.1 _ (Classification.injective_of_rows A _ _ h Classification.bad1_inj) h
    have h7not (z : Fin (3*n)) : g z≠7 := by
      intro hz
      have h : induced A (Classification.appendOne p z)=PatternTable.badSingle₂ := by
        rw [Classification.induced_one A hA,hp]
        change Classification.one Classification.paw (w z)=_
        rw [hg z,hz,Classification.bad2]
      exact hpositive.2.2.1 _ (Classification.injective_of_rows A _ _ h Classification.bad2_inj) h
    have hret (z : Fin (3*n)) : PatternTable.retained (g z)=true := by
      unfold PatternTable.retained
      apply decide_eq_true_eq.mpr
      have h6 := h6not z
      have h7 := h7not z
      have h6' : (g z).val≠6 := by intro h; exact h6 (Fin.ext h)
      have h7' : (g z).val≠7 := by intro h; exact h7 (Fin.ext h)
      omega
    have ha (z t : Fin (3*n)) : A z t=PatternTable.pawEdge (g z) (g t) := by
      let f6 : Fin 6 → Fin (3*n) := Classification.appendOne (k:=5)
        (Classification.appendOne (k:=4) p z) t
      have h := Classification.coeff_zero_of_singular (k:=6) A hA f6 (h6 f6)
      have he : induced A f6 =
          Classification.two Classification.paw (w z) (w t) (A z t) :=
        (Classification.induced_two (k:=4) A hA p z t).trans
          (congrArg (fun B => Classification.two B (w z) (w t) (A z t)) hp)
      rw [he] at h
      rw [hg z,hg t] at h
      exact Classification.paw_pair (g z) (g t) (A z t) (hret z) (hret t) h
    have h8not (z : Fin (3*n)) : g z≠8 := by
      intro hz
      apply hnoisol z
      intro t
      rw [ha,hz,Classification.paw_isol]
    have hsmall (z : Fin (3*n)) : g z=0 ∨ g z=1 ∨ g z=2 ∨ g z=3 ∨ g z=4 ∨ g z=5 := by
      exact Classification.paw_nonzero_labels (g z) (hret z) (h8not z)
    have hanch (j : Fin 4) : g (p j) = ⟨j.val,by omega⟩ := by
      apply PatternTable.paw_patterns_unique
      rw [← hg (p j),← Classification.paw_rows j]
      funext i
      change A (p i) (p j)=Classification.paw j i
      rw [hA.1]
      exact congrFun (congrFun hp j) i
    have hfull0 : ∀ j : Fin 9, (j=0 ∨ j=1 ∨ j=2 ∨ j=3) → ∃ z,g z=j := by
      intro j hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact ⟨p 0,hanch 0⟩
      · exact ⟨p 1,hanch 1⟩
      · exact ⟨p 2,hanch 2⟩
      · exact ⟨p 3,hanch 3⟩
    have hnotboth (z t : Fin (3*n)) (hz : g z=4) (ht : g t=5) : False := by
      have had : A z t=true := by rw [ha,hz,ht,Classification.leaf_edge]
      have he' : induced A (Classification.appendOne (Classification.appendOne p z) t)=PatternTable.badDouble := by
        rw [Classification.induced_two A hA,hp]
        change Classification.two Classification.paw (w z) (w t) (A z t)=_
        rw [hg z,hg t,hz,ht,had,Classification.badpair]
      exact hpositive.2.2.2 _ (Classification.injective_of_rows A _ _ he' Classification.badpair_inj) he'
    by_cases hhas4 : ∃ z,g z=4
    · obtain ⟨z,hz⟩ := hhas4
      have hno5 (t : Fin (3*n)) : g t≠5 := fun ht => hnotboth z t hz ht
      apply Classification.build_bull4 n A g ha
      · intro t
        rcases hsmall t with h | h | h | h | h | h <;> simp_all
      · intro j hj
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · exact hfull0 0 (by simp)
        · exact hfull0 1 (by simp)
        · exact hfull0 2 (by simp)
        · exact hfull0 3 (by simp)
        · exact ⟨z,hz⟩
    · by_cases hhas5 : ∃ z,g z=5
      · obtain ⟨z,hz⟩ := hhas5
        have hno4 (t : Fin (3*n)) : g t≠4 := fun ht => hhas4 ⟨t,ht⟩
        apply Classification.build_bull5 n A g ha
        · intro t
          rcases hsmall t with h | h | h | h | h | h <;> simp_all
        · intro j hj
          rcases hj with rfl | rfl | rfl | rfl | rfl
          · exact hfull0 0 (by simp)
          · exact hfull0 1 (by simp)
          · exact hfull0 2 (by simp)
          · exact hfull0 3 (by simp)
          · exact ⟨z,hz⟩
      · have hno4 (t : Fin (3*n)) : g t≠4 := fun ht => hhas4 ⟨t,ht⟩
        have hno5 (t : Fin (3*n)) : g t≠5 := fun ht => hhas5 ⟨t,ht⟩
        apply Classification.build_paw n A g ha
        · intro t
          rcases hsmall t with h | h | h | h | h | h <;> simp_all
        · exact hfull0

/-- For four deviations of sum zero, the edge-count linear term is > -2. -/
private theorem close_edge_linear (p : Metric) (x y z w : ℝ)
    (hs : x+y+z+w=0)
    (hc : ([x,y,z,w].map (cost p)).sum < cutoff p) : -2 < 2*x-z-w := by
  cases p with
  | l1 =>
    simp [cost,cutoff] at hc
    linarith [neg_le_abs x,le_abs_self y,le_abs_self z,le_abs_self w,abs_nonneg y]
  | sqL2 =>
    simp [cost,cutoff] at hc
    have hcs : (2*x-z-w)^2 ≤ 6*(x^2+y^2+z^2+w^2) := by
      nlinarith only [sq_nonneg (x+2*z),sq_nonneg (x+2*w),sq_nonneg (z-w),sq_nonneg y]
    by_contra h
    have hh := mul_nonneg (show 0≤ -(2*x-z-w)-2 by linarith) (show 0≤ -(2*x-z-w)+2 by linarith)
    nlinarith only [hh,hcs,hc]

/-- The second moment converts the linear estimate into the edge lower bound. -/
private theorem near_edge_lower (n : ℝ) (hn : 0< n) (p : Metric) (r s t u m : ℝ)
    (hs : r+s+t+u=0) (hm : r*s+r*t+r*u+s*t+s*u+t*u = -m)
    (hc : ([(r-2*n),s,t+n,u+n].map (cost p)).sum < cutoff p) : 3*n^2-2*n< m := by
  let x := r-2*n
  let y := s
  let z := t+n
  let w := u+n
  have hsum : x+y+z+w=0 := by dsimp [x,y,z,w]; linarith
  have hl := close_edge_linear p x y z w hsum hc
  have hsq : r^2+s^2+t^2+u^2=2*m := by nlinarith only [hm,congrArg (fun x:ℝ=>x^2) hs]
  have he : m=3*n^2+n*(2*x-z-w)+(x^2+y^2+z^2+w^2)/2 := by
    dsimp [x,y,z,w]; nlinarith only [hsq]
  have hl' : -2 < 2*x-z-w := hl
  have hlin := mul_lt_mul_of_pos_left hl' hn
  calc
    3*n^2-2*n < 3*n^2+n*(2*x-z-w) := by linarith only [hlin]
    _ ≤ m := by
      rw [he]
      exact le_add_of_nonneg_right (by positivity)

/-- A uniform elementary version of the three bipartition bounds.  Set e=0
for Paw; use both leaf sizes for Bull. -/
private theorem leaf_group_lower (n a b c d e : ℝ)
    (hn : 7≤ n) (ha : 0≤ a) (hb : 0≤ b) (hc : 0≤ c) (hd : 0≤ d) (he : 0≤ e)
    (hs : a+b+c+d+e=3*n)
    (hm : 3*n^2-2*n< a*b+a*c+b*c+a*d+b*e) : 2< a ∧ 2< b ∧ 2< c := by
  have hA : a*b+a*c+b*c+a*d+b*e ≤ 3*n^2-3/4*(a-n)^2 := by
    have hsq := sq_nonneg (b-(c+d+e))
    have hEq : 3*n^2-3/4*(a-n)^2 = a*(b+c+d+e)+(b+c+d+e)^2/4 := by
      rw [show n=(a+b+c+d+e)/3 by linarith]; ring
    nlinarith only [hEq,hsq,mul_nonneg ha he,mul_nonneg hb hd]
  have hB : a*b+a*c+b*c+a*d+b*e ≤ 3*n^2-3/4*(b-n)^2 := by
    have hsq := sq_nonneg (a-(c+d+e))
    have hEq : 3*n^2-3/4*(b-n)^2 = b*(a+c+d+e)+(a+c+d+e)^2/4 := by
      rw [show n=(a+b+c+d+e)/3 by linarith]; ring
    nlinarith only [hEq,hsq,mul_nonneg hb hd,mul_nonneg ha he]
  have hC : a*b+a*c+b*c+a*d+b*e ≤ 3*n^2-3/4*(c-n)^2 := by
    have hsq := sq_nonneg ((a+e)-(b+d))
    have hEq : 3*n^2-3/4*(c-n)^2 = c*(a+b+d+e)+(a+b+d+e)^2/4 := by
      rw [show n=(a+b+c+d+e)/3 by linarith]; ring
    nlinarith only [hEq,hsq,mul_nonneg hc hd,mul_nonneg hc he,mul_nonneg hd he]
  have hsmall (v : ℝ) (hv : (v-n)^2<8*n/3) : 2< v := by
    by_contra h
    have h1 := mul_nonneg (show 0≤2-v by linarith) (show 0≤2*n-v-2 by linarith)
    have h2 := mul_nonneg (show 0≤ n-7 by linarith) (show 0≤ n+7-4-8/3 by linarith)
    nlinarith only [h1,h2,hv]
  exact ⟨hsmall a (by linarith),hsmall b (by linarith),hsmall c (by linarith)⟩

/-- Both the multi-leaf Paw and Bull have a strictly positive polynomial at
2/3 when all triangle groups have size at least three. -/
private theorem leaf_poly_positive (a b c d e : ℝ)
    (ha : 3≤ a) (hb : 3≤ b) (hc : 3≤ c) (hd : 0≤ d) (he : 0≤ e) (hde : 2≤ d+e) :
    (2/3:ℝ)^4-(a*b+a*c+b*c+a*d+b*e)*(2/3)^2-2*a*b*c*(2/3)+a*b*(c*(d+e)+d*e)>0 := by
  have h1 := mul_nonneg (show 0≤ c-3 by linarith) (show 0≤ a*b by positivity)
  have h2 := mul_nonneg (show 0≤ b-3 by linarith) (show 0≤ a*c by positivity)
  have h3 := mul_nonneg (show 0≤ a-3 by linarith) (show 0≤ b*c by positivity)
  have hbc : 9≤ b*c := by nlinarith [mul_nonneg (show 0≤ b-3 by linarith) (show 0≤ c-3 by linarith)]
  have hac : 9≤ a*c := by nlinarith [mul_nonneg (show 0≤ a-3 by linarith) (show 0≤ c-3 by linarith)]
  have h4 := mul_nonneg (show 0≤ b*c-9 by linarith) (show 0≤ a*d by positivity)
  have h5 := mul_nonneg (show 0≤ a*c-9 by linarith) (show 0≤ b*e by positivity)
  have h6 := mul_nonneg (show 0≤ d+e-2 by linarith) (show 0≤ a*b*c by positivity)
  have h7 : 0≤ a*b*d*e := by positivity
  have h8 : 0< a*b*c := by positivity
  nlinarith only [h1,h2,h3,h4,h5,h6,h7,h8]

private theorem short_cost_three (n : Nat) (p : Metric) (r t u : ℝ) :
    shortDist n p [r,t,u] = ([(r-2*(n:ℝ)),t+n,u+n].map (cost p)).sum := by
  have h1 : |2*(n:ℝ)-r|=|r-2*(n:ℝ)| := abs_sub_comm _ _
  have h2 : |-(n:ℝ)-t|=|t+n| := by rw [show -(n:ℝ)-t=-(t+n) by ring,abs_neg]
  have h3 : |-(n:ℝ)-u|=|u+n| := by rw [show -(n:ℝ)-u=-(u+n) by ring,abs_neg]
  cases p with
  | l1 => simp [shortDist,shortTarget,Cert.target,distance,cost,h1,h2,h3,add_assoc]
  | sqL2 => norm_num [shortDist,shortTarget,Cert.target,distance,cost] <;> ring

private theorem short_cost_four (n : Nat) (p : Metric) (r v t u : ℝ) :
    shortDist n p [r,v,t,u] = ([(r-2*(n:ℝ)),v,t+n,u+n].map (cost p)).sum := by
  have h1 : |2*(n:ℝ)-r|=|r-2*(n:ℝ)| := abs_sub_comm _ _
  have h2 : |-(n:ℝ)-t|=|t+n| := by rw [show -(n:ℝ)-t=-(t+n) by ring,abs_neg]
  have h3 : |-(n:ℝ)-u|=|u+n| := by rw [show -(n:ℝ)-u=-(u+n) by ring,abs_neg]
  cases p with
  | l1 => simp [shortDist,shortTarget,Cert.target,distance,cost,h1,h2,h3,add_assoc]
  | sqL2 => norm_num [shortDist,shortTarget,Cert.target,distance,cost] <;> ring

/-- Direct quartic exclusion, without any appeal to principal-submatrix
interlacing. It works for Paw (e=0) and Bull simultaneously. -/
private theorem quartic_leaf_impossible (n : Nat) (hn : 7≤ n) (p : Metric)
    (a b c d e : Nat) (hsizes : a+b+c+d+e=3*n) (hde : 2≤ d+e)
    (rs : List ℝ) (hlen : rs.length=4)
    (hp : rootProduct rs = Polynomial.X^4-
      Polynomial.C ((a:ℝ)*b+a*c+b*c+a*d+b*e)*Polynomial.X^2-
      Polynomial.C (2*(a:ℝ)*b*c)*Polynomial.X+
      Polynomial.C ((a:ℝ)*b*((c:ℝ)*(d+e)+d*e)))
    (hclose : shortDist n p rs < cutoff p) : False := by
  rcases rs with _|⟨r,_|⟨v,_|⟨t,_|⟨u,_|⟨w,ws⟩⟩⟩⟩⟩ <;> simp at hlen <;> try omega
  let N : ℝ := n
  have hN : 7≤N := by dsimp [N]; exact_mod_cast hn
  obtain ⟨hs,hm,_⟩ := ShapeQuotient.quartic_data _ _ _ _ _ _ _ hp
  rw [short_cost_four] at hclose
  have hM := near_edge_lower N (by linarith) p r v t u _ hs hm hclose
  have hsumR : (a:ℝ)+b+c+d+e=3*N := by dsimp [N]; exact_mod_cast hsizes
  obtain ⟨ha,hb,hc⟩ := leaf_group_lower N a b c d e hN (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hsumR hM
  have ha' : 3≤(a:ℝ) := by exact_mod_cast (show 3≤ a by exact_mod_cast ha)
  have hb' : 3≤(b:ℝ) := by exact_mod_cast (show 3≤ b by exact_mod_cast hb)
  have hc' : 3≤(c:ℝ) := by exact_mod_cast (show 3≤ c by exact_mod_cast hc)
  have hsum : ([(r-2*N),v,t+N,u+N]:List ℝ).sum=0 := by simp; dsimp [N]; linarith
  have hdev (x : ℝ) (hx : x∈[(r-2*N),v,t+N,u+N]) : |x|<2/3 :=
    four_list_deviation p _ x hx (by simp) hsum hclose
  have hr := abs_lt.mp (hdev (r-2*N) (by simp))
  have hv := abs_lt.mp (hdev v (by simp))
  have ht := abs_lt.mp (hdev (t+N) (by simp))
  have hu := abs_lt.mp (hdev (u+N) (by simp))
  have hneg : (2/3-r)*(2/3-v)*(2/3-t)*(2/3-u)<0 := by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have heval := congrArg (Polynomial.eval (2/3:ℝ)) hp
  simp [rootProduct] at heval
  have hpos := leaf_poly_positive a b c d e ha' hb' hc' (by positivity) (by positivity) (by exact_mod_cast hde)
  nlinarith only [hneg,heval,hpos]

/-- For three real deviations summing to zero, L1 squared dominates twice
 the sum of squares.  The signs determine the two nonnegative products. -/
private theorem l1_l2_three (x y z : ℝ) (hs : x+y+z=0) :
    (|x|+|y|+|z|)^2 ≥ 2*(x^2+y^2+z^2) := by
  have hx : |x|≤|y|+|z| := by
    rw [show x=-(y+z) by linarith,abs_neg]; exact abs_add_le _ _
  have hy : |y|≤|x|+|z| := by
    rw [show y=-(x+z) by linarith,abs_neg]; exact abs_add_le _ _
  have hz : |z|≤|x|+|y| := by
    rw [show z=-(x+y) by linarith,abs_neg]; exact abs_add_le _ _
  nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg x),
    mul_le_mul_of_nonneg_left hy (abs_nonneg y),mul_le_mul_of_nonneg_left hz (abs_nonneg z),
    sq_abs x,sq_abs y,sq_abs z]

private theorem tri_near_impossible (n : Nat) (hn : 5≤ n) (p : Metric)
    (a b c : Nat) (ha : 0< a) (hb : 0< b) (hc : 0< c)
    (hab : a≤ b) (hbc : b≤ c) (hsize : a+b+c=3*n) (hne : (a,b,c)≠(n,n,n))
    (rs : List ℝ) (hroot : RootsOf (Cert.tri a b c) rs)
    (hclose : shortDist n p rs < cutoff p) (htight : p=.l1 → shortDist n p rs<17/15) : False := by
  have hlen : rs.length=3 := by have h := hroot.1; simp [Cert.tri] at h; omega
  rcases rs with _|⟨r,_|⟨t,_|⟨u,_|⟨v,vs⟩⟩⟩⟩ <;> simp at hlen <;> try omega
  let N : ℝ := n
  have hN : 5≤N := by dsimp [N]; exact_mod_cast hn
  have hp := hroot.2.2
  rw [ShapeQuotient.tri_poly] at hp
  obtain ⟨hs,hm,hprod⟩ := ShapeQuotient.cubic_data _ _ _ _ _ hp
  have hord := hroot.2.1
  simp [List.pairwise_cons] at hord
  obtain ⟨hrp,htp,hup⟩ := ShapeQuotient.cubic_signs r t u (by tauto) (by tauto) hs (by rw [hprod]; positivity)
  have hclose' := hclose
  rw [short_cost_three] at hclose'
  have hsum : ([(r-2*N),t+N,u+N]:List ℝ).sum=0 := by simp; dsimp [N]; linarith
  have hdev (x : ℝ) (hx : x∈[(r-2*N),t+N,u+N]) : |x|<2/3 :=
    four_list_deviation p _ x hx (by simp) hsum hclose'
  have hr := abs_lt.mp (hdev (r-2*N) (by simp))
  have ht := abs_lt.mp (hdev (t+N) (by simp))
  have hu := abs_lt.mp (hdev (u+N) (by simp))
  -- The middle part b lies between the magnitudes of the two negative roots.
  have he := congrArg (Polynomial.eval (-(b:ℝ))) hp
  simp [rootProduct] at he
  have hpoly : 0≤(-(b:ℝ)-r)*(-(b:ℝ)-t)*(-(b:ℝ)-u) := by
    have habR : (a:ℝ)≤ b := by exact_mod_cast hab
    have hbcR : (b:ℝ)≤ c := by exact_mod_cast hbc
    have hfac := mul_nonneg (show 0≤(b:ℝ) by positivity) (mul_nonneg (sub_nonneg.mpr habR) (sub_nonneg.mpr hbcR))
    nlinarith only [he,hfac]
  have hut : u ≤ t := by tauto
  have hbr : -(b:ℝ)-r < 0 := by linarith [show (0:ℝ) ≤ (b:ℝ) by positivity]
  have hbu : u ≤ -(b:ℝ) := by
    by_contra! h
    have ht' : -(b:ℝ)-t < 0 := by linarith
    have hu' : -(b:ℝ)-u < 0 := by linarith
    exact (not_lt_of_ge hpoly) (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hbr ht') hu')
  have hbt : -(b:ℝ) ≤ t := by
    by_contra! h
    have ht' : 0 < -(b:ℝ)-t := by linarith
    have hu' : 0 < -(b:ℝ)-u := by linarith
    exact (not_lt_of_ge hpoly) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hbr ht') hu')
  have hbN : b=n := by
    have hlow : (n:ℝ)-2/3< b := by dsimp [N] at *; linarith
    have hhigh : (b:ℝ)<(n:ℝ)+2/3 := by dsimp [N] at *; linarith
    have hlow' : (3:ℝ)*(n:ℝ)-2<3*(b:ℝ) := by linarith
    have hhigh' : (3:ℝ)*(b:ℝ)<3*(n:ℝ)+2 := by linarith
    have hlowI : (3:ℤ)*(n:ℤ)-2<3*(b:ℤ) := by exact_mod_cast hlow'
    have hhighI : (3:ℤ)*(b:ℤ)<3*(n:ℤ)+2 := by exact_mod_cast hhigh'
    omega
  subst b
  let k : ℝ := N-a
  let x : ℝ := 2*N-r
  have haN : a≤ n := hab
  have hneq : a < n := by
    by_contra hh
    have ha' : a = n := by omega
    have hc' : c = n := by omega
    exact hne (by rw [ha',hc'])
  have hk : 1 ≤ k := by
    have h : (a:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show a+1 ≤ n by omega)
    dsimp [k,N]
    linarith only [h]
  have hxabs : -2/3< x ∧ x<2/3 := by dsimp [x]; constructor <;> linarith
  have hcR : (c:ℝ) = N+k := by
    have h : (a:ℝ)+(n:ℝ)+c = 3*N := by
      dsimp [N]
      exact_mod_cast hsize
    dsimp [k,N]
    dsimp [N] at h
    linarith only [h]
  have haR : (a:ℝ)=N-k := by dsimp [k]; ring
  have hre : r=2*N-x := by dsimp [x]; ring
  have hrootr : 0=r^3-((a:ℝ)*n+a*c+(n:ℝ)*c)*r-2*(a:ℝ)*n*c := by
    have hh := congrArg (Polynomial.eval r) hp
    simpa [rootProduct] using hh
  rw [haR,hcR,hre] at hrootr
  change 0=(2*N-x)^3-((N-k)*N+(N-k)*(N+k)+N*(N+k))*(2*N-x)-2*(N-k)*N*(N+k) at hrootr
  have hrel : x*(3*N-x)^2=k^2*(4*N-x) := by nlinarith only [hrootr]
  have hx0 : 0≤ x := by
    by_contra! hx
    have hden' : 3*N-x ≠ 0 := by linarith only [hN,hx]
    have hneg := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hden')
    have hpos := mul_nonneg (sq_nonneg k) (show 0≤4*N-x by linarith)
    nlinarith only [hneg,hpos,hrel]
  let D := (r-2*N)^2+(t+N)^2+(u+N)^2
  have hm2 : r^2+t^2+u^2=2*((a:ℝ)*n+a*c+(n:ℝ)*c) := by
    nlinarith only [hm,congrArg (fun z:ℝ=>z^2) hs]
  rw [haR,hcR] at hm2
  have hsN : N*(r+t+u)=0 := by rw [hs,mul_zero]
  have hrN : N*r=N*(2*N-x) := congrArg (fun z:ℝ=>N*z) hre
  have hD : D=6*N*x-2*k^2 := by
    dsimp only [D]
    change r^2+t^2+u^2=2*((N-k)*N+(N-k)*(N+k)+N*(N+k)) at hm2
    nlinarith only [hm2,hrN,hsN]
  have hgap := tripartite_ratio N x (by linarith) hx0 hxabs.2.le
  have hden : 0<(3*N-x)^2 := sq_pos_of_ne_zero (by linarith)
  have hratio := (le_div_iff₀ hden).mp hgap
  have hkey : D*(4*N-x)=2*x*(3*N^2+3*N*x-x^2) := by
    rw [hD]; nlinarith only [hrel]
  have hmul := mul_le_mul_of_nonneg_left hratio hx0
  have hrel2 : (2/3:ℝ)*k^2*(4*N-x) ≤ D*(4*N-x) := by
    calc
      _ = (2/3:ℝ)*(k^2*(4*N-x)) := by ring
      _ = x*((2/3:ℝ)*(3*N-x)^2) := by rw [← hrel]; ring
      _ ≤ x*(2*(3*N^2+3*N*x-x^2)) := hmul
      _ = D*(4*N-x) := by rw [hkey]; ring
  have hDlow : (2/3:ℝ)*k^2≤D := le_of_mul_le_mul_right hrel2 (by linarith)
  have hDmin : (2/3:ℝ) ≤ D := by
    have h1 : (0:ℝ) ≤ k-1 := by linarith only [hk]
    have h2 : (0:ℝ) ≤ k+1 := by linarith only [hk]
    have hsq : (1:ℝ) ≤ k^2 := by nlinarith only [mul_nonneg h1 h2]
    have hh := mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [mul_one] at hh
    exact hh.trans hDlow
  cases p with
  | sqL2 =>
    have hDbad : D < (7/12:ℝ) := by simpa [cost,cutoff,D,N,add_assoc] using hclose'
    exact (not_lt_of_ge hDmin) (hDbad.trans (by norm_num))
  | l1 =>
    have hT := htight rfl
    rw [short_cost_three] at hT
    simp [cost] at hT
    have hh := l1_l2_three (r-2*N) (t+N) (u+N) (by linarith)
    have hS : 0≤|r-2*N|+|t+N|+|u+N| := by positivity
    have hUpper : (|r-2*N|+|t+N|+|u+N|)^2 < (17/15:ℝ)^2 := by
      have hh' : |r-2*N|+|t+N|+|u+N|<17/15 := by simpa [N,add_assoc] using hT
      nlinarith only [mul_pos (show 0<17/15-(|r-2*N|+|t+N|+|u+N|) by linarith) (show 0<17/15+(|r-2*N|+|t+N|+|u+N|) by linarith)]
    change (|r-2*N|+|t+N|+|u+N|)^2≥2*D at hh
    have hh1 := mul_le_mul_of_nonneg_left hDmin (show (0:ℝ) ≤ 2 by norm_num)
    have hh2 : (17/15:ℝ)^2 < 2*(2/3:ℝ) := by norm_num
    exact (not_lt_of_ge (hh1.trans hh)) (hUpper.trans hh2)

/-- Exclude unbalanced tripartite graphs for n>=5; exclude Bull and d>=2
Paw for n>=7 using the edge count, group-size bounds, and interlacing. -/
theorem reduce_shape (n : Nat) (hn : 3 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs hs : List ℝ) (hx : IsSpectrum A xs) (hh : IsSpectrum (H n) hs)
    (p : Metric) (hbetter : dist n p xs ≤ dist n p hs)
    (hnear : Near n xs) (hnotK : ¬ Iso A (balanced n)) (hnotH : ¬ Iso A (H n))
    (s : Shape) (hv : s.valid n) (hi : Iso A (s.graph (3*n))) : s.reduced n := by
  have hclose : dist n p xs < cutoff p := lt_of_le_of_lt hbetter (H_cutoff n hn hs hh p)
  obtain ⟨rs,hroot,_,_,hDist⟩ := shape_spectral_model n s hv A xs hx hi
  have hc : shortDist n p rs < cutoff p := by rwa [← hDist p]
  cases s with
  | tri a b c =>
    rcases hv with ⟨ha,hb,hc0,hsum,hab,hbc⟩
    have hne : (a,b,c) ≠ (n,n,n) := by
      intro he
      have ha' : a=n := congrArg Prod.fst he
      have hb' : b=n := congrArg (fun z : Nat×Nat×Nat => z.2.1) he
      have hc' : c=n := congrArg (fun z : Nat×Nat×Nat => z.2.2) he
      subst a; subst b; subst c
      exact hnotK hi
    refine ⟨?_,hne⟩
    by_contra hn'
    have hn5 : 5≤ n := by omega
    have htight : p=.l1 → shortDist n p rs<17/15 := by
      intro hp; subst p
      rw [← hDist .l1]
      exact lt_of_le_of_lt hbetter (H_tight_l1 n hn5 hs hh)
    exact tri_near_impossible n hn5 p a b c ha hb hc0 hab hbc hsum hne rs hroot hc htight
  | paw a b c d =>
    rcases hv with ⟨ha,hb,hc0,hd,hsum,hbc⟩
    have hne : (a,b,c,d) ≠ (n-1,n,n,1) := by
      intro he
      have ha' : a=n-1 := congrArg Prod.fst he
      have hb' : b=n := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.1) he
      have hc' : c=n := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.2.1) he
      have hd' : d=1 := congrArg (fun z : Nat×Nat×Nat×Nat => z.2.2.2) he
      subst a; subst b; subst c; subst d
      exact hnotH hi
    refine ⟨?_,hne⟩
    by_cases hsmall : n<7
    · exact Or.inl hsmall
    · right
      by_contra hd1
      have hlen : rs.length=4 := by have h := hroot.1; simp [Shape.poly,Cert.paw] at h; omega
      have hpol := hroot.2.2
      change rootProduct rs=intPoly (Cert.paw a b c d) at hpol
      rw [ShapeQuotient.paw_poly] at hpol
      have hpol' : rootProduct rs = Polynomial.X^4-
        Polynomial.C ((a:ℝ)*b+a*c+b*c+a*d+b*(0:Nat))*Polynomial.X^2-
        Polynomial.C (2*(a:ℝ)*b*c)*Polynomial.X+
        Polynomial.C ((a:ℝ)*b*((c:ℝ)*(d+(0:Nat))+d*(0:Nat))) := by
        simpa [mul_assoc] using hpol
      exact quartic_leaf_impossible n (by omega) p a b c d 0 (by omega) (by omega) rs hlen hpol' hc
  | bull a b c d e =>
    rcases hv with ⟨ha,hb,hc0,hd,he,hsum,_⟩
    change n<7
    by_contra hn'
    have hlen : rs.length=4 := by have h := hroot.1; simp [Shape.poly,Cert.bull] at h; omega
    have hpol := hroot.2.2
    change rootProduct rs=intPoly (Cert.bull a b c d e) at hpol
    rw [ShapeQuotient.bull_poly] at hpol
    have hpol' : rootProduct rs = Polynomial.X^4-
        Polynomial.C ((a:ℝ)*b+a*c+b*c+a*d+b*e)*Polynomial.X^2-
        Polynomial.C (2*(a:ℝ)*b*c)*Polynomial.X+
        Polynomial.C ((a:ℝ)*b*((c:ℝ)*(d+e)+d*e)) := by
      rw [hpol]; congr 2 <;> ring
    exact quartic_leaf_impossible n (by omega) p a b c d e hsum (by omega) rs hlen hpol' hc

/-- Exhaustive list membership, independent of the spectral argument. -/
theorem finiteCandidates_complete (n : Nat) (s : Shape) (hv : s.valid n)
    (hr : s.reduced n) : s.poly ∈ Cert.finiteCandidates n := by
  cases s with
  | tri a b c =>
    rcases hv with ⟨ha,hb,hc,hs,hab,hbc⟩
    rcases hr with ⟨hn,hne⟩
    have hm : [a,b,c] ∈ Cert.comps (3*n) 3 := by
      have h := Cert.comps_complete [a,b,c] (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h <;> subst x <;> assumption)
      have hsum : [a,b,c].sum = 3*n := by simp <;> omega
      rw [hsum] at h
      simpa using h
    have ht : Cert.tri a b c ∈ Cert.finiteTris n := by
      unfold Cert.finiteTris
      rw [if_pos hn]
      apply List.mem_filterMap.mpr
      exact ⟨[a,b,c],hm,by simp [hab,hbc,hne]⟩
    simp only [Shape.poly, Cert.finiteCandidates, List.mem_append]
    tauto
  | paw a b c d =>
    rcases hv with ⟨ha,hb,hc,hd,hs,hbc⟩
    rcases hr with ⟨hcut,hne⟩
    have hp : Cert.paw a b c d ∈ Cert.finitePaws n := by
      unfold Cert.finitePaws
      by_cases hn : n ≥ 7
      · rw [if_pos hn]
        have hd1 : d=1 := by omega
        subst d
        have hs' : a+b+c=3*n-1 := by omega
        have hne' : (a,b,c) ≠ (n-1,n,n) := by
          intro he
          apply hne
          exact congrArg (fun z : Nat × Nat × Nat => (z.1,z.2.1,z.2.2,(1:Nat))) he
        have hm : [a,b,c] ∈ Cert.comps (3*n-1) 3 := by
          have h := Cert.comps_complete [a,b,c] (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h | h <;> subst x <;> assumption)
          have hsum : [a,b,c].sum = 3*n-1 := by simp <;> omega
          rw [hsum] at h
          simpa using h
        apply List.mem_filterMap.mpr
        exact ⟨[a,b,c],hm,by simp [hbc,hne']⟩
      · rw [if_neg hn]
        have hm : [a,b,c,d] ∈ Cert.comps (3*n) 4 := by
          have h := Cert.comps_complete [a,b,c,d] (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h | h | h <;> subst x <;> assumption)
          have hsum : [a,b,c,d].sum = 3*n := by simp <;> omega
          rw [hsum] at h
          simpa using h
        apply List.mem_filterMap.mpr
        exact ⟨[a,b,c,d],hm,by simp [hbc,hne]⟩
    simp only [Shape.poly, Cert.finiteCandidates, List.mem_append]
    tauto
  | bull a b c d e =>
    rcases hv with ⟨ha,hb,hc,hd,he,hs,hsym⟩
    have hb' : Cert.bull a b c d e ∈ Cert.finiteBulls n := by
      unfold Cert.finiteBulls
      change n < 7 at hr
      rw [if_pos hr]
      have hm : [a,b,c,d,e] ∈ Cert.comps (3*n) 5 := by
        have h := Cert.comps_complete [a,b,c,d,e] (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h | h | h <;> subst x <;> assumption)
        have hsum : [a,b,c,d,e].sum = 3*n := by simp <;> omega
        rw [hsum] at h
        simpa using h
      apply List.mem_filterMap.mpr
      exact ⟨[a,b,c,d,e],hm,by simp [hsym]⟩
    simp only [Shape.poly, Cert.finiteCandidates, List.mem_append]
    tauto

/-- The offset witness is converted into an absolute deviation by the
ordered-root counting lemma. No assertion about float approximations is used. -/
private theorem witness_deviation (N a b c : Int) (rs : List ℝ)
    (hroot : RootsOf (Cert.paw (N+a) (N+b) (N+c) 1) rs)
    (j : Nat) (hj : j < rs.length) (m d : Int) (hd : 0 < d)
    (hw : Cert.RootWitness N a b c j m d) :
    (m : ℝ)/(d : ℝ) ≤ |rs[j]! - (Cert.uTarget N j : ℝ)| := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold Cert.RootWitness at hw
  rcases hw with hl | hu
  · rw [countGT_sound _ rs _ _ hroot hd] at hl
    have hf := filter_gt_index rs hroot.2.1
      (((d*Cert.uTarget N j-m : Int) : ℝ)/(d : ℝ)) j hj
    have hnot : ¬ ((d*Cert.uTarget N j-m : Int) : ℝ)/(d : ℝ) < rs[j]! := by
      intro hh
      have hcount := hf.mpr hh
      omega
    have hq := le_of_not_gt hnot
    have he : ((d*Cert.uTarget N j-m : Int) : ℝ)/(d : ℝ) =
        (Cert.uTarget N j : ℝ) - (m : ℝ)/(d : ℝ) := by
      push_cast
      field_simp [hdR.ne'] <;> ring
    rw [he] at hq
    linarith [neg_le_abs (rs[j]! - (Cert.uTarget N j : ℝ))]
  · rw [countGT_sound _ rs _ _ hroot hd] at hu
    have hf := filter_gt_index rs hroot.2.1
      (((d*Cert.uTarget N j+m : Int) : ℝ)/(d : ℝ)) j hj
    have hq := hf.mp hu
    have he : ((d*Cert.uTarget N j+m : Int) : ℝ)/(d : ℝ) =
        (Cert.uTarget N j : ℝ) + (m : ℝ)/(d : ℝ) := by
      push_cast
      field_simp [hdR.ne'] <;> ring
    rw [he] at hq
    linarith [le_abs_self (rs[j]! - (Cert.uTarget N j : ℝ))]

/-- The two highest nonleading coefficients of a quartic product. -/
private theorem quartic_expansion (r s t u : ℝ) :
    rootProduct [r,s,t,u] =
      Polynomial.X^4 + Polynomial.C (-(r+s+t+u))*Polynomial.X^3 +
      Polynomial.C (r*s+r*t+r*u+s*t+s*u+t*u)*Polynomial.X^2 +
      Polynomial.C (-(r*s*t+r*s*u+r*t*u+s*t*u))*Polynomial.X +
      Polynomial.C (r*s*t*u) := by
  simp only [rootProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_add, map_mul, map_neg]
  ring

private theorem paw_polynomial (a b c : Int) :
    intPoly (Cert.paw a b c 1) = Polynomial.X^4 -
      Polynomial.C ((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*Polynomial.X^2 -
      Polynomial.C (2*(a : ℝ)*b*c)*Polynomial.X +
      Polynomial.C ((a : ℝ)*b*c) := by
  simp only [Cert.paw, Direct.intPoly_cons', List.length_cons, List.length_nil]
  norm_num [intPoly]
  push_cast
  ring

private theorem paw_roots_sum (a b c : Int) (r s t u : ℝ)
    (h : RootsOf (Cert.paw a b c 1) [r,s,t,u]) : r+s+t+u = 0 := by
  have hp := h.2.2
  rw [paw_polynomial] at hp
  exact (ShapeQuotient.quartic_data _ _ _ _ _ _ _ hp).1

/-- Four roots of the Paw quotient determine the second spectral moment. -/
private theorem paw_roots_moment (a b c : Int) (r s t u : ℝ)
    (h : RootsOf (Cert.paw a b c 1) [r,s,t,u]) :
    r^2+s^2+t^2+u^2 = 2*((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a) := by
  have hp := h.2.2
  rw [paw_polynomial] at hp
  obtain ⟨hs,hm,_⟩ := ShapeQuotient.quartic_data _ _ _ _ _ _ _ hp
  have hs2 : (r+s+t+u)^2 = 0 := by rw [hs]; norm_num
  nlinarith only [hm,hs2]

private theorem paw_eval (a b c : Int) (x : ℝ) :
    (intPoly (Cert.paw a b c 1)).eval x =
      x^4-((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*x^2-
        2*(a : ℝ)*b*c*x+(a : ℝ)*b*c := by
  norm_num [intPoly,Cert.paw,List.zipIdx] <;> push_cast <;> ring

private theorem sqrt_amgm (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    2*Real.sqrt (v*w) ≤ v+w := by
  have hp := mul_nonneg hv hw
  have hs := Real.sq_sqrt hp
  have hz := Real.sqrt_nonneg (v*w)
  by_contra h
  have hpos : 0 < (2*Real.sqrt (v*w)-(v+w))*(2*Real.sqrt (v*w)+(v+w)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hpos,hs,sq_nonneg (v-w)]

/-- If the Paw polynomial is nonpositive at -sqrt(vw), no four real roots
all above -n-2/3 can have vw >= (n+2/3)^2. -/
private theorem pair_product_from_eval (n v w r s t u : ℝ)
    (hn : 0 ≤ n) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : -n-2/3 < r) (hs : -n-2/3 < s)
    (ht : -n-2/3 < t) (hu : -n-2/3 < u)
    (he : (rootProduct [r,s,t,u]).eval (-Real.sqrt (v*w)) ≤ 0) :
    v*w < (n+2/3)^2 := by
  have hsqrt := Real.sq_sqrt (mul_nonneg hv hw)
  have hz := Real.sqrt_nonneg (v*w)
  by_contra h
  have hge : n+2/3 ≤ Real.sqrt (v*w) := by
    by_contra hh
    have hp : 0 < (n+2/3-Real.sqrt (v*w))*(n+2/3+Real.sqrt (v*w)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hp,hsqrt,le_of_not_gt h]
  have h1 : -Real.sqrt (v*w)-r < 0 := by linarith
  have h2 : -Real.sqrt (v*w)-s < 0 := by linarith
  have h3 : -Real.sqrt (v*w)-t < 0 := by linarith
  have h4 : -Real.sqrt (v*w)-u < 0 := by linarith
  have hpos := mul_pos (mul_pos_of_neg_of_neg h1 h2) (mul_pos_of_neg_of_neg h3 h4)
  simp [rootProduct] at he
  nlinarith only [he,hpos]

/-- On the two largest triangle groups, the square of their geometric mean
is bounded by the square of the allowed negative-root threshold. -/
private theorem paw_top_pair (a b c : Int) (n r s t u : ℝ)
    (ha : 0 ≤ (a : ℝ)) (hb : 0 ≤ (b : ℝ)) (hc : 0 ≤ (c : ℝ))
    (hn : 0 ≤ n) (hr : -n-2/3 < r) (hs : -n-2/3 < s)
    (ht : -n-2/3 < t) (hu : -n-2/3 < u)
    (h : RootsOf (Cert.paw a b c 1) [r,s,t,u]) :
    (b ≤ a → (a : ℝ)*c < (n+2/3)^2) ∧
    (a ≤ b → (b : ℝ)*c < (n+2/3)^2) := by
  constructor
  · intro hba
    have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    apply pair_product_from_eval n (a : ℝ) (c : ℝ) r s t u hn ha hc hr hs ht hu
    rw [h.2.2,paw_eval]
    let z := Real.sqrt ((a : ℝ)*c)
    have hz : z^2 = (a : ℝ)*c := Real.sq_sqrt (mul_nonneg ha hc)
    have ham : 0 ≤ (a : ℝ)+c-2*z := sub_nonneg.mpr (sqrt_amgm a c ha hc)
    change (-z)^4-((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*(-z)^2-
      2*(a : ℝ)*b*c*(-z)+(a : ℝ)*b*c ≤ 0
    have he : (-z)^4-((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*(-z)^2-
        2*(a : ℝ)*b*c*(-z)+(a : ℝ)*b*c =
      -((a : ℝ)*b*c)*((a : ℝ)+c-2*z)+(a : ℝ)*c*((b : ℝ)-a) := by
      rw [show (-z)^4=(z^2)^2 by ring,show (-z)^2=z^2 by ring,hz]
      ring
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ham)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) (sub_nonpos.mpr hbaR))
  · intro hab
    apply pair_product_from_eval n (b : ℝ) (c : ℝ) r s t u hn hb hc hr hs ht hu
    rw [h.2.2,paw_eval]
    let z := Real.sqrt ((b : ℝ)*c)
    have hz : z^2 = (b : ℝ)*c := Real.sq_sqrt (mul_nonneg hb hc)
    have ham : 0 ≤ (b : ℝ)+c-2*z := sub_nonneg.mpr (sqrt_amgm b c hb hc)
    change (-z)^4-((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*(-z)^2-
      2*(a : ℝ)*b*c*(-z)+(a : ℝ)*b*c ≤ 0
    have he : (-z)^4-((a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a)*(-z)^2-
        2*(a : ℝ)*b*c*(-z)+(a : ℝ)*b*c =
      -((a : ℝ)*b*c)*((b : ℝ)+c-2*z) := by
      rw [show (-z)^4=(z^2)^2 by ring,show (-z)^2=z^2 by ring,hz]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ham

/-- Pure arithmetic: a near-maximal number of edges bounds every group size.
The weaker margin 8n/3 is already sufficient for n >= 30. -/
private theorem paw_group_square (N a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c+1=3*N)
    (hm : 3*N^2-8*N/3 < a*b+a*c+b*c+a) :
    (a-N)^2 < 32*N/9 ∧ (b-N)^2 < 32*N/9 ∧ (c-N)^2 < 32*N/9 := by
  have heA : 3*N^2-3/4*(a-N)^2 = a*(b+c+1)+(b+c+1)^2/4 := by
    rw [show N=(a+b+c+1)/3 by linarith]; ring
  have heB : 3*N^2-3/4*(b-N)^2 = b*(a+c+1)+(a+c+1)^2/4 := by
    rw [show N=(a+b+c+1)/3 by linarith]; ring
  have heC : 3*N^2-3/4*(c-N)^2 = c*(a+b+1)+(a+b+1)^2/4 := by
    rw [show N=(a+b+c+1)/3 by linarith]; ring
  constructor
  · nlinarith only [hm,heA,sq_nonneg (b-c),hb,hc]
  constructor
  · nlinarith only [hm,heB,sq_nonneg (a-c-1),hb]
  · nlinarith only [hm,heC,sq_nonneg (a-b-1),hc]

private theorem top_group_bound (n u v w : Nat) (hn : 30 ≤ n)
    (huv : u ≤ v) (hvw : v ≤ w) (hs : u+v+w+1=3*n)
    (hSq : ((w : ℝ)-(n : ℝ))^2 < 32*(n : ℝ)/9)
    (hProd : (v : ℝ)*w < ((n : ℝ)+2/3)^2) : w ≤ n+4 := by
  by_contra h
  have hkN : n+5 ≤ w := by omega
  let N : ℝ := n
  let k : ℝ := (w : ℝ)-N
  have hN : 30 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hk : 5 ≤ k := by
    have hkR : (n : ℝ)+5 ≤ (w : ℝ) := by exact_mod_cast hkN
    dsimp [k,N]
    linarith
  have hk2 : k ≤ N/2 := by
    by_contra! hbad
    have hpos : 0 < (k-N/2)*(k+N/2) := mul_pos (by linarith) (by linarith)
    have hpos' := mul_nonneg (show 0 ≤ N-30 by linarith) (show 0 ≤ N by linarith)
    change k^2 < 32*N/9 at hSq
    nlinarith only [hpos,hpos',hSq,hN]
  have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  have hsR : (u : ℝ)+(v : ℝ)+(w : ℝ)+1=3*N := by dsimp [N]; exact_mod_cast hs
  have hw : (w : ℝ) = N+k := by dsimp [k]; ring
  have hv : N-(k+1)/2 ≤ (v : ℝ) := by linarith
  have hprod := mul_le_mul_of_nonneg_right hv (show 0 ≤ (w : ℝ) by positivity)
  rw [hw] at hprod hProd
  have hgap := offset_product_gap N k hN hk hk2
  nlinarith only [hprod,hProd,hgap]

/-- Bound all three offsets via the quartic moment and two largest groups. -/
theorem bound_offsets (n : Nat) (hn : 30 ≤ n) (A : Adj (3*n)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) (p : Metric)
    (hc : dist n p xs < cutoff p) (hnear : Near n xs)
    (s : Shape) (hv : s.valid n) (hr : s.reduced n)
    (hi : Iso A (s.graph (3*n))) : s.boundedOffsets n := by
  cases s with
  | tri a b c => simp [Shape.reduced] at hr <;> omega
  | bull a b c d e => simp [Shape.reduced] at hr <;> omega
  | paw a b c d =>
    rcases hv with ⟨ha,hb,hc0,hd,hs,hbc⟩
    have hd1 : d=1 := by have h := hr.1; omega
    subst d
    have hv' : (Shape.paw a b c 1).valid n := ⟨ha,hb,hc0,hd,hs,hbc⟩
    obtain ⟨rs,hroot,_,_,hDist⟩ := shape_spectral_model n (.paw a b c 1) hv' A xs hx hi
    have hlen : rs.length = 4 := by have hh := hroot.1; simp [Shape.poly,Cert.paw] at hh; omega
    rcases rs with _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | ⟨u, _ | ⟨v,vs⟩⟩⟩⟩⟩ <;>
      simp at hlen <;> try omega
    let N : ℝ := n
    let x := r-2*N
    let y := s
    let z := t+N
    let w := u+N
    have hN : 30 ≤ N := by dsimp [N]; exact_mod_cast hn
    have hroot' : RootsOf (Cert.paw a b c 1) [r,s,t,u] := hroot
    have hsum0 := paw_roots_sum a b c r s t u hroot'
    have hzero : x+y+z+w=0 := by dsimp [x,y,z,w]; linarith
    have hclose : (match p with
        | .l1 => |x|+|y|+|z|+|w|
        | .sqL2 => x^2+y^2+z^2+w^2) < cutoff p := by
      rw [hDist p] at hc
      change distance p (shortTarget n 4) [r,s,t,u] < cutoff p at hc
      have ht : shortTarget n 4 = [2*N,0,-N,-N] := by norm_num [shortTarget,Cert.target,N]
      rw [ht] at hc
      simp only [distance_cons',sub_zero,sub_neg_eq_add] at hc
      cases p <;> simpa [cost,distance,x,y,z,w,add_assoc] using hc
    have hsmall (v : ℝ) (hv : v ∈ [x,y,z,w]) : |v| < 2/3 := by
      apply four_list_deviation p [x,y,z,w] v hv (by simp)
      · simpa [add_assoc] using hzero
      · cases p <;> simpa [cost,add_assoc] using hclose
    have hx' := abs_lt.mp (hsmall x (by simp))
    have hy' := abs_lt.mp (hsmall y (by simp))
    have hz' := abs_lt.mp (hsmall z (by simp))
    have hw' := abs_lt.mp (hsmall w (by simp))
    have hr' : -N-2/3 < r := by dsimp [x] at hx'; linarith
    have hs' : -N-2/3 < s := by dsimp [y] at hy'; linarith
    have ht' : -N-2/3 < t := by dsimp [z] at hz'; linarith
    have hu' : -N-2/3 < u := by dsimp [w] at hw'; linarith
    have hMoment := paw_roots_moment a b c r s t u hroot'
    push_cast at hMoment
    have hM : (a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a =
        3*N^2+N*(2*x-z-w)+(x^2+y^2+z^2+w^2)/2 := by
      dsimp [x,y,z,w]
      linarith only [hMoment]
    have hlin : 0 < 2*x-z-w+8/3 := by linarith [hx'.1,hz'.2,hw'.2]
    have hM' : 3*N^2-8*N/3 < (a : ℝ)*b+(a : ℝ)*c+(b : ℝ)*c+a := by
      rw [hM]
      nlinarith only [mul_pos (show 0 < N by linarith) hlin,
        sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
    have hsumR : (a : ℝ)+(b : ℝ)+(c : ℝ)+1=3*N := by dsimp [N]; exact_mod_cast hs
    obtain ⟨hA2,hB2,hC2⟩ := paw_group_square N a b c (by positivity) (by positivity) (by positivity) hsumR hM'
    obtain ⟨hAC,hBC⟩ := paw_top_pair a b c N r s t u (by positivity) (by positivity)
      (by positivity) (by linarith) hr' hs' ht' hu' hroot'
    push_cast at hAC hBC
    have hAll : a≤ n+4 ∧ b≤ n+4 ∧ c≤ n+4 := by
      by_cases hab : a≤ b
      · have hp : (b : ℝ)*c < (N+2/3)^2 := hBC (by exact_mod_cast hab)
        have hC := top_group_bound n a b c hn hab hbc hs hC2 hp
        omega
      · have hba : b≤ a := by omega
        have hp : (a : ℝ)*c < (N+2/3)^2 := hAC (by exact_mod_cast hba)
        by_cases hac : a≤ c
        · have hC := top_group_bound n b a c hn hba hac (by omega) hC2 hp
          omega
        · have hca : c≤ a := by omega
          have hp' : (c : ℝ)*a < (N+2/3)^2 := by simpa [mul_comm] using hp
          have hA := top_group_bound n b c a hn hbc hca (by omega) hA2 hp'
          omega
    change 1=1 ∧ -9 ≤ (a : Int)-(n : Int) ∧ (a : Int)-(n : Int) ≤ 4 ∧
      -9 ≤ (b : Int)-(n : Int) ∧ (b : Int)-(n : Int) ≤ 4 ∧
      -9 ≤ (c : Int)-(n : Int) ∧ (c : Int)-(n : Int) ≤ 4
    rcases hAll with ⟨haU,hbU,hcU⟩
    omega

/-- Uniform exclusion using the expanded polynomial certificates. -/
theorem uniform_exclusion (n : Nat) (hn : 30 ≤ n) (A : Adj (3*n))
    (xs : List ℝ) (hx : IsSpectrum A xs) (p : Metric)
    (s : Shape) (hv : s.valid n) (hr : s.reduced n)
    (hb : s.boundedOffsets n) (hi : Iso A (s.graph (3*n)))
    (hcert : Cert.uniformAll = true) :
    ¬ (Near n xs ∧ dist n p xs < cutoff p) := by
  intro hc
  cases s with
  | tri a b c => simp [Shape.boundedOffsets] at hb
  | bull a b c d e => simp [Shape.boundedOffsets] at hb
  | paw a b c d =>
    rcases hv with ⟨ha,hb0,hc0,hd,hsum,hbc⟩
    rcases hr with ⟨_,hne⟩
    rcases hb with ⟨hd1,haL,haU,hbL,hbU,hcL,hcU⟩
    subst d
    let N : Int := n
    let da : Int := (a : Int)-N
    let db : Int := (b : Int)-N
    let dc : Int := (c : Int)-N
    have hN : 30 ≤ N := by dsimp [N]; exact_mod_cast hn
    have hne' : (da,db,dc) ≠ (-1,0,0) := by
      intro he
      simp only [Prod.mk.injEq] at he
      dsimp [da,db,dc,N] at he
      obtain ⟨hea,heb,hec⟩ := he
      have ha' : a = n-1 := by omega
      have hb' : b = n := by omega
      have hc' : c = n := by omega
      apply hne
      rw [ha',hb',hc']
    have hm : (da,db,dc) ∈ Cert.offsets := by
      apply Cert.offsets_mem
      · exact ⟨haL,haU⟩
      · exact ⟨hbL,hbU⟩
      · exact ⟨hcL,hcU⟩
      · dsimp [da,db,dc,N]; omega
      · dsimp [db,dc]; omega
      · exact hne'
    have he := Cert.rootExclusion_of_mem N da db dc hN hm
    have hv' : (Shape.paw a b c 1).valid n := ⟨ha,hb0,hc0,hd,hsum,hbc⟩
    obtain ⟨rs,hroot,_,_,hDist⟩ := shape_spectral_model n (.paw a b c 1) hv' A xs hx hi
    have hlen : rs.length = 4 := by have hh := hroot.1; simp [Shape.poly,Cert.paw] at hh; omega
    have hroot' : RootsOf (Cert.paw (N+da) (N+db) (N+dc) 1) rs := by
      have ea : N+da = (a : Int) := by dsimp [da]; omega
      have eb : N+db = (b : Int) := by dsimp [db]; omega
      have ec : N+dc = (c : Int) := by dsimp [dc]; omega
      rw [ea,eb,ec]
      exact hroot
    have hw (j : Nat) (hj : j < 4) (m d : Int) (hd : 0 < d)
        (h : Cert.RootWitness N da db dc j m d) :
        (m : ℝ)/(d : ℝ) ≤ |rs[j]! - (Cert.uTarget N j : ℝ)| :=
      witness_deviation N da db dc rs hroot' j (by omega) m d hd h
    -- Destructure the four roots before reducing distance and coefficient formulas.
    rcases rs with _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | ⟨u, _ | ⟨v,vs⟩⟩⟩⟩⟩ <;>
      simp at hlen <;> try omega
    have hsum0 : r+s+t+u = 0 := paw_roots_sum (N+da) (N+db) (N+dc) r s t u hroot'
    let x := r-2*(n : ℝ)
    let y := s
    let z := t+(n : ℝ)
    let w := u+(n : ℝ)
    have hzero : x+y+z+w = 0 := by dsimp [x,y,z,w]; linarith
    have hclose : (match p with
        | .l1 => |x|+|y|+|z|+|w|
        | .sqL2 => x^2+y^2+z^2+w^2) < cutoff p := by
      have h := hc.2
      rw [hDist p] at h
      change distance p (shortTarget n 4) [r,s,t,u] < cutoff p at h
      have ht : shortTarget n 4 = [2*(n : ℝ),0,-(n : ℝ),-(n : ℝ)] := by
        norm_num [shortTarget, Cert.target]
      rw [ht] at h
      simp only [distance_cons', sub_zero, sub_neg_eq_add] at h
      cases p <;> simpa [cost, distance, x,y,z,w, add_assoc] using h
    have hsmall (v : ℝ) (hv : v ∈ [x,y,z,w]) : |v| < 2/3 := by
      apply four_list_deviation p [x,y,z,w] v hv (by simp)
      · simpa [add_assoc] using hzero
      · cases p <;> simpa [cost, add_assoc] using hclose
    have hcoord0 := hsmall x (by simp)
    have hcoord1 := hsmall y (by simp)
    have hcoord2 := hsmall z (by simp)
    have hcoord3 := hsmall w (by simp)
    rcases he with he | ⟨h0,h1,h2,h3⟩
    · rcases he with h0 | h1 | h2 | h3
      · have h := hw 0 (by decide) 2 3 (by decide) h0
        norm_num [Cert.uTarget,N,x] at h <;> linarith
      · have h := hw 1 (by decide) 2 3 (by decide) h1
        norm_num [Cert.uTarget,N,y] at h <;> linarith
      · have h := hw 2 (by decide) 2 3 (by decide) h2
        norm_num [Cert.uTarget,N,z] at h <;> linarith
      · have h := hw 3 (by decide) 2 3 (by decide) h3
        norm_num [Cert.uTarget,N,w] at h <;> linarith
    · have h0' : (1/2 : ℝ) ≤ |x| := by
        simpa [Cert.uTarget,N,x] using hw 0 (by decide) 1 2 (by decide) h0
      have h1' : (2/5 : ℝ) ≤ |y| := by
        simpa [Cert.uTarget,N,y] using hw 1 (by decide) 2 5 (by decide) h1
      have h2' : (1/2 : ℝ) ≤ |z| := by
        simpa [Cert.uTarget,N,z] using hw 2 (by decide) 1 2 (by decide) h2
      have h3' : (1/2 : ℝ) ≤ |w| := by
        simpa [Cert.uTarget,N,w] using hw 3 (by decide) 1 2 (by decide) h3
      cases p with
      | l1 => simp [cutoff] at hclose; linarith
      | sqL2 =>
        simp [cutoff] at hclose
        have sqbound (a v : ℝ) (ha : 0 ≤ a) (h : a ≤ |v|) : a^2 ≤ v^2 := by
          have hm := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg v) ha)
          nlinarith [sq_abs v]
        nlinarith [sqbound _ _ (by norm_num) h0',sqbound _ _ (by norm_num) h1',
          sqbound _ _ (by norm_num) h2',sqbound _ _ (by norm_num) h3']

end Conjecture20
