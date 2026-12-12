import Conjecture20.CharpolyEval
import Conjecture20.Interlacing
import Conjecture20.DirectCharpoly
import Conjecture20.RootCount

/-! Four threshold profiles suffice for the nonsingular order 5/6 cases.
The negative tests use a one-unit stricter rational threshold, so that
multiplicities and equality at a grid point cause no ambiguity. -/
namespace Conjecture20.RankProfile
open Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def profile (p : List Int) : Prop :=
  2 ≤ Cert.countGT p 765 1000 ∨
  Cert.countGT p (-766) 1000 ≤ p.length-1-3 ∨
  3 ≤ Cert.countGT p 615 1000 ∨
  (2 ≤ Cert.countGT p 615 1000 ∧ Cert.countGT p (-461) 1000 ≤ p.length-1-3)

instance (p : List Int) : Decidable (profile p) := by unfold profile; infer_instance

-- Cache the moved vertices and the signed contribution of each permutation.
private def moved {n : Nat} (p : Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => p i ≠ i)

private def edges {n : Nat} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (moved p).map ⟨fun i => (p i,i), fun _ _ h => congrArg Prod.snd h⟩

private def contribution {n : Nat} (p : Equiv.Perm (Fin n)) : Int :=
  (Equiv.Perm.sign p : Int) * (-1 : Int) ^ (moved p).card

private def cachedTerm {n : Nat} (A : Adj n) (es : Finset (Fin n × Fin n))
    (v : Int) : Int :=
  if ∀ ij ∈ es, A ij.1 ij.2 = true then v else 0

private theorem cachedTerm_eq {n : Nat} (A : Adj n) (p : Equiv.Perm (Fin n)) :
    cachedTerm A (edges p) (contribution p) = Direct.weight A p := by
  have hp (i : Fin n) :
      Direct.factor A p i = (if p i ≠ i then -1 else 1) *
          (if p i = i ∨ A (p i) i = true then 1 else 0) := by
    by_cases h : p i = i
    · simp [Direct.factor, h]
    · cases hA : A (p i) i <;> simp [Direct.factor, h, hA]
  have hvalid : (∀ ij ∈ edges p, A ij.1 ij.2 = true) ↔
      (∀ i ∈ (Finset.univ : Finset (Fin n)), p i = i ∨ A (p i) i = true) := by
    simp only [edges, Finset.mem_map, moved, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro h i _
      by_cases hi : p i = i
      · exact Or.inl hi
      · exact Or.inr (h (p i,i) ⟨i, hi, rfl⟩)
    · rintro h _ ⟨i, hi, rfl⟩
      exact (h i trivial).resolve_left hi
  simp_rw [Direct.weight, hp]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, Finset.prod_boole]
  unfold cachedTerm contribution moved
  by_cases h : ∀ ij ∈ edges p, A ij.1 ij.2 = true
  · simp only [if_pos h, if_pos (hvalid.mp h), mul_one]
  · simp only [if_neg h, if_neg (fun hr => h (hvalid.mpr hr)), mul_zero]

private abbrev Table (n : Nat) := Multiset (Finset (Fin n × Fin n) × Nat × Int)

private def permutationTable (n : Nat) : Table n :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).val.map fun p =>
    (edges p, Direct.fixedCount p, contribution p)

private def coefficientFromTable {n : Nat} (table : Table n) (A : Adj n) : Nat → Int :=
  let terms := table.map fun (es, k, v) => (k, cachedTerm A es v)
  fun k => (terms.map fun pr => if pr.1 = k then pr.2 else 0).sum

private def coefficientTable {n : Nat} (A : Adj n) : Nat → Int :=
  coefficientFromTable (permutationTable n) A

private theorem coefficientTable_eq {n : Nat} (A : Adj n) (k : Nat) :
    coefficientTable A k = Direct.coefficient A k := by
  simp only [coefficientTable, coefficientFromTable, permutationTable, Multiset.map_map,
    Function.comp_apply, Direct.coefficient, cachedTerm_eq, Finset.sum_eq_multiset_sum]

private def fastRank {n : Nat} (e : Direct.Edge n → Bool) : Prop :=
  let f := coefficientTable (Direct.graph e)
  f 0 = 0 ∨ profile (Direct.descending f (n+1))

private instance {n : Nat} (e : Direct.Edge n → Bool) : Decidable (fastRank e) := by
  unfold fastRank
  infer_instance

private def fastRankWith {n : Nat} (table : Table n)
    (e : Direct.Edge n → Bool) : Prop :=
  let f := coefficientFromTable table (Direct.graph e)
  f 0 = 0 ∨ profile (Direct.descending f (n+1))

private instance {n : Nat} (table : Table n)
    (e : Direct.Edge n → Bool) : Decidable (fastRankWith table e) := by
  unfold fastRankWith
  infer_instance

@[noinline] private def rankTableOK (n : Nat)
    (table : Table n) : Bool :=
  decide (∀ e : Direct.Edge n → Bool, fastRankWith table e)

private theorem fastRank_eq {n : Nat} (e : Direct.Edge n → Bool) :
    fastRank e ↔
      Direct.coefficient (Direct.graph e) 0 = 0 ∨ profile (Direct.coeffs (Direct.graph e)) := by
  have h : coefficientTable (Direct.graph e) = Direct.coefficient (Direct.graph e) :=
    funext (coefficientTable_eq (Direct.graph e))
  simp only [fastRank, Direct.coeffs, h]

private def edgeNumber {n : Nat} (ij : Direct.Edge n) : Nat :=
  ij.1.2.val * (ij.1.2.val - 1) / 2 + ij.1.1.val

private def edgeIndex (n bits : Nat) (h : ∀ ij : Direct.Edge n, edgeNumber ij < bits)
    (ij : Direct.Edge n) : Fin bits := ⟨edgeNumber ij, h ij⟩

private theorem decodeComplete {n bits : Nat} (idx : Direct.Edge n → Fin bits)
    (hi : Function.Injective idx) (e : Direct.Edge n → Bool) :
    ∃ mask < 2^bits, (fun ij => mask.testBit (idx ij).val) = e := by
  classical
  let f (j : Fin bits) := if h : ∃ ij, idx ij = j then e (Classical.choose h) else false
  have hf (ij : Direct.Edge n) : f (idx ij) = e ij := by
    unfold f
    have h : ∃ a, idx a = idx ij := ⟨ij,rfl⟩
    rw [dif_pos h, hi (Classical.choose_spec h)]
  let v := BitVec.ofBoolListLE (List.ofFn f)
  refine ⟨v.toNat, by simpa [v] using v.isLt, ?_⟩
  funext ij
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD (idx ij).val = e ij
  rw [BitVec.getLsb_ofBoolListLE]
  have hj : (idx ij).val < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
  exact hf ij

-- Use a packed mask for each permutation's required ordered edges.
private def pairNumber {n : Nat} (ij : Fin n × Fin n) : Nat :=
  Nat.pair ij.1.val ij.2.val

private theorem pairNumber_inj {n : Nat} : Function.Injective (@pairNumber n) := by
  intro x y h
  exact Prod.ext (Fin.ext (Nat.pair_eq_pair.mp h).1) (Fin.ext (Nat.pair_eq_pair.mp h).2)

private def packed {n : Nat} (es : Finset (Fin n × Fin n)) : Nat :=
  es.fold (· ||| ·) 0 fun ij => 2^pairNumber ij

private theorem packed_test {n : Nat} (es : Finset (Fin n × Fin n)) (i : Nat) :
    (packed es).testBit i = true ↔ ∃ ij ∈ es, pairNumber ij = i := by
  classical
  induction es using Finset.induction_on with
  | empty => simp [packed]
  | @insert a es ha ih =>
    simp only [packed,Finset.fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq, Finset.mem_insert]
    change (pairNumber a = i ∨ (packed es).testBit i = true) ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨j,hj,he⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr hj,he⟩
    · rintro ⟨j,(rfl | hj),he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j,hj,he⟩

@[noinline] private def active {n : Nat} (A : Adj n) : Nat :=
  packed (Finset.univ.filter fun ij : Fin n × Fin n => A ij.1 ij.2 = true)

private theorem active_test {n : Nat} (A : Adj n) (ij : Fin n × Fin n) :
    (active A).testBit (pairNumber ij) = true ↔ A ij.1 ij.2 = true := by
  unfold active
  rw [packed_test]
  constructor
  · rintro ⟨j,hj,he⟩
    have h := pairNumber_inj he
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro h
    exact ⟨ij,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private theorem packed_subset {n : Nat} (A : Adj n) (es : Finset (Fin n × Fin n)) :
    active A &&& packed es = packed es ↔ ∀ ij ∈ es, A ij.1 ij.2 = true := by
  constructor
  · intro h j hj
    have hb := (packed_test es (pairNumber j)).mpr ⟨j,hj,rfl⟩
    have hc := congrArg (fun m : Nat => m.testBit (pairNumber j)) h
    change (active A &&& packed es).testBit (pairNumber j) = (packed es).testBit (pairNumber j) at hc
    rw [Nat.testBit_and, hb, Bool.and_true] at hc
    exact (active_test A j).mp hc
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hb : (packed es).testBit i
    · simp
    · obtain ⟨j,hj,rfl⟩ := (packed_test es i).mp hb
      rw [(active_test A j).mpr (h j hj)]
      rfl

private def packedTable {n : Nat} (table : Table n) : Multiset (Nat × Nat × Int) :=
  table.map fun (es,k,v) => (packed es,k,v)

private def packedCoeffs (table : Multiset (Nat × Nat × Int)) (g : Nat) : Nat → Int :=
  let terms := table.map fun (required,k,v) => (k, if g &&& required = required then v else 0)
  fun k => (terms.map fun pr => if pr.1 = k then pr.2 else 0).sum

private theorem packedCoeffs_eq {n : Nat} (table : Table n) (A : Adj n) :
    packedCoeffs (packedTable table) (active A) = coefficientFromTable table A := by
  funext k
  simp only [packedCoeffs,packedTable,coefficientFromTable,Multiset.map_map,
    Function.comp_apply, cachedTerm, packed_subset]

private def packedOK (n : Nat) (table : Multiset (Nat × Nat × Int)) (g : Nat) : Bool :=
  let f := packedCoeffs table g
  decide (f 0 = 0 ∨ profile (Direct.descending f (n+1)))

@[noinline] private def checkPacked (n bits : Nat)
    (h : ∀ ij : Direct.Edge n, edgeNumber ij < bits)
    (table : Multiset (Nat × Nat × Int)) : Bool :=
  (List.range (2^bits)).all fun mask => packedOK n table
    (active (Direct.graph fun ij => mask.testBit (edgeIndex n bits h ij).val))

private theorem checkPacked_sound {n bits : Nat}
    (h : ∀ ij : Direct.Edge n, edgeNumber ij < bits)
    (hi : Function.Injective (edgeIndex n bits h))
    (hc : checkPacked n bits h (packedTable (permutationTable n)) = true) :
    ∀ e : Direct.Edge n → Bool, fastRank e := by
  intro e
  obtain ⟨mask,hm,he⟩ := decodeComplete _ hi e
  unfold checkPacked at hc
  have hz := List.all_eq_true.mp hc mask (List.mem_range.mpr hm)
  rw [he] at hz
  unfold packedOK at hz
  simp only [packedCoeffs_eq] at hz
  exact of_decide_eq_true hz

private theorem edgesFit5 : ∀ ij : Direct.Edge 5, edgeNumber ij < 10 := by native_decide
private theorem edgesFit6 : ∀ ij : Direct.Edge 6, edgeNumber ij < 15 := by native_decide

theorem check5 : ∀ e : Direct.Edge 5 → Bool,
    Direct.coefficient (Direct.graph e) 0 = 0 ∨ profile (Direct.coeffs (Direct.graph e)) := by
  have hi : ∀ a b, edgeIndex 5 10 edgesFit5 a = edgeIndex 5 10 edgesFit5 b → a = b := by
    native_decide
  have hb : checkPacked 5 10 edgesFit5 (packedTable (permutationTable 5)) = true := by native_decide
  exact fun e => (fastRank_eq e).mp (checkPacked_sound edgesFit5 hi hb e)

theorem check6 : ∀ e : Direct.Edge 6 → Bool,
    Direct.coefficient (Direct.graph e) 0 = 0 ∨ profile (Direct.coeffs (Direct.graph e)) := by
  have hi : ∀ a b, edgeIndex 6 15 edgesFit6 a = edgeIndex 6 15 edgesFit6 b → a = b := by
    native_decide
  have hb : checkPacked 6 15 edgesFit6 (packedTable (permutationTable 6)) = true := by native_decide
  exact fun e => (fastRank_eq e).mp (checkPacked_sound edgesFit6 hi hb e)

private theorem eval_desc (f : Nat → Int) (k : Nat) :
    (intPoly (Direct.descending f (k+1))).eval 0 = (f 0 : ℝ) := by
  induction k with
  | zero => simp [Direct.descending,Direct.intPoly_cons',intPoly]
  | succ k ih =>
    rw [Direct.descending,Direct.intPoly_cons',Direct.descending_length]
    simp [ih]

private theorem const_ne_zero {k : Nat} (A : Adj k) (hA : IsSimple A)
    (h : (adjMatrix A).det ≠ 0) : Direct.coefficient A 0 ≠ 0 := by
  intro hz
  have he := eval_desc (Direct.coefficient A) k
  change (intPoly (Direct.coeffs A)).eval 0 = _ at he
  rw [Direct.polynomial_sound A hA, hz] at he
  apply h
  rw [Matrix.eval_charpoly, Matrix.det_neg, Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))

theorem nonsingular_profile {k : Nat} (hk : k=5 ∨ k=6) (A : Adj k)
    (hA : IsSimple A) (hd : (adjMatrix A).det ≠ 0) : profile (Direct.coeffs A) := by
  obtain ⟨e,he⟩ := Direct.graph_complete A hA
  have hn : Direct.coefficient (Direct.graph e) 0 ≠ 0 := by
    rw [he]; exact const_ne_zero A hA hd
  have hp : profile (Direct.coeffs (Direct.graph e)) := by
    rcases hk with rfl | rfl
    · exact (check5 e).resolve_left hn
    · exact (check6 e).resolve_left hn
  rwa [he] at hp

noncomputable def obstruction (xs : List ℝ) : Prop :=
  2 ≤ tally 1 (765/1000) xs ∨
  3 ≤ tally (-1) (765/1000) xs ∨
  3 ≤ tally 1 (615/1000) xs ∨
  (2 ≤ tally 1 (615/1000) xs ∧ 3 ≤ tally (-1) (460/1000) xs)

theorem tally_cons (s q x : ℝ) (xs : List ℝ) :
    tally s q (x::xs) = (if q < s*x then 1 else 0) + tally s q xs := by
  classical
  by_cases h : q < s*x <;> simp [tally,h] <;> omega

theorem cover_counts (xs : List ℝ) (q r : ℝ) (h : q < -r) :
    xs.length ≤ tally 1 q xs + tally (-1) r xs := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [tally_cons,tally_cons,List.length_cons]
    by_cases h1 : q < 1*x
    · rw [if_pos h1]; omega
    · have h2 : r < (-1)*x := by linarith
      rw [if_neg h1, if_pos h2]; omega

/-- Translate the four exact integer tests into strict real inequalities. -/
theorem profile_sound (p : List Int) (rs : List ℝ) (hr : RootsOf p rs)
    (hm : 3 ≤ rs.length) (hp : profile p) : obstruction rs := by
  have hlen := hr.1
  have hc (k : Int) : Cert.countGT p k 1000 = tally 1 ((k : ℝ)/1000) rs := by
    simpa [tally] using RootCount.countGT_sound p rs k 1000 hr (by decide)
  have hneg (k : Int) (r : ℝ) (h : (k : ℝ)/1000 < -r)
      (hh : Cert.countGT p k 1000 ≤ p.length-1-3) (hm : 3 ≤ rs.length) :
      3 ≤ tally (-1) r rs := by
    rw [hc] at hh
    have hcov := cover_counts rs ((k : ℝ)/1000) r h
    omega
  -- The profile is used only for polynomials of degree at least five.
  rcases hp with h | h | h | ⟨h1,h2⟩
  · left
    rw [hc] at h
    push_cast at h
    exact h
  · right; left
    -- If the degree were less than three the integer subtraction test
    -- would not imply three negative roots; nonsingular use is degree 5/6.
    exact hneg (-766) (765/1000) (by norm_num) h hm
  · right; right; left
    rw [hc] at h
    push_cast at h
    exact h
  · right; right; right
    refine ⟨?_, hneg (-461) (460/1000) (by norm_num) h2 hm⟩
    rw [hc] at h1
    push_cast at h1
    exact h1

end Conjecture20.RankProfile
