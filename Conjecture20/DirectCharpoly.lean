import Conjecture20.Model

/-! A division-free replacement for the Newton / bit-mask bridge.  Each
permutation contributes a single monomial because the diagonal is zero.
The upper-triangular edge domain enumerates all simple labelled graphs. -/
namespace Conjecture20

open scoped BigOperators
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Direct

abbrev Edge (m : Nat) := {ij : Fin m × Fin m // ij.1 < ij.2}

def graph {m : Nat} (e : Edge m → Bool) : Adj m := fun i j =>
  if h : i < j then e ⟨(i,j),h⟩
  else if h : j < i then e ⟨(j,i),h⟩ else false

theorem graph_simple {m : Nat} (e : Edge m → Bool) : IsSimple (graph e) := by
  constructor
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [graph, h, not_lt_of_gt h]
    · subst j; rfl
    · simp [graph, h, not_lt_of_gt h]
  · intro i; simp [graph]

theorem graph_complete {m : Nat} (A : Adj m) (hA : IsSimple A) :
    ∃ e : Edge m → Bool, graph e = A := by
  refine ⟨fun ij => A ij.1.1 ij.1.2, ?_⟩
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [graph, h]
  · subst j; simp [graph, hA.2]
  · simp [graph, h, not_lt_of_gt h, hA.1 j i]

def fixedCount {m : Nat} (σ : Equiv.Perm (Fin m)) : Nat :=
  (Finset.univ.filter fun i => σ i = i).card

def factor {m : Nat} (A : Adj m) (σ : Equiv.Perm (Fin m)) (i : Fin m) : Int :=
  if σ i = i then 1 else if A (σ i) i then -1 else 0

def weight {m : Nat} (A : Adj m) (σ : Equiv.Perm (Fin m)) : Int :=
  (Equiv.Perm.sign σ : Int) * ∏ i, factor A σ i

def coefficient {m : Nat} (A : Adj m) (k : Nat) : Int :=
  ∑ σ : Equiv.Perm (Fin m), if fixedCount σ = k then weight A σ else 0

-- Descending coefficient order without any index truncation.
def descending (f : Nat → Int) : Nat → List Int
  | 0 => []
  | k+1 => f k :: descending f k

def coeffs {m : Nat} (A : Adj m) : List Int := descending (coefficient A) (m+1)

@[simp] theorem descending_length (f : Nat → Int) (k : Nat) :
    (descending f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [descending, ih]

@[simp] theorem coeffs_length {m : Nat} (A : Adj m) :
    (coeffs A).length = m+1 := descending_length _ _

-- A recursive presentation of the same polynomial, used only in the proof.
private noncomputable def recPoly : List Int → Polynomial ℝ
  | [] => 0
  | a::l => C (a : ℝ) * X^l.length + recPoly l

private theorem indexed_eq_rec (l : List Int) (b : Nat) :
    ((l.zipIdx b).map fun (a,i) =>
      C (a : ℝ) * X^(l.length+b-1-i)).sum = recPoly l := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, recPoly, List.length_cons]
    have hhead : l.length+1+b-1-b = l.length := by omega
    have htail : l.length+1+b-1 = l.length+(b+1)-1 := by omega
    rw [hhead, htail, ih (b+1)]

private theorem intPoly_eq_rec (l : List Int) : intPoly l = recPoly l := by
  simpa [intPoly] using indexed_eq_rec l 0

theorem intPoly_cons' (a : Int) (l : List Int) :
    intPoly (a::l) = C (a : ℝ) * X^l.length + intPoly l := by
  simp only [intPoly_eq_rec, recPoly]

private theorem intPoly_descending (f : Nat → Int) (k : Nat) :
    intPoly (descending f k) = ∑ j ∈ Finset.range k, C (f j : ℝ) * X^j := by
  induction k with
  | zero => simp [descending, intPoly]
  | succ k ih =>
    rw [descending, intPoly_cons', descending_length, ih, Finset.sum_range_succ, add_comm]

private theorem fixedCount_le {m : Nat} (σ : Equiv.Perm (Fin m)) : fixedCount σ ≤ m := by
  unfold fixedCount
  simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin m => σ i = i) Finset.univ)

private theorem term_eq {m : Nat} (A : Adj m) (hA : IsSimple A)
    (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : Int) : Polynomial ℝ) *
      (∏ i, (adjMatrix A).charmatrix (σ i) i) =
      C (weight A σ : ℝ) * X^(fixedCount σ) := by
  have hentry (i : Fin m) : (adjMatrix A).charmatrix (σ i) i =
      C (factor A σ i : ℝ) * (if σ i = i then X else 1) := by
    by_cases h : σ i = i
    · rw [Matrix.charmatrix_apply, h]
      simp [adjMatrix, hA.2, factor, h]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h]
      cases he : A (σ i) i <;> simp [adjMatrix, factor, h, he]
  have hp : (∏ i : Fin m, (if σ i = i then (X : Polynomial ℝ) else 1)) =
      X^(fixedCount σ) := by
    unfold fixedCount
    rw [← Finset.prod_filter]
    simp
  have hconst : C (weight A σ : ℝ) =
      ((Equiv.Perm.sign σ : Int) : Polynomial ℝ) *
        (∏ i, C (factor A σ i : ℝ)) := by
    simp only [weight, Int.cast_mul, Int.cast_prod, map_mul, map_prod,
      Polynomial.C_eq_intCast]
  simp_rw [hentry]
  rw [Finset.prod_mul_distrib, hp, hconst, mul_assoc]

/-- Direct determinant/coefficients identity, for ALL orders. -/
theorem polynomial_sound {m : Nat} (A : Adj m) (hA : IsSimple A) :
    intPoly (coeffs A) = (adjMatrix A).charpoly := by
  rw [coeffs, intPoly_descending, Matrix.charpoly, Matrix.det_apply']
  simp_rw [term_eq A hA]
  unfold coefficient
  -- Cast the integer sum, expand C, and interchange the two finite sums.
  simp only [Int.cast_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.sum_eq_single (fixedCount σ)]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (fixedCount_le σ))))

/-- The finite certificates can quantify over edge assignments themselves.
No separate bit-mask surjectivity hypothesis is needed. -/
theorem charCoeffs_sound (m : Nat) (A : Adj m) (hA : IsSimple A) :
    ∃ e : Edge m → Bool,
      (coeffs (graph e)).length = m+1 ∧
      intPoly (coeffs (graph e)) = (adjMatrix A).charpoly := by
  obtain ⟨e, he⟩ := graph_complete A hA
  refine ⟨e, coeffs_length _, ?_⟩
  rw [polynomial_sound _ (graph_simple e), he]

end Direct
end Conjecture20
