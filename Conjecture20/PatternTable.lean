import Conjecture20.DirectCharpoly

/-! Exact local classification for the triangle and paw anchors.
Integer forms avoid division; finite certificates retain all 0/1 patterns.
This module has not been compiled in the delivery environment. -/
namespace Conjecture20.PatternTable
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 4096

abbrev Pattern (k : Nat) := Fin k → Bool

def bit (b : Bool) : Int := if b then 1 else 0

def pair {k : Nat} (Q : Matrix (Fin k) (Fin k) Int)
    (v w : Pattern k) : Int := ∑ i, ∑ j, bit (v i) * Q i j * bit (w j)

-- Twice the inverse of the adjacency matrix of K3.
def triQ : Matrix (Fin 3) (Fin 3) Int := !![-1,1,1;1,-1,1;1,1,-1]
-- The inverse of the adjacency matrix of the paw.
def pawQ : Matrix (Fin 4) (Fin 4) Int := !![0,0,0,1;0,0,1,-1;0,1,0,-1;1,-1,-1,2]

def triPat : Fin 4 → Pattern 3
  | 0 => ![false,true,true]
  | 1 => ![true,false,true]
  | 2 => ![true,true,false]
  | _ => ![false,false,false]

def pawPat : Fin 9 → Pattern 4
  | 0 => ![false,true,true,true]
  | 1 => ![true,false,true,false]
  | 2 => ![true,true,false,false]
  | 3 => ![true,false,false,false]
  | 4 => ![false,true,false,false]
  | 5 => ![false,false,true,false]
  | 6 => ![false,true,false,true]
  | 7 => ![false,false,true,true]
  | _ => ![false,false,false,false]

/-- Exactly the four admissible triangle patterns. -/
theorem tri_patterns : ∀ v : Pattern 3,
    pair triQ v v = 0 ↔ ∃ i : Fin 4, v = triPat i := by native_decide

/-- Exactly the nine admissible paw patterns, including the isolated type. -/
theorem paw_patterns : ∀ v : Pattern 4,
    pair pawQ v v = 0 ↔ ∃ i : Fin 9, v = pawPat i := by native_decide

theorem tri_patterns_unique : Function.Injective triPat := by native_decide

theorem paw_patterns_unique : Function.Injective pawPat := by native_decide

-- Adjacency table for non-isolated triangle types.
def triEdge (i j : Fin 4) : Bool := decide (i.val < 3 ∧ j.val < 3 ∧ i ≠ j)

theorem tri_pairs : ∀ i j : Fin 4,
    pair triQ (triPat i) (triPat j) = 2 * bit (triEdge i j) := by native_decide

-- Six retained labels before ruling out simultaneous leaves at 1 and 2.
-- Label 8 is isolated. Labels 6 and 7 are the two forbidden single extensions.
def pawEdge (i j : Fin 9) : Bool := decide ((min i.val j.val,max i.val j.val) ∈
  ([(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(4,5)] : List (Nat×Nat)))

def retained (i : Fin 9) : Bool := decide (i.val < 6 ∨ i.val = 8)

theorem paw_pairs : ∀ i j : Fin 9,
    retained i = true → retained j = true →
    pair pawQ (pawPat i) (pawPat j) = bit (pawEdge i j) := by native_decide

theorem paw_zero_pairs : ∀ j : Fin 9,
    pair pawQ (pawPat 8) (pawPat j) = 0 := by native_decide

-- Explicit forbidden extensions; order of vertices is anchor first.
def badSingle₁ : Adj 5 :=
  !![false,true,true,true,false;
     true,false,true,false,true;
     true,true,false,false,false;
     true,false,false,false,true;
     false,true,false,true,false]

def badSingle₂ : Adj 5 :=
  !![false,true,true,true,false;
     true,false,true,false,false;
     true,true,false,false,true;
     true,false,false,false,true;
     false,false,true,true,false]

def badDouble : Adj 6 :=
  !![false,true,true,true,false,false;
     true,false,true,false,true,false;
     true,true,false,false,false,true;
     true,false,false,false,false,false;
     false,true,false,false,false,true;
     false,false,true,false,true,false]

theorem bad_single_one_simple : IsSimple badSingle₁ := by unfold IsSimple; native_decide

theorem bad_single_two_simple : IsSimple badSingle₂ := by unfold IsSimple; native_decide

theorem bad_double_simple : IsSimple badDouble := by unfold IsSimple; native_decide

theorem bad_single_one_coeffs : Direct.coeffs badSingle₁ = [1,0,-6,-2,4,0] := by native_decide

theorem bad_single_two_coeffs : Direct.coeffs badSingle₂ = [1,0,-6,-2,4,0] := by native_decide

theorem bad_double_coeffs : Direct.coeffs badDouble = [1,0,-7,-2,8,0,0] := by native_decide

/-- Exactly two eigenvalues above 2/3 for each forbidden extension. -/
theorem forbidden_counts :
    Cert.countGT (Direct.coeffs badSingle₁) 2 3 = 2 ∧
    Cert.countGT (Direct.coeffs badSingle₂) 2 3 = 2 ∧
    Cert.countGT (Direct.coeffs badDouble) 2 3 = 2 := by native_decide

-- The two other elementary obstructions, not mixed with rank certificates.
def k4 : Adj 4 := fun i j => decide (i ≠ j)
def twoK2 : Adj 4 := fun i j => decide ((min i.val j.val,max i.val j.val) ∈
  ([(0,1),(2,3)] : List (Nat×Nat)))

theorem k4_simple : IsSimple k4 := by unfold IsSimple; native_decide

theorem twoK2_simple : IsSimple twoK2 := by unfold IsSimple; native_decide

theorem k4_coeffs : Direct.coeffs k4 = [1,0,-6,-8,-3] := by native_decide

theorem twoK2_coeffs : Direct.coeffs twoK2 = [1,0,-2,0,1] := by native_decide

theorem twoK2_count : Cert.countGT (Direct.coeffs twoK2) 2 3 = 2 := by native_decide

def extendTri (v : Pattern 3) : Adj 4 := fun i j =>
  if hi : i.val < 3 then
    if hj : j.val < 3 then decide (i ≠ j) else v ⟨i.val,hi⟩
  else if hj : j.val < 3 then v ⟨j.val,hj⟩ else false

/-- A nonzero diagonal Schur entry for a triangle is equivalent to an
odd number of neighbors. This certifies the one-vertex pivot step. -/
theorem triangle_pivot : ∀ v : Pattern 3,
    pair triQ v v ≠ 0 →
      ((∑ i : Fin 3, bit (v i)) = 1 ∨ (∑ i : Fin 3, bit (v i)) = 3) := by native_decide

end Conjecture20.PatternTable
