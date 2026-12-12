import Conjecture20.Uniform
import Conjecture20.Arithmetic

open scoped BigOperators

/-! Graph and spectral definitions. A spectrum is a sorted list whose linear
factor product equals the real characteristic polynomial. This makes the
statement independent of any particular mathlib eigenvalue ordering API. -/
namespace Conjecture20

abbrev Adj (N : Nat) := Fin N → Fin N → Bool

def IsSimple {N : Nat} (A : Adj N) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false)

noncomputable def adjMatrix {N : Nat} (A : Adj N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if A i j then 1 else 0

def Iso {N : Nat} (A B : Adj N) : Prop :=
  ∃ e : Fin N ≃ Fin N, ∀ i j, A i j = B (e i) (e j)

noncomputable def rootProduct (xs : List ℝ) : Polynomial ℝ :=
  (xs.map fun x => Polynomial.X - Polynomial.C x).prod

def IsSpectrum {N : Nat} (A : Adj N) (xs : List ℝ) : Prop :=
  xs.length = N ∧ xs.Pairwise (· ≥ ·) ∧
    rootProduct xs = (adjMatrix A).charpoly

/-- Conjugation by mutually inverse matrices preserves the characteristic
 polynomial. This direct determinant proof works with the v4.19 API. -/
theorem charpoly_conjugate {N : Nat}
    (U V B : Matrix (Fin N) (Fin N) ℝ) (hUV : U * V = 1) :
    (U * B * V).charpoly = B.charpoly := by
  let C := (Polynomial.C : ℝ →+* Polynomial ℝ)
  let P := C.mapMatrix U
  let Q := C.mapMatrix V
  let R := C.mapMatrix B
  let X := Matrix.scalar (Fin N) (Polynomial.X : Polynomial ℝ)
  have hPQ : P * Q = 1 := by
    change C.mapMatrix U * C.mapMatrix V = 1
    rw [← map_mul, hUV, map_one]
  have hcomm : X * P = P * X := by
    exact (Matrix.scalar_commute _ Polynomial.commute_X P).eq
  have hmap : C.mapMatrix (U * B * V) = P * R * Q := by
    simp [P, R, Q, RingHom.mapMatrix_apply, Matrix.map_mul]
  change (X - C.mapMatrix (U * B * V)).det = (X - R).det
  rw [hmap]
  calc
    (X - P * R * Q).det = (X * P * Q - P * R * Q).det := by
      rw [Matrix.mul_assoc X, hPQ, Matrix.mul_one]
    _ = (P * (X - R) * Q).det := by
      rw [hcomm, Matrix.mul_sub, Matrix.sub_mul]
    _ = P.det * (X - R).det * Q.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (P.det * Q.det) * (X - R).det := by ring
    _ = (X - R).det := by rw [← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]

/-- Real symmetric spectral theorem and a descending enumeration of its
 eigenvalues, using the actual mathlib spectral theorem. -/
theorem spectrum_exists {N : Nat} (A : Adj N) (hA : IsSimple A) :
    ∃ xs, IsSpectrum A xs := by
  classical
  have hs : (adjMatrix A).IsHermitian := by
    change (adjMatrix A).conjTranspose = adjMatrix A
    ext i j
    simp [Matrix.conjTranspose_apply, adjMatrix, hA.1 j i]
  let U : Matrix (Fin N) (Fin N) ℝ := hs.eigenvectorUnitary
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal hs.eigenvalues
  have hUV : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hs.eigenvectorUnitary.2)
  have hdiag : adjMatrix A = U * B * star U := by
    simpa [U, B, Function.comp_def] using hs.spectral_theorem
  have hc : (adjMatrix A).charpoly = B.charpoly :=
    (congrArg Matrix.charpoly hdiag).trans (charpoly_conjugate U (star U) B hUV)
  let l : List ℝ := List.ofFn hs.eigenvalues
  let xs : List ℝ := l.insertionSort (· ≥ ·)
  have hp : xs.Perm l := List.perm_insertionSort (· ≥ ·) l
  refine ⟨xs, ?_, ?_, ?_⟩
  · rw [hp.length_eq]
    simp [l]
  · exact List.sorted_insertionSort (· ≥ ·) l
  · rw [hc]
    have hprod : rootProduct xs = rootProduct l := (hp.map _).prod_eq
    rw [hprod]
    have hm : B.charmatrix = Matrix.diagonal (fun i =>
        Polynomial.X - Polynomial.C (hs.eigenvalues i)) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.charmatrix_apply, B]
      · simp [Matrix.charmatrix_apply, B, Matrix.diagonal_apply, h]
    unfold Matrix.charpoly
    rw [hm, Matrix.det_diagonal]
    simp [rootProduct, l, List.map_ofFn, Fin.prod_ofFn]

noncomputable def spectrum {N : Nat} (A : Adj N) (hA : IsSimple A) : List ℝ :=
  Classical.choose (spectrum_exists A hA)

theorem spectrum_spec {N : Nat} (A : Adj N) (hA : IsSimple A) :
    IsSpectrum A (spectrum A hA) := Classical.choose_spec (spectrum_exists A hA)

/-- The linear factor product retains every root with its multiplicity. -/
theorem rootProduct_roots (xs : List ℝ) :
    (rootProduct xs).roots = (xs : Multiset ℝ) := by
  change ((xs : Multiset ℝ).map (fun x => Polynomial.X - Polynomial.C x)).prod.roots = _
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- The descending ordering is unique, including multiplicities. -/
theorem ordered_roots_unique {xs ys : List ℝ}
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·))
    (h : rootProduct xs = rootProduct ys) : xs = ys := by
  have hm : (xs : Multiset ℝ) = (ys : Multiset ℝ) := by
    simpa only [rootProduct_roots] using congrArg Polynomial.roots h
  have hp : xs.Perm ys := Multiset.coe_eq_coe.mp hm
  exact List.eq_of_perm_of_sorted hp hx hy

/-- Roots of a monic split polynomial are uniquely ordered. -/
theorem spectrum_unique {N : Nat} {A : Adj N} {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum A ys) : xs = ys := by
  exact ordered_roots_unique hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)

/-- Permutation similarity preserves the characteristic polynomial. -/
theorem iso_spectrum {N : Nat} {A B : Adj N} {xs ys : List ℝ}
    (h : Iso A B) (hx : IsSpectrum A xs) (hy : IsSpectrum B ys) : xs = ys := by
  obtain ⟨e, he⟩ := h
  have hm : Matrix.reindex e.symm e.symm (adjMatrix B) = adjMatrix A := by
    ext i j
    change (if B (e i) (e j) then (1 : ℝ) else 0) = (if A i j then 1 else 0)
    rw [he i j]
  have hc : (adjMatrix A).charpoly = (adjMatrix B).charpoly := by
    rw [← hm]
    exact Matrix.charpoly_reindex e.symm (adjMatrix B)
  exact ordered_roots_unique hx.2.1 hy.2.1 (hx.2.2.trans (hc.trans hy.2.2.symm))

def groupOf : List Nat → Nat → Nat
  | [], _ => 0
  | a::as, i => if i < a then 0 else 1 + groupOf as (i-a)

def blockGraph (N : Nat) (sizes : List Nat) (edges : List (Nat × Nat)) : Adj N :=
  fun i j =>
    let u := groupOf sizes i.val
    let v := groupOf sizes j.val
    decide ((min u v, max u v) ∈ edges)

def triEdges : List (Nat × Nat) := [(0,1),(0,2),(1,2)]
def pawEdges : List (Nat × Nat) := triEdges ++ [(0,3)]
def bullEdges : List (Nat × Nat) := pawEdges ++ [(1,4)]

def balanced (n : Nat) : Adj (3*n) := blockGraph (3*n) [n,n,n] triEdges

def H (n : Nat) : Adj (3*n) := blockGraph (3*n) [n-1,n,n,1] pawEdges

theorem block_simple (N : Nat) (sizes : List Nat) (edges : List (Nat × Nat))
    (h : ∀ u, (u,u) ∉ edges) : IsSimple (blockGraph N sizes edges) := by
  constructor
  · intro i j
    simp only [blockGraph, min_comm, max_comm]
  · intro i
    simpa [blockGraph] using h (groupOf sizes i.val)

theorem balanced_simple (n : Nat) : IsSimple (balanced n) := by
  apply block_simple
  intro u hu
  simp [triEdges] at hu <;> omega

theorem H_simple (n : Nat) : IsSimple (H n) := by
  apply block_simple
  intro u hu
  simp [pawEdges, triEdges] at hu <;> omega

noncomputable def targetSpectrum (n : Nat) : List ℝ :=
  [2*(n : ℝ)] ++ List.replicate (3*n-3) 0 ++ [-(n : ℝ),-(n : ℝ)]

inductive Metric where
  | l1 | sqL2
  deriving DecidableEq, Repr

noncomputable def distance (p : Metric) (xs ys : List ℝ) : ℝ :=
  ((xs.zipWith (fun x y => match p with
      | .l1 => |x-y|
      | .sqL2 => (x-y)^2) ys)).sum

noncomputable def dist (n : Nat) (p : Metric) (xs : List ℝ) : ℝ :=
  distance p (targetSpectrum n) xs

noncomputable def cutoff : Metric → ℝ
  | .l1 => 11/9
  | .sqL2 => 7/12

noncomputable def rankOfSpectrum (xs : List ℝ) : Nat := by
  classical
  exact (xs.filter fun x => decide (x ≠ 0)).length

inductive Shape where
  | tri (a b c : Nat)
  | paw (a b c d : Nat)
  | bull (a b c d e : Nat)
  deriving DecidableEq, Repr

def Shape.graph (N : Nat) : Shape → Adj N
  | .tri a b c => blockGraph N [a,b,c] triEdges
  | .paw a b c d => blockGraph N [a,b,c,d] pawEdges
  | .bull a b c d e => blockGraph N [a,b,c,d,e] bullEdges

def Shape.poly : Shape → List Int
  | .tri a b c => Cert.tri a b c
  | .paw a b c d => Cert.paw a b c d
  | .bull a b c d e => Cert.bull a b c d e

def Shape.valid (n : Nat) : Shape → Prop
  | .tri a b c => 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=3*n ∧ a≤b ∧ b≤c
  | .paw a b c d => 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a+b+c+d=3*n ∧ b≤c
  | .bull a b c d e => 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧
      a+b+c+d+e=3*n ∧ (a<b ∨ (a=b ∧ d≤e))

/-- Remaining shapes after exclusions for n >= 5 and n >= 7. -/
def Shape.reduced (n : Nat) : Shape → Prop
  | .tri a b c => n<5 ∧ (a,b,c) ≠ (n,n,n)
  | .paw a b c d => (n<7 ∨ d=1) ∧ (a,b,c,d) ≠ (n-1,n,n,1)
  | .bull _ _ _ _ _ => n<7

/-- All offsets in the uniform certificate, expressed without Nat subtraction. -/
def Shape.boundedOffsets (n : Nat) : Shape → Prop
  | .paw a b c d => d=1 ∧
      -9 ≤ (a : Int)-(n : Int) ∧ (a : Int)-(n : Int) ≤ 4 ∧
      -9 ≤ (b : Int)-(n : Int) ∧ (b : Int)-(n : Int) ≤ 4 ∧
      -9 ≤ (c : Int)-(n : Int) ∧ (c : Int)-(n : Int) ≤ 4
  | _ => False

/-- Polynomial represented by a descending integer coefficient list. -/
noncomputable def intPoly (p : List Int) : Polynomial ℝ :=
  ((p.zipIdx).map fun (a,i) =>
    Polynomial.C (a : ℝ) * Polynomial.X^(p.length-1-i)).sum

def RootsOf (p : List Int) (xs : List ℝ) : Prop :=
  xs.length+1 = p.length ∧ xs.Pairwise (· ≥ ·) ∧ rootProduct xs = intPoly p

end Conjecture20
