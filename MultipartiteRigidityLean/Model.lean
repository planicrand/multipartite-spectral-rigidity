import MultipartiteRigidityLean.Scalar

/-! Model of the second paper, independent of the tripartite proof project. -/
namespace MultipartiteRigidityLean

open scoped BigOperators
open Filter

abbrev Adj (V : Type) := V → V → Bool

def IsSimple {V : Type} (A : Adj V) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false)

def Iso {V W : Type} (A : Adj V) (B : Adj W) : Prop :=
  ∃ e : V ≃ W, ∀ i j, A i j = B (e i) (e j)

def matrix {V : Type} (A : Adj V) : Matrix V V ℝ := fun i j => if A i j then 1 else 0

noncomputable def rootProduct (xs : List ℝ) : Polynomial ℝ :=
  (xs.map fun x => Polynomial.X - Polynomial.C x).prod

def IsSpectrum {V : Type} [Fintype V] [DecidableEq V] (A : Adj V) (xs : List ℝ) : Prop :=
  xs.length = Fintype.card V ∧ xs.Pairwise (· ≥ ·) ∧ rootProduct xs = (matrix A).charpoly

def l1 (xs ys : List ℝ) : ℝ := (List.zipWith (fun a b => |a-b|) xs ys).sum
def sqL2 (xs ys : List ℝ) : ℝ := (List.zipWith (fun a b => (a-b)^2) xs ys).sum

def balanced (r n : ℕ) : Adj (Fin r × Fin n) := fun i j => decide (i.1 ≠ j.1)

theorem balanced_simple (r n : ℕ) : IsSimple (balanced r n) := by
  constructor
  · intro i j
    simp [balanced,ne_comm]
  · intro i
    simp [balanced]

structure Template (r : ℕ) where
  offset : Fin r → ℤ
  exc : ℕ
  offset_sum : ∑ i, offset i = -(exc : ℤ)
  incidence : Fin r → Fin exc → Bool
  exceptional : Adj (Fin exc)
  exceptional_simple : IsSimple exceptional

def partSize {r : ℕ} (T : Template r) (n : ℕ) (i : Fin r) : ℕ :=
  ((n : ℤ) + T.offset i).toNat

abbrev Vertices {r : ℕ} (T : Template r) (n : ℕ) :=
  (Σ i : Fin r, Fin (partSize T n i)) ⊕ Fin T.exc

def graph {r : ℕ} (T : Template r) (n : ℕ) : Adj (Vertices T n)
  | .inl i, .inl j => decide (i.1 ≠ j.1)
  | .inl i, .inr j => T.incidence i.1 j
  | .inr i, .inl j => T.incidence j.1 i
  | .inr i, .inr j => T.exceptional i j

theorem graph_simple {r n : ℕ} (T : Template r) : IsSimple (graph T n) := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [graph, ne_comm, T.exceptional_simple.1]
  · intro i
    cases i <;> simp [graph,T.exceptional_simple.2]

theorem exists_positive_parts {r : ℕ} (T : Template r) :
    ∃ n₀, ∀ n ≥ n₀, ∀ i, 0 < partSize T n i := by
  refine ⟨1 + ∑ i, (T.offset i).natAbs, ?_⟩
  intro n hn i
  have hn' : (T.offset i).natAbs < n := by
    have hi : (T.offset i).natAbs ≤ ∑ j, (T.offset j).natAbs :=
      Finset.single_le_sum (f := fun j => (T.offset j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  unfold partSize
  omega

theorem card_vertices {r n : ℕ} (T : Template r)
    (hn : ∀ i, 0 ≤ (n : ℤ) + T.offset i) :
    Fintype.card (Vertices T n) = r*n := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h : ((∑ i, partSize T n i : ℕ) : ℤ) + (T.exc : ℤ) = (r : ℤ) * (n : ℤ) := by
    rw [Nat.cast_sum]
    simp only [partSize, Int.toNat_of_nonneg, hn, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, T.offset_sum]
    ring
  exact_mod_cast h

def spare (r : ℕ) (i : Fin r) : Template r where
  offset j := if j = i then -1 else 0
  exc := 1
  offset_sum := by simp
  incidence j _ := decide (j = i)
  exceptional _ _ := false
  exceptional_simple := ⟨by intros; rfl, by intros; rfl⟩

def UniformStabilityStatement : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ D : ℝ, 0 < D →
    ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∀ G : Adj (Fin (r*n)), IsSimple G →
    ∀ xs ys, IsSpectrum G xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 →
    ∃ T : Template r, T.exc ≤ C ∧ (∀ i, (T.offset i).natAbs ≤ C) ∧
      (∀ i, 0 < partSize T n i) ∧ Iso G (graph T n)

/-- The uniqueness part of the paper's main theorem, not a proved assertion here. -/
def EventualNearestStatement : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∃ n₀, ∀ n ≥ n₀,
    ∀ i : Fin r, ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) →
    ∀ (xs ys zs : List ℝ), IsSpectrum G xs → IsSpectrum (balanced r n) ys →
      IsSpectrum (graph (spare r i) n) zs →
    (l1 zs ys ≤ l1 xs ys ∧ (l1 zs ys = l1 xs ys ↔ Iso G (graph (spare r i) n))) ∧
    (sqL2 zs ys ≤ sqL2 xs ys ∧ (sqL2 zs ys = sqL2 xs ys ↔ Iso G (graph (spare r i) n)))

end MultipartiteRigidityLean
