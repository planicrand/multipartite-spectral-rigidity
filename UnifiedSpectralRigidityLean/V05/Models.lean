import MultipartiteRigidityLean.Model

/-! New graph families, using the actual v0.3 adjacency and template models. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators

/-- Moving one vertex from part i to part j, i ≠ j. -/
def imbalanced (r : ℕ) (i j : Fin r) : Template r where
  offset a := (if a = j then 1 else 0) - (if a = i then 1 else 0)
  exc := 0
  offset_sum := by simp [Finset.sum_sub_distrib]
  incidence _ x := Fin.elim0 x
  exceptional x _ := Fin.elim0 x
  exceptional_simple := ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩

/-- The core has a deficit of one in part i; the exceptional vertex is isolated. -/
def isolated (r : ℕ) (i : Fin r) : Template r :=
  { spare r i with incidence := fun _ _ => false }

/-- The same core with a universal exceptional vertex. -/
def universal (r : ℕ) (i : Fin r) : Template r :=
  { spare r i with incidence := fun _ _ => true }

/-- A symmetric edit of the single unordered pair {p,q}. -/
def edit {V : Type} [DecidableEq V] (A : Adj V) (p q : V) (b : Bool) : Adj V :=
  fun x y => if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then b else A x y

theorem edit_simple {V : Type} [DecidableEq V] {A : Adj V} (hA : IsSimple A)
    {p q : V} (hpq : p ≠ q) (b : Bool) : IsSimple (edit A p q b) := by
  constructor
  · intro x y
    have h : ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ↔
        ((y = p ∧ x = q) ∨ (y = q ∧ x = p)) := by tauto
    simp only [edit, h, hA.1 x y]
  · intro x
    have h : ¬ ((x = p ∧ x = q) ∨ (x = q ∧ x = p)) := by
      rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact hpq (h₁.symm.trans h₂)
      · exact hpq (h₂.symm.trans h₁)
    simp [edit, h, hA.2 x]

def edgeMinus (r n : ℕ) (p q : Fin r × Fin n) : Adj (Fin r × Fin n) :=
  edit (balanced r n) p q false

def edgePlus (r n : ℕ) (p q : Fin r × Fin n) : Adj (Fin r × Fin n) :=
  edit (balanced r n) p q true

theorem edgeMinus_simple {r n : ℕ} {p q : Fin r × Fin n} (h : p.1 ≠ q.1) :
    IsSimple (edgeMinus r n p q) :=
  edit_simple (balanced_simple r n) (fun e => h (congrArg Prod.fst e)) false

theorem edgePlus_simple {r n : ℕ} {p q : Fin r × Fin n} (h : p ≠ q) :
    IsSimple (edgePlus r n p q) := edit_simple (balanced_simple r n) h true

def IsH {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ i : Fin r, Iso G (graph (spare r i) n)

def IsI {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ i j : Fin r, i ≠ j ∧ Iso G (graph (imbalanced r i j) n)

def IsZ {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ i : Fin r, Iso G (graph (isolated r i) n)

def IsU {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ i : Fin r, Iso G (graph (universal r i) n)

def IsMinus {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ p q : Fin r × Fin n, p.1 ≠ q.1 ∧ Iso G (edgeMinus r n p q)

def IsPlus {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  ∃ p q : Fin r × Fin n, p.1 = q.1 ∧ p ≠ q ∧ Iso G (edgePlus r n p q)

def SixFamilies {V : Type} (r n : ℕ) (G : Adj V) : Prop :=
  Iso G (balanced r n) ∨ IsH r n G ∨ IsI r n G ∨ IsZ r n G ∨ IsU r n G ∨
    IsMinus r n G ∨ IsPlus r n G

end UnifiedSpectralRigidityLean.V05
