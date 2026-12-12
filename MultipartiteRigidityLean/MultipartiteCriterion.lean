import MultipartiteRigidityLean.Model

/-! A short combinatorial proof of the three-obstruction criterion.
On nonisolated vertices, failure of transitivity of nonadjacency already
exhibits a four-vertex obstruction, without a shortest-path argument. -/
namespace MultipartiteRigidityLean

def obstruction (a b : Bool) (i j : Fin 4) : Bool :=
  match i.val,j.val with
  | 0,1 | 1,0 | 2,3 | 3,2 => true
  | 0,3 | 3,0 => a
  | 1,3 | 3,1 => b
  | _,_ => false

/-- The four parameter pairs give 2K₂, either labeling of P₄, and the paw. -/
def HasObstruction {V : Type} (A : Adj V) : Prop :=
  ∃ a b, ∃ f : Fin 4 → V, Function.Injective f ∧
    ∀ i j, A (f i) (f j) = obstruction a b i j

def Active {V : Type} (A : Adj V) (x : V) : Prop :=
  ∃ y, A x y = true

theorem obstruction_of_fork {V : Type} (A : Adj V) (hA : IsSimple A)
    (x z y w : V) (hxz : A x z = true) (hyw : A y w = true)
    (hxy : A x y = false) (hyz : A y z = false) : HasObstruction A := by
  have hxzr : A z x = true := (hA.1 z x).trans hxz
  have hywr : A w y = true := (hA.1 w y).trans hyw
  have hxyr : A y x = false := (hA.1 y x).trans hxy
  have hyzr : A z y = false := (hA.1 z y).trans hyz
  have h01 : x ≠ z := by intro h; subst z; simpa [hA.2] using hxz
  have h02 : x ≠ y := by intro h; subst y; simp [hxz] at hyz
  have h03 : x ≠ w := by intro h; subst w; simp [hxyr] at hyw
  have h12 : z ≠ y := by intro h; subst y; simp [hxz] at hxy
  have h13 : z ≠ w := by intro h; subst w; simp [hyz] at hyw
  have h23 : y ≠ w := by intro h; subst w; simpa [hA.2] using hyw
  let f : Fin 4 → V := ![x,z,y,w]
  refine ⟨A x w,A z w,f,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [f, h01,h02,h03,h12,h13,h23,Ne.symm h01,Ne.symm h02,
        Ne.symm h03,Ne.symm h12,Ne.symm h13,Ne.symm h23]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,obstruction,hA.2,hxz,hxzr,hyw,hywr,hxy,hxyr,hyz,hyzr,hA.1 w x,hA.1 w z]

theorem nonadj_trans_active {V : Type} (A : Adj V) (hA : IsSimple A)
    (hfree : ¬ HasObstruction A) {x y z : V} (hy : Active A y)
    (hxy : A x y = false) (hyz : A y z = false) :
    A x z = false := by
  cases hxz : A x z with
  | false => rfl
  | true =>
    obtain ⟨w,hw⟩ := hy
    exact (hfree (obstruction_of_fork A hA x z y w hxz hw hxy hyz)).elim

def activeParts {V : Type} (A : Adj V) (hA : IsSimple A)
    (hfree : ¬ HasObstruction A) : Setoid {x : V // Active A x} where
  r x y := A x.val y.val = false
  iseqv :=
    ⟨fun x => hA.2 x.val,
      fun h => (hA.1 _ _).trans h,
      fun {_ y _} h₁ h₂ => nonadj_trans_active A hA hfree y.property h₁ h₂⟩

/-- Nonisolated vertices are complete multipartite, with the parts given by
the quotient of nonadjacency. The remaining vertices are isolated. -/
theorem active_adj_iff_part_ne {V : Type} (A : Adj V) (hA : IsSimple A)
    (hfree : ¬ HasObstruction A) (x y : {x : V // Active A x}) :
    A x.val y.val = true ↔ Quotient.mk (activeParts A hA hfree) x ≠ Quotient.mk _ y := by
  constructor
  · intro h hq
    have hz : A x.val y.val = false := Quotient.exact hq
    rw [h] at hz
    contradiction
  · intro h
    by_contra! hn
    have hz : A x.val y.val = false := by cases he : A x.val y.val <;> simp_all
    exact h (Quotient.sound hz)

theorem inactive_isolated {V : Type} (A : Adj V) {x : V} (hx : ¬ Active A x) (y : V) :
    A x y = false := by
  cases he : A x y
  · rfl
  · exact (hx ⟨y,he⟩).elim

end MultipartiteRigidityLean
