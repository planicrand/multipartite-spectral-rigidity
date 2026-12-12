import Conjecture20.CharpolyEval
import Conjecture20.CliqueBound
import Conjecture20.PatternTable
import Conjecture20.FiberBlocks

/-! Anchor extensions and exact finite local classification. All the local
certificates use actual principal determinants, not assumed graph shapes. -/
namespace Conjecture20.Classification
open scoped BigOperators Matrix
open PatternTable
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def complete (k : Nat) : Adj k := fun i j => decide (i≠j)
def tri : Adj 3 := complete 3
def paw : Adj 4 := !![false,true,true,true;true,false,true,false;true,true,false,false;true,false,false,false]

def appendOne {α : Type*} {k : Nat} (f : Fin k → α) (x : α) : Fin (k+1) → α :=
  fun i => if h : i.val<k then f ⟨i.val,h⟩ else x

def one {k : Nat} (B : Adj k) (v : Pattern k) : Adj (k+1) := fun i j =>
  if hi : i.val<k then
    if hj : j.val<k then B ⟨i.val,hi⟩ ⟨j.val,hj⟩ else v ⟨i.val,hi⟩
  else if hj : j.val<k then v ⟨j.val,hj⟩ else false

def two {k : Nat} (B : Adj k) (v w : Pattern k) (b : Bool) : Adj (k+2) :=
  one (one B v) (appendOne w b)

def neighborPattern {N k : Nat} (A : Adj N) (f : Fin k → Fin N) (x : Fin N) : Pattern k := fun i => A (f i) x

theorem induced_one {N k : Nat} (A : Adj N) (hA : IsSimple A) (f : Fin k → Fin N) (x : Fin N) :
    induced A (appendOne f x) = one (induced A f) (neighborPattern A f x) := by
  funext i j
  by_cases hi : i.val<k <;> by_cases hj : j.val<k <;>
    simp [induced,appendOne,one,neighborPattern,hi,hj,hA.1 x _,hA.2]

theorem induced_two {N k : Nat} (A : Adj N) (hA : IsSimple A) (f : Fin k → Fin N) (x y : Fin N) :
    induced A (appendOne (appendOne f x) y) = two (induced A f) (neighborPattern A f x) (neighborPattern A f y) (A x y) := by
  rw [induced_one A hA,induced_one A hA]
  unfold two
  have he : neighborPattern A (appendOne f x) y = appendOne (neighborPattern A f y) (A x y) := by
    funext i; by_cases hi : i.val<k <;> simp [neighborPattern,appendOne,hi]
  rw [he]

private theorem eval_desc (f : Nat → Int) (k : Nat) :
    (intPoly (Direct.descending f (k+1))).eval 0 = (f 0 : ℝ) := by
  induction k with
  | zero => simp [Direct.descending,Direct.intPoly_cons',intPoly]
  | succ k ih => rw [Direct.descending,Direct.intPoly_cons',Direct.descending_length]; simp [ih]

theorem coeff_zero_of_singular {N k : Nat} (A : Adj N) (hA : IsSimple A) (f : Fin k → Fin N)
    (h : (PrincipalSchur.principal (adjMatrix A) f).det=0) : Direct.coefficient (induced A f) 0=0 := by
  have he := eval_desc (Direct.coefficient (induced A f)) k
  change (intPoly (Direct.coeffs (induced A f))).eval 0 = _ at he
  rw [Direct.polynomial_sound _ (induced_simple A hA f)] at he
  have hd : (adjMatrix (induced A f)).det=0 := h
  have hz : ((adjMatrix (induced A f)).charpoly).eval 0=0 := by
    simp [Matrix.eval_charpoly,Matrix.det_neg,hd]
  rw [hz] at he
  exact_mod_cast he.symm

theorem singular_of_coeff_zero {N k : Nat} (A : Adj N) (hA : IsSimple A) (f : Fin k → Fin N)
    (h : Direct.coefficient (induced A f) 0=0) : (PrincipalSchur.principal (adjMatrix A) f).det=0 := by
  have he := eval_desc (Direct.coefficient (induced A f)) k
  change (intPoly (Direct.coeffs (induced A f))).eval 0 = _ at he
  rw [Direct.polynomial_sound _ (induced_simple A hA f),h] at he
  simpa [Matrix.eval_charpoly,Matrix.det_neg,PrincipalSchur.principal,adjMatrix,induced] using he

-- These finite certificates include repeated-vertex extensions; no
-- injectivity assumption is required for the determinant constraints.
theorem tri_single : ∀ v : Pattern 3, Direct.coefficient (one tri v) 0=0 ↔ ∃ i : Fin 4, v=triPat i := by native_decide

theorem tri_pair : ∀ i j : Fin 4, ∀ b : Bool,
    Direct.coefficient (two tri (triPat i) (triPat j) b) 0=0 → b=triEdge i j := by native_decide

theorem paw_single : ∀ v : Pattern 4, Direct.coefficient (one paw v) 0=0 ↔ ∃ i : Fin 9, v=pawPat i := by native_decide

theorem paw_pair : ∀ i j : Fin 9, ∀ b : Bool,
    retained i=true → retained j=true → Direct.coefficient (two paw (pawPat i) (pawPat j) b) 0=0 → b=pawEdge i j := by native_decide

theorem pivot : ∀ v : Pattern 3, Direct.coefficient (one tri v) 0≠0 →
    one tri v=k4 ∨ ∃ e : Equiv.Perm (Fin 4), ∀ i j, one tri v (e i) (e j)=paw i j := by native_decide

theorem tri_rows : ∀ i : Fin 3, tri i = triPat ⟨i.val,by omega⟩ := by native_decide

theorem paw_rows : ∀ i : Fin 4, paw i = pawPat ⟨i.val,by omega⟩ := by native_decide

theorem bad1 : one paw (pawPat 6)=badSingle₁ := by native_decide
theorem bad2 : one paw (pawPat 7)=badSingle₂ := by native_decide
theorem badpair : two paw (pawPat 4) (pawPat 5) true=badDouble := by native_decide
theorem bad1_inj : Function.Injective badSingle₁ := by native_decide
theorem bad2_inj : Function.Injective badSingle₂ := by native_decide
theorem badpair_inj : Function.Injective badDouble := by native_decide
theorem k4_inj : Function.Injective k4 := by native_decide
theorem paw_inj : Function.Injective paw := by native_decide
theorem tri_inj : Function.Injective tri := by native_decide
theorem tri_isol : ∀ j, triEdge 3 j=false := by native_decide
theorem paw_isol : ∀ j, pawEdge 8 j=false := by native_decide
theorem leaf_edge : pawEdge 4 5=true := by native_decide
theorem tri_nonzero_labels : ∀ j : Fin 4, j≠3 → j=0 ∨ j=1 ∨ j=2 := by native_decide
theorem paw_nonzero_labels : ∀ j : Fin 9, retained j=true → j≠8 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by native_decide

theorem injective_of_rows {N k : Nat} (A : Adj N) (f : Fin k → Fin N) (B : Adj k)
    (he : induced A f=B) (hB : Function.Injective B) : Function.Injective f := by
  intro i j hij
  apply hB
  funext l
  rw [← he]
  exact congrArg (fun x => A x (f l)) hij

/-- Any clique of order ≥ k supplies a labelled induced complete graph. -/
theorem clique_card {N k : Nat} (A : Adj N) (hA : IsSimple A) (hk : 0<k)
    (hex : ∀ f : Fin k → Fin N, Function.Injective f → induced A f≠complete k)
    (s : Finset (Fin N)) (hc : CliqueBound.Clique A s) : s.card≤k-1 := by
  classical
  by_contra hn
  have hcard : k≤s.card := by omega
  let e : Fin s.card ≃ {i : Fin N // i∈s} := Fintype.equivOfCardEq (by simp)
  let f : Fin k → Fin N := fun i => (e (Fin.castLE hcard i)).val
  have hf : Function.Injective f := by
    intro i j hij
    have h' : e (Fin.castLE hcard i)=e (Fin.castLE hcard j) := Subtype.ext hij
    exact Fin.ext (congrArg (fun u : Fin s.card => u.val) (e.injective h'))
  apply hex f hf
  funext i j
  by_cases hij : i=j
  · subst j; simp [induced,complete,hA.2]
  · have hne : f i≠f j := fun h => hij (hf h)
    exact (hc (f i) (e _).property (f j) (e _).property hne).trans (by simp [complete,hij])

theorem count_nonisolated_le {N : Nat} (A : Adj N) :
    (Finset.univ.filter fun i : Fin N => ∃ j, A i j=true).card≤N := by
  classical
  simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin N => ∃ j,A i j=true) Finset.univ)

theorem count_nonisolated_lt {N : Nat} (A : Adj N) (i : Fin N) (hi : ∀ j,A i j=false) :
    (Finset.univ.filter fun i : Fin N => ∃ j, A i j=true).card≤N-1 := by
  classical
  have hs : (Finset.univ.filter fun i : Fin N => ∃ j,A i j=true) ⊆ Finset.univ.erase i := by
    intro v hv
    have he := Finset.mem_filter.mp hv
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro h; subst v; obtain ⟨j,hj⟩ := he.2; simp [hi j] at hj
  have hh := Finset.card_le_card hs
  simpa using hh

/-- Generic relabelling by an explicit order of the nonempty fibres. -/
noncomputable def sizeOf {N m : Nat} (g : Fin N → Fin m) (j : Fin m) : Nat :=
  Fintype.card {v : Fin N // g v=j}

theorem ordered_blocks {N m k : Nat} (A : Adj N) (g : Fin N → Fin m) (E : Fin m → Fin m → Bool)
    (o : Fin k → Fin m) (ho : Function.Injective o) (cover : ∀ v, ∃ j, o j=g v)
    (full : ∀ j, ∃ v, g v=o j) (ha : ∀ i j,A i j=E (g i) (g j))
    (edges : List (Nat×Nat)) (hedge : ∀ i j,E (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈edges)) :
    let sizes := List.ofFn (sizeOf g ∘ o)
    (∀ j : Fin k, 0<sizes[j.val]!) ∧ sizes.sum=N ∧ Iso A (blockGraph N sizes edges) := by
  classical
  let h : Fin N → Fin k := fun v => Classical.choose (cover v)
  have hh (v : Fin N) : o (h v)=g v := Classical.choose_spec (cover v)
  have hsur : Function.Surjective h := by
    intro j; obtain ⟨v,hv⟩ := full j
    exact ⟨v,ho ((hh v).trans hv)⟩
  have hcard (j : Fin k) : sizeOf g (o j)=Fintype.card {v : Fin N // h v=j} := by
    let e : {v : Fin N // g v=o j} ≃ {v : Fin N // h v=j} :=
      { toFun := fun v => ⟨v.val,ho ((hh v.val).trans v.property)⟩
        invFun := fun v => ⟨v.val,(hh v.val).symm.trans (congrArg o v.property)⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun v => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hsz : List.ofFn (sizeOf g ∘ o)=fiberSizes h := by
    unfold fiberSizes
    congr 1
    funext j
    exact hcard j
  dsimp only
  rw [hsz]
  refine ⟨fiberSizes_positive h hsur, fiberSizes_sum h, iso_of_labels A h edges ?_⟩
  intro i j
  rw [ha,← hh i,← hh j,hedge]

/-- Normalize the nonempty fibres under template automorphisms. -/
theorem build_tri (n : Nat) (A : Adj (3*n)) (g : Fin (3*n) → Fin 4)
    (ha : ∀ i j,A i j=triEdge (g i) (g j))
    (hcover : ∀ v, let j := g v; j = 0 ∨ j = 1 ∨ j = 2)
    (hfull : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ v,g v=j) :
    ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
  classical
  have make0 (hord : sizeOf g 0 ≤ sizeOf g 1 ∧ sizeOf g 1 ≤ sizeOf g 2) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![0,1,2]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 1,sizeOf g 2] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 1 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 2 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 0) (sizeOf g 1) (sizeOf g 2),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make1 (hord : sizeOf g 0 ≤ sizeOf g 2 ∧ sizeOf g 2 ≤ sizeOf g 1) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![0,2,1]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 2,sizeOf g 1] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 2 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 1 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 0) (sizeOf g 2) (sizeOf g 1),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make2 (hord : sizeOf g 1 ≤ sizeOf g 0 ∧ sizeOf g 0 ≤ sizeOf g 2) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![1,0,2]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 1,sizeOf g 0,sizeOf g 2] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 1 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 0 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 2 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 1) (sizeOf g 0) (sizeOf g 2),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make3 (hord : sizeOf g 1 ≤ sizeOf g 2 ∧ sizeOf g 2 ≤ sizeOf g 0) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![1,2,0]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 1,sizeOf g 2,sizeOf g 0] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 1 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 2 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 0 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 1) (sizeOf g 2) (sizeOf g 0),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make4 (hord : sizeOf g 2 ≤ sizeOf g 0 ∧ sizeOf g 0 ≤ sizeOf g 1) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![2,0,1]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 2,sizeOf g 0,sizeOf g 1] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 2 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 0 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 1 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 2) (sizeOf g 0) (sizeOf g 1),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make5 (hord : sizeOf g 2 ≤ sizeOf g 1 ∧ sizeOf g 1 ≤ sizeOf g 0) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 3 → Fin 4 := ![2,1,0]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 4, (j = 0 ∨ j = 1 ∨ j = 2) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 3, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 := by native_decide
    have hed : ∀ i j,triEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈triEdges) := by native_decide
    have hb := ordered_blocks A g triEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha triEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 2,sizeOf g 1,sizeOf g 0] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 3)
    change 0 < sizeOf g 2 at hp0
    have hp1 := hb.1 (1 : Fin 3)
    change 0 < sizeOf g 1 at hp1
    have hp2 := hb.1 (2 : Fin 3)
    change 0 < sizeOf g 0 at hp2
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.tri (sizeOf g 2) (sizeOf g 1) (sizeOf g 0),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  all_goals by_cases h01 : sizeOf g 0 ≤ sizeOf g 1
  all_goals by_cases h02 : sizeOf g 0 ≤ sizeOf g 2
  all_goals by_cases h12 : sizeOf g 1 ≤ sizeOf g 2
  all_goals first
    | exact make0 (by omega)
    | exact make1 (by omega)
    | exact make2 (by omega)
    | exact make3 (by omega)
    | exact make4 (by omega)
    | exact make5 (by omega)

/-- Normalize the nonempty fibres under template automorphisms. -/
theorem build_paw (n : Nat) (A : Adj (3*n)) (g : Fin (3*n) → Fin 9)
    (ha : ∀ i j,A i j=pawEdge (g i) (g j))
    (hcover : ∀ v, let j := g v; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)
    (hfull : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) → ∃ v,g v=j) :
    ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
  classical
  have make0 (hord : sizeOf g 1 ≤ sizeOf g 2) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 4 → Fin 9 := ![0,1,2,3]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 4, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈pawEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha pawEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 1,sizeOf g 2,sizeOf g 3] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 4)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 4)
    change 0 < sizeOf g 1 at hp1
    have hp2 := hb.1 (2 : Fin 4)
    change 0 < sizeOf g 2 at hp2
    have hp3 := hb.1 (3 : Fin 4)
    change 0 < sizeOf g 3 at hp3
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.paw (sizeOf g 0) (sizeOf g 1) (sizeOf g 2) (sizeOf g 3),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make1 (hord : sizeOf g 2 ≤ sizeOf g 1) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 4 → Fin 9 := ![0,2,1,3]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 4, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈pawEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha pawEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 2,sizeOf g 1,sizeOf g 3] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 4)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 4)
    change 0 < sizeOf g 2 at hp1
    have hp2 := hb.1 (2 : Fin 4)
    change 0 < sizeOf g 1 at hp2
    have hp3 := hb.1 (3 : Fin 4)
    change 0 < sizeOf g 3 at hp3
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.paw (sizeOf g 0) (sizeOf g 2) (sizeOf g 1) (sizeOf g 3),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  all_goals by_cases h12 : sizeOf g 1 ≤ sizeOf g 2
  all_goals first
    | exact make0 (by omega)
    | exact make1 (by omega)

/-- Normalize the nonempty fibres under template automorphisms. -/
theorem build_bull4 (n : Nat) (A : Adj (3*n)) (g : Fin (3*n) → Fin 9)
    (ha : ∀ i j,A i j=pawEdge (g i) (g j))
    (hcover : ∀ v, let j := g v; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    (hfull : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → ∃ v,g v=j) :
    ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
  classical
  have make0 (hord : sizeOf g 0 < sizeOf g 1 ∨ (sizeOf g 0 = sizeOf g 1 ∧ sizeOf g 3 ≤ sizeOf g 4)) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 5 → Fin 9 := ![0,1,2,3,4]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 5, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈bullEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha bullEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 1,sizeOf g 2,sizeOf g 3,sizeOf g 4] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 5)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 5)
    change 0 < sizeOf g 1 at hp1
    have hp2 := hb.1 (2 : Fin 5)
    change 0 < sizeOf g 2 at hp2
    have hp3 := hb.1 (3 : Fin 5)
    change 0 < sizeOf g 3 at hp3
    have hp4 := hb.1 (4 : Fin 5)
    change 0 < sizeOf g 4 at hp4
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.bull (sizeOf g 0) (sizeOf g 1) (sizeOf g 2) (sizeOf g 3) (sizeOf g 4),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make1 (hord : sizeOf g 1 < sizeOf g 0 ∨ (sizeOf g 1 = sizeOf g 0 ∧ sizeOf g 4 ≤ sizeOf g 3)) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 5 → Fin 9 := ![1,0,2,4,3]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 5, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈bullEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha bullEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 1,sizeOf g 0,sizeOf g 2,sizeOf g 4,sizeOf g 3] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 5)
    change 0 < sizeOf g 1 at hp0
    have hp1 := hb.1 (1 : Fin 5)
    change 0 < sizeOf g 0 at hp1
    have hp2 := hb.1 (2 : Fin 5)
    change 0 < sizeOf g 2 at hp2
    have hp3 := hb.1 (3 : Fin 5)
    change 0 < sizeOf g 4 at hp3
    have hp4 := hb.1 (4 : Fin 5)
    change 0 < sizeOf g 3 at hp4
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.bull (sizeOf g 1) (sizeOf g 0) (sizeOf g 2) (sizeOf g 4) (sizeOf g 3),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  all_goals by_cases h01 : sizeOf g 0 ≤ sizeOf g 1
  all_goals by_cases h10 : sizeOf g 1 ≤ sizeOf g 0
  all_goals by_cases h34 : sizeOf g 3 ≤ sizeOf g 4
  all_goals first
    | exact make0 (by omega)
    | exact make1 (by omega)

/-- Normalize the nonempty fibres under template automorphisms. -/
theorem build_bull5 (n : Nat) (A : Adj (3*n)) (g : Fin (3*n) → Fin 9)
    (ha : ∀ i j,A i j=pawEdge (g i) (g j))
    (hcover : ∀ v, let j := g v; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5)
    (hfull : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5) → ∃ v,g v=j) :
    ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
  classical
  have make0 (hord : sizeOf g 0 < sizeOf g 2 ∨ (sizeOf g 0 = sizeOf g 2 ∧ sizeOf g 3 ≤ sizeOf g 5)) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 5 → Fin 9 := ![0,2,1,3,5]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 5, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈bullEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha bullEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 0,sizeOf g 2,sizeOf g 1,sizeOf g 3,sizeOf g 5] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 5)
    change 0 < sizeOf g 0 at hp0
    have hp1 := hb.1 (1 : Fin 5)
    change 0 < sizeOf g 2 at hp1
    have hp2 := hb.1 (2 : Fin 5)
    change 0 < sizeOf g 1 at hp2
    have hp3 := hb.1 (3 : Fin 5)
    change 0 < sizeOf g 3 at hp3
    have hp4 := hb.1 (4 : Fin 5)
    change 0 < sizeOf g 5 at hp4
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.bull (sizeOf g 0) (sizeOf g 2) (sizeOf g 1) (sizeOf g 3) (sizeOf g 5),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  have make1 (hord : sizeOf g 2 < sizeOf g 0 ∨ (sizeOf g 2 = sizeOf g 0 ∧ sizeOf g 5 ≤ sizeOf g 3)) : ∃ s : Shape,s.valid n ∧ Iso A (s.graph (3*n)) := by
    let o : Fin 5 → Fin 9 := ![2,0,1,5,3]
    have hinj : Function.Injective o := by native_decide
    have hcov : ∀ j : Fin 9, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5) → ∃ i,o i=j := by native_decide
    have hactive : ∀ i : Fin 5, let j := o i; j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by native_decide
    have hed : ∀ i j,pawEdge (o i) (o j)=decide ((min i.val j.val,max i.val j.val)∈bullEdges) := by native_decide
    have hb := ordered_blocks A g pawEdge o hinj (fun v => hcov (g v) (hcover v))
      (fun j => hfull (o j) (hactive j)) ha bullEdges hed
    have hs : List.ofFn (sizeOf g ∘ o) = [sizeOf g 2,sizeOf g 0,sizeOf g 1,sizeOf g 5,sizeOf g 3] := by simp [List.ofFn_succ,Function.comp_def,o]
    simp only [hs] at hb
    have hp0 := hb.1 (0 : Fin 5)
    change 0 < sizeOf g 2 at hp0
    have hp1 := hb.1 (1 : Fin 5)
    change 0 < sizeOf g 0 at hp1
    have hp2 := hb.1 (2 : Fin 5)
    change 0 < sizeOf g 1 at hp2
    have hp3 := hb.1 (3 : Fin 5)
    change 0 < sizeOf g 5 at hp3
    have hp4 := hb.1 (4 : Fin 5)
    change 0 < sizeOf g 3 at hp4
    have ht := hb.2.1
    simp only [List.sum_cons,List.sum_nil,add_zero] at ht
    refine ⟨Shape.bull (sizeOf g 2) (sizeOf g 0) (sizeOf g 1) (sizeOf g 5) (sizeOf g 3),?_,hb.2.2⟩
    simp only [Shape.valid]
    omega
  all_goals by_cases h02 : sizeOf g 0 ≤ sizeOf g 2
  all_goals by_cases h20 : sizeOf g 2 ≤ sizeOf g 0
  all_goals by_cases h35 : sizeOf g 3 ≤ sizeOf g 5
  all_goals first
    | exact make0 (by omega)
    | exact make1 (by omega)

end Conjecture20.Classification
