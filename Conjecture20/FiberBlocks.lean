import Conjecture20.ShapeQuotient

/-! Generic passage from a finite label map to a canonical block graph.
The final classification can use this instead of constructing a vertex
permutation separately for every graph template. -/
namespace Conjecture20
open scoped BigOperators
set_option maxHeartbeats 0

noncomputable def fiberSizes {N k : Nat} (g : Fin N → Fin k) : List Nat := by
  classical
  exact List.ofFn (fun j => Fintype.card {v : Fin N // g v = j})

theorem fiberSizes_length {N k : Nat} (g : Fin N → Fin k) :
    (fiberSizes g).length = k := by
  classical
  simp [fiberSizes]

theorem fiberSizes_sum {N k : Nat} (g : Fin N → Fin k) :
    (fiberSizes g).sum = N := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  simpa [fiberSizes,List.sum_ofFn,Fintype.card_sigma] using h

theorem fiberSizes_get {N k : Nat} (g : Fin N → Fin k) (j : Fin k) :
    (fiberSizes g)[j.val]! = Fintype.card {v : Fin N // g v = j} := by
  classical
  rw [getElem!_pos _ _ (by rw [fiberSizes_length]; exact j.isLt)]
  simp [fiberSizes]

theorem fiberSizes_positive {N k : Nat} (g : Fin N → Fin k)
    (hg : Function.Surjective g) (j : Fin k) : 0 < (fiberSizes g)[j.val]! := by
  classical
  rw [fiberSizes_get]
  obtain ⟨i,hi⟩ := hg j
  letI : Nonempty {v : Fin N // g v=j} := ⟨⟨i,hi⟩⟩
  exact Fintype.card_pos

/-- A specified family of fiber cardinalities yields an isomorphism to the
canonical contiguous blocks of those sizes. Empty fibers are allowed. -/
theorem iso_of_fiber_labels {N k : Nat} (A : Adj N) (g : Fin N → Fin k)
    (sizes : List Nat) (edges : List (Nat×Nat))
    (hsize : sizes.length=k) (htotal : sizes.sum=N)
    (hc : ∀ j : Fin k, Fintype.card {i : Fin N // g i=j} = sizes[j.val]!)
    (ha : ∀ i j, A i j = decide ((min (g i).val (g j).val,max (g i).val (g j).val) ∈ edges)) :
    Iso A (blockGraph N sizes edges) := by
  classical
  subst k
  subst N
  let g' : Fin sizes.sum → Fin sizes.length := fun i =>
    ⟨groupOf sizes i.val,ShapeQuotient.group_lt sizes i.val i.isLt⟩
  have hc' (j : Fin sizes.length) : Fintype.card {i : Fin sizes.sum // g' i=j} = sizes[j.val]! := by
    rw [Fintype.card_subtype]
    have he : (Finset.univ.filter fun i : Fin sizes.sum => g' i=j) =
        Finset.univ.filter (fun i : Fin sizes.sum => groupOf sizes i.val=j.val) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Fin.ext_iff
    rw [he, ShapeQuotient.group_count sizes j]
    exact (getElem!_pos sizes j.val j.isLt).symm
  let e (j : Fin sizes.length) : {i : Fin sizes.sum // g i=j} ≃
      {i : Fin sizes.sum // g' i=j} := Fintype.equivOfCardEq ((hc j).trans (hc' j).symm)
  let E : Fin sizes.sum ≃ Fin sizes.sum :=
    (Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g'))
  have hE (i : Fin sizes.sum) : g' (E i) = g i := by
    change g' ((e (g i) ⟨i,rfl⟩).val) = g i
    exact (e (g i) ⟨i,rfl⟩).property
  refine ⟨E,?_⟩
  intro i j
  rw [ha i j]
  change decide ((min (g i).val (g j).val,max (g i).val (g j).val) ∈ edges) =
      decide ((min (g' (E i)).val (g' (E j)).val,max (g' (E i)).val (g' (E j)).val) ∈ edges)
  rw [hE i,hE j]

/-- A convenient version using the cardinality list of the labels directly. -/
theorem iso_of_labels {N k : Nat} (A : Adj N) (g : Fin N → Fin k)
    (edges : List (Nat×Nat))
    (ha : ∀ i j, A i j = decide ((min (g i).val (g j).val,max (g i).val (g j).val) ∈ edges)) :
    Iso A (blockGraph N (fiberSizes g) edges) :=
  iso_of_fiber_labels A g (fiberSizes g) edges (fiberSizes_length g) (fiberSizes_sum g)
    (fun j => (fiberSizes_get g j).symm) ha

end Conjecture20
