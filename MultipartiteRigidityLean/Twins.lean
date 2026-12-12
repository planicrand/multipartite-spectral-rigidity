import MultipartiteRigidityLean.Model

namespace MultipartiteRigidityLean

def Twins {V : Type} (A : Adj V) (i j : V) : Prop := A i = A j

theorem twins_nonadjacent {V : Type} (A : Adj V) (hA : IsSimple A)
    {i j : V} (h : Twins A i j) : A i j = false := by
  change A i = A j at h
  rw [congrFun h j, hA.2]

theorem twins_uniform {V : Type} (A : Adj V) (hA : IsSimple A)
    {i i' j j' : V} (hi : Twins A i i') (hj : Twins A j j') :
    A i j = A i' j' := by
  change A i = A i' at hi
  change A j = A j' at hj
  calc
    A i j = A i' j := congrFun hi j
    _ = A j i' := hA.1 _ _
    _ = A j' i' := congrFun hj i'
    _ = A i' j' := hA.1 _ _

/-- Number of distinct binary rows, given a set of columns determining every
row. The rank-to-determining-columns bridge is separate. -/
theorem distinct_rows_le_pow {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (A : V → W → Bool) (s : Finset W)
    (determines : ∀ i j, (∀ w ∈ s, A i w = A j w) → A i = A j) :
    (Finset.univ.image A).card ≤ 2^s.card := by
  classical
  let f : {a : W → Bool // a ∈ Finset.univ.image A} → (s → Bool) :=
    fun a w => a.val w.val
  have hf : Function.Injective f := by
    intro a b he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a.property
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp b.property
    apply Subtype.ext
    rw [← hi, ← hj]
    apply determines
    intro w hw
    have hh := congrFun he ⟨w,hw⟩
    change a.val w = b.val w at hh
    rwa [hi,hj]
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at h
  exact h

end MultipartiteRigidityLean
