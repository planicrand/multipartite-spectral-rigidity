import MultipartiteRigidityLean.ColumnBasis

namespace MultipartiteRigidityLean
open scoped BigOperators

noncomputable def rowClasses {N : ℕ} (A : Adj (Fin N)) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.image A

noncomputable def rowFiber {N : ℕ} (A : Adj (Fin N)) (w : Fin N → Bool) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => A v = w)

theorem mem_rowFiber {N : ℕ} (A : Adj (Fin N)) (w : Fin N → Bool) (v : Fin N) :
    v ∈ rowFiber A w ↔ A v = w := by
  classical
  simp [rowFiber]

theorem rowClasses_own {N : ℕ} (A : Adj (Fin N)) (v : Fin N) : A v ∈ rowClasses A := by
  classical
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

noncomputable def smallRows {N : ℕ} (A : Adj (Fin N)) (L : ℕ) : Finset (Fin N → Bool) :=
  (rowClasses A).filter (fun w => (rowFiber A w).card < L)

noncomputable def smallVertices {N : ℕ} (A : Adj (Fin N)) (L : ℕ) : Finset (Fin N) :=
  (smallRows A L).biUnion (rowFiber A)

theorem mem_smallVertices {N : ℕ} (A : Adj (Fin N)) (L : ℕ) (v : Fin N) :
    v ∈ smallVertices A L ↔ (rowFiber A (A v)).card < L := by
  classical
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_biUnion.mp h
    have hh : A v = w := (mem_rowFiber A w v).mp he
    subst w
    exact (Finset.mem_filter.mp hw).2
  · intro h
    exact Finset.mem_biUnion.mpr ⟨A v, Finset.mem_filter.mpr ⟨rowClasses_own A v,h⟩,
      (mem_rowFiber A (A v) v).mpr rfl⟩

-- Exactly the deletion budget in the paper's large-class construction.
theorem smallVertices_card_le {N : ℕ} (A : Adj (Fin N)) (L : ℕ) :
    (smallVertices A L).card ≤ 2^(matrix A).rank*(L-1) := by
  classical
  have hc : (smallRows A L).card ≤ 2^(matrix A).rank :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (distinct_adj_rows_le_rank A)
  calc
    _ ≤ ∑ w ∈ smallRows A L, (rowFiber A w).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ smallRows A L, (L-1) := by
      apply Finset.sum_le_sum
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      omega
    _ = (smallRows A L).card*(L-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end MultipartiteRigidityLean
