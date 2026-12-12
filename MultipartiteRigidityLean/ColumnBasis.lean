import MultipartiteRigidityLean.Twins

/-! A basis of the column span supplies determining columns for binary rows. -/
namespace MultipartiteRigidityLean

open Set

theorem determining_columns_of_rank {V : Type} [Fintype V] [DecidableEq V] (A : Adj V) :
    ∃ s : Finset V, s.card ≤ (matrix A).rank ∧
      ∀ i j, (∀ v ∈ s, A i v = A j v) → A i = A j := by
  classical
  let M := matrix A
  let C := Set.range M.col
  obtain ⟨b,hb,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ C
  choose idx hidx using hb
  let s := Finset.univ.image idx
  refine ⟨s, ?_, ?_⟩
  · have hs := Finset.card_image_le (f := idx) (s := Finset.univ)
    change (Finset.univ.image idx).card ≤ _
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa [C,M] using hs
  · intro i j hij
    have hb_eq (k : Fin (Module.finrank ℝ (Submodule.span ℝ C))) :
        b k i = b k j := by
      rw [← hidx k]
      have h := hij (idx k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
      simp [Matrix.col,M,matrix,h]
    have span_eq (v : V → ℝ) (hv : v ∈ Submodule.span ℝ (Set.range b)) :
        v i = v j := by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k,rfl⟩ := hx
        exact hb_eq k
      | zero => rfl
      | add x y _ _ hx hy => simp [Pi.add_apply,hx,hy]
      | smul a x _ hx => simp [Pi.smul_apply,hx]
    funext v
    have hv : M.col v ∈ Submodule.span ℝ (Set.range b) := by
      rw [hspan]
      exact Submodule.subset_span ⟨v,rfl⟩
    have hh := span_eq _ hv
    change (if A i v then (1:ℝ) else 0) = (if A j v then 1 else 0) at hh
    cases h1 : A i v <;> cases h2 : A j v <;> simp_all

theorem distinct_adj_rows_le_rank {V : Type} [Fintype V] [DecidableEq V] (A : Adj V) :
    (Finset.univ.image A).card ≤ 2^(matrix A).rank := by
  classical
  obtain ⟨s,hs,hd⟩ := determining_columns_of_rank A
  exact (distinct_rows_le_pow A s hd).trans (Nat.pow_le_pow_right (by decide) hs)

end MultipartiteRigidityLean
