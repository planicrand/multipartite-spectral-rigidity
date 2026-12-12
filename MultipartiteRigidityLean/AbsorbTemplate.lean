import MultipartiteRigidityLean.AbsorptionWitness

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix BigOperators

noncomputable def remainingEquiv {h : ℕ} (j : Fin h) :
    Fin (h-1) ≃ {k : Fin h // k ≠ j} := by
  classical
  apply (finCongr ?_).trans (Fintype.equivFin {k : Fin h // k ≠ j}).symm
  simp [Fintype.card_subtype_compl]

noncomputable def absorb {r : ℕ} (T : Template r) (i : Fin r) (j : Fin T.exc) : Template r where
  offset a := T.offset a + if a=i then 1 else 0
  exc := T.exc-1
  offset_sum := by
    simp only [Finset.sum_add_distrib,T.offset_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hj := j.isLt
    omega
  incidence a k := T.incidence a (remainingEquiv j k).val
  exceptional k l := T.exceptional (remainingEquiv j k).val (remainingEquiv j l).val
  exceptional_simple := ⟨fun _ _ => T.exceptional_simple.1 _ _,
    fun _ => T.exceptional_simple.2 _⟩

theorem absorb_partSize {r n : ℕ} (T : Template r) (i : Fin r) (j : Fin T.exc)
    (hpos : ∀ a, 0 < partSize T n a) (a : Fin r) :
    partSize (absorb T i j) n a = partSize T n a + if a=i then 1 else 0 := by
  have hh := hpos a
  unfold partSize at hh ⊢
  simp only [absorb]
  split <;> omega

theorem absorb_iso {r n : ℕ} (T : Template r) (i : Fin r) (j : Fin T.exc)
    (hpos : ∀ a, 0 < partSize T n a)
    (hi : ∀ a, T.incidence a j = decide (a≠i))
    (hj : ∀ l, T.exceptional j l = T.incidence i l) :
    Iso (graph T n) (graph (absorb T i j) n) := by
  classical
  let U := absorb T i j
  let E := remainingEquiv j
  have hsz (a : Fin r) : partSize U n a = partSize T n a + if a=i then 1 else 0 :=
    absorb_partSize T i j hpos a
  let large (a : Fin r) (k : Fin (partSize T n a)) : Fin (partSize U n a) :=
    ⟨k.val,by rw [hsz]; omega⟩
  let vnew : Fin (partSize U n i) := ⟨partSize T n i, by rw [hsz]; simp⟩
  let f : Vertices T n → Vertices U n := fun v =>
    match v with
    | .inl ⟨a,k⟩ => .inl ⟨a,large a k⟩
    | .inr l => if h : l=j then .inl ⟨i,vnew⟩ else .inr (E.symm ⟨l,h⟩)
  have hnew : ∀ k : Fin (partSize T n i), large i k ≠ vnew := by
    intro k hk
    have he := congrArg Fin.val hk
    exact (ne_of_lt k.isLt) he
  have hf : Function.Injective f := by
    rintro (⟨a,k⟩|l) (⟨b,s⟩|m) hh
    · change Sum.inl (⟨a,large a k⟩ : Σ a : Fin r, Fin (partSize U n a)) = Sum.inl (⟨b,large b s⟩ : Σ a : Fin r, Fin (partSize U n a)) at hh
      have he := Sum.inl.inj hh
      have hab : a=b := congrArg Sigma.fst he
      subst b
      have he' := eq_of_heq (Sigma.mk.inj he).2
      have hv : (large a k).val = (large a s).val := congrArg Fin.val he'
      have hk : k=s := Fin.ext hv
      subst s
      rfl
    · change Sum.inl (⟨a,large a k⟩ : Σ a : Fin r, Fin (partSize U n a)) = (if h : m=j then Sum.inl (⟨i,vnew⟩ : Σ a : Fin r, Fin (partSize U n a)) else Sum.inr (E.symm ⟨m,h⟩)) at hh
      split at hh
      next hm =>
        have he := Sum.inl.inj hh
        have ha : a=i := congrArg Sigma.fst he
        subst a
        exact False.elim (hnew k (eq_of_heq (Sigma.mk.inj he).2))
      next hm => exact False.elim (Sum.noConfusion hh)
    · change (if h : l=j then Sum.inl (⟨i,vnew⟩ : Σ a : Fin r, Fin (partSize U n a)) else Sum.inr (E.symm ⟨l,h⟩)) = Sum.inl (⟨b,large b s⟩ : Σ a : Fin r, Fin (partSize U n a)) at hh
      split at hh
      next hl =>
        have he := Sum.inl.inj hh.symm
        have hb : b=i := congrArg Sigma.fst he
        subst b
        exact False.elim (hnew s (eq_of_heq (Sigma.mk.inj he).2))
      next hl => exact False.elim (Sum.noConfusion hh)
    · change (if h : l=j then Sum.inl (⟨i,vnew⟩ : Σ a : Fin r, Fin (partSize U n a)) else Sum.inr (E.symm ⟨l,h⟩)) =
        (if h : m=j then Sum.inl (⟨i,vnew⟩ : Σ a : Fin r, Fin (partSize U n a)) else Sum.inr (E.symm ⟨m,h⟩)) at hh
      split at hh <;> split at hh
      next hl hm => simp [hl,hm]
      next hl hm => exact False.elim (Sum.noConfusion hh)
      next hl hm => exact False.elim (Sum.noConfusion hh)
      next hl hm =>
        have hsub := E.symm.injective (Sum.inr.inj hh)
        exact congrArg Sum.inr (congrArg Subtype.val hsub)
  have hn₁ (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    have hh := hpos a; unfold partSize at hh; omega
  have hn₂ (a : Fin r) : 0 ≤ (n:ℤ)+U.offset a := by
    change 0 ≤ (n:ℤ)+(T.offset a + if a=i then 1 else 0)
    have hh := hn₁ a
    split <;> omega
  have hcard := (card_vertices T hn₁).trans (card_vertices U hn₂).symm
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hcard⟩)
  refine ⟨e,?_⟩
  change ∀ v w, graph T n v w = graph U n (f v) (f w)
  rintro (⟨a,k⟩|l) (⟨b,s⟩|m)
  · rfl
  · by_cases hm : m=j
    · subst m; simp [f,graph,hi]
    · simp [f,hm,graph,U,absorb,E]
  · by_cases hl : l=j
    · subst l; simp [f,graph,hi,ne_comm]
    · simp [f,hl,graph,U,absorb,E]
  · by_cases hl : l=j <;> by_cases hm : m=j
    · subst l; subst m; simp [f,graph,T.exceptional_simple.2]
    · subst l; simp [f,hm,graph,U,absorb,E,hj]
    · subst m; simp [f,hl,graph,U,absorb,E,T.exceptional_simple.1 l j,hj]
    · simp [f,hl,hm,graph,U,absorb,E]

end MultipartiteRigidityLean
