import MultipartiteRigidityLean.CorePair

namespace MultipartiteRigidityLean
open scoped BigOperators

/-- Converting a labelled core and uniform incidence into a template uses
only finite equivalences; the construction also preserves the bounds. -/
theorem template_of_uniform_core {r n : ℕ} (A : Adj (Fin (r*n))) (hA : IsSimple A)
    (c : Fin (r*n) → Option (Fin r))
    (hc : ∀ i, ∃ v, c v = some i)
    (hcore : ∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j))
    (hinc : ∀ x v w i, c x = none → c v = some i → c w = some i → A x v = A x w)
    {C : ℕ} (hex : (Nat.card {v // c v = none} : ℝ) ≤ C)
    (hbound : ∀ i, |partMass c i - (n:ℝ)| ≤ C) :
    ∃ T : Template r, T.exc ≤ C ∧
      (∀ i, (T.offset i).natAbs ≤ C) ∧
      (∀ i, 0 < partSize T n i) ∧ Iso A (graph T n) := by
  classical
  let P (i : Fin r) := {v // c v = some i}
  let X := {v // c v = none}
  let a (i : Fin r) := Fintype.card (P i)
  let e := Fintype.card X
  let E : Fin e ≃ X := (Fintype.equivFin X).symm
  let rep (i : Fin r) := Classical.choose (hc i)
  have hrep (i : Fin r) : c (rep i) = some i := Classical.choose_spec (hc i)
  have ha (i : Fin r) : (a i : ℝ) = partMass c i := by
    simp [P,a,Fintype.card_subtype,partMass,Finset.sum_ite]
  have he : (e:ℝ) = (r:ℝ)*n - coreMass c := by
    simpa only [X,e,Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_mul] using outsideCount_eq c
  have hcountR : (∑ i, (a i : ℝ)) + e = (r:ℝ)*n := by
    simp only [ha,← show coreMass c = ∑ i, partMass c i from rfl,he,add_sub_cancel]
  have hcount : (∑ i, (a i : ℤ)) + e = (r:ℤ)*n := by exact_mod_cast hcountR
  let T : Template r :=
    { offset := fun i => (a i : ℤ)-(n:ℤ)
      exc := e
      offset_sum := by
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        omega
      incidence := fun i x => A (E x).val (rep i)
      exceptional := fun x y => A (E x).val (E y).val
      exceptional_simple := ⟨fun _ _ => hA.1 _ _,fun _ => hA.2 _⟩ }
  have hsize (i : Fin r) : partSize T n i = a i := by
    dsimp [partSize,T]
    omega
  let Ep (i : Fin r) : Fin (partSize T n i) ≃ P i :=
    (finCongr (hsize i)).trans (Fintype.equivFin (P i)).symm
  let f : Vertices T n → Fin (r*n) :=
    Sum.elim (fun i => (Ep i.1 i.2).val) (fun j => (E j).val)
  have hlabel (p : Σ i : Fin r, Fin (partSize T n i)) :
      c (f (Sum.inl p)) = some p.1 := (Ep p.1 p.2).property
  have hnone (x : Fin T.exc) : c (f (Sum.inr x)) = none := (E x).property
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨i,p⟩|x) (⟨j,q⟩|y) heq
      · have hij : i = j := Option.some.inj ((hlabel ⟨i,p⟩).symm.trans
          ((congrArg c heq).trans (hlabel ⟨j,q⟩)))
        subst j
        have hpq : p = q := (Ep i).injective (Subtype.ext heq)
        subst q
        rfl
      · have hh := (hlabel ⟨i,p⟩).symm.trans ((congrArg c heq).trans (hnone y))
        contradiction
      · have hh := (hlabel ⟨j,q⟩).symm.trans ((congrArg c heq.symm).trans (hnone x))
        contradiction
      · exact congrArg Sum.inr (E.injective (Subtype.ext heq))
    · intro v
      cases hcv : c v with
      | none =>
        refine ⟨Sum.inr (E.symm ⟨v,hcv⟩),?_⟩
        exact congrArg Subtype.val (E.apply_symm_apply _)
      | some i =>
        refine ⟨Sum.inl ⟨i,(Ep i).symm ⟨v,hcv⟩⟩,?_⟩
        exact congrArg Subtype.val ((Ep i).apply_symm_apply _)
  have hfAdj (v w : Vertices T n) : A (f v) (f w) = graph T n v w := by
    cases v with
    | inl p =>
      cases w with
      | inl q => exact hcore _ _ _ _ (hlabel p) (hlabel q)
      | inr x =>
        exact (hA.1 _ _).trans (hinc _ _ _ _ (hnone x) (hlabel p) (hrep p.1))
    | inr x =>
      cases w with
      | inl q => exact hinc _ _ _ _ (hnone x) (hlabel q) (hrep q.1)
      | inr y => rfl
  refine ⟨T,?_,?_,?_,?_⟩
  · have he' : (e:ℝ) ≤ C := by simpa [e,X,Nat.card_eq_fintype_card] using hex
    exact_mod_cast he'
  · intro i
    have hb := hbound i
    rw [← ha] at hb
    change ((a i : ℤ)-(n:ℤ)).natAbs ≤ C
    exact_mod_cast (show ((((a i : ℤ)-(n:ℤ)).natAbs : ℕ) : ℝ) ≤ C by
      simpa [Int.cast_natAbs] using hb)
  · intro i
    rw [hsize]
    have hh := partMass_pos (hc i)
    rw [← ha] at hh
    exact_mod_cast hh
  · let F := Equiv.ofBijective f hf
    refine ⟨F.symm,?_⟩
    intro v w
    have hh := hfAdj (F.symm v) (F.symm w)
    change A (F (F.symm v)) (F (F.symm w)) = _ at hh
    simpa only [Equiv.apply_symm_apply] using hh

end MultipartiteRigidityLean
