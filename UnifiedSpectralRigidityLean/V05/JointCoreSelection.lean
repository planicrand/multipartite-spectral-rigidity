import UnifiedSpectralRigidityLean.V05.JointThresholdDistance
import UnifiedSpectralRigidityLean.V05.JointLargestPart
import UnifiedSpectralRigidityLean.V05.JointTemplateRecovery

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators
noncomputable section

/-- Label the quotient of the nondeleted vertices by consecutive finite labels. -/
theorem label_deleted_core {N : ℕ} (G : Adj (Fin N)) (E : Finset (Fin N))
    (s : Setoid {v : Fin N // v∉E})
    (hs : ∀ x y, G x.val y.val=false ↔ s.r x y) :
    ∃ k : ℕ, ∃ lab : Fin N→Option (Fin k),
      outsideVertices lab=E ∧ (∀ i, ∃ v, lab v=some i) ∧
      (∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j)) := by
  classical
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  let k := Fintype.card (Quotient s)
  let f : Quotient s ≃ Fin k := Fintype.equivFin _
  let lab (v : Fin N) : Option (Fin k) := if h : v∈E then none else some (f (Quotient.mk s ⟨v,h⟩))
  refine ⟨k,lab,?_,?_,?_⟩
  · ext v
    by_cases hv : v∈E <;> simp [outsideVertices,lab,hv]
  · intro i
    obtain ⟨v,hv⟩ := Quotient.exists_rep (f.symm i)
    refine ⟨v.val,?_⟩
    simp [lab,v.property,hv]
  · intro v w i j hv hw
    have hvE : v∉E := by intro h; simp [lab,h] at hv
    have hwE : w∉E := by intro h; simp [lab,h] at hw
    have hi : f (Quotient.mk s ⟨v,hvE⟩)=i := by simpa [lab,hvE] using hv
    have hj : f (Quotient.mk s ⟨w,hwE⟩)=j := by simpa [lab,hwE] using hw
    have he : G v w=false ↔ i=j := by
      rw [← hi,← hj,f.injective.eq_iff]
      exact (hs ⟨v,hvE⟩ ⟨w,hwE⟩).trans ⟨Quotient.sound,Quotient.exact⟩
    by_cases h : i=j
    · simpa [h] using he.mpr h
    · have ht : G v w=true := by cases hG : G v w <;> simp_all
      simp [h,ht]

/-- Exact mass identity for the actual partition of all vertices. -/
theorem labelled_mass_count {N k : ℕ} (lab : Fin N→Option (Fin k)) :
    (∑ i, (labelledPart lab i).card)+(outsideVertices lab).card=N := by
  have he := outsideCount_eq lab
  rw [← outsideVertices_mass,Fintype.card_fin] at he
  have hh : (∑ i, ((labelledPart lab i).card:ℝ))=coreMass lab := by
    simp only [labelledPart_mass,coreMass]
  have ht : (∑ i, ((labelledPart lab i).card:ℝ))+((outsideVertices lab).card:ℝ)=N := by linarith
  exact_mod_cast ht

theorem part_threshold_card {N k : ℕ} (lab : Fin N→Option (Fin k)) (q : ℝ) :
    Nat.card {i : Fin k // q<partMass lab i}=
      (Finset.univ.filter fun i => q<((labelledPart lab i).card:ℝ)).card := by
  classical
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,labelledPart_mass]

theorem select_containing {I : Type} [Fintype I] [DecidableEq I]
    (L : Finset I) (r : ℕ) (hL : L.card≤r) (hr : r≤Fintype.card I) :
    ∃ S : Finset I, L⊆S ∧ S.card=r := by
  classical
  let U := Finset.univ \ L
  have hu : U.card=Fintype.card I-L.card := by
    simp [U,Finset.card_sdiff (Finset.subset_univ L)]
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (s:=U) (n:=r-L.card) (by omega)
  have hdis : Disjoint L T := Finset.disjoint_left.mpr (fun i hi hj =>
    (Finset.mem_sdiff.mp (hT hj)).2 hi)
  refine ⟨L∪T,Finset.subset_union_left,?_⟩
  rw [Finset.card_union_of_disjoint hdis,hTc]
  omega

/-- Reindex a selected collection of parts without changing its fibres. -/
def restrictParts {N k r : ℕ} (lab : Fin N→Option (Fin k))
    (S : Finset (Fin k)) (f : Fin r ≃ {i // i∈S}) (v : Fin N) : Option (Fin r) :=
  match lab v with
  | none => none
  | some i => if h : i∈S then some (f.symm ⟨i,h⟩) else none

theorem restrictParts_fibre {N k r : ℕ} (lab : Fin N→Option (Fin k))
    (S : Finset (Fin k)) (f : Fin r ≃ {i // i∈S}) (v : Fin N) (i : Fin r) :
    restrictParts lab S f v=some i ↔ lab v=some (f i).val := by
  classical
  cases h : lab v with
  | none => simp [restrictParts,h]
  | some j =>
    by_cases hj : j∈S
    · simp only [restrictParts,h,dif_pos hj,Option.some.injEq]
      constructor
      · intro he; exact congrArg Subtype.val (f.symm_apply_eq.mp he)
      · intro he; exact f.symm_apply_eq.mpr (Subtype.ext he)
    · have hne : j≠(f i).val := fun he => hj (he.symm ▸ (f i).property)
      simp [restrictParts,h,hj,hne]

theorem restrictParts_card {N k r : ℕ} (lab : Fin N→Option (Fin k))
    (S : Finset (Fin k)) (f : Fin r ≃ {i // i∈S}) (i : Fin r) :
    (labelledPart (restrictParts lab S f) i).card=(labelledPart lab (f i).val).card := by
  congr 1
  ext v
  simp [labelledPart,restrictParts_fibre]

theorem restrictParts_core {N k r : ℕ} (G : Adj (Fin N)) (lab : Fin N→Option (Fin k))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (S : Finset (Fin k)) (f : Fin r ≃ {i // i∈S}) :
    ∀ v w i j, restrictParts lab S f v=some i → restrictParts lab S f w=some j →
      G v w=decide (i≠j) := by
  intro v w i j hv hw
  rw [hcore _ _ _ _ ((restrictParts_fibre lab S f v i).mp hv) ((restrictParts_fibre lab S f w j).mp hw)]
  have he : ((f i).val≠(f j).val) ↔ i≠j := by
    constructor
    · intro h he; exact h (congrArg (fun x => (f x).val) he)
    · intro h he; exact h (f.injective (Subtype.ext he))
  simp [he]

theorem sum_selected {k r : ℕ} (S : Finset (Fin k))
    (f : Fin r ≃ {i // i∈S}) (a : Fin k→ℕ) :
    (∑ i, a (f i).val)=∑ j∈S, a j := by
  classical
  calc
    _ = ∑ j : {i // i∈S}, a j.val := Fintype.sum_equiv f _ _ (fun _ => rfl)
    _ = _ := by
      have he : (Finset.univ : Finset {i // i∈S})=S.attach := by ext j; simp
      rw [he,Finset.sum_attach]

/-- Recover the exact outside cardinality after discarding whole parts. -/
theorem restrictParts_outside {N k r : ℕ} (lab : Fin N→Option (Fin k))
    (S : Finset (Fin k)) (f : Fin r ≃ {i // i∈S}) :
    (outsideVertices (restrictParts lab S f)).card=
      (outsideVertices lab).card+∑ i∈Finset.univ\S, (labelledPart lab i).card := by
  classical
  have h1 := labelled_mass_count lab
  have h2 := labelled_mass_count (restrictParts lab S f)
  simp_rw [restrictParts_card] at h2
  rw [sum_selected S f (fun i => (labelledPart lab i).card)] at h2
  have hs : (∑ i∈Finset.univ\S, (labelledPart lab i).card) +
      (∑ i∈S, (labelledPart lab i).card) = ∑ i, (labelledPart lab i).card :=
    Finset.sum_sdiff (f:=fun i => (labelledPart lab i).card) (Finset.subset_univ S)
  rw [← hs] at h1
  omega

end
end UnifiedSpectralRigidityLean.V05
