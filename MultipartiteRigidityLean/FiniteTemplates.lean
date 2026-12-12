import MultipartiteRigidityLean.Model

/-! There are only finitely many bounded templates, literally (not only up to
isomorphism). This is the finite-cover combinatorial step of the proof. -/
namespace MultipartiteRigidityLean

open scoped BigOperators

abbrev Encoding (r C : ℕ) :=
  Σ h : Fin (C+1),
    (Fin r → Fin (2*C+1)) × (Fin r → Fin h.val → Bool) × (Fin h.val → Fin h.val → Bool)

noncomputable def decode (r C : ℕ) (e : Encoding r C) : Option (Template r) := by
  classical
  rcases e with ⟨h,a,B,H⟩
  let α : Fin r → ℤ := fun i => ((a i).val : ℤ) - C
  by_cases hv : (∑ i, α i = -(h.val:ℤ)) ∧ IsSimple H
  · exact some ⟨α,h.val,hv.1,B,H,hv.2⟩
  · exact none

theorem decode_complete {r C : ℕ} (T : Template r)
    (hT : T.exc ≤ C) (ha : ∀ i, (T.offset i).natAbs ≤ C) :
    ∃ e, decode r C e = some T := by
  classical
  obtain ⟨α,h,hs,B,H,hg⟩ := T
  change h ≤ C at hT
  change ∀ i, (α i).natAbs ≤ C at ha
  have h0 (i : Fin r) : 0 ≤ α i + (C:ℤ) := by have hi := ha i; omega
  let a (i : Fin r) : Fin (2*C+1) := ⟨(α i + (C:ℤ)).toNat,by have hi := ha i; omega⟩
  have hrec : (fun i => ((a i).val : ℤ) - (C:ℤ)) = α := by
    funext i
    change ((α i + (C:ℤ)).toNat : ℤ) - C = _
    rw [Int.toNat_of_nonneg (h0 i)]
    ring
  refine ⟨⟨⟨h,by omega⟩,a,B,H⟩,?_⟩
  simp only [decode, hrec, hs, hg, and_self]
  congr

theorem finite_bounded_templates (r C : ℕ) :
    ({T : Template r | T.exc ≤ C ∧ ∀ i, (T.offset i).natAbs ≤ C} : Set (Template r)).Finite := by
  classical
  let f := decode r C
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hpre : (Option.some ⁻¹' Set.range f : Set (Template r)).Finite :=
    hfin.preimage (fun _ _ _ _ h => Option.some.inj h)
  apply hpre.subset
  intro T hT
  obtain ⟨e,he⟩ := decode_complete T hT.1 hT.2
  exact ⟨e,he⟩

end MultipartiteRigidityLean
