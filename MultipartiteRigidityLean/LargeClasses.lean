import MultipartiteRigidityLean.SmallClasses
import MultipartiteRigidityLean.ObstructionExclusion

namespace MultipartiteRigidityLean

def LargeRow {N : ℕ} (A : Adj (Fin N)) (L : ℕ) :=
  {w : Fin N → Bool // w ∈ rowClasses A ∧ L ≤ (rowFiber A w).card}

noncomputable def largeLab {N : ℕ} (A : Adj (Fin N)) (L : ℕ) (v : Fin N) :
    Option (LargeRow A L) :=
  if h : L ≤ (rowFiber A (A v)).card then some ⟨A v,rowClasses_own A v,h⟩ else none

theorem largeLab_iff {N : ℕ} (A : Adj (Fin N)) (L : ℕ) (v : Fin N) (i : LargeRow A L) :
    largeLab A L v = some i ↔ A v = i.val := by
  unfold largeLab
  by_cases h : L ≤ (rowFiber A (A v)).card
  · rw [dif_pos h,Option.some.injEq]
    exact ⟨fun h' => congrArg Subtype.val h',fun h' => Subtype.ext h'⟩
  · rw [dif_neg h]
    constructor
    · intro hv
      cases hv
    · intro hv
      exact (h (hv ▸ i.property.2)).elim

theorem largeLab_eq_of_twins {N L : ℕ} (A : Adj (Fin N)) (v w : Fin N)
    (h : Twins A v w) : largeLab A L v = largeLab A L w := by
  classical
  cases hv : largeLab A L v with
  | none =>
    cases hw : largeLab A L w with
    | none => rfl
    | some i =>
      have hj := (largeLab_iff A L w i).mp hw
      have hc := (largeLab_iff A L v i).mpr (h.trans hj)
      rw [hv] at hc
      contradiction
  | some i =>
    have hj := (largeLab_iff A L v i).mp hv
    exact ((largeLab_iff A L w i).mpr (h.symm.trans hj)).symm

theorem largeLab_is_removed {N : ℕ} (A : Adj (Fin N)) (L : ℕ) (v : Fin N) :
    largeLab A L v = none ↔ v ∈ smallVertices A L := by
  rw [mem_smallVertices]
  by_cases h : L ≤ (rowFiber A (A v)).card
  · simp [largeLab,h,not_lt_of_ge h]
  · simp [largeLab,h,lt_of_not_ge h]

private theorem largeRep_exists {N : ℕ} {A : Adj (Fin N)} {L : ℕ} (i : LargeRow A L) :
    ∃ v, A v = i.val := by
  classical
  have h := i.property.1
  change i.val ∈ Finset.univ.image A at h
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
  exact ⟨v,hv⟩

noncomputable def largeRep {N : ℕ} {A : Adj (Fin N)} {L : ℕ} (i : LargeRow A L) : Fin N :=
  Classical.choose (largeRep_exists i)

theorem largeRep_row {N : ℕ} {A : Adj (Fin N)} {L : ℕ} (i : LargeRow A L) :
    A (largeRep i) = i.val := Classical.choose_spec (largeRep_exists i)

noncomputable def largeAdj {N : ℕ} (A : Adj (Fin N)) (L : ℕ) : Adj (LargeRow A L) :=
  fun i j => A (largeRep i) (largeRep j)

theorem largeAdj_simple {N : ℕ} (A : Adj (Fin N)) (L : ℕ) (hA : IsSimple A) :
    IsSimple (largeAdj A L) :=
  ⟨fun _ _ => hA.1 _ _,fun _ => hA.2 _⟩

theorem largeLab_card {N L : ℕ} (A : Adj (Fin N)) [DecidableEq (LargeRow A L)]
    (i : LargeRow A L) :
    L ≤ Fintype.card {v : Fin N // largeLab A L v = some i} := by
  classical
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter (fun v => largeLab A L v = some i)) = rowFiber A i.val := by
    ext v
    simp [largeLab_iff,mem_rowFiber]
  rw [h]
  exact i.property.2

theorem largeLab_factor {N L : ℕ} (A : Adj (Fin N)) (hA : IsSimple A)
    (v w : Fin N) (i j : LargeRow A L)
    (hi : largeLab A L v = some i) (hj : largeLab A L w = some j) :
    A v w = largeAdj A L i j := by
  have hvi : Twins A v (largeRep i) :=
    ((largeLab_iff A L v i).mp hi).trans (largeRep_row i).symm
  have hwj : Twins A w (largeRep j) :=
    ((largeLab_iff A L w j).mp hj).trans (largeRep_row j).symm
  exact twins_uniform A hA hvi hwj

theorem largeAdj_no_obstruction {N L r : ℕ}
    (hl : 0 < L) (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 ≤ D) (hL : 64*D < (L:ℝ)) (hE : exceptionalEnergy r xs ≤ D^2) :
    ¬ HasObstruction (largeAdj A L) := by
  classical
  exact no_obstruction_large_classes hl A hA hx (largeAdj A L) (largeLab A L)
    (largeLab_card A) (largeLab_factor A hA) hD hL hE

end MultipartiteRigidityLean
