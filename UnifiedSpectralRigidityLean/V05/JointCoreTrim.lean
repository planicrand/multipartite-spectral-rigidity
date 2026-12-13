import UnifiedSpectralRigidityLean.V05.JointMinorityGraph

/-! The simultaneous minority deletion, with an absolute-offset budget.
No cardinality estimate in this module is multiplied by the number of parts. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators
noncomputable section

 def labelledPart {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I → Option (Fin r)) (i : Fin r) : Finset I :=
  Finset.univ.filter fun v => lab v = some i

 def outsideVertices {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I → Option (Fin r)) : Finset I := Finset.univ.filter fun v => lab v = none

 theorem labelledPart_mass {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I → Option (Fin r)) (i : Fin r) : ((labelledPart lab i).card : ℝ) = partMass lab i := by
  classical
  simp [labelledPart,partMass,Finset.sum_ite]

 theorem outsideVertices_mass {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I → Option (Fin r)) : ((outsideVertices lab).card : ℝ) = Nat.card {v // lab v=none} := by
  classical
  simp [outsideVertices,Nat.card_eq_fintype_card,Fintype.card_subtype]

 def adjacentInPart {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) (i : Fin r) : Finset I :=
  (labelledPart lab i).filter fun v => G x v = true

 theorem adjacentInPart_mass {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) (i : Fin r) :
    ((adjacentInPart G lab x i).card : ℝ) = adjPartMass G lab x i := by
  classical
  unfold adjPartMass partSum
  have hp (v : I) : (if lab v=some i then coreAdjVector G lab x v else 0) =
      if lab v=some i ∧ G x v=true then (1:ℝ) else 0 := by
    by_cases h : lab v=some i <;> cases b : G x v <;> simp [coreAdjVector,matrix,h,b]
  simp_rw [hp]
  simp [adjacentInPart,labelledPart,Finset.filter_filter,Finset.sum_ite,and_comm]

 def majorityBit {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) (i : Fin r) : Bool :=
  decide ((labelledPart lab i).card ≤ 2*(adjacentInPart G lab x i).card)

 def minorityInPart {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) (i : Fin r) : Finset I :=
  (labelledPart lab i).filter fun v => G x v ≠ majorityBit G lab x i

 theorem minorityInPart_card {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) (i : Fin r) :
    ((minorityInPart G lab x i).card : ℝ) =
      min (adjPartMass G lab x i) (partMass lab i-adjPartMass G lab x i) := by
  classical
  let P := labelledPart lab i
  let U := adjacentInPart G lab x i
  have hsub : U ⊆ P := Finset.filter_subset _ _
  have hu := Finset.card_le_card hsub
  rw [← adjacentInPart_mass,← labelledPart_mass]
  change ((minorityInPart G lab x i).card : ℝ) = min (U.card:ℝ) ((P.card:ℝ)-(U.card:ℝ))
  by_cases h : P.card ≤ 2*U.card
  · have he : minorityInPart G lab x i = P \ U := by
      ext v
      have hm : majorityBit G lab x i = true := decide_eq_true h
      simp [minorityInPart,hm,P,U,adjacentInPart] <;> tauto
    have hh : (P.card:ℝ)-(U.card:ℝ)≤U.card := by
      have hh' : (P.card:ℝ)≤2*(U.card:ℝ) := by exact_mod_cast h
      linarith
    rw [he,Finset.card_sdiff hsub,Nat.cast_sub hu,min_eq_right hh]
  · have he : minorityInPart G lab x i = U := by
      ext v
      have hm : majorityBit G lab x i = false := decide_eq_false h
      simp [minorityInPart,hm,U,adjacentInPart]
    rw [he,min_eq_left]
    have hh : (2:ℝ)*U.card≤P.card := by exact_mod_cast (show 2*U.card≤P.card by omega)
    linarith

 def minorityVertices {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) : Finset I :=
  Finset.univ.biUnion (minorityInPart G lab x)

 def trimSet {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) : Finset I :=
  (outsideVertices lab).biUnion (minorityVertices G lab)

 theorem minorityVertices_bound {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (x : I) {B : ℝ}
    (h : ∑ i, min (adjPartMass G lab x i) (partMass lab i-adjPartMass G lab x i)≤B) :
    ((minorityVertices G lab x).card : ℝ)≤B := by
  classical
  have hc : (minorityVertices G lab x).card ≤ ∑ i, (minorityInPart G lab x i).card := by
    unfold minorityVertices
    exact Finset.card_biUnion_le
  have hcR : ((minorityVertices G lab x).card : ℝ) ≤ ∑ i, ((minorityInPart G lab x i).card:ℝ) := by exact_mod_cast hc
  simp_rw [minorityInPart_card] at hcR
  exact hcR.trans h

 theorem trimSet_bound {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (E B : ℕ)
    (he : (outsideVertices lab).card≤E)
    (hb : ∀ x, lab x=none → ∑ i, min (adjPartMass G lab x i) (partMass lab i-adjPartMass G lab x i)≤B) :
    (trimSet G lab).card≤E*B := by
  classical
  calc
    _ ≤ ∑ x ∈ outsideVertices lab, (minorityVertices G lab x).card := by
      unfold trimSet
      exact Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ outsideVertices lab, B := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' : lab x=none := by simpa [outsideVertices] using hx
      exact_mod_cast minorityVertices_bound G lab x (hb x hx')
    _ = (outsideVertices lab).card*B := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right B he

 theorem trimSet_on_core {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) {v : I} (hv : v ∈ trimSet G lab) : lab v ≠ none := by
  classical
  unfold trimSet at hv
  obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
  unfold minorityVertices at hv
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
  unfold minorityInPart at hv
  have h : lab v=some i := by simpa [minorityInPart,labelledPart] using (Finset.mem_filter.mp hv).1
  simp [h]

 def trimLabel {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) : I → Option (Fin r) :=
  fun v => if v∈trimSet G lab then none else lab v

 theorem trimLabel_some {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (v : I) (i : Fin r) :
    trimLabel G lab v=some i ↔ lab v=some i ∧ v∉trimSet G lab := by
  by_cases h : v∈trimSet G lab <;> simp [trimLabel,h]

 theorem trimLabel_core {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j)) :
    ∀ v w i j, trimLabel G lab v=some i → trimLabel G lab w=some j → G v w=decide (i≠j) := by
  intro v w i j hv hw
  exact hcore v w i j ((trimLabel_some G lab v i).mp hv).1 ((trimLabel_some G lab w j).mp hw).1

 theorem trimLabel_uniform {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j)) :
    ∀ x v w i, trimLabel G lab x=none → trimLabel G lab v=some i →
      trimLabel G lab w=some i → G x v=G x w := by
  classical
  intro x v w i hx hv hw
  obtain ⟨hv,hv'⟩ := (trimLabel_some G lab v i).mp hv
  obtain ⟨hw,hw'⟩ := (trimLabel_some G lab w i).mp hw
  cases h : lab x with
  | some j => rw [hcore x v j i h hv,hcore x w j i h hw]
  | none =>
    have hm (u : I) (hu : lab u=some i) (hu' : u∉trimSet G lab) : G x u=majorityBit G lab x i := by
      by_contra hne
      apply hu'
      apply Finset.mem_biUnion.mpr
      refine ⟨x,by simp [outsideVertices,h],?_⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_univ _,by simp [minorityInPart,labelledPart,hu,hne]⟩
    exact (hm v hv hv').trans (hm w hw hw').symm

 theorem trimLabel_outside {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) :
    outsideVertices (trimLabel G lab)=outsideVertices lab ∪ trimSet G lab := by
  classical
  ext v
  by_cases h : v∈trimSet G lab <;> simp [outsideVertices,trimLabel,h]

 theorem trimLabel_part {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (i : Fin r) :
    labelledPart (trimLabel G lab) i=labelledPart lab i \ trimSet G lab := by
  classical
  ext v
  simp [labelledPart,trimLabel_some]

 theorem trimLabel_card_add {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (i : Fin r) :
    (labelledPart (trimLabel G lab) i).card + (labelledPart lab i ∩ trimSet G lab).card =
      (labelledPart lab i).card := by
  classical
  rw [trimLabel_part]
  exact Finset.card_sdiff_add_card_inter _ _

 theorem trimLabel_nonempty {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r))
    (h : ∀ i, (trimSet G lab).card < (labelledPart lab i).card) :
    ∀ i, ∃ v, trimLabel G lab v=some i := by
  classical
  intro i
  have hc := trimLabel_card_add G lab i
  have hi : (labelledPart lab i ∩ trimSet G lab).card ≤ (trimSet G lab).card := Finset.card_le_card Finset.inter_subset_right
  have hlt := h i
  have hp : 0<(labelledPart (trimLabel G lab) i).card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
  exact ⟨v,by simpa [labelledPart] using hv⟩

/-- A partition of the removed vertices by their original labels. -/
 theorem trimLabel_removed_sum {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) :
    ∑ i, (labelledPart lab i ∩ trimSet G lab).card = (trimSet G lab).card := by
  classical
  let F := trimSet G lab
  have he (i : Fin r) : labelledPart lab i ∩ F = F.filter fun v => lab v=some i := by
    ext v; simp [labelledPart]; tauto
  have hcard (i : Fin r) : (F.filter (fun v => lab v=some i)).card=
      ∑ v∈F, if lab v=some i then (1:ℕ) else 0 := by simp [Finset.sum_ite]
  change (∑ i, (labelledPart lab i ∩ F).card) = F.card
  simp_rw [he,hcard]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v∈F, 1 := by
      apply Finset.sum_congr rfl
      intro v hv
      cases h : lab v with
      | none => exact (trimSet_on_core G lab hv h).elim
      | some i => simp [h,eq_comm]
    _ = _ := by simp

 theorem trimLabel_offset_sum {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I → Option (Fin r)) (n : ℕ) :
    ∑ i, (((labelledPart (trimLabel G lab) i).card:ℤ)-(n:ℤ)).natAbs ≤
      (∑ i, (((labelledPart lab i).card:ℤ)-(n:ℤ)).natAbs)+(trimSet G lab).card := by
  classical
  rw [← trimLabel_removed_sum G lab,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hc := trimLabel_card_add G lab i
  have he : ((labelledPart (trimLabel G lab) i).card:ℤ)-(n:ℤ) =
      (((labelledPart lab i).card:ℤ)-(n:ℤ))-((labelledPart lab i ∩ trimSet G lab).card:ℤ) := by omega
  rw [he,sub_eq_add_neg]
  simpa using Int.natAbs_add_le (((labelledPart lab i).card:ℤ)-(n:ℤ)) (-((labelledPart lab i ∩ trimSet G lab).card:ℤ))

end
end UnifiedSpectralRigidityLean.V05
