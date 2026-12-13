import UnifiedSpectralRigidityLean.V05.JointCoreTrim
import UnifiedSpectralRigidityLean.V05.Statements
import MultipartiteRigidityLean.TemplateRecovery

/-! Recover the exact joint template, retaining the sum of offset magnitudes
and the minority of parts of each column. The fixed-r base recovery lemma
only states a maximum-offset bound; here the original labels are retained. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators
noncomputable section

 theorem labelledPart_subtype_card {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I→Option (Fin r)) (i : Fin r) :
    Fintype.card {v // lab v=some i}=(labelledPart lab i).card := by
  classical
  simp [Fintype.card_subtype,labelledPart]

 theorem outsideVertices_subtype_card {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I→Option (Fin r)) :
    Fintype.card {v // lab v=none}=(outsideVertices lab).card := by
  classical
  simp [Fintype.card_subtype,outsideVertices]

/-- Exact reconstruction with the original label ordering and the original
adjacency columns. This preserves all three components of BoundedJoint. -/
theorem joint_template_of_uniform_core {r n C : ℕ} (G : Adj (Fin (r*n))) (hG : IsSimple G)
    (lab : Fin (r*n)→Option (Fin r))
    (hlive : ∀ i, ∃ v, lab v=some i)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (hinc : ∀ x v w i, lab x=none → lab v=some i → lab w=some i → G x v=G x w)
    (hex : (outsideVertices lab).card≤C)
    (hoff : ∑ i, (((labelledPart lab i).card:ℤ)-(n:ℤ)).natAbs≤C)
    (hcolumns : ∀ x, lab x=none → ∀ b : Fin r→Bool,
      (∀ v i, lab v=some i → G x v=b i) →
      let k := (Finset.univ.filter (fun i => b i=true)).card
      min k (r-k)≤C) :
    ∃ T : Template r, BoundedJoint C T ∧ (∀ i, 0<partSize T n i) ∧ Iso G (graph T n) := by
  classical
  let P (i : Fin r) := {v // lab v=some i}
  let X := {v // lab v=none}
  let a (i : Fin r) := Fintype.card (P i)
  let e := Fintype.card X
  let E : Fin e ≃ X := (Fintype.equivFin X).symm
  let rep (i : Fin r) := Classical.choose (hlive i)
  have hrep (i : Fin r) : lab (rep i)=some i := Classical.choose_spec (hlive i)
  have hac (i : Fin r) : a i=(labelledPart lab i).card := labelledPart_subtype_card lab i
  have hec : e=(outsideVertices lab).card := outsideVertices_subtype_card lab
  have ha (i : Fin r) : (a i:ℝ)=partMass lab i := by rw [hac,labelledPart_mass]
  have he : (e:ℝ)=(r:ℝ)*n-coreMass lab := by
    simpa only [e,X,Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_mul] using outsideCount_eq lab
  have hcountR : (∑ i, (a i:ℝ))+e=(r:ℝ)*n := by
    simp only [ha,← show coreMass lab=∑ i,partMass lab i from rfl,he,add_sub_cancel]
  have hcount : (∑ i, (a i:ℤ))+(e:ℤ)=(r:ℤ)*n := by exact_mod_cast hcountR
  let T : Template r :=
    { offset := fun i => (a i:ℤ)-(n:ℤ)
      exc := e
      offset_sum := by
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        omega
      incidence := fun i x => G (E x).val (rep i)
      exceptional := fun x y => G (E x).val (E y).val
      exceptional_simple := ⟨fun _ _ => hG.1 _ _,fun _ => hG.2 _⟩ }
  have hsize (i : Fin r) : partSize T n i=a i := by dsimp [partSize,T]; omega
  let Ep (i : Fin r) : Fin (partSize T n i) ≃ P i :=
    (finCongr (hsize i)).trans (Fintype.equivFin (P i)).symm
  let f : Vertices T n → Fin (r*n) := Sum.elim (fun i => (Ep i.1 i.2).val) (fun x => (E x).val)
  have hlabel (p : Σ i : Fin r, Fin (partSize T n i)) : lab (f (.inl p))=some p.1 := (Ep p.1 p.2).property
  have hnone (x : Fin T.exc) : lab (f (.inr x))=none := (E x).property
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨i,p⟩|x) (⟨j,q⟩|y) h
      · have hij : i=j := Option.some.inj ((hlabel ⟨i,p⟩).symm.trans ((congrArg lab h).trans (hlabel ⟨j,q⟩)))
        subst j
        have hpq : p=q := (Ep i).injective (Subtype.ext h)
        subst q; rfl
      · have hh := (hlabel ⟨i,p⟩).symm.trans ((congrArg lab h).trans (hnone y)); contradiction
      · have hh := (hlabel ⟨j,q⟩).symm.trans ((congrArg lab h.symm).trans (hnone x)); contradiction
      · exact congrArg Sum.inr (E.injective (Subtype.ext h))
    · intro v
      cases h : lab v with
      | none =>
        refine ⟨.inr (E.symm ⟨v,h⟩),?_⟩
        exact congrArg Subtype.val (E.apply_symm_apply _)
      | some i =>
        refine ⟨.inl ⟨i,(Ep i).symm ⟨v,h⟩⟩,?_⟩
        exact congrArg Subtype.val ((Ep i).apply_symm_apply _)
  have hfAdj (v w : Vertices T n) : G (f v) (f w)=graph T n v w := by
    cases v with
    | inl p =>
      cases w with
      | inl q => exact hcore _ _ _ _ (hlabel p) (hlabel q)
      | inr x => exact (hG.1 _ _).trans (hinc _ _ _ _ (hnone x) (hlabel p) (hrep p.1))
    | inr x =>
      cases w with
      | inl q => exact hinc _ _ _ _ (hnone x) (hlabel q) (hrep q.1)
      | inr y => rfl
  refine ⟨T,⟨?_,?_,?_⟩,?_,?_⟩
  · change e≤C; rwa [hec]
  · change (∑ i, (((a i:ℤ)-(n:ℤ)).natAbs))≤C
    simp_rw [hac]; exact hoff
  · intro x
    have h := hcolumns (E x).val (E x).property (fun i => G (E x).val (rep i))
      (fun v i hv => hinc _ _ _ _ (E x).property hv (hrep i))
    simpa [weight,T] using h
  · intro i
    rw [hsize]
    have hp := partMass_pos (hlive i)
    rw [← ha] at hp
    exact_mod_cast hp
  · let F := Equiv.ofBijective f hf
    refine ⟨F.symm,?_⟩
    intro v w
    have hh := hfAdj (F.symm v) (F.symm w)
    change G (F (F.symm v)) (F (F.symm w))=_ at hh
    simpa only [Equiv.apply_symm_apply] using hh

/-- The remaining stability stages, conditional only on finding the r-labelled
core with bounded total offsets. This is a separate theorem, not a changed
statement of joint_stability. -/
theorem joint_finish_from_core {r n E A B C : ℕ} (G : Adj (Fin (r*n))) (hG : IsSimple G)
    {xs ys : List ℝ} (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced r n) ys)
    {D : ℝ} (hD : 0<D) (hd : sqL2 xs ys≤D^2)
    (hr : 0<r) (hn : 0<n) (hDn : D≤n)
    (hB : 2*D*(D+2)≤B) (hbig : A+E*B<n)
    (hlarge : 2*(A+E*B)≤n) (hC : E+E*B≤C) (hC' : A+E*B≤C)
    (hC'' : 8*((A+E*B:ℕ):ℝ)+8*D≤C)
    (lab : Fin (r*n)→Option (Fin r))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (he : (outsideVertices lab).card≤E)
    (hoff : ∑ i, (((labelledPart lab i).card:ℤ)-(n:ℤ)).natAbs≤A)
    (hdense : ∀ i, partMass lab i+D≤coreMass lab/2) :
    ∃ T : Template r, BoundedJoint C T ∧ (∀ i, 0<partSize T n i) ∧ Iso G (graph T n) := by
  classical
  have hpoint (i : Fin r) : (((labelledPart lab i).card:ℤ)-(n:ℤ)).natAbs≤A :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (((labelledPart lab j).card:ℤ)-(n:ℤ)).natAbs)
      (Finset.mem_univ i)).trans hoff
  have ha (i : Fin r) : 0<partMass lab i := by
    rw [← labelledPart_mass]
    have hh := hpoint i
    exact_mod_cast (show 0<(labelledPart lab i).card by omega)
  have hs : 0<coreMass lab := by
    let i : Fin r := ⟨0,hr⟩
    exact (ha i).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))
  have hE := balanced_distance_energy hr hn G hx hy hd
  have hbound : (trimSet G lab).card≤E*B := by
    apply trimSet_bound G lab E B he
    intro x h
    exact (joint_minority_graph G hG hx hD hE lab x h hcore ha hs hdense).trans hB
  let l := trimLabel G lab
  have hlive : ∀ i, ∃ v, l v=some i := by
    apply trimLabel_nonempty G lab
    intro i
    have hh := hpoint i
    omega
  have hex : (outsideVertices l).card≤C := by
    rw [show l=trimLabel G lab from rfl,trimLabel_outside]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hoff' : ∑ i, (((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs≤A+E*B :=
    (trimLabel_offset_sum G lab n).trans (by omega)
  have hsize (i : Fin r) : |partMass l i-(n:ℝ)|≤(A+E*B:ℕ) := by
    rw [← labelledPart_mass]
    have hh : (((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs≤A+E*B :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (((labelledPart l j).card:ℤ)-(n:ℤ)).natAbs)
        (Finset.mem_univ i)).trans hoff'
    have hcast : ((((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs:ℝ)≤((A+E*B:ℕ):ℝ) := by exact_mod_cast hh
    simpa [Int.cast_natAbs] using hcast
  have hs' : 0<coreMass l := by
    let i : Fin r := ⟨0,hr⟩
    exact (partMass_pos (hlive i)).trans_le (Finset.single_le_sum
      (fun j _ => (partMass_pos (hlive j)).le) (Finset.mem_univ i))
  have hmin := balanced_distance_eig_lower hr hn G hx hy hD.le hd
  apply joint_template_of_uniform_core G hG l hlive (trimLabel_core G lab hcore)
    (trimLabel_uniform G lab hcore) hex (hoff'.trans hC')
  intro x hx0 b hb
  have hh := joint_uniform_column_graph G hG hx hD.le hlarge hn hDn hmin l x hx0
    (trimLabel_core G lab hcore) hsize hs' b hb
  have hle : 8*(((A+E*B:ℕ):ℝ)+D)≤C := by linarith only [hC'']
  exact_mod_cast (hh.trans hle)

end
end UnifiedSpectralRigidityLean.V05
