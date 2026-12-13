import UnifiedSpectralRigidityLean.V05.JointSupport

/-! The combinatorial deletion step of the dimension-independent stability
proof. Its input is a bound on disjoint induced complement P3's; the spectral
proof of that bound is a separate outstanding task. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators

abbrev Triple (V : Type) := V × V × V

def tripleSupport {V : Type} [DecidableEq V] (t : Triple V) : Finset V :=
  {t.1,t.2.1,t.2.2}

def ComplementP3 {V : Type} (G : Adj V) (t : Triple V) : Prop :=
  G t.1 t.2.1 = false ∧ G t.2.1 t.2.2 = false ∧ G t.1 t.2.2 = true

def P3Packing {V : Type} [DecidableEq V] (G : Adj V) (F : Finset (Triple V)) : Prop :=
  (∀ t ∈ F, ComplementP3 G t) ∧
    ∀ t ∈ F, ∀ u ∈ F, t ≠ u → Disjoint (tripleSupport t) (tripleSupport u)

theorem complementP3_distinct {V : Type} (G : Adj V) (hG : IsSimple G)
    (t : Triple V) (h : ComplementP3 G t) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  rcases t with ⟨a,b,c⟩
  rcases h with ⟨hab,hbc,hac⟩
  change G a b = false at hab
  change G b c = false at hbc
  change G a c = true at hac
  constructor
  · intro he
    change a=b at he
    subst b
    rw [hac] at hbc
    exact Bool.noConfusion hbc
  · constructor
    · intro he
      change b=c at he
      subst c
      rw [hac] at hab
      exact Bool.noConfusion hab
    · intro he
      change a=c at he
      subst c
      rw [hG.2] at hac
      exact Bool.noConfusion hac

private theorem tripleSupport_card_le {V : Type} [DecidableEq V] (t : Triple V) :
    (tripleSupport t).card ≤ 3 := by
  unfold tripleSupport
  calc
    _ ≤ ({t.2.1,t.2.2} : Finset V).card+1 := Finset.card_insert_le _ _
    _ ≤ (({t.2.2} : Finset V).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by simp

private theorem packing_insert {V : Type} [DecidableEq V] (G : Adj V)
    (F : Finset (Triple V)) (hF : P3Packing G F) (t : Triple V)
    (ht : ComplementP3 G t) (hd : ∀ u ∈ F, Disjoint (tripleSupport t) (tripleSupport u)) :
    P3Packing G (insert t F) := by
  constructor
  · intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · subst u; exact ht
    · exact hF.1 u h
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with h | h <;> rcases Finset.mem_insert.mp hv with k | k
    · exact False.elim (huv (h.trans k.symm))
    · subst u; exact hd v k
    · subst v; exact (hd u h).symm
    · exact hF.2 u h v k huv

/-- A maximal vertex-disjoint complement-P3 packing hits every such P3.
The remaining nonadjacency relation is an equivalence relation, so the
remaining graph is exactly complete multipartite. -/
theorem delete_to_multipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : Adj V) (hG : IsSimple G) (K : ℕ)
    (hbound : ∀ F : Finset (Triple V), P3Packing G F → F.card ≤ K) :
    ∃ E : Finset V, E.card ≤ 3*K ∧
      ∃ s : Setoid {v : V // v ∉ E}, ∀ x y, G x.val y.val = false ↔ s.r x y := by
  classical
  let A : Finset (Finset (Triple V)) := Finset.univ.filter (P3Packing G)
  have hA : A.Nonempty := ⟨∅,by simp [A,P3Packing]⟩
  obtain ⟨F,hF,hmax⟩ := A.exists_max_image Finset.card hA
  have hpack : P3Packing G F := (Finset.mem_filter.mp hF).2
  let E := F.biUnion tripleSupport
  have hE : E.card ≤ 3*K := by
    calc
      _ ≤ ∑ t ∈ F, (tripleSupport t).card := by
        dsimp [E]
        first | exact Finset.card_biUnion_le | exact Finset.card_biUnion_le _ _
      _ ≤ ∑ _t ∈ F, 3 := Finset.sum_le_sum fun t _ => tripleSupport_card_le t
      _ = 3*F.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 3 (hbound F hpack)
  have htrans (x y z : {v : V // v ∉ E})
      (hxy : G x.val y.val = false) (hyz : G y.val z.val = false) : G x.val z.val = false := by
    by_contra! hxz
    have hxz' : G x.val z.val = true := by cases hh : G x.val z.val <;> simp_all
    let t : Triple V := (x.val,y.val,z.val)
    have ht : ComplementP3 G t := ⟨hxy,hyz,hxz'⟩
    have hnot : t ∉ F := by
      intro hm
      apply x.property
      exact Finset.mem_biUnion.mpr ⟨t,hm,by simp [t,tripleSupport]⟩
    have hdis (u : Triple V) (hu : u ∈ F) : Disjoint (tripleSupport t) (tripleSupport u) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      have hmem : v ∈ E := Finset.mem_biUnion.mpr ⟨u,hu,hv'⟩
      simp [tripleSupport,t] at hv
      rcases hv with h | h | h
      · exact x.property (h ▸ hmem)
      · exact y.property (h ▸ hmem)
      · exact z.property (h ▸ hmem)
    have hin : insert t F ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,packing_insert G F hpack t ht hdis⟩
    have hb := hmax (insert t F) hin
    have hc : (insert t F).card = F.card+1 := by
      first | exact Finset.card_insert_of_notMem hnot | exact Finset.card_insert_of_not_mem hnot
    rw [hc] at hb
    omega
  let s : Setoid {v : V // v ∉ E} := {
    r := fun x y => G x.val y.val = false
    iseqv := ⟨fun x => hG.2 x.val,
      fun {x y} h => (hG.1 y.val x.val).trans h,
      fun {x y z} hxy hyz => htrans x y z hxy hyz⟩ }
  exact ⟨E,hE,s,fun _ _ => Iff.rfl⟩

/-- The Cauchy-Schwarz part of the spectral packing estimate: positive tail
mass against projection weights bounded by one. -/
theorem positive_projection_budget {ι : Type} [Fintype ι]
    (lam p : ι → ℝ) (D q : ℝ) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hLam : ∀ i, 0 ≤ lam i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hE : ∑ i, (lam i)^2 ≤ D^2) (htrace : ∑ i, p i ≤ q) :
    ∑ i, lam i * p i ≤ D*Real.sqrt q := by
  have hp2 : (∑ i, (p i)^2) ≤ q := by
    apply le_trans _ htrace
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam p
  have hprod : (∑ i, (lam i)^2) * (∑ i, (p i)^2) ≤ D^2*q :=
    mul_le_mul hE hp2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg D)
  have hs : (∑ i, lam i*p i)^2 ≤ (D*Real.sqrt q)^2 := by
    rw [mul_pow,Real.sq_sqrt hq]
    exact hcs.trans hprod
  have hnon : 0 ≤ D*Real.sqrt q := mul_nonneg hD (Real.sqrt_nonneg _)
  by_contra! hn
  have hx := mul_pos (sub_pos.mpr hn) (show 0 < (∑ i, lam i*p i)+D*Real.sqrt q by linarith)
  nlinarith only [hs,hx]

end UnifiedSpectralRigidityLean.V05
