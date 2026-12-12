import MultipartiteRigidityLean.MixedPart
import MultipartiteRigidityLean.PartCount

namespace MultipartiteRigidityLean

/-- A uniform bound on the positive tail rules out distinguishing two
vertices of one core part by an exceptional vertex. Choosing the large
class cutoff sufficiently large eliminates the need to trim minorities. -/
theorem uniform_incidence_of_large_classes {N L r : ℕ} (hr : 1 < r)
    (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ} (hx : IsSpectrum A xs)
    {D : ℝ} (hD : 0 < D) (hL : 64*D < (L:ℝ)) (hbig : 2*D*(D+4) < (L:ℝ))
    (hE : exceptionalEnergy r xs ≤ D^2) (c : Fin N → Option (Fin r))
    (hc : ∀ i, ∃ v, c v = some i)
    (hlarge : ∀ v i, c v = some i → v ∉ smallVertices A L)
    (hcore : ∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j))
    (hsat : ∀ v w, Twins A v w → c v = c w)
    (x v w : Fin N) (i : Fin r) (hx0 : c x = none)
    (hv : c v = some i) (hw : c w = some i) : A x v = A x w := by
  classical
  have hsplit (v₀ v₁ : Fin N) (hv₀ : c v₀ = some i) (hv₁ : c v₁ = some i)
      (ha₀ : A x v₀ = true) (ha₁ : A x v₁ = false) : False := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin r) (by simpa using hr) i
    obtain ⟨v₂,hv₂⟩ := hc j
    let v' : Fin 3 → Fin N := ![v₀,v₁,v₂]
    let lab' : Fin 3 → Fin r := ![i,i,j]
    have clab (k : Fin 3) : c (v' k) = some (lab' k) := by
      fin_cases k <;> simp [v',lab',hv₀,hv₁,hv₂]
    have hx_dist (k : Fin 3) : ¬ Twins A (v' k) x := by
      intro h
      have hh := hsat (v' k) x h
      rw [clab,hx0] at hh
      contradiction
    have hz (k : Fin 3) : ∃ a, largeLab A L (v' k) = some a := by
      cases he : largeLab A L (v' k) with
      | none => exact (hlarge _ _ (clab k) ((largeLab_is_removed _ _ _).mp he)).elim
      | some a => exact ⟨a,rfl⟩
    let a (k : Fin 3) := Classical.choose (hz k)
    have hla (k : Fin 3) : largeLab A L (v' k) = some (a k) := Classical.choose_spec (hz k)
    have hrow (k : Fin 3) : A (v' k) = (a k).val := (largeLab_iff A L _ _).mp (hla k)
    have hn01 : ¬ Twins A v₀ v₁ := by
      intro h
      have he := congrFun h x
      rw [hA.1 v₀ x,hA.1 v₁ x,ha₀,ha₁] at he
      contradiction
    have hn02 : ¬ Twins A v₀ v₂ := by
      intro h
      have he := hsat _ _ h
      rw [hv₀,hv₂,Option.some.injEq] at he
      exact hj he.symm
    have hn12 : ¬ Twins A v₁ v₂ := by
      intro h
      have he := hsat _ _ h
      rw [hv₁,hv₂,Option.some.injEq] at he
      exact hj he.symm
    have hai : Function.Injective a := by
      intro k l hkl
      have ht : Twins A (v' k) (v' l) :=
        (hrow k).trans ((congrArg Subtype.val hkl).trans (hrow l).symm)
      fin_cases k <;> fin_cases l <;> simp [v'] at ht ⊢
      all_goals first | rfl | exact (hn01 ht).elim | exact (hn02 ht).elim |
        exact (hn12 ht).elim | exact (hn01 ht.symm).elim | exact (hn02 ht.symm).elim |
        exact (hn12 ht.symm).elim
    obtain ⟨g,hg,hgLab⟩ := lift_large_labels (largeLab A L) (largeLab_card A) a hai
    have ht (z : Fin 3 × Fin L) : Twins A (g z) (v' z.1) :=
      ((largeLab_iff A L _ _).mp (hgLab z)).trans (hrow z.1).symm
    let f : MixedVertices L → Fin N := Sum.elim g (fun _ => x)
    have hf : Function.Injective f := by
      rintro (z|u) (y|u') he
      · exact congrArg Sum.inl (hg he)
      · have hh : g z = x := he
        exact (hx_dist z.1 (hh ▸ (ht z).symm)).elim
      · have hh : g y = x := he.symm
        exact (hx_dist y.1 (hh ▸ (ht y).symm)).elim
      · cases u; cases u'; rfl
    let b := A x v₂
    have hform (z y : MixedVertices L) : A (f z) (f y) = mixedAdj b z y := by
      cases z with
      | inr u =>
        cases y with
        | inr u' => exact hA.2 x
        | inl y =>
          change A x (g y) = _
          rw [twins_uniform A hA (rfl : Twins A x x) (ht y)]
          obtain ⟨k,l⟩ := y
          fin_cases k <;> simp [v',b,mixedAdj,ha₀,ha₁,show (2:Fin 3).val = 2 by decide]
      | inl z =>
        cases y with
        | inr u =>
          change A (g z) x = _
          rw [hA.1 (g z) x,twins_uniform A hA (rfl : Twins A x x) (ht z)]
          obtain ⟨k,l⟩ := z
          fin_cases k <;> simp [v',b,mixedAdj,ha₀,ha₁,show (2:Fin 3).val = 2 by decide]
        | inl y =>
          change A (g z) (g y) = _
          rw [twins_uniform A hA (ht z) (ht y), hcore _ _ _ _ (clab z.1) (clab y.1)]
          obtain ⟨k,l⟩ := z
          obtain ⟨k',l'⟩ := y
          fin_cases k <;> fin_cases k' <;> simp [lab',mixedAdj,hj,Ne.symm hj,show (2:Fin 3).val = 2 by decide]
    have htally := mixed_part_tally A hA hx hD hL hbig b f hf hform
    have hone := positive_tally_le_one_of_energy hx.2.1 hD.le hE
    omega
  cases h1 : A x v <;> cases h2 : A x w
  · rfl
  · exact (hsplit w v hw hv h2 h1).elim
  · exact (hsplit v w hv hw h1 h2).elim
  · rfl

end MultipartiteRigidityLean
