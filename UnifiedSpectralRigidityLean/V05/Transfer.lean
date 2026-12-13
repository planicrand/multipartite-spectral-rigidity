import UnifiedSpectralRigidityLean.V05.Statements

/-! The final minimization step, separated from spectral estimates. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean

/-- Elementary candidate facts not supplied by the joint comparison itself. -/
def CandidateFactsStatement : Prop :=
  ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
    (∀ i : Fin r, ∀ hs ys, IsSpectrum (graph (spare r i) n) hs →
      IsSpectrum (balanced r n) ys → sqL2 hs ys < 2) ∧
    (∀ p q : Fin r × Fin n, p.1 ≠ q.1 → ¬ Iso (edgeMinus r n p q) (balanced r n)) ∧
    (∀ p q a b : Fin r × Fin n, p.1 ≠ q.1 → a.1 ≠ b.1 →
      Iso (edgeMinus r n p q) (edgeMinus r n a b))

/-- The only serious competitors are those with distance at most the candidate.
This bridge works on the actual graphs, not on an abstract list of values. -/
theorem uniqueSqNearest_of_identification {r n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (F : Adj V) (hF : IsSimple F) (hF0 : ¬ Iso F (balanced r n))
    (zs : List ℝ) (hz : IsSpectrum F zs)
    (identify : ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) →
      ∀ xs ys, IsSpectrum G xs → IsSpectrum (balanced r n) ys →
        sqL2 xs ys ≤ sqL2 zs ys → Iso G F) : UniqueSqNearest r n F := by
  refine ⟨hF,hF0,zs,hz,?_⟩
  intro G hG hG0 xs ys hx hy
  have sameCost (hi : Iso G F) : sqL2 xs ys = sqL2 zs ys := by
    rw [iso_spectrum_unique hi hx hz]
  constructor
  · by_contra! h
    exact (ne_of_lt h) (sameCost (identify G hG hG0 xs ys hx hy h.le))
  · exact ⟨fun h => identify G hG hG0 xs ys hx hy h.ge, fun hi => (sameCost hi).symm⟩

/-- Theorem 1.1's graph-level transition follows from the six-family theorem,
strict analytic comparisons, and the elementary candidate facts. -/
theorem jointPhase_from_reduction (hSix : SixFamilyReductionStatement)
    (hCmp : JointComparisonStatement) (hFacts : CandidateFactsStatement) : JointPhaseStatement := by
  obtain ⟨r₁,n₁,hSix⟩ := hSix
  obtain ⟨r₂,n₂,hCmp⟩ := hCmp
  obtain ⟨r₃,n₃,hFacts⟩ := hFacts
  let R := max 3 (max r₁ (max r₂ r₃))
  let N := max 1 (max n₁ (max n₂ n₃))
  refine ⟨R,N,?_⟩
  intro r hr n hn
  have hr' : 3 ≤ r := (le_max_left _ _).trans hr
  have hn' : 1 ≤ n := (le_max_left _ _).trans hn
  have hr1 : r₁ ≤ r := (le_max_left r₁ (max r₂ r₃)).trans ((le_max_right 3 _).trans hr)
  have hn1 : n₁ ≤ n := (le_max_left n₁ (max n₂ n₃)).trans ((le_max_right 1 _).trans hn)
  have hr2 : r₂ ≤ r := (le_max_left r₂ r₃).trans ((le_max_right r₁ _).trans ((le_max_right 3 _).trans hr))
  have hn2 : n₂ ≤ n := (le_max_left n₂ n₃).trans ((le_max_right n₁ _).trans ((le_max_right 1 _).trans hn))
  have hr3 : r₃ ≤ r := (le_max_right r₂ r₃).trans ((le_max_right r₁ _).trans ((le_max_right 3 _).trans hr))
  have hn3 : n₃ ≤ n := (le_max_right n₂ n₃).trans ((le_max_right n₁ _).trans ((le_max_right 1 _).trans hn))
  have hf := hFacts r hr3 n hn3
  have hc := hCmp r hr2 n hn2
  let p₀ : Fin r × Fin n := (⟨0,by omega⟩,⟨0,by omega⟩)
  let q₀ : Fin r × Fin n := (⟨1,by omega⟩,⟨0,by omega⟩)
  have hpq₀ : p₀.1 ≠ q₀.1 := by
    intro he
    have hv := congrArg Fin.val he
    change (0:ℕ) = 1 at hv
    omega
  constructor
  · intro hregion i
    obtain ⟨hs,hhs⟩ := spectrum_exists_finite (graph (spare r i) n) (graph_simple _)
    apply uniqueSqNearest_of_identification _ (graph_simple _) (spare_not_balanced hr' (by omega) i) hs hhs
    intro G hG hG0 xs ys hx hy hle
    have hsmall := hle.trans_lt (hf.1 i hs ys hhs hy)
    have hcases := hSix r hr1 n hn1 G hG xs ys hx hy hsmall.le
    have hcomp := hc ys hy i hs hhs
    rcases hcases with h0 | hH | hI | hZ | hU | hM | hP
    · exact False.elim (hG0 h0)
    · obtain ⟨j,hj⟩ := hH
      exact graphIso_trans hj (spare_iso_swap j i)
    · obtain ⟨j,k,hjk,hi⟩ := hI
      exact False.elim (not_lt_of_ge hle (hcomp.1 j k hjk xs (isSpectrum_of_iso (graphIso_symm hi) hx)))
    · obtain ⟨j,hi⟩ := hZ
      exact False.elim (not_lt_of_ge hle (hcomp.2.1 j xs (isSpectrum_of_iso (graphIso_symm hi) hx)))
    · obtain ⟨j,hi⟩ := hU
      exact False.elim (not_lt_of_ge hle (hcomp.2.2.1 j xs (isSpectrum_of_iso (graphIso_symm hi) hx)))
    · obtain ⟨p,q,hpq,hi⟩ := hM
      exact False.elim (not_lt_of_ge hle ((hcomp.2.2.2 p q hpq xs (isSpectrum_of_iso (graphIso_symm hi) hx)).2.1 hregion))
    · obtain ⟨a,b,hab,hne,hi⟩ := hP
      obtain ⟨es,he⟩ := spectrum_exists_finite (edgeMinus r n p₀ q₀) (edgeMinus_simple hpq₀)
      have hm := hcomp.2.2.2 p₀ q₀ hpq₀ es he
      have hstrict := (hm.2.1 hregion).trans (hm.1 a b hab hne xs (isSpectrum_of_iso (graphIso_symm hi) hx))
      exact False.elim (not_lt_of_ge hle hstrict)
  · intro hregion p q hpq
    obtain ⟨es,hes⟩ := spectrum_exists_finite (edgeMinus r n p q) (edgeMinus_simple hpq)
    apply uniqueSqNearest_of_identification _ (edgeMinus_simple hpq) (hf.2.1 p q hpq) es hes
    intro G hG hG0 xs ys hx hy hle
    let i : Fin r := ⟨0,by omega⟩
    obtain ⟨hs,hhs⟩ := spectrum_exists_finite (graph (spare r i) n) (graph_simple _)
    have hcomp := hc ys hy i hs hhs
    have hm := hcomp.2.2.2 p q hpq es hes
    have hEH := hm.2.2 hregion
    have hsmall := hle.trans_lt (hEH.trans (hf.1 i hs ys hhs hy))
    have hcases := hSix r hr1 n hn1 G hG xs ys hx hy hsmall.le
    rcases hcases with h0 | hH | hI | hZ | hU | hM | hP
    · exact False.elim (hG0 h0)
    · obtain ⟨j,hj⟩ := hH
      have he := iso_spectrum_unique (graphIso_trans hj (spare_iso_swap j i)) hx hhs
      rw [he] at hle
      exact False.elim (not_lt_of_ge hle hEH)
    · obtain ⟨j,k,hjk,hi⟩ := hI
      exact False.elim (not_lt_of_ge hle (hEH.trans (hcomp.1 j k hjk xs (isSpectrum_of_iso (graphIso_symm hi) hx))))
    · obtain ⟨j,hi⟩ := hZ
      exact False.elim (not_lt_of_ge hle (hEH.trans (hcomp.2.1 j xs (isSpectrum_of_iso (graphIso_symm hi) hx))))
    · obtain ⟨j,hi⟩ := hU
      exact False.elim (not_lt_of_ge hle (hEH.trans (hcomp.2.2.1 j xs (isSpectrum_of_iso (graphIso_symm hi) hx))))
    · obtain ⟨a,b,hab,hi⟩ := hM
      exact graphIso_trans hi (hf.2.2 a b p q hab hpq)
    · obtain ⟨a,b,hab,hne,hi⟩ := hP
      exact False.elim (not_lt_of_ge hle (hm.1 a b hab hne xs (isSpectrum_of_iso (graphIso_symm hi) hx)))

end UnifiedSpectralRigidityLean.V05
