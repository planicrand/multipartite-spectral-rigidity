import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Polynomial.Basic

namespace MultipartiteRigidityLean
open Set Filter Topology Polynomial

/-- A continuous branch cannot enter or leave its zero branch if the
remaining polynomial factor stays nonzero at zero. -/
theorem continuous_constant_sign_of_residual {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    (f g : A → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ t, f t = 0 ∨ g t = 0) (hD : ∀ t, f t = 0 → g t ≠ 0) :
    (∀ t, f t = 0) ∨ (∀ t, f t < 0) ∨ (∀ t, 0 < f t) := by
  let Z : Set A := {t | f t = 0}
  have hZ : Z = {t | g t ≠ 0} := by
    ext t
    exact ⟨hD t,fun h => (hF t).resolve_right h⟩
  have hc : IsClosed Z := isClosed_eq hf continuous_const
  have ho : IsOpen Z := by
    rw [hZ]
    exact (isClosed_eq hg continuous_const).isOpen_compl
  rcases isClopen_iff.mp ⟨hc,ho⟩ with he | he
  · have hn (t : A) : f t ≠ 0 := by
      intro hh
      have ht : t ∈ Z := hh
      rwa [he] at ht
    let S : Set A := {t | f t < 0}
    have hS : S = {t | f t ≤ 0} := by
      ext t
      change f t < 0 ↔ f t ≤ 0
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hn t)⟩
    have hs : IsClopen S := ⟨by rw [hS]; exact isClosed_le hf continuous_const,
      isOpen_lt hf continuous_const⟩
    rcases isClopen_iff.mp hs with hS0 | hS1
    · right; right
      intro t
      apply lt_of_le_of_ne _ (hn t).symm
      apply le_of_not_gt
      intro ht
      have hh : t ∈ S := ht
      rwa [hS0] at hh
    · right; left
      intro t
      have ht : t ∈ S := by rw [hS1]; exact mem_univ t
      exact ht
  · left
    intro t
    have ht : t ∈ Z := by rw [he]; exact mem_univ t
    exact ht

theorem eventual_sign_of_residual (B : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hf : ContinuousOn f (Ioi B)) (hg : ContinuousOn (fun t => g t (f t)) (Ioi B))
    (hF : ∀ t > B, f t = 0 ∨ g t (f t) = 0) (hD : ∀ t > B, g t 0 ≠ 0) :
    (∀ᶠ t in atTop, f t = 0) ∨ (∀ᶠ t in atTop, f t < 0) ∨
      (∀ᶠ t in atTop, 0 < f t) := by
  let A := Ioi B
  haveI : PreconnectedSpace A := (isPreconnected_iff_preconnectedSpace).1 isPreconnected_Ioi
  have h := continuous_constant_sign_of_residual
    (fun t : A => f t) (fun t : A => g t (f t)) (continuousOn_iff_continuous_restrict.1 hf)
    (continuousOn_iff_continuous_restrict.1 hg)
    (fun t => hF t t.property)
    (fun t ht => by change f t = 0 at ht; simp only [ht]; exact hD t t.property)
  rcases h with h | h | h
  · exact Or.inl ((eventually_gt_atTop B).mono fun t ht => h ⟨t,ht⟩)
  · exact Or.inr (Or.inl ((eventually_gt_atTop B).mono fun t ht => h ⟨t,ht⟩))
  · exact Or.inr (Or.inr ((eventually_gt_atTop B).mono fun t ht => h ⟨t,ht⟩))

noncomputable def evalPlane (p : Polynomial (Polynomial ℝ)) (x y : ℝ) : ℝ :=
  p.eval₂ (evalRingHom x) y

theorem continuousOn_evalPlane (p : Polynomial (Polynomial ℝ)) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun x => evalPlane p x (f x)) s := by
  classical
  simp only [evalPlane,eval₂_eq_sum,Polynomial.sum]
  exact continuousOn_finset_sum _ (fun i _ =>
    ((p.coeff i).continuous.continuousOn).mul (hf.pow i))

theorem eventual_sign_of_plane_polynomial (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0)
    (B : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi B))
    (hF : ∀ᶠ t in atTop, evalPlane p t (f t) = 0) :
    (∀ᶠ t in atTop, f t = 0) ∨ (∀ᶠ t in atTop, f t < 0) ∨
      (∀ᶠ t in atTop, 0 < f t) := by
  let m := p.natTrailingDegree
  have hd : X^m ∣ p := X_pow_dvd_iff.2 (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨q,hq⟩ := hd
  have hzero : q.coeff 0 ≠ 0 := by
    have he : p.coeff m = q.coeff 0 := by
      calc
        _ = (X^m*q).coeff (0+m) := by rw [zero_add,← hq]
        _ = _ := coeff_X_pow_mul q m 0
    intro hz
    exact hp (trailingCoeff_eq_zero.1 (he.trans hz))
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 hF
  obtain ⟨B₁,hB₁⟩ := (q.coeff 0).roots.toFinset.finite_toSet.bddAbove
  let C := max B (max B₀ B₁)
  have hsub : Ioi C ⊆ Ioi B := fun x hx => show B < x from lt_of_le_of_lt (le_max_left B (max B₀ B₁)) hx
  refine eventual_sign_of_residual C f (evalPlane q) (hf.mono hsub)
    (continuousOn_evalPlane q (hf.mono hsub)) ?_ ?_
  · intro t ht
    have h := hB₀ t (le_of_lt (lt_of_le_of_lt
      ((le_max_left B₀ B₁).trans (le_max_right B (max B₀ B₁))) ht))
    rw [hq,evalPlane,eval₂_mul,eval₂_pow,eval₂_X,mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (by by_contra hh; exact (pow_ne_zero m hh) h)
    · exact Or.inr h
  · intro t ht
    have ht' : B₁ < t := lt_of_le_of_lt
      ((le_max_right B₀ B₁).trans (le_max_right B (max B₀ B₁))) ht
    intro h
    have hn : (q.coeff 0).eval t = 0 := by simpa [evalPlane,eval₂_at_zero] using h
    have hm : t ∈ (q.coeff 0).roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hzero).2 hn)
    exact (not_le_of_gt ht') (hB₁ hm)

end MultipartiteRigidityLean
