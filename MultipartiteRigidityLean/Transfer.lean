import MultipartiteRigidityLean.Model

/-! Final finite-template transfer once stability, limits, and strict gaps are
available. No uniform gap over an infinite set is assumed. -/
namespace MultipartiteRigidityLean

open Filter
open scoped Topology

theorem eventually_strict_of_limits {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hab : a < b) :
    ∀ᶠ n in atTop, f n < g n :=
  hf.eventually_lt hg hab

theorem finite_family_strict {T : Type} (templates : Finset T)
    (cost : T → ℕ → ℝ) (value : T → ℝ) (candidate : T)
    (hlim : ∀ t, Tendsto (cost t) atTop (𝓝 (value t)))
    (hgap : ∀ t ∈ templates, value candidate < value t) :
    ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ templates, cost candidate n < cost t n := by
  classical
  have h : ∀ᶠ n in atTop, ∀ t ∈ templates, cost candidate n < cost t n := by
    induction templates using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert t s ht ih =>
      have ha : ∀ᶠ n in atTop, cost candidate n < cost t n :=
        eventually_strict_of_limits (hlim candidate) (hlim t) (hgap t (by simp))
      have hb := ih (fun u hu => hgap u (Finset.mem_insert_of_mem hu))
      filter_upwards [ha,hb] with n hn hm u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hn
      · exact hm u hu
  exact Filter.eventually_atTop.mp h

/-- The finite family need only cover serious competitors. A competitor outside
the sublevel set is already worse; members not representing the candidate are
excluded by the strict limiting gap. -/
theorem eventual_unique_of_finite_cover {T G : Type} (bad : Finset T)
    (tCost : T → ℕ → ℝ) (v : T → ℝ) (target : T)
    (Cost : ℕ → G → ℝ) (candidate : ℕ → G) (same : ℕ → G → Prop)
    (hCost : ∀ n, tCost target n = Cost n (candidate n))
    (hsame : ∀ n g, same n g → Cost n g = Cost n (candidate n))
    (lim : ∀ t, Tendsto (tCost t) atTop (𝓝 (v t)))
    (gap : ∀ t ∈ bad, v target < v t)
    (cover : ∀ᶠ n in atTop, ∀ g, Cost n g ≤ Cost n (candidate n) → ¬ same n g →
      ∃ t ∈ bad, Cost n g = tCost t n) :
    ∀ᶠ n in atTop, ∀ g, Cost n (candidate n) ≤ Cost n g ∧
      (Cost n (candidate n) = Cost n g ↔ same n g) := by
  obtain ⟨m,hm⟩ := finite_family_strict bad tCost v target lim gap
  have he : ∀ᶠ n : ℕ in atTop, m ≤ n := eventually_ge_atTop m
  filter_upwards [cover,he] with n hn hmn g
  have identify : Cost n g ≤ Cost n (candidate n) → same n g := by
    intro hg
    by_contra hs
    obtain ⟨t,ht,heq⟩ := hn g hg hs
    have hlt := hm n hmn t ht
    rw [hCost, ← heq] at hlt
    exact (not_lt_of_ge hg) hlt
  constructor
  · by_contra! h
    exact (ne_of_lt h) (hsame n g (identify h.le))
  · exact ⟨fun h => identify (le_of_eq h.symm), fun h => (hsame n g h).symm⟩

end MultipartiteRigidityLean
