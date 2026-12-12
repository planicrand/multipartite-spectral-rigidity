import MultipartiteRigidityLean.StructuralStability
import MultipartiteRigidityLean.FiniteTemplates
import MultipartiteRigidityLean.TemplateReduction
import MultipartiteRigidityLean.ReducedGraphs

namespace MultipartiteRigidityLean
open Filter Topology
open scoped Matrix

theorem l1_nonneg (xs ys : List ℝ) : 0 ≤ l1 xs ys := by
  induction xs generalizing ys with
  | nil => simp [l1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [l1]
    | cons y ys =>
      change 0 ≤ |x-y|+l1 xs ys
      exact add_nonneg (abs_nonneg _) (ih ys)

theorem sqL2_le_l1_sq (xs ys : List ℝ) : sqL2 xs ys ≤ (l1 xs ys)^2 := by
  induction xs generalizing ys with
  | nil => simp [l1,sqL2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [l1,sqL2]
    | cons y ys =>
      change (x-y)^2 + sqL2 xs ys ≤ (|x-y| + l1 xs ys)^2
      rw [← sq_abs (x-y)]
      nlinarith only [ih ys,mul_nonneg (abs_nonneg (x-y)) (l1_nonneg xs ys)]

theorem limitL1_nonneg {r : ℕ} (hr : 0 < r) (T : Template r) : 0 ≤ limitL1 T := by
  rw [← correctionList_abs_sum hr T]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg a

theorem template_small_limit_has_shape {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r)
    (hv : limitSqL2 T ≤ 2*(gap (r:ℝ))^2 ∨ limitL1 T ≤ 2*gap (r:ℝ)) :
    ∀ᶠ n in atTop, Iso (graph T n) (balanced r n) ∨ Iso (graph T n) (graph (spare r i) n) := by
  have h2 : limitSqL2 T ≤ 2*(gap (r:ℝ))^2 := by
    rcases hv with h | h
    · exact h
    · have hpow := pow_le_pow_left₀ (limitL1_nonneg (by omega : 0 < r) T) h 2
      have hineq := limit_two_distance_inequality (by omega : 2 ≤ r) T
      nlinarith only [hpow,hineq]
  obtain ⟨U,hu,hiso,h2eq,_⟩ := reduced_template_exists hr T h2
  rcases reduced_l2_classification hr U hu (h2eq ▸ h2) with h | h
  · have he := template_eq_plain U h.1 h.2
    filter_upwards [hiso] with n hn
    rw [he] at hn
    exact Or.inl (graphIso_trans hn plain_graph_iso)
  · obtain ⟨j,hj,hinc,hoff⟩ := h
    have he := template_eq_spare U j hj hinc hoff
    filter_upwards [hiso] with n hn
    rw [he] at hn
    exact Or.inr (graphIso_trans hn (spare_iso_swap j i))

theorem template_eventually_shape_or_worse {r : ℕ} (hr : 3 ≤ r) (T : Template r) (i : Fin r) :
    ∀ᶠ n in atTop, Iso (graph T n) (balanced r n) ∨
      Iso (graph T n) (graph (spare r i) n) ∨
      (l1 (templateRoots (spare r i) n) (balancedRoots r n) <
        l1 (templateRoots T n) (balancedRoots r n) ∧
      sqL2 (templateRoots (spare r i) n) (balancedRoots r n) <
        sqL2 (templateRoots T n) (balancedRoots r n)) := by
  by_cases h : limitSqL2 T ≤ 2*(gap (r:ℝ))^2 ∨ limitL1 T ≤ 2*gap (r:ℝ)
  · filter_upwards [template_small_limit_has_shape hr T i h] with n hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
  · push_neg at h
    have hr' : 2 ≤ r := by omega
    obtain ⟨hv1,hv2⟩ := spare_limit_values hr i
    have h₁ : limitL1 (spare r i) < limitL1 T := hv1.trans_lt h.2
    have h₂ : limitSqL2 (spare r i) < limitSqL2 T := hv2.trans_lt h.1
    filter_upwards [(template_l1_limit hr' (spare r i)).eventually_lt (template_l1_limit hr' T) h₁,
      (template_sqL2_limit hr' (spare r i)).eventually_lt (template_sqL2_limit hr' T) h₂] with n h₁ h₂
    exact Or.inr (Or.inr ⟨h₁,h₂⟩)

theorem spare_cost_small {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    ∀ᶠ n in atTop, l1 (templateRoots (spare r i) n) (balancedRoots r n) < 3 ∧
      sqL2 (templateRoots (spare r i) n) (balancedRoots r n) < 9 := by
  have hr' : 2 ≤ r := by omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hgap := (gap_lt_baseline hrR).trans (baseline_lt_one hrR)
  have hgapSq := pow_lt_pow_left₀ hgap (gap_pos hrR).le (by decide : 2 ≠ 0)
  obtain ⟨hv1,hv2⟩ := spare_limit_values hr i
  have h₁ : limitL1 (spare r i) < 3 := by rw [hv1]; linarith only [hgap]
  have h₂ : limitSqL2 (spare r i) < 9 := by rw [hv2]; linarith only [hgapSq]
  filter_upwards [(template_l1_limit hr' (spare r i)).eventually_lt tendsto_const_nhds h₁,
    (template_sqL2_limit hr' (spare r i)).eventually_lt tendsto_const_nhds h₂] with n h₁ h₂
  exact ⟨h₁,h₂⟩

theorem eventual_nearest_fixed_part {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    ∀ᶠ n in atTop, ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) →
      ∀ xs ys zs : List ℝ, IsSpectrum G xs → IsSpectrum (balanced r n) ys →
        IsSpectrum (graph (spare r i) n) zs →
        (l1 zs ys ≤ l1 xs ys ∧ (l1 zs ys = l1 xs ys ↔ Iso G (graph (spare r i) n))) ∧
        (sqL2 zs ys ≤ sqL2 xs ys ∧ (sqL2 zs ys = sqL2 xs ys ↔ Iso G (graph (spare r i) n))) := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨C,n₀,hstab⟩ := uniform_stability r hr 3 (by norm_num)
  let S : Set (Template r) := {T | T.exc ≤ C ∧ ∀ i, (T.offset i).natAbs ≤ C}
  have hS : S.Finite := finite_bounded_templates r C
  let F := hS.toFinset
  have hE : ∀ᶠ n in atTop, ∀ T ∈ F.toList,
      IsSpectrum (graph T n) (templateRoots T n) ∧
      (Iso (graph T n) (balanced r n) ∨ Iso (graph T n) (graph (spare r i) n) ∨
        (l1 (templateRoots (spare r i) n) (balancedRoots r n) <
          l1 (templateRoots T n) (balancedRoots r n) ∧
         sqL2 (templateRoots (spare r i) n) (balancedRoots r n) <
          sqL2 (templateRoots T n) (balancedRoots r n))) :=
    eventually_list_mem atTop F.toList _ (fun T _ => (templateRoots_eventually_spectrum T).and
      (template_eventually_shape_or_worse hr T i))
  filter_upwards [hE,eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ),
    templateRoots_eventually_spectrum (spare r i),spare_cost_small hr i]
    with n he hn hnpos hsp hcost G hG hG0 xs ys zs hx hy hz
  have hy' : ys = balancedRoots r n := by
    apply ordered_roots_unique hy.2.1 (balanced_spectrum hr0 hnpos).2.1
    rw [hy.2.2,(balanced_spectrum hr0 hnpos).2.2]
  have hz' : zs = templateRoots (spare r i) n := by
    apply ordered_roots_unique hz.2.1 hsp.2.1
    rw [hz.2.2,hsp.2.2]
  subst ys
  subst zs
  have identify (h : l1 (templateRoots (spare r i) n) (balancedRoots r n) ≥ l1 xs (balancedRoots r n) ∨
      sqL2 (templateRoots (spare r i) n) (balancedRoots r n) ≥ sqL2 xs (balancedRoots r n)) :
      Iso G (graph (spare r i) n) := by
    have hD : sqL2 xs (balancedRoots r n) ≤ (3:ℝ)^2 := by
      rcases h with ha | hb
      · have hbound := ha.trans_lt hcost.1
        have hs := pow_le_pow_left₀ (l1_nonneg xs (balancedRoots r n)) hbound.le 2
        exact (sqL2_le_l1_sq xs _).trans hs
      · linarith only [hb,hcost.2]
    obtain ⟨T,hT,hT',_,hi⟩ := hstab n hn G hG xs _ hx (balanced_spectrum hr0 hnpos) hD
    have hm : T ∈ S := ⟨hT,hT'⟩
    have hm' : T ∈ F.toList := by simpa [F] using hm
    obtain ⟨hTspec,hcases⟩ := he T hm'
    have hxs : xs = templateRoots T n := iso_spectrum_unique hi hx hTspec
    rcases hcases with hT0 | hTi | hstrict
    · exact False.elim (hG0 (graphIso_trans hi hT0))
    · exact graphIso_trans hi hTi
    · rw [hxs] at h
      rcases h with ha | hb
      · exact False.elim (not_lt_of_ge ha hstrict.1)
      · exact False.elim (not_lt_of_ge hb hstrict.2)
  have coincide (h : Iso G (graph (spare r i) n)) : xs = templateRoots (spare r i) n :=
    iso_spectrum_unique h hx hsp
  constructor
  · constructor
    · by_contra! h
      have hc := coincide (identify (Or.inl h.le))
      simp [hc] at h
    · constructor
      · intro h
        exact identify (Or.inl h.ge)
      · intro h
        rw [coincide h]
  · constructor
    · by_contra! h
      have hc := coincide (identify (Or.inr h.le))
      simp [hc] at h
    · constructor
      · intro h
        exact identify (Or.inr h.ge)
      · intro h
        rw [coincide h]

theorem eventual_nearest : EventualNearestStatement := by
  intro r hr
  have h : ∀ i : Fin r, _ := eventual_nearest_fixed_part hr
  exact Filter.eventually_atTop.mp (Filter.eventually_all.mpr h)

end MultipartiteRigidityLean
