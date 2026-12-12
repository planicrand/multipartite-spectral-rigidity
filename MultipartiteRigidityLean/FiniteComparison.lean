import MultipartiteRigidityLean.ContinuousTemplates
import MultipartiteRigidityLean.Cospectrality
import MultipartiteRigidityLean.AlgebraicLimits

namespace MultipartiteRigidityLean
open Filter Topology

theorem template_balanced_dichotomy {r : ℕ} (hr : 3 ≤ r) (T : Template r) :
    (∀ᶠ n in atTop, Iso (graph T n) (balanced r n)) ∨
      (∀ᶠ n in atTop, ¬ Iso (graph T n) (balanced r n)) := by
  have hr' : 2 ≤ r := by omega
  have hr0 : 0 < r := by omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  let d := 2*(gap (r:ℝ))^2
  have hd : (0:ℝ) < d := by
    have h := gap_pos hrR
    dsimp [d]
    positivity
  let i : Fin r := ⟨0,hr0⟩
  have hs (xs : List ℝ) : sqL2 xs xs = 0 := by
    induction xs with
    | nil => simp [sqL2]
    | cons x xs ih => change (x-x)^2 + sqL2 xs xs = 0; simp [ih]
  by_cases hz : limitSqL2 T = 0
  · left
    have hsmall : limitSqL2 T ≤ d := by rw [hz]; exact hd.le
    have hg : ∀ᶠ n in atTop, sqL2 (templateRoots T n) (balancedRoots r n) <
        sqL2 (templateRoots (spare r i) n) (balancedRoots r n) := by
      apply (template_sqL2_limit hr' T).eventually_lt (template_sqL2_limit hr' (spare r i))
      rw [hz,(spare_limit_values hr i).2]
      exact hd
    filter_upwards [hg,template_small_limit_has_shape hr T i (Or.inl hsmall),
      templateRoots_eventually_spectrum T,templateRoots_eventually_spectrum (spare r i)]
      with n hn hshape hT hsp
    rcases hshape with hbal | hin
    · exact hbal
    · have he := iso_spectrum_unique hin hT hsp
      exact False.elim (lt_irrefl _ (he ▸ hn))
  · right
    have hnpos : 0 < limitSqL2 T := by
      have hh : 0 ≤ limitSqL2 T := by
        unfold limitSqL2
        exact add_nonneg (add_nonneg (sq_nonneg _) (frobeniusSq_nonneg _)) (frobeniusSq_nonneg _)
      exact lt_of_le_of_ne hh (Ne.symm hz)
    have he := (tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (template_sqL2_limit hr' T) hnpos
    filter_upwards [he,templateRoots_eventually_spectrum T,eventually_gt_atTop (0:ℕ)] with n hn ht hnp
    intro hi
    have hh := iso_spectrum_unique hi ht (balanced_spectrum hr0 hnp)
    rw [hh,hs] at hn
    exact (lt_irrefl _ hn)

theorem finite_template_comparison {r : ℕ} (hr : 3 ≤ r) (F : Finset (Template r))
    (p : SpectralCostKind) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      (∀ T ∈ F, Iso (graph T n) (balanced r n) ↔ Iso (graph T m) (balanced r m)) ∧
      (∀ T ∈ F, ∀ U ∈ F,
        spectralCost p.eval (templateRoots T n) (balancedRoots r n) ≤
          spectralCost p.eval (templateRoots U n) (balancedRoots r n) ↔
        spectralCost p.eval (templateRoots T m) (balancedRoots r m) ≤
          spectralCost p.eval (templateRoots U m) (balancedRoots r m)) := by
  classical
  have hunif : ∀ᶠ n in atTop, ∀ T ∈ F.toList,
      Iso (graph T n) (balanced r n) ↔ (∀ᶠ k in atTop, Iso (graph T k) (balanced r k)) := by
    apply eventually_list_mem
    intro T _
    rcases template_balanced_dichotomy hr T with h | h
    · filter_upwards [h] with n hn
      exact ⟨fun _ => h,fun _ => hn⟩
    · filter_upwards [h] with n hn
      exact ⟨fun hz => False.elim (hn hz),fun he => False.elim ((h.and he).exists.elim
        (fun _ h => h.1 h.2))⟩
  let cost (T : Template r) (n : ℕ) := spectralCost p.eval (templateRoots T n) (balancedRoots r n)
  have hcost : ∀ᶠ n in atTop, ∀ T ∈ F.toList, ∀ U ∈ F.toList,
      cost T n ≤ cost U n ↔ (∀ᶠ k in atTop, cost T k ≤ cost U k) := by
    apply eventually_list_mem
    intro T _
    apply eventually_list_mem
    intro U _
    have h := realTemplateCost_eventual_order (by omega : 2 ≤ r) T U p
    rcases h with h | h | h
    · have h' : ∀ᶠ k in atTop, cost T k ≤ cost U k := h.mono (fun _ h => h.le)
      filter_upwards [h'] with n hn
      exact ⟨fun _ => h',fun _ => hn⟩
    · have h' : ∀ᶠ k in atTop, cost T k ≤ cost U k := h.mono (fun _ h => h.le)
      filter_upwards [h'] with n hn
      exact ⟨fun _ => h',fun _ => hn⟩
    · filter_upwards [h] with n hn
      exact ⟨fun hz => False.elim (not_le_of_gt hn hz),fun he => False.elim ((h.and he).exists.elim
        (fun _ h => not_le_of_gt h.1 h.2))⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hunif.and hcost)
  refine ⟨N,fun n m hn hm => ⟨?_,?_⟩⟩
  · intro T hT
    exact ((hN n hn).1 T (by simpa using hT)).trans (((hN m hm).1 T (by simpa using hT)).symm)
  · intro T hT U hU
    exact ((hN n hn).2 T (by simpa using hT) U (by simpa using hU)).trans
      (((hN m hm).2 T (by simpa using hT) U (by simpa using hU)).symm)

def TemplateMinimizes {r : ℕ} (F : Finset (Template r)) (p : SpectralCostKind)
    (n : ℕ) (T : Template r) : Prop :=
  T ∈ F ∧ ¬ Iso (graph T n) (balanced r n) ∧
    ∀ U ∈ F, ¬ Iso (graph U n) (balanced r n) →
      spectralCost p.eval (templateRoots T n) (balancedRoots r n) ≤
        spectralCost p.eval (templateRoots U n) (balancedRoots r n)

theorem finite_template_minimizers_eventually_constant {r : ℕ} (hr : 3 ≤ r)
    (F : Finset (Template r)) (p : SpectralCostKind) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ T : Template r,
      TemplateMinimizes F p n T ↔ TemplateMinimizes F p m T := by
  obtain ⟨N,hN⟩ := finite_template_comparison hr F p
  refine ⟨N,fun n m hn hm T => ?_⟩
  obtain ⟨hbal,hcost⟩ := hN n m hn hm
  constructor
  · rintro ⟨hT,hT0,hmin⟩
    refine ⟨hT,(not_congr (hbal T hT)).1 hT0,?_⟩
    intro U hU hU0
    exact (hcost T hT U hU).1 (hmin U hU ((not_congr (hbal U hU)).2 hU0))
  · rintro ⟨hT,hT0,hmin⟩
    refine ⟨hT,(not_congr (hbal T hT)).2 hT0,?_⟩
    intro U hU hU0
    exact (hcost T hT U hU).2 (hmin U hU ((not_congr (hbal U hU)).1 hU0))

end MultipartiteRigidityLean
