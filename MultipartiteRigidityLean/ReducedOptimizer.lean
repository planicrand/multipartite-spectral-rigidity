import MultipartiteRigidityLean.MiddleColumn
import MultipartiteRigidityLean.UnitException

namespace MultipartiteRigidityLean
open Matrix
open scoped BigOperators Matrix

theorem singleton_middle_strict {r : ℕ} (hr : 3 ≤ r) (T : Template r) (hex : T.exc = 1)
    (j : Fin T.exc) (hk : 2 ≤ columnWeight T j) (hkr : columnWeight T j ≤ (r:ℝ)-2) :
    2*(gap (r:ℝ))^2 < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hN := singleton_middle_norm hr T hex j hk hkr
  have hg : (gap (r:ℝ))^2 < (baseline (r:ℝ))^2 :=
    pow_lt_pow_left₀ (gap_lt_baseline hrR) (gap_pos hrR).le (by decide : 2 ≠ 0)
  have hS : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR (by linarith) hkr) 2
  have hf := diagonal_sq_le_frobenius (smallBlock T) j
  unfold limitSqL2
  linarith only [hN,hg,hS,hf,sq_nonneg (topShift T)]

theorem unit_support_iff {r : ℕ} (T : Template r) (j : Fin T.exc)
    (hj : columnWeight T j = 1) :
    ∃ i : Fin r, ∀ a, T.incidence a j = decide (a=i) := by
  have hc : (supportOfColumn T j).card = 1 := by
    rw [columnWeight_eq_card] at hj
    exact_mod_cast hj
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i,fun a => ?_⟩
  have hai : T.incidence a j = true ↔ a=i := by
    calc
      T.incidence a j = true ↔ a ∈ supportOfColumn T j := by simp [supportOfColumn]
      _ ↔ a=i := by simp [hi]
  by_cases h : a=i
  · rw [hai.2 h,decide_eq_true h]
  · have hb : T.incidence a j = false := by
      cases he : T.incidence a j <;> simp_all
    simp [h,hb]

theorem reduced_l2_classification {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hred : ∀ j, columnWeight T j ≠ (r:ℝ)-1) (hval : limitSqL2 T ≤ 2*(gap (r:ℝ))^2) :
    (T.exc = 0 ∧ ∀ i, T.offset i = 0) ∨
      ∃ i : Fin r, T.exc = 1 ∧ (∀ a j, T.incidence a j = decide (a=i)) ∧
        ∀ a, T.offset a = if a=i then -1 else 0 := by
  classical
  by_cases hex : T.exc = 0
  · left
    refine ⟨hex,fun i => ?_⟩
    by_contra h
    exact (not_lt_of_ge hval) (no_exceptions_strict hr T hex ⟨i,h⟩)
  have ex : 0 < T.exc := Nat.pos_of_ne_zero hex
  have hmiddle (j : Fin T.exc) : (supportOfColumn T j).card ≤ r-2 := by
    have hle : (supportOfColumn T j).card ≤ r := by simpa using Finset.card_le_univ (supportOfColumn T j)
    have hn1 : (supportOfColumn T j).card ≠ r-1 := by
      intro he
      apply hred j
      rw [columnWeight_eq_card,he,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    have hnr : (supportOfColumn T j).card ≠ r := by
      intro he
      exact (not_lt_of_ge hval) (full_weight_strict hr T hred j (by rw [columnWeight_eq_card,he]))
    omega
  have hmidR (j : Fin T.exc) : columnWeight T j ≤ (r:ℝ)-2 := by
    have he : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
    rw [← he,columnWeight_eq_card]
    exact_mod_cast hmiddle j
  have hj : ∃ j : Fin T.exc, 1 ≤ columnWeight T j := by
    by_contra! h
    apply (not_lt_of_ge hval) (all_zero_columns_strict hr T ex _)
    intro i j
    have hcard : (supportOfColumn T j).card < 1 := by
      have hh := h j
      rw [columnWeight_eq_card] at hh
      exact_mod_cast hh
    have hh : columnWeight T j = 0 := by rw [columnWeight_eq_card,show (supportOfColumn T j).card = 0 by omega]; simp
    have hh' := incidenceReal_of_zero_weight T hh i
    cases he : T.incidence i j <;> simp [incidenceReal,he] at hh' ⊢
  obtain ⟨j,hj⟩ := hj
  have huniq (k : Fin T.exc) : k=j := by
    by_contra hkj
    by_cases h0 : columnWeight T k = 0
    · exact (not_lt_of_ge hval) (zero_and_middle_strict hr T hmidR k j h0 hj)
    · have hc : (supportOfColumn T k).card ≠ 0 := by
        intro he; apply h0; simp [columnWeight_eq_card,he]
      have hpos : 1 ≤ columnWeight T k := by
        rw [columnWeight_eq_card]
        exact_mod_cast (show 1 ≤ (supportOfColumn T k).card by omega)
      exact (not_lt_of_ge hval) (two_middle_columns_strict hr T hmidR hkj hpos hj)
  have h1 : T.exc = 1 := by
    by_contra h
    have h0 := congrArg Fin.val (huniq ⟨0,by omega⟩)
    have h1 := congrArg Fin.val (huniq ⟨1,by omega⟩)
    simp at h0 h1
    omega
  have hj1 : columnWeight T j = 1 := by
    by_contra h
    have hc : 2 ≤ (supportOfColumn T j).card := by
      have h1' : 1 ≤ (supportOfColumn T j).card := by
        rw [columnWeight_eq_card] at hj
        exact_mod_cast hj
      have hne : (supportOfColumn T j).card ≠ 1 := by
        intro he; apply h; simp [columnWeight_eq_card,he]
      omega
    have h2 : 2 ≤ columnWeight T j := by rw [columnWeight_eq_card]; exact_mod_cast hc
    exact (not_lt_of_ge hval) (singleton_middle_strict hr T h1 j h2 (hmidR j))
  obtain ⟨i,hi⟩ := unit_support_iff T j hj1
  have hinc (a : Fin r) (k : Fin T.exc) : T.incidence a k = decide (a=i) := by rw [huniq k,hi]
  exact Or.inr ⟨i,h1,hinc,singleton_unit_offsets_of_le hr T i h1 hinc hval⟩

theorem limit_two_distance_inequality {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    2*limitSqL2 T ≤ (limitL1 T)^2 := by
  have hr' : 0 < r := by omega
  let xs := correctionList T
  let f : Fin xs.length → ℝ := fun i => xs[i.val]!
  have ht (g : ℝ → ℝ) : (xs.map g).sum = ∑ i, g (f i) := map_sum_eq_fin g xs rfl
  have hz : ∑ i, f i = 0 := by
    have h := ht id
    simpa only [List.map_id, id_eq,correctionList_sum_zero hr T,xs,eq_comm] using h
  rw [← correctionList_abs_sum hr' T,← correctionList_sq_sum hr' T]
  change 2*(xs.map (fun x => x^2)).sum ≤ ((xs.map (fun x => |x|)).sum)^2
  rw [ht,ht]
  exact zero_sum_sq_bound f hz

theorem reduced_l1_classification {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hred : ∀ j, columnWeight T j ≠ (r:ℝ)-1) (hval : limitL1 T ≤ 2*gap (r:ℝ)) :
    (T.exc = 0 ∧ ∀ i, T.offset i = 0) ∨
      ∃ i : Fin r, T.exc = 1 ∧ (∀ a j, T.incidence a j = decide (a=i)) ∧
        ∀ a, T.offset a = if a=i then -1 else 0 := by
  apply reduced_l2_classification hr T hred
  have hr' : 0 < r := by omega
  have hnon : 0 ≤ limitL1 T := by
    rw [← correctionList_abs_sum hr' T]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg a
  have hpow := pow_le_pow_left₀ hnon hval 2
  have h := limit_two_distance_inequality (by omega : 2 ≤ r) T
  nlinarith only [hpow,h]

end MultipartiteRigidityLean
