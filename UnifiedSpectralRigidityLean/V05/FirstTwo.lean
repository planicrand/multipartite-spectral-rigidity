import UnifiedSpectralRigidityLean.V05.DerivedProofs

/-! Strengthen v0.3's reduced optimizer from the first to the second cutoff.
All comparisons below use the actual template cost. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter Topology
open scoped BigOperators Matrix Topology

theorem int_sq_one (z : ℤ) (hz : z ≠ 0) : 1 ≤ z^2 := by
  rcases lt_or_gt_of_ne hz with h | h
  · have ha : z ≤ -1 := by omega
    nlinarith only [mul_nonneg (show 0 ≤ -z-1 by omega) (show 0 ≤ -z+1 by omega)]
  · have ha : 1 ≤ z := by omega
    nlinarith only [mul_nonneg (show 0 ≤ z-1 by omega) (show 0 ≤ z+1 by omega)]

/-- Equality in the integral offset bound: a single transfer of a vertex. -/
theorem balanced_pair_shape {r : ℕ} (a : Fin r → ℤ) (hz : ∑ i, a i = 0)
    (hb : ∑ i, (a i)^2 ≤ 2) :
    (∀ i, a i = 0) ∨ ∃ i j : Fin r, i ≠ j ∧
      ∀ k, a k = (if k=j then 1 else 0)-(if k=i then 1 else 0) := by
  classical
  by_cases h : ∀ i, a i = 0
  · exact Or.inl h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hex : ∃ j, j ≠ i ∧ a j ≠ 0 := by
    by_contra! h
    have he : ∑ k, a k = a i := Finset.sum_eq_single i (fun j _ hji => h j hji)
      (fun hn => (hn (Finset.mem_univ i)).elim)
    exact hi (he.symm.trans hz)
  obtain ⟨j,hji,hj⟩ := hex
  have hp : a i ^ 2 + a j ^ 2 ≤ 2 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset (Fin r)))
      (t := Finset.univ) (f := fun k => (a k)^2) (Finset.subset_univ _)
      (fun k _ _ => sq_nonneg (a k))
    rw [Finset.sum_pair hji.symm] at hh
    exact hh.trans hb
  have hsi := int_sq_one (a i) hi
  have hsj := int_sq_one (a j) hj
  have hi' : a i = -1 ∨ a i = 1 := by
    have hs : a i ^ 2 = 1 := by linarith only [hp,hsi,hsj]
    have hh : (a i-1)*(a i+1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hh with h | h <;> omega
  have hzero (k : Fin r) (hki : k ≠ i) (hkj : k ≠ j) : a k = 0 := by
    by_contra hk
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({k,i,j} : Finset (Fin r))) (t := Finset.univ)
      (f := fun x => (a x)^2) (Finset.subset_univ _)
      (fun x _ _ => sq_nonneg (a x))
    rw [Finset.sum_insert (by simp [hki,hkj]), Finset.sum_pair hji.symm] at hh
    linarith only [hh,hb,hsi,hsj,int_sq_one (a k) hk]
  have hsum : ∑ k, a k = a i + a j := by
    calc
      _ = ∑ k ∈ ({i,j} : Finset (Fin r)), a k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        exact hzero k (by intro e; apply hk; simp [e]) (by intro e; apply hk; simp [e])
      _ = _ := Finset.sum_pair hji.symm
  have he : a i + a j = 0 := hsum.symm.trans hz
  have shape (u v : Fin r) (huv : u ≠ v) (hu : a u = -1) (hv : a v = 1)
      (ho : ∀ k, k ≠ u → k ≠ v → a k = 0) :
      ∀ k, a k = (if k=v then 1 else 0)-(if k=u then 1 else 0) := by
    intro k
    by_cases hku : k=u
    · subst k; simp [huv,hu]
    · by_cases hkv : k=v
      · subst k; simp [huv.symm,hv]
      · simp [hku,hkv,ho k hku hkv]
  rcases hi' with h | h
  · exact Or.inr ⟨i,j,hji.symm,shape i j hji.symm h (by omega) hzero⟩
  · exact Or.inr ⟨j,i,hji,shape j i hji (by omega) h (fun k hk hj => hzero k hj hk)⟩

private theorem centered_offset_budget {r : ℕ} (hr : 3 ≤ r) (a : Fin r → ℤ)
    (hz : ∑ i, a i = 0)
    (hb : frobeniusSq (centering r * Matrix.diagonal (fun i => (a i : ℝ)) * centering r) ≤ secondValue (r:ℝ)) :
    ∑ i, (a i)^2 ≤ 2 := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hs : ∑ i, (a i : ℝ) = 0 := by exact_mod_cast hz
  have hcoef : 1-2/(r:ℝ) = ((r:ℝ)-2)/r := by field_simp [hp.ne'] <;> ring
  have hpos : 0 < ((r:ℝ)-2)/r := div_pos (by linarith) hp
  rw [centeredDiagonal_frobenius (by omega : 0 < r),hs,hcoef] at hb
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hb
  have hh : (∑ i, (a i : ℝ)^2) ≤ 2 := by
    apply (mul_le_mul_left hpos).mp
    calc
      _ ≤ secondValue (r:ℝ) := hb
      _ = _ := by unfold secondValue; ring
  exact_mod_cast hh

/-- Ordinary vertices can be absorbed at every cutoff strictly below two,
not just at the first limiting value. -/
theorem ordinary_absorption_below_two {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hval : limitSqL2 T < 2) (j : Fin T.exc) (hj : columnWeight T j = (r:ℝ)-1) :
    ∃ i : Fin r, (∀ a, T.incidence a j = decide (a≠i)) ∧
      ∀ l : Fin T.exc, T.exceptional j l = T.incidence i l := by
  obtain ⟨i,hi⟩ := ordinary_column_missing (by omega : 0 < r) T j hj
  refine ⟨i,hi,fun l => ?_⟩
  by_cases h : j=l
  · subst l; rw [T.exceptional_simple.2,hi]; simp
  have hsmall : frobeniusSq (smallBlock T) < 2 := by
    unfold limitSqL2 at hval
    linarith only [hval,frobeniusSq_nonneg (centeredBlock T),sq_nonneg (topShift T)]
  have hs : smallBlock T l j = smallBlock T j l :=
    congrFun (congrFun (smallBlock_transpose T) j) l
  have hb := offdiag_sq_le_frobenius (smallBlock T) h
  rw [hs] at hb
  have hentry : smallBlock T j l = matrix T.exceptional j l - incidenceReal T i l := by
    simp only [smallBlock, Matrix.sub_apply]
    rw [ordinary_column_gram_row (by omega : 2 ≤ r) T j i hi l]
  rw [hentry] at hb
  cases he : T.exceptional j l <;> cases hc : T.incidence i l <;>
    simp_all [matrix,incidenceReal] <;> linarith only [hb,hsmall]

theorem reduced_template_below_two {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hv : limitSqL2 T < 2) :
    ∃ U : Template r, (∀ j, columnWeight U j ≠ (r:ℝ)-1) ∧
      (∀ᶠ n in atTop, Iso (graph T n) (graph U n)) ∧ limitSqL2 T = limitSqL2 U := by
  let goal (h : ℕ) := ∀ (S : Template r), S.exc = h → limitSqL2 S < 2 →
    ∃ U : Template r, (∀ j, columnWeight U j ≠ (r:ℝ)-1) ∧
      (∀ᶠ n in atTop, Iso (graph S n) (graph U n)) ∧ limitSqL2 S = limitSqL2 U
  have hproof (h : ℕ) : goal h := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro S hS hs
      by_cases hred : ∀ j, columnWeight S j ≠ (r:ℝ)-1
      · exact ⟨S,hred,Eventually.of_forall (fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩),rfl⟩
      · push_neg at hred
        obtain ⟨j,hj⟩ := hred
        obtain ⟨i,hi,hij⟩ := ordinary_absorption_below_two hr S hs j hj
        let U := absorb S i j
        have he := absorb_eventually_iso S i j hi hij
        have hle := (equalTemplateLimits_of_eventualIso (by omega : 2 ≤ r) he).1
        have hdec : U.exc < h := by
          have hj' := j.isLt
          change S.exc-1 < h
          omega
        obtain ⟨W,hW,hiso,h2⟩ := ih U.exc hdec U rfl (by rw [← hle]; exact hs)
        exact ⟨W,hW,(he.and hiso).mono (fun n hn => graphIso_trans hn.1 hn.2),hle.trans h2⟩
  exact hproof T.exc T rfl hv

private theorem baseline_gap_gt_second {r : ℝ} (hr : 3 ≤ r) :
    secondValue r < (baseline r)^2 + (gap r)^2 := by
  have hp : 0 < 1/(r^2*(r-1)^2) :=
    div_pos (by norm_num) (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))
  linarith only [hp,baseline_gap_second_identity hr]

private theorem twice_baseline_gt_second {r : ℝ} (hr : 3 ≤ r) :
    secondValue r < 2*(baseline r)^2 := by
  have hp : 0 < 2/r^2 := div_pos (by norm_num) (sq_pos_of_pos (by linarith))
  linarith only [hp,twice_baseline_second_identity hr]

private theorem full_and_partial_gt_two {r : ℝ} (hr : 3 ≤ r) :
    2 < (r/(r-1))^2+(gap r)^2 := by
  have h : (r/(r-1))^2+(gap r)^2 = 2+2/(r-1)^2 := by
    unfold gap; field_simp [show r-1 ≠ 0 by linarith] <;> ring
  rw [h]
  have hp : 0 < 2/(r-1)^2 := div_pos (by norm_num) (sq_pos_of_pos (by linarith))
  linarith

private theorem full_gt_baseline {r : ℝ} (hr : 3 ≤ r) :
    (baseline r)^2 < (r/(r-1))^2 := by
  have h1 : baseline r < 1 := baseline_lt_one hr
  have h2 : 1 < r/(r-1) := (lt_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  have h0 : 0 ≤ baseline r := by unfold baseline; exact div_nonneg (by linarith) (by linarith)
  exact pow_lt_pow_left₀ (h1.trans h2) h0 (by decide)

private theorem full_excluded {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hred : ∀ j, columnWeight T j ≠ (r:ℝ)-1)
    (i : Fin T.exc) (hi : columnWeight T i = (r:ℝ)) : secondValue (r:ℝ) < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hrr : 0 < ((r:ℝ)-1) := by linarith
  have hr0 : (r:ℝ) ≠ 0 := by linarith
  have hiS : (smallBlock T i i)^2 = ((r:ℝ)/((r:ℝ)-1))^2 := by
    rw [smallBlock_diagonal,hi,schurDiag_full hrR,neg_div,neg_sq]
  by_cases h : ∃ j : Fin T.exc, j ≠ i ∧ columnWeight T j ≠ 0
  · obtain ⟨j,hji,hj⟩ := h
    have hjS : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
      have hcard : (supportOfColumn T j).card ≤ r := by simpa using Finset.card_le_univ (supportOfColumn T j)
      have hne1 : (supportOfColumn T j).card ≠ r-1 := by
        intro he; apply hred j
        rw [columnWeight_eq_card,he,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
      have hne0 : (supportOfColumn T j).card ≠ 0 := by
        intro he; apply hj; simp [columnWeight_eq_card,he]
      by_cases hfull : (supportOfColumn T j).card = r
      · have hjr : columnWeight T j = (r:ℝ) := by rw [columnWeight_eq_card,hfull]
        rw [smallBlock_diagonal,hjr,schurDiag_full hrR,neg_div,neg_sq]
        apply pow_le_pow_left₀ (gap_pos hrR).le _ 2
        unfold gap
        exact (div_le_div_iff_of_pos_right hrr).2 (by linarith)
      · have hlow : 1 ≤ columnWeight T j := by
          rw [columnWeight_eq_card]; exact_mod_cast (show 1 ≤ (supportOfColumn T j).card by omega)
        have hup : columnWeight T j ≤ (r:ℝ)-2 := by
          rw [columnWeight_eq_card]
          have hh : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
          rw [← hh]
          exact_mod_cast (show (supportOfColumn T j).card ≤ r-2 by omega)
        rw [smallBlock_diagonal]
        exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR hlow hup) 2
    have hS := pair_diagonal_sq_le_frobenius (smallBlock T) hji.symm
    unfold limitSqL2
    linarith only [hiS,hjS,hS,sq_nonneg (topShift T),frobeniusSq_nonneg (centeredBlock T),
      full_and_partial_gt_two hrR,second_lt_two hrR]
  · push_neg at h
    have hG : centering r * incidenceReal T = 0 := by
      ext a j
      rw [projected_incidence_entry,Matrix.zero_apply]
      by_cases hj : j=i
      · subst j; rw [incidenceReal_of_full_weight T hi a,hi]; field_simp
      · rw [incidenceReal_of_zero_weight T (h j hj) a,h j hj,mul_zero,sub_zero]
    have hN := centered_offset_lower hr T (Nat.zero_lt_of_lt i.isLt) hG
    have hS := diagonal_sq_le_frobenius (smallBlock T) i
    unfold limitSqL2
    linarith only [hiS,hN,hS,sq_nonneg (topShift T),full_gt_baseline hrR,twice_baseline_gt_second hrR]

private theorem partial_top_bound {r k : ℝ} (hr : 3 ≤ r) (hk : 0 ≤ k) (hkr : k ≤ r-2) :
    topColumn r k ≤ -partialDrop r := by
  have he : topColumn r k + partialDrop r = (k^2-(r-2)^2)/(r*(r-1)) := by
    unfold topColumn partialDrop
    field_simp [show r ≠ 0 by linarith,show r-1 ≠ 0 by linarith] <;> ring
  have hh : k^2 ≤ (r-2)^2 := pow_le_pow_left₀ hk hkr 2
  have hd : (k^2-(r-2)^2)/(r*(r-1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith only [he,hd]

private theorem two_partial_excluded {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hk : ∀ j, columnWeight T j ≤ (r:ℝ)-2) {i j : Fin T.exc}
    (hij : i ≠ j) (hi : 1 ≤ columnWeight T i) (hj : 1 ≤ columnWeight T j) :
    secondValue (r:ℝ) < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hS := pair_diagonal_sq_le_frobenius (smallBlock T) hij
  have hu (a : Fin T.exc) (ha : 1 ≤ columnWeight T a) :
      (gap (r:ℝ))^2 ≤ (smallBlock T a a)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR ha (hk a)) 2
  have htop : 2*partialDrop (r:ℝ) ≤ -topShift T := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset (Fin T.exc)))
      (t := Finset.univ) (f := fun a => -topColumn (r:ℝ) (columnWeight T a)) (Finset.subset_univ _)
      (fun a _ _ => neg_nonneg.mpr (topColumn_neg_of_small hrR (weight_nonneg T a) (hk a)).le)
    rw [Finset.sum_pair hij,Finset.sum_neg_distrib] at h
    unfold topShift
    linarith only [h,partial_top_bound hrR (weight_nonneg T i) (hk i),
      partial_top_bound hrR (weight_nonneg T j) (hk j)]
  have hpos : 0 ≤ 2*partialDrop (r:ℝ) := by
    unfold partialDrop
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have hh := pow_le_pow_left₀ hpos htop 2
  rw [neg_sq] at hh
  unfold limitSqL2
  nlinarith only [hh,(add_le_add (hu i hi) (hu j hj)).trans hS,
    frobeniusSq_nonneg (centeredBlock T),two_partial_gt_second hrR]

private theorem zero_partial_excluded {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hk : ∀ j, columnWeight T j ≤ (r:ℝ)-2) (i j : Fin T.exc)
    (hi : columnWeight T i = 0) (hj : 1 ≤ columnWeight T j) : secondValue (r:ℝ) < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hZ := topShift_le_column hr T i hk
  rw [hi,topColumn_zero hrR] at hZ
  have hb : 0 ≤ baseline (r:ℝ) := by unfold baseline; exact div_nonneg (by linarith) (by linarith)
  have hZ' := pow_le_pow_left₀ hb (show baseline (r:ℝ) ≤ -topShift T by linarith) 2
  rw [neg_sq] at hZ'
  have hS' : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR hj (hk j)) 2
  unfold limitSqL2
  linarith only [hZ',hS'.trans (diagonal_sq_le_frobenius (smallBlock T) j),
    frobeniusSq_nonneg (centeredBlock T),baseline_gap_gt_second hrR]

private theorem all_zero_excluded {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hex : 0 < T.exc) (hz : ∀ j, columnWeight T j = 0) : secondValue (r:ℝ) < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hG : centering r * incidenceReal T = 0 := by
    ext a j
    rw [projected_incidence_entry,Matrix.zero_apply,incidenceReal_of_zero_weight T (hz j) a,hz j,mul_zero,sub_zero]
  have hN := centered_offset_lower hr T hex hG
  have hz' : topShift T = -(T.exc:ℝ)*baseline (r:ℝ) := by
    simp [topShift,hz,topColumn_zero hrR,nsmul_eq_mul] <;> ring
  have hE : (1:ℝ) ≤ T.exc := by exact_mod_cast hex
  have hb : 0 ≤ baseline (r:ℝ) := by unfold baseline; exact div_nonneg (by linarith) (by linarith)
  have hZ := pow_le_pow_left₀ hb (show baseline (r:ℝ) ≤ -topShift T by
    rw [hz',neg_mul,neg_neg]; nlinarith only [mul_nonneg (sub_nonneg.mpr hE) hb]) 2
  rw [neg_sq] at hZ
  unfold limitSqL2
  linarith only [hN,hZ,twice_baseline_gt_second hrR,frobeniusSq_nonneg (smallBlock T)]

private theorem middle_single_excluded {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hex : T.exc = 1) (j : Fin T.exc) (hk : 2 ≤ columnWeight T j)
    (hkr : columnWeight T j ≤ (r:ℝ)-2) : secondValue (r:ℝ) < limitSqL2 T := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hN := singleton_middle_norm hr T hex j hk hkr
  have hS : (gap (r:ℝ))^2 ≤ (smallBlock T j j)^2 := by
    rw [smallBlock_diagonal]
    exact pow_le_pow_left₀ (gap_pos hrR).le (schurDiag_middle hrR (by linarith) hkr) 2
  unfold limitSqL2
  linarith only [hN,hS,diagonal_sq_le_frobenius (smallBlock T) j,
    sq_nonneg (topShift T),baseline_gap_gt_second hrR]

private theorem singleton_unit_second_shape {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (i : Fin r) (he : T.exc = 1) (hinc : ∀ j l, T.incidence j l = decide (j=i))
    (hval : limitSqL2 T ≤ secondValue (r:ℝ)) :
    ∀ j, T.offset j = if j=i then -1 else 0 := by
  classical
  let a : Fin r → ℤ := fun j => T.offset j + if j=i then 1 else 0
  have hsum : ∑ j, a j = 0 := by
    simp [a,Finset.sum_add_distrib,T.offset_sum,he]
  have hgram : offsetDiagonal T + incidenceReal T * (incidenceReal T)ᵀ =
      Matrix.diagonal (fun j => (a j : ℝ)) := by
    ext j k
    simp only [offsetDiagonal,Matrix.add_apply,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.transpose_apply,incidenceReal,hinc,decide_eq_true_eq,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,he,one_nsmul,a,Int.cast_add]
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j; subst k; simp
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk,Ne.symm hk]
    · have hjk : j ≠ k := by omega
      simp [hj,hk,hjk]
    · by_cases hjk : j=k <;> simp [hj,hk,hjk]
  have hzero : ∀ j, a j = 0 := by
    by_contra! h
    -- Need the sharper B_r, rather than just the old first-value bound.
    have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
    have hp : (0:ℝ) < r := by linarith
    have hs : ∑ j, (a j : ℝ) = 0 := by exact_mod_cast hsum
    have hsq : (2:ℝ) ≤ ∑ j, (a j : ℝ)^2 := by exact_mod_cast (sum_int_sq_ge_two a hsum h)
    have hc : 1-2/(r:ℝ) = ((r:ℝ)-2)/r := by field_simp [hp.ne'] <;> ring
    have hN : secondValue (r:ℝ) ≤ frobeniusSq (centeredBlock T) := by
      unfold centeredBlock
      rw [hgram]
      have hneg (A : Square r) : frobeniusSq (-A) = frobeniusSq A := by simp [frobeniusSq]
      rw [hneg,centeredDiagonal_frobenius (by omega : 0 < r),hs,hc]
      simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
      unfold secondValue
      have hh := mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith : 0 ≤ (r:ℝ)-2) hp.le)
      convert hh using 1 <;> ring
    rw [singleton_unit_limitSqL2 hr T i he hinc] at hval
    linarith only [hN,hval,sq_pos_of_ne_zero (gap_pos hrR).ne']
  intro j
  have h := hzero j
  by_cases hj : j=i <;> simp [a,hj] at h ⊢ <;> omega

theorem template_eq_imbalanced {r : ℕ} (T : Template r) (i j : Fin r)
    (he : T.exc = 0)
    (hoff : ∀ k, T.offset k = (if k=j then 1 else 0)-(if k=i then 1 else 0)) :
    T = imbalanced r i j := by
  cases T with
  | mk off ex hs C H hsimple =>
    dsimp at he hoff
    subst ex
    have hOff : off = fun k => (if k=j then 1 else 0)-(if k=i then 1 else 0) := funext hoff
    have hC : C = fun _ x => Fin.elim0 x := by funext a b; exact Fin.elim0 b
    have hH : H = fun x _ => Fin.elim0 x := by funext a b; exact Fin.elim0 a
    subst off; subst C; subst H
    rfl

/-- Classification at the second cutoff, for an already reduced template. -/
theorem reduced_second_classification {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hred : ∀ j, columnWeight T j ≠ (r:ℝ)-1)
    (hval : limitSqL2 T ≤ secondValue (r:ℝ)) :
    T = plainTemplate r ∨ (∃ i, T = spare r i) ∨
      ∃ i j, i ≠ j ∧ T = imbalanced r i j := by
  classical
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hex : T.exc = 0
  · have hs : ∑ i, T.offset i = 0 := by simpa [hex] using T.offset_sum
    have hnon : (0:ℝ) < r := by linarith
    have hc : 1-2/(r:ℝ) = ((r:ℝ)-2)/r := by field_simp [hnon.ne'] <;> ring
    have hpos : 0 < ((r:ℝ)-2)/r := div_pos (by linarith) hnon
    rw [noExceptions_limit_formula (by omega : 0 < r) T hex,hc] at hval
    have hb : (∑ i, (T.offset i : ℝ)^2) ≤ 2 := by
      apply (mul_le_mul_left hpos).mp
      calc
        _ ≤ secondValue (r:ℝ) := hval
        _ = _ := by unfold secondValue; ring
    have hb' : ∑ i, (T.offset i)^2 ≤ 2 := by exact_mod_cast hb
    rcases balanced_pair_shape T.offset hs hb' with hz | ⟨i,j,hij,hoff⟩
    · exact Or.inl (template_eq_plain T hex hz)
    · exact Or.inr (Or.inr ⟨i,j,hij,template_eq_imbalanced T i j hex hoff⟩)
  have ex : 0 < T.exc := Nat.pos_of_ne_zero hex
  have hmiddle (j : Fin T.exc) : (supportOfColumn T j).card ≤ r-2 := by
    have hle : (supportOfColumn T j).card ≤ r := by simpa using Finset.card_le_univ (supportOfColumn T j)
    have hn1 : (supportOfColumn T j).card ≠ r-1 := by
      intro he; apply hred j
      rw [columnWeight_eq_card,he,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    have hnr : (supportOfColumn T j).card ≠ r := by
      intro he
      exact (not_lt_of_ge hval) (full_excluded hr T hred j (by rw [columnWeight_eq_card,he]))
    omega
  have hmidR (j : Fin T.exc) : columnWeight T j ≤ (r:ℝ)-2 := by
    have he : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
    rw [← he,columnWeight_eq_card]
    exact_mod_cast hmiddle j
  have hj : ∃ j : Fin T.exc, 1 ≤ columnWeight T j := by
    by_contra! h
    apply (not_lt_of_ge hval) (all_zero_excluded hr T ex _)
    intro j
    have hcard : (supportOfColumn T j).card < 1 := by
      have hh := h j
      rw [columnWeight_eq_card] at hh
      exact_mod_cast hh
    rw [columnWeight_eq_card,show (supportOfColumn T j).card = 0 by omega]
    simp
  obtain ⟨j,hj⟩ := hj
  have huniq (k : Fin T.exc) : k=j := by
    by_contra hkj
    by_cases h0 : columnWeight T k = 0
    · exact (not_lt_of_ge hval) (zero_partial_excluded hr T hmidR k j h0 hj)
    · have hc : (supportOfColumn T k).card ≠ 0 := by
        intro he; apply h0; simp [columnWeight_eq_card,he]
      have hpos : 1 ≤ columnWeight T k := by
        rw [columnWeight_eq_card]
        exact_mod_cast (show 1 ≤ (supportOfColumn T k).card by omega)
      exact (not_lt_of_ge hval) (two_partial_excluded hr T hmidR hkj hpos hj)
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
    exact (not_lt_of_ge hval) (middle_single_excluded hr T h1 j h2 (hmidR j))
  obtain ⟨i,hi⟩ := unit_support_iff T j hj1
  have hinc (a : Fin r) (k : Fin T.exc) : T.incidence a k = decide (a=i) := by rw [huniq k,hi]
  exact Or.inr (Or.inl ⟨i,template_eq_spare T i h1 hinc
    (singleton_unit_second_shape hr T i h1 hinc hval)⟩)

theorem first_two_limits_proof : FirstTwoLimitsStatement := by
  intro r hr T hT
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨U,hred,hi,hval⟩ := reduced_template_below_two hr T (hT.trans_lt (second_lt_two hrR))
  rcases reduced_second_classification hr U hred (hval ▸ hT) with h | ⟨i,h⟩ | ⟨i,j,hij,h⟩
  · subst U
    filter_upwards [hi] with n hn
    exact Or.inl (graphIso_trans hn plain_graph_iso)
  · subst U
    filter_upwards [hi] with n hn
    exact Or.inr (Or.inl ⟨i,hn⟩)
  · subst U
    filter_upwards [hi] with n hn
    exact Or.inr (Or.inr ⟨i,j,hij,hn⟩)

/-- The full fixed-r second-nearest statement, independently of the joint open goals. -/
theorem second_nearest_proof : SecondNearestStatement :=
  second_nearest_from_first_two first_two_limits_proof

end UnifiedSpectralRigidityLean.V05
