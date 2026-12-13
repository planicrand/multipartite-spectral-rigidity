import UnifiedSpectralRigidityLean.V05.FirstTwo

/-! Integer low-cost classification. Uses the same Template, Iso, graph and
absorb operation as the original project. No spectral convergence is assumed. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix

private theorem flag_cases {r : ℕ} (T : Template r) (x : Fin T.exc) :
    flag T x = 0 ∨ flag T x = 1 := by
  cases h : dense T x <;> simp [flag,h]

private theorem flag_le_one {r : ℕ} (T : Template r) (x : Fin T.exc) : flag T x ≤ 1 := by
  rcases flag_cases T x with h | h <;> omega

private theorem flag_nonneg {r : ℕ} (T : Template r) (x : Fin T.exc) : 0 ≤ flag T x := by
  rcases flag_cases T x with h | h <;> omega

def colEnergy {r : ℕ} (T : Template r) (x : Fin T.exc) : ℤ :=
  ∑ i, (signedIncidence T i x)^2

private theorem colEnergy_nonneg {r : ℕ} (T : Template r) (x : Fin T.exc) :
    0 ≤ colEnergy T x := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem Sdiag {r : ℕ} (T : Template r) (x : Fin T.exc) :
    jointS T x x = colEnergy T x - flag T x := by
  have h := flag_sq T x
  simp [jointS, colEnergy, T.exceptional_simple.2, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two] at h ⊢ <;> linarith

private theorem sum_pair_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℤ) (hf : ∀ i, 0 ≤ f i) {i j : ι} (h : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset ι))
    (t := Finset.univ) (Finset.subset_univ _) (fun k _ _ => hf k)
  rwa [Finset.sum_pair h] at hh

private theorem offdiag_budget {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j = A j i) {i j : Fin m} (hij : i ≠ j) (hne : A i j ≠ 0) :
    2 ≤ energy A := by
  have h₁ (a b : Fin m) : (A a b)^2 ≤ ∑ k, (A a k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A a k)) (Finset.mem_univ b)
  have h₂ := sum_pair_le (fun a => ∑ k, (A a k)^2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hij
  unfold energy
  have hsq := int_sq_one _ hne
  have hsym := hs i j
  have hi := h₁ i j
  have hj := h₁ j i
  rw [← hsym] at hj
  linarith only [h₂,hsq,hi,hj]

/-- Every column has at most one signed nonzero: two would consume a symmetric
pair in T and a nonzero diagonal in S. -/
theorem small_column_support {r : ℕ} (T : Template r) (h : jointCost T ≤ 2)
    (x : Fin T.exc) : colEnergy T x ≤ 1 := by
  classical
  by_contra! hc
  have hex : ∃ i, signedIncidence T i x ≠ 0 := by
    by_contra! hz
    simp [colEnergy,hz] at hc
  obtain ⟨i,hi⟩ := hex
  have hjex : ∃ j, j ≠ i ∧ signedIncidence T j x ≠ 0 := by
    by_contra! hz
    have he : colEnergy T x = (signedIncidence T i x)^2 :=
      Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (fun hn => (hn (Finset.mem_univ i)).elim)
    obtain ⟨hl,hu⟩ := signedIncidence_bounds T i x
    have hsign : signedIncidence T i x = -1 ∨ signedIncidence T i x = 1 := by omega
    rcases hsign with hh | hh <;> simp [he,hh] at hc
  obtain ⟨j,hji,hj⟩ := hjex
  have hp : 1 ≤ signedIncidence T i x * signedIncidence T j x := by
    have hpos := signedIncidence_sameSign T i j x
    have hn := mul_ne_zero hi hj
    omega
  have hentry : 1 ≤ jointT T i j := by
    simp only [jointT, Matrix.add_apply, Matrix.diagonal_apply_ne _ hji.symm,
      zero_add, Matrix.mul_apply, Matrix.transpose_apply]
    exact hp.trans (Finset.single_le_sum (fun y _ => signedIncidence_sameSign T i j y) (Finset.mem_univ x))
  have ht := offdiag_budget (jointT T) (jointT_symm T) hji.symm (by omega : jointT T i j ≠ 0)
  have hs : 1 ≤ jointS T x x := by rw [Sdiag]; have := flag_le_one T x; omega
  have hs' := (int_sq_one _ (by omega : jointS T x x ≠ 0)).trans (entry_sq_le_energy (jointS T) x x)
  unfold jointCost at h
  linarith only [h,ht,hs',sq_nonneg (sparseCount T)]

private theorem col_zero {r : ℕ} (T : Template r) (x : Fin T.exc) (h : colEnergy T x = 0) :
    ∀ i, signedIncidence T i x = 0 := by
  intro i
  have hb : (signedIncidence T i x)^2 ≤ colEnergy T x :=
    Finset.single_le_sum (fun a _ => sq_nonneg (signedIncidence T a x)) (Finset.mem_univ i)
  rw [h] at hb
  by_contra hn
  have := int_sq_one _ hn
  omega

private theorem col_one {r : ℕ} (T : Template r) (x : Fin T.exc) (h : colEnergy T x = 1) :
    ∃ i, signedIncidence T i x ≠ 0 ∧ ∀ j, j ≠ i → signedIncidence T j x = 0 := by
  classical
  have hex : ∃ i, signedIncidence T i x ≠ 0 := by
    by_contra! hz
    simp [colEnergy,hz] at h
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,hi,?_⟩
  intro j hji
  by_contra hj
  have hh := sum_pair_le (fun a => (signedIncidence T a x)^2) (fun _ => sq_nonneg _) hji.symm
  change (signedIncidence T i x)^2 + (signedIncidence T j x)^2 ≤ colEnergy T x at hh
  linarith only [hh,h,int_sq_one _ hi,int_sq_one _ hj]

private theorem col_cases {r : ℕ} (T : Template r) (h : jointCost T ≤ 2) (x : Fin T.exc) :
    colEnergy T x = 0 ∨ colEnergy T x = 1 := by
  have := small_column_support T h x
  have := colEnergy_nonneg T x
  omega

private theorem ordinary_pattern {r : ℕ} (T : Template r) (x : Fin T.exc)
    (hf : flag T x = 1) (hc : colEnergy T x = 1) :
    ∃ i, ∀ a, T.incidence a x = decide (a ≠ i) := by
  obtain ⟨i,hi,hz⟩ := col_one T x hc
  refine ⟨i,fun a => ?_⟩
  by_cases ha : a = i
  · subst a
    cases he : T.incidence i x <;> simp_all [signedIncidence]
  · have hh := hz a ha
    cases he : T.incidence a x <;> simp_all [signedIncidence]

private theorem sparse_unit_pattern {r : ℕ} (T : Template r) (x : Fin T.exc)
    (hf : flag T x = 0) (hc : colEnergy T x = 1) :
    ∃ i, ∀ a, T.incidence a x = decide (a = i) := by
  obtain ⟨i,hi,hz⟩ := col_one T x hc
  refine ⟨i,fun a => ?_⟩
  by_cases ha : a = i
  · subst a
    cases he : T.incidence i x <;> simp_all [signedIncidence]
  · have hh := hz a ha
    cases he : T.incidence a x <;> simp_all [signedIncidence]

private theorem zero_pattern {r : ℕ} (T : Template r) (x : Fin T.exc)
    (hc : colEnergy T x = 0) : ∀ a, T.incidence a x = dense T x := by
  intro a
  have hh := col_zero T x hc a
  cases hf : dense T x <;> cases he : T.incidence a x <;> simp_all [signedIncidence,flag]

private theorem sparseCount_nonneg {r : ℕ} (T : Template r) : 0 ≤ sparseCount T :=
  Finset.sum_nonneg fun x _ => sub_nonneg.mpr (flag_le_one T x)

private theorem sparseCount_ge_one {r : ℕ} (T : Template r) (x : Fin T.exc)
    (hf : flag T x = 0) : 1 ≤ sparseCount T := by
  have h := Finset.single_le_sum (f := fun y => 1-flag T y)
    (fun y _ => sub_nonneg.mpr (flag_le_one T y)) (Finset.mem_univ x)
  simpa [hf,sparseCount] using h

private theorem sparseCount_two {r : ℕ} (T : Template r) {x y : Fin T.exc}
    (hxy : x ≠ y) (hx : flag T x = 0) (hy : flag T y = 0) : 2 ≤ sparseCount T := by
  have h := sum_pair_le (fun z => 1-flag T z) (fun z => sub_nonneg.mpr (flag_le_one T z)) hxy
  simpa [hx,hy,sparseCount] using h

private theorem traceT_cols {r : ℕ} (T : Template r) :
    (jointT T).trace = ∑ x, (colEnergy T x - 1) := by
  rw [jointT_trace]
  unfold energy colEnergy
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib] <;> ring

private theorem traceT_neg_of_zero_col {r : ℕ} (T : Template r) (h : jointCost T ≤ 2)
    (x : Fin T.exc) (hx : colEnergy T x = 0) : (jointT T).trace ≤ -1 := by
  rw [traceT_cols, ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  have hn : (∑ y ∈ Finset.univ.erase x, (colEnergy T y - 1)) ≤ 0 :=
    Finset.sum_nonpos fun y _ => sub_nonpos.mpr (small_column_support T h y)
  linarith

/-- Dense ordinary rows encode exactly the errors relative to joining the
vertex to its missing part. This identity also covers sparse exceptions. -/
theorem ordinary_joint_row {r : ℕ} (T : Template r) (x : Fin T.exc) (i : Fin r)
    (hf : flag T x = 1) (hi : ∀ a, T.incidence a x = decide (a ≠ i)) (y : Fin T.exc) :
    jointS T x y = (if T.exceptional x y then 1 else 0) - (if T.incidence i y then 1 else 0) := by
  classical
  have hv (a : Fin r) : signedIncidence T a x = if a=i then -1 else 0 := by
    by_cases ha : a=i <;> simp [signedIncidence,hf,hi,ha]
  simp only [jointS, hf, one_mul, Matrix.mul_apply, Matrix.transpose_apply,hv,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,neg_one_mul]
  unfold signedIncidence
  ring

/-- Removing one exception splits every finite sum into a singleton and the
remainingEquiv-indexed sum. -/
private theorem sum_remaining {h : ℕ} (x : Fin h) (f : Fin h → ℤ) :
    (∑ y, f y) = f x + ∑ y : Fin (h-1), f (remainingEquiv x y).val := by
  classical
  let e : Fin h ≃ Fin 1 ⊕ Fin (h-1) :=
    { toFun := fun y => if hy : y=x then .inl 0 else .inr ((remainingEquiv x).symm ⟨y,hy⟩)
      invFun := Sum.elim (fun _ => x) (fun y => (remainingEquiv x y).val)
      left_inv := by
        intro y
        by_cases hy : y=x <;> simp [hy]
      right_inv := by
        rintro (y|y)
        · have hy : y=0 := Subsingleton.elim _ _
          subst y; simp
        · have hy := (remainingEquiv x y).property
          simp [hy] }
  calc
    _ = ∑ y : Fin 1 ⊕ Fin (h-1), f (e.symm y) :=
      Fintype.sum_equiv e _ _ (fun y => by simp)
    _ = _ := by simp [Fintype.sum_sum_type,e,Fin.sum_univ_one]

/-- Absorption of a genuine ordinary vertex preserves the integer blocks,
up to deleting its zero row in S. -/
theorem absorb_joint_cost {r : ℕ} (T : Template r) (i : Fin r) (x : Fin T.exc)
    (hf : flag T x = 1) (hi : ∀ a, T.incidence a x = decide (a ≠ i))
    (hs : ∀ y, jointS T x y = 0) : jointCost (absorb T i x) = jointCost T := by
  classical
  let U := absorb T i x
  let e := remainingEquiv x
  have hinc (a : Fin r) (y : Fin U.exc) : U.incidence a y = T.incidence a (e y).val := rfl
  have hw (y : Fin U.exc) : weight U y = weight T (e y).val := by simp [weight,hinc]
  have hflag (y : Fin U.exc) : flag U y = flag T (e y).val := by simp [flag,dense,hw]
  have hv (a : Fin r) (y : Fin U.exc) : signedIncidence U a y = signedIncidence T a (e y).val := by simp [signedIncidence,hinc,hflag]
  have hx (a : Fin r) : signedIncidence T a x = if a=i then -1 else 0 := by
    by_cases ha : a=i <;> simp [signedIncidence,hf,hi,ha]
  have hn : sparseCount T = sparseCount U := by
    change (∑ y, (1-flag T y)) = ∑ y : Fin U.exc, (1-flag U y)
    rw [sum_remaining x,hf,sub_self,zero_add]
    apply Finset.sum_congr rfl
    intro y _
    rw [hflag]
  have hT : jointT T = jointT U := by
    ext a b
    simp only [jointT,Matrix.add_apply,Matrix.diagonal_apply,Matrix.mul_apply,Matrix.transpose_apply]
    rw [sum_remaining x]
    have hoff : U.offset a = T.offset a + if a=i then 1 else 0 := rfl
    rw [hoff]
    simp only [hv,hx,e]
    by_cases hab : a=b
    · subst b
      by_cases ha : a=i <;> simp [ha,add_assoc,add_comm,add_left_comm] <;> rfl
    · by_cases ha : a=i
      · subst a
        simp [hab,Ne.symm hab] <;> rfl
      · simp [hab,ha] <;> rfl
  have hS (a b : Fin U.exc) : jointS U a b = jointS T (e a).val (e b).val := by
    change (if U.exceptional a b then 1 else 0) - flag U a * flag U b +
      ((signedIncidence U)ᵀ * signedIncidence U) a b = _
    simp only [jointS,show U.exceptional a b = T.exceptional (e a).val (e b).val from rfl,
      hflag,Matrix.mul_apply,Matrix.transpose_apply,hv]
  have hE : energy (jointS T) = energy (jointS U) := by
    unfold energy
    rw [sum_remaining x]
    have hz (y : Fin T.exc) : jointS T y x = 0 := (jointS_symm T y x).trans (hs y)
    have hrow0 : (∑ j, (jointS T x j)^2) = 0 := by simp [hs]
    rw [hrow0,zero_add]
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_remaining x]
    simp [hz,hS,e]
    rfl
  change jointCost U = jointCost T
  unfold jointCost
  rw [← hn, ← hT, ← hE]

private theorem absorb_joint_iso {r n : ℕ} (T : Template r) (i : Fin r) (x : Fin T.exc)
    (hp : ∀ a, 0 < partSize T n a) (hf : flag T x = 1)
    (hi : ∀ a, T.incidence a x = decide (a ≠ i)) (hs : ∀ y, jointS T x y = 0) :
    Iso (graph T n) (graph (absorb T i x) n) := by
  apply absorb_iso T i x hp hi
  intro y
  have he := ordinary_joint_row T x i hf hi y
  rw [hs y] at he
  cases h₁ : T.exceptional x y <;> cases h₂ : T.incidence i y <;> norm_num [h₁,h₂] at he ⊢

private theorem absorb_positive {r n : ℕ} (T : Template r) (i : Fin r) (x : Fin T.exc)
    (hp : ∀ a, 0 < partSize T n a) : ∀ a, 0 < partSize (absorb T i x) n a := by
  intro a
  rw [absorb_partSize T i x hp]
  have := hp a
  omega

private theorem zero_joint_iso {r n : ℕ} (T : Template r) (h : jointCost T = 0)
    (hp : ∀ i, 0 < partSize T n i) : Iso (graph T n) (balanced r n) := by
  let P (k : ℕ) := ∀ (U : Template r), U.exc = k → jointCost U = 0 →
    (∀ i, 0 < partSize U n i) → Iso (graph U n) (balanced r n)
  have hall (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U he hu hpos
      obtain ⟨hcount,hT,hS⟩ := jointCost_zero_blocks U hu
      by_cases hz : U.exc = 0
      · haveI : IsEmpty (Fin U.exc) := by rw [hz]; infer_instance
        have ho (i : Fin r) : U.offset i = 0 := by
          have hh := congrFun (congrFun hT i) i
          simpa [jointT,Matrix.mul_apply,Matrix.diagonal_apply] using hh
        rw [template_eq_plain U hz ho]
        exact plain_graph_iso
      · let x : Fin U.exc := ⟨0,by omega⟩
        have hf : flag U x = 1 := by
          rcases flag_cases U x with hf | hf
          · have := sparseCount_ge_one U x hf
            omega
          · exact hf
        have hs (y : Fin U.exc) : jointS U x y = 0 := by simp [hS]
        have hc := Sdiag U x
        rw [hs x,hf] at hc
        obtain ⟨i,hi⟩ := ordinary_pattern U x hf (by omega : colEnergy U x = 1)
        let W := absorb U i x
        have hlt : W.exc < k := by change U.exc-1 < k; omega
        have hw : jointCost W = 0 := (absorb_joint_cost U i x hf hi hs).trans hu
        exact graphIso_trans (absorb_joint_iso U i x hpos hf hi hs)
          (ih W.exc hlt W rfl hw (absorb_positive U i x hpos))
  exact hall T.exc T rfl h hp


private theorem diag_energy {m : ℕ} (a : Fin m → ℤ) :
    energy (Matrix.diagonal a) = ∑ i, (a i)^2 := by
  classical
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (Matrix.diagonal a i i)^2 := Finset.sum_eq_single i
      (fun j _ hj => by simp [Matrix.diagonal_apply,Ne.symm hj])
      (fun hi => (hi (Finset.mem_univ i)).elim)
    _ = _ := by simp

private theorem neg_single_shape {r : ℕ} (a : Fin r → ℤ)
    (hs : ∑ i, a i = -1) (hb : ∑ i, (a i)^2 ≤ 1) :
    ∃ i, ∀ j, a j = if j=i then -1 else 0 := by
  classical
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! hz
    simp [hz] at hs
  obtain ⟨i,hi⟩ := hex
  have hz (j : Fin r) (hj : j ≠ i) : a j = 0 := by
    by_contra hne
    have hh := sum_pair_le (fun k => (a k)^2) (fun k => sq_nonneg (a k)) hj.symm
    dsimp only at hh
    linarith only [hh,hb,int_sq_one _ hi,int_sq_one _ hne]
  have hsum : ∑ j, a j = a i := Finset.sum_eq_single i (fun j _ hj => hz j hj)
    (fun hn => (hn (Finset.mem_univ i)).elim)
  refine ⟨i,fun j => ?_⟩
  by_cases hj : j=i
  · subst j; simp; omega
  · simp [hj,hz j hj]

private theorem template_eq_constant_single {r : ℕ} (T : Template r) (i : Fin r) (b : Bool)
    (he : T.exc = 1) (hc : ∀ a x, T.incidence a x = b)
    (hoff : ∀ a, T.offset a = if a=i then -1 else 0) :
    T = (if b then universal r i else isolated r i) := by
  cases T with
  | mk off ex hs C H hsimple =>
    dsimp at he hc hoff
    subst ex
    have hOff : off = fun a => if a=i then -1 else 0 := funext hoff
    have hC : C = fun _ _ => b := by funext a x; exact hc a x
    have hH : H = fun _ _ => false := by
      funext a x
      rw [Subsingleton.elim x a]
      exact hsimple.2 a
    subst off; subst C; subst H
    cases b <;> rfl

private theorem no_ordinary_exc_le_one {r : ℕ} (T : Template r) (h : jointCost T ≤ 2)
    (hno : ∀ x, ¬ (flag T x = 1 ∧ colEnergy T x = 1)) : T.exc ≤ 1 := by
  classical
  by_contra! he
  let x : Fin T.exc := ⟨0,by omega⟩
  let y : Fin T.exc := ⟨1,by omega⟩
  have hxy : x ≠ y := by intro hh; have hv := congrArg Fin.val hh; simp [x,y] at hv
  have hsc := sparseCount_le_one_of_small T h
  have hfull (z : Fin T.exc) (hz : flag T z = 1) : colEnergy T z = 0 := by
    rcases col_cases T h z with hc | hc
    · exact hc
    · exact False.elim (hno z ⟨hz,hc⟩)
  have hdiag (z : Fin T.exc) (hz : flag T z = 1) : jointS T z z = -1 := by
    rw [Sdiag,hfull z hz,hz]; norm_num
  have htpos (z : Fin T.exc) (hz : flag T z = 1) : 1 ≤ energy (jointT T) := by
    have htr := traceT_neg_of_zero_col T h z (hfull z hz)
    by_contra! hh
    have he0 : energy (jointT T) = 0 := by have := energy_nonneg (jointT T); omega
    have hzero := (energy_zero_iff _).mp he0
    rw [hzero,Matrix.trace_zero] at htr
    omega
  have hmix (z w : Fin T.exc) (hz : flag T z = 1) (hw : flag T w = 0) : False := by
    have hs := entry_sq_le_energy (jointS T) z z
    rw [hdiag z hz] at hs
    have hcount := sparseCount_ge_one T w hw
    have hsq : 1 ≤ (sparseCount T)^2 := by nlinarith [mul_nonneg (show 0 ≤ sparseCount T-1 by omega) (show 0 ≤ sparseCount T+1 by omega)]
    unfold jointCost at h
    linarith only [h,hsq,hs,htpos z hz]
  rcases flag_cases T x with hx | hx <;> rcases flag_cases T y with hy | hy
  · have hh := sparseCount_two T hxy hx hy; omega
  · exact hmix y x hy hx
  · exact hmix x y hx hy
  · have hrows := sum_pair_le (fun z => ∑ w, (jointS T z w)^2)
      (fun z => Finset.sum_nonneg fun w _ => sq_nonneg _) hxy
    have hr (z : Fin T.exc) (hz : flag T z = 1) : 1 ≤ ∑ w, (jointS T z w)^2 := by
      have hb := Finset.single_le_sum (f := fun w => (jointS T z w)^2)
        (fun w _ => sq_nonneg _) (Finset.mem_univ z)
      dsimp only at hb
      rw [hdiag z hz] at hb
      norm_num at hb
      exact hb
    dsimp only at hrows
    change _ ≤ energy (jointS T) at hrows
    unfold jointCost at h
    linarith only [h,hrows,hr x hx,hr y hy,htpos x hx,sq_nonneg (sparseCount T)]

/-- With no ordinary columns, only the plain, imbalanced and three
one-exception templates can occur. -/
theorem no_ordinary_shape {r n : ℕ} (T : Template r) (h : jointCost T ≤ 2)
    (hno : ∀ x, ¬ (flag T x = 1 ∧ colEnergy T x = 1)) : SixFamilies r n (graph T n) := by
  classical
  have he := no_ordinary_exc_le_one T h hno
  have hET : energy (jointT T) ≤ 2 := by
    unfold jointCost at h
    linarith only [h,sq_nonneg (sparseCount T),energy_nonneg (jointS T)]
  by_cases h0 : T.exc = 0
  · haveI : IsEmpty (Fin T.exc) := by rw [h0]; infer_instance
    have hm : jointT T = Matrix.diagonal T.offset := by
      ext i j
      simp [jointT,Matrix.mul_apply]
    rw [hm,diag_energy] at hET
    have hs : ∑ i, T.offset i = 0 := by simpa [h0] using T.offset_sum
    rcases balanced_pair_shape T.offset hs hET with hz | ⟨i,j,hij,hoff⟩
    · rw [template_eq_plain T h0 hz]
      exact Or.inl plain_graph_iso
    · rw [template_eq_imbalanced T i j h0 hoff]
      exact Or.inr (Or.inr (Or.inl ⟨i,j,hij,⟨Equiv.refl _,fun _ _ => rfl⟩⟩))
  have h1 : T.exc = 1 := by omega
  haveI : Subsingleton (Fin T.exc) := by rw [h1]; infer_instance
  let x : Fin T.exc := ⟨0,by omega⟩
  have hsum : ∑ a, T.offset a = -1 := by simpa [h1] using T.offset_sum
  rcases col_cases T h x with hz | hu
  · have hv : signedIncidence T = 0 := by
      ext a y
      rw [Subsingleton.elim y x,Matrix.zero_apply]
      exact col_zero T x hz a
    have hm : jointT T = Matrix.diagonal T.offset := by simp [jointT,hv]
    have hbudget : energy (jointT T) ≤ 1 := by
      rcases flag_cases T x with hf | hf
      · have hh := sparseCount_ge_one T x hf
        have hsq : 1 ≤ (sparseCount T)^2 := by nlinarith [mul_nonneg (show 0 ≤ sparseCount T-1 by omega) (show 0 ≤ sparseCount T+1 by omega)]
        unfold jointCost at h
        linarith only [h,hsq,energy_nonneg (jointS T)]
      · have hd : jointS T x x = -1 := by rw [Sdiag,hz,hf]; norm_num
        have hh := entry_sq_le_energy (jointS T) x x
        rw [hd] at hh
        unfold jointCost at h
        linarith only [h,hh,sq_nonneg (sparseCount T)]
    rw [hm,diag_energy] at hbudget
    obtain ⟨i,hi⟩ := neg_single_shape T.offset hsum hbudget
    have hinc (a : Fin r) (y : Fin T.exc) : T.incidence a y = dense T x := by
      rw [Subsingleton.elim y x]
      exact zero_pattern T x hz a
    have heq := template_eq_constant_single T i (dense T x) h1 hinc hi
    generalize hb : dense T x = b at heq
    cases b
    · simp only [Bool.false_eq_true,if_false] at heq
      rw [heq]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,⟨Equiv.refl _,fun _ _ => rfl⟩⟩)))
    · simp only [if_true] at heq
      rw [heq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,⟨Equiv.refl _,fun _ _ => rfl⟩⟩))))
  · have hf : flag T x = 0 := by
      rcases flag_cases T x with hf | hf
      · exact hf
      · exact False.elim (hno x ⟨hf,hu⟩)
    have hd : jointS T x x = 1 := by rw [Sdiag,hu,hf]; norm_num
    have hsc := sparseCount_ge_one T x hf
    have hsq : 1 ≤ (sparseCount T)^2 := by nlinarith [mul_nonneg (show 0 ≤ sparseCount T-1 by omega) (show 0 ≤ sparseCount T+1 by omega)]
    have hSS := entry_sq_le_energy (jointS T) x x
    rw [hd] at hSS
    have hTzero : jointT T = 0 := by
      apply (energy_zero_iff _).mp
      unfold jointCost at h
      linarith only [h,hsq,hSS,energy_nonneg (jointT T)]
    obtain ⟨i,hi⟩ := sparse_unit_pattern T x hf hu
    have hinc (a : Fin r) (y : Fin T.exc) : T.incidence a y = decide (a=i) := by
      rw [Subsingleton.elim y x]; exact hi a
    have hflag (y : Fin T.exc) : flag T y = 0 := by rw [Subsingleton.elim y x,hf]
    have hoff (a : Fin r) : T.offset a = if a=i then -1 else 0 := by
      have ht := congrFun (congrFun hTzero a) a
      simp only [jointT,Matrix.add_apply,Matrix.diagonal_apply,if_pos rfl,Matrix.mul_apply,
        Matrix.transpose_apply,Matrix.zero_apply,signedIncidence,hflag,hinc,sub_zero,decide_eq_true_eq] at ht
      by_cases ha : a=i <;> simp [ha,h1] at ht ⊢ <;> omega
    rw [template_eq_spare T i h1 hinc hoff]
    exact Or.inr (Or.inl ⟨i,⟨Equiv.refl _,fun _ _ => rfl⟩⟩)

/-- If a symmetric integer block has a nonzero off-diagonal entry and
energy at most two, exactly that entry and its transpose can be nonzero. -/
theorem only_symmetric_pair {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j = A j i) (hE : energy A ≤ 2) {x y : Fin m}
    (hxy : x ≠ y) (hn : A x y ≠ 0) :
    ∀ a b, ¬ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) → A a b = 0 := by
  classical
  have hsq : 1 ≤ (A x y)^2 := int_sq_one _ hn
  let row (i : Fin m) : ℤ := ∑ j, (A i j)^2
  have hrow (i j : Fin m) : (A i j)^2 ≤ row i :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hrx : 1 ≤ row x := hsq.trans (hrow x y)
  have hry : 1 ≤ row y := by rw [hs x y] at hsq; exact hsq.trans (hrow y x)
  have hpair := sum_pair_le row (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hxy
  change _ ≤ energy A at hpair
  intro a b hab
  by_contra hne
  have hsq' := int_sq_one _ hne
  by_cases hax : a=x
  · subst a
    have hby : b ≠ y := fun hh => hab (Or.inl ⟨rfl,hh⟩)
    have hp := sum_pair_le (fun z => (A x z)^2) (fun _ => sq_nonneg _) hby
    change (A x b)^2 + (A x y)^2 ≤ row x at hp
    linarith only [hp,hpair,hE,hsq,hsq',hry]
  · by_cases hay : a=y
    · subst a
      have hbx : b ≠ x := fun hh => hab (Or.inr ⟨rfl,hh⟩)
      have hp := sum_pair_le (fun z => (A y z)^2) (fun _ => sq_nonneg _) hbx
      change (A y b)^2 + (A y x)^2 ≤ row y at hp
      rw [hs x y] at hsq
      linarith only [hp,hpair,hE,hsq,hsq',hrx]
    · have htrip := Finset.sum_le_sum_of_subset_of_nonneg (s := ({a,x,y} : Finset (Fin m)))
        (t := Finset.univ) (f := row) (Finset.subset_univ _)
        (fun z _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.sum_insert (by simp [hax,hay]),Finset.sum_pair hxy] at htrip
      change _ ≤ energy A at htrip
      have ha := hrow a b
      linarith only [htrip,hE,hsq',ha,hrx,hry]

/-- A single exceptional edge discrepancy can be repaired to zero cost,
then the repaired balanced-graph isomorphism transports the edit. -/
theorem single_edit_shape {r n : ℕ} (T : Template r) (h : jointCost T ≤ 2)
    (hp : ∀ a, 0 < partSize T n a) {x y : Fin T.exc} (hxy : x ≠ y)
    (hne : jointS T x y ≠ 0) : IsMinus r n (graph T n) ∨ IsPlus r n (graph T n) := by
  classical
  have hE := offdiag_budget (jointS T) (jointS_symm T) hxy hne
  have ht : energy (jointT T) = 0 := by
    unfold jointCost at h
    linarith only [h,hE,sq_nonneg (sparseCount T),energy_nonneg (jointT T)]
  have hs0 : sparseCount T = 0 := by
    have hs : (sparseCount T)^2 = 0 := by
      unfold jointCost at h
      linarith only [h,hE,sq_nonneg (sparseCount T),energy_nonneg (jointT T)]
    simpa using hs
  have hE' : energy (jointS T) ≤ 2 := by
    unfold jointCost at h
    linarith only [h,energy_nonneg (jointT T),sq_nonneg (sparseCount T)]
  have hzeros := only_symmetric_pair (jointS T) (jointS_symm T) hE' hxy hne
  have hf : flag T x = 1 := by
    rcases flag_cases T x with hf | hf
    · have := sparseCount_ge_one T x hf
      omega
    · exact hf
  have hd : jointS T x x = 0 := hzeros x x (by simp [hxy])
  have hc : colEnergy T x = 1 := by have hh := Sdiag T x; rw [hd,hf] at hh; omega
  obtain ⟨i,hi⟩ := ordinary_pattern T x hf hc
  let b := T.incidence i y
  let U : Template r := { T with exceptional := edit T.exceptional x y b
                                 exceptional_simple := edit_simple T.exceptional_simple hxy b }
  have hsameT : jointT U = jointT T := rfl
  have hsameC : sparseCount U = sparseCount T := rfl
  have hSu : jointS U = 0 := by
    ext a c
    by_cases hac : (a=x ∧ c=y) ∨ (a=y ∧ c=x)
    · rcases hac with ⟨ha,hc'⟩ | ⟨ha,hc'⟩
      · rw [ha,hc',ordinary_joint_row U x i (show flag U x=1 from hf) (show ∀ a, U.incidence a x=decide (a≠i) from hi) y]
        simp [U,edit,b]
      · rw [ha,hc',jointS_symm U y x,ordinary_joint_row U x i (show flag U x=1 from hf)
          (show ∀ a, U.incidence a x=decide (a≠i) from hi) y]
        simp [U,edit,b]
    · have hh : jointS U a c = jointS T a c := by
        simp [jointS,U,edit,hac,signedIncidence,flag,dense,weight]
        rfl
      rw [hh,hzeros a c hac,Matrix.zero_apply]
  have hcost : jointCost U = 0 := by
    unfold jointCost
    rw [hsameT,hsameC,hs0,ht,hSu]
    simp [energy]
  obtain ⟨e,he⟩ := zero_joint_iso U hcost (show ∀ a, 0 < partSize U n a from hp)
  let p : Fin r × Fin n := e (.inr x)
  let q : Fin r × Fin n := e (.inr y)
  have hpq : p ≠ q := fun hh => hxy (Sum.inr.inj (e.injective hh))
  have hneq : T.exceptional x y ≠ b := by
    intro hh
    apply hne
    rw [ordinary_joint_row T x i hf hi y,hh]
    simp [b]
  have hval : balanced r n p q = b := by
    have hh := he (.inr x) (.inr y)
    simpa [p,q,U,graph,edit,b] using hh.symm
  have hgraph : graph T n = edit (graph U n) (.inr x) (.inr y) (T.exceptional x y) := by
    funext a c
    cases a with
    | inl a => cases c <;> simp [graph,edit,U]
    | inr a =>
      cases c with
      | inl c => simp [graph,edit,U]
      | inr c =>
        by_cases hac : (a=x ∧ c=y) ∨ (a=y ∧ c=x)
        · rcases hac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [graph,edit,T.exceptional_simple.1]
        · simp [graph,edit,U,hac]
  have hIso : Iso (graph T n) (edit (balanced r n) p q (T.exceptional x y)) := by
    refine ⟨e,?_⟩
    intro a c
    rw [hgraph]
    have heqx (u : Vertices T n) : e u = p ↔ u = .inr x := e.injective.eq_iff
    have heqy (u : Vertices T n) : e u = q ↔ u = .inr y := e.injective.eq_iff
    unfold edit
    refine ite_congr ?_ (fun _ => rfl) (fun _ => he a c)
    exact propext (or_congr (and_congr (heqx a).symm (heqy c).symm)
      (and_congr (heqy a).symm (heqx c).symm))
  cases hactual : T.exceptional x y
  · have hb : b = true := by cases hb : b <;> simp_all
    have hparts : p.1 ≠ q.1 := by simpa [balanced,hb] using hval
    exact Or.inl ⟨p,q,hparts,by simpa [edgeMinus,hactual] using hIso⟩
  · have hb : b = false := by cases hb : b <;> simp_all
    have hparts : p.1 = q.1 := by simpa [balanced,hb] using hval
    exact Or.inr ⟨p,q,hparts,hpq,by simpa [edgePlus,hactual] using hIso⟩

private theorem six_of_iso {r n : ℕ} {V W : Type} {G : Adj V} {F : Adj W}
    (h : Iso G F) (hf : SixFamilies r n F) : SixFamilies r n G := by
  rcases hf with h0 | hH | hI | hZ | hU | hM | hP
  · exact Or.inl (graphIso_trans h h0)
  · obtain ⟨i,hi⟩ := hH
    exact Or.inr (Or.inl ⟨i,graphIso_trans h hi⟩)
  · obtain ⟨i,j,hij,hi⟩ := hI
    exact Or.inr (Or.inr (Or.inl ⟨i,j,hij,graphIso_trans h hi⟩))
  · obtain ⟨i,hi⟩ := hZ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,graphIso_trans h hi⟩)))
  · obtain ⟨i,hi⟩ := hU
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,graphIso_trans h hi⟩))))
  · obtain ⟨p,q,hpq,hi⟩ := hM
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,hpq,graphIso_trans h hi⟩)))))
  · obtain ⟨p,q,hpq,hne,hi⟩ := hP
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p,q,hpq,hne,graphIso_trans h hi⟩)))))

/-- Graph-level classification, with no spectral-limit assumptions. -/
theorem small_joint_classification_proof : SmallJointCostClassification := by
  classical
  intro r T hr h n hp
  let P (k : ℕ) := ∀ (U : Template r), U.exc = k → jointCost U ≤ 2 →
    (∀ a, 0 < partSize U n a) → SixFamilies r n (graph U n)
  have hall (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U he hu hpos
      by_cases hpair : ∃ x y : Fin U.exc, x ≠ y ∧ jointS U x y ≠ 0
      · obtain ⟨x,y,hxy,hne⟩ := hpair
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (single_edit_shape U hu hpos hxy hne)))))
      · have hoffdiag (x y : Fin U.exc) (hxy : x ≠ y) : jointS U x y = 0 := by
          by_contra hn
          exact hpair ⟨x,y,hxy,hn⟩
        by_cases hOrd : ∃ x : Fin U.exc, flag U x = 1 ∧ colEnergy U x = 1
        · obtain ⟨x,hf,hc⟩ := hOrd
          obtain ⟨i,hi⟩ := ordinary_pattern U x hf hc
          have hrow (y : Fin U.exc) : jointS U x y = 0 := by
            by_cases hxy : x=y
            · subst y; rw [Sdiag,hf,hc]; norm_num
            · exact hoffdiag x y hxy
          let W := absorb U i x
          have hlt : W.exc < k := by change U.exc-1 < k; have := x.isLt; omega
          have hw : jointCost W ≤ 2 := (absorb_joint_cost U i x hf hi hrow).le.trans hu
          exact six_of_iso (absorb_joint_iso U i x hpos hf hi hrow)
            (ih W.exc hlt W rfl hw (absorb_positive U i x hpos))
        · exact no_ordinary_shape U hu (fun x hx => hOrd ⟨x,hx⟩)
  exact hall T.exc T rfl h hp

end UnifiedSpectralRigidityLean.V05
