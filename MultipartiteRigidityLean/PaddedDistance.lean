import MultipartiteRigidityLean.ClusterModel
import MultipartiteRigidityLean.SpectrumPadding
import MultipartiteRigidityLean.BalancedSpectrum

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix BigOperators

def spectralCost (f : ℝ → ℝ) (a b : List ℝ) : ℝ :=
  (List.zipWith (fun x y => f (x-y)) a b).sum

theorem zipWith_replicate_length {A B C : Type}
    (f : A → B → C) (a : List A) (b : B) :
    List.zipWith f a (List.replicate a.length b) = a.map (fun x => f x b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,ih]

theorem cost_three_blocks (f : ℝ → ℝ) (a b t : ℝ) (m d : List ℝ) :
    spectralCost f (a :: (m ++ d)) (b :: (List.replicate m.length 0 ++ List.replicate d.length t)) =
      f (a-b) + (m.map f).sum + (d.map fun x => f (x-t)).sum := by
  unfold spectralCost
  rw [List.zipWith_cons_cons,List.sum_cons,List.zipWith_append (by simp : m.length = (List.replicate m.length (0:ℝ)).length),
    List.sum_append,zipWith_replicate_length,zipWith_replicate_length]
  simp only [sub_zero]
  ring

theorem sorted_pad_middle {x : ℝ} {m d : List ℝ}
    (hs : (x :: (m ++ d)).Pairwise (· ≥ ·)) (hx : 0 ≤ x)
    (hd : ∀ y ∈ d, y ≤ 0) (z : ℕ) :
    (((x :: (m ++ d)) ++ List.replicate z 0).insertionSort (· ≥ ·)) =
      x :: (((m ++ List.replicate z 0).insertionSort (· ≥ ·)) ++ d) := by
  let c := List.replicate z (0:ℝ)
  let m' := (m ++ c).insertionSort (· ≥ ·)
  have hm : m'.Perm (m ++ c) := List.perm_insertionSort _ _
  have hmem (a : ℝ) (ha : a ∈ m') : a ∈ m ∨ a = 0 := by
    rcases List.mem_append.1 (hm.mem_iff.1 ha) with h | h
    · exact Or.inl h
    · exact Or.inr (List.eq_of_mem_replicate h)
  have hperm : ((x :: (m ++ d)) ++ c).Perm (x :: (m' ++ d)) := by
    rw [List.cons_append]
    apply List.Perm.cons
    have hswap : ((m ++ d) ++ c).Perm ((m ++ c) ++ d) := by
      simp only [List.append_assoc]
      exact (List.perm_append_comm (l₁ := d) (l₂ := c)).append_left m
    exact hswap.trans (hm.symm.append_right d)
  have hs0 := List.pairwise_cons.1 hs
  have hs1 := List.pairwise_append.1 hs0.2
  apply List.eq_of_perm_of_sorted ((List.perm_insertionSort _ _).trans hperm)
    (List.sorted_insertionSort _ _)
  apply List.pairwise_cons.2
  refine ⟨?_,List.pairwise_append.2 ⟨List.sorted_insertionSort _ _,hs1.2.1,?_⟩⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases hmem a ha with h | rfl
      · exact hs0.1 _ (List.mem_append_left _ h)
      · exact hx
    · exact hs0.1 _ (List.mem_append_right _ ha)
  · intro a ha b hb
    rcases hmem a ha with h | rfl
    · exact hs1.2.2 _ h _ hb
    · exact hd _ hb

/-- Adding common zero eigenvalues changes neither ordered spectral cost
when the padded entries all lie in the zero-reference cluster. -/
theorem spectralCost_pad_middle (f : ℝ → ℝ) (hf : f 0 = 0) {x : ℝ} {m d : List ℝ}
    (hs : (x :: (m ++ d)).Pairwise (· ≥ ·)) (hx : 0 ≤ x)
    (hd : ∀ y ∈ d, y ≤ 0) (z : ℕ) (b t : ℝ) :
    spectralCost f (((x :: (m ++ d)) ++ List.replicate z 0).insertionSort (· ≥ ·))
      (b :: (List.replicate (m.length+z) 0 ++ List.replicate d.length t)) =
    spectralCost f (x :: (m ++ d))
      (b :: (List.replicate m.length 0 ++ List.replicate d.length t)) := by
  rw [sorted_pad_middle hs hx hd z]
  let c := (m ++ List.replicate z (0:ℝ)).insertionSort (· ≥ ·)
  have hp : c.Perm (m ++ List.replicate z 0) := List.perm_insertionSort _ _
  have hl : c.length = m.length+z := by rw [hp.length_eq]; simp
  rw [← hl,cost_three_blocks,cost_three_blocks,(hp.map f).sum_eq]
  simp [hf]

noncomputable def quotientRoots {r : ℕ} (T : Template r) (n : ℕ) : List ℝ :=
  orderedMatrixEigenvalues (exactQuotient_hermitian T n)

noncomputable def quotientReference (r h n : ℕ) : List ℝ :=
  (((r:ℝ)-1)*(n:ℝ)) :: (List.replicate h 0 ++ List.replicate (r-1) (-(n:ℝ)))

noncomputable def correctionList {r : ℕ} (T : Template r) : List ℝ :=
  topShift T :: (smallCorrections T ++ negativeCorrections T)

theorem negativeCorrections_length {r : ℕ} (hr : 0 < r) (T : Template r) :
    (negativeCorrections T).length = r-1 := by
  obtain ⟨hNV,hWN⟩ := centeredBlock_annihilates_constant hr T
  have hz := rankOneSwap_zero_mem _ _ (centeredBlock_hermitian T)
    (averageRow_constantColumn hr) hNV hWN
  unfold negativeCorrections
  rw [List.length_erase_of_mem hz,orderedMatrixEigenvalues_length,Fintype.card_fin]

theorem smallCorrections_length {r : ℕ} (T : Template r) : (smallCorrections T).length = T.exc := by
  simp [smallCorrections,orderedMatrixEigenvalues_length]

theorem quotientRoots_length {r : ℕ} (T : Template r) (n : ℕ) :
    (quotientRoots T n).length = r+T.exc := by
  simp [quotientRoots,orderedMatrixEigenvalues_length,Fintype.card_sum]

theorem correctionList_length {r : ℕ} (hr : 0 < r) (T : Template r) :
    (correctionList T).length = r+T.exc := by
  simp only [correctionList,List.length_cons,List.length_append,
    smallCorrections_length,negativeCorrections_length hr]
  omega

theorem quotientReference_length {r h n : ℕ} (hr : 0 < r) :
    (quotientReference r h n).length = r+h := by
  simp only [quotientReference,List.length_cons,List.length_append,List.length_replicate]
  omega

theorem clusterList_zip {r : ℕ} (hr : 0 < r) (T : Template r) (n : ℕ) :
    clusterList T n = List.zipWith (· + ·) (quotientReference r T.exc n) (correctionList T) := by
  unfold clusterList quotientReference correctionList
  rw [List.zipWith_cons_cons,List.zipWith_append (by simp [smallCorrections_length])]
  have h (a : List ℝ) (c : ℝ) :
      List.zipWith (· + ·) (List.replicate a.length c) a = a.map (fun x => x+c) := by
    induction a with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ,ih,add_comm]
  rw [← smallCorrections_length T,← negativeCorrections_length hr T,h,h]
  simp [sub_eq_add_neg]

theorem zipWith_getElem! {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
    (f : A → B → C) (a : List A) (b : List B) (k : ℕ)
    (ha : k < a.length) (hb : k < b.length) :
    (List.zipWith f a b)[k]! = f a[k]! b[k]! := by
  have h : k < (List.zipWith f a b).length := by simp [ha,hb]
  rw [getElem!_pos (List.zipWith f a b) k h,getElem!_pos a k ha,getElem!_pos b k hb,List.getElem_zipWith]

theorem map_sum_eq_fin {A : Type} [Inhabited A] (f : A → ℝ)
    (a : List A) {s : ℕ} (ha : a.length = s) :
    (a.map f).sum = ∑ i : Fin s, f a[i.val]! := by
  subst s
  rw [← Fin.sum_ofFn, ← List.ofFn_getElem_eq_map]
  apply congrArg List.sum
  congr 1
  funext i
  rw [getElem!_pos a i.val i.isLt]

theorem spectralCost_eq_fin (f : ℝ → ℝ) (a b : List ℝ) {s : ℕ}
    (ha : a.length = s) (hb : b.length = s) :
    spectralCost f a b = ∑ i : Fin s, f (a[i.val]! - b[i.val]!) := by
  unfold spectralCost
  have h : (List.zipWith (fun x y => f (x-y)) a b).length = s := by simp [ha,hb]
  rw [show (List.zipWith (fun x y => f (x-y)) a b).sum =
    ((List.zipWith (fun x y => f (x-y)) a b).map id).sum by simp,map_sum_eq_fin id _ h]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : (i:ℕ) < a.length := by simpa only [ha] using i.isLt
  have h₂ : (i:ℕ) < b.length := by simpa only [hb] using i.isLt
  exact zipWith_getElem! _ a b i h₁ h₂

theorem quotient_deviation_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (i : Fin (r+T.exc)) :
    Tendsto (fun n : ℕ => (quotientRoots T n)[i.val]! - (quotientReference r T.exc n)[i.val]!)
      atTop (𝓝 ((correctionList T)[i.val]!)) := by
  have hr' : 0 < r := by omega
  have hi : (i:ℕ) < Fintype.card (Classes T) := by simpa using i.isLt
  have h := (quotient_ordered_spectrum_cluster_limit hr T i hi).add
    (tendsto_const_nhds (x := (correctionList T)[i.val]!))
  rw [zero_add] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro n
  have ha : (i:ℕ) < (quotientReference r T.exc n).length := by
    rw [quotientReference_length hr']; exact i.isLt
  have hb : (i:ℕ) < (correctionList T).length := by
    rw [correctionList_length hr']; exact i.isLt
  change (quotientRoots T n)[i.val]! - (clusterList T n)[i.val]! + (correctionList T)[i.val]! = _
  rw [clusterList_zip hr',zipWith_getElem! _ _ _ _ ha hb]
  ring

theorem quotient_spectralCost_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => spectralCost f (quotientRoots T n) (quotientReference r T.exc n))
      atTop (𝓝 (((correctionList T).map f).sum)) := by
  have hr' : 0 < r := by omega
  rw [map_sum_eq_fin f _ (correctionList_length hr' T)]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (r+T.exc))),
      Tendsto (fun n : ℕ => f ((quotientRoots T n)[i.val]! - (quotientReference r T.exc n)[i.val]!))
        atTop (𝓝 (f ((correctionList T)[i.val]!))) := by
    intro i _
    exact (hf.continuousAt).tendsto.comp (quotient_deviation_limit hr T i)
  apply (tendsto_finset_sum _ h).congr'
  exact Filter.Eventually.of_forall (fun n => (spectralCost_eq_fin _ _ _
    (quotientRoots_length T n) (quotientReference_length hr')).symm)

theorem quotientReference_getElem!_tail {r h n j : ℕ} (hj : j < r-1) :
    (quotientReference r h n)[h+1+j]! = -(n:ℝ) := by
  have hi : h+1+j < (quotientReference r h n).length := by
    simp [quotientReference]
    omega
  rw [show h+1+j = (h+j)+1 by omega]
  unfold quotientReference
  rw [List.getElem!_cons_succ]
  have hi' : h+j < ((List.replicate h (0:ℝ)) ++ List.replicate (r-1) (-(n:ℝ))).length := by
    simp
    omega
  rw [getElem!_pos _ (h+j) hi',List.getElem_append_right (by simp)]
  simp

theorem quotient_eventually_signs {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    ∀ᶠ n in atTop, (0:ℝ) ≤ (quotientRoots T n)[0]! ∧
      ∀ y ∈ (quotientRoots T n).drop (T.exc+1), y ≤ 0 := by
  have hr' : 0 < r := by omega
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (r+T.exc),
      |(quotientRoots T n)[i.val]! - (quotientReference r T.exc n)[i.val]! -
        (correctionList T)[i.val]!| < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (quotient_deviation_limit hr T i)) 1
      (by norm_num : (0:ℝ)<1)
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : ∀ᶠ n : ℕ in atTop, ∀ a ∈ correctionList T, |a|+2 ≤ (n:ℝ) :=
    eventually_list_mem atTop (correctionList T) _ (fun a _ => tendsto_atTop.mp hcast _)
  filter_upwards [hbound,hc] with n hn hcn
  have hrc : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hnc : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hdiff : (n:ℝ) ≤ ((r:ℝ)-1)*(n:ℝ) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hrc) hnc]
  have hcc (i : Fin (r+T.exc)) : |(correctionList T)[i.val]!|+2 ≤ (n:ℝ) := by
    have hi : (i:ℕ) < (correctionList T).length := by rw [correctionList_length hr']; exact i.isLt
    apply hcn
    rw [getElem!_pos (correctionList T) i.val hi]
    exact List.getElem_mem hi
  constructor
  · let i : Fin (r+T.exc) := ⟨0, by omega⟩
    have h₁ := abs_lt.mp (hn i)
    have h₂ := hcc i
    change |(correctionList T)[0]!|+2 ≤ (n:ℝ) at h₂
    have hi : (i:ℕ) = 0 := rfl
    simp only [hi,quotientReference,List.getElem!_cons_zero] at h₁
    linarith only [h₁.1,h₂,neg_abs_le ((correctionList T)[0]!),hdiff]
  · intro y hy
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hy
    have hj' : j < r-1 := by
      rw [List.length_drop,quotientRoots_length] at hj
      omega
    let i : Fin (r+T.exc) := ⟨T.exc+1+j, by omega⟩
    have h₁ := abs_lt.mp (hn i)
    have h₂ := hcc i
    have href : (quotientReference r T.exc n)[i.val]! = -(n:ℝ) :=
      quotientReference_getElem!_tail hj'
    have hval : (quotientRoots T n)[i.val]! = y := by
      have hi : i.val < (quotientRoots T n).length := by rw [quotientRoots_length]; exact i.isLt
      rw [getElem!_pos (quotientRoots T n) i.val hi]
      exact (List.getElem_drop.symm.trans he)
    rw [href,hval] at h₁
    linarith only [h₁.2,h₂,le_abs_self ((correctionList T)[i.val]!)]

noncomputable def templateRoots {r : ℕ} (T : Template r) (n : ℕ) : List ℝ :=
  ((quotientRoots T n) ++ List.replicate (r*n-r-T.exc) 0).insertionSort (· ≥ ·)

theorem template_spectralCost_eventually_eq_quotient {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∀ᶠ n : ℕ in atTop, spectralCost f (templateRoots T n) (balancedRoots r n) =
      spectralCost f (quotientRoots T n) (quotientReference r T.exc n) := by
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  filter_upwards [quotient_eventually_signs hr T,eventually_ge_atTop n₀] with n hn hlarge
  have hlen := quotientRoots_length T n
  have hsize : r+T.exc ≤ r*n := by
    have hpos := hn₀ n hlarge
    have hnonneg (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
      have h := hpos i
      unfold partSize at h
      omega
    have hv := card_vertices T hnonneg
    have hs : r ≤ ∑ i, partSize T n i := by
      have h : (∑ _i : Fin r, 1) ≤ ∑ i, partSize T n i :=
        Finset.sum_le_sum (fun i _ => hpos i)
      simpa using h
    simp only [Vertices,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hv
    omega
  have hsorted := orderedMatrixEigenvalues_sorted (exactQuotient_hermitian T n)
  change (quotientRoots T n).Pairwise (· ≥ ·) at hsorted
  unfold templateRoots
  generalize hq : quotientRoots T n = q at hlen hn hsorted ⊢
  cases q with
  | nil => simp at hlen; omega
  | cons x xs =>
    simp only [List.length_cons] at hlen
    let m := xs.take T.exc
    let d := xs.drop T.exc
    have hm : m.length = T.exc := by simp [m,List.length_take]; omega
    have hd : d.length = r-1 := by simp [d]; omega
    have hmd : m ++ d = xs := List.take_append_drop _ _
    simp only [List.getElem!_cons_zero,List.drop_succ_cons] at hn
    rw [← hmd] at hsorted ⊢
    have hgood := spectralCost_pad_middle f hf0 hsorted hn.1 hn.2 (r*n-r-T.exc)
      (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ))
    have hl : m.length+(r*n-r-T.exc) = r*n-r := by omega
    rw [hl,hm,hd] at hgood
    simpa only [balancedRoots,quotientReference,List.singleton_append,List.append_assoc,List.cons_append]
      using hgood

theorem template_spectralCost_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) :
    Tendsto (fun n : ℕ => spectralCost f (templateRoots T n) (balancedRoots r n))
      atTop (𝓝 (((correctionList T).map f).sum)) := by
  apply (quotient_spectralCost_limit hr T f hf).congr'
  filter_upwards [template_spectralCost_eventually_eq_quotient hr T f hf0] with n hn
  exact hn.symm

end MultipartiteRigidityLean
