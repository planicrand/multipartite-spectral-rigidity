import MultipartiteRigidityLean.SpareCubic
import MultipartiteRigidityLean.Cospectrality

namespace MultipartiteRigidityLean
open Polynomial Filter Topology Matrix
open scoped Matrix BigOperators

theorem polynomial_root_between {p : Polynomial ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ t, a < t ∧ t < b ∧ p.eval t = 0 := by
  have h := intermediate_value_Icc hab (f := fun t => p.eval t) p.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p.eval a) (p.eval b) from ⟨ha.le,hb.le⟩)
  obtain ⟨t,ht,hr⟩ := h
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,hr⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

theorem spareCubic_signs {r n : ℝ} (hr : 3 ≤ r) (hn : 2 ≤ n) :
    (spareCubic r n).eval (-n) < 0 ∧ 0 < (spareCubic r n).eval 0 ∧
    (spareCubic r n).eval ((r-2)*n) < 0 ∧ 0 < (spareCubic r n).eval ((r-1)*n) := by
  have h1 : (spareCubic r n).eval (-n) = -(r-1)*n := by simp [spareCubic]; ring
  have h2 : (spareCubic r n).eval 0 = (r-2)*n*(n-1) := by simp [spareCubic]
  have h3 : (spareCubic r n).eval ((r-2)*n) = -((r-2)*n*(n-1)*(r-1)*n) := by
    simp [spareCubic]; ring
  have h4 : (spareCubic r n).eval ((r-1)*n) =
      ((r-1)*n)^2-n*(n-1) := by simp [spareCubic]; ring
  have hn0 : 0<n := by linarith
  have hr1 : 0<r-1 := by linarith
  have hr2 : 0<r-2 := by linarith
  have hn1 : 0<n-1 := by linarith
  rw [h1,h2,h3,h4]
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hr1) hn0,by positivity,
    neg_neg_of_pos (by positivity),?_⟩
  have hmul : n ≤ (r-1)*n := by nlinarith only [mul_nonneg (sub_nonneg.mpr (show 2 ≤ r by linarith)) hn0.le]
  have hs := pow_le_pow_left₀ hn0.le hmul 2
  nlinarith only [hs,hn0]

theorem spareCubic_roots {r n : ℝ} (hr : 3 ≤ r) (hn : 2 ≤ n) :
    ∃ a b c : ℝ, -n < c ∧ c < 0 ∧ 0 < b ∧ b < a ∧
      rootProduct [a,b,c] = spareCubic r n := by
  obtain ⟨hs1,hs2,hs3,hs4⟩ := spareCubic_signs hr hn
  have hd : 0 ≤ (r-2)*n := mul_nonneg (by linarith) (by linarith)
  have he : (r-2)*n ≤ (r-1)*n := by nlinarith only [show 0 ≤ n by linarith]
  obtain ⟨c,hc,hc0,hce⟩ := polynomial_root_between (by linarith) hs1 hs2
  obtain ⟨a,ha,_,hae⟩ := polynomial_root_between he hs3 hs4
  obtain ⟨b,hb,hbd,hbe⟩ := polynomial_root_between (p := -spareCubic r n) hd
    (by simpa using neg_neg_of_pos hs2) (by simpa using neg_pos.mpr hs3)
  have hbe' : (spareCubic r n).eval b = 0 := by simpa using hbe
  let roots := orderedMatrixEigenvalues (threeQuotient_hermitian r n)
  have heq : rootProduct roots = spareCubic r n :=
    (orderedMatrixEigenvalues_charpoly _).trans (threeQuotient_charpoly (by linarith) (by linarith))
  have ha' : a ∈ roots := (rootProduct_eval_eq_zero_iff roots a).1 (heq.symm ▸ hae)
  have hb' : b ∈ roots := (rootProduct_eval_eq_zero_iff roots b).1 (heq.symm ▸ hbe')
  have hc' : c ∈ roots := (rootProduct_eval_eq_zero_iff roots c).1 (heq.symm ▸ hce)
  have hlen : roots.length = 3 := by simp [roots,orderedMatrixEigenvalues_length]
  have hab : b<a := hbd.trans ha
  have hbc : c<b := hc0.trans hb
  have hsub : ([a,b,c] : List ℝ).toFinset ⊆ roots.toFinset := by
    intro x hx
    simp at hx
    simp [hx.elim (fun h => h ▸ ha') (fun h => h.elim (fun h => h ▸ hb') (fun h => h ▸ hc'))]
  have hnod : ([a,b,c] : List ℝ).Nodup := by
    simp [ne_of_gt hab,ne_of_gt hbc,ne_of_gt (hbc.trans hab)]
  have hcard : roots.toFinset.card = roots.length := by
    refine le_antisymm (List.toFinset_card_le roots) ?_
    have h := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnod,show ([a,b,c] : List ℝ).length = roots.length by simp [hlen]] at h
  have hnod' : roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard
  have hsets : ([a,b,c] : List ℝ).toFinset = roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hnod,hcard,hlen]
    simp
  have hs : ([a,b,c] : List ℝ).Pairwise (· ≥ ·) := by simp [hab.le,hbc.le,(hbc.trans hab).le]
  have hperm : ([a,b,c] : List ℝ).Perm roots :=
    (List.perm_ext_iff_of_nodup hnod hnod').2 (fun x => by simpa using congrArg (fun S : Finset ℝ => x ∈ S) hsets)
  have hf := List.eq_of_perm_of_sorted hperm hs (orderedMatrixEigenvalues_sorted _)
  exact ⟨a,b,c,hc,hc0,hb,hab,hf ▸ heq⟩

theorem spare_cubic_exact_cost {r n : ℕ} (hr : 3 ≤ r) (hn : 2 ≤ n) (i : Fin r)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∃ a b c : ℝ, -((n:ℝ)) < c ∧ c < 0 ∧ 0 < b ∧ b < a ∧
      rootProduct [a,b,c] = spareCubic r n ∧
      spectralCost f (templateRoots (spare r i) n) (balancedRoots r n) =
        f (a-(((r:ℝ)-1)*(n:ℝ))) + f b + f (c+(n:ℝ)) := by
  obtain ⟨a,b,c,hc,hc0,hb,hab,hroots⟩ :=
    spareCubic_roots (show (3:ℝ) ≤ r by exact_mod_cast hr) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  refine ⟨a,b,c,hc,hc0,hb,hab,hroots,?_⟩
  let m := r*n-r-1
  let d := r-2
  let xs := a :: (b :: (List.replicate m (0:ℝ) ++ c :: List.replicate d (-(n:ℝ))))
  have hrn : r ≤ r*n := by have h := Nat.mul_le_mul_left r (show 1 ≤ n by omega); simpa using h
  have hcard : m+1 = r*n-r := by
    have h := Nat.mul_le_mul_left r hn
    simp only [Nat.mul_two] at h
    dsimp [m]
    omega
  have hxs : xs.Pairwise (· ≥ ·) := by
    simp [xs,List.pairwise_cons,List.pairwise_append,List.mem_replicate,
      (show 0 ≤ a by linarith),hb.le,hc.le,hc0.le,hab.le,
      (show c ≤ a by linarith),(show -(n:ℝ) ≤ a by linarith),
      (show c ≤ b by linarith),(show -(n:ℝ) ≤ b by linarith)]
    constructor <;> intro t ht <;>
      rcases ht with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> linarith only [hc,hc0,hb,hab]
  have hx : rootProduct xs = (matrix (graph (spare r i) n)).charpoly := by
    rw [spare_graph_cubic_charpoly hr hn i,← hroots]
    simp only [xs,rootProduct,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,map_zero,sub_zero,List.map_nil,List.prod_nil,mul_one,m,d]
    ring
  have hp : (templateRoots (spare r i) n).Pairwise (· ≥ ·) := List.sorted_insertionSort _ _
  have ht : rootProduct (templateRoots (spare r i) n) = (matrix (graph (spare r i) n)).charpoly := by
    have hh := (List.perm_insertionSort (· ≥ ·) (quotientRoots (spare r i) n ++ List.replicate m 0)).map
      (fun x => X-C x)
    have hh' : rootProduct (templateRoots (spare r i) n) =
        rootProduct (quotientRoots (spare r i) n ++ List.replicate m 0) := hh.prod_eq
    have hpos (j : Fin r) : 0 < partSize (spare r i) n j := by
      rw [spare_partSize i j (by omega : 0 < n)]
      split <;> omega
    have hnon (j : Fin r) : 0 ≤ (n:ℤ)+(spare r i).offset j := by
      have h := hpos j
      unfold partSize at h
      omega
    have hQ := exactQuotient_charpoly (spare r i) hpos
    rw [card_vertices _ hnon] at hQ
    have hcardQ : Fintype.card (Classes (spare r i)) = r+1 := by simp [spare,Fintype.card_sum]
    rw [hcardQ,← Nat.sub_sub] at hQ
    rw [hh',rootProduct_append,rootProduct_replicate_zero,hQ]
    change (rootProduct (quotientRoots (spare r i) n))*X^m =
      X^m * (exactQuotient (spare r i) n).charpoly
    rw [quotientRoots,orderedMatrixEigenvalues_charpoly,mul_comm]
  rw [ordered_roots_unique hp hxs (ht.trans hx.symm)]
  let mid := b :: List.replicate m (0:ℝ)
  let tail := c :: List.replicate d (-(n:ℝ))
  have hlen : mid.length = r*n-r := by simp [mid,m,hcard]
  have hdlen : tail.length = r-1 := by simp [tail,d]; omega
  have he := cost_three_blocks f a (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ)) mid tail
  rw [hlen,hdlen] at he
  change spectralCost f (a :: (mid ++ tail)) _ = _
  change spectralCost f (a :: (mid ++ tail)) (balancedRoots r n) = _ at he
  rw [he]
  simp [mid,tail,hf,List.map_replicate,List.sum_replicate,sub_neg_eq_add]

theorem cospectrality_eventually_cubic {r : ℕ} (hr : 3 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∃ a b c : ℝ,
      -(n:ℝ) < c ∧ c < 0 ∧ 0 < b ∧ b < a ∧ rootProduct [a,b,c] = spareCubic r n ∧
      cospectrality l1 r n = |a-(((r:ℝ)-1)*(n:ℝ))| + |b| + |c+(n:ℝ)| ∧
      cospectrality sqL2 r n = (a-(((r:ℝ)-1)*(n:ℝ)))^2 + b^2 + (c+(n:ℝ))^2 := by
  let i : Fin r := ⟨0,by omega⟩
  filter_upwards [spare_attains_minima hr i,eventually_ge_atTop (2:ℕ)] with n hmin hn
  obtain ⟨a,b,c,hc,hc0,hb,hab,hp,hcost⟩ := spare_cubic_exact_cost hr hn i (fun x => |x|) abs_zero
  obtain ⟨a',b',c',hc',hc0',hb',hab',hp',hcost'⟩ :=
    spare_cubic_exact_cost hr hn i (fun x => x^2) (by norm_num)
  have hpair (x y z : ℝ) (hz : z < 0) (hy : 0 < y) (hxy : y < x) :
      ([x,y,z] : List ℝ).Pairwise (· ≥ ·) := by
    simp [hxy.le,(hz.trans hy).le,(hz.trans (hy.trans hxy)).le]
  have he := ordered_roots_unique (hpair a b c hc0 hb hab) (hpair a' b' c' hc0' hb' hab')
    (hp.trans hp'.symm)
  simp only [List.cons.injEq] at he
  obtain ⟨ha,hhb,hhc,_⟩ := he
  subst a'; subst b'; subst c'
  refine ⟨a,b,c,hc,hc0,hb,hab,hp,?_,?_⟩
  · exact hmin.1.csInf_eq.trans hcost
  · exact hmin.2.csInf_eq.trans hcost'

end MultipartiteRigidityLean
