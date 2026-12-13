import MultipartiteRigidityLean.DistanceLimits
import MultipartiteRigidityLean.MatrixEigenlistBridge
import UnifiedSpectralRigidityLean.V05.JointZeroPadding
import UnifiedSpectralRigidityLean.V05.JointCostTransfer

/-! Exact bridge from a compressed quotient to full graph distances.
No asymptotic assumptions are hidden in the padding and sorting step. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial Filter
open scoped Matrix BigOperators Topology
noncomputable section

theorem cost_from_three_clusters_general {V : Type} [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) {r n : ℕ} (hr : 0<r) (hn : 0<n) (G : Adj V) (xs ys : List ℝ)
    (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced r n) ys)
    (a : ℝ) (m d : List ℝ)
    (hm : m.length=r*n-r) (hd : d.length=r-1)
    (htop : ∀ x ∈ m++d, x≤a) (hsep : ∀ x ∈ m, ∀ y ∈ d, y≤x)
    (hp : rootProduct (a::(m++d))=(matrix G).charpoly) :
    spectralCost f xs ys = f (a-(((r:ℝ)-1)*(n:ℝ)))+
      (m.map f).sum+(d.map (fun x => f (x+(n:ℝ)))).sum := by
  let m' := m.insertionSort (· ≥ ·)
  let d' := d.insertionSort (· ≥ ·)
  have hmp : m'.Perm m := List.perm_insertionSort _ _
  have hdp : d'.Perm d := List.perm_insertionSort _ _
  have hsorted : (a::(m'++d')).Pairwise (· ≥ ·) := by
    apply List.pairwise_cons.2
    refine ⟨?_,List.pairwise_append.2 ⟨List.sorted_insertionSort _ _,List.sorted_insertionSort _ _,?_⟩⟩
    · intro x hx'
      apply htop x
      rcases List.mem_append.mp hx' with h|h
      · exact List.mem_append_left _ (hmp.mem_iff.mp h)
      · exact List.mem_append_right _ (hdp.mem_iff.mp h)
    · intro x hxm y hyd
      exact hsep x (hmp.mem_iff.mp hxm) y (hdp.mem_iff.mp hyd)
  have hprod : rootProduct (a::(m'++d')) = (matrix G).charpoly := by
    have hperm := List.Perm.cons a (hmp.append hdp)
    exact ((hperm.map (fun x => X-C x)).prod_eq).trans hp
  have hxs := ordered_roots_unique hx.2.1 hsorted (hx.2.2.trans hprod.symm)
  have hy' := balanced_spectrum hr hn
  have hys := ordered_roots_unique hy.2.1 hy'.2.1 (hy.2.2.trans hy'.2.2.symm)
  rw [hxs,hys]
  have h := cost_three_blocks f a (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ)) m' d'
  rw [hmp.length_eq,hdp.length_eq,hm,hd] at h
  rw [(hmp.map f).sum_eq,(hdp.map (fun x : ℝ => f (x-(-(n:ℝ))))).sum_eq] at h
  simpa only [balancedRoots,sub_neg_eq_add] using h

/-- The characteristic polynomial of the original graph, after both
compressions, contains only the two exactly known large multiplicities. -/
theorem graph_compressed_charpoly {r n : ℕ} (T : Template r)
    (hp : ∀ i, 0 < partSize T n i) (hi : ∃ a : Fin r, a ∉ activeParts T) :
    (matrix (graph T n)).charpoly = X^(r*n-r-T.exc) *
      ((X-C (-(n:ℝ)))^(r-(activeParts T).card-1) * (compressedQ T n hi).charpoly) := by
  have hn (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have h := hp i
    unfold partSize at h
    omega
  rw [exactQuotient_charpoly T hp,card_vertices T hn,compressedQ_charpoly T n hi]
  have hc : Fintype.card (Classes T)=r+T.exc := by simp [Classes]
  rw [hc,← Nat.sub_sub]

theorem active_card_lt {r : ℕ} (T : Template r)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : (activeParts T).card < r := by
  classical
  obtain ⟨a,ha⟩ := hi
  have hsub : activeParts T ⊂ (Finset.univ : Finset (Fin r)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    intro he
    exact ha (he ▸ Finset.mem_univ a)
  simpa using Finset.card_lt_card hsub

theorem template_exc_le_zero_slots {r n : ℕ} (T : Template r)
    (hp : ∀ i, 0 < partSize T n i) : r+T.exc ≤ r*n := by
  have hn (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have h := hp i
    unfold partSize at h
    omega
  have hv := card_vertices T hn
  have hs : r ≤ ∑ i, partSize T n i := by
    have h : (∑ _i : Fin r, (1:ℕ)) ≤ ∑ i, partSize T n i :=
      Finset.sum_le_sum (fun i _ => hp i)
    simpa using h
  simp only [Vertices,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hv
  omega

/-- Given separated clusters of the small quotient, this theorem computes
both spectral objectives exactly, with no dimension factor depending on r. -/
theorem compressed_graph_cost {r n : ℕ} (hr : 0<r) (hn : 0<n)
    (T : Template r) (hp : ∀ i, 0 < partSize T n i)
    (hi : ∃ a : Fin r, a ∉ activeParts T) (xs ys : List ℝ)
    (hx : IsSpectrum (graph T n) xs) (hy : IsSpectrum (balanced r n) ys)
    (a : ℝ) (mid neg : List ℝ)
    (hm : mid.length=T.exc) (hd : neg.length=(activeParts T).card)
    (ha : 0≤a) (htop : ∀ x ∈ mid++neg, x≤a)
    (hmid : ∀ x ∈ mid, -(n:ℝ)/2 < x)
    (hneg : ∀ x ∈ neg, x≤ -(n:ℝ)/2)
    (hroot : rootProduct (a::(mid++neg))=(compressedQ T n hi).charpoly)
    (f : ℝ → ℝ) (hf : f 0=0) :
    spectralCost f xs ys = f (a-(((r:ℝ)-1)*(n:ℝ)))+
      (mid.map f).sum+(neg.map (fun x => f (x+(n:ℝ)))).sum := by
  let m := mid++List.replicate (r*n-r-T.exc) (0:ℝ)
  let d := neg++List.replicate (r-(activeParts T).card-1) (-(n:ℝ))
  have hsize := template_exc_le_zero_slots T hp
  have hact := active_card_lt T hi
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hml : m.length=r*n-r := by
    simp [m,hm]
    omega
  have hdl : d.length=r-1 := by
    simp [d,hd]
    omega
  have ht : ∀ x ∈ m++d, x≤a := by
    intro x hx'
    simp only [m,d,List.mem_append] at hx'
    rcases hx' with (hx'|hx')|(hx'|hx')
    · exact htop x (List.mem_append_left _ hx')
    · rw [List.eq_of_mem_replicate hx']; exact ha
    · exact htop x (List.mem_append_right _ hx')
    · rw [List.eq_of_mem_replicate hx']; linarith
  have hs : ∀ x ∈ m, ∀ y ∈ d, y≤x := by
    intro x hx' y hy'
    simp only [m,d,List.mem_append] at hx' hy'
    have hxm : -(n:ℝ)/2 ≤ x := by
      rcases hx' with h|h
      · exact (hmid x h).le
      · rw [List.eq_of_mem_replicate h]; linarith
    have hyd : y≤ -(n:ℝ)/2 := by
      rcases hy' with h|h
      · exact hneg y h
      · rw [List.eq_of_mem_replicate h]; linarith
    exact hyd.trans hxm
  have hprod : rootProduct (a::(m++d))=(matrix (graph T n)).charpoly := by
    rw [graph_compressed_charpoly T hp hi,← hroot]
    simp only [m,d,rootProduct,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,map_zero,sub_zero]
    ring
  have hc := cost_from_three_clusters_general f hr hn (graph T n) xs ys hx hy a m d hml hdl ht hs hprod
  rw [hc]
  simp [m,d,List.map_replicate,List.sum_replicate,hf]

/-- The square sum of an integer Hermitian block is exactly its integer
energy, not a numerical approximation. -/
theorem intBlock_square_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j=A j i) (xs : List ℝ) (hx : IsIntBlockSpectrum A xs) :
    (xs.map (fun x => x^2)).sum=(energy A:ℝ) := by
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j => (A i j:ℝ)
  have hB : B.IsHermitian := by
    apply (real_isHermitian_iff_transpose _).2
    ext i j
    change (A j i:ℝ)=(A i j:ℝ)
    exact_mod_cast hs j i
  have he : xs=orderedMatrixEigenvalues hB := by
    apply ordered_roots_unique hx.2.1 (orderedMatrixEigenvalues_sorted hB)
    exact hx.2.2.trans (orderedMatrixEigenvalues_charpoly hB).symm
  rw [he,sum_ordered_sq_eq_frobenius hB]
  simp [frobeniusSq,energy,B,Int.cast_sum,Int.cast_pow]

end
end UnifiedSpectralRigidityLean.V05
