import UnifiedSpectralRigidityLean.V05.JointSpectralPacking

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

private def rawPath {I : Type} [DecidableEq I] (t : Triple I) (i : I) : ℝ :=
  (if i=t.1 then 1 else 0)-2*(if i=t.2.1 then 1 else 0)+(if i=t.2.2 then 1 else 0)

private theorem rawPath_sum {I : Type} [Fintype I] [DecidableEq I]
    (t : Triple I) (f : I → ℝ) :
    ∑ i, rawPath t i*f i = f t.1-2*f t.2.1+f t.2.2 := by
  simp only [rawPath,add_mul,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem rawPath_zero {I : Type} [DecidableEq I] (t : Triple I) {i : I}
    (hi : i ∉ tripleSupport t) : rawPath t i=0 := by
  simp [tripleSupport] at hi
  simp [rawPath,hi.1,hi.2.1,hi.2.2]

private theorem rawPath_values {I : Type} [DecidableEq I] (G : Adj I) (hG : IsSimple G)
    (t : Triple I) (ht : ComplementP3 G t) :
    rawPath t t.1=1 ∧ rawPath t t.2.1= -2 ∧ rawPath t t.2.2=1 := by
  obtain ⟨h1,h2,h3⟩ := complementP3_distinct G hG t ht
  simp [rawPath,h1,h2,h3,h1.symm,h2.symm,h3.symm]

/-- The packing's columns are precisely the unit (1,-2,1) contrasts. -/
def packingMatrix {I : Type} [DecidableEq I] (F : Finset (Triple I)) :
    Matrix I {t : Triple I // t∈F} ℝ := fun i t => rawPath t.val i / Real.sqrt 6

theorem packingMatrix_orthogonal {I : Type} [Fintype I] [DecidableEq I]
    (G : Adj I) (hG : IsSimple G) (F : Finset (Triple I)) (hF : P3Packing G F) :
    (packingMatrix F)ᵀ*packingMatrix F=1 := by
  classical
  ext t u
  have hs : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  have hsn : Real.sqrt 6≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have he : ((packingMatrix F)ᵀ*packingMatrix F) t u =
      (∑ i, rawPath t.val i*rawPath u.val i)/6 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,packingMatrix,div_mul_div_comm,← Finset.sum_div]
    rw [← pow_two,hs]
  rw [he,Matrix.one_apply]
  by_cases h : t=u
  · subst u
    obtain ⟨h1,h2,h3⟩ := rawPath_values G hG t.val (hF.1 t.val t.property)
    rw [rawPath_sum,h1,h2,h3,if_pos rfl]
    norm_num
  · have hdis := Finset.disjoint_left.mp (hF.2 t.val t.property u.val u.property
      (fun h' => h (Subtype.ext h')))
    have hzero : (∑ i, rawPath t.val i*rawPath u.val i)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i∈tripleSupport t.val
      · rw [rawPath_zero u.val (fun hu => hdis hi hu),mul_zero]
      · rw [rawPath_zero t.val hi,zero_mul]
    simp [hzero,h]

/-- Constant vectors are orthogonal to the packing. -/
theorem packingMatrix_constant {I : Type} [Fintype I] [DecidableEq I]
    (F : Finset (Triple I)) (c : ℝ) : (packingMatrix F)ᵀ*ᵥ(fun _ => c)=0 := by
  funext t
  change (∑ i, (rawPath t.val i/Real.sqrt 6)*c)=0
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  rw [rawPath_sum]
  ring

theorem packingMatrix_rayleigh {I : Type} [Fintype I] [DecidableEq I]
    (G : Adj I) (hG : IsSimple G) (F : Finset (Triple I)) (hF : P3Packing G F)
    (t : {t : Triple I // t∈F}) :
    (fun i => packingMatrix F i t)⬝ᵥ(matrix G*ᵥ(fun i => packingMatrix F i t))=1/3 := by
  let a := t.val.1
  let b := t.val.2.1
  let c := t.val.2.2
  have ht := hF.1 t.val t.property
  obtain ⟨hab,hbc,hac⟩ := ht
  change G a b=false at hab
  change G b c=false at hbc
  change G a c=true at hac
  have hraw : (fun i => rawPath t.val i)⬝ᵥ(matrix G*ᵥ(fun i => rawPath t.val i))=2 := by
    simp only [dotProduct,Matrix.mulVec]
    have hinner (i : I) : (∑ j, matrix G i j*rawPath t.val j)=
        matrix G i a-2*matrix G i b+matrix G i c := by
      simpa [mul_comm,a,b,c] using rawPath_sum t.val (fun j => matrix G i j)
    simp_rw [hinner,rawPath_sum]
    change matrix G a a-2*matrix G a b+matrix G a c -
      2*(matrix G b a-2*matrix G b b+matrix G b c)+
      (matrix G c a-2*matrix G c b+matrix G c c)=2
    simp [matrix,hG.2,hab,hbc,hac,hG.1 b a,hG.1 c a,hG.1 c b] <;> norm_num
  have hs : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  change (∑ i, (rawPath t.val i/Real.sqrt 6)*
      (∑ j, matrix G i j*(rawPath t.val j/Real.sqrt 6)))=1/3
  simp_rw [← mul_div_assoc,← Finset.sum_div,div_mul_div_comm,← Finset.sum_div,← pow_two,hs]
  change ((fun i => rawPath t.val i)⬝ᵥ(matrix G*ᵥ(fun i => rawPath t.val i)))/6=1/3
  rw [hraw]
  norm_num

/-- An entry of a squared-distance list cannot exceed its entire budget. -/
theorem distance_entry_abs_le {xs ys : List ℝ} (hLen : xs.length=ys.length)
    {D : ℝ} (hD : 0≤D) (hd : sqL2 xs ys≤D^2) (i : ℕ) (hi : i<xs.length) :
    |xs[i]!-ys[i]!|≤D := by
  rw [sqL2_indexed xs ys hLen] at hd
  have h := (Finset.single_le_sum (f := fun j => (xs[j]!-ys[j]!)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)).trans hd
  by_contra! hh
  have hp := mul_pos (sub_pos.mpr hh) (show 0 < |xs[i]! - ys[i]!| + D by linarith)
  nlinarith only [hp,h,sq_abs (xs[i]!-ys[i]!)]

private theorem positiveTail_cons (x : ℝ) (xs : List ℝ) :
    positiveTail 1 (x::xs) = (xs.map (fun z => (max 0 z)^2)).sum := by
  unfold positiveTail
  rw [List.length_cons,Finset.sum_range_succ']
  simp only [show ¬ (1:ℕ) ≤ 0 by decide, Nat.not_succ_le_zero,if_false,add_zero,zero_add,List.getElem!_cons_succ,
    Nat.succ_le_succ_iff,Nat.zero_le,if_true]
  rw [← Fin.sum_univ_eq_sum_range]
  exact (map_sum_eq_fin (fun z : ℝ => (max 0 z)^2) xs rfl).symm

/-- Convert the ordered spectrum into the diagonal spectral conditions in
`matrix_packing_budget` without assuming an ordered choice of eigenvectors. -/
theorem spectral_packing_from_distance {r n : ℕ} (hr : 3≤r) (hn : 0<n)
    (G : Adj (Fin (r*n))) (hG : IsSimple G) (xs ys : List ℝ)
    (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced r n) ys)
    (D : ℝ) (hD : 0<D) (hd : sqL2 xs ys≤D^2)
    (hlarge : 3*D<((r:ℝ)-1)*n)
    (F : Finset (Triple (Fin (r*n)))) (hF : P3Packing G F) :
    (F.card:ℝ)≤48*D+9*D^2 := by
  classical
  let N := r*n
  let R : ℝ := ((r:ℝ)-1)*n
  have hN : 0<N := Nat.mul_pos (by omega) hn
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hlarge' : 3 * D < R := hlarge
  have hND : D≤(N:ℝ) := by
    have he : (N:ℝ)=R+(n:ℝ) := by simp [N,R,Nat.cast_mul]; ring
    linarith only [he,hlarge',hD,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hy0 := balanced_spectrum (by omega : 0<r) hn
  have hy' := ordered_roots_unique hy.2.1 hy0.2.1 (hy.2.2.trans hy0.2.2.symm)
  subst ys
  have hlen : xs.length=N := by simpa [N] using hx.1
  have href : (balancedRoots r n).length=N := by simpa [N,Fintype.card_prod] using hy0.1
  have hlen' : xs.length=(balancedRoots r n).length := hlen.trans href.symm
  have htop : |xs[0]!-R|≤D := by
    simpa [R,balancedRoots] using distance_entry_abs_le hlen' hD.le hd 0 (by omega)
  have htoplo : (2:ℝ)*D < xs[0]! := by linarith only [(abs_le.mp htop).1,hlarge']
  have hDtop : D < xs[0]! := by linarith only [htoplo,hD]
  obtain ⟨U,lam,hU,hUt,hA,hperm⟩ := spectrum_diagonal G hG xs hx
  have hhead : xs[0]!∈xs := by rw [getElem!_pos xs 0 (by omega)]; exact List.getElem_mem _
  obtain ⟨a,ha⟩ := List.mem_ofFn.mp (hperm.mem_iff.mpr hhead)
  have hrestList : ∀ i, 1 ≤ i → i < xs.length → xs[i]! ≤ D := by
    intro i hi hlt
    have hh := distance_entry_abs_le hlen' hD.le hd i hlt
    have hb := balancedRoots_index_pos (hlen' ▸ hlt) hi
    linarith only [(abs_le.mp hh).2,hb]
  -- Work with the unique eigenvalue exceeding D; its multiplicity is one.
  have hcount : (xs.filter fun z => decide (D<z)).length=1 := by
    let fcount := (xs.filter fun z : ℝ => decide (D < z)).length
    change fcount = 1
    have hh : 1 ≤ fcount := (filter_gt_index xs hx.2.1 D 0 (by omega)).mpr hDtop
    have hle : fcount ≤ 1 := by
      apply le_of_not_gt
      intro hc
      have hbound : fcount ≤ xs.length := List.length_filter_le _ xs
      have hlen2 : 1 < xs.length := lt_of_lt_of_le hc hbound
      have he := (filter_gt_index xs hx.2.1 D 1 hlen2).mp (Nat.succ_le_of_lt hc)
      exact (not_lt_of_ge (hrestList 1 (by decide) hlen2)) he
    exact le_antisymm hle hh
  have hcount' : (Finset.univ.filter (fun i => D<lam i)).card=1 := by
    have hc := card_tally lam 1 D
    rw [tally_perm 1 D hperm] at hc
    simpa [tally,one_mul,Fintype.card_subtype,sub_pos] using hc.trans (by simpa [tally,one_mul] using hcount)
  have ha' : a∈Finset.univ.filter (fun i => D<lam i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ hDtop⟩
  have hrest : ∀ i, i≠a → lam i≤D := by
    intro i hi
    apply le_of_not_gt
    intro hh
    have hi' : i∈Finset.univ.filter (fun i => D<lam i) := by simp [hh]
    have hpair : ({i,a} : Finset (Fin N)) ⊆ Finset.univ.filter (fun i => D<lam i) := by
      intro j hj; simp at hj; rcases hj with rfl|rfl <;> assumption
    have hc := Finset.card_le_card hpair
    rw [hcount'] at hc
    simp [hi] at hc
  have hE := balanced_distance_energy (by omega : 0<r) hn G hx hy0 hd
  have htail0 : positiveTail 1 xs≤D^2 := by
    have hn' : 0≤positiveTail (r-1) (reverseNeg xs) := by unfold positiveTail; positivity
    unfold exceptionalEnergy at hE
    linarith
  have htail : (∑ i, (if i=a then 0 else max 0 (lam i))^2)≤D^2 := by
    have hsum : (∑ i, (max 0 (lam i))^2)=(xs.map (fun z => (max 0 z)^2)).sum := by
      rw [← Fin.sum_ofFn]
      simpa only [List.map_ofFn] using (hperm.map (fun z : ℝ => (max 0 z)^2)).sum_eq
    have he : (∑ i, (if i=a then 0 else max 0 (lam i))^2)=
        (∑ i, (max 0 (lam i))^2)-(max 0 (lam a))^2 := by
      have hpoint (i : Fin N) : (if i=a then 0 else max 0 (lam i))^2 =
          (max 0 (lam i))^2-(if i=a then (max 0 (lam a))^2 else 0) := by
        by_cases hi : i=a <;> simp [hi]
      simp [hpoint,Finset.sum_sub_distrib]
    rw [he,hsum,ha]
    cases xs with
    | nil => simp at hlen; omega
    | cons x rest => simpa [positiveTail_cons] using htail0
  let f : Fin N → ℝ := fun _ => (Real.sqrt (N:ℝ))⁻¹
  have hfs : (Real.sqrt (N:ℝ))^2=N := Real.sq_sqrt hNR.le
  have hf : f⬝ᵥf=1 := by
    simp [f,dotProduct,← _root_.mul_inv_rev,← pow_two,hfs,nsmul_eq_mul,hNR.ne']
  have hmeanEq : f⬝ᵥ(matrix G*ᵥf)=orderedEdges G/(N:ℝ) := by
    change (∑ i : Fin N, (Real.sqrt (N:ℝ))⁻¹ * (∑ j : Fin N, matrix G i j * (Real.sqrt (N:ℝ))⁻¹)) = (∑ i : Fin N, ∑ j : Fin N, matrix G i j)/(N:ℝ)
    have hpoint (i j : Fin N) : (Real.sqrt (N:ℝ))⁻¹*(matrix G i j*(Real.sqrt (N:ℝ))⁻¹)=matrix G i j/(N:ℝ) := by
      field_simp [(Real.sqrt_pos.2 hNR).ne'] <;> nlinarith only [hfs]
    simp_rw [Finset.mul_sum,hpoint,← Finset.sum_div]
  have hEdge := orderedEdges_lower_of_distance (by omega : 0<r) hn G hG hx hy0 hD.le hd
  have hEdge' : R*(N:ℝ)-2*D*N-D^2≤orderedEdges G := by
    dsimp [R,N]; push_cast; nlinarith only [hEdge]
  have hmean : lam a-f⬝ᵥ(matrix G*ᵥf)≤4*D := by
    rw [hmeanEq,ha]
    exact mean_degree_deficit hD.le hNR hND (by linarith only [(abs_le.mp htop).2]) hEdge'
  have h := matrix_packing_budget (matrix G) U lam (packingMatrix F) f a D hD.le hU hUt hA
    (packingMatrix_orthogonal G hG F hF) hf (packingMatrix_constant F _) (by rw [ha]; exact htoplo.le)
    hrest htail hmean (packingMatrix_rayleigh G hG F hF)
  simpa [Fintype.card_coe] using h

/-- The uniform deletion stage of the joint structural theorem. -/
theorem joint_delete_core (D : ℝ) (hD : 0<D) :
    ∃ E₀ r₀ n₀ : ℕ, ∀ r≥r₀, ∀ n≥n₀,
      ∀ G : Adj (Fin (r*n)), IsSimple G → ∀ xs ys,
        IsSpectrum G xs → IsSpectrum (balanced r n) ys → sqL2 xs ys≤D^2 →
        ∃ E : Finset (Fin (r*n)), E.card≤E₀ ∧
          ∃ s : Setoid {v : Fin (r*n) // v∉E}, ∀ x y, G x.val y.val=false ↔ s.r x y := by
  obtain ⟨K,hK⟩ := exists_nat_gt (48*D+9*D^2)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (3*D)
  refine ⟨3*K,3,max 1 n₀,?_⟩
  intro r hr n hn G hG xs ys hx hy hd
  have hn1 : 0<n := by omega
  have hlarge : 3*D<((r:ℝ)-1)*n := by
    have hnr : (n₀:ℝ)≤n := by exact_mod_cast (show n₀≤n by omega)
    have hrr : (3:ℝ)≤r := by exact_mod_cast hr
    have hh := mul_nonneg (show 0≤(r:ℝ)-2 by linarith) (Nat.cast_nonneg n : (0:ℝ)≤n)
    nlinarith only [hn₀,hnr,hh]
  apply delete_to_multipartite G hG K
  intro F hF
  have h := (spectral_packing_from_distance hr hn1 G hG xs ys hx hy D hD hd hlarge F hF).trans hK.le
  exact_mod_cast h

end
end UnifiedSpectralRigidityLean.V05
