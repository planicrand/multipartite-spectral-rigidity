import UnifiedSpectralRigidityLean.V05.JointQuantitativeModel

/-! Ordered-cluster matching for the actual graph, after the three Weyl
comparisons. The dimension and all model correction entries are bounded
independently of r,n. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial Filter
open scoped BigOperators Matrix Topology
noncomputable section

private theorem list_mem_sq_le_sum (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) :
    x^2≤(xs.map (fun y => y^2)).sum := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    have hn : 0≤(as.map (fun y => y^2)).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
      exact sq_nonneg b
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · subst a; linarith
    · linarith only [ih h,sq_nonneg a]

/-- An elementary dimension-times-entry bound for every root, allowing
zero-dimensional active or exceptional blocks. -/
theorem eigenlist_mem_bound {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (b : ℝ) (hb : 0≤b) (h : EntryBound A b)
    (x : ℝ) (hx : x ∈ orderedMatrixEigenvalues hA) : |x|≤(Fintype.card I:ℝ)*b := by
  have hsq := list_mem_sq_le_sum _ x hx
  rw [sum_ordered_sq_eq_frobenius hA] at hsq
  have hf : frobeniusSq A≤((Fintype.card I:ℝ)*b)^2 := by
    unfold frobeniusSq
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, b^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hnon : 0≤(Fintype.card I:ℝ)*b := by positivity
  by_contra! hbad
  have hh := mul_pos (sub_pos.mpr hbad) (show 0 < |x|+(Fintype.card I:ℝ)*b by linarith)
  nlinarith only [hh,sq_abs x,hsq.trans hf]

theorem joint_model_dim {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    Fintype.card (AlignedIndex T)≤C*C+2*C+1 := by
  rw [← Fintype.card_congr (alignedEquiv T)]
  exact compressedQ_dim T hb

theorem active_dim_le {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    Fintype.card (Active T)≤C*C+2*C+1 := by
  have h := activeParts_card_le T hb
  simp only [Active,Fintype.card_coe]
  omega

theorem modelOffset_sum_bound {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    (∑ i : Active T, |(T.offset i.val:ℝ)|)≤(C:ℝ)*((C*C+2*C+1:ℕ):ℝ) := by
  calc
    _ ≤ ∑ _i : Active T, (C:ℝ) := Finset.sum_le_sum (fun i _ => offset_abs_bound T hb i.val)
    _ = (Fintype.card (Active T):ℝ)*(C:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (C:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast active_dim_le T hb) (Nat.cast_nonneg C)

/-- One bound for the scalar correction and the roots of both integer
blocks. It is deliberately not optimized. -/
def jointModelBound (C : ℕ) : ℝ :=
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  B*((C:ℝ)+B+2)

theorem jointModelBound_nonneg (C : ℕ) : 0≤jointModelBound C := by dsimp [jointModelBound]; positivity

theorem jointModel_components_bound {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    |(sparseCount T:ℝ)|≤jointModelBound C ∧
    (∀ x ∈ jointMid T, |x|≤jointModelBound C) ∧
    ∀ x ∈ jointNeg T, |x|≤jointModelBound C := by
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  have hB : 1≤B := by dsimp [B]; exact_mod_cast (show 1 ≤ C*C+2*C+1 by omega)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hm : (Fintype.card (Active T):ℝ)≤B := by dsimp [B]; exact_mod_cast active_dim_le T hb
  have hh : (T.exc:ℝ)≤B := by
    dsimp [B]; exact_mod_cast (show T.exc≤C*C+2*C+1 by have h := hb.1; omega)
  have hO : EntryBound (activeOffset T) (C:ℝ) := by
    intro i j; by_cases h : i=j
    · subst j; simpa [activeOffset,Matrix.diagonal_apply] using offset_abs_bound T hb i.val
    · simp [activeOffset,Matrix.diagonal_apply,h]
  have hV := activeSigned_entryBound T
  have hF := denseRow_entryBound T
  have hT : EntryBound (activeRealT T) ((C:ℝ)+B+2) := by
    rw [activeRealT_eq]
    have hVV : EntryBound (activeSigned T*(activeSigned T)ᵀ) (T.exc:ℝ) := by
      simpa using EntryBound.mul (by norm_num : (0:ℝ)≤1) hV.transpose hV
    exact (hO.add hVV).mono (by linarith)
  have hS : EntryBound (realJointS T) ((C:ℝ)+B+2) := by
    rw [realJointS_eq]
    have hFF : EntryBound ((denseRow T)ᵀ*denseRow T) 1 := by
      simpa using EntryBound.mul (by norm_num : (0:ℝ)≤1) hF hF.transpose
    have hVV : EntryBound ((activeSigned T)ᵀ*activeSigned T) (Fintype.card (Active T):ℝ) := by
      simpa using EntryBound.mul (by norm_num : (0:ℝ)≤1) hV hV.transpose
    exact ((exception_entryBound T).sub hFF |>.add hVV).mono (by linarith [(show (0 : ℝ) ≤ C by positivity)])
  have hs : sparseCount T≤(T.exc:ℤ) := by
    unfold sparseCount
    calc
      _ ≤ ∑ _x : Fin T.exc, (1:ℤ) := Finset.sum_le_sum (fun x _ => by cases hx : dense T x <;> simp [flag,hx])
      _ = _ := by simp
  have hsr : (sparseCount T:ℝ)≤T.exc := by exact_mod_cast hs
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (sparseCount_nonneg_real T)]
    apply hsr.trans (hh.trans _)
    change B≤B*((C:ℝ)+B+2)
    nlinarith only [mul_nonneg (show 0≤B by linarith) (show 0≤(C:ℝ)+B+1 by positivity)]
  · intro x hx
    have he := eigenlist_mem_bound (realJointS_hermitian T) _ (by positivity : 0≤(C:ℝ)+B+2) hS x hx
    exact he.trans (mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hh) (by positivity))
  · intro x hx
    have he := eigenlist_mem_bound (activeNegT_hermitian T) _ (by positivity : 0≤(C:ℝ)+B+2) hT.neg x hx
    exact he.trans (mul_le_mul_of_nonneg_right hm (by positivity))

/-- Exact characteristic polynomial of the ideal block model, including the
shift by -n. No simplicity of its eigenvalues is required. -/
theorem jointModel_rootProduct {r : ℕ} (T : Template r) (n : ℕ) :
    rootProduct (jointModelList T n)=(jointIdealQ T n).charpoly := by
  let a := (((r:ℝ)-1)*(n:ℝ))-(sparseCount T:ℝ)
  let m := jointMid T
  let d := jointNeg T
  change rootProduct (a::(m++d.map (fun z => z-(n:ℝ))))=_
  have hcons : rootProduct (a::(m++d.map (fun z => z-(n:ℝ)))) =
      (X-C a)*rootProduct m*rootProduct (d.map (fun z => z-(n:ℝ))) := by
    rw [show a::(m++d.map (fun z => z-(n:ℝ)))=[a]++(m++d.map (fun z => z-(n:ℝ))) by rfl,
      rootProduct_append,rootProduct_append]
    simp [rootProduct]; ring
  rw [hcons]
  have hm : rootProduct m=(realJointS T).charpoly := orderedMatrixEigenvalues_charpoly _
  have hd : rootProduct (d.map (fun z => z-(n:ℝ)))=
      ((-(n:ℝ)) • (1:Matrix (Active T) (Active T) ℝ)-activeRealT T).charpoly := by
    have h := rootProduct_shift_matrix (activeNegT_hermitian T) (-(n:ℝ))
    change rootProduct (d.map (fun z => z+(-(n:ℝ)))) = _ at h
    rw [show (-(n:ℝ)) • (1:Matrix (Active T) (Active T) ℝ)-activeRealT T =
      -activeRealT T+ (-(n:ℝ)) • (1:Matrix (Active T) (Active T) ℝ) by abel]
    simpa [sub_eq_add_neg] using h
  rw [hm,hd]
  unfold jointIdealQ diagonalBlocks
  rw [Matrix.charpoly_fromBlocks_zero₂₁,Matrix.charpoly_fromBlocks_zero₂₁,charpoly_fin_one_smul]
  change _ = (X-C a)*_
  ring

def jointCorrections {r : ℕ} (T : Template r) : List ℝ :=
  (-(sparseCount T:ℝ))::(jointMid T++jointNeg T)

theorem jointCorrections_length {r : ℕ} (T : Template r) (n : ℕ) :
    (jointCorrections T).length=(jointReference r n T.exc (activeParts T).card).length := by
  simp [jointCorrections,jointReference,jointMid_length,jointNeg_length]

theorem jointModel_zip {r : ℕ} (T : Template r) (n : ℕ) :
    jointModelList T n=List.zipWith (·+·) (jointReference r n T.exc (activeParts T).card) (jointCorrections T) := by
  have hz (a : List ℝ) (b : ℝ) : List.zipWith (·+·) (List.replicate a.length b) a = a.map (fun x => x+b) := by
    induction a with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ,ih,add_comm]
  unfold jointModelList jointReference jointCorrections
  rw [List.zipWith_cons_cons,List.zipWith_append (by simp [jointMid_length])]
  rw [← jointMid_length T,← jointNeg_length T,hz,hz]
  simp [sub_eq_add_neg]

theorem jointModel_reference_bound {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) (n i : ℕ)
    (hi : i<(jointReference r n T.exc (activeParts T).card).length) :
    |(jointModelList T n)[i]!-(jointReference r n T.exc (activeParts T).card)[i]!|≤jointModelBound C := by
  have hlen : i<(jointCorrections T).length := by rw [jointCorrections_length T n]; exact hi
  rw [jointModel_zip,zipWith_getElem! _ _ _ _ hi hlen,add_sub_cancel_left]
  have hm : (jointCorrections T)[i]! ∈ jointCorrections T := by
    rw [getElem!_pos (jointCorrections T) i hlen]; exact List.getElem_mem hlen
  obtain ⟨hs,hmid,hneg⟩ := jointModel_components_bound T hb
  simp only [jointCorrections,List.mem_cons,List.mem_append] at hm
  rcases hm with h|(h|h)
  · rw [jointCorrections,h,abs_neg]; exact hs
  · exact hmid _ h
  · exact hneg _ h

/-- The model's three clusters are separated for n>2M and r≥2. -/
theorem jointModel_sorted {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hr : 2≤r) (hn : 2*jointModelBound C<(n:ℝ)) : (jointModelList T n).Pairwise (·≥·) := by
  let M := jointModelBound C
  obtain ⟨hs,hmid,hneg⟩ := jointModel_components_bound T hb
  have hM : 0≤M := jointModelBound_nonneg C
  have hrR : (2:ℝ)≤r := by exact_mod_cast hr
  have hnR : (0:ℝ)<n := by linarith
  have ht : (n:ℝ)≤((r:ℝ)-1)*(n:ℝ) := by nlinarith only [mul_nonneg (show 0≤(r:ℝ)-2 by linarith) hnR.le]
  have hm (x : ℝ) (hx : x∈jointMid T) : -M≤x ∧ x≤M := abs_le.mp (hmid x hx)
  have hd (x : ℝ) (hx : x∈(jointNeg T).map (fun z => z-(n:ℝ))) : x≤M-(n:ℝ) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    linarith only [(abs_le.mp (hneg z hz)).2]
  have hms : (jointMid T).Pairwise (·≥·) := orderedMatrixEigenvalues_sorted _
  have hds : ((jointNeg T).map (fun z => z-(n:ℝ))).Pairwise (·≥·) := by
    apply List.pairwise_map.mpr
    apply (orderedMatrixEigenvalues_sorted (activeNegT_hermitian T)).imp
    intro x y h; linarith
  change ((((r:ℝ)-1)*(n:ℝ)-(sparseCount T:ℝ))::(jointMid T++(jointNeg T).map (fun z => z-(n:ℝ)))).Pairwise (·≥·)
  apply List.pairwise_cons.mpr
  refine ⟨?_,List.pairwise_append.mpr ⟨hms,hds,?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · linarith only [(hm x hx).2,(abs_le.mp hs).2,ht,hn]
    · linarith only [hd x hx,(abs_le.mp hs).2,ht,hn,hM]
  · intro x hx y hy
    linarith only [(hm x hx).1,hd y hy,hn]

theorem jointModel_ordered_eq {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hr : 2≤r) (hn : 2*jointModelBound C<(n:ℝ)) :
    orderedMatrixEigenvalues (jointIdealQ_hermitian T n)=jointModelList T n := by
  apply ordered_roots_unique (orderedMatrixEigenvalues_sorted _) (jointModel_sorted T hb hr hn)
  rw [orderedMatrixEigenvalues_charpoly,jointModel_rootProduct]

theorem jointReference_mid (r n h m j : ℕ) (hj : j<h) :
    (jointReference r n h m)[j+1]! = 0 := by
  unfold jointReference
  have hjl : j < (List.replicate h (0:ℝ)).length := by simpa using hj
  have hl : j < (List.replicate h (0:ℝ) ++ List.replicate m (-(n:ℝ))).length := by simp <;> omega
  rw [List.getElem!_cons_succ,getElem!_pos (List.replicate h (0:ℝ) ++ List.replicate m (-(n:ℝ))) j hl,List.getElem_append_left hjl]
  simp

theorem jointReference_neg (r n h m j : ℕ) (hj : j < m) :
    (jointReference r n h m)[h+j+1]! = -(n:ℝ) := by
  unfold jointReference
  have hjl : (List.replicate h (0:ℝ)).length ≤ h+j := by simp
  have hl : h+j < (List.replicate h (0:ℝ) ++ List.replicate m (-(n:ℝ))).length := by simp <;> omega
  rw [List.getElem!_cons_succ,getElem!_pos (List.replicate h (0:ℝ) ++ List.replicate m (-(n:ℝ))) (h+j) hl,List.getElem_append_right hjl]
  simp

/-- From an ordered eigenvalue estimate to the exact three clusters of
`JointMatched`. The proof does not change the matching inside a cluster. -/
theorem jointMatched_of_ordered_close {r n : ℕ} (T : Template r) (hr : 2≤r)
    (hi : ∃ a : Fin r, a ∉ activeParts T) (e M : ℝ) (he : 0≤e) (hM : 0≤M)
    (hn : 2*(M+e)<(n:ℝ))
    (hclose : ∀ i < (jointReference r n T.exc (activeParts T).card).length,
      |(orderedMatrixEigenvalues (compressedQ_hermitian T n hi))[i]!-(jointModelList T n)[i]!|≤e ∧
      |(jointModelList T n)[i]!-(jointReference r n T.exc (activeParts T).card)[i]!|≤M) :
    Nonempty (JointMatched T n hi e M) := by
  let q := orderedMatrixEigenvalues (compressedQ_hermitian T n hi)
  let ref := jointReference r n T.exc (activeParts T).card
  have hlen : q.length=1+T.exc+(activeParts T).card := by
    simp [q,orderedMatrixEigenvalues_length,JointIndex,Fintype.card_sum,Fintype.card_coe]; omega
  have href : ref.length=1+T.exc+(activeParts T).card := by simp [ref,jointReference] <;> omega
  have hnear (i : ℕ) (hi' : i<ref.length) : |q[i]!-ref[i]!|≤M+e := by
    have h := hclose i hi'
    rw [show q[i]!-ref[i]! = (q[i]!-(jointModelList T n)[i]!)+((jointModelList T n)[i]!-ref[i]!) by ring]
    exact (abs_add_le _ _).trans (by linarith only [h.1,h.2])
  have hsort : q.Pairwise (·≥·) := orderedMatrixEigenvalues_sorted _
  have hroot : rootProduct q=(compressedQ T n hi).charpoly := orderedMatrixEigenvalues_charpoly _
  cases hq : q with
  | nil => rw [hq] at hlen; simp at hlen; omega
  | cons a rest =>
    let m := rest.take T.exc
    let d := rest.drop T.exc
    have hmd : m++d=rest := List.take_append_drop _ _
    have hq' : q=a::(m++d) := by rw [hmd,hq]
    have hrest : rest.length=T.exc+(activeParts T).card := by rw [hq] at hlen; simp at hlen; omega
    have hm : m.length=T.exc := by simp [m,List.length_take,hrest] <;> omega
    have hd : d.length=(activeParts T).card := by simp [d,List.length_drop,hrest]
    have h0 := hnear 0 (by rw [href]; omega)
    have h0' : |a-(((r:ℝ)-1)*(n:ℝ))|≤M+e := by
      simpa [hq,ref,jointReference] using h0
    have hrR : (2:ℝ)≤r := by exact_mod_cast hr
    have hnR : 0<(n:ℝ) := by linarith
    have htop : (n:ℝ)≤((r:ℝ)-1)*(n:ℝ) := by nlinarith only [mul_nonneg (show 0≤(r:ℝ)-2 by linarith) hnR.le]
    refine ⟨⟨a,m,d,hm,hd,by linarith only [(abs_le.mp h0').1,htop,hn,hM,he],?_,?_,?_,?_,?_⟩⟩
    · rw [hq'] at hsort
      exact (List.pairwise_cons.mp hsort).1
    · intro x hx
      obtain ⟨j,hj,hxj⟩ := List.getElem_of_mem hx
      have hj' : j<T.exc := by rwa [hm] at hj
      have heq : q[j+1]! = x := by
        have hl : j < (m++d).length := by rw [List.length_append]; omega
        rw [hq',List.getElem!_cons_succ,getElem!_pos (m++d) j hl,List.getElem_append_left hj]
        exact hxj
      have hh := hnear (j+1) (by rw [href]; omega)
      rw [heq,show ref[j+1]! = 0 from jointReference_mid r n T.exc (activeParts T).card j hj',sub_zero] at hh
      linarith only [(abs_le.mp hh).1,hn]
    · intro x hx
      obtain ⟨j,hj,hxj⟩ := List.getElem_of_mem hx
      have hj' : j<(activeParts T).card := by rwa [hd] at hj
      have heq : q[T.exc+j+1]! = x := by
        have hl : T.exc+j < (m++d).length := by rw [List.length_append]; omega
        have hml : m.length ≤ T.exc+j := by omega
        rw [hq',List.getElem!_cons_succ,getElem!_pos (m++d) (T.exc+j) hl,List.getElem_append_right hml]
        simpa [hm] using hxj
      have hh := hnear (T.exc+j+1) (by rw [href]; omega)
      rw [heq,show ref[T.exc+j+1]! = -(n:ℝ) from jointReference_neg r n T.exc (activeParts T).card j hj'] at hh
      linarith only [(abs_le.mp hh).2,hn]
    · rw [← hq']; exact hroot
    · intro i hi'
      rw [← hq']
      exact hclose i hi'

end
end UnifiedSpectralRigidityLean.V05
