import MultipartiteRigidityLean.PaddedDistance
import MultipartiteRigidityLean.TraceIdentity
import MultipartiteRigidityLean.ZeroSumDistance

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix BigOperators

theorem sum_matrix_eigenvalue_map {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ((orderedMatrixEigenvalues hM).map f).sum = ∑ i, f (hM.eigenvalues i) := by
  classical
  let e := Fintype.equivFin I
  let l : List ℝ := List.ofFn (fun i => hM.eigenvalues (e.symm i))
  have hp : (orderedMatrixEigenvalues hM).Perm l := List.perm_insertionSort _ _
  rw [(hp.map f).sum_eq]
  simp only [l,List.map_ofFn,Function.comp_apply,Fin.sum_ofFn]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem sum_ordered_eigenvalues_eq_trace {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) :
    (orderedMatrixEigenvalues hM).sum = M.trace := by
  obtain ⟨U,_,hUt,h⟩ := real_orthogonal_eigenbasis hM
  have hs := sum_matrix_eigenvalue_map hM id
  simp only [List.map_id,id_eq] at hs
  have ht := congrArg Matrix.trace h
  change M.trace = (U * Matrix.diagonal hM.eigenvalues * Uᵀ).trace at ht
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal hM.eigenvalues),
    ← Matrix.mul_assoc,hUt,Matrix.one_mul,Matrix.trace_diagonal] at ht
  exact hs.trans ht.symm

theorem sum_ordered_sq_eq_frobenius {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) :
    ((orderedMatrixEigenvalues hM).map (fun x => x^2)).sum = frobeniusSq M := by
  have hT := (real_isHermitian_iff_transpose _).1 hM
  have hentry (i j : I) : M j i = M i j := congrFun (congrFun hT i) j
  have htrace : (M*M).trace = frobeniusSq M := by
    simp [Matrix.trace,Matrix.mul_apply,frobeniusSq,pow_two,hentry]
  obtain ⟨U,_,hUt,h⟩ := real_orthogonal_eigenbasis hM
  let D := Matrix.diagonal hM.eigenvalues
  have hprod : M*M = U*(D*D)*Uᵀ := by
    calc
      M*M = U*D*(Uᵀ*U)*D*Uᵀ := by rw [h]; change (U*D*Uᵀ)*(U*D*Uᵀ) = _; noncomm_ring
      _ = _ := by rw [hUt,Matrix.mul_one,Matrix.mul_assoc U D D]
  rw [← htrace,hprod,Matrix.trace_mul_comm (U*(D*D)),← Matrix.mul_assoc,hUt,Matrix.one_mul,
    sum_matrix_eigenvalue_map]
  simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,pow_two]

theorem centered_removed_zero_sum {r : ℕ} (hr : 0 < r) (T : Template r)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ((negativeCorrections T).map f).sum =
      ((orderedMatrixEigenvalues (centeredBlock_hermitian T)).map f).sum := by
  classical
  obtain ⟨hNV,hWN⟩ := centeredBlock_annihilates_constant hr T
  have hmem := rankOneSwap_zero_mem _ _ (centeredBlock_hermitian T)
    (averageRow_constantColumn hr) hNV hWN
  have hh := ((List.perm_cons_erase hmem).map f).sum_eq
  simpa [negativeCorrections,hf] using hh.symm

noncomputable def nuclearSum {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) : ℝ :=
  ((orderedMatrixEigenvalues hM).map (fun x => |x|)).sum

noncomputable def limitL1 {r : ℕ} (T : Template r) : ℝ :=
  |topShift T| + nuclearSum (centeredBlock_hermitian T) +
    nuclearSum ((real_isHermitian_iff_transpose _).2 (smallBlock_transpose T))

theorem correctionList_abs_sum {r : ℕ} (hr : 0 < r) (T : Template r) :
    ((correctionList T).map (fun x => |x|)).sum = limitL1 T := by
  have hn := centered_removed_zero_sum hr T (fun x : ℝ => |x|) abs_zero
  simp only [correctionList,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    hn,limitL1,smallCorrections,nuclearSum]
  ring

theorem correctionList_sq_sum {r : ℕ} (hr : 0 < r) (T : Template r) :
    ((correctionList T).map (fun x => x^2)).sum = limitSqL2 T := by
  have hn := centered_removed_zero_sum hr T (fun x : ℝ => x^2) (by norm_num)
  simp only [correctionList,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    hn,limitSqL2,smallCorrections,sum_ordered_sq_eq_frobenius]
  ring

theorem correctionList_sum_zero {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    (correctionList T).sum = 0 := by
  have hr' : 0 < r := by omega
  have h := centered_removed_zero_sum hr' T id rfl
  simp only [List.map_id] at h
  rw [correctionList,List.sum_cons,List.sum_append,h,smallCorrections,
    sum_ordered_eigenvalues_eq_trace,sum_ordered_eigenvalues_eq_trace]
  have hh := correction_trace_zero hr T
  linarith only [hh]

theorem template_l1_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    Tendsto (fun n => l1 (templateRoots T n) (balancedRoots r n)) atTop (𝓝 (limitL1 T)) := by
  have hr' : 0 < r := by omega
  simpa only [correctionList_abs_sum hr' T] using
    template_spectralCost_limit hr T (fun x => |x|) continuous_abs abs_zero

theorem template_sqL2_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    Tendsto (fun n => sqL2 (templateRoots T n) (balancedRoots r n)) atTop (𝓝 (limitSqL2 T)) := by
  have hr' : 0 < r := by omega
  simpa only [correctionList_sq_sum hr' T] using
    template_spectralCost_limit hr T (fun x => x^2) (continuous_id.pow 2) (by simp)

theorem templateRoots_eventually_spectrum {r : ℕ} (T : Template r) :
    ∀ᶠ n in atTop, IsSpectrum (graph T n) (templateRoots T n) := by
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  obtain ⟨n₁,hn₁⟩ := exactQuotient_eventually_charpoly T
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop n₁] with n hn hm
  have hpos := hn₀ n hn
  have hnonneg (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have h := hpos i
    unfold partSize at h
    omega
  have hv := card_vertices T hnonneg
  have hq := exactQuotient_charpoly T hpos
  have hsize : r+T.exc ≤ r*n := by
    have h : (∑ _i : Fin r, 1) ≤ ∑ i, partSize T n i :=
      Finset.sum_le_sum (fun i _ => hpos i)
    have hs : r ≤ ∑ i, partSize T n i := by simpa using h
    simp only [Vertices,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hv
    omega
  have hp : (templateRoots T n).Perm ((quotientRoots T n) ++ List.replicate (r*n-r-T.exc) 0) :=
    List.perm_insertionSort _ _
  refine ⟨?_,List.sorted_insertionSort _ _,?_⟩
  · rw [hp.length_eq,List.length_append,List.length_replicate,quotientRoots_length,hv]
    omega
  · have he : rootProduct (templateRoots T n) =
        rootProduct ((quotientRoots T n) ++ List.replicate (r*n-r-T.exc) 0) := (hp.map _).prod_eq
    rw [he,rootProduct_append,rootProduct_replicate_zero,hn₁ n hm,mul_comm]
    exact congrArg (fun x => (Polynomial.X : Polynomial ℝ)^(r*n-r-T.exc)*x)
      (orderedMatrixEigenvalues_charpoly (exactQuotient_hermitian T n))

end MultipartiteRigidityLean
