import MultipartiteRigidityLean.GroupedSpectrum
import MultipartiteRigidityLean.ReducedGraphs

namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped Matrix BigOperators

noncomputable def threeQuotient (r n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, Real.sqrt ((n-1)*(r-1)*n), Real.sqrt (n-1);
     Real.sqrt ((n-1)*(r-1)*n), (r-2)*n, 0;
     Real.sqrt (n-1), 0, 0]

noncomputable def spareCubic (r n : ℝ) : Polynomial ℝ :=
  X^3 - C ((r-2)*n)*X^2 - C ((n-1)*((r-1)*n+1))*X + C ((r-2)*n*(n-1))

theorem threeQuotient_charpoly {r n : ℝ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (threeQuotient r n).charpoly = spareCubic r n := by
  have hc1 : 0 ≤ (n-1)*(r-1)*n :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr)) (by linarith)
  have hc2 : 0 ≤ n-1 := sub_nonneg.mpr hn
  have hsq1 : C (Real.sqrt ((n-1)*(r-1)*n))^2 = C ((n-1)*(r-1)*n) := by
    rw [← map_pow,Real.sq_sqrt hc1]
  have hsq2 : C (Real.sqrt (n-1))^2 = C (n-1) := by
    rw [← map_pow,Real.sq_sqrt hc2]
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply,Matrix.one_apply,threeQuotient]
  calc
    _ = X^3 - C ((r-2)*n)*X^2 -
        (C (Real.sqrt ((n-1)*(r-1)*n))^2 + C (Real.sqrt (n-1))^2)*X +
          C ((r-2)*n)*C (Real.sqrt (n-1))^2 := by simp only [map_mul,map_sub]; ring
    _ = _ := by rw [hsq1,hsq2]; simp only [spareCubic,map_mul,map_sub,map_add,map_one]; ring

theorem threeQuotient_hermitian (r n : ℝ) : (threeQuotient r n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  ext a b; fin_cases a <;> fin_cases b <;> rfl

def spareGrouping {r : ℕ} (i : Fin r) : Classes (spare r i) → Fin 3
  | .inl a => if a=i then 0 else 1
  | .inr _ => 2

noncomputable def spareGroupingWeight {r : ℕ} (i : Fin r) : Classes (spare r i) → ℝ
  | .inl a => if a=i then 1 else (Real.sqrt ((r:ℝ)-1))⁻¹
  | .inr _ => 1

theorem spareGrouping_normalized {r : ℕ} (hr : 2 ≤ r) (i : Fin r) (j : Fin 3) :
    (∑ a, if spareGrouping i a = j then (spareGroupingWeight i a)^2 else 0) = 1 := by
  classical
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0:ℝ) < (r:ℝ)-1 := by linarith
  have he : ((Real.sqrt ((r:ℝ)-1))⁻¹)^2 = ((r:ℝ)-1)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hpos.le]
  fin_cases j
  · simp [Fintype.sum_sum_type,spareGrouping,spareGroupingWeight,apply_ite,
      Finset.sum_ite_eq']
  · change (∑ a, if spareGrouping i a = (1:Fin 3) then (spareGroupingWeight i a)^2 else 0) = 1
    simp only [Fintype.sum_sum_type,spareGrouping,spareGroupingWeight]
    have hinner (a : Fin r) : (if (if a=i then (0:Fin 3) else 1) = 1 then
        (if a=i then (1:ℝ) else (Real.sqrt ((r:ℝ)-1))⁻¹)^2 else 0) =
        if a=i then 0 else ((r:ℝ)-1)⁻¹ := by
      by_cases ha : a=i <;> simp [ha,he]
    simp only [hinner]
    have hsum : (∑ a : Fin r, if a=i then (0:ℝ) else ((r:ℝ)-1)⁻¹) =
        (∑ _ : Fin r, ((r:ℝ)-1)⁻¹) - ((r:ℝ)-1)⁻¹ := by
      have hx (a : Fin r) : (if a=i then (0:ℝ) else ((r:ℝ)-1)⁻¹) =
          ((r:ℝ)-1)⁻¹ - (if a=i then ((r:ℝ)-1)⁻¹ else 0) := by split <;> simp
      simp only [hx,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [hsum]
    norm_num [spare,nsmul_eq_mul,(show (2:Fin 3) ≠ 1 by decide)]
    field_simp <;> ring
  · have hinner (a : Fin r) : ((if a=i then (0:Fin 3) else 1) ≠ 2) := by
      split <;> decide
    simp [Fintype.sum_sum_type,spareGrouping,spareGroupingWeight,hinner,spare]

theorem spare_partSize {r n : ℕ} (i a : Fin r) (hn : 0 < n) :
    partSize (spare r i) n a = if a=i then n-1 else n := by
  unfold partSize
  simp only [spare]
  split <;> omega

theorem spare_grouped_entries {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (i : Fin r) (a b : Classes (spare r i)) :
    (exactQuotient (spare r i) n + (n:ℝ) • (1 : Matrix (Classes (spare r i)) (Classes (spare r i)) ℝ)) a b =
      spareGroupingWeight i a *
        (threeQuotient r n + (n:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ))
          (spareGrouping i a) (spareGrouping i b) * spareGroupingWeight i b := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hm : 0 < (r:ℝ)-1 := by linarith
  have hs : Real.sqrt ((r:ℝ)-1) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  have hn1 : 1 ≤ n := hn
  have hcast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn1,Nat.cast_one]
  have hsq : Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) = n := Real.mul_self_sqrt (by positivity)
  have hs' : Real.sqrt ((r:ℝ)-1)*Real.sqrt ((r:ℝ)-1) = (r:ℝ)-1 := Real.mul_self_sqrt hm.le
  have hroot : Real.sqrt (((n:ℝ)-1)*((r:ℝ)-1)*(n:ℝ)) =
      Real.sqrt ((n:ℝ)-1)*Real.sqrt ((r:ℝ)-1)*Real.sqrt (n:ℝ) := by
    have hnR : (0:ℝ) ≤ (n:ℝ)-1 := by exact_mod_cast (show 0 ≤ (n:ℤ)-1 by omega)
    rw [Real.sqrt_mul (mul_nonneg hnR hm.le),Real.sqrt_mul hnR]
  have hinc (a : Fin r) (b : Fin (spare r i).exc) :
      (spare r i).incidence a b = decide (a=i) := rfl
  simp only [exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      by_cases ha : a=i <;> by_cases hb : b=i
      · subst a; subst b
        simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,
          threeQuotient,Matrix.one_apply]
      · have hab : a≠b := by omega
        simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,spare_partSize _ _ hn,
          threeQuotient,Matrix.one_apply,ha,hb,hab,Ne.symm hb,hcast,hroot]
        field_simp <;> ring
      · have hab : a≠b := by omega
        simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,spare_partSize _ _ hn,
          threeQuotient,Matrix.one_apply,ha,hb,hab,hcast,hroot]
        field_simp <;> ring
      · by_cases hab : a=b <;>
          simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,spare_partSize _ _ hn,
            threeQuotient,Matrix.one_apply,ha,hb,hab,hcast,hsq] <;>
          field_simp <;> nlinarith only [hs']
    | inr b =>
      by_cases ha : a=i <;>
        simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,spare_partSize _ _ hn,
          threeQuotient,Matrix.one_apply,ha,hinc,hcast]
  | inr a =>
    cases b with
    | inl b =>
      by_cases hb : b=i <;>
        simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,spare_partSize _ _ hn,
          threeQuotient,Matrix.one_apply,hb,hinc,hcast]
    | inr b =>
      have hab : a=b := @Subsingleton.elim (Fin 1) _ a b
      simp [multiplicityRoot,mult,quotientAdj,matrix,spareGrouping,spareGroupingWeight,
        threeQuotient,Matrix.one_apply,spare,hab]

theorem spare_exactQuotient_charpoly {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (i : Fin r) :
    (exactQuotient (spare r i) n).charpoly = (X - C (-(n:ℝ)))^(r-2) * spareCubic r n := by
  let T := spare r i
  have hc : Fintype.card (Classes T) = r+1 := by simp [T,spare,Fintype.card_sum]
  have hk : Fintype.card (Fin 3) ≤ Fintype.card (Classes T) := by simp [hc]; omega
  have h := groupedSpectrum_charpoly (spareGrouping i) (spareGroupingWeight i)
    (threeQuotient r n + (n:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (spareGrouping_normalized hr i) hk
  have he : exactQuotient T n + (n:ℝ) • (1 : Matrix (Classes T) (Classes T) ℝ) =
    Matrix.of (fun a b => spareGroupingWeight i a *
      (threeQuotient r n + (n:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ)) (spareGrouping i a) (spareGrouping i b) *
      spareGroupingWeight i b) := Matrix.ext (spare_grouped_entries hr hn i)
  rw [← he,hc,Fintype.card_fin,show r+1-3=r-2 by omega] at h
  have h' := groupedSpectrum_unshift (exactQuotient_hermitian T n) (threeQuotient_hermitian r n)
    (n:ℝ) (r-2) h
  rw [threeQuotient_charpoly (by exact_mod_cast (show 1 ≤ r by omega))
    (by exact_mod_cast hn)] at h'
  exact h'

/-- The complete adjacency characteristic polynomial, including both the
fixed negative eigenvalues and the zero eigenvalues of the blow-up. -/
theorem spare_graph_cubic_charpoly {r n : ℕ} (hr : 3 ≤ r) (hn : 2 ≤ n) (i : Fin r) :
    (matrix (graph (spare r i) n)).charpoly =
      X^(r*n-r-1) * ((X - C (-(n:ℝ)))^(r-2) * spareCubic r n) := by
  let T := spare r i
  have hpos (a : Fin r) : 0 < partSize T n a := by
    change 0 < partSize (spare r i) n a
    rw [spare_partSize i a (by omega : 0 < n)]
    split <;> omega
  have hnon (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    have h := hpos a
    unfold partSize at h
    omega
  have h := exactQuotient_charpoly T hpos
  rw [card_vertices T hnon] at h
  have hcard : Fintype.card (Classes T) = r+1 := by simp [T,spare,Fintype.card_sum]
  rw [hcard, ← Nat.sub_sub] at h
  rw [h,spare_exactQuotient_charpoly (by omega : 2 ≤ r) (by omega : 0 < n) i]

end MultipartiteRigidityLean
