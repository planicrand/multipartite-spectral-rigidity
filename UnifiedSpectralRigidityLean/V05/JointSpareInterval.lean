import UnifiedSpectralRigidityLean.V05.JointRootCosts
import UnifiedSpectralRigidityLean.V05.JointCandidateMatrices

/-! H's complete graph-level root/cost bridge. The other five families need
analogous graph-to-small-polynomial identifications. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section

theorem candidatePolynomial_eval_H (r n z : ℝ) :
    (candidatePolynomial_H r n).eval z = candidatePoly_H r n z := by
  simp [candidatePolynomial_H,candidatePoly_H] <;> ring

theorem candidatePolynomial_eval_A (r n z : ℝ) :
    (candidatePolynomial_A r n).eval z = candidatePoly_A r n z := by
  simp [candidatePolynomial_A,candidatePoly_A] <;> ring

theorem candidatePolynomial_eval_B (r n z : ℝ) :
    (candidatePolynomial_B r n).eval z = candidatePoly_B r n z := by
  simp [candidatePolynomial_B,candidatePoly_B] <;> ring

theorem candidatePolynomial_eval_Plus (r n z : ℝ) :
    (candidatePolynomial_Plus r n).eval z = candidatePoly_Plus r n z := by
  simp [candidatePolynomial_Plus,candidatePoly_Plus] <;> ring

theorem candidatePolynomial_eval_I (r n z : ℝ) :
    (candidatePolynomial_I r n).eval z = candidatePoly_I r n z := by
  simp [candidatePolynomial_I,candidatePoly_I] <;> ring

theorem candidatePolynomial_eval_Z (r n z : ℝ) :
    (candidatePolynomial_Z r n).eval z = candidatePoly_Z r n z := by
  simp [candidatePolynomial_Z,candidatePoly_Z] <;> ring

theorem candidatePolynomial_eval_U (r n z : ℝ) :
    (candidatePolynomial_U r n).eval z = candidatePoly_U r n z := by
  simp [candidatePolynomial_U,candidatePoly_U] <;> ring

/-- Exact spectrum for positive template sizes, without an eventual cutoff. -/
theorem templateRoots_spectrum_of_positive {r n : ℕ} (T : Template r)
    (hpos : ∀ i, 0 < partSize T n i) : IsSpectrum (graph T n) (templateRoots T n) := by
  have hnon (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have hh := hpos i
    unfold partSize at hh
    omega
  have hv := card_vertices T hnon
  have hq := exactQuotient_charpoly T hpos
  have hsize : r+T.exc ≤ r*n := by
    have h : (∑ _i : Fin r, 1) ≤ ∑ i, partSize T n i := Finset.sum_le_sum (fun i _ => hpos i)
    have hs : r ≤ ∑ i, partSize T n i := by simpa using h
    simp only [Vertices,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hv
    omega
  have hp : (templateRoots T n).Perm (quotientRoots T n ++ List.replicate (r*n-r-T.exc) 0) :=
    List.perm_insertionSort _ _
  refine ⟨?_,List.sorted_insertionSort _ _,?_⟩
  · rw [hp.length_eq,List.length_append,List.length_replicate,quotientRoots_length,hv]
    omega
  · have he : rootProduct (templateRoots T n) =
        rootProduct (quotientRoots T n ++ List.replicate (r*n-r-T.exc) 0) := (hp.map _).prod_eq
    rw [he,rootProduct_append,rootProduct_replicate_zero,hq,hv]
    simp only [Classes,Fintype.card_sum,Fintype.card_fin,← Nat.sub_sub]
    rw [quotientRoots,orderedMatrixEigenvalues_charpoly,mul_comm]

private theorem candidatePolynomial_H_eq_spare (r n : ℝ) :
    candidatePolynomial_H r n = spareCubic r n := by
  simp [candidatePolynomial_H,spareCubic,map_add,map_mul,map_sub,map_ofNat] <;> ring

private theorem product_nonzero_root {s t z : ℝ} {a b : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (h : s^a*t^b*z = 0) : z = 0 :=
  (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht))

set_option maxHeartbeats 1800000 in
/-- The graph H's actual squared distance lies in its explicit certified
interval. Uses the old verified cubic identity, not a numerical spectrum. -/
theorem spare_cost_interval {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (i : Fin r) (xs ys : List ℝ) (hx : IsSpectrum (graph (spare r i) n) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostH (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorH (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let s : ℝ := (r:ℝ)⁻¹
  let t : ℝ := (n:ℝ)⁻¹
  let R : ℝ := ((r:ℝ)-1)*(n:ℝ)
  have hrR : (1000000:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hsp : 0 < s := inv_pos.mpr (by linarith)
  have htp : 0 < t := inv_pos.mpr (by linarith)
  have hS : s ≤ jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1000000) hrR)
  have hT : t ≤ jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1000000) hnR)
  have hsInv : s⁻¹ = (r:ℝ) := by simp [s]
  have htInv : t⁻¹ = (n:ℝ) := by simp [t]
  obtain ⟨y0,h0,he0⟩ := branch_exists_H0 hsp htp hS hT
  obtain ⟨y1,h1,he1⟩ := branch_exists_H1 hsp htp hS hT
  obtain ⟨y2,h2,he2⟩ := branch_exists_H2 hsp htp hS hT
  have hb0 : |y0| < 1/4 := by
    have ha := branch_location_H0_lo hsp htp hS hT
    have hb := branch_location_H0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [ha,(abs_le.mp he0).1],by linarith only [hb,(abs_le.mp he0).2]⟩
  have hb1 : |y1| < 1/4 := by
    have ha := branch_location_H1_lo hsp htp hS hT
    have hb := branch_location_H1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [ha,(abs_le.mp he1).1],by linarith only [hb,(abs_le.mp he1).2]⟩
  have hb2 : |y2| < 1/4 := by
    have ha := branch_location_H2_lo hsp htp hS hT
    have hb := branch_location_H2_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [ha,(abs_le.mp he2).1],by linarith only [hb,(abs_le.mp he2).2]⟩
  have hnorm0 := branch_normalization_H0 (y:=y0) hsp.ne' htp.ne'
  have hnorm1 := branch_normalization_H1 (y:=y1) hsp.ne' htp.ne'
  have hnorm2 := branch_normalization_H2 (y:=y2) hsp.ne' htp.ne'
  rw [h0,hsInv,htInv] at hnorm0
  rw [h1,hsInv,htInv] at hnorm1
  rw [h2,hsInv,htInv] at hnorm2
  have hz0 := product_nonzero_root hsp.ne' htp.ne' hnorm0.symm
  have hz1 := product_nonzero_root hsp.ne' htp.ne' hnorm1.symm
  have hz2 := product_nonzero_root hsp.ne' htp.ne' hnorm2.symm
  have hc0 : branchCenter_H0 (r:ℝ) (n:ℝ) = 1 := by simp [branchCenter_H0]
  have hc1 : branchCenter_H1 (r:ℝ) (n:ℝ) = -(n:ℝ) := by simp [branchCenter_H1]
  have hc2 : branchCenter_H2 (r:ℝ) (n:ℝ) = R-1 := by unfold branchCenter_H2 R; ring
  rw [hc0] at hz0
  rw [hc1] at hz1
  rw [hc2] at hz2
  obtain ⟨a,b,c,hc,hc0',hb,hab,hpoly,hcost⟩ :=
    spare_cubic_exact_cost (by omega : 3 ≤ r) (by omega : 2 ≤ n) i (fun x : ℝ => x^2) (by norm_num)
  have hm (z : ℝ) (hz : candidatePoly_H (r:ℝ) (n:ℝ) z = 0) : z ∈ [a,b,c] := by
    apply (rootProduct_eval_eq_zero_iff _ _).mp
    rw [hpoly,← candidatePolynomial_H_eq_spare,candidatePolynomial_eval_H]
    exact hz
  have hm0 := hm _ hz0
  have hm1 := hm _ hz1
  have hm2 := hm _ hz2
  have hR : 4 < R := by
    dsimp [R]
    nlinarith only [hrR,hnR,mul_nonneg (show 0 ≤ (r:ℝ)-2 by linarith) (show 0 ≤ (n:ℝ)-1 by linarith)]
  have ho0 : -(n:ℝ)+y1 < 1+y0 := by linarith only [hnR,(abs_lt.mp hb1).2,(abs_lt.mp hb0).1]
  have ho1 : 1+y0 < R-1+y2 := by linarith only [hR,(abs_lt.mp hb0).2,(abs_lt.mp hb2).1]
  have hmatch : a = R-1+y2 ∧ b = 1+y0 ∧ c = -(n:ℝ)+y1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm0 hm1 hm2
    rcases hm0 with hm0|hm0|hm0 <;> rcases hm1 with hm1|hm1|hm1 <;> rcases hm2 with hm2|hm2|hm2 <;>
      (first | exact ⟨hm2.symm,hm0.symm,hm1.symm⟩ | exfalso; linarith only [hm0,hm1,hm2,ho0,ho1,hab,hc0',hb])
  have hpos (j : Fin r) : 0 < partSize (spare r i) n j := by
    rw [spare_partSize i j (by omega : 0 < n)]
    split <;> omega
  have hxs : xs = templateRoots (spare r i) n :=
    ordered_roots_unique hx.2.1 (templateRoots_spectrum_of_positive _ hpos).2.1
      (hx.2.2.trans (templateRoots_spectrum_of_positive _ hpos).2.2.symm)
  have hbal := balanced_spectrum (by omega : 0 < r) (by omega : 0 < n)
  have hys : ys = balancedRoots r n := ordered_roots_unique hy.2.1 hbal.2.1 (hy.2.2.trans hbal.2.2.symm)
  have hcost' : sqL2 xs ys = rootCostH y0 y1 y2 := by
    rw [hxs,hys]
    change spectralCost (fun z : ℝ => z^2) _ _ = _
    rw [hcost]
    change (a-R)^2+b^2+(c+(n:ℝ))^2 = _
    rw [hmatch.1,hmatch.2.1,hmatch.2.2]
    unfold rootCostH
    ring
  rw [hcost']
  exact rootCost_bound_H hsp htp hS hT he0 he1 he2

end
end UnifiedSpectralRigidityLean.V05
