import UnifiedSpectralRigidityLean.V05.JointGraphQuotients
import UnifiedSpectralRigidityLean.V05.JointOrderedCosts
import UnifiedSpectralRigidityLean.V05.JointGraphComparisonBridge

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section

set_option maxHeartbeats 1500000 in
theorem graph_cost_interval_I {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (i j : Fin r) (hij : i≠j) (xs ys : List ℝ) (hx : IsSpectrum (graph (imbalanced r i j) n) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostI (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorI (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let Q : ℝ := r
  let N : ℝ := n
  let R : ℝ := (Q-1)*N
  let s : ℝ := Q⁻¹
  let t : ℝ := N⁻¹
  have hrR : (1000000:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hsp : 0<s := inv_pos.mpr (by linarith)
  have htp : 0<t := inv_pos.mpr (by linarith)
  have hS : s≤jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hrR)
  have hT : t≤jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hnR)
  have hsInv : s⁻¹=Q := by simp [s]
  have htInv : t⁻¹=N := by simp [t]
  have hR : N≤R := by
    dsimp [R]
    nlinarith only [mul_nonneg (show 0≤Q-2 by linarith) (show 0≤N by linarith)]
  have hrn : r+r≤r*n := by
    have h := Nat.mul_le_mul_left r (show 2≤n by omega)
    simpa [Nat.mul_two] using h
  obtain ⟨yI0,hzI0,heI0⟩ := branch_exists_I0 hsp htp hS hT
  have hbI0 : |yI0-(1:ℝ)|<1/4 := by
    have hlo := branch_location_I0_lo hsp htp hS hT
    have hhi := branch_location_I0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heI0).1],by linarith only [hhi,(abs_le.mp heI0).2]⟩
  have hnI0 := branch_normalization_I0 (y:=yI0) hsp.ne' htp.ne'
  rw [hzI0,hsInv,htInv] at hnI0
  let xI0 : ℝ := (-N)+yI0
  have hrI0 : candidatePoly_I Q N xI0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnI0.symm
    rw [show branchCenter_I0 Q N + yI0 = xI0 by
      dsimp [xI0, branchCenter_I0, R]; ring] at h
    exact h
  have hloI0 : (-N)+(1:ℝ)-1/4 < xI0 := by dsimp [xI0]; linarith only [(abs_lt.mp hbI0).1]
  have hhiI0 : xI0 < (-N)+(1:ℝ)+1/4 := by dsimp [xI0]; linarith only [(abs_lt.mp hbI0).2]
  obtain ⟨yI1,hzI1,heI1⟩ := branch_exists_I1 hsp htp hS hT
  have hbI1 : |yI1-(-1:ℝ)|<1/4 := by
    have hlo := branch_location_I1_lo hsp htp hS hT
    have hhi := branch_location_I1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heI1).1],by linarith only [hhi,(abs_le.mp heI1).2]⟩
  have hnI1 := branch_normalization_I1 (y:=yI1) hsp.ne' htp.ne'
  rw [hzI1,hsInv,htInv] at hnI1
  let xI1 : ℝ := (-N)+yI1
  have hrI1 : candidatePoly_I Q N xI1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnI1.symm
    rw [show branchCenter_I1 Q N + yI1 = xI1 by
      dsimp [xI1, branchCenter_I1, R]; ring] at h
    exact h
  have hloI1 : (-N)+(-1:ℝ)-1/4 < xI1 := by dsimp [xI1]; linarith only [(abs_lt.mp hbI1).1]
  have hhiI1 : xI1 < (-N)+(-1:ℝ)+1/4 := by dsimp [xI1]; linarith only [(abs_lt.mp hbI1).2]
  obtain ⟨yI2,hzI2,heI2⟩ := branch_exists_I2 hsp htp hS hT
  have hbI2 : |yI2-(0:ℝ)|<1/4 := by
    have hlo := branch_location_I2_lo hsp htp hS hT
    have hhi := branch_location_I2_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heI2).1],by linarith only [hhi,(abs_le.mp heI2).2]⟩
  have hnI2 := branch_normalization_I2 (y:=yI2) hsp.ne' htp.ne'
  rw [hzI2,hsInv,htInv] at hnI2
  let xI2 : ℝ := (R)+yI2
  have hrI2 : candidatePoly_I Q N xI2=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnI2.symm
    rw [show branchCenter_I2 Q N + yI2 = xI2 by
      dsimp [xI2, branchCenter_I2, R]; ring] at h
    exact h
  have hloI2 : (R)+(0:ℝ)-1/4 < xI2 := by dsimp [xI2]; linarith only [(abs_lt.mp hbI2).1]
  have hhiI2 : xI2 < (R)+(0:ℝ)+1/4 := by dsimp [xI2]; linarith only [(abs_lt.mp hbI2).2]
  have evI0 : xI0^3+(-(Q-3)*N)*xI0^2+(-(2*Q-3)*N^2+1)*xI0+(-(Q-1)*N*(N^2-1))=0 := by
    convert hrI0 using 1 <;> unfold candidatePoly_I <;> ring
  have evI1 : xI1^3+(-(Q-3)*N)*xI1^2+(-(2*Q-3)*N^2+1)*xI1+(-(Q-1)*N*(N^2-1))=0 := by
    convert hrI1 using 1 <;> unfold candidatePoly_I <;> ring
  have evI2 : xI2^3+(-(Q-3)*N)*xI2^2+(-(2*Q-3)*N^2+1)*xI2+(-(Q-1)*N*(N^2-1))=0 := by
    convert hrI2 using 1 <;> unfold candidatePoly_I <;> ring
  have hneI0I1 : xI0≠xI1 := by
    intro heq
    (dsimp only [xI0,xI1,xI2,R,N,Q] at heq hR hnR hloI0 hhiI0 hloI1 hhiI1 hloI2 hhiI2 ⊢
     linarith only [heq,hR,hnR,hloI0,hhiI0,hloI1,hhiI1,hloI2,hhiI2])
  have hneI0I2 : xI0≠xI2 := by
    intro heq
    (dsimp only [xI0,xI1,xI2,R,N,Q] at heq hR hnR hloI0 hhiI0 hloI1 hhiI1 hloI2 hhiI2 ⊢
     linarith only [heq,hR,hnR,hloI0,hhiI0,hloI1,hhiI1,hloI2,hhiI2])
  have hneI1I2 : xI1≠xI2 := by
    intro heq
    (dsimp only [xI0,xI1,xI2,R,N,Q] at heq hR hnR hloI0 hhiI0 hloI1 hhiI1 hloI2 hhiI2 ⊢
     linarith only [heq,hR,hnR,hloI0,hhiI0,hloI1,hhiI1,hloI2,hhiI2])
  have hfI : rootProduct [xI0,xI1,xI2] = candidatePolynomial_I Q N := by
    convert monic_cubic_roots (-(Q-3)*N) (-(2*Q-3)*N^2+1) (-(Q-1)*N*(N^2-1)) xI0 xI1 xI2 hneI0I1 hneI0I2 hneI1I2 evI0 evI1 evI2 using 1 <;>
      simp [candidatePolynomial_I,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  let m : List ℝ := List.replicate (r*n-r-0) 0
  let d : List ℝ := xI0 :: xI1 :: List.replicate (r-3) (-N)
  have hm : m.length=r*n-r := by simp [m] <;> omega
  have hd : d.length=r-1 := by simp [d] <;> omega
  have htop : ∀ x ∈ m++d, x≤xI2 := by
    intro x hx'
    simp only [m,d,List.mem_append,List.mem_cons,List.mem_replicate] at hx'
    rcases hx' with ⟨_,rfl⟩ | (rfl | rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xI0,xI1,xI2,R,N,Q] at hR hnR hloI0 hhiI0 hloI1 hhiI1 hloI2 hhiI2 ⊢
       linarith only [hR,hnR,hloI0,hhiI0,hloI1,hhiI1,hloI2,hhiI2])
  have hsep : ∀ x∈m, ∀ y∈d, y≤x := by
    intro x hx' y hy'
    simp only [m,List.mem_cons,List.mem_replicate] at hx'
    simp only [d,List.mem_cons,List.mem_replicate] at hy'
    rcases hx' with ⟨_,rfl⟩ <;> rcases hy' with (rfl | rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xI0,xI1,xI2,R,N,Q] at hR hnR hloI0 hhiI0 hloI1 hhiI1 hloI2 hhiI2 ⊢
       linarith only [hR,hnR,hloI0,hhiI0,hloI1,hhiI1,hloI2,hhiI2])
  have hpoly : rootProduct (xI2::(m++d)) = (matrix (graph (imbalanced r i j) n)).charpoly := by
    rw [graph_charpoly_I (n:=n) i j hij (by omega) (by omega)]
    change rootProduct (xI2::(m++d)) = X^(r*n-r-0)*((X+C N)^(r-3)*_)
    rw [← hfI]
    simp [m,d,rootProduct,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,map_neg] <;> ring
  have hcost := cost_from_three_clusters (by omega : 0<r) (by omega : 0<n)
    (graph (imbalanced r i j) n) xs ys hx hy xI2 m d hm hd htop hsep hpoly
  have heq : sqL2 xs ys = rootCostI yI0 yI1 yI2 := by
    rw [hcost]
    change (xI2-R)^2 + (m.map (fun x => x^2)).sum + (d.map (fun x => (x+N)^2)).sum = _
    simp [m,d,rootCostI,R,xI0,xI1,xI2] <;> ring
  rw [heq]
  exact rootCost_bound_I hsp htp hS hT heI0 heI1 heI2
set_option maxHeartbeats 1500000 in
theorem graph_cost_interval_Z {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (i : Fin r) (xs ys : List ℝ) (hx : IsSpectrum (graph (isolated r i) n) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostZ (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorZ (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let Q : ℝ := r
  let N : ℝ := n
  let R : ℝ := (Q-1)*N
  let s : ℝ := Q⁻¹
  let t : ℝ := N⁻¹
  have hrR : (1000000:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hsp : 0<s := inv_pos.mpr (by linarith)
  have htp : 0<t := inv_pos.mpr (by linarith)
  have hS : s≤jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hrR)
  have hT : t≤jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hnR)
  have hsInv : s⁻¹=Q := by simp [s]
  have htInv : t⁻¹=N := by simp [t]
  have hR : N≤R := by
    dsimp [R]
    nlinarith only [mul_nonneg (show 0≤Q-2 by linarith) (show 0≤N by linarith)]
  have hrn : r+r≤r*n := by
    have h := Nat.mul_le_mul_left r (show 2≤n by omega)
    simpa [Nat.mul_two] using h
  obtain ⟨yZ0,hzZ0,heZ0⟩ := branch_exists_Z0 hsp htp hS hT
  have hbZ0 : |yZ0-(1:ℝ)|<1/4 := by
    have hlo := branch_location_Z0_lo hsp htp hS hT
    have hhi := branch_location_Z0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heZ0).1],by linarith only [hhi,(abs_le.mp heZ0).2]⟩
  have hnZ0 := branch_normalization_Z0 (y:=yZ0) hsp.ne' htp.ne'
  rw [hzZ0,hsInv,htInv] at hnZ0
  let xZ0 : ℝ := (-N)+yZ0
  have hrZ0 : candidatePoly_Z Q N xZ0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnZ0.symm
    rw [show branchCenter_Z0 Q N + yZ0 = xZ0 by
      dsimp [xZ0, branchCenter_Z0, R]; ring] at h
    exact h
  have hloZ0 : (-N)+(1:ℝ)-1/4 < xZ0 := by dsimp [xZ0]; linarith only [(abs_lt.mp hbZ0).1]
  have hhiZ0 : xZ0 < (-N)+(1:ℝ)+1/4 := by dsimp [xZ0]; linarith only [(abs_lt.mp hbZ0).2]
  obtain ⟨yZ1,hzZ1,heZ1⟩ := branch_exists_Z1 hsp htp hS hT
  have hbZ1 : |yZ1-(-1:ℝ)|<1/4 := by
    have hlo := branch_location_Z1_lo hsp htp hS hT
    have hhi := branch_location_Z1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heZ1).1],by linarith only [hhi,(abs_le.mp heZ1).2]⟩
  have hnZ1 := branch_normalization_Z1 (y:=yZ1) hsp.ne' htp.ne'
  rw [hzZ1,hsInv,htInv] at hnZ1
  let xZ1 : ℝ := (R)+yZ1
  have hrZ1 : candidatePoly_Z Q N xZ1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnZ1.symm
    rw [show branchCenter_Z1 Q N + yZ1 = xZ1 by
      dsimp [xZ1, branchCenter_Z1, R]; ring] at h
    exact h
  have hloZ1 : (R)+(-1:ℝ)-1/4 < xZ1 := by dsimp [xZ1]; linarith only [(abs_lt.mp hbZ1).1]
  have hhiZ1 : xZ1 < (R)+(-1:ℝ)+1/4 := by dsimp [xZ1]; linarith only [(abs_lt.mp hbZ1).2]
  have evZ0 : xZ0^2+(-(Q-2)*N)*xZ0+(-(N-1)*(Q-1)*N)=0 := by
    convert hrZ0 using 1 <;> unfold candidatePoly_Z <;> ring
  have evZ1 : xZ1^2+(-(Q-2)*N)*xZ1+(-(N-1)*(Q-1)*N)=0 := by
    convert hrZ1 using 1 <;> unfold candidatePoly_Z <;> ring
  have hneZ0Z1 : xZ0≠xZ1 := by
    intro heq
    (dsimp only [xZ0,xZ1,R,N,Q] at heq hR hnR hloZ0 hhiZ0 hloZ1 hhiZ1 ⊢
     linarith only [heq,hR,hnR,hloZ0,hhiZ0,hloZ1,hhiZ1])
  have hfZ : rootProduct [xZ0,xZ1] = candidatePolynomial_Z Q N := by
    convert monic_quadratic_roots (-(Q-2)*N) (-(N-1)*(Q-1)*N) xZ0 xZ1 hneZ0Z1 evZ0 evZ1 using 1 <;>
      simp [candidatePolynomial_Z,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  let m : List ℝ := (0:ℝ) :: List.replicate (r*n-r-1) 0
  let d : List ℝ := xZ0 :: List.replicate (r-2) (-N)
  have hm : m.length=r*n-r := by simp [m] <;> omega
  have hd : d.length=r-1 := by simp [d] <;> omega
  have htop : ∀ x ∈ m++d, x≤xZ1 := by
    intro x hx'
    simp only [m,d,List.mem_append,List.mem_cons,List.mem_replicate] at hx'
    rcases hx' with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xZ0,xZ1,R,N,Q] at hR hnR hloZ0 hhiZ0 hloZ1 hhiZ1 ⊢
       linarith only [hR,hnR,hloZ0,hhiZ0,hloZ1,hhiZ1])
  have hsep : ∀ x∈m, ∀ y∈d, y≤x := by
    intro x hx' y hy'
    simp only [m,List.mem_cons,List.mem_replicate] at hx'
    simp only [d,List.mem_cons,List.mem_replicate] at hy'
    rcases hx' with (rfl | ⟨_,rfl⟩) <;> rcases hy' with (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xZ0,xZ1,R,N,Q] at hR hnR hloZ0 hhiZ0 hloZ1 hhiZ1 ⊢
       linarith only [hR,hnR,hloZ0,hhiZ0,hloZ1,hhiZ1])
  have hpoly : rootProduct (xZ1::(m++d)) = (matrix (graph (isolated r i) n)).charpoly := by
    rw [graph_charpoly_Z (n:=n) i (by omega) (by omega)]
    change rootProduct (xZ1::(m++d)) = X^(r*n-r-1)*((X+C N)^(r-2)*_)
    rw [← hfZ]
    simp [m,d,rootProduct,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,map_neg] <;> ring
  have hcost := cost_from_three_clusters (by omega : 0<r) (by omega : 0<n)
    (graph (isolated r i) n) xs ys hx hy xZ1 m d hm hd htop hsep hpoly
  have heq : sqL2 xs ys = rootCostZ yZ0 yZ1 := by
    rw [hcost]
    change (xZ1-R)^2 + (m.map (fun x => x^2)).sum + (d.map (fun x => (x+N)^2)).sum = _
    simp [m,d,rootCostZ,R,xZ0,xZ1] <;> ring
  rw [heq]
  exact rootCost_bound_Z hsp htp hS hT heZ0 heZ1
set_option maxHeartbeats 1500000 in
theorem graph_cost_interval_U {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (i : Fin r) (xs ys : List ℝ) (hx : IsSpectrum (graph (universal r i) n) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostU (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorU (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let Q : ℝ := r
  let N : ℝ := n
  let R : ℝ := (Q-1)*N
  let s : ℝ := Q⁻¹
  let t : ℝ := N⁻¹
  have hrR : (1000000:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hsp : 0<s := inv_pos.mpr (by linarith)
  have htp : 0<t := inv_pos.mpr (by linarith)
  have hS : s≤jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hrR)
  have hT : t≤jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hnR)
  have hsInv : s⁻¹=Q := by simp [s]
  have htInv : t⁻¹=N := by simp [t]
  have hR : N≤R := by
    dsimp [R]
    nlinarith only [mul_nonneg (show 0≤Q-2 by linarith) (show 0≤N by linarith)]
  have hrn : r+r≤r*n := by
    have h := Nat.mul_le_mul_left r (show 2≤n by omega)
    simpa [Nat.mul_two] using h
  obtain ⟨yU0,hzU0,heU0⟩ := branch_exists_U0 hsp htp hS hT
  have hbU0 : |yU0-(0:ℝ)|<1/4 := by
    have hlo := branch_location_U0_lo hsp htp hS hT
    have hhi := branch_location_U0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heU0).1],by linarith only [hhi,(abs_le.mp heU0).2]⟩
  have hnU0 := branch_normalization_U0 (y:=yU0) hsp.ne' htp.ne'
  rw [hzU0,hsInv,htInv] at hnU0
  let xU0 : ℝ := (-1)+yU0
  have hrU0 : candidatePoly_U Q N xU0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnU0.symm
    rw [show branchCenter_U0 Q N + yU0 = xU0 by
      dsimp [xU0, branchCenter_U0, R]; ring] at h
    exact h
  have hloU0 : (-1)+(0:ℝ)-1/4 < xU0 := by dsimp [xU0]; linarith only [(abs_lt.mp hbU0).1]
  have hhiU0 : xU0 < (-1)+(0:ℝ)+1/4 := by dsimp [xU0]; linarith only [(abs_lt.mp hbU0).2]
  obtain ⟨yU1,hzU1,heU1⟩ := branch_exists_U1 hsp htp hS hT
  have hbU1 : |yU1-(1:ℝ)|<1/4 := by
    have hlo := branch_location_U1_lo hsp htp hS hT
    have hhi := branch_location_U1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heU1).1],by linarith only [hhi,(abs_le.mp heU1).2]⟩
  have hnU1 := branch_normalization_U1 (y:=yU1) hsp.ne' htp.ne'
  rw [hzU1,hsInv,htInv] at hnU1
  let xU1 : ℝ := (-N)+yU1
  have hrU1 : candidatePoly_U Q N xU1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnU1.symm
    rw [show branchCenter_U1 Q N + yU1 = xU1 by
      dsimp [xU1, branchCenter_U1, R]; ring] at h
    exact h
  have hloU1 : (-N)+(1:ℝ)-1/4 < xU1 := by dsimp [xU1]; linarith only [(abs_lt.mp hbU1).1]
  have hhiU1 : xU1 < (-N)+(1:ℝ)+1/4 := by dsimp [xU1]; linarith only [(abs_lt.mp hbU1).2]
  obtain ⟨yU2,hzU2,heU2⟩ := branch_exists_U2 hsp htp hS hT
  have hbU2 : |yU2-(0:ℝ)|<1/4 := by
    have hlo := branch_location_U2_lo hsp htp hS hT
    have hhi := branch_location_U2_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heU2).1],by linarith only [hhi,(abs_le.mp heU2).2]⟩
  have hnU2 := branch_normalization_U2 (y:=yU2) hsp.ne' htp.ne'
  rw [hzU2,hsInv,htInv] at hnU2
  let xU2 : ℝ := (R)+yU2
  have hrU2 : candidatePoly_U Q N xU2=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnU2.symm
    rw [show branchCenter_U2 Q N + yU2 = xU2 by
      dsimp [xU2, branchCenter_U2, R]; ring] at h
    exact h
  have hloU2 : (R)+(0:ℝ)-1/4 < xU2 := by dsimp [xU2]; linarith only [(abs_lt.mp hbU2).1]
  have hhiU2 : xU2 < (R)+(0:ℝ)+1/4 := by dsimp [xU2]; linarith only [(abs_lt.mp hbU2).2]
  have evU0 : xU0^3+(-(Q-2)*N)*xU0^2+(-((Q-1)*N^2+N-1))*xU0+(-Q*N*(N-1))=0 := by
    convert hrU0 using 1 <;> unfold candidatePoly_U <;> ring
  have evU1 : xU1^3+(-(Q-2)*N)*xU1^2+(-((Q-1)*N^2+N-1))*xU1+(-Q*N*(N-1))=0 := by
    convert hrU1 using 1 <;> unfold candidatePoly_U <;> ring
  have evU2 : xU2^3+(-(Q-2)*N)*xU2^2+(-((Q-1)*N^2+N-1))*xU2+(-Q*N*(N-1))=0 := by
    convert hrU2 using 1 <;> unfold candidatePoly_U <;> ring
  have hneU0U1 : xU0≠xU1 := by
    intro heq
    (dsimp only [xU0,xU1,xU2,R,N,Q] at heq hR hnR hloU0 hhiU0 hloU1 hhiU1 hloU2 hhiU2 ⊢
     linarith only [heq,hR,hnR,hloU0,hhiU0,hloU1,hhiU1,hloU2,hhiU2])
  have hneU0U2 : xU0≠xU2 := by
    intro heq
    (dsimp only [xU0,xU1,xU2,R,N,Q] at heq hR hnR hloU0 hhiU0 hloU1 hhiU1 hloU2 hhiU2 ⊢
     linarith only [heq,hR,hnR,hloU0,hhiU0,hloU1,hhiU1,hloU2,hhiU2])
  have hneU1U2 : xU1≠xU2 := by
    intro heq
    (dsimp only [xU0,xU1,xU2,R,N,Q] at heq hR hnR hloU0 hhiU0 hloU1 hhiU1 hloU2 hhiU2 ⊢
     linarith only [heq,hR,hnR,hloU0,hhiU0,hloU1,hhiU1,hloU2,hhiU2])
  have hfU : rootProduct [xU0,xU1,xU2] = candidatePolynomial_U Q N := by
    convert monic_cubic_roots (-(Q-2)*N) (-((Q-1)*N^2+N-1)) (-Q*N*(N-1)) xU0 xU1 xU2 hneU0U1 hneU0U2 hneU1U2 evU0 evU1 evU2 using 1 <;>
      simp [candidatePolynomial_U,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  let m : List ℝ := xU0 :: List.replicate (r*n-r-1) 0
  let d : List ℝ := xU1 :: List.replicate (r-2) (-N)
  have hm : m.length=r*n-r := by simp [m] <;> omega
  have hd : d.length=r-1 := by simp [d] <;> omega
  have htop : ∀ x ∈ m++d, x≤xU2 := by
    intro x hx'
    simp only [m,d,List.mem_append,List.mem_cons,List.mem_replicate] at hx'
    rcases hx' with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xU0,xU1,xU2,R,N,Q] at hR hnR hloU0 hhiU0 hloU1 hhiU1 hloU2 hhiU2 ⊢
       linarith only [hR,hnR,hloU0,hhiU0,hloU1,hhiU1,hloU2,hhiU2])
  have hsep : ∀ x∈m, ∀ y∈d, y≤x := by
    intro x hx' y hy'
    simp only [m,List.mem_cons,List.mem_replicate] at hx'
    simp only [d,List.mem_cons,List.mem_replicate] at hy'
    rcases hx' with (rfl | ⟨_,rfl⟩) <;> rcases hy' with (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xU0,xU1,xU2,R,N,Q] at hR hnR hloU0 hhiU0 hloU1 hhiU1 hloU2 hhiU2 ⊢
       linarith only [hR,hnR,hloU0,hhiU0,hloU1,hhiU1,hloU2,hhiU2])
  have hpoly : rootProduct (xU2::(m++d)) = (matrix (graph (universal r i) n)).charpoly := by
    rw [graph_charpoly_U (n:=n) i (by omega) (by omega)]
    change rootProduct (xU2::(m++d)) = X^(r*n-r-1)*((X+C N)^(r-2)*_)
    rw [← hfU]
    simp [m,d,rootProduct,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,map_neg] <;> ring
  have hcost := cost_from_three_clusters (by omega : 0<r) (by omega : 0<n)
    (graph (universal r i) n) xs ys hx hy xU2 m d hm hd htop hsep hpoly
  have heq : sqL2 xs ys = rootCostU yU0 yU1 yU2 := by
    rw [hcost]
    change (xU2-R)^2 + (m.map (fun x => x^2)).sum + (d.map (fun x => (x+N)^2)).sum = _
    simp [m,d,rootCostU,R,xU0,xU1,xU2] <;> ring
  rw [heq]
  exact rootCost_bound_U hsp htp hS hT heU0 heU1 heU2
set_option maxHeartbeats 1500000 in
theorem graph_cost_interval_Minus {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (p q : Fin r × Fin n) (hpq : p.1≠q.1) (xs ys : List ℝ) (hx : IsSpectrum (edgeMinus r n p q) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostMinus (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorMinus (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let Q : ℝ := r
  let N : ℝ := n
  let R : ℝ := (Q-1)*N
  let s : ℝ := Q⁻¹
  let t : ℝ := N⁻¹
  have hrR : (1000000:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hsp : 0<s := inv_pos.mpr (by linarith)
  have htp : 0<t := inv_pos.mpr (by linarith)
  have hS : s≤jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hrR)
  have hT : t≤jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hnR)
  have hsInv : s⁻¹=Q := by simp [s]
  have htInv : t⁻¹=N := by simp [t]
  have hR : N≤R := by
    dsimp [R]
    nlinarith only [mul_nonneg (show 0≤Q-2 by linarith) (show 0≤N by linarith)]
  have hrn : r+r≤r*n := by
    have h := Nat.mul_le_mul_left r (show 2≤n by omega)
    simpa [Nat.mul_two] using h
  obtain ⟨yA0,hzA0,heA0⟩ := branch_exists_A0 hsp htp hS hT
  have hbA0 : |yA0-(0:ℝ)|<1/4 := by
    have hlo := branch_location_A0_lo hsp htp hS hT
    have hhi := branch_location_A0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heA0).1],by linarith only [hhi,(abs_le.mp heA0).2]⟩
  have hnA0 := branch_normalization_A0 (y:=yA0) hsp.ne' htp.ne'
  rw [hzA0,hsInv,htInv] at hnA0
  let xA0 : ℝ := (1)+yA0
  have hrA0 : candidatePoly_A Q N xA0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnA0.symm
    rw [show branchCenter_A0 Q N + yA0 = xA0 by
      dsimp [xA0, branchCenter_A0, R]; ring] at h
    exact h
  have hloA0 : (1)+(0:ℝ)-1/4 < xA0 := by dsimp [xA0]; linarith only [(abs_lt.mp hbA0).1]
  have hhiA0 : xA0 < (1)+(0:ℝ)+1/4 := by dsimp [xA0]; linarith only [(abs_lt.mp hbA0).2]
  obtain ⟨yA1,hzA1,heA1⟩ := branch_exists_A1 hsp htp hS hT
  have hbA1 : |yA1-(0:ℝ)|<1/4 := by
    have hlo := branch_location_A1_lo hsp htp hS hT
    have hhi := branch_location_A1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heA1).1],by linarith only [hhi,(abs_le.mp heA1).2]⟩
  have hnA1 := branch_normalization_A1 (y:=yA1) hsp.ne' htp.ne'
  rw [hzA1,hsInv,htInv] at hnA1
  let xA1 : ℝ := (-N)+yA1
  have hrA1 : candidatePoly_A Q N xA1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnA1.symm
    rw [show branchCenter_A1 Q N + yA1 = xA1 by
      dsimp [xA1, branchCenter_A1, R]; ring] at h
    exact h
  have hloA1 : (-N)+(0:ℝ)-1/4 < xA1 := by dsimp [xA1]; linarith only [(abs_lt.mp hbA1).1]
  have hhiA1 : xA1 < (-N)+(0:ℝ)+1/4 := by dsimp [xA1]; linarith only [(abs_lt.mp hbA1).2]
  obtain ⟨yB0,hzB0,heB0⟩ := branch_exists_B0 hsp htp hS hT
  have hbB0 : |yB0-(0:ℝ)|<1/4 := by
    have hlo := branch_location_B0_lo hsp htp hS hT
    have hhi := branch_location_B0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heB0).1],by linarith only [hhi,(abs_le.mp heB0).2]⟩
  have hnB0 := branch_normalization_B0 (y:=yB0) hsp.ne' htp.ne'
  rw [hzB0,hsInv,htInv] at hnB0
  let xB0 : ℝ := (-1)+yB0
  have hrB0 : candidatePoly_B Q N xB0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnB0.symm
    rw [show branchCenter_B0 Q N + yB0 = xB0 by
      dsimp [xB0, branchCenter_B0, R]; ring] at h
    exact h
  have hloB0 : (-1)+(0:ℝ)-1/4 < xB0 := by dsimp [xB0]; linarith only [(abs_lt.mp hbB0).1]
  have hhiB0 : xB0 < (-1)+(0:ℝ)+1/4 := by dsimp [xB0]; linarith only [(abs_lt.mp hbB0).2]
  obtain ⟨yB1,hzB1,heB1⟩ := branch_exists_B1 hsp htp hS hT
  have hbB1 : |yB1-(0:ℝ)|<1/4 := by
    have hlo := branch_location_B1_lo hsp htp hS hT
    have hhi := branch_location_B1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heB1).1],by linarith only [hhi,(abs_le.mp heB1).2]⟩
  have hnB1 := branch_normalization_B1 (y:=yB1) hsp.ne' htp.ne'
  rw [hzB1,hsInv,htInv] at hnB1
  let xB1 : ℝ := (-N)+yB1
  have hrB1 : candidatePoly_B Q N xB1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnB1.symm
    rw [show branchCenter_B1 Q N + yB1 = xB1 by
      dsimp [xB1, branchCenter_B1, R]; ring] at h
    exact h
  have hloB1 : (-N)+(0:ℝ)-1/4 < xB1 := by dsimp [xB1]; linarith only [(abs_lt.mp hbB1).1]
  have hhiB1 : xB1 < (-N)+(0:ℝ)+1/4 := by dsimp [xB1]; linarith only [(abs_lt.mp hbB1).2]
  obtain ⟨yB2,hzB2,heB2⟩ := branch_exists_B2 hsp htp hS hT
  have hbB2 : |yB2-(0:ℝ)|<1/4 := by
    have hlo := branch_location_B2_lo hsp htp hS hT
    have hhi := branch_location_B2_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp heB2).1],by linarith only [hhi,(abs_le.mp heB2).2]⟩
  have hnB2 := branch_normalization_B2 (y:=yB2) hsp.ne' htp.ne'
  rw [hzB2,hsInv,htInv] at hnB2
  let xB2 : ℝ := (R)+yB2
  have hrB2 : candidatePoly_B Q N xB2=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnB2.symm
    rw [show branchCenter_B2 Q N + yB2 = xB2 by
      dsimp [xB2, branchCenter_B2, R]; ring] at h
    exact h
  have hloB2 : (R)+(0:ℝ)-1/4 < xB2 := by dsimp [xB2]; linarith only [(abs_lt.mp hbB2).1]
  have hhiB2 : xB2 < (R)+(0:ℝ)+1/4 := by dsimp [xB2]; linarith only [(abs_lt.mp hbB2).2]
  have evA0 : xA0^2+(N-1)*xA0+(-(N-1))=0 := by
    convert hrA0 using 1 <;> unfold candidatePoly_A <;> ring
  have evA1 : xA1^2+(N-1)*xA1+(-(N-1))=0 := by
    convert hrA1 using 1 <;> unfold candidatePoly_A <;> ring
  have hneA0A1 : xA0≠xA1 := by
    intro heq
    (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at heq hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
     linarith only [heq,hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hfA : rootProduct [xA0,xA1] = candidatePolynomial_A Q N := by
    convert monic_quadratic_roots (N-1) (-(N-1)) xA0 xA1 hneA0A1 evA0 evA1 using 1 <;>
      simp [candidatePolynomial_A,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  have evB0 : xB0^3+(1-(Q-2)*N)*xB0^2+(1-(Q-1)*N^2-(Q-2)*N)*xB0+(-(Q-1)*N*(N-1))=0 := by
    convert hrB0 using 1 <;> unfold candidatePoly_B <;> ring
  have evB1 : xB1^3+(1-(Q-2)*N)*xB1^2+(1-(Q-1)*N^2-(Q-2)*N)*xB1+(-(Q-1)*N*(N-1))=0 := by
    convert hrB1 using 1 <;> unfold candidatePoly_B <;> ring
  have evB2 : xB2^3+(1-(Q-2)*N)*xB2^2+(1-(Q-1)*N^2-(Q-2)*N)*xB2+(-(Q-1)*N*(N-1))=0 := by
    convert hrB2 using 1 <;> unfold candidatePoly_B <;> ring
  have hneB0B1 : xB0≠xB1 := by
    intro heq
    (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at heq hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
     linarith only [heq,hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hneB0B2 : xB0≠xB2 := by
    intro heq
    (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at heq hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
     linarith only [heq,hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hneB1B2 : xB1≠xB2 := by
    intro heq
    (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at heq hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
     linarith only [heq,hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hfB : rootProduct [xB0,xB1,xB2] = candidatePolynomial_B Q N := by
    convert monic_cubic_roots (1-(Q-2)*N) (1-(Q-1)*N^2-(Q-2)*N) (-(Q-1)*N*(N-1)) xB0 xB1 xB2 hneB0B1 hneB0B2 hneB1B2 evB0 evB1 evB2 using 1 <;>
      simp [candidatePolynomial_B,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  let m : List ℝ := xA0 :: xB0 :: List.replicate (r*n-r-2) 0
  let d : List ℝ := xA1 :: xB1 :: List.replicate (r-3) (-N)
  have hm : m.length=r*n-r := by simp [m] <;> omega
  have hd : d.length=r-1 := by simp [d] <;> omega
  have htop : ∀ x ∈ m++d, x≤xB2 := by
    intro x hx'
    simp only [m,d,List.mem_append,List.mem_cons,List.mem_replicate] at hx'
    rcases hx' with (rfl | rfl | ⟨_,rfl⟩) | (rfl | rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
       linarith only [hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hsep : ∀ x∈m, ∀ y∈d, y≤x := by
    intro x hx' y hy'
    simp only [m,List.mem_cons,List.mem_replicate] at hx'
    simp only [d,List.mem_cons,List.mem_replicate] at hy'
    rcases hx' with (rfl | rfl | ⟨_,rfl⟩) <;> rcases hy' with (rfl | rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xA0,xA1,xB0,xB1,xB2,R,N,Q] at hR hnR hloA0 hhiA0 hloA1 hhiA1 hloB0 hhiB0 hloB1 hhiB1 hloB2 hhiB2 ⊢
       linarith only [hR,hnR,hloA0,hhiA0,hloA1,hhiA1,hloB0,hhiB0,hloB1,hhiB1,hloB2,hhiB2])
  have hpoly : rootProduct (xB2::(m++d)) = (matrix (edgeMinus r n p q)).charpoly := by
    rw [graph_charpoly_Minus (n:=n) p q hpq (by omega) (by omega)]
    change rootProduct (xB2::(m++d)) = X^(r*n-r-2)*((X+C N)^(r-3)*_)
    rw [← hfA]
    rw [← hfB]
    simp [m,d,rootProduct,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,map_neg] <;> ring
  have hcost := cost_from_three_clusters (by omega : 0<r) (by omega : 0<n)
    (edgeMinus r n p q) xs ys hx hy xB2 m d hm hd htop hsep hpoly
  have heq : sqL2 xs ys = rootCostMinus yA0 yA1 yB0 yB1 yB2 := by
    rw [hcost]
    change (xB2-R)^2 + (m.map (fun x => x^2)).sum + (d.map (fun x => (x+N)^2)).sum = _
    simp [m,d,rootCostMinus,R,xA0,xA1,xB0,xB1,xB2] <;> ring
  rw [heq]
  exact rootCost_bound_Minus hsp htp hS hT heA0 heA1 heB0 heB1 heB2
set_option maxHeartbeats 1500000 in
theorem graph_cost_interval_Plus {r n : ℕ} (hr : 1000000 ≤ r) (hn : 1000000 ≤ n)
    (p q : Fin r × Fin n) (hpart : p.1=q.1) (hpq : p≠q) (xs ys : List ℝ) (hx : IsSpectrum (edgePlus r n p q) xs)
    (hy : IsSpectrum (balanced r n) ys) :
    |sqL2 xs ys-approxCostPlus (r:ℝ)⁻¹ (n:ℝ)⁻¹| ≤ approxErrorPlus (r:ℝ)⁻¹ (n:ℝ)⁻¹ := by
  let Q : ℝ := r
  let N : ℝ := n
  let R : ℝ := (Q-1)*N
  let s : ℝ := Q⁻¹
  let t : ℝ := N⁻¹
  have hrR : (1000000:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hr
  have hnR : (1000000:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hsp : 0<s := inv_pos.mpr (by linarith)
  have htp : 0<t := inv_pos.mpr (by linarith)
  have hS : s≤jointSmall := by
    unfold s jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hrR)
  have hT : t≤jointSmall := by
    unfold t jointSmall
    simpa only [one_div] using (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1000000) hnR)
  have hsInv : s⁻¹=Q := by simp [s]
  have htInv : t⁻¹=N := by simp [t]
  have hR : N≤R := by
    dsimp [R]
    nlinarith only [mul_nonneg (show 0≤Q-2 by linarith) (show 0≤N by linarith)]
  have hrn : r+r≤r*n := by
    have h := Nat.mul_le_mul_left r (show 2≤n by omega)
    simpa [Nat.mul_two] using h
  obtain ⟨yPlus0,hzPlus0,hePlus0⟩ := branch_exists_Plus0 hsp htp hS hT
  have hbPlus0 : |yPlus0-(0:ℝ)|<1/4 := by
    have hlo := branch_location_Plus0_lo hsp htp hS hT
    have hhi := branch_location_Plus0_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp hePlus0).1],by linarith only [hhi,(abs_le.mp hePlus0).2]⟩
  have hnPlus0 := branch_normalization_Plus0 (y:=yPlus0) hsp.ne' htp.ne'
  rw [hzPlus0,hsInv,htInv] at hnPlus0
  let xPlus0 : ℝ := (1)+yPlus0
  have hrPlus0 : candidatePoly_Plus Q N xPlus0=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnPlus0.symm
    rw [show branchCenter_Plus0 Q N + yPlus0 = xPlus0 by
      dsimp [xPlus0, branchCenter_Plus0, R]; ring] at h
    exact h
  have hloPlus0 : (1)+(0:ℝ)-1/4 < xPlus0 := by dsimp [xPlus0]; linarith only [(abs_lt.mp hbPlus0).1]
  have hhiPlus0 : xPlus0 < (1)+(0:ℝ)+1/4 := by dsimp [xPlus0]; linarith only [(abs_lt.mp hbPlus0).2]
  obtain ⟨yPlus1,hzPlus1,hePlus1⟩ := branch_exists_Plus1 hsp htp hS hT
  have hbPlus1 : |yPlus1-(0:ℝ)|<1/4 := by
    have hlo := branch_location_Plus1_lo hsp htp hS hT
    have hhi := branch_location_Plus1_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp hePlus1).1],by linarith only [hhi,(abs_le.mp hePlus1).2]⟩
  have hnPlus1 := branch_normalization_Plus1 (y:=yPlus1) hsp.ne' htp.ne'
  rw [hzPlus1,hsInv,htInv] at hnPlus1
  let xPlus1 : ℝ := (-N)+yPlus1
  have hrPlus1 : candidatePoly_Plus Q N xPlus1=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnPlus1.symm
    rw [show branchCenter_Plus1 Q N + yPlus1 = xPlus1 by
      dsimp [xPlus1, branchCenter_Plus1, R]; ring] at h
    exact h
  have hloPlus1 : (-N)+(0:ℝ)-1/4 < xPlus1 := by dsimp [xPlus1]; linarith only [(abs_lt.mp hbPlus1).1]
  have hhiPlus1 : xPlus1 < (-N)+(0:ℝ)+1/4 := by dsimp [xPlus1]; linarith only [(abs_lt.mp hbPlus1).2]
  obtain ⟨yPlus2,hzPlus2,hePlus2⟩ := branch_exists_Plus2 hsp htp hS hT
  have hbPlus2 : |yPlus2-(0:ℝ)|<1/4 := by
    have hlo := branch_location_Plus2_lo hsp htp hS hT
    have hhi := branch_location_Plus2_hi hsp htp hS hT
    exact abs_lt.mpr ⟨by linarith only [hlo,(abs_le.mp hePlus2).1],by linarith only [hhi,(abs_le.mp hePlus2).2]⟩
  have hnPlus2 := branch_normalization_Plus2 (y:=yPlus2) hsp.ne' htp.ne'
  rw [hzPlus2,hsInv,htInv] at hnPlus2
  let xPlus2 : ℝ := (R)+yPlus2
  have hrPlus2 : candidatePoly_Plus Q N xPlus2=0 := by
    have h := normalized_root hsp.ne' htp.ne' hnPlus2.symm
    rw [show branchCenter_Plus2 Q N + yPlus2 = xPlus2 by
      dsimp [xPlus2, branchCenter_Plus2, R]; ring] at h
    exact h
  have hloPlus2 : (R)+(0:ℝ)-1/4 < xPlus2 := by dsimp [xPlus2]; linarith only [(abs_lt.mp hbPlus2).1]
  have hhiPlus2 : xPlus2 < (R)+(0:ℝ)+1/4 := by dsimp [xPlus2]; linarith only [(abs_lt.mp hbPlus2).2]
  have evPlus0 : xPlus0^3+(-(Q-2)*N-1)*xPlus0^2+(-(Q-1)*N^2+(Q-2)*N)*xPlus0+((Q-1)*N*(N-2))=0 := by
    convert hrPlus0 using 1 <;> unfold candidatePoly_Plus <;> ring
  have evPlus1 : xPlus1^3+(-(Q-2)*N-1)*xPlus1^2+(-(Q-1)*N^2+(Q-2)*N)*xPlus1+((Q-1)*N*(N-2))=0 := by
    convert hrPlus1 using 1 <;> unfold candidatePoly_Plus <;> ring
  have evPlus2 : xPlus2^3+(-(Q-2)*N-1)*xPlus2^2+(-(Q-1)*N^2+(Q-2)*N)*xPlus2+((Q-1)*N*(N-2))=0 := by
    convert hrPlus2 using 1 <;> unfold candidatePoly_Plus <;> ring
  have hnePlus0Plus1 : xPlus0≠xPlus1 := by
    intro heq
    (dsimp only [xPlus0,xPlus1,xPlus2,R,N,Q] at heq hR hnR hloPlus0 hhiPlus0 hloPlus1 hhiPlus1 hloPlus2 hhiPlus2 ⊢
     linarith only [heq,hR,hnR,hloPlus0,hhiPlus0,hloPlus1,hhiPlus1,hloPlus2,hhiPlus2])
  have hnePlus0Plus2 : xPlus0≠xPlus2 := by
    intro heq
    (dsimp only [xPlus0,xPlus1,xPlus2,R,N,Q] at heq hR hnR hloPlus0 hhiPlus0 hloPlus1 hhiPlus1 hloPlus2 hhiPlus2 ⊢
     linarith only [heq,hR,hnR,hloPlus0,hhiPlus0,hloPlus1,hhiPlus1,hloPlus2,hhiPlus2])
  have hnePlus1Plus2 : xPlus1≠xPlus2 := by
    intro heq
    (dsimp only [xPlus0,xPlus1,xPlus2,R,N,Q] at heq hR hnR hloPlus0 hhiPlus0 hloPlus1 hhiPlus1 hloPlus2 hhiPlus2 ⊢
     linarith only [heq,hR,hnR,hloPlus0,hhiPlus0,hloPlus1,hhiPlus1,hloPlus2,hhiPlus2])
  have hfPlus : rootProduct [xPlus0,xPlus1,xPlus2] = candidatePolynomial_Plus Q N := by
    convert monic_cubic_roots (-(Q-2)*N-1) (-(Q-1)*N^2+(Q-2)*N) ((Q-1)*N*(N-2)) xPlus0 xPlus1 xPlus2 hnePlus0Plus1 hnePlus0Plus2 hnePlus1Plus2 evPlus0 evPlus1 evPlus2 using 1 <;>
      simp [candidatePolynomial_Plus,map_mul,map_add,map_sub,map_neg,map_ofNat] <;> ring
  let m : List ℝ := xPlus0 :: (-1:ℝ) :: List.replicate (r*n-r-2) 0
  let d : List ℝ := xPlus1 :: List.replicate (r-2) (-N)
  have hm : m.length=r*n-r := by simp [m] <;> omega
  have hd : d.length=r-1 := by simp [d] <;> omega
  have htop : ∀ x ∈ m++d, x≤xPlus2 := by
    intro x hx'
    simp only [m,d,List.mem_append,List.mem_cons,List.mem_replicate] at hx'
    rcases hx' with (rfl | rfl | ⟨_,rfl⟩) | (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xPlus0,xPlus1,xPlus2,R,N,Q] at hR hnR hloPlus0 hhiPlus0 hloPlus1 hhiPlus1 hloPlus2 hhiPlus2 ⊢
       linarith only [hR,hnR,hloPlus0,hhiPlus0,hloPlus1,hhiPlus1,hloPlus2,hhiPlus2])
  have hsep : ∀ x∈m, ∀ y∈d, y≤x := by
    intro x hx' y hy'
    simp only [m,List.mem_cons,List.mem_replicate] at hx'
    simp only [d,List.mem_cons,List.mem_replicate] at hy'
    rcases hx' with (rfl | rfl | ⟨_,rfl⟩) <;> rcases hy' with (rfl | ⟨_,rfl⟩) <;>
      (dsimp only [xPlus0,xPlus1,xPlus2,R,N,Q] at hR hnR hloPlus0 hhiPlus0 hloPlus1 hhiPlus1 hloPlus2 hhiPlus2 ⊢
       linarith only [hR,hnR,hloPlus0,hhiPlus0,hloPlus1,hhiPlus1,hloPlus2,hhiPlus2])
  have hpoly : rootProduct (xPlus2::(m++d)) = (matrix (edgePlus r n p q)).charpoly := by
    rw [graph_charpoly_Plus (n:=n) p q hpart hpq (by omega) (by omega)]
    change rootProduct (xPlus2::(m++d)) = X^(r*n-r-2)*((X+C N)^(r-2)*_)
    rw [← hfPlus]
    simp [m,d,rootProduct,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,map_neg] <;> ring
  have hcost := cost_from_three_clusters (by omega : 0<r) (by omega : 0<n)
    (edgePlus r n p q) xs ys hx hy xPlus2 m d hm hd htop hsep hpoly
  have heq : sqL2 xs ys = rootCostPlus yPlus0 yPlus1 yPlus2 := by
    rw [hcost]
    change (xPlus2-R)^2 + (m.map (fun x => x^2)).sum + (d.map (fun x => (x+N)^2)).sum = _
    simp [m,d,rootCostPlus,R,xPlus0,xPlus1,xPlus2] <;> ring
  rw [heq]
  exact rootCost_bound_Plus hsp htp hS hT hePlus0 hePlus1 hePlus2
/-- The previously open interface is assembled from the six graph-level
cost certificates, with exactly the original statement. -/
theorem candidate_cost_intervals_proof : CandidateCostIntervalsStatement := by
  intro r n hr hn ys hy
  dsimp only
  exact ⟨fun i xs hx => spare_cost_interval hr hn i xs ys hx hy,
    fun i j hij xs hx => graph_cost_interval_I hr hn i j hij xs ys hx hy,
    fun i xs hx => graph_cost_interval_Z hr hn i xs ys hx hy,
    fun i xs hx => graph_cost_interval_U hr hn i xs ys hx hy,
    fun p q hpq xs hx => graph_cost_interval_Minus hr hn p q hpq xs ys hx hy,
    fun p q hpart hpq xs hx => graph_cost_interval_Plus hr hn p q hpart hpq xs ys hx hy⟩

theorem joint_comparison_proof : JointComparisonStatement :=
  joint_comparison_from_certified_intervals candidate_cost_intervals_proof

end
end UnifiedSpectralRigidityLean.V05
