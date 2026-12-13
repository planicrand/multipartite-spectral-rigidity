import UnifiedSpectralRigidityLean.V05.JointCoreSelection
import UnifiedSpectralRigidityLean.V05.JointSizeBudget
import UnifiedSpectralRigidityLean.V05.JointPackingGraph

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1200000

/-- The first half of joint stability, by threshold counts. All constants are
independent of r and n; no fixed-r rank bound is used. -/
theorem joint_bounded_core {r n K : ℕ} (G : Adj (Fin (r*n))) (hG : IsSimple G)
    {xs ys : List ℝ} (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced r n) ys)
    {D : ℝ} (hD : 0<D) (hd : sqL2 xs ys≤D^2)
    (hK : 1≤K) (hDK : D<(K:ℝ)) (h4 : 4*D^2≤K)
    (hr : 6*K+4≤r) (hn : K+1+3*K*(K+1)<n)
    (k : ℕ) (lab : Fin (r*n)→Option (Fin k))
    (hlive : ∀ i, ∃ v, lab v=some i)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (he : (outsideVertices lab).card≤K) :
    ∃ l : Fin (r*n)→Option (Fin r),
      (∀ v w i j, l v=some i → l w=some j → G v w=decide (i≠j)) ∧
      (outsideVertices l).card≤K+K*K ∧
      ∑ i, (((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs≤K+K*K+2*(3*K*(K+1)) := by
  classical
  let a (i : Fin k) := (labelledPart lab i).card
  let e := (outsideVertices lab).card
  let P := 3*K*(K+1)
  have hr0 : 0<r := by omega
  have hn0 : 0<n := by omega
  have hnr : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hspec := balanced_spectrum hr0 hn0
  have hys : ys=balancedRoots r n := ordered_roots_unique hy.2.1 hspec.2.1 (hy.2.2.trans hspec.2.2.symm)
  have hlen : xs.length=(balancedRoots r n).length := by
    rw [hx.1,hspec.1,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hd' : sqL2 xs (balancedRoots r n)≤D^2 := hys ▸ hd
  obtain ⟨h1,h2,h3,h4'⟩ := joint_distance_thresholds (show 1≤r by omega)
    (show K+1<n by omega) hK hD.le hDK h4 xs hlen hd'
  have e_eq : Nat.card {v : Fin (r*n) // lab v=none}=e := by
    simp [e,Nat.card_eq_fintype_card,outsideVertices_subtype_card]
  have hp (q : ℝ) (hq : 0≤q) :
      (Finset.univ.filter fun i : Fin k => q<(a i:ℝ)).card≤1+tally (-1) q xs ∧
      tally (-1) q xs≤(Finset.univ.filter fun i : Fin k => q<(a i:ℝ)).card+e := by
    have hlow := core_negative_count_lower G hG hx lab hcore q hq
    have hup := core_negative_count_upper G hG hx lab hcore q hq
    rw [part_threshold_card] at hlow hup
    rw [e_eq, Nat.add_comm e] at hup
    exact ⟨hlow,hup⟩
  let L := Finset.univ.filter fun i : Fin k => n<a i
  let M := Finset.univ.filter fun i : Fin k => n≤a i
  let S := Finset.univ.filter fun i : Fin k => a i=n
  let J := Finset.univ.filter fun i : Fin k => K<a i
  have hL : L.card≤K+1 := by
    have hh := (hp ((n:ℝ)+1/2) (by positivity)).1
    have heq : (Finset.univ.filter fun i : Fin k => (n:ℝ)+1/2<(a i:ℝ))=L := by
      ext i; simp only [L,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h
        refine lt_of_not_ge ?_
        intro h'
        have hh : (a i:ℝ)≤n := by exact_mod_cast h'
        linarith only [h,hh]
      · intro h
        have hh : (n:ℝ)+1≤a i := by exact_mod_cast (Nat.succ_le_of_lt h)
        linarith only [hh]
    rw [heq] at hh; omega
  have hM : r-1≤M.card+e+K := by
    have hh := (hp ((n:ℝ)-1/2) (by linarith)).2
    have heq : (Finset.univ.filter fun i : Fin k => (n:ℝ)-1/2<(a i:ℝ))=M := by
      ext i; simp only [M,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h
        refine le_of_not_gt ?_
        intro h'
        have hh : (a i:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt h')
        linarith only [h,hh]
      · intro h
        have hh : (n:ℝ)≤a i := by exact_mod_cast h
        linarith only [hh]
    rw [heq] at hh; omega
  have hML : M=L∪S := by
    ext i; simp [M,L,S]; omega
  have hS : r≤2*S.card := by
    have hcard := Finset.card_union_le L S
    rw [← hML] at hcard
    change e≤K at he
    omega
  have hpos (i : Fin k) : 0<a i := by
    have hh := partMass_pos (hlive i)
    rw [← labelledPart_mass] at hh
    exact_mod_cast hh
  have hk : k≤r+K := by
    have hh := (hp (1/2) (by norm_num)).1
    have heq : (Finset.univ.filter fun i : Fin k => (1/2:ℝ)<(a i:ℝ))=Finset.univ := by
      ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      have hh : (1:ℝ)≤a i := by exact_mod_cast hpos i
      linarith
    rw [heq,Finset.card_univ,Fintype.card_fin] at hh; omega
  have hJ : J.card≤r := by
    have hh := (hp (K:ℝ) (by positivity)).1
    have heq : (Finset.univ.filter fun i : Fin k => (K:ℝ)<(a i:ℝ))=J := by
      ext i; simp [J]
    rw [heq] at hh; omega
  have hmin := balanced_distance_eig_lower hr0 hn0 G hx hy hD.le hd
  have hmax (i : Fin k) : a i≤n+3*K := by
    by_cases hi : a i≤n
    · omega
    have hj : i∉S := by simp [S]; omega
    have hm : (r:ℝ)/2≤S.card := by
      have hh : (r:ℝ)≤2*(S.card:ℝ) := by exact_mod_cast hS
      linarith
    have hnormal (j : Fin k) (hj : j∈S) : partMass lab j=n := by
      rw [← labelledPart_mass]
      exact_mod_cast (Finset.mem_filter.mp hj).2
    have hai : (n:ℝ)≤partMass lab i := by rw [← labelledPart_mass]; exact_mod_cast (show n≤a i by omega)
    have hcap : a i≤r*n := by
      have hh := Finset.card_le_card (Finset.subset_univ (labelledPart lab i))
      simpa [a] using hh
    have hai' : partMass lab i≤(r:ℝ)*n := by rw [← labelledPart_mass]; exact_mod_cast hcap
    have hh := largest_part_graph G hG hx hD.le hmin lab hcore i S hj hn0 hr0 hm hnormal hai hai'
    rw [← labelledPart_mass] at hh
    change (a i:ℝ)-(n:ℝ)≤3*D at hh
    have ht : (a i:ℝ)≤(n:ℝ)+3*K := by linarith only [hh,hDK]
    exact_mod_cast ht
  have hP : ∑ i, (a i-n)≤P := by
    calc
      _ = ∑ i∈L, (a i-n) := by
        rw [show L=Finset.univ.filter (fun i => n<a i) from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _; split <;> omega
      _ ≤ ∑ _i∈L, 3*K := Finset.sum_le_sum (fun i _ => by have hh := hmax i; omega)
      _ ≤ P := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        dsimp [P]
        exact (Nat.mul_le_mul_right (3*K) hL).trans_eq (Nat.mul_comm _ _)
  have hmass : (∑ i, a i)+e=r*n := labelled_mass_count lab
  have hsum : ∑ i, a i≤k*n+P := by
    calc
      _ ≤ ∑ i : Fin k, (n+(a i-n)) := Finset.sum_le_sum (fun i _ => by omega)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact Nat.add_le_add_left hP (k*n)
  have hkr : r≤k := by
    refine le_of_not_gt ?_
    intro hbad
    have hh := Nat.mul_le_mul_right n (show k+1≤r by omega)
    rw [Nat.add_mul,one_mul] at hh
    change e≤K at he
    change K+1+P<n at hn
    omega
  obtain ⟨R,hJR,hR⟩ := select_containing J r hJ (by simpa using hkr)
  have hRcard : r = Fintype.card {i // i∈R} := by simpa using hR.symm
  let f : Fin r ≃ {i // i∈R} := (finCongr hRcard).trans (Fintype.equivFin _).symm
  let l := restrictParts lab R f
  have he' : (outsideVertices l).card≤K+K*K := by
    rw [show l=restrictParts lab R f from rfl,restrictParts_outside]
    have hcard : (Finset.univ\R).card≤K := by
      rw [Finset.card_sdiff (Finset.subset_univ R),Finset.card_univ,Fintype.card_fin,hR]
      omega
    have hsum : ∑ i∈Finset.univ\R, a i≤K*K := by
      calc
        _ ≤ ∑ _i∈Finset.univ\R, K := by
          apply Finset.sum_le_sum
          intro i hi
          refine le_of_not_gt ?_
          intro h
          exact (Finset.mem_sdiff.mp hi).2 (hJR (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right K hcard
    change e≤K at he
    change e+∑ i∈Finset.univ\R, a i≤K+K*K
    omega
  have hpos' : ∑ i, ((labelledPart l i).card-n)≤P := by
    simp_rw [show l=restrictParts lab R f from rfl,restrictParts_card]
    change (∑ i, (a (f i).val-n))≤P
    rw [sum_selected R f (fun i => a i-n)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => a i-n)
      (Finset.subset_univ R) (fun _ _ _ => Nat.zero_le _)).trans hP
  have hmass' := labelled_mass_count l
  have hsum' : ∑ i : Fin r, (((labelledPart l i).card:ℤ)-(n:ℤ))= -((outsideVertices l).card:ℤ) := by
    have hh : (∑ i : Fin r, ((labelledPart l i).card:ℤ))+((outsideVertices l).card:ℤ)=(r:ℤ)*n := by exact_mod_cast hmass'
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega
  have hpos'' : ∑ i : Fin r, max 0 (((labelledPart l i).card:ℤ)-(n:ℤ))≤(P:ℤ) := by
    have heq (i : Fin r) : max 0 (((labelledPart l i).card:ℤ)-(n:ℤ))=(((labelledPart l i).card-n:ℕ):ℤ) := by omega
    simp_rw [heq]
    exact_mod_cast hpos'
  have habs := absolute_offset_budget (fun i : Fin r => ((labelledPart l i).card:ℤ)-(n:ℤ))
    (outsideVertices l).card P hsum' hpos''
  exact ⟨l,restrictParts_core G lab hcore R f,he',habs.trans (by dsimp [P]; omega)⟩

/-- Final assembly of the original, unchanged graph-level stability statement. -/
theorem joint_stability_proof : JointStabilityStatement := by
  classical
  intro D hD
  obtain ⟨E₀,r₀,n₀,hdelete⟩ := joint_delete_core D hD
  obtain ⟨K,hK⟩ := exists_nat_gt ((E₀:ℝ)+D+4*D^2+1)
  obtain ⟨B,hB⟩ := exists_nat_gt (2*D*(D+2))
  let E := K+K*K
  let A := E+2*(3*K*(K+1))
  let M := A+E*B
  let C := E+E*B+8*(M+K)
  have hEnn : (0:ℝ)≤E₀ := Nat.cast_nonneg _
  have hK1 : 1≤K := by
    have hh : (1:ℝ)≤K := by linarith only [hK,hD,sq_nonneg D,hEnn]
    exact_mod_cast hh
  have hEK : E₀≤K := by
    have hh : (E₀:ℝ)≤K := by nlinarith only [hK,hD,sq_nonneg D]
    exact_mod_cast hh
  have hDK : D<(K:ℝ) := by linarith only [hK,sq_nonneg D,hEnn]
  have h4 : 4*D^2≤(K:ℝ) := by linarith only [hK,hD,hEnn]
  refine ⟨C,max r₀ (6*K+4),max n₀ (2*M+E+K+1+3*K*(K+1)+1),?_⟩
  intro r hr n hn G hG xs ys hx hy hd
  have hr' : 6*K+4≤r := by omega
  have hn' : K+1+3*K*(K+1)<n := by omega
  have hrpos : 0<r := by omega
  have hnpos : 0<n := by omega
  obtain ⟨F,hF,s,hs⟩ := hdelete r (by omega) n (by omega) G hG xs ys hx hy hd
  obtain ⟨k,lab,hlab,hlive,hcore⟩ := label_deleted_core G F s hs
  have hE : (outsideVertices lab).card≤K := by rw [hlab]; exact hF.trans hEK
  obtain ⟨l,hlcore,hle,hlo⟩ := joint_bounded_core G hG hx hy hD hd hK1 hDK h4 hr' hn' k lab hlive hcore hE
  change (outsideVertices l).card≤E at hle
  change ∑ i, (((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs≤A at hlo
  have hDn : D≤(n:ℝ) := hDK.le.trans (by exact_mod_cast (show K≤n by omega))
  have hbig : A+E*B<n := by change M<n; omega
  have hlarge : 2*(A+E*B)≤n := by change 2*M≤n; omega
  have hC : E+E*B≤C := by dsimp [C]; omega
  have hC' : A+E*B≤C := by change M≤C; dsimp [C]; omega
  have hC'' : 8*((A+E*B:ℕ):ℝ)+8*D≤C := by
    change 8*(M:ℝ)+8*D≤(C:ℝ)
    have hh : (8*(M+K):ℕ)≤C := by dsimp [C]; omega
    have hh' : 8*((M:ℝ)+K)≤C := by exact_mod_cast hh
    linarith
  have hdense (i : Fin r) : partMass l i+D≤coreMass l/2 := by
    have hi : (((labelledPart l i).card:ℤ)-(n:ℤ)).natAbs≤A :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (((labelledPart l j).card:ℤ)-(n:ℤ)).natAbs)
        (Finset.mem_univ i)).trans hlo
    have ha : (labelledPart l i).card≤n+A := by omega
    have ha' : partMass l i≤(n:ℝ)+A := by rw [← labelledPart_mass]; exact_mod_cast ha
    have hh := outsideCount_eq l
    rw [← outsideVertices_mass,Fintype.card_fin,Nat.cast_mul] at hh
    have he : ((outsideVertices l).card:ℝ)≤E := by exact_mod_cast hle
    have hnr : (2:ℝ)*A+E+2*K≤2*(n:ℝ) := by
      have hnM : 2*M+E+K≤n := by omega
      have hMA : A≤M := by dsimp [M]; omega
      have hnK : K≤n := by omega
      have hNat : 2*A+E+2*K≤2*n := by omega
      exact_mod_cast hNat
    have hrr : (4:ℝ)≤r := by exact_mod_cast (show 4≤r by omega)
    have hprod := mul_nonneg (show 0≤(r:ℝ)-4 by linarith) (Nat.cast_nonneg n : (0:ℝ)≤n)
    nlinarith only [ha',hh,he,hnr,hDK,hprod]
  exact joint_finish_from_core G hG hx hy hD hd hrpos hnpos hDn hB.le hbig hlarge hC hC' hC'' l hlcore hle hlo hdense

end
end UnifiedSpectralRigidityLean.V05
