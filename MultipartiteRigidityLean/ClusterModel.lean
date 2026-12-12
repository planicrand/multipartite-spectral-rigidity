import MultipartiteRigidityLean.LimitBlocks
import MultipartiteRigidityLean.RankOneSwap

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def constantColumn (r : ℕ) : Matrix (Fin r) (Fin 1) ℝ := fun _ _ => 1

noncomputable def averageRow (r : ℕ) : Matrix (Fin 1) (Fin r) ℝ :=
  fun _ _ => 1/(r:ℝ)

theorem constantColumn_averageRow (r : ℕ) :
    constantColumn r * averageRow r = constantProjection r := by
  rw [constantProjection_eq]
  ext i j
  simp [Matrix.mul_apply,constantColumn,averageRow,allOnes]

theorem averageRow_constantColumn {r : ℕ} (hr : 0 < r) :
    averageRow r * constantColumn r = 1 := by
  have hr0 : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  ext i j
  have h : i=j := Subsingleton.elim i j
  simp [h,Matrix.mul_apply,constantColumn,averageRow,Matrix.one_apply,nsmul_eq_mul,hr0]

theorem centeredBlock_hermitian {r : ℕ} (T : Template r) : (centeredBlock T).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  simp [centeredBlock, centering_transpose, offsetDiagonal, Matrix.transpose_mul,
    Matrix.mul_assoc]

theorem centeredBlock_annihilates_constant {r : ℕ} (hr : 0 < r) (T : Template r) :
    centeredBlock T * constantColumn r = 0 ∧ averageRow r * centeredBlock T = 0 := by
  let V := constantColumn r
  let W := averageRow r
  let P := centering r
  have ha : V*W = constantProjection r := constantColumn_averageRow r
  have hb : W*V = 1 := averageRow_constantColumn hr
  have hP : P = 1-V*W := by rw [ha]; unfold P constantProjection; abel
  have hV : P * V = 0 := by rw [hP,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hb,Matrix.mul_one,sub_self]
  have hW : W * P = 0 := by rw [hP,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hb,Matrix.one_mul,sub_self]
  constructor
  · change -(P * _ * P) * V = _
    rw [Matrix.neg_mul,Matrix.mul_assoc _ P V,hV,Matrix.mul_zero,neg_zero]
  · change W * -(P * _ * P) = _
    rw [Matrix.mul_neg,← Matrix.mul_assoc W,← Matrix.mul_assoc W,hW,Matrix.zero_mul,Matrix.zero_mul,neg_zero]

noncomputable def negativeCorrections {r : ℕ} (T : Template r) : List ℝ :=
  (orderedMatrixEigenvalues (centeredBlock_hermitian T)).erase 0

noncomputable def smallCorrections {r : ℕ} (T : Template r) : List ℝ :=
  orderedMatrixEigenvalues ((real_isHermitian_iff_transpose _).2 (smallBlock_transpose T))

noncomputable def clusterList {r : ℕ} (T : Template r) (n : ℕ) : List ℝ :=
  (((r:ℝ)-1)*(n:ℝ)+topShift T) :: (smallCorrections T ++ (negativeCorrections T).map (· - (n:ℝ)))

theorem clusterModel_core_eq {r : ℕ} (hr : 2 ≤ r) (T : Template r) (n : ℕ) :
    (n:ℝ) • leading r +
      (constantProjection r * largeCorrection T * constantProjection r +
        centering r * largeCorrection T * centering r) =
    centeredBlock T + (-(n:ℝ)) • centering r +
      (((r:ℝ)-1)*(n:ℝ)+topShift T) • constantProjection r := by
  have hr' : 0 < r := by omega
  have h : (1:Square r) = centering r + constantProjection r := by
    unfold constantProjection
    abel
  rw [centered_largeCorrection hr T,constant_largeCorrection hr T,leading_eq_projection hr',
    h,smul_sub,smul_smul,smul_add,add_smul,neg_smul]
  module

theorem clusterList_charpoly {r : ℕ} (hr : 2 ≤ r) (T : Template r) (n : ℕ) :
    rootProduct (clusterList T n) = (splitModel T n).charpoly := by
  have hr' : 0 < r := by omega
  obtain ⟨hNV,hWN⟩ := centeredBlock_annihilates_constant hr' T
  have h := rankOneSwap_rootProduct (constantColumn r) (averageRow r) (centeredBlock_hermitian T)
    (averageRow_constantColumn hr') hNV hWN (-(n:ℝ)) (((r:ℝ)-1)*(n:ℝ)+topShift T)
  dsimp only at h
  rw [constantColumn_averageRow] at h
  change rootProduct (_ :: (negativeCorrections T).map (· + -(n:ℝ))) = _ at h
  simp only [← sub_eq_add_neg] at h
  rw [show 1-constantProjection r = centering r by unfold constantProjection; abel] at h
  unfold splitModel
  rw [Matrix.charpoly_fromBlocks_zero₂₁,clusterModel_core_eq hr T n,← h,
    ← orderedMatrixEigenvalues_charpoly ((real_isHermitian_iff_transpose _).2 (smallBlock_transpose T))]
  change rootProduct (_ :: (smallCorrections T ++ _)) = rootProduct (_ :: _) * rootProduct (smallCorrections T)
  simp only [rootProduct, List.map_cons, List.prod_cons, List.map_append, List.prod_append]
  ring

theorem eventually_list_mem {I A : Type} (l : Filter I) (xs : List A)
    (p : I → A → Prop) (h : ∀ a ∈ xs, ∀ᶠ i in l, p i a) :
    ∀ᶠ i in l, ∀ a ∈ xs, p i a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    filter_upwards [ha,hb] with i hi hj b hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact hi
    · exact hj _ hb'

theorem clusterList_eventually_sorted {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    ∀ᶠ n : ℕ in atTop, (clusterList T n).Pairwise (· ≥ ·) := by
  classical
  let bound := negativeCorrections T ++ smallCorrections T ++ [topShift T]
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ bound, 2*|x|+1 ≤ (n:ℝ) :=
    eventually_list_mem atTop bound _ (fun x _ => tendsto_atTop.mp hcast _)
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  filter_upwards [he] with n hn
  have hz := hn (topShift T) (by simp [bound])
  have hpos : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have htop : (n:ℝ) + topShift T ≤ ((r:ℝ)-1)*(n:ℝ)+topShift T := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrR) hpos]
  have hs (x : ℝ) (hx : x ∈ smallCorrections T) : 2*|x|+1 ≤ (n:ℝ) := hn x (by simp [bound,hx])
  have hl (x : ℝ) (hx : x ∈ negativeCorrections T) : 2*|x|+1 ≤ (n:ℝ) :=
    hn x (by simp [bound,hx])
  rw [clusterList,List.pairwise_cons,List.pairwise_append]
  refine ⟨?_, orderedMatrixEigenvalues_sorted _, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hs x hx
      linarith [le_abs_self x,neg_abs_le (topShift T)]
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have := hl y hy
      linarith [le_abs_self y,neg_abs_le (topShift T)]
  · apply List.pairwise_map.mpr
    have h : (negativeCorrections T).Pairwise (· ≥ ·) :=
      (orderedMatrixEigenvalues_sorted _).sublist List.erase_sublist
    exact h.imp (fun hxy => by linarith)
  · intro x hx y hy
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hy
    have h1 := hs x hx
    have h2 := hl z hz'
    linarith [neg_abs_le x,le_abs_self z]

theorem orderedMatrixEigenvalues_eventually_clusterList {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    ∀ᶠ n : ℕ in atTop, orderedMatrixEigenvalues (splitModel_hermitian T n) = clusterList T n := by
  filter_upwards [clusterList_eventually_sorted hr T] with n hn
  apply ordered_roots_unique (orderedMatrixEigenvalues_sorted _) hn
  rw [orderedMatrixEigenvalues_charpoly, clusterList_charpoly hr]

theorem quotient_ordered_spectrum_cluster_limit {r : ℕ} (hr : 2 ≤ r) (T : Template r)
    (k : ℕ) (hk : k < Fintype.card (Classes T)) :
    Tendsto (fun n : ℕ => (orderedMatrixEigenvalues (exactQuotient_hermitian T n))[k]! -
      (clusterList T n)[k]!) atTop (𝓝 0) := by
  apply (quotient_ordered_spectrum_split_model hr T k hk).congr'
  filter_upwards [orderedMatrixEigenvalues_eventually_clusterList hr T] with n hn
  rw [hn]

end MultipartiteRigidityLean
