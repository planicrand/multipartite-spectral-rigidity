import MultipartiteRigidityLean.AlgebraicCurve
import MultipartiteRigidityLean.PaddedDistance
import MultipartiteRigidityLean.GroupedSpectrum

namespace MultipartiteRigidityLean
open Set Matrix Polynomial Filter Topology
open scoped Matrix BigOperators

noncomputable def affineMultiplicity {r : ℕ} (T : Template r) : Classes T → Polynomial ℝ
  | .inl i => X + C (T.offset i:ℝ)
  | .inr _ => 1

noncomputable def realTemplateDiagonal {r : ℕ} (T : Template r) (t : ℝ) :
    Matrix (Classes T) (Classes T) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt ((affineMultiplicity T i).eval t))

noncomputable def realTemplateQuotient {r : ℕ} (T : Template r) (t : ℝ) :
    Matrix (Classes T) (Classes T) ℝ :=
  realTemplateDiagonal T t * matrix (quotientAdj T) * realTemplateDiagonal T t

noncomputable def affineTemplateMatrix {r : ℕ} (T : Template r) :
    Matrix (Classes T) (Classes T) (Polynomial ℝ) :=
  (matrix (quotientAdj T)).map Polynomial.C * Matrix.diagonal (affineMultiplicity T)

theorem realTemplateQuotient_hermitian {r : ℕ} (T : Template r) (t : ℝ) :
    (realTemplateQuotient T t).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  have h (a b : Classes T) : quotientAdj T b a = quotientAdj T a b := by
    cases a <;> cases b <;> simp [quotientAdj,eq_comm,T.exceptional_simple.1]
  have hs : (matrix (quotientAdj T))ᵀ = matrix (quotientAdj T) := by
    ext a b
    simp [matrix,h a b]
  simp [realTemplateQuotient,realTemplateDiagonal,Matrix.transpose_mul,hs,Matrix.mul_assoc]

theorem realTemplateQuotient_entry_continuous {r : ℕ} (T : Template r) (i j : Classes T) :
    Continuous (fun t : ℝ => realTemplateQuotient T t i j) := by
  simp only [realTemplateQuotient,realTemplateDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact (Real.continuous_sqrt.comp (affineMultiplicity T i).continuous).mul continuous_const |>.mul
    (Real.continuous_sqrt.comp (affineMultiplicity T j).continuous)

theorem realTemplateQuotient_charpoly {r : ℕ} (T : Template r) (t : ℝ)
    (ht : ∀ i, 0 < (affineMultiplicity T i).eval t) :
    (realTemplateQuotient T t).charpoly =
      (affineTemplateMatrix T).charpoly.map (Polynomial.evalRingHom t) := by
  let a (i : Classes T) := Real.sqrt ((affineMultiplicity T i).eval t)
  let D := Matrix.diagonal a
  let E := Matrix.diagonal (fun i => (a i)⁻¹)
  let H := matrix (quotientAdj T)
  have hED : E*D=1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (ht i)).ne'
  have hDE : D*E=1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (ht i)).ne'
  have hsq : D*D=Matrix.diagonal (fun i => (affineMultiplicity T i).eval t) := by
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact Real.mul_self_sqrt (ht i).le
  have hmap : (affineTemplateMatrix T).map (Polynomial.evalRingHom t) = H*(D*D) := by
    unfold affineTemplateMatrix
    rw [Matrix.map_mul,hsq]
    congr 1
    · ext i j
      simp [H]
    · ext i j
      by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  have hconj : realTemplateQuotient T t = D*(H*(D*D))*E := by
    change D*H*D = _
    calc
      _ = D*(H*(D*(D*E))) := by rw [hDE,Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  rw [hconj,charpoly_conjugate_finite _ _ _ hDE,← hmap,Matrix.charpoly_map]

noncomputable def realTemplateEigenvalue {r : ℕ} (T : Template r) (i : ℕ) (t : ℝ) : ℝ :=
  (orderedMatrixEigenvalues (realTemplateQuotient_hermitian T t))[i]!

theorem realTemplateEigenvalue_continuous {r : ℕ} (T : Template r) (i : ℕ)
    (hi : i < Fintype.card (Classes T)) :
    Continuous (realTemplateEigenvalue T i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have he (a b : Classes T) : Tendsto (fun x =>
      realTemplateQuotient T x a b - realTemplateQuotient T t a b) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using ((realTemplateQuotient_entry_continuous T a b).continuousAt.tendsto).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => realTemplateQuotient T t a b) (𝓝 t) _)
  have h := tendsto_orderedMatrixEigenvalue_sub (𝓝 t) (fun _ => realTemplateQuotient T t)
    (realTemplateQuotient T) (fun _ => realTemplateQuotient_hermitian T t)
    (realTemplateQuotient_hermitian T) he i hi
  have hh := h.add (tendsto_const_nhds (x := realTemplateEigenvalue T i t))
  change Tendsto (realTemplateEigenvalue T i) (𝓝 t) _
  simpa only [realTemplateEigenvalue,sub_add_cancel,zero_add] using hh

theorem realTemplateEigenvalue_integral {r : ℕ} (T : Template r) (i : ℕ)
    (hi : i < Fintype.card (Classes T)) {B : ℝ}
    (hB : ∀ t : Set.Ioi B, ∀ j, 0 < (affineMultiplicity T j).eval t.val) :
    IsIntegral (Polynomial ℝ) (fun t : Set.Ioi B => realTemplateEigenvalue T i t.val) := by
  apply integral_curve_of_monic_relation _ (affineTemplateMatrix T).charpoly (Matrix.charpoly_monic _)
  intro t
  rw [evalPlane,eval₂_eq_eval_map,← realTemplateQuotient_charpoly T t.val (hB t)]
  rw [← orderedMatrixEigenvalues_charpoly (realTemplateQuotient_hermitian T t.val),
    rootProduct_eval_eq_zero_iff]
  have hi' : i < (orderedMatrixEigenvalues (realTemplateQuotient_hermitian T t.val)).length := by
    rw [orderedMatrixEigenvalues_length]; exact hi
  rw [realTemplateEigenvalue,getElem!_pos _ i hi']
  exact List.getElem_mem hi'

inductive SpectralCostKind where
  | absolute | squared

def SpectralCostKind.eval : SpectralCostKind → ℝ → ℝ
  | .absolute => fun x => |x|
  | .squared => fun x => x^2

theorem SpectralCostKind.eval_continuous (p : SpectralCostKind) :
    Continuous p.eval := by cases p; exact continuous_abs; exact continuous_id.pow 2

theorem SpectralCostKind.eval_zero (p : SpectralCostKind) :
    p.eval 0 = 0 := by cases p <;> norm_num [SpectralCostKind.eval]

theorem SpectralCostKind.eval_curve_integral {B : ℝ} (p : SpectralCostKind)
    (f : Curve B) (hf : IsIntegral (Polynomial ℝ) f) :
    IsIntegral (Polynomial ℝ) (fun t : Set.Ioi B => p.eval (f t)) := by
  cases p
  · exact integral_curve_abs hf
  · exact hf.pow 2

noncomputable def referencePolynomial (r h i : ℕ) : Polynomial ℝ :=
  if i=0 then C ((r:ℝ)-1)*X else if i≤h then 0 else -X

noncomputable def realTemplateCost {r : ℕ} (T : Template r) (p : SpectralCostKind) (t : ℝ) : ℝ :=
  ∑ j : Fin (r+T.exc), p.eval (realTemplateEigenvalue T j.val t - (referencePolynomial r T.exc j.val).eval t)

theorem realTemplateCost_continuous {r : ℕ} (T : Template r) (p : SpectralCostKind) :
    Continuous (realTemplateCost T p) := by
  unfold realTemplateCost
  apply continuous_finset_sum
  intro i _
  exact p.eval_continuous.comp ((realTemplateEigenvalue_continuous T i.val (by simpa using i.isLt)).sub
    (referencePolynomial r T.exc i.val).continuous)

theorem realTemplateCost_integral {r : ℕ} (T : Template r) (p : SpectralCostKind) {B : ℝ}
    (hB : ∀ t : Set.Ioi B, ∀ j, 0 < (affineMultiplicity T j).eval t.val) :
    IsIntegral (Polynomial ℝ) (fun t : Set.Ioi B => realTemplateCost T p t.val) := by
  unfold realTemplateCost
  let f (i : Fin (r+T.exc)) : Curve B := fun t =>
    p.eval (realTemplateEigenvalue T i.val t.val - (referencePolynomial r T.exc i.val).eval t.val)
  have he : (fun t : Set.Ioi B => ∑ i, f i t) = ∑ i, f i := by
    funext t
    rw [Finset.sum_apply]
  change IsIntegral (Polynomial ℝ) (fun t : Set.Ioi B => ∑ i, f i t)
  rw [he]
  apply IsIntegral.sum
  intro i _
  apply p.eval_curve_integral
  exact (realTemplateEigenvalue_integral T i.val (by simpa using i.isLt) hB).sub
    (isIntegral_algebraMap (x := referencePolynomial r T.exc i.val))

theorem referencePolynomial_matches {r h n : ℕ} (hr : 0 < r) (i : Fin (r+h)) :
    (referencePolynomial r h i.val).eval (n:ℝ) = (quotientReference r h n)[i.val]! := by
  by_cases h0 : (i:ℕ)=0
  · simp [referencePolynomial,quotientReference,h0,List.getElem!_cons_zero]
  · by_cases hh : (i:ℕ) ≤ h
    · have hpos : 0 < (i:ℕ) := by omega
      let j := (i:ℕ)-1
      have hj : i.val = j+1 := by omega
      unfold referencePolynomial quotientReference
      simp only [if_neg h0,if_pos hh,Polynomial.eval_zero]
      rw [hj,List.getElem!_cons_succ]
      have hjh : j < h := by omega
      rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · let j := (i:ℕ)-h-1
      have hj : i.val = h+1+j := by omega
      have hj' : j < r-1 := by have := i.isLt; omega
      simp only [referencePolynomial,if_neg h0,if_neg hh,Polynomial.eval_neg,Polynomial.eval_X]
      rw [hj,quotientReference_getElem!_tail hj']

theorem realTemplateQuotient_matches {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) :
    realTemplateQuotient T (n:ℝ) = exactQuotient T n := by
  have h : realTemplateDiagonal T (n:ℝ) = Matrix.diagonal (multiplicityRoot T n) := by
    unfold realTemplateDiagonal
    apply congrArg Matrix.diagonal
    funext i
    cases i with
    | inr j => simp [affineMultiplicity,multiplicityRoot,mult]
    | inl i =>
      have hh := hn i
      unfold partSize at hh
      have hp : 0 ≤ (n:ℤ)+T.offset i := by omega
      have hcast := congrArg (fun a : ℤ => (a:ℝ)) (Int.toNat_of_nonneg hp)
      simp only [Int.cast_natCast,Int.cast_add] at hcast
      simp only [affineMultiplicity,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
        multiplicityRoot,mult,partSize]
      rw [hcast]
  simp [realTemplateQuotient,exactQuotient,h]

theorem realTemplateCost_matches {r : ℕ} (hr : 2 ≤ r) (T : Template r) (p : SpectralCostKind) :
    ∀ᶠ n : ℕ in atTop, realTemplateCost T p (n:ℝ) =
      spectralCost p.eval (templateRoots T n) (balancedRoots r n) := by
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  have hr0 : 0 < r := by omega
  filter_upwards [eventually_ge_atTop n₀,template_spectralCost_eventually_eq_quotient hr T _ p.eval_zero]
    with n hn he
  rw [he,spectralCost_eq_fin _ _ _ (quotientRoots_length T n) (quotientReference_length hr0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [referencePolynomial_matches hr0 i]
  have h := orderedMatrixEigenvalues_eq_of_charpoly (realTemplateQuotient_hermitian T (n:ℝ))
    (exactQuotient_hermitian T n) (congrArg Matrix.charpoly (realTemplateQuotient_matches T (hn₀ n hn)))
  simp [realTemplateEigenvalue,quotientRoots,h]

theorem realTemplateCost_eventual_order {r : ℕ} (hr : 2 ≤ r) (T U : Template r)
    (p : SpectralCostKind) :
    let f (n : ℕ) := spectralCost p.eval (templateRoots T n) (balancedRoots r n)
    let g (n : ℕ) := spectralCost p.eval (templateRoots U n) (balancedRoots r n)
    (∀ᶠ n in atTop, f n = g n) ∨ (∀ᶠ n in atTop, f n < g n) ∨ (∀ᶠ n in atTop, g n < f n) := by
  dsimp only
  let B := (∑ i, |(T.offset i:ℝ)|) + (∑ i, |(U.offset i:ℝ)|)
  have hB (S : Template r) (hS : S=T ∨ S=U) (t : Set.Ioi B) (j : Classes S) :
      0 < (affineMultiplicity S j).eval t.val := by
    cases j with
    | inr j => simp [affineMultiplicity]
    | inl j =>
      have hle : |(S.offset j:ℝ)| ≤ ∑ i, |(S.offset i:ℝ)| :=
        Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (S.offset i:ℝ)) (Finset.mem_univ j)
      have ht : B < t.val := t.property
      have hT := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (T.offset i:ℝ))
      have hU := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (U.offset i:ℝ))
      simp only [affineMultiplicity,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
      have hj := neg_abs_le (S.offset j:ℝ)
      rcases hS with rfl | rfl <;>
        dsimp [B] at ht <;> linarith only [hle,ht,hT,hU,hj]
  let v : Curve B := fun t => realTemplateCost T p t.val - realTemplateCost U p t.val
  have hv : Continuous v := ((realTemplateCost_continuous T p).comp continuous_subtype_val).sub
    ((realTemplateCost_continuous U p).comp continuous_subtype_val)
  have hi : IsIntegral (Polynomial ℝ) v :=
    (realTemplateCost_integral T p (hB T (Or.inl rfl))).sub
      (realTemplateCost_integral U p (hB U (Or.inr rfl)))
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, extendCurve v (n:ℝ) =
      spectralCost p.eval (templateRoots T n) (balancedRoots r n) -
        spectralCost p.eval (templateRoots U n) (balancedRoots r n) := by
    filter_upwards [hcast.eventually (eventually_gt_atTop B),realTemplateCost_matches hr T p,
      realTemplateCost_matches hr U p] with n hn hT hU
    rw [extendCurve_eq v hn]
    change realTemplateCost T p (n:ℝ) - realTemplateCost U p (n:ℝ) = _
    rw [hT,hU]
  rcases integral_curve_eventually_sign hv hi with h | h | h
  · left
    filter_upwards [hcast.eventually h,he] with n hn hh
    exact sub_eq_zero.1 (hh.symm.trans hn)
  · right; left
    filter_upwards [hcast.eventually h,he] with n hn hh
    rwa [hh,sub_neg] at hn
  · right; right
    filter_upwards [hcast.eventually h,he] with n hn hh
    rwa [hh,sub_pos] at hn

end MultipartiteRigidityLean
