import UnifiedSpectralRigidityLean.V05.JointTwoScaleRate
import UnifiedSpectralRigidityLean.V05.JointUniformWeyl
import UnifiedSpectralRigidityLean.V05.JointMassBounds

/-! Final cost transfer for the joint limit. All multiplicities and both
original graph objectives are retained. Only the common quantitative
spectral matching is an analytic obligation. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial Filter
open scoped BigOperators Matrix Topology
noncomputable section

abbrev activeRealT {r : ℕ} (T : Template r) := restrictMatrix (activeParts T) (realJointT T)

def realJointS {r : ℕ} (T : Template r) : Matrix (Fin T.exc) (Fin T.exc) ℝ :=
  fun x y => (jointS T x y : ℝ)

theorem realJointT_hermitian {r : ℕ} (T : Template r) : (realJointT T).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  ext i j
  change (jointT T j i:ℝ)=(jointT T i j:ℝ)
  exact_mod_cast jointT_symm T j i

theorem realJointS_hermitian {r : ℕ} (T : Template r) : (realJointS T).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  ext i j
  change (jointS T j i:ℝ)=(jointS T i j:ℝ)
  exact_mod_cast jointS_symm T j i

theorem activeRealT_hermitian {r : ℕ} (T : Template r) : (activeRealT T).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  ext i j
  change (jointT T j.val i.val:ℝ)=(jointT T i.val j.val:ℝ)
  exact_mod_cast jointT_symm T j.val i.val

theorem activeNegT_hermitian {r : ℕ} (T : Template r) : (-activeRealT T).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  rw [Matrix.transpose_neg,(real_isHermitian_iff_transpose _).1 (activeRealT_hermitian T)]

/-- Equality of the real-rooted characteristic polynomials yields a
permutation, even if either list is not sorted. -/
theorem rootProduct_perm {xs ys : List ℝ} (h : rootProduct xs=rootProduct ys) : xs.Perm ys := by
  have hm : (xs : Multiset ℝ)=(ys : Multiset ℝ) := by
    simpa only [rootProduct_roots] using congrArg Polynomial.roots h
  exact Multiset.coe_eq_coe.mp hm

/-- Negation reverses the signs of the eigenvalues, with multiplicities.
The proof uses orthogonal diagonalization rather than an ordering claim. -/
theorem negative_eigenlist_perm {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (hN : (-A).IsHermitian) :
    (orderedMatrixEigenvalues hN).Perm ((orderedMatrixEigenvalues hA).map Neg.neg) := by
  classical
  obtain ⟨U,hU,_,hdiag⟩ := real_orthogonal_eigenbasis hA
  let d : I → ℝ := fun i => -hA.eigenvalues i
  have he : -A=U*Matrix.diagonal d*Uᵀ := by
    rw [hdiag]
    have hd : Matrix.diagonal d = -Matrix.diagonal hA.eigenvalues := by
      ext i j; by_cases hij : i=j <;> simp [d,Matrix.diagonal_apply,hij]
    rw [hd,Matrix.mul_neg,Matrix.neg_mul]
  have hc : (-A).charpoly=(Matrix.diagonal d).charpoly := by
    rw [he,charpoly_conjugate_finite _ _ _ hU]
  apply rootProduct_perm
  rw [orderedMatrixEigenvalues_charpoly,hc]
  let E := Fintype.equivFin I
  let a : List ℝ := List.ofFn (fun i => hA.eigenvalues (E.symm i))
  have hp : (orderedMatrixEigenvalues hA).Perm a := List.perm_insertionSort _ _
  have hprod := ((hp.map Neg.neg).map (fun x : ℝ => X-C x)).prod_eq
  change rootProduct ((orderedMatrixEigenvalues hA).map Neg.neg)=rootProduct (a.map Neg.neg) at hprod
  rw [hprod]
  have hm : (Matrix.diagonal d).charmatrix = Matrix.diagonal (fun i => X-C (d i)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.charmatrix_apply]
    · simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,h]
  rw [Matrix.charpoly,hm,Matrix.det_diagonal]
  simp only [rootProduct,a,List.map_ofFn,Fin.prod_ofFn,Function.comp_apply,d]
  symm
  exact Fintype.prod_equiv E.symm _ _ (fun _ => rfl)

/-- The eigenvalues of the entire T block are the active eigenvalues and
exactly r-m zeros; this is an equality of multisets, not a bound. -/
theorem jointT_eigenlist_padding {r : ℕ} (T : Template r) (us : List ℝ)
    (hu : IsIntBlockSpectrum (jointT T) us) :
    us.Perm ((orderedMatrixEigenvalues (activeRealT_hermitian T)) ++
      List.replicate (r-(activeParts T).card) 0) := by
  apply rootProduct_perm
  change rootProduct us=(rootProduct (orderedMatrixEigenvalues (activeRealT_hermitian T) ++ _))
  rw [rootProduct_append,rootProduct_replicate_zero,orderedMatrixEigenvalues_charpoly]
  have he : rootProduct us=(realJointT T).charpoly := hu.2.2
  rw [he,jointT_restrict_charpoly,mul_comm]

theorem jointS_eigenlist_eq {r : ℕ} (T : Template r) (vs : List ℝ)
    (hv : IsIntBlockSpectrum (jointS T) vs) :
    vs=orderedMatrixEigenvalues (realJointS_hermitian T) := by
  apply ordered_roots_unique hv.2.1 (orderedMatrixEigenvalues_sorted _)
  rw [orderedMatrixEigenvalues_charpoly]
  exact hv.2.2

/-- These are the exact bounded corrections, excluding the zero padding.
The negative block is ordered using -T, as required for descending
adjacency eigenvalues. -/
def jointMid {r : ℕ} (T : Template r) : List ℝ := orderedMatrixEigenvalues (realJointS_hermitian T)
def jointNeg {r : ℕ} (T : Template r) : List ℝ := orderedMatrixEigenvalues (activeNegT_hermitian T)
def jointReference (r n h m : ℕ) : List ℝ :=
  (((r:ℝ)-1)*(n:ℝ)) :: (List.replicate h 0 ++ List.replicate m (-(n:ℝ)))
def jointModelList {r : ℕ} (T : Template r) (n : ℕ) : List ℝ :=
  ((((r:ℝ)-1)*(n:ℝ))-(sparseCount T:ℝ)) ::
    (jointMid T ++ (jointNeg T).map (fun z => z-(n:ℝ)))

theorem jointMid_length {r : ℕ} (T : Template r) : (jointMid T).length=T.exc := by
  simp [jointMid,orderedMatrixEigenvalues_length]

theorem jointNeg_length {r : ℕ} (T : Template r) : (jointNeg T).length=(activeParts T).card := by
  simp [jointNeg,orderedMatrixEigenvalues_length,Active,Fintype.card_coe]

theorem jointModelList_length {r : ℕ} (T : Template r) (n : ℕ) :
    (jointModelList T n).length=(jointReference r n T.exc (activeParts T).card).length := by
  simp [jointModelList,jointReference,jointMid_length,jointNeg_length]

theorem sparseCount_nonneg_real {r : ℕ} (T : Template r) : 0≤(sparseCount T:ℝ) := by
  have h : 0≤sparseCount T := by
    unfold sparseCount
    apply Finset.sum_nonneg
    intro x _
    cases hx : dense T x <;> simp [flag,hx]
  exact_mod_cast h

/-- Both even cost functions are unaffected by zero padding and negation. -/
theorem jointNeg_map_sum {r : ℕ} (T : Template r) (us : List ℝ)
    (hu : IsIntBlockSpectrum (jointT T) us) (f : ℝ → ℝ)
    (hf : f 0=0) (heven : ∀ x, f (-x)=f x) :
    ((jointNeg T).map f).sum=(us.map f).sum := by
  have hp := negative_eigenlist_perm (activeRealT_hermitian T) (activeNegT_hermitian T)
  have h₁ := (hp.map f).sum_eq
  have h₂ := ((jointT_eigenlist_padding T us hu).map f).sum_eq
  change ((jointNeg T).map f).sum = _ at h₁
  rw [h₁,h₂]
  simp [List.map_map,Function.comp_def,heven,hf]

/-- The model cost is evaluated before sorting, with the three prescribed
reference clusters. Later separation makes this the ordered spectral cost. -/
theorem jointModel_cost {r : ℕ} (T : Template r) (n : ℕ) (f : ℝ → ℝ)
    (us vs : List ℝ) (hu : IsIntBlockSpectrum (jointT T) us)
    (hv : IsIntBlockSpectrum (jointS T) vs) (hf : f 0=0) (heven : ∀ x, f (-x)=f x) :
    spectralCost f (jointModelList T n) (jointReference r n T.exc (activeParts T).card) =
      f (sparseCount T:ℝ)+(us.map f).sum+(vs.map f).sum := by
  let a := (((r:ℝ)-1)*(n:ℝ))-(sparseCount T:ℝ)
  let m := jointMid T
  let d := (jointNeg T).map (fun z => z-(n:ℝ))
  have hm : m.length=T.exc := jointMid_length T
  have hd : d.length=(activeParts T).card := by simp [d,jointNeg_length]
  have h := cost_three_blocks f a (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ)) m d
  rw [hm,hd] at h
  change spectralCost f (jointModelList T n) (jointReference r n T.exc (activeParts T).card)=_ at h
  rw [h]
  have ha : a-(((r:ℝ)-1)*(n:ℝ))=-(sparseCount T:ℝ) := by dsimp [a]; ring
  rw [ha,heven]
  have hds : (d.map (fun x => f (x-(-(n:ℝ))))).sum=((jointNeg T).map f).sum := by
    simp [d,List.map_map,Function.comp_def]
  rw [hds,jointNeg_map_sum T us hu f hf heven]
  have hms : m=vs := (jointS_eigenlist_eq T vs hv).symm
  rw [hms]
  ring

theorem intBlockSpectrum_exists {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j=A j i) : ∃ xs, IsIntBlockSpectrum A xs := by
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j => (A i j:ℝ)
  have hB : B.IsHermitian := by
    apply (real_isHermitian_iff_transpose _).2
    ext i j
    change (A j i:ℝ)=(A i j:ℝ)
    exact_mod_cast hs j i
  exact ⟨orderedMatrixEigenvalues hB,by simp [orderedMatrixEigenvalues_length],
    orderedMatrixEigenvalues_sorted hB,orderedMatrixEigenvalues_charpoly hB⟩

theorem jointModel_sqCost {r : ℕ} (T : Template r) (n : ℕ) :
    sqL2 (jointModelList T n) (jointReference r n T.exc (activeParts T).card)=(jointCost T:ℝ) := by
  obtain ⟨us,hu⟩ := intBlockSpectrum_exists (jointT T) (jointT_symm T)
  obtain ⟨vs,hv⟩ := intBlockSpectrum_exists (jointS T) (jointS_symm T)
  change spectralCost (fun x : ℝ => x^2) _ _ = _
  rw [jointModel_cost T n (fun x : ℝ => x^2) us vs hu hv (by norm_num) (fun x => neg_sq x),
    intBlock_square_sum _ (jointT_symm T) us hu,intBlock_square_sum _ (jointS_symm T) vs hv]
  simp [jointCost,Int.cast_add,Int.cast_pow]

theorem jointModel_l1Cost {r : ℕ} (T : Template r) (n : ℕ) (us vs : List ℝ)
    (hu : IsIntBlockSpectrum (jointT T) us) (hv : IsIntBlockSpectrum (jointS T) vs) :
    l1 (jointModelList T n) (jointReference r n T.exc (activeParts T).card)=
      (sparseCount T:ℝ)+(us.map abs).sum+(vs.map abs).sum := by
  change spectralCost abs _ _ = _
  rw [jointModel_cost T n abs us vs hu hv abs_zero abs_neg,abs_of_nonneg (sparseCount_nonneg_real T)]

/-- Exact data required from the analytic approximation. The actual list
comes from the compressed quotient, not an arbitrary list of corrections. -/
structure JointMatched {r : ℕ} (T : Template r) (n : ℕ)
    (hi : ∃ a : Fin r, a ∉ activeParts T) (e M : ℝ) where
  a : ℝ
  mid : List ℝ
  neg : List ℝ
  hm : mid.length=T.exc
  hd : neg.length=(activeParts T).card
  ha : 0≤a
  htop : ∀ x ∈ mid++neg, x≤a
  hmid : ∀ x ∈ mid, -(n:ℝ)/2<x
  hneg : ∀ x ∈ neg, x≤ -(n:ℝ)/2
  hroot : rootProduct (a::(mid++neg))=(compressedQ T n hi).charpoly
  hclose : ∀ i < (jointReference r n T.exc (activeParts T).card).length,
    |(a::(mid++neg))[i]!-(jointModelList T n)[i]!|≤e ∧
    |(jointModelList T n)[i]!-(jointReference r n T.exc (activeParts T).card)[i]!|≤M

def jointActualList {r : ℕ} {T : Template r} {n : ℕ}
    {hi : ∃ a : Fin r, a ∉ activeParts T} {e M : ℝ} (P : JointMatched T n hi e M) : List ℝ :=
  P.a :: (P.mid ++ P.neg)

theorem jointActualList_length {r : ℕ} {T : Template r} {n : ℕ}
    {hi : ∃ a : Fin r, a ∉ activeParts T} {e M : ℝ} (P : JointMatched T n hi e M) :
    (jointActualList P).length=(jointReference r n T.exc (activeParts T).card).length := by
  simp [jointActualList,jointReference,P.hm,P.hd]

/-- Exact agreement with the original graph, including its many zero and
-n eigenvalues. -/
theorem jointActual_cost {r n : ℕ} (T : Template r) (hr : 0<r) (hn : 0<n)
    (hp : ∀ i, 0<partSize T n i) (hi : ∃ a : Fin r, a ∉ activeParts T)
    (xs ys : List ℝ) (hx : IsSpectrum (graph T n) xs) (hy : IsSpectrum (balanced r n) ys)
    {e M : ℝ} (P : JointMatched T n hi e M) (f : ℝ → ℝ) (hf : f 0=0) :
    spectralCost f xs ys=spectralCost f (jointActualList P)
      (jointReference r n T.exc (activeParts T).card) := by
  rw [compressed_graph_cost hr hn T hp hi xs ys hx hy P.a P.mid P.neg P.hm P.hd P.ha
    P.htop P.hmid P.hneg P.hroot f hf]
  have h := cost_three_blocks f P.a (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ)) P.mid P.neg
  rw [P.hm,P.hd] at h
  exact (by simpa [jointActualList,jointReference,sub_neg_eq_add] using h.symm)

/-- Quantitative error transfer from a single common matching to both
objectives. The bound depends only on the active dimension, not rn. -/
theorem jointMatched_errors {r n : ℕ} (T : Template r) (C : ℕ) (hb : BoundedJoint C T)
    (hr : 0<r) (hn : 0<n) (hp : ∀ i, 0<partSize T n i)
    (hi : ∃ a : Fin r, a ∉ activeParts T) (xs ys : List ℝ)
    (hx : IsSpectrum (graph T n) xs) (hy : IsSpectrum (balanced r n) ys)
    {e M : ℝ} (he : 0≤e) (hM : 0≤M) (P : JointMatched T n hi e M) :
    |l1 xs ys-l1 (jointModelList T n) (jointReference r n T.exc (activeParts T).card)|≤
        ((C*C+2*C+1:ℕ):ℝ)*e ∧
    |sqL2 xs ys-(jointCost T:ℝ)|≤((C*C+2*C+1:ℕ):ℝ)*e*(2*M+e) := by
  let ref := jointReference r n T.exc (activeParts T).card
  let a := jointActualList P
  let b := jointModelList T n
  let x (i : Fin ref.length) := a[i.val]! - ref[i.val]!
  let y (i : Fin ref.length) := b[i.val]! - ref[i.val]!
  have ha : a.length=ref.length := jointActualList_length P
  have hbl : b.length=ref.length := jointModelList_length T n
  have hc : ∀ i : Fin ref.length, |x i-y i|≤e ∧ |y i|≤M := by
    intro i
    have h := P.hclose i.val i.isLt
    change |a[i.val]! - ref[i.val]!-(b[i.val]! - ref[i.val]!)|≤e ∧ _
    rw [show a[i.val]! - ref[i.val]!-(b[i.val]! - ref[i.val]!)=a[i.val]!-b[i.val]! by ring]
    exact h
  have hdim : ref.length≤C*C+2*C+1 := by
    have h := activeParts_card_le T hb
    have hh := hb.1
    simp [ref,jointReference]
    omega
  have hdimR : (Fintype.card (Fin ref.length):ℝ)≤((C*C+2*C+1:ℕ):ℝ) := by
    simp only [Fintype.card_fin]
    exact_mod_cast hdim
  have hcost1 := jointActual_cost T hr hn hp hi xs ys hx hy P abs abs_zero
  have hcost2 := jointActual_cost T hr hn hp hi xs ys hx hy P (fun z => z^2) (by norm_num)
  change l1 xs ys=l1 a ref at hcost1
  change sqL2 xs ys=sqL2 a ref at hcost2
  have h1 := paired_l1_error x y e (fun i => (hc i).1)
  have h2 := paired_sq_error x y e M he hM hc
  have h1' : |l1 a ref-l1 b ref|≤((C*C+2*C+1:ℕ):ℝ)*e := by
    change |spectralCost abs a ref-spectralCost abs b ref|≤_
    rw [spectralCost_eq_fin abs _ _ ha rfl,spectralCost_eq_fin abs _ _ hbl rfl]
    exact h1.trans (mul_le_mul_of_nonneg_right hdimR he)
  have h2' : |sqL2 a ref-sqL2 b ref|≤((C*C+2*C+1:ℕ):ℝ)*e*(2*M+e) := by
    change |spectralCost (fun z : ℝ => z^2) a ref-spectralCost (fun z : ℝ => z^2) b ref|≤_
    rw [spectralCost_eq_fin _ _ _ ha rfl,spectralCost_eq_fin _ _ _ hbl rfl]
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdimR he) (by positivity))
  constructor
  · rw [hcost1]; exact h1'
  · rw [hcost2,← jointModel_sqCost T n]; exact h2'

/-- The sole common remaining spectral assertion. It is strictly more
informative than a squared-cost limit: it supplies a matched cluster list
and one vanishing error for all corrections. -/
def JointMatchingStatement : Prop :=
  ∀ (C : ℕ) (r n : ℕ → ℕ), Tendsto r atTop atTop → Tendsto n atTop atTop →
    ∀ (T : ∀ k, Template (r k)),
      (∀ᶠ k in atTop, BoundedJoint C (T k) ∧ (∀ i, 0<partSize (T k) (n k) i)) →
      ∃ (M : ℝ) (e : ℕ → ℝ), 0≤M ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, 0≤e k ∧ ∃ hi : ∃ a : Fin (r k), a ∉ activeParts (T k),
          Nonempty (JointMatched (T k) (n k) hi (e k) M)

/-- The original squared limit is a consequence of the common matching,
with its original quantifiers unchanged. -/
theorem joint_sq_limit_of_matching (matchProof : JointMatchingStatement) : JointSqLimitStatement := by
  intro C r n hr hn T xs ys h
  obtain ⟨M,e,hM,he,hm⟩ := matchProof C r n hr hn T (h.mono fun k hk => ⟨hk.1,hk.2.1⟩)
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  have hrate : Tendsto (fun k => B*e k*(2*M+e k)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := B)).mul he).mul ((tendsto_const_nhds (x := 2*M)).add he)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hrate
  filter_upwards [h,hm,(tendsto_atTop.mp hr 1),(tendsto_atTop.mp hn 1)] with k hk hmk hrk hnk
  obtain ⟨hek,hi,⟨P⟩⟩ := hmk
  rw [Real.norm_eq_abs]
  exact (jointMatched_errors (T k) C hk.1 (by omega) (by omega) hk.2.1 hi (xs k) (ys k)
    hk.2.2.1 hk.2.2.2 hek hM P).2

/-- The original Manhattan limit follows from exactly the same matching;
no inference from convergence of squared norms alone is used. -/
theorem joint_l1_limit_of_matching (matchProof : JointMatchingStatement) : JointL1LimitStatement := by
  intro C r n hr hn T xs ys us vs h
  obtain ⟨M,e,hM,he,hm⟩ := matchProof C r n hr hn T (h.mono fun k hk => ⟨hk.1,hk.2.1⟩)
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  have hrate : Tendsto (fun k => B*e k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hrate
  filter_upwards [h,hm,(tendsto_atTop.mp hr 1),(tendsto_atTop.mp hn 1)] with k hk hmk hrk hnk
  obtain ⟨hek,hi,⟨P⟩⟩ := hmk
  have hh := (jointMatched_errors (T k) C hk.1 (by omega) (by omega) hk.2.1 hi (xs k) (ys k)
    hk.2.2.1 hk.2.2.2.1 hek hM P).1
  rw [jointModel_l1Cost (T k) (n k) (us k) (vs k) hk.2.2.2.2.1 hk.2.2.2.2.2] at hh
  rw [Real.norm_eq_abs]
  exact hh

end
end UnifiedSpectralRigidityLean.V05
