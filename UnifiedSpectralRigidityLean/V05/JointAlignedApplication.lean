import UnifiedSpectralRigidityLean.V05.JointLimitAssembly
import UnifiedSpectralRigidityLean.V05.JointAlignedEstimates

/-! Instantiation of the alignment on the actual compressed graph. All
normalizations are performed before taking estimates. In particular the
large rank-one core term is never approximated entrywise. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section

abbrev AlignedIndex {r : ℕ} (T : Template r) := Fin 1 ⊕ (Active T ⊕ Fin T.exc)

def alignedEquiv {r : ℕ} (T : Template r) : JointIndex T ≃ AlignedIndex T where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr _) => .inl 0
    | .inr x => .inr (.inr x)
  invFun
    | .inl _ => .inl (.inr ())
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr x) => .inr x
  left_inv := by
    rintro ((i|i)|x)
    · rfl
    · cases i; rfl
    · rfl
  right_inv := by
    rintro (i|(i|x))
    · have h : i=0 := Subsingleton.elim _ _
      subst i; rfl
    · rfl
    · rfl

def jointUnit {r : ℕ} (T : Template r) (n : ℕ) := normalizedColumn (compressedMassRoot T n)
def jointAlign {r : ℕ} (T : Template r) (n : ℕ) := aggregateAlign (jointUnit T n)
def jointMass {r : ℕ} (T : Template r) (n : ℕ) := columnMass (compressedMassRoot T n)
def jointL {r : ℕ} (T : Template r) (n : ℕ) := jointMass T n - (n:ℝ)
def jointRotOffset {r : ℕ} (T : Template r) (n : ℕ) :=
  alignedOffset (jointUnit T n) (fun i : Active T => (T.offset i.val:ℝ))
def jointRotSparse {r : ℕ} (T : Template r) (n : ℕ) :=
  (jointAlign T n)ᵀ * (massDiagonal T n * compressedSigned T)
def jointD {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Active T) (Active T) ℝ :=
  fun i j => -jointRotOffset T n (.inl i) (.inl j)
def jointB {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Fin 1) (Fin T.exc) ℝ :=
  fun i j => Real.sqrt (jointMass T n)*denseRow T i j + jointRotSparse T n (.inr ()) j
def jointR {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Active T) (Fin T.exc) ℝ :=
  fun i j => jointRotSparse T n (.inl i) j

def jointRotation {r : ℕ} (T : Template r) (n : ℕ) : Matrix (JointIndex T) (JointIndex T) ℝ :=
  diagonalBlocks (jointAlign T n) (1 : Matrix (Fin T.exc) (Fin T.exc) ℝ)
def jointAlignedQ {r : ℕ} (T : Template r) (n : ℕ) (hi : ∃ a : Fin r, a ∉ activeParts T) :
    Matrix (AlignedIndex T) (AlignedIndex T) ℝ :=
  Matrix.reindex (alignedEquiv T) (alignedEquiv T) ((jointRotation T n)ᵀ*compressedQ T n hi*jointRotation T n)
def jointBaseQ {r : ℕ} (T : Template r) (n : ℕ) : Matrix (AlignedIndex T) (AlignedIndex T) ℝ :=
  alignedTwoStage (jointL T n) (n:ℝ) (jointD T n) (jointB T n) (jointR T n) (matrix T.exceptional)

/-- Only the small aligned offset in the top row and column is omitted. -/
def jointAlignmentError {r : ℕ} (T : Template r) (n : ℕ) : Matrix (AlignedIndex T) (AlignedIndex T) ℝ
  | .inl _, .inl _ => -jointRotOffset T n (.inr ()) (.inr ())
  | .inl _, .inr (.inl j) => -jointRotOffset T n (.inr ()) (.inl j)
  | .inr (.inl i), .inl _ => -jointRotOffset T n (.inl i) (.inr ())
  | _, _ => 0

theorem jointUnit_aggregate_nonneg {r : ℕ} (T : Template r) (n : ℕ) : 0≤jointUnit T n (.inr ()) 0 := by
  simp only [jointUnit,normalizedColumn,Matrix.smul_apply,smul_eq_mul,compressedMassRoot]
  positivity

theorem jointAlign_orthogonal {r n : ℕ} (T : Template r) (hn : 0<n)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : (jointAlign T n)ᵀ*jointAlign T n=1 :=
  aggregateAlign_orthogonal _ (normalizedColumn_unit _ (compressedMass_pos T hn hi)) (jointUnit_aggregate_nonneg T n)

theorem jointRotation_orthogonal {r n : ℕ} (T : Template r) (hn : 0<n)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : (jointRotation T n)ᵀ*jointRotation T n=1 := by
  rw [jointRotation]
  simp only [diagonalBlocks,Matrix.fromBlocks_transpose,Matrix.transpose_one,Matrix.transpose_zero,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    jointAlign_orthogonal T hn hi,Matrix.one_mul]
  ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]

theorem jointRotOffset_symmetric {r : ℕ} (T : Template r) (n : ℕ) : (jointRotOffset T n)ᵀ=jointRotOffset T n := by
  simp [jointRotOffset,alignedOffset,Matrix.transpose_mul,Matrix.mul_assoc]

theorem jointD_symmetric {r : ℕ} (T : Template r) (n : ℕ) : (jointD T n)ᵀ=jointD T n := by
  ext i j
  have h := congrFun (congrFun (jointRotOffset_symmetric T n) (.inl i)) (.inl j)
  change -jointRotOffset T n (.inl j) (.inl i) = -jointRotOffset T n (.inl i) (.inl j)
  exact congrArg Neg.neg h

theorem jointAlignedQ_charpoly {r n : ℕ} (T : Template r) (hn : 0<n)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : (jointAlignedQ T n hi).charpoly=(compressedQ T n hi).charpoly := by
  unfold jointAlignedQ
  rw [Matrix.charpoly_reindex,charpoly_conjugate_finite _ _ _ (jointRotation_orthogonal T hn hi)]

/-- Actual aligned matrix equals the input of the two-stage theorem plus
one explicit residual, with no estimated multiple of n or rn. -/
theorem jointAlignedQ_eq {r n : ℕ} (T : Template r) (hn : 0<n)
    (hp : ∀ i, 0<partSize T n i) (hi : ∃ a : Fin r, a ∉ activeParts T) :
    jointAlignedQ T n hi=jointBaseQ T n+jointAlignmentError T n := by
  let d := compressedMassRoot T n
  let u := jointUnit T n
  let U := jointAlign T n
  let e := aggregateColumn (Active T)
  have hU : Uᵀ*U=1 := jointAlign_orthogonal T hn hi
  have he : U*e=u := aggregateAlign_apply _ (jointUnit_aggregate_nonneg T n)
  have hd : d=Real.sqrt (jointMass T n) • u := normalizedColumn_scale d (compressedMass_pos T hn hi)
  have ht : (jointRotation T n)ᵀ=diagonalBlocks Uᵀ (1 : Matrix (Fin T.exc) (Fin T.exc) ℝ) := by
    simp [jointRotation,diagonalBlocks,U,Matrix.fromBlocks_transpose]
  have hsq : (Real.sqrt (jointMass T n))^2=jointMass T n := Real.sq_sqrt (columnMass_nonneg d)
  have h := aligned_core_blocks d e u U (compressedOffset T) (massDiagonal T n)
    (denseRow T) (compressedSigned T) (matrix T.exceptional) (Real.sqrt (jointMass T n)) (n:ℝ) hU he hd
  unfold jointAlignedQ
  rw [ht,compressedQ_rank_one_blocks T hp hi]
  change Matrix.reindex _ _ (diagonalBlocks Uᵀ 1 *
    Matrix.fromBlocks (d*dᵀ-(n:ℝ) • 1-compressedOffset T)
      (d*denseRow T+massDiagonal T n*compressedSigned T)
      (d*denseRow T+massDiagonal T n*compressedSigned T)ᵀ (matrix T.exceptional) * diagonalBlocks U 1) = _
  rw [h,hsq]
  have hA : Uᵀ*compressedOffset T*U=jointRotOffset T n := rfl
  have hV : Uᵀ*massDiagonal T n*compressedSigned T=jointRotSparse T n := by
    simp [jointRotSparse,U,Matrix.mul_assoc]
  rw [hA,hV]
  -- Each block is checked after reindexing the single aggregate coordinate.
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  all_goals
    try have hi0 : i=(0:Fin 1) := Subsingleton.elim _ _
    try have hj0 : j=(0:Fin 1) := Subsingleton.elim _ _
    try subst i
    try subst j
    simp [Matrix.reindex,alignedEquiv,jointBaseQ,alignedTwoStage,diagonalBlocks,offDiagonalBlocks,
      rightRow,jointAlignmentError,jointL,jointB,jointR,jointD,e,aggregateColumn,
      U,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Fin.sum_univ_one,Matrix.add_apply,Matrix.sub_apply] <;> ring

/-- The actual aligned Q is symmetric. -/
theorem jointAlignedQ_hermitian {r n : ℕ} (T : Template r)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : (jointAlignedQ T n hi).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  let Q := (jointRotation T n)ᵀ*compressedQ T n hi*jointRotation T n
  have hQ : Qᵀ=Q := by
    simp [Q,Matrix.transpose_mul,Matrix.mul_assoc,(real_isHermitian_iff_transpose _).1 (compressedQ_hermitian T n hi)]
  ext i j
  change Q ((alignedEquiv T).symm j) ((alignedEquiv T).symm i)=Q ((alignedEquiv T).symm i) ((alignedEquiv T).symm j)
  exact congrFun (congrFun hQ _) _

theorem jointBaseQ_hermitian {r : ℕ} (T : Template r) (n : ℕ) : (jointBaseQ T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  have hH := matrix_symmetric T.exceptional T.exceptional_simple
  simp [jointBaseQ,alignedTwoStage,diagonalBlocks,offDiagonalBlocks,Matrix.transpose_add,
    Matrix.fromBlocks_transpose,Matrix.transpose_smul,jointD_symmetric T n,hH]

theorem jointAlignmentError_bound {r : ℕ} (T : Template r) (n : ℕ) (δ : ℝ)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ) :
    EntryBound (jointAlignmentError T n) (2*δ*(∑ i : Active T, |(T.offset i.val:ℝ)|)) := by
  let A := ∑ i : Active T, |(T.offset i.val:ℝ)|
  have hA : 0≤A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htop := alignedOffset_top_bound (jointUnit T n) (fun i : Active T => (T.offset i.val:ℝ))
    (jointUnit_aggregate_nonneg T n) δ hδ hu
  have hcross := alignedOffset_cross_bound (jointUnit T n) (fun i : Active T => (T.offset i.val:ℝ))
    (jointUnit_aggregate_nonneg T n) δ hδ hδ1 hu
  have htop' : |jointRotOffset T n (.inr ()) (.inr ())|≤2*δ*A := by
    apply htop.trans
    apply mul_le_mul_of_nonneg_right _ hA
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ1),hδ]
  have hsym (i j : JointCore T) : jointRotOffset T n i j=jointRotOffset T n j i :=
    congrFun (congrFun (jointRotOffset_symmetric T n) j) i
  rintro (i|(i|i)) (j|(j|j))
  all_goals simp only [jointAlignmentError,abs_neg,abs_zero]
  · exact htop'
  · exact hcross j
  · positivity
  · rw [hsym]; exact hcross i
  all_goals positivity

/-- Weyl removes the small cross term on the actual graph, before the two
Cayley stages. The dimension here is 1+m+h, never rn. -/
theorem jointAlignedQ_weyl {r n : ℕ} (T : Template r) (hn : 0<n)
    (hp : ∀ i, 0<partSize T n i) (hi : ∃ a : Fin r, a ∉ activeParts T)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ)
    (k : ℕ) (hk : k<Fintype.card (AlignedIndex T)) :
    |(orderedMatrixEigenvalues (compressedQ_hermitian T n hi))[k]!-
      (orderedMatrixEigenvalues (jointBaseQ_hermitian T n))[k]!|≤
      (Fintype.card (AlignedIndex T):ℝ)*(2*δ*(∑ i : Active T, |(T.offset i.val:ℝ)|)) := by
  have heq := orderedMatrixEigenvalues_eq_of_charpoly (jointAlignedQ_hermitian T hi)
    (compressedQ_hermitian T n hi) (jointAlignedQ_charpoly T hn hi)
  rw [← heq]
  apply orderedMatrixEigenvalue_abs_sub_le (jointBaseQ_hermitian T n) (jointAlignedQ_hermitian T hi)
    (by positivity) _ k hk
  intro i j
  rw [jointAlignedQ_eq T hn hp hi,Matrix.add_apply,add_sub_cancel_left]
  exact jointAlignmentError_bound T n δ hδ hδ1 hu i j

/-- Uniform coordinate estimate derived from the actual mass bound. -/
theorem jointUnit_active_bound {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hnC : C≤n) (hi : ∃ a : Fin r, a ∉ activeParts T) (a : Active T) :
    |jointUnit T n (.inl a) 0|≤Real.sqrt (2/((r-(activeParts T).card:ℕ):ℝ)) := by
  have h := normalized_active_sq_bound T hb hn hnC hi a
  have hs : 0≤(2:ℝ)/((r-(activeParts T).card:ℕ):ℝ) := by positivity
  exact Real.le_sqrt_of_sq_le (by simpa [jointUnit,sq_abs] using h)

/-- Exact top scalar and its lower bound (r-m-1)n. -/
theorem jointL_exact {r n : ℕ} (T : Template r) (hp : ∀ i, 0<partSize T n i) :
    jointL T n=((r:ℝ)-1)*(n:ℝ)-(T.exc:ℝ) := by
  unfold jointL jointMass
  rw [compressedMass_total T hp]
  ring

theorem jointL_lower {r n : ℕ} (T : Template r) :
    (((r-(activeParts T).card:ℕ):ℝ)-1)*(n:ℝ)≤jointL T n := by
  unfold jointL jointMass
  linarith only [compressedMass_lower (n:=n) T]

/-- Gram-matrix errors are controlled by the number of active terms, not
by the number of original parts. This applies to either normalized coupling. -/
theorem normalized_gram_error {I J : Type} [Fintype J] (A B : Matrix I J ℝ)
    (e : ℝ) (he : 0≤e) (hB : EntryBound B 1) (h : EntryBound (A-B) e) :
    EntryBound (A*Aᵀ-B*Bᵀ) ((Fintype.card J:ℝ)*e*(2+e)) := by
  let E := A-B
  have hE : EntryBound E e := h
  -- Use the explicit arguments, since EntryBound.mul has its right factor first.
  have hEB : EntryBound (E*Bᵀ) ((Fintype.card J:ℝ)*e*1) := EntryBound.mul he hB.transpose hE
  have hBE : EntryBound (B*Eᵀ) ((Fintype.card J:ℝ)*1*e) := EntryBound.mul (by norm_num) hE.transpose hB
  have hEE : EntryBound (E*Eᵀ) ((Fintype.card J:ℝ)*e*e) := EntryBound.mul he hE.transpose hE
  have heq : A*Aᵀ-B*Bᵀ=E*Bᵀ+B*Eᵀ+E*Eᵀ := by
    simp only [E,Matrix.transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [heq]
  convert (hEB.add hBE).add hEE using 1 <;> ring

end
end UnifiedSpectralRigidityLean.V05
