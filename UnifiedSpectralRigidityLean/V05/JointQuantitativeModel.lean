import UnifiedSpectralRigidityLean.V05.JointNormalizedApplication

/-! The second-stage model is compared with the *integer* correction
blocks. The estimates are applied to the actual graph quotient here. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter Polynomial
open scoped BigOperators Matrix Topology
noncomputable section

abbrev activeOffset {r : ℕ} (T : Template r) : Matrix (Active T) (Active T) ℝ :=
  Matrix.diagonal (fun i : Active T => (T.offset i.val:ℝ))

theorem activeRealT_eq {r : ℕ} (T : Template r) :
    activeRealT T=activeOffset T+activeSigned T*(activeSigned T)ᵀ := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [activeRealT,restrictMatrix,realJointT,jointT,activeOffset,activeSigned,Matrix.diagonal_apply,
      Matrix.mul_apply,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul]
  · have hv : i.val≠j.val := fun he => h (Subtype.ext he)
    simp [activeRealT,restrictMatrix,realJointT,jointT,activeOffset,activeSigned,Matrix.diagonal_apply,
      Matrix.mul_apply,Matrix.transpose_apply,h,hv,Int.cast_sum,Int.cast_mul]

theorem signedIncidence_inactive {r : ℕ} (T : Template r) {i : Fin r}
    (hi : i ∉ activeParts T) (j : Fin T.exc) : signedIncidence T i j=0 := by
  have hh : T.offset i=0 ∧ ∀ x, signedIncidence T i x=0 := by
    simpa [activeParts,not_or,not_exists] using hi
  exact hh.2 j

theorem activeSigned_gram {r : ℕ} (T : Template r) (x y : Fin T.exc) :
    ((activeSigned T)ᵀ*activeSigned T) x y = (((signedIncidence T)ᵀ*signedIncidence T) x y:ℝ) := by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul,activeSigned]
  let f : Fin r → ℝ := fun i => (signedIncidence T i x:ℝ)*(signedIncidence T i y:ℝ)
  change (∑ i : Active T, f i.val)=∑ i : Fin r, f i
  calc
    _ = ∑ i ∈ activeParts T, f i := by
      exact Finset.sum_attach (activeParts T) f
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [f,signedIncidence_inactive T hi])

theorem realJointS_eq {r : ℕ} (T : Template r) :
    realJointS T=matrix T.exceptional-(denseRow T)ᵀ*denseRow T+(activeSigned T)ᵀ*activeSigned T := by
  ext x y
  rw [Matrix.add_apply,Matrix.sub_apply,activeSigned_gram]
  cases h : T.exceptional x y <;>
    simp [realJointS,jointS,denseRow,matrix,h,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_one,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_sum]

def jointIdealQ {r : ℕ} (T : Template r) (n : ℕ) : Matrix (AlignedIndex T) (AlignedIndex T) ℝ :=
  diagonalBlocks ((((r:ℝ)-1)*(n:ℝ)-(sparseCount T:ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (diagonalBlocks ((-(n:ℝ)) • (1 : Matrix (Active T) (Active T) ℝ)-activeRealT T) (realJointS T))

def jointFirstQ {r : ℕ} (T : Template r) (n : ℕ) :=
  firstStage (jointL T n) (n:ℝ) (jointD T n) (jointB T n) (jointR T n) (matrix T.exceptional)
def jointSecondQ {r : ℕ} (T : Template r) (n : ℕ) :=
  secondStage (jointL T n) (n:ℝ) (jointD T n) (jointB T n) (jointR T n) (matrix T.exceptional)

theorem jointFirstQ_hermitian {r : ℕ} (T : Template r) (n : ℕ) : (jointFirstQ T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  simp [jointFirstQ,firstStage,diagonalBlocks,Matrix.fromBlocks_transpose,Matrix.transpose_mul,
    Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,jointD_symmetric T n,
    matrix_symmetric T.exceptional T.exceptional_simple]

theorem jointSecondQ_hermitian {r : ℕ} (T : Template r) (n : ℕ) : (jointSecondQ T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  simp [jointSecondQ,secondStage,diagonalBlocks,Matrix.fromBlocks_transpose,Matrix.transpose_mul,
    Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,jointD_symmetric T n,
    matrix_symmetric T.exceptional T.exceptional_simple]

theorem jointIdealQ_hermitian {r : ℕ} (T : Template r) (n : ℕ) : (jointIdealQ T n).IsHermitian := by
  apply (real_isHermitian_iff_transpose _).2
  simp [jointIdealQ,diagonalBlocks,Matrix.fromBlocks_transpose,Matrix.transpose_sub,Matrix.transpose_smul,
    (real_isHermitian_iff_transpose _).1 (activeRealT_hermitian T),
    (real_isHermitian_iff_transpose _).1 (realJointS_hermitian T)]

theorem dense_count_top {r n : ℕ} (T : Template r) (hp : ∀ i, 0<partSize T n i) :
    jointL T n • (1 : Matrix (Fin 1) (Fin 1) ℝ)+denseRow T*(denseRow T)ᵀ =
      (((r:ℝ)-1)*(n:ℝ)-(sparseCount T:ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  have hf (x : Fin T.exc) : (flag T x:ℝ)*(flag T x:ℝ)=(flag T x:ℝ) := by
    cases hx : dense T x <;> norm_num [flag,hx]
  simp [jointL_exact T hp,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,denseRow,hf,sparseCount,Int.cast_sum,Int.cast_sub,Finset.sum_sub_distrib,nsmul_eq_mul] <;> ring

/-- A normalized coupling removes the denominator from its Gram matrix. -/
theorem norm_gram_identity {I J : Type} [Fintype J] (b : Matrix I J ℝ) {L : ℝ} (hL : 0<L) :
    ((Real.sqrt L)⁻¹ • b)*((Real.sqrt L)⁻¹ • b)ᵀ=L⁻¹ • (b*bᵀ) := by
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,inv_pow,Real.sq_sqrt hL.le]

theorem bNorm_gram {r n : ℕ} (T : Template r) (hL : 0<jointL T n) :
    bNorm T n*(bNorm T n)ᵀ=(jointL T n)⁻¹ • (jointB T n*(jointB T n)ᵀ) :=
  norm_gram_identity (jointB T n) hL

theorem bNorm_transpose_gram {r n : ℕ} (T : Template r) (hL : 0<jointL T n) :
    (bNorm T n)ᵀ*bNorm T n=(jointL T n)⁻¹ • ((jointB T n)ᵀ*jointB T n) := by
  simpa [bNorm,Matrix.transpose_smul,Matrix.transpose_transpose] using norm_gram_identity (jointB T n)ᵀ hL

theorem rNorm_gram {r n : ℕ} (T : Template r) (hn : 0<n) :
    rNorm T n*(rNorm T n)ᵀ=(n:ℝ)⁻¹ • (jointR T n*(jointR T n)ᵀ) :=
  norm_gram_identity (jointR T n) (show (0:ℝ)<n by exact_mod_cast hn)

theorem rNorm_transpose_gram {r n : ℕ} (T : Template r) (hn : 0<n) :
    (rNorm T n)ᵀ*rNorm T n=(n:ℝ)⁻¹ • ((jointR T n)ᵀ*jointR T n) := by
  simpa [rNorm,Matrix.transpose_smul,Matrix.transpose_transpose] using
    norm_gram_identity (jointR T n)ᵀ (show (0:ℝ)<n by exact_mod_cast hn)

theorem jointD_error {r : ℕ} (T : Template r) (n : ℕ) (δ : ℝ)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ) :
    EntryBound (jointD T n-(-activeOffset T)) (3*δ^2*(∑ i : Active T, |(T.offset i.val:ℝ)|)) := by
  intro i j
  change abs (-jointRotOffset T n (.inl i) (.inl j)-(-activeOffset T i j)) ≤ _
  rw [show -jointRotOffset T n (.inl i) (.inl j)-(-activeOffset T i j)=
    -(jointRotOffset T n (.inl i) (.inl j)-activeOffset T i j) by ring,abs_neg]
  exact alignedOffset_active_bound (jointUnit T n) (fun i : Active T => (T.offset i.val:ℝ))
    (jointUnit_aggregate_nonneg T n) δ hδ hδ1 hu i j

/-- Entrywise comparison of the final Cayley model with the ideal integer
blocks. The three errors have already been bounded on the actual graph. -/
theorem jointSecond_ideal_bound {r n : ℕ} (T : Template r) (hn : 0<n)
    (hp : ∀ i, 0<partSize T n i) (hL : 0<jointL T n)
    (B a b v : ℝ) (hB : 1≤B) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v)
    (hm : (Fintype.card (Active T):ℝ)≤B) (hh : (T.exc:ℝ)≤B)
    (hD : EntryBound (jointD T n-(-activeOffset T)) a)
    (hbn : EntryBound (bNorm T n-denseRow T) b)
    (hrn : EntryBound (rNorm T n-activeSigned T) v) :
    EntryBound (jointSecondQ T n-jointIdealQ T n) (a+B*(b*(2+b)+v*(2+v))) := by
  let X := bNorm T n
  let Y := rNorm T n
  let F := denseRow T
  let V := activeSigned T
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let E := a+B*(b*(2+b)+v*(2+v))
  have hx := normalized_gram_error X F b hb (denseRow_entryBound T) hbn
  have hxt := normalized_gram_error Xᵀ Fᵀ b hb (denseRow_entryBound T).transpose
    (by simpa [X,F,Matrix.transpose_sub] using hbn.transpose)
  have hy := normalized_gram_error Y V v hv (activeSigned_entryBound T) hrn
  have hyt := normalized_gram_error Yᵀ Vᵀ v hv (activeSigned_entryBound T).transpose
    (by simpa [Y,V,Matrix.transpose_sub] using hrn.transpose)
  have hx' : EntryBound (X*Xᵀ-F*Fᵀ) (B*b*(2+b)) := hx.mono (by simp; gcongr)
  have hxt' : EntryBound (Xᵀ*X-Fᵀ*F) (B*b*(2+b)) := by
    simp only [Matrix.transpose_transpose,Fintype.card_fin,Nat.cast_one,one_mul] at hxt
    exact hxt.mono (by nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg hb (by positivity : 0≤2+b))])
  have hy' : EntryBound (Y*Yᵀ-V*Vᵀ) (B*v*(2+v)) := hy.mono (by simp; gcongr)
  have hyt' : EntryBound (Yᵀ*Y-Vᵀ*V) (B*v*(2+v)) := by
    simp only [Matrix.transpose_transpose] at hyt
    exact hyt.mono (by gcongr)
  have heq : jointSecondQ T n-jointIdealQ T n =
      diagonalBlocks (X*Xᵀ-F*Fᵀ)
        (diagonalBlocks (jointD T n-(-activeOffset T)-(Y*Yᵀ-V*Vᵀ))
          (-(Xᵀ*X-Fᵀ*F)+(Yᵀ*Y-Vᵀ*V))) := by
    have htop := dense_count_top T hp
    unfold jointSecondQ secondStage jointIdealQ
    rw [← bNorm_gram T hL,← bNorm_transpose_gram T hL,← rNorm_gram T hn,
      ← rNorm_transpose_gram T hn,← htop,activeRealT_eq,realJointS_eq]
    ext i j
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
      simp [diagonalBlocks,X,Y,F,V,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,activeOffset,Matrix.diagonal_apply] <;> (try split_ifs) <;> ring
  rw [heq]
  have hE : 0≤E := by dsimp [E]; positivity
  apply EntryBound.diagonalBlocks hE (hx'.mono _) (EntryBound.diagonalBlocks hE ((hD.sub hy').mono _) ((hxt'.neg.add hyt').mono _))
  all_goals dsimp [E]; nlinarith only [ha,mul_nonneg (mul_nonneg (show 0≤B by linarith) hb) (show 0≤2+b by positivity),
    mul_nonneg (mul_nonneg (show 0≤B by linarith) hv) (show 0≤2+v by positivity)]

/-- All three Weyl comparisons applied to the actual graph quotient.
The hypotheses are small normalized errors, not spectral convergence. -/
theorem actual_joint_weyl {r n C : ℕ} (T : Template r) (hbnd : BoundedJoint C T)
    (hn : 0<n) (hp : ∀ i, 0<partSize T n i) (hi : ∃ a : Fin r, a ∉ activeParts T)
    (hL : 0<jointL T n) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ)
    (a b v : ℝ) (ha : 0≤a) (ha1 : a≤1) (hb : 0≤b) (hb1 : b≤1) (hv : 0≤v) (hv1 : v≤1)
    (hD : EntryBound (jointD T n-(-activeOffset T)) a)
    (hbn : EntryBound (bNorm T n-denseRow T) b)
    (hrn : EntryBound (rNorm T n-activeSigned T) v)
    (k : ℕ) (hk : k<Fintype.card (AlignedIndex T)) :
    let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
    |(orderedMatrixEigenvalues (compressedQ_hermitian T n hi))[k]!-
      (orderedMatrixEigenvalues (jointIdealQ_hermitian T n))[k]!|≤
      B*(2*δ*(∑ i : Active T, |(T.offset i.val:ℝ)|)) +
      twoScaleError B B B ((C:ℝ)+1) 2 2 1 5 (Real.sqrt (jointL T n))⁻¹
        (Real.sqrt (n:ℝ))⁻¹ (Real.sqrt (n:ℝ)/Real.sqrt (jointL T n)) +
      B*(a+B*(b*(2+b)+v*(2+v))) := by
  dsimp only
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  let l := Real.sqrt (jointL T n)
  let p := Real.sqrt (n:ℝ)
  have hl : 0<l := Real.sqrt_pos.2 hL
  have hp' : 0<p := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hB : 1≤B := by dsimp [B]; exact_mod_cast (show 1 ≤ C*C+2*C+1 by omega)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hcardN : Fintype.card (AlignedIndex T)≤C*C+2*C+1 := by
    have h := compressedQ_dim T hbnd
    rw [← Fintype.card_congr (alignedEquiv T)]
    exact h
  have hcard : (Fintype.card (AlignedIndex T):ℝ)≤B := by dsimp [B]; exact_mod_cast hcardN
  have hm : (Fintype.card (Active T):ℝ)≤B := by
    have h := activeParts_card_le T hbnd
    simp only [B,Active,Fintype.card_coe]; exact_mod_cast (show (activeParts T).card≤C*C+2*C+1 by omega)
  have hh : (T.exc:ℝ)≤B := by dsimp [B]; exact_mod_cast (show T.exc≤C*C+2*C+1 by have h := hbnd.1; omega)
  have hA : EntryBound (activeOffset T) (C:ℝ) := by
    intro i j
    by_cases hij : i=j
    · subst j; simpa [activeOffset,Matrix.diagonal_apply] using offset_abs_bound T hbnd i.val
    · simp [activeOffset,Matrix.diagonal_apply,hij]
  have hDb : EntryBound (jointD T n) ((C:ℝ)+1) := by
    have h := hD.add hA.neg
    have he : jointD T n-(-activeOffset T)+(-activeOffset T)=jointD T n := sub_add_cancel _ _
    rw [he] at h
    exact h.mono (by linarith)
  have hBn : EntryBound (bNorm T n) 2 := by
    have h := hbn.add (denseRow_entryBound T)
    rw [sub_add_cancel] at h
    exact h.mono (by linarith)
  have hRn : EntryBound (rNorm T n) 2 := by
    have h := hrn.add (activeSigned_entryBound T)
    rw [sub_add_cancel] at h
    exact h.mono (by linarith)
  have hbb : jointB T n=l • bNorm T n := by
    rw [bNorm,smul_smul,show l*(Real.sqrt (jointL T n))⁻¹=1 from mul_inv_cancel₀ hl.ne',one_smul]
  have hrr : jointR T n=p • rNorm T n := by
    rw [rNorm,smul_smul,show p*(Real.sqrt (n:ℝ))⁻¹=1 from mul_inv_cancel₀ hp'.ne',one_smul]
  have hbc : EntryBound (jointB T n) (2*l) := by
    rw [hbb,mul_comm 2 l]
    simpa [abs_of_pos hl] using hBn.smul l
  have hrc : EntryBound (jointR T n) (2*p) := by
    rw [hrr,mul_comm 2 p]
    simpa [abs_of_pos hp'] using hRn.smul p
  have hH := exception_entryBound T
  have hH' : EntryBound (matrix T.exceptional-(jointL T n)⁻¹ • ((jointB T n)ᵀ*jointB T n)) 5 := by
    rw [← bNorm_transpose_gram T hL]
    have hg : EntryBound ((bNorm T n)ᵀ*bNorm T n) 4 := by
      exact (EntryBound.mul (by norm_num : (0:ℝ)≤2) hBn hBn.transpose).mono (by norm_num)
    exact (hH.sub hg).mono (by norm_num)
  have hLsq : l^2=jointL T n := Real.sq_sqrt hL.le
  have hpsq : p^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hStage := aligned_twoScale_weyl l p hl hp' (jointD T n) (jointB T n) (jointR T n)
    (matrix T.exceptional) (jointD_symmetric T n) (matrix_symmetric T.exceptional T.exceptional_simple)
    B ((C:ℝ)+1) 2 2 1 5 (by linarith) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hcard hDb hbc hrc hH (by rw [hLsq]; exact hH')
    (by rw [hLsq,hpsq]; exact jointBaseQ_hermitian T n)
    (by rw [hLsq,hpsq]; exact jointFirstQ_hermitian T n)
    (by rw [hLsq,hpsq]; exact jointSecondQ_hermitian T n) k hk
  simp only [hLsq,hpsq] at hStage
  have hStage' : |(orderedMatrixEigenvalues (jointBaseQ_hermitian T n))[k]!-
      (orderedMatrixEigenvalues (jointSecondQ_hermitian T n))[k]!|≤
      twoScaleError B B B ((C:ℝ)+1) 2 2 1 5 l⁻¹ p⁻¹ (p/l) := hStage
  have hAlign := jointAlignedQ_weyl T hn hp hi δ hδ hδ1 hu k hk
  have hModel := orderedMatrixEigenvalue_abs_sub_le (jointIdealQ_hermitian T n)
    (jointSecondQ_hermitian T n) (by positivity : 0≤a+B*(b*(2+b)+v*(2+v)))
    (jointSecond_ideal_bound T hn hp hL B a b v hB ha hb hv hm hh hD hbn hrn) k hk
  have h1 := hAlign.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤2*δ*(∑ i : Active T, |(T.offset i.val:ℝ)|)))
  have h2 := hModel.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤a+B*(b*(2+b)+v*(2+v))))
  let q := (orderedMatrixEigenvalues (compressedQ_hermitian T n hi))[k]!
  let q0 := (orderedMatrixEigenvalues (jointBaseQ_hermitian T n))[k]!
  let q1 := (orderedMatrixEigenvalues (jointSecondQ_hermitian T n))[k]!
  let q2 := (orderedMatrixEigenvalues (jointIdealQ_hermitian T n))[k]!
  change |q-q2|≤_
  rw [show q-q2=(q-q0)+(q0-q1)+(q1-q2) by ring]
  calc
    _ ≤ |q-q0|+|q0-q1|+|q1-q2| := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add h1 hStage') h2

end
end UnifiedSpectralRigidityLean.V05
