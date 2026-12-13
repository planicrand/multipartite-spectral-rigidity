import UnifiedSpectralRigidityLean.V05.JointAlignment


/-! Exact entries of the compressed quotient, in rank-one-plus-diagonal form.
No comparison of asymptotic orders is used in these identities. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

abbrev Active {r : ℕ} (T : Template r) := {i : Fin r // i ∈ activeParts T}
abbrev JointCore {r : ℕ} (T : Template r) := Active T ⊕ Unit

private theorem fiberSize_one_of_unique {I J : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] (g : I → J) (i : I) (h : ∀ j, g j = g i → j = i) :
    fiberSize g (g i) = 1 := by
  classical
  have he : (Finset.univ.filter fun j => g j = g i) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨h j,fun hj => by rw [hj]⟩
  simp [fiberSize,he]

theorem joint_fiber_active {r : ℕ} (T : Template r) (a : Active T) :
    fiberSize (jointGroup T) (.inl (.inl a))=1 := by
  have ha : jointGroup T (.inl a.val) = .inl (.inl a) := by
    simp [jointGroup,a.property]
  rw [← ha]
  apply fiberSize_one_of_unique
  intro j hj
  rcases jointGroup_equal_cases T hj with h|⟨b,c,hb,hc,_,hc'⟩
  · exact h
  · have he : a.val=c := Sum.inl.inj hc
    exact False.elim (hc' (he ▸ a.property))

theorem joint_fiber_exception {r : ℕ} (T : Template r) (x : Fin T.exc) :
    fiberSize (jointGroup T) (.inr x)=1 := by
  change fiberSize (jointGroup T) (jointGroup T (.inr x))=1
  apply fiberSize_one_of_unique
  intro j hj
  rcases jointGroup_equal_cases T hj with h|⟨_,_,_,hc,_,_⟩
  · exact h
  · cases hc

theorem joint_fiber_inactive {r : ℕ} (T : Template r) :
    fiberSize (jointGroup T) (.inl (.inr ()))=r-(activeParts T).card := by
  classical
  let e : Fin r ↪ Classes T := ⟨Sum.inl,Sum.inl_injective⟩
  have he : (Finset.univ.filter fun j : Classes T => jointGroup T j = .inl (.inr ())) =
      ((activeParts T)ᶜ).map e := by
    ext j
    cases j with
    | inl a =>
      by_cases ha : a ∈ activeParts T <;> simp [jointGroup,ha,e]
    | inr x => simp [jointGroup,e]
  rw [fiberSize,he,Finset.card_map,Finset.card_compl,Fintype.card_fin]

/-- Square-root masses of the active parts and the aggregate inactive part. -/
def compressedMassRoot {r : ℕ} (T : Template r) (n : ℕ) : Column (JointCore T) :=
  fun i _ => match i with
  | .inl a => Real.sqrt (partSize T n a.val : ℝ)
  | .inr _ => Real.sqrt ((r-(activeParts T).card : ℕ):ℝ)*Real.sqrt (n:ℝ)

def compressedOffset {r : ℕ} (T : Template r) : Matrix (JointCore T) (JointCore T) ℝ :=
  Matrix.diagonal (fun i => Sum.elim (fun a : Active T => (T.offset a.val:ℝ)) (fun _ => 0) i)

def compressedSigned {r : ℕ} (T : Template r) : Matrix (JointCore T) (Fin T.exc) ℝ :=
  fun i x => Sum.elim (fun a : Active T => (signedIncidence T a.val x:ℝ)) (fun _ => 0) i

def denseRow {r : ℕ} (T : Template r) : Matrix (Fin 1) (Fin T.exc) ℝ :=
  fun _ x => (flag T x:ℝ)

def massDiagonal {r : ℕ} (T : Template r) (n : ℕ) : Matrix (JointCore T) (JointCore T) ℝ :=
  Matrix.diagonal (fun i => compressedMassRoot T n i 0)

/-- The signed sparse data plus the dense rank-one term give exactly the
compressed core-to-exception block. -/
def compressedCoupling {r : ℕ} (T : Template r) (n : ℕ) : Matrix (JointCore T) (Fin T.exc) ℝ :=
  compressedMassRoot T n * denseRow T + massDiagonal T n * compressedSigned T

private theorem real_partSize {r n : ℕ} (T : Template r) (a : Fin r)
    (hp : 0 < partSize T n a) : (partSize T n a:ℝ)=(n:ℝ)+(T.offset a:ℝ) := by
  have h : 0≤(n:ℤ)+T.offset a := by
    unfold partSize at hp
    omega
  exact_mod_cast (Int.toNat_of_nonneg h)

private theorem shifted_core_entry {r n : ℕ} (T : Template r) (a b : Fin r)
    (hp : ∀ i, 0<partSize T n i) :
    shiftedQ T n (.inl a) (.inl b) =
      Real.sqrt (partSize T n a:ℝ)*Real.sqrt (partSize T n b:ℝ) -
        (if a=b then (T.offset a:ℝ) else 0) := by
  by_cases hab : a=b
  · subst b
    simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
      multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,
      Real.mul_self_sqrt (Nat.cast_nonneg (partSize T n a))] <;> linarith only [real_partSize T a (hp a)]
  · simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
      multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,hab]

private theorem shifted_core_exception {r n : ℕ} (T : Template r) (a : Fin r) (x : Fin T.exc) :
    shiftedQ T n (.inl a) (.inr x) = Real.sqrt (partSize T n a:ℝ)*
      ((flag T x:ℝ)+(signedIncidence T a x:ℝ)) := by
  cases hi : T.incidence a x <;> cases hd : dense T x <;>
    norm_num [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
      multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,flag,signedIncidence,hi,hd] <;> intro h <;> cases h

private theorem shifted_exception_entry {r n : ℕ} (T : Template r) (x y : Fin T.exc) :
    shiftedQ T n (.inr x) (.inr y)=matrix T.exceptional x y + if x=y then (n:ℝ) else 0 := by
  simp [shiftedQ,exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,
    multiplicityRoot,mult,quotientAdj,matrix,Matrix.one_apply,mul_ite]

private theorem compressed_entry_of_reps {r n : ℕ} (T : Template r)
    (h : ∃ a : Fin r, a ∉ activeParts T) (i j : Classes T) :
    compressedQ T n h (jointGroup T i) (jointGroup T j) =
      Real.sqrt (fiberSize (jointGroup T) (jointGroup T i):ℝ)*shiftedQ T n i j*
        Real.sqrt (fiberSize (jointGroup T) (jointGroup T j):ℝ) -
        ((n:ℝ) • (1 : Matrix (JointIndex T) (JointIndex T) ℝ)) (jointGroup T i) (jointGroup T j) := by
  unfold compressedQ fiberCompress
  rw [Matrix.sub_apply]
  have hh := shiftedQ_fiber_constant (n:=n) T i
    (fiberRep (jointGroup T) (jointGroup_surjective T h) (jointGroup T i)) j
    (fiberRep (jointGroup T) (jointGroup_surjective T h) (jointGroup T j))
    (fiberRep_spec _ _ _).symm (fiberRep_spec _ _ _).symm
  rw [← hh]

/-- Exact core block, with the aggregate's mass included in the same rank-one
vector. The only large scalar diagonal is -nI, not -(r-m)n on the aggregate. -/
theorem compressed_core_entries {r n : ℕ} (T : Template r)
    (hp : ∀ i, 0<partSize T n i) (h : ∃ a : Fin r, a ∉ activeParts T)
    (a b : JointCore T) :
    compressedQ T n h (.inl a) (.inl b) =
      (compressedMassRoot T n*(compressedMassRoot T n)ᵀ - (n:ℝ) • (1 : Matrix (JointCore T) (JointCore T) ℝ) - compressedOffset T) a b := by
  classical
  have hh := h
  obtain ⟨z,hz⟩ := hh
  have hg : jointGroup T (.inl z) = .inl (.inr ()) := by simp [jointGroup,hz]
  have ha (a : Active T) : jointGroup T (.inl a.val) = .inl (.inl a) := by simp [jointGroup,a.property]
  have hs : (T.offset z:ℝ)=0 := by simp [(inactive_data T hz).1]
  have hsz : partSize T n z=n := inactive_size T hz
  rcases a with a|a <;> rcases b with b|b
  · have he := compressed_entry_of_reps (n:=n) T h (.inl a.val) (.inl b.val)
    simp only [ha,joint_fiber_active,shifted_core_entry T a.val b.val hp] at he
    rw [he]
    by_cases hab : a=b
    · subst b
      simp [compressedMassRoot,compressedOffset,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_one,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
    · have hv : a.val≠b.val := fun hh => hab (Subtype.ext hh)
      simp [compressedMassRoot,compressedOffset,Matrix.mul_apply,Matrix.transpose_apply,
        Fin.sum_univ_one,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,hab,hv]
  · cases b
    have he := compressed_entry_of_reps (n:=n) T h (.inl a.val) (.inl z)
    rw [ha,hg,joint_fiber_active,joint_fiber_inactive,shifted_core_entry T a.val z hp,hsz] at he
    have hv : a.val≠z := fun hh => hz (hh ▸ a.property)
    rw [he]
    simp [compressedMassRoot,compressedOffset,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_one,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,hv] <;> ring
  · cases a
    have he := compressed_entry_of_reps (n:=n) T h (.inl z) (.inl b.val)
    rw [hg,ha,joint_fiber_inactive,joint_fiber_active,shifted_core_entry T z b.val hp,hsz] at he
    rw [he]
    simp [compressedMassRoot,compressedOffset,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_one,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,hs] <;> ring
  · cases a; cases b
    have he := compressed_entry_of_reps (n:=n) T h (.inl z) (.inl z)
    simp only [hg,joint_fiber_inactive,shifted_core_entry T z z hp,hsz,hs] at he
    rw [he]
    simp [compressedMassRoot,compressedOffset,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_one,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring_nf <;> rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem compressed_coupling_entries {r n : ℕ} (T : Template r)
    (h : ∃ a : Fin r, a ∉ activeParts T) (a : JointCore T) (x : Fin T.exc) :
    compressedQ T n h (.inl a) (.inr x)=compressedCoupling T n a x := by
  classical
  have hh := h
  obtain ⟨z,hz⟩ := hh
  have hg : jointGroup T (.inl z) = .inl (.inr ()) := by simp [jointGroup,hz]
  cases a with
  | inl a =>
    have he := compressed_entry_of_reps (n:=n) T h (.inl a.val) (.inr x)
    have ha : jointGroup T (.inl a.val) = .inl (.inl a) := by simp [jointGroup,a.property]
    rw [show jointGroup T (.inr x) = .inr x from rfl] at he
    rw [ha,joint_fiber_active,joint_fiber_exception,shifted_core_exception] at he
    rw [he]
    simp [compressedCoupling,compressedMassRoot,denseRow,massDiagonal,compressedSigned,
      Matrix.mul_apply,Fin.sum_univ_one,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.smul_apply,smul_eq_mul,ite_mul,Finset.sum_ite_eq'] <;> ring
  | inr a =>
    cases a
    have he := compressed_entry_of_reps (n:=n) T h (.inl z) (.inr x)
    rw [show jointGroup T (.inr x) = .inr x from rfl] at he
    rw [hg,joint_fiber_inactive,joint_fiber_exception,shifted_core_exception,inactive_size T hz] at he
    have hs : signedIncidence T z x=0 := by
      have hi := (inactive_data T hz).2 x
      simp only [signedIncidence,flag,hi,sub_self]
    rw [hs] at he
    rw [he]
    simp [compressedCoupling,compressedMassRoot,denseRow,massDiagonal,compressedSigned,
      Matrix.mul_apply,Fin.sum_univ_one,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.smul_apply,smul_eq_mul,ite_mul,Finset.sum_ite_eq'] <;> ring

theorem compressed_exception_entries {r n : ℕ} (T : Template r)
    (h : ∃ a : Fin r, a ∉ activeParts T) (x y : Fin T.exc) :
    compressedQ T n h (.inr x) (.inr y)=matrix T.exceptional x y := by
  have he := compressed_entry_of_reps (n:=n) T h (.inr x) (.inr y)
  change compressedQ T n h (.inr x) (.inr y) =
    Real.sqrt (fiberSize (jointGroup T) (.inr x):ℝ)*shiftedQ T n (.inr x) (.inr y)*
    Real.sqrt (fiberSize (jointGroup T) (.inr y):ℝ) - _ at he
  simp only [joint_fiber_exception,shifted_exception_entry] at he
  rw [he]
  by_cases hxy : x=y <;> simp [jointGroup,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,hxy]

/-- Exact matrix used in the two-scale proof, rather than an independently
postulated approximate quotient. -/
theorem compressedQ_rank_one_blocks {r n : ℕ} (T : Template r)
    (hp : ∀ i, 0<partSize T n i) (h : ∃ a : Fin r, a ∉ activeParts T) :
    compressedQ T n h = Matrix.fromBlocks
      (compressedMassRoot T n*(compressedMassRoot T n)ᵀ-(n:ℝ) • 1-compressedOffset T)
      (compressedCoupling T n) (compressedCoupling T n)ᵀ (matrix T.exceptional) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact compressed_core_entries T hp h i j
  · exact compressed_coupling_entries T h i j
  · have hs := congrFun (congrFun ((real_isHermitian_iff_transpose _).1
      (compressedQ_hermitian T n h)) (.inl j)) (.inr i)
    exact hs.trans (compressed_coupling_entries T h j i)
  · exact compressed_exception_entries T h i j

end
end UnifiedSpectralRigidityLean.V05
