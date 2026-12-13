import UnifiedSpectralRigidityLean.V05.JointClassification

/-! Finite active support for the two-parameter limit. These are exact
preparatory statements, not a substitute for the spectral perturbation proof. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix

/-- Parts on which the integer offset or at least one signed column is nonzero. -/
def activeParts {r : ℕ} (T : Template r) : Finset (Fin r) :=
  Finset.univ.filter fun i => T.offset i ≠ 0 ∨ ∃ x, signedIncidence T i x ≠ 0

def offsetParts {r : ℕ} (T : Template r) : Finset (Fin r) :=
  Finset.univ.filter fun i => T.offset i ≠ 0

def signedParts {r : ℕ} (T : Template r) (x : Fin T.exc) : Finset (Fin r) :=
  Finset.univ.filter fun i => signedIncidence T i x ≠ 0

private theorem offsetParts_card_le {r : ℕ} (T : Template r) :
    (offsetParts T).card ≤ ∑ i, (T.offset i).natAbs := by
  classical
  calc
    _ = ∑ i ∈ offsetParts T, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ offsetParts T, (T.offset i).natAbs := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : T.offset i ≠ 0 := by simpa [offsetParts] using hi
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem signedParts_card {r : ℕ} (T : Template r) (x : Fin T.exc) :
    (signedParts T x).card = min (weight T x) (r-weight T x) := by
  classical
  let A : Finset (Fin r) := Finset.univ.filter fun i => T.incidence i x = true
  have hA : A.card = weight T x := rfl
  have hw : weight T x ≤ r := by
    rw [← hA]
    simpa using Finset.card_le_univ A
  cases hd : dense T x
  · have hpart : signedParts T x = A := by
      ext i
      cases hi : T.incidence i x <;> simp [signedParts,A,signedIncidence,flag,hd,hi]
    have hle : ¬ r < 2*weight T x := by simpa [dense] using hd
    rw [hpart,hA,min_eq_left (by omega)]
  · have hpart : signedParts T x = Aᶜ := by
      ext i
      cases hi : T.incidence i x <;> simp [signedParts,A,signedIncidence,flag,hd,hi]
    have hgt : r < 2*weight T x := by simpa [dense] using hd
    rw [hpart,Finset.card_compl,Fintype.card_fin,hA,min_eq_right (by omega)]

/-- Uniform bound on the number of active core parts. No dependence on r or n. -/
theorem activeParts_card_le {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) :
    (activeParts T).card ≤ C + C*C := by
  classical
  have hset : activeParts T = offsetParts T ∪ Finset.univ.biUnion (signedParts T) := by
    ext i
    simp [activeParts,offsetParts,signedParts]
  have hsum : (∑ x : Fin T.exc, (signedParts T x).card) ≤ T.exc*C := by
    calc
      _ ≤ ∑ _ : Fin T.exc, C := by
        apply Finset.sum_le_sum
        intro x _
        rw [signedParts_card]
        exact hb.2.2 x
      _ = _ := by simp [nsmul_eq_mul]
  rw [hset]
  calc
    _ ≤ (offsetParts T).card + (Finset.univ.biUnion (signedParts T)).card := Finset.card_union_le _ _
    _ ≤ (offsetParts T).card + ∑ x : Fin T.exc, (signedParts T x).card := by
      exact Nat.add_le_add_left (Finset.card_biUnion_le) _
    _ ≤ C + T.exc*C := Nat.add_le_add ((offsetParts_card_le T).trans hb.2.1) hsum
    _ ≤ C + C*C := Nat.add_le_add_left (Nat.mul_le_mul_right C hb.1) _

/-- Inactive parts have exactly the unperturbed size and the same incidence
pattern, determined solely by the dense/sparse flags. -/
theorem inactive_data {r : ℕ} (T : Template r) {i : Fin r} (hi : i ∉ activeParts T) :
    T.offset i = 0 ∧ ∀ x, T.incidence i x = dense T x := by
  have hz : T.offset i = 0 ∧ ∀ x, signedIncidence T i x = 0 := by
    simpa [activeParts,not_or,not_exists] using hi
  refine ⟨hz.1,fun x => ?_⟩
  have h := hz.2 x
  cases hd : dense T x <;> cases hc : T.incidence i x <;> simp_all [signedIncidence,flag]

theorem inactive_size {r n : ℕ} (T : Template r) {i : Fin r} (hi : i ∉ activeParts T) :
    partSize T n i = n := by simp [partSize,(inactive_data T hi).1]

/-- Two distinct inactive parts give an exact eigenvector at -n in the
symmetric quotient; the vector has support only on those parts. -/
def inactiveContrast {r : ℕ} (T : Template r) (a b : Fin r) : Classes T → ℝ :=
  fun i => if i = Sum.inl a then 1 else if i = Sum.inl b then -1 else 0

theorem inactiveContrast_eigen {r n : ℕ} (T : Template r) {a b : Fin r}
    (ha : a ∉ activeParts T) (hb : b ∉ activeParts T) (hab : a ≠ b) :
    exactQuotient T n *ᵥ inactiveContrast T a b = -(n:ℝ) • inactiveContrast T a b := by
  classical
  have hva (i : Classes T) : inactiveContrast T a b i =
      (if i = Sum.inl a then 1 else 0) - (if i = Sum.inl b then 1 else 0) := by
    by_cases hi : i = Sum.inl a <;> by_cases hj : i = Sum.inl b <;> simp_all [inactiveContrast]
  have hentry (i : Classes T) (j : Fin r) : exactQuotient T n i (.inl j) =
      multiplicityRoot T n i * matrix (quotientAdj T) i (.inl j) * Real.sqrt (partSize T n j) := by
    simp [exactQuotient,Matrix.diagonal_mul,Matrix.mul_diagonal,multiplicityRoot,mult]
  funext i
  change (∑ j, exactQuotient T n i j * inactiveContrast T a b j) =
    -(n:ℝ) * inactiveContrast T a b i
  simp only [hva,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hentry,hentry,inactive_size T ha,inactive_size T hb]
  cases i with
  | inr x =>
    simp [matrix,quotientAdj,(inactive_data T ha).2 x,(inactive_data T hb).2 x]
  | inl i =>
    by_cases hia : i=a
    · subst i
      simp [matrix,quotientAdj,hab,multiplicityRoot,mult,inactive_size T ha,
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
    · by_cases hib : i=b
      · subst i
        simp [matrix,quotientAdj,hab.symm,multiplicityRoot,mult,inactive_size T hb,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
      · simp [matrix,quotientAdj,hia,hib]

theorem inactiveContrast_nonzero {r : ℕ} (T : Template r) {a b : Fin r}
    (hab : a ≠ b) : inactiveContrast T a b ≠ 0 := by
  intro h
  have hh := congrFun h (Sum.inl a)
  simp [inactiveContrast] at hh

end UnifiedSpectralRigidityLean.V05
