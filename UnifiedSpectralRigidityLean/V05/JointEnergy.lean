import UnifiedSpectralRigidityLean.V05.Models
import UnifiedSpectralRigidityLean.TraceParity

/-! Integer block energy of §9. These lemmas do not assert spectral convergence. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix

/-- Natural number of adjacent parts, without a real-valued cast. -/
def weight {r : ℕ} (T : Template r) (x : Fin T.exc) : ℕ :=
  (Finset.univ.filter (fun i => T.incidence i x = true)).card

def dense {r : ℕ} (T : Template r) (x : Fin T.exc) : Bool :=
  decide (r < 2 * weight T x)

def flag {r : ℕ} (T : Template r) (x : Fin T.exc) : ℤ :=
  if dense T x then 1 else 0

def signedIncidence {r : ℕ} (T : Template r) : Matrix (Fin r) (Fin T.exc) ℤ :=
  fun i x => (if T.incidence i x then 1 else 0) - flag T x

def sparseCount {r : ℕ} (T : Template r) : ℤ :=
  ∑ x, (1 - flag T x)

def jointT {r : ℕ} (T : Template r) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.diagonal T.offset + signedIncidence T * (signedIncidence T)ᵀ

def jointS {r : ℕ} (T : Template r) : Matrix (Fin T.exc) (Fin T.exc) ℤ :=
  fun x y => (if T.exceptional x y then 1 else 0) - flag T x * flag T y +
    ((signedIncidence T)ᵀ * signedIncidence T) x y

def energy {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℤ :=
  ∑ i, ∑ j, (A i j)^2

def jointCost {r : ℕ} (T : Template r) : ℤ :=
  (sparseCount T)^2 + energy (jointT T) + energy (jointS T)

theorem flag_sq {r : ℕ} (T : Template r) (x : Fin T.exc) :
    (flag T x)^2 = flag T x := by
  cases h : dense T x <;> simp [flag, h]

theorem signedIncidence_bounds {r : ℕ} (T : Template r) (i : Fin r) (x : Fin T.exc) :
    -1 ≤ signedIncidence T i x ∧ signedIncidence T i x ≤ 1 := by
  cases h : dense T x <;> cases h' : T.incidence i x <;> norm_num [signedIncidence, flag, h, h']

theorem signedIncidence_sameSign {r : ℕ} (T : Template r) (i j : Fin r) (x : Fin T.exc) :
    0 ≤ signedIncidence T i x * signedIncidence T j x := by
  cases h : dense T x <;> cases hi : T.incidence i x <;> cases hj : T.incidence j x <;>
    norm_num [signedIncidence, flag, h, hi, hj]

theorem energy_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 ≤ energy A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem entry_sq_le_energy {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (i : m) (j : n) : (A i j)^2 ≤ energy A := by
  classical
  have h₁ : (A i j)^2 ≤ ∑ k, (A i k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  have h₂ : (∑ k, (A i k)^2) ≤ energy A :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg (A a k))
      (Finset.mem_univ i)
  exact h₁.trans h₂

theorem energy_zero_iff {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    energy A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hb := entry_sq_le_energy A i j
    rw [h] at hb
    have hs : (A i j)^2 = 0 := le_antisymm hb (sq_nonneg _)
    simpa using hs
  · rintro rfl
    simp [energy]

theorem jointT_symm {r : ℕ} (T : Template r) (i j : Fin r) : jointT T i j = jointT T j i := by
  classical
  simp only [jointT, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases h : i = j
  · subst j; rfl
  · simp only [h, Ne.symm h, if_false, zero_add]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem jointS_symm {r : ℕ} (T : Template r) (x y : Fin T.exc) : jointS T x y = jointS T y x := by
  unfold jointS
  rw [T.exceptional_simple.1 x y, mul_comm (flag T x) (flag T y)]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem energy_eq_trace_square {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (hs : ∀ i j, A i j = A j i) : energy A = (A*A).trace := by
  unfold energy Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hs i j]

theorem jointT_trace {r : ℕ} (T : Template r) :
    (jointT T).trace = -(T.exc : ℤ) + energy (signedIncidence T) := by
  simp only [jointT, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.diagonal_apply, if_true,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib, T.offset_sum, energy, pow_two]

theorem jointS_trace {r : ℕ} (T : Template r) :
    (jointS T).trace = -(∑ x, flag T x) + energy (signedIncidence T) := by
  have hf (x : Fin T.exc) : flag T x * flag T x = flag T x := by
    simpa only [pow_two] using flag_sq T x
  have hd (x : Fin T.exc) : jointS T x x =
      -flag T x + ∑ i, (signedIncidence T i x)^2 := by
    simp [jointS, T.exceptional_simple.2, Matrix.mul_apply, Matrix.transpose_apply, hf, pow_two]
  calc
    (jointS T).trace = ∑ x, (-flag T x + ∑ i, (signedIncidence T i x)^2) := by
      simp only [Matrix.trace, Matrix.diag_apply, hd]
    _ = -(∑ x, flag T x) + energy (signedIncidence T) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, energy]
      congr 1
      exact Finset.sum_comm

theorem joint_trace_balance {r : ℕ} (T : Template r) :
    -sparseCount T - (jointT T).trace + (jointS T).trace = 0 := by
  rw [jointT_trace, jointS_trace]
  simp [sparseCount, Finset.sum_sub_distrib] <;> ring

theorem jointCost_nonneg {r : ℕ} (T : Template r) : 0 ≤ jointCost T :=
  add_nonneg (add_nonneg (sq_nonneg _) (energy_nonneg _)) (energy_nonneg _)

/-- The new, unscaled even lattice of Theorem 9.1. -/
theorem jointCost_even {r : ℕ} (T : Template r) :
    ∃ k : ℤ, 0 ≤ k ∧ jointCost T = 2*k := by
  obtain ⟨a,ha⟩ := UnifiedSpectralRigidityLean.square_sub_self_two_mul (sparseCount T)
  obtain ⟨b,hb⟩ := UnifiedSpectralRigidityLean.trace_square_sub_trace_two_mul (jointT T)
  obtain ⟨c,hc⟩ := UnifiedSpectralRigidityLean.trace_square_sub_trace_two_mul (jointS T)
  have ht := joint_trace_balance T
  have hn := jointCost_nonneg T
  have he : jointCost T = 2*(a+b+c+(jointS T).trace) := by
    unfold jointCost
    rw [energy_eq_trace_square _ (jointT_symm T), energy_eq_trace_square _ (jointS_symm T), ha,hb,hc]
    linarith only [ht]
  exact ⟨_, by omega, he⟩

theorem jointCost_le_two_cases {r : ℕ} (T : Template r) (h : jointCost T ≤ 2) :
    jointCost T = 0 ∨ jointCost T = 2 := by
  obtain ⟨k,hk,he⟩ := jointCost_even T
  omega

theorem jointCost_zero_blocks {r : ℕ} (T : Template r) (h : jointCost T = 0) :
    sparseCount T = 0 ∧ jointT T = 0 ∧ jointS T = 0 := by
  have ht := energy_nonneg (jointT T)
  have hs := energy_nonneg (jointS T)
  change (sparseCount T)^2 + energy (jointT T) + energy (jointS T) = 0 at h
  have h₀ : (sparseCount T)^2 = 0 := by nlinarith only [h,ht,hs,sq_nonneg (sparseCount T)]
  have h₁ : energy (jointT T) = 0 := by linarith only [h,h₀,ht,hs]
  have h₂ : energy (jointS T) = 0 := by linarith only [h,h₀,ht,hs]
  exact ⟨by simpa using h₀, (energy_zero_iff _).mp h₁, (energy_zero_iff _).mp h₂⟩

theorem sparseCount_le_one_of_small {r : ℕ} (T : Template r) (h : jointCost T ≤ 2) :
    sparseCount T ≤ 1 := by
  have ht := energy_nonneg (jointT T)
  have hs := energy_nonneg (jointS T)
  change (sparseCount T)^2 + energy (jointT T) + energy (jointS T) ≤ 2 at h
  by_contra! hh
  have h₂ : 2 ≤ sparseCount T := by omega
  nlinarith only [h,ht,hs,mul_nonneg (show 0 ≤ sparseCount T-2 by omega)
    (show 0 ≤ sparseCount T+2 by omega)]

end UnifiedSpectralRigidityLean.V05
