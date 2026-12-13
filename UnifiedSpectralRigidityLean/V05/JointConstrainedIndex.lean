import MultipartiteRigidityLean.QuadraticIndex
import MultipartiteRigidityLean.MatrixPerturbation

/-! Constrained positive-index comparison. This permits a direct comparison
of the part-size threshold counts to the negative eigenvalue threshold
counts, without first constructing a sorted core spectrum. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

/-- A subspace parametrized by J, positive subject to K linear constraints,
can have dimension at most the positive index plus the number of constraints. -/
theorem constrained_positive_index {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (l : I→ℝ) (W : Matrix I J ℝ) (P : Matrix K J ℝ)
    (h : ∀ x : J→ℝ, x≠0 → P*ᵥx=0 → 0<∑ i, l i*((W*ᵥx) i)^2) :
    Fintype.card J≤Fintype.card K+Nat.card {i : I // 0<l i} := by
  classical
  let L := {i : I // 0<l i}
  let Q : Matrix (K ⊕ L) J ℝ := fun i j =>
    match i with
    | .inl k => P k j
    | .inr a => W a.val j
  by_contra! hh
  have hcard : Fintype.card (K ⊕ L)<Fintype.card J := by
    simpa [Fintype.card_sum,L,Nat.card_eq_fintype_card] using hh
  obtain ⟨x,hx,hQ⟩ := Compression.exists_kernel_of_card_lt Q hcard
  have hP : P*ᵥx=0 := by
    funext k
    exact congrFun hQ (Sum.inl k)
  have hW (i : I) (hi : 0<l i) : (W*ᵥx) i=0 := congrFun hQ (Sum.inr (⟨i,hi⟩ : L))
  have hn : ∑ i, l i*((W*ᵥx) i)^2≤0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0<l i
    · simp [hW i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  exact (not_lt_of_ge hn) (h x hx hP)

/-- Conversely, if imposing K linear constraints makes a diagonal quadratic
form nonpositive, its positive index is at most the number of constraints. -/
theorem positive_index_le_constraints {I K : Type} [Fintype I] [Fintype K]
    (l : I→ℝ) (P : Matrix K I ℝ)
    (h : ∀ x : I→ℝ, P*ᵥx=0 → ∑ i, l i*(x i)^2≤0) :
    Nat.card {i : I // 0<l i}≤Fintype.card K := by
  classical
  let L := {i : I // 0<l i}
  let Q : Matrix K L ℝ := fun k j => P k j.val
  rw [Nat.card_eq_fintype_card]
  by_contra! hh
  obtain ⟨x,hx,hQ⟩ := Compression.exists_kernel_of_card_lt Q hh
  let y : I→ℝ := fun i => if hi : 0<l i then x ⟨i,hi⟩ else 0
  have hy (j : L) : y j.val=x j := by simp [y,j.property]
  have hz (k : K) : (P*ᵥy) k=(Q*ᵥx) k := by
    simp only [Matrix.mulVec,dotProduct,Q]
    let S : Finset I := Finset.univ.filter (fun i => 0<l i)
    have hs : (∑ i, P k i*y i)=∑ i∈S, P k i*y i := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _; by_cases hi : 0<l i <;> simp [S,y,hi]
    rw [hs]
    have hsub : (∑ i : L, P k i.val*x i)=∑ i∈S, P k i*y i := by
      first
      | simpa [S,hy] using (Fintype.sum_subtype (fun i => 0<l i) (fun i => P k i*y i))
      | rw [← Finset.sum_attach S]
        apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun i => by simp [S]))
        intro i; simp [hy]
    exact hsub.symm
  have hPy : P*ᵥy=0 := by funext k; rw [hz,hQ]
  have hn : ∑ i, l i*(y i)^2≤0 := h y hPy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hp (i : I) : 0≤l i*(y i)^2 := by
    by_cases hi : 0<l i
    · exact mul_nonneg hi.le (sq_nonneg _)
    · simp [y,hi]
  have hpos : 0<l j.val*(y j.val)^2 := mul_pos j.property (sq_pos_of_ne_zero (by simpa [hy] using hj))
  exact (not_lt_of_ge hn) (hpos.trans_le (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j.val)))

/-- Express a quadratic form of a symmetric matrix in its orthogonal
spectral coordinates; no ordering of the basis is needed. -/
theorem orthogonal_spectral_form {I : Type} [Fintype I] [DecidableEq I]
    (A U : Matrix I I ℝ) (l : I→ℝ) (hU : U*Uᵀ=1)
    (hA : A=U*diagonal l*Uᵀ) (v : I→ℝ) :
    let z := Uᵀ*ᵥv
    v⬝ᵥv=(∑ i, (z i)^2) ∧ v⬝ᵥ(A*ᵥv)=(∑ i, l i*(z i)^2) := by
  let z := Uᵀ*ᵥv
  have hv : v=U*ᵥz := by simp [z,Matrix.mulVec_mulVec,hU]
  constructor
  · calc
      v⬝ᵥv=v⬝ᵥ(U*ᵥz) := congrArg (fun w => v⬝ᵥw) hv
      _ = z⬝ᵥz := real_transpose_dot U v z
      _ = _ := by simp [dotProduct,pow_two,z]
  · rw [hA,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,real_transpose_dot]
    exact real_dot_mulVec_diagonal _ _

end
end UnifiedSpectralRigidityLean.V05
