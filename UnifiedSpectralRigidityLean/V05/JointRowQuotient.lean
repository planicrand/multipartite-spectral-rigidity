import UnifiedSpectralRigidityLean.V05.JointCompression

/-! Two-stage row quotients, without square roots or a symmetry requirement. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- Number of original indices in each quotient cell, as a real scalar. -/
def rowCount {I J : Type} [Fintype I] [DecidableEq J] (g : I → J) (j : J) : ℝ :=
  ∑ i, if g i = j then 1 else 0

def rowIndicator {I J : Type} [DecidableEq J] (g : I → J) : Matrix I J ℝ :=
  fun i j => if g i = j then 1 else 0

theorem rowIndicator_gram {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (g : I → J) : (rowIndicator g)ᵀ * rowIndicator g = Matrix.diagonal (rowCount g) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowIndicator, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst b
    simp only [if_pos rfl, rowCount]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : g i = a
    · simp [hi,h]
    · simp [hi]

theorem rowIndicator_factor {I J : Type} [Fintype J] [DecidableEq J]
    (g : I → J) (B : Matrix J J ℝ) :
    rowIndicator g * B * (rowIndicator g)ᵀ = Matrix.of (fun i j => B (g i) (g j)) := by
  ext i j
  simpa [rowIndicator,groupIndicators] using groupIndicators_factor g (fun _ => (1:ℝ)) B i j

/-- Sylvester's identity at X+C t. This removes the repeated eigenvalue -t
without a Hermitian assumption or an analytic change of basis. -/
theorem shifted_rectangular_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (P : Matrix I J ℝ) (Q : Matrix J I ℝ)
    (t : ℝ) (hk : Fintype.card J ≤ Fintype.card I) :
    (P*Q-t • (1 : Matrix I I ℝ)).charpoly =
      (X+C t)^(Fintype.card I-Fintype.card J) * (Q*P-t • (1 : Matrix J J ℝ)).charpoly := by
  classical
  let U : Matrix I J (Polynomial ℝ) := P.map Polynomial.C
  let V : Matrix J I (Polynomial ℝ) := Q.map Polynomial.C
  have hz : (X+C t : Polynomial ℝ) ≠ 0 := by
    simpa only [sub_neg_eq_add, map_neg] using Polynomial.X_sub_C_ne_zero (-t)
  have hL : (P*Q-t • (1 : Matrix I I ℝ)).charmatrix = Matrix.scalar I (X+C t)-U*V := by
    ext i j
    simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      map_sub,map_mul, U,V,Matrix.mul_apply,Matrix.map_apply,map_sum,Matrix.scalar,Matrix.diagonal_apply]
    by_cases h : i=j <;> simp [Matrix.one_apply,h] <;> ring
  have hR : (Q*P-t • (1 : Matrix J J ℝ)).charmatrix = Matrix.scalar J (X+C t)-V*U := by
    ext i j
    simp only [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      map_sub,map_mul, U,V,Matrix.mul_apply,Matrix.map_apply,map_sum,Matrix.scalar,Matrix.diagonal_apply]
    by_cases h : i=j <;> simp [Matrix.one_apply,h] <;> ring
  simpa only [Matrix.charpoly,hL,hR] using rectangular_det_shift U V (X+C t) hz hk

/-- A block-constant matrix after the scalar shift has a small row quotient.
The quotient is not necessarily symmetric. -/
theorem rowCollapse_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (g : I → J)
    (B : Matrix J J ℝ) (t : ℝ) (hk : Fintype.card J ≤ Fintype.card I)
    (he : ∀ i j, (A+t • (1 : Matrix I I ℝ)) i j = B (g i) (g j)) :
    A.charpoly = (X+C t)^(Fintype.card I-Fintype.card J) *
      (B*Matrix.diagonal (rowCount g)-t • (1 : Matrix J J ℝ)).charpoly := by
  let E := rowIndicator g
  have h : E*B*Eᵀ = A+t • (1 : Matrix I I ℝ) := by
    rw [show E = rowIndicator g from rfl, rowIndicator_factor]
    exact Matrix.ext (fun i j => (he i j).symm)
  have hA : A = E*(B*Eᵀ)-t • (1 : Matrix I I ℝ) := by
    rw [← Matrix.mul_assoc,h,add_sub_cancel_right]
  rw [hA,shifted_rectangular_charpoly _ _ _ hk, Matrix.mul_assoc B,
    show Eᵀ*E = Matrix.diagonal (rowCount g) from rowIndicator_gram g]

/-- The first quotient uses actual vertex multiplicities. -/
def rowQ {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Classes T) (Classes T) ℝ :=
  matrix (quotientAdj T)*Matrix.diagonal (fun i => (mult T n i : ℝ))

theorem rowQ_charpoly {r n : ℕ} (T : Template r) (hp : ∀ i, 0 < partSize T n i) :
    (matrix (graph T n)).charpoly = X^(Fintype.card (Vertices T n)-Fintype.card (Classes T))*
      (rowQ T n).charpoly := by
  let g : Vertices T n → Classes T := vertexClass
  have hcount (j : Classes T) : rowCount g j = (mult T n j : ℝ) := by
    unfold rowCount
    change (∑ v : Vertices T n, (if vertexClass v=j then (1:ℝ) else 0)) = _
    rw [sum_by_class (n:=n) T (fun k => if k=j then (1:ℝ) else 0)]
    simp [mul_ite]
  let rep : Classes T → Vertices T n := Sum.elim (fun i => .inl ⟨i,⟨0,hp i⟩⟩) Sum.inr
  have hrep : Function.LeftInverse g rep := by intro j; cases j <;> rfl
  have hk := Fintype.card_le_of_injective rep hrep.injective
  have he (i j : Vertices T n) :
      (matrix (graph T n)+(0:ℝ) • (1 : Matrix (Vertices T n) (Vertices T n) ℝ)) i j =
        matrix (quotientAdj T) (g i) (g j) := by
    simp [g,matrix,graph_by_class]
  have h := rowCollapse_charpoly (matrix (graph T n)) g (matrix (quotientAdj T)) 0 hk he
  rw [show rowCount g = (fun i => (mult T n i:ℝ)) from funext hcount] at h
  simpa [rowQ] using h

end
end UnifiedSpectralRigidityLean.V05
