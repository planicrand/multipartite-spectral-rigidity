import MultipartiteRigidityLean.Rectangular
import MultipartiteRigidityLean.Quotient

namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped Matrix BigOperators

abbrev Classes {r : ℕ} (T : Template r) := Fin r ⊕ Fin T.exc

def vertexClass {r : ℕ} {T : Template r} {n : ℕ} : Vertices T n → Classes T
  | .inl x => .inl x.1
  | .inr x => .inr x

def mult {r : ℕ} (T : Template r) (n : ℕ) : Classes T → ℕ
  | .inl i => partSize T n i
  | .inr _ => 1

def quotientAdj {r : ℕ} (T : Template r) : Adj (Classes T)
  | .inl i, .inl j => decide (i ≠ j)
  | .inl i, .inr j => T.incidence i j
  | .inr i, .inl j => T.incidence j i
  | .inr i, .inr j => T.exceptional i j

theorem graph_by_class {r n : ℕ} (T : Template r) (i j : Vertices T n) :
    graph T n i j = quotientAdj T (vertexClass i) (vertexClass j) := by
  cases i <;> cases j <;> rfl

noncomputable def multiplicityRoot {r : ℕ} (T : Template r) (n : ℕ) (i : Classes T) : ℝ :=
  Real.sqrt (mult T n i)

noncomputable def exactQuotient {r : ℕ} (T : Template r) (n : ℕ) : Matrix (Classes T) (Classes T) ℝ :=
  Matrix.diagonal (multiplicityRoot T n) * matrix (quotientAdj T) *
    Matrix.diagonal (multiplicityRoot T n)

theorem sum_by_class {r n : ℕ} (T : Template r) (g : Classes T → ℝ) :
    (∑ v : Vertices T n, g (vertexClass v)) = ∑ j, (mult T n j : ℝ)*g j := by
  simp [Fintype.sum_sum_type,Fintype.sum_sigma,vertexClass,mult,nsmul_eq_mul]

theorem mult_pos {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) (j : Classes T) :
    0 < mult T n j := by cases j with | inl i => exact hn i | inr i => exact Nat.zero_lt_one

noncomputable def indicator {r n : ℕ} (T : Template r) : Matrix (Vertices T n) (Classes T) ℝ :=
  fun i j => if vertexClass i=j then 1 else 0

noncomputable def normIndicator {r n : ℕ} (T : Template r) : Matrix (Vertices T n) (Classes T) ℝ :=
  fun i j => if vertexClass i=j then (multiplicityRoot T n j)⁻¹ else 0

theorem indicator_factor {r n : ℕ} (T : Template r) :
    (indicator T : Matrix (Vertices T n) (Classes T) ℝ) * matrix (quotientAdj T) *
      (indicator T)ᵀ = matrix (graph T n) := by
  classical
  ext i j
  have h₁ (p : Classes T) :
      ((indicator T : Matrix (Vertices T n) (Classes T) ℝ)*matrix (quotientAdj T)) i p =
        matrix (quotientAdj T) (vertexClass i) p := by
    simp only [indicator,Matrix.mul_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Matrix.mul_apply]
  simp only [h₁,Matrix.transpose_apply,indicator,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,matrix,graph_by_class]

theorem normIndicator_diagonal {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) :
    (normIndicator T : Matrix (Vertices T n) (Classes T) ℝ) *
      Matrix.diagonal (multiplicityRoot T n) = indicator T := by
  ext i j
  have hw : 0 < multiplicityRoot T n j := Real.sqrt_pos.2 (by exact_mod_cast mult_pos T hn j)
  rw [Matrix.mul_diagonal]
  by_cases h : vertexClass i = j <;> simp [normIndicator,indicator,h,hw.ne']

theorem normIndicator_orthogonal {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) :
    (normIndicator T : Matrix (Vertices T n) (Classes T) ℝ)ᵀ * normIndicator (n:=n) T = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,normIndicator]
  rw [sum_by_class T (fun p => (if p=i then (multiplicityRoot T n i)⁻¹ else 0) *
    (if p=j then (multiplicityRoot T n j)⁻¹ else 0))]
  by_cases h : i=j
  · subst j
    have hm : (0:ℝ) < mult T n i := by exact_mod_cast mult_pos T hn i
    simp only [Matrix.one_apply, if_pos rfl]
    simp [ite_mul,mul_ite,Finset.sum_ite_eq', multiplicityRoot, ← mul_inv, Real.mul_self_sqrt hm.le,
      hm.ne']
  · simp [ite_mul,mul_ite,Finset.sum_ite_eq',Matrix.one_apply,h,Ne.symm h]

theorem template_matrix_factor {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) :
    (normIndicator T : Matrix (Vertices T n) (Classes T) ℝ) * exactQuotient T n *
      (normIndicator T)ᵀ = matrix (graph T n) := by
  have hh := normIndicator_diagonal T hn
  have ht := congrArg Matrix.transpose hh
  rw [Matrix.transpose_mul,Matrix.diagonal_transpose] at ht
  unfold exactQuotient
  calc
    _ = ((normIndicator T : Matrix (Vertices T n) (Classes T) ℝ) *
        Matrix.diagonal (multiplicityRoot T n)) * matrix (quotientAdj T) *
        (Matrix.diagonal (multiplicityRoot T n) * (normIndicator T)ᵀ) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hh,ht,indicator_factor]

theorem exactQuotient_charpoly {r n : ℕ} (T : Template r) (hn : ∀ i, 0 < partSize T n i) :
    (matrix (graph T n)).charpoly =
      X^(Fintype.card (Vertices T n)-Fintype.card (Classes T)) * (exactQuotient T n).charpoly := by
  let I := (normIndicator T : Matrix (Vertices T n) (Classes T) ℝ)
  let Q := exactQuotient T n
  have hI : Iᵀ*I = 1 := normIndicator_orthogonal T hn
  let rep : Classes T → Vertices T n := Sum.elim
    (fun i => .inl ⟨i,⟨0,hn i⟩⟩) Sum.inr
  have hrep : Function.LeftInverse vertexClass rep := by intro j; cases j <;> rfl
  have hk := Fintype.card_le_of_injective rep hrep.injective
  rw [← template_matrix_factor T hn]
  change ((I*Q)*Iᵀ).charpoly = _
  rw [rectangular_charpoly _ _ hk, ← Matrix.mul_assoc,hI,Matrix.one_mul]

noncomputable def partDiagonal {r : ℕ} (T : Template r) (n : ℕ) : Square r :=
  Matrix.diagonal (fun i => Real.sqrt (partSize T n i : ℝ))

theorem exactQuotient_blocks {r n : ℕ} (T : Template r) :
    exactQuotient T n = Matrix.fromBlocks
      (partDiagonal T n * leading r * partDiagonal T n)
      (partDiagonal T n * incidenceReal T)
      ((incidenceReal T)ᵀ * partDiagonal T n) (matrix T.exceptional) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i=j <;>
        simp [exactQuotient,partDiagonal,multiplicityRoot,mult,quotientAdj,matrix,
          leading,allOnes,Matrix.one_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,h]
    | inr j =>
      simp [exactQuotient,partDiagonal,multiplicityRoot,mult,quotientAdj,matrix,
        incidenceReal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  | inr i =>
    cases j <;>
      simp [exactQuotient,partDiagonal,multiplicityRoot,mult,quotientAdj,matrix,
        incidenceReal,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem exactQuotient_eventually_charpoly {r : ℕ} (T : Template r) :
    ∃ n₀, ∀ n ≥ n₀,
      (matrix (graph T n)).charpoly = X^(r*n-r-T.exc) * (exactQuotient T n).charpoly := by
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  refine ⟨n₀,?_⟩
  intro n hn
  have hpos := hn₀ n hn
  have hnonneg (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have h := hpos i
    unfold partSize at h
    omega
  rw [exactQuotient_charpoly T hpos,card_vertices T hnonneg]
  simp [Fintype.card_sum,Nat.sub_sub]

end MultipartiteRigidityLean
