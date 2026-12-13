import UnifiedSpectralRigidityLean.V05.JointRowQuotient
import UnifiedSpectralRigidityLean.V05.JointCandidateMatrices

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section

set_option maxHeartbeats 1700000

/-- Refine the two endpoints into singleton cells, without relabeling the graph. -/
def markedClass {r n : ℕ} (p q : Fin r × Fin n) (x : Fin r × Fin n) : Fin r ⊕ Fin 2 :=
  if x=p then .inr 0 else if x=q then .inr 1 else .inl x.1

def markedPart {r n : ℕ} (p q : Fin r × Fin n) (j : Fin 2) : Fin r :=
  if j=0 then p.1 else q.1

def markedAdj {r n : ℕ} (p q : Fin r × Fin n) (b : Bool) : Adj (Fin r ⊕ Fin 2)
  | .inl a, .inl c => decide (a≠c)
  | .inl a, .inr j => decide (a≠markedPart p q j)
  | .inr j, .inl a => decide (a≠markedPart p q j)
  | .inr j, .inr k => if j=k then false else b

def markedMult {r n : ℕ} (p q : Fin r × Fin n) : Fin r ⊕ Fin 2 → ℝ
  | .inl a => (n:ℝ)-(if p.1=a then 1 else 0)-(if q.1=a then 1 else 0)
  | .inr _ => 1

def markedRowQ {r n : ℕ} (p q : Fin r × Fin n) (b : Bool) : Matrix (Fin r ⊕ Fin 2) (Fin r ⊕ Fin 2) ℝ :=
  matrix (markedAdj p q b) * Matrix.diagonal (markedMult p q)

theorem markedClass_adj {r n : ℕ} {p q : Fin r × Fin n} (hpq : p≠q)
    (b : Bool) (x y : Fin r × Fin n) :
    edit (balanced r n) p q b x y = markedAdj p q b (markedClass p q x) (markedClass p q y) := by
  by_cases xp : x=p
  · subst x
    by_cases yp : y=p
    · subst y; simp [edit,balanced,markedClass,markedAdj,hpq,Ne.symm hpq]
    · by_cases yq : y=q
      · subst y; simp [edit,balanced,markedClass,markedAdj,hpq,Ne.symm hpq]
      · simp [edit,balanced,markedClass,markedAdj,markedPart,hpq,Ne.symm hpq,yp,yq,Ne.symm yp,Ne.symm yq,ne_comm]
  · by_cases xq : x=q
    · subst x
      by_cases yp : y=p
      · subst y; simp [edit,balanced,markedClass,markedAdj,hpq,Ne.symm hpq]
      · by_cases yq : y=q
        · subst y; simp [edit,balanced,markedClass,markedAdj,hpq,Ne.symm hpq]
        · simp [edit,balanced,markedClass,markedAdj,markedPart,hpq,Ne.symm hpq,yp,yq,Ne.symm yp,Ne.symm yq,ne_comm]
    · by_cases yp : y=p
      · subst y; simp [edit,balanced,markedClass,markedAdj,markedPart,hpq,Ne.symm hpq,xp,xq,ne_comm]
      · by_cases yq : y=q
        · subst y; simp [edit,balanced,markedClass,markedAdj,markedPart,hpq,Ne.symm hpq,xp,xq,ne_comm]
        · simp [edit,balanced,markedClass,markedAdj,xp,xq,yp,yq]

theorem markedClass_count {r n : ℕ} {p q : Fin r × Fin n} (hpq : p≠q)
    (j : Fin r ⊕ Fin 2) : rowCount (markedClass p q) j = markedMult p q j := by
  classical
  cases j with
  | inl a =>
    have he (x : Fin r × Fin n) : (if markedClass p q x = Sum.inl a then (1:ℝ) else 0) =
        (if x.1=a then 1 else 0) - (if p.1=a then (if x=p then 1 else 0) else 0) -
          (if q.1=a then (if x=q then 1 else 0) else 0) := by
      by_cases xp : x=p
      · subst x; by_cases ha : p.1=a <;> simp [markedClass,hpq,ha]
      · by_cases xq : x=q
        · subst x; by_cases ha : q.1=a <;> simp [markedClass,Ne.symm hpq,ha]
        · simp [markedClass,xp,xq]
    simp only [rowCount,he,Finset.sum_sub_distrib,markedMult]
    have hc : (∑ x : Fin r × Fin n, if x.1=a then (1:ℝ) else 0) = n := by
      rw [Fintype.sum_prod_type]
      change (∑ i : Fin r, ∑ _j : Fin n, if i=a then (1:ℝ) else 0) = _
      rw [Finset.sum_comm]
      simp
    rw [hc]
    by_cases hpa : p.1=a <;> by_cases hqa : q.1=a <;> simp [hpa,hqa]
  | inr j =>
    fin_cases j
    · have he (x : Fin r × Fin n) : (if markedClass p q x = Sum.inr (0:Fin 2) then (1:ℝ) else 0) = if x=p then 1 else 0 := by
        by_cases xp : x=p <;> by_cases xq : x=q <;> simp [markedClass,xp,xq]
      simp [rowCount,he,markedMult]
    · have he (x : Fin r × Fin n) : (if markedClass p q x = Sum.inr (1:Fin 2) then (1:ℝ) else 0) = if x=q then 1 else 0 := by
        by_cases xp : x=p
        · subst x; simp [markedClass,hpq]
        · by_cases xq : x=q <;> simp [markedClass,xp,xq,Ne.symm hpq]
      simp [rowCount,he,markedMult]

theorem markedRowQ_charpoly {r n : ℕ} {p q : Fin r × Fin n} (hpq : p≠q)
    (hn : 3 ≤ n) (hr : 3 ≤ r) (b : Bool) :
    (matrix (edit (balanced r n) p q b)).charpoly = X^(r*n-r-2)*(markedRowQ p q b).charpoly := by
  have hk : Fintype.card (Fin r ⊕ Fin 2) ≤ Fintype.card (Fin r × Fin n) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have h := Nat.mul_le_mul_left r (show 2 ≤ n by omega)
    simp only [Nat.mul_two] at h
    omega
  have he (x y : Fin r × Fin n) :
      (matrix (edit (balanced r n) p q b)+(0:ℝ) • (1:Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)) x y =
        matrix (markedAdj p q b) (markedClass p q x) (markedClass p q y) := by
    simp [matrix,markedClass_adj hpq b x y]
  have h := rowCollapse_charpoly (matrix (edit (balanced r n) p q b))
    (markedClass p q) (matrix (markedAdj p q b)) 0 hk he
  rw [show rowCount (markedClass p q) = markedMult p q from funext (markedClass_count hpq)] at h
  simpa [markedRowQ,Fintype.card_sum,Fintype.card_prod,Nat.sub_sub] using h

private theorem other_count_one {r : ℕ} (i : Fin r) :
    (∑ a : Fin r, if a=i then (0:ℝ) else 1) = (r:ℝ)-1 := by
  have he (a : Fin r) : (if a=i then (0:ℝ) else 1) = 1-(if a=i then 1 else 0) := by split <;> norm_num
  simp [he,Finset.sum_sub_distrib]

private theorem other_count_two {r : ℕ} (i j : Fin r) (hij : i≠j) :
    (∑ a : Fin r, if a=i then (0:ℝ) else if a=j then 0 else 1) = (r:ℝ)-2 := by
  have he (a : Fin r) : (if a=i then (0:ℝ) else if a=j then 0 else 1) =
      1-(if a=i then 1 else 0)-(if a=j then 1 else 0) := by
    by_cases hi : a=i
    · subst a; simp [hij]
    · by_cases hj : a=j <;> simp [hi,hj,Ne.symm hij]
  simp [he,Finset.sum_sub_distrib] <;> ring

def group_I {r : ℕ} (i j : Fin r) : Fin r ⊕ Fin 0 → Fin 3
  | .inl a => if a=i then 0 else if a=j then 1 else 2
  | .inr x => Fin.elim0 x

def cell_I (n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![n, n+1, n; n-1, n, n; n-1, n+1, n]

def counts_I (r : ℝ) : Fin 3 → ℝ := ![1, 1, r-2]

private theorem group_I_count {r : ℕ} (i j : Fin r) (hij : i≠j) (z : Fin 3) :
    rowCount (group_I i j) z = counts_I r z := by
  classical
  fin_cases z
  · have hc (a : Fin r) : (if group_I i j (Sum.inl a) = (0:Fin 3) then (1:ℝ) else 0) = if a=i then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_I]
    change rowCount (group_I i j) (0:Fin 3) = counts_I r (0:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_I,counts_I]
  · have hc (a : Fin r) : (if group_I i j (Sum.inl a) = (1:Fin 3) then (1:ℝ) else 0) = if a=j then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_I]
    change rowCount (group_I i j) (1:Fin 3) = counts_I r (1:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_I,counts_I]
  · have hc (a : Fin r) : (if group_I i j (Sum.inl a) = (2:Fin 3) then (1:ℝ) else 0) = if a=i then (0:ℝ) else if a=j then 0 else 1 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_I]
    change rowCount (group_I i j) (2:Fin 3) = counts_I r (2:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [other_count_two i j hij]
    simp [group_I,counts_I]

private theorem cell_I_row_matrix (r n : ℝ) :
    cell_I n * Matrix.diagonal (counts_I r) - n • (1 : Matrix (Fin 3) (Fin 3) ℝ) = candidateMatrix_I r n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [cell_I,counts_I,candidateMatrix_I,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem graph_charpoly_I {r n : ℕ} (i j : Fin r) (hij : i≠j) (hr : 4 ≤ r) (hn : 3 ≤ n) :
    (matrix (graph (imbalanced r i j) n)).charpoly = X^(r*n-r) *
      ((X+C (n:ℝ))^(r-3) * (candidatePolynomial_I (r:ℝ) (n:ℝ))) := by
  classical
  let T := imbalanced r i j
  have hrR : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hnon (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    dsimp [T,imbalanced,spare]
    by_cases hi : a=i  <;> by_cases hj : a=j <;> simp_all <;> omega
  have hp (a : Fin r) : 0 < partSize T n a := by
    unfold partSize
    have h := hnon a
    dsimp [T,imbalanced,spare] at h ⊢
    by_cases hi : a=i  <;> by_cases hj : a=j <;> simp_all <;> omega
  have hsize (a : Fin r) : (partSize T n a:ℝ) = (n:ℝ)+(T.offset a:ℝ) := by
    rw [partSize, ← Int.cast_natCast, Int.toNat_of_nonneg (hnon a), Int.cast_add, Int.cast_natCast]
  have hcard : Fintype.card (Classes T) = r+0 := by simp [Classes,T,imbalanced,isolated,universal,spare,Fintype.card_sum]
  have hk : Fintype.card (Fin 3) ≤ Fintype.card (Classes T) := by rw [hcard,Fintype.card_fin]; omega
  have he (a b : Classes T) : (rowQ T n+(n:ℝ) • 1) a b = cell_I (n:ℝ) (group_I i j a) (group_I i j b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha : a=i <;> by_cases hb : b=i  <;> by_cases haj : a=j <;> by_cases hbj : b=j <;> by_cases hab : a=b <;>
          simp_all [rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
            T,imbalanced,isolated,universal,spare,quotientAdj,matrix,mult,hsize,group_I,cell_I] <;> ring
      | inr b =>
        exact Fin.elim0 b
    | inr a =>
      exact Fin.elim0 a
  have hQ := rowCollapse_charpoly (rowQ T n) (group_I i j) (cell_I (n:ℝ)) (n:ℝ) hk he
  have hc : rowCount (group_I i j) = counts_I (r:ℝ) := funext (group_I_count i j hij)
  rw [hc,cell_I_row_matrix,candidateMatrix_charpoly_I,hcard,Fintype.card_fin] at hQ
  rw [rowQ_charpoly T hp,card_vertices T hnon,hcard,hQ]
  simp only [Nat.add_zero]

def group_Z {r : ℕ} (i : Fin r) : Fin r ⊕ Fin 1 → Fin 3
  | .inl a => if a=i then 0 else 1
  | .inr x => 2

def cell_Z (n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![n, n, 0; n-1, n, 0; 0, 0, n]

def counts_Z (r : ℝ) : Fin 3 → ℝ := ![1, r-1, 1]

private theorem group_Z_count {r : ℕ} (i : Fin r) (z : Fin 3) :
    rowCount (group_Z i) z = counts_Z r z := by
  classical
  fin_cases z
  · have hc (a : Fin r) : (if group_Z i (Sum.inl a) = (0:Fin 3) then (1:ℝ) else 0) = if a=i then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> simp_all [group_Z]
    change rowCount (group_Z i) (0:Fin 3) = counts_Z r (0:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_Z,counts_Z]
  · have hc (a : Fin r) : (if group_Z i (Sum.inl a) = (1:Fin 3) then (1:ℝ) else 0) = if a=i then (0:ℝ) else 1 := by
      by_cases ha : a=i <;> simp_all [group_Z]
    change rowCount (group_Z i) (1:Fin 3) = counts_Z r (1:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [other_count_one i]
    simp [group_Z,counts_Z]
  · have hc (a : Fin r) : (if group_Z i (Sum.inl a) = (2:Fin 3) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> simp_all [group_Z]
    change rowCount (group_Z i) (2:Fin 3) = counts_Z r (2:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_Z,counts_Z]

private theorem cell_Z_row_matrix (r n : ℝ) :
    cell_Z n * Matrix.diagonal (counts_Z r) - n • (1 : Matrix (Fin 3) (Fin 3) ℝ) = candidateMatrix_Z r n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [cell_Z,counts_Z,candidateMatrix_Z,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem graph_charpoly_Z {r n : ℕ} (i : Fin r) (hr : 4 ≤ r) (hn : 3 ≤ n) :
    (matrix (graph (isolated r i) n)).charpoly = X^(r*n-r-1) *
      ((X+C (n:ℝ))^(r-2) * (X * candidatePolynomial_Z (r:ℝ) (n:ℝ))) := by
  classical
  let T := isolated r i
  have hrR : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hnon (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    dsimp [T,isolated,spare]
    by_cases hi : a=i  <;> simp_all <;> omega
  have hp (a : Fin r) : 0 < partSize T n a := by
    unfold partSize
    have h := hnon a
    dsimp [T,isolated,spare] at h ⊢
    by_cases hi : a=i  <;> simp_all <;> omega
  have hsize (a : Fin r) : (partSize T n a:ℝ) = (n:ℝ)+(T.offset a:ℝ) := by
    rw [partSize, ← Int.cast_natCast, Int.toNat_of_nonneg (hnon a), Int.cast_add, Int.cast_natCast]
  have hcard : Fintype.card (Classes T) = r+1 := by simp [Classes,T,imbalanced,isolated,universal,spare,Fintype.card_sum]
  have hk : Fintype.card (Fin 3) ≤ Fintype.card (Classes T) := by rw [hcard,Fintype.card_fin]; omega
  have he (a b : Classes T) : (rowQ T n+(n:ℝ) • 1) a b = cell_Z (n:ℝ) (group_Z i a) (group_Z i b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha : a=i <;> by_cases hb : b=i  <;> by_cases hab : a=b <;>
          simp_all [rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
            T,imbalanced,isolated,universal,spare,quotientAdj,matrix,mult,hsize,group_Z,cell_Z] <;> ring
      | inr b =>
        fin_cases b
        by_cases ha : a=i <;> simp [ha,rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,group_Z,cell_Z]
    | inr a =>
      fin_cases a
      cases b with
      | inl b =>
        by_cases hb : b=i <;> simp [hb,rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,hsize,group_Z,cell_Z]
      | inr b =>
        fin_cases b
        simp [rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,group_Z,cell_Z]
  have hQ := rowCollapse_charpoly (rowQ T n) (group_Z i) (cell_Z (n:ℝ)) (n:ℝ) hk he
  have hc : rowCount (group_Z i) = counts_Z (r:ℝ) := funext (group_Z_count i)
  rw [hc,cell_Z_row_matrix,candidateMatrix_charpoly_Z,hcard,Fintype.card_fin] at hQ
  rw [rowQ_charpoly T hp,card_vertices T hnon,hcard,hQ]
  rw [show r*n-(r+1) = r*n-r-1 by omega, show r+1-3 = r-2 by omega]

def group_U {r : ℕ} (i : Fin r) : Fin r ⊕ Fin 1 → Fin 3
  | .inl a => if a=i then 0 else 1
  | .inr x => 2

def cell_U (n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![n, n, 1; n-1, n, 1; n-1, n, n]

def counts_U (r : ℝ) : Fin 3 → ℝ := ![1, r-1, 1]

private theorem group_U_count {r : ℕ} (i : Fin r) (z : Fin 3) :
    rowCount (group_U i) z = counts_U r z := by
  classical
  fin_cases z
  · have hc (a : Fin r) : (if group_U i (Sum.inl a) = (0:Fin 3) then (1:ℝ) else 0) = if a=i then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> simp_all [group_U]
    change rowCount (group_U i) (0:Fin 3) = counts_U r (0:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_U,counts_U]
  · have hc (a : Fin r) : (if group_U i (Sum.inl a) = (1:Fin 3) then (1:ℝ) else 0) = if a=i then (0:ℝ) else 1 := by
      by_cases ha : a=i <;> simp_all [group_U]
    change rowCount (group_U i) (1:Fin 3) = counts_U r (1:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [other_count_one i]
    simp [group_U,counts_U]
  · have hc (a : Fin r) : (if group_U i (Sum.inl a) = (2:Fin 3) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> simp_all [group_U]
    change rowCount (group_U i) (2:Fin 3) = counts_U r (2:Fin 3)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    simp [group_U,counts_U]

private theorem cell_U_row_matrix (r n : ℝ) :
    cell_U n * Matrix.diagonal (counts_U r) - n • (1 : Matrix (Fin 3) (Fin 3) ℝ) = candidateMatrix_U r n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [cell_U,counts_U,candidateMatrix_U,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem graph_charpoly_U {r n : ℕ} (i : Fin r) (hr : 4 ≤ r) (hn : 3 ≤ n) :
    (matrix (graph (universal r i) n)).charpoly = X^(r*n-r-1) *
      ((X+C (n:ℝ))^(r-2) * (candidatePolynomial_U (r:ℝ) (n:ℝ))) := by
  classical
  let T := universal r i
  have hrR : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hnon (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    dsimp [T,universal,spare]
    by_cases hi : a=i  <;> simp_all <;> omega
  have hp (a : Fin r) : 0 < partSize T n a := by
    unfold partSize
    have h := hnon a
    dsimp [T,universal,spare] at h ⊢
    by_cases hi : a=i  <;> simp_all <;> omega
  have hsize (a : Fin r) : (partSize T n a:ℝ) = (n:ℝ)+(T.offset a:ℝ) := by
    rw [partSize, ← Int.cast_natCast, Int.toNat_of_nonneg (hnon a), Int.cast_add, Int.cast_natCast]
  have hcard : Fintype.card (Classes T) = r+1 := by simp [Classes,T,imbalanced,isolated,universal,spare,Fintype.card_sum]
  have hk : Fintype.card (Fin 3) ≤ Fintype.card (Classes T) := by rw [hcard,Fintype.card_fin]; omega
  have he (a b : Classes T) : (rowQ T n+(n:ℝ) • 1) a b = cell_U (n:ℝ) (group_U i a) (group_U i b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha : a=i <;> by_cases hb : b=i  <;> by_cases hab : a=b <;>
          simp_all [rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
            T,imbalanced,isolated,universal,spare,quotientAdj,matrix,mult,hsize,group_U,cell_U] <;> ring
      | inr b =>
        fin_cases b
        by_cases ha : a=i <;> simp [ha,rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,group_U,cell_U]
    | inr a =>
      fin_cases a
      cases b with
      | inl b =>
        simp only [rowQ,Matrix.add_apply,Matrix.mul_diagonal, mult,hsize]
        by_cases hb : b=i <;> simp [hb,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,group_U,cell_U] <;> ring
      | inr b =>
        fin_cases b
        simp [rowQ,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
          T,isolated,universal,spare,quotientAdj,matrix,mult,group_U,cell_U]
  have hQ := rowCollapse_charpoly (rowQ T n) (group_U i) (cell_U (n:ℝ)) (n:ℝ) hk he
  have hc : rowCount (group_U i) = counts_U (r:ℝ) := funext (group_U_count i)
  rw [hc,cell_U_row_matrix,candidateMatrix_charpoly_U,hcard,Fintype.card_fin] at hQ
  rw [rowQ_charpoly T hp,card_vertices T hnon,hcard,hQ]
  rw [show r*n-(r+1) = r*n-r-1 by omega, show r+1-3 = r-2 by omega]

def group_Minus {r : ℕ} (i j : Fin r) : Fin r ⊕ Fin 2 → Fin 5
  | .inl a => if a=i then 0 else if a=j then 1 else 2
  | .inr x => if x=0 then 3 else 4

def cell_Minus (n : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![n, n-1, n, 0, 1; n-1, n, n, 1, 0; n-1, n-1, n, 1, 1; 0, n-1, n, n, 0; n-1, 0, n, 0, n]

def counts_Minus (r : ℝ) : Fin 5 → ℝ := ![1, 1, r-2, 1, 1]

private theorem group_Minus_count {r : ℕ} (i j : Fin r) (hij : i≠j) (z : Fin 5) :
    rowCount (group_Minus i j) z = counts_Minus r z := by
  classical
  fin_cases z
  · have hc (a : Fin r) : (if group_Minus i j (Sum.inl a) = (0:Fin 5) then (1:ℝ) else 0) = if a=i then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_Minus]
    change rowCount (group_Minus i j) (0:Fin 5) = counts_Minus r (0:Fin 5)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Minus,counts_Minus]
  · have hc (a : Fin r) : (if group_Minus i j (Sum.inl a) = (1:Fin 5) then (1:ℝ) else 0) = if a=j then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_Minus]
    change rowCount (group_Minus i j) (1:Fin 5) = counts_Minus r (1:Fin 5)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Minus,counts_Minus]
  · have hc (a : Fin r) : (if group_Minus i j (Sum.inl a) = (2:Fin 5) then (1:ℝ) else 0) = if a=i then (0:ℝ) else if a=j then 0 else 1 := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_Minus]
    change rowCount (group_Minus i j) (2:Fin 5) = counts_Minus r (2:Fin 5)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [other_count_two i j hij]
    rw [Fin.sum_univ_two]
    simp [group_Minus,counts_Minus]
  · have hc (a : Fin r) : (if group_Minus i j (Sum.inl a) = (3:Fin 5) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_Minus]
    change rowCount (group_Minus i j) (3:Fin 5) = counts_Minus r (3:Fin 5)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Minus,counts_Minus]
  · have hc (a : Fin r) : (if group_Minus i j (Sum.inl a) = (4:Fin 5) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [group_Minus]
    change rowCount (group_Minus i j) (4:Fin 5) = counts_Minus r (4:Fin 5)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Minus,counts_Minus]

private theorem cell_Minus_row_matrix (r n : ℝ) :
    cell_Minus n * Matrix.diagonal (counts_Minus r) - n • (1 : Matrix (Fin 5) (Fin 5) ℝ) = candidateMatrix_Minus r n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [cell_Minus,counts_Minus,candidateMatrix_Minus,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem graph_charpoly_Minus {r n : ℕ} (p q : Fin r × Fin n) (hpq : p.1≠q.1) (hr : 4 ≤ r) (hn : 3 ≤ n) :
    (matrix (edgeMinus r n p q)).charpoly = X^(r*n-r-2) *
      ((X+C (n:ℝ))^(r-3) * (candidatePolynomial_A (r:ℝ) (n:ℝ) * candidatePolynomial_B (r:ℝ) (n:ℝ))) := by
  classical
  have hd : p≠q := fun e => hpq (congrArg Prod.fst e)
  have hk : Fintype.card (Fin 5) ≤ Fintype.card (Fin r ⊕ Fin 2) := by
    simp only [Fintype.card_fin,Fintype.card_sum]; omega
  have he (a b : Fin r ⊕ Fin 2) : (markedRowQ p q false+(n:ℝ) • 1) a b =
      cell_Minus (n:ℝ) (group_Minus p.1 q.1 a) (group_Minus p.1 q.1 b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha : a=p.1 <;> by_cases hb : b=p.1  <;> by_cases haj : a=q.1 <;> by_cases hbj : b=q.1 <;> by_cases hab : a=b <;>
          simp_all [markedRowQ,markedMult,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Minus,cell_Minus,eq_comm] <;> ring
      | inr b =>
        fin_cases b <;> by_cases ha : a=p.1  <;> by_cases haj : a=q.1 <;>
          simp_all [markedRowQ,markedMult,markedPart,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Minus,cell_Minus,eq_comm]
    | inr a =>
      cases b with
      | inl b =>
        fin_cases a <;> by_cases hb : b=p.1  <;> by_cases hbj : b=q.1 <;>
          simp_all [markedRowQ,markedMult,markedPart,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Minus,cell_Minus,eq_comm] <;> ring
      | inr b =>
        fin_cases a <;> fin_cases b <;>
          simp [markedRowQ,markedMult,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Minus,cell_Minus]
  have hQ := rowCollapse_charpoly (markedRowQ p q false) (group_Minus p.1 q.1) (cell_Minus (n:ℝ)) (n:ℝ) hk he
  have hc : rowCount (group_Minus p.1 q.1) = counts_Minus (r:ℝ) := funext (group_Minus_count p.1 q.1 hpq)
  rw [hc,cell_Minus_row_matrix,candidateMatrix_charpoly_Minus] at hQ
  simp only [Fintype.card_sum,Fintype.card_fin] at hQ
  rw [edgeMinus,markedRowQ_charpoly hd hn (by omega) false,hQ]
  rw [show r+2-5 = r-3 by omega]

def group_Plus {r : ℕ} (i : Fin r) : Fin r ⊕ Fin 2 → Fin 4
  | .inl a => if a=i then 0 else 1
  | .inr x => if x=0 then 2 else 3

def cell_Plus (n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![n, n, 0, 0; n-2, n, 1, 1; 0, n, n, 1; 0, n, 1, n]

def counts_Plus (r : ℝ) : Fin 4 → ℝ := ![1, r-1, 1, 1]

private theorem group_Plus_count {r : ℕ} (i : Fin r) (z : Fin 4) :
    rowCount (group_Plus i) z = counts_Plus r z := by
  classical
  fin_cases z
  · have hc (a : Fin r) : (if group_Plus i (Sum.inl a) = (0:Fin 4) then (1:ℝ) else 0) = if a=i then (1:ℝ) else 0 := by
      by_cases ha : a=i <;> simp_all [group_Plus]
    change rowCount (group_Plus i) (0:Fin 4) = counts_Plus r (0:Fin 4)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Plus,counts_Plus]
  · have hc (a : Fin r) : (if group_Plus i (Sum.inl a) = (1:Fin 4) then (1:ℝ) else 0) = if a=i then (0:ℝ) else 1 := by
      by_cases ha : a=i <;> simp_all [group_Plus]
    change rowCount (group_Plus i) (1:Fin 4) = counts_Plus r (1:Fin 4)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [other_count_one i]
    rw [Fin.sum_univ_two]
    simp [group_Plus,counts_Plus]
  · have hc (a : Fin r) : (if group_Plus i (Sum.inl a) = (2:Fin 4) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> simp_all [group_Plus]
    change rowCount (group_Plus i) (2:Fin 4) = counts_Plus r (2:Fin 4)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Plus,counts_Plus]
  · have hc (a : Fin r) : (if group_Plus i (Sum.inl a) = (3:Fin 4) then (1:ℝ) else 0) = (0:ℝ) := by
      by_cases ha : a=i <;> simp_all [group_Plus]
    change rowCount (group_Plus i) (3:Fin 4) = counts_Plus r (3:Fin 4)
    rw [rowCount,Fintype.sum_sum_type]
    have hsum := congrArg (fun f : Fin r → ℝ => ∑ a, f a) (funext hc)
    dsimp only at hsum
    rw [hsum]
    rw [Fin.sum_univ_two]
    simp [group_Plus,counts_Plus]

private theorem cell_Plus_row_matrix (r n : ℝ) :
    cell_Plus n * Matrix.diagonal (counts_Plus r) - n • (1 : Matrix (Fin 4) (Fin 4) ℝ) = candidateMatrix_Plus r n := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [cell_Plus,counts_Plus,candidateMatrix_Plus,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem graph_charpoly_Plus {r n : ℕ} (p q : Fin r × Fin n) (hpart : p.1=q.1) (hpq : p≠q) (hr : 4 ≤ r) (hn : 3 ≤ n) :
    (matrix (edgePlus r n p q)).charpoly = X^(r*n-r-2) *
      ((X+C (n:ℝ))^(r-2) * ((X+1) * candidatePolynomial_Plus (r:ℝ) (n:ℝ))) := by
  classical
  have hd : p≠q := hpq
  have hk : Fintype.card (Fin 4) ≤ Fintype.card (Fin r ⊕ Fin 2) := by
    simp only [Fintype.card_fin,Fintype.card_sum]; omega
  have he (a b : Fin r ⊕ Fin 2) : (markedRowQ p q true+(n:ℝ) • 1) a b =
      cell_Plus (n:ℝ) (group_Plus p.1 a) (group_Plus p.1 b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha : a=p.1 <;> by_cases hb : b=p.1  <;> by_cases hab : a=b <;>
          simp_all [markedRowQ,markedMult,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Plus,cell_Plus,eq_comm] <;> ring
      | inr b =>
        fin_cases b <;> by_cases ha : a=p.1  <;>
          simp_all [markedRowQ,markedMult,markedPart,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Plus,cell_Plus,eq_comm]
    | inr a =>
      cases b with
      | inl b =>
        fin_cases a <;> by_cases hb : b=p.1  <;>
          simp_all [markedRowQ,markedMult,markedPart,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Plus,cell_Plus,eq_comm] <;> ring
      | inr b =>
        fin_cases a <;> fin_cases b <;>
          simp [markedRowQ,markedMult,markedAdj,matrix,Matrix.mul_diagonal,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,group_Plus,cell_Plus]
  have hQ := rowCollapse_charpoly (markedRowQ p q true) (group_Plus p.1) (cell_Plus (n:ℝ)) (n:ℝ) hk he
  have hc : rowCount (group_Plus p.1) = counts_Plus (r:ℝ) := funext (group_Plus_count p.1)
  rw [hc,cell_Plus_row_matrix,candidateMatrix_charpoly_Plus] at hQ
  simp only [Fintype.card_sum,Fintype.card_fin] at hQ
  rw [edgePlus,markedRowQ_charpoly hd hn (by omega) true,hQ]
  rw [show r+2-4 = r-2 by omega]

end
end UnifiedSpectralRigidityLean.V05
