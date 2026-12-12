import MultipartiteRigidityLean.Rectangular
import MultipartiteRigidityLean.Quotient
import MultipartiteRigidityLean.Spectrum

namespace MultipartiteRigidityLean
open Polynomial Matrix
open scoped BigOperators Matrix

theorem leading_scaled_charpoly {r : ℕ} (hr : 0 < r) (a : ℝ) :
    (a • leading r).charpoly = (X + C a)^(r-1) * (X - C (((r:ℝ)-1)*a)) := by
  classical
  let P : Matrix (Fin r) (Fin 1) (Polynomial ℝ) := fun _ _ => C a
  let Q : Matrix (Fin 1) (Fin r) (Polynomial ℝ) := fun _ _ => 1
  let z : Polynomial ℝ := X + C a
  have hz : z ≠ 0 := by intro h; have he := congrArg (fun p : Polynomial ℝ => p.coeff 1) h
                        simp [z] at he
  have hch : (a • leading r).charmatrix = Matrix.scalar (Fin r) z - P*Q := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.charmatrix_apply, leading, allOnes, P,Q,z, Matrix.mul_apply,
        Matrix.scalar, Matrix.diagonal_apply]
    · simp [Matrix.charmatrix_apply, leading, allOnes, P,Q,z, Matrix.mul_apply,
        Matrix.scalar, Matrix.diagonal_apply,Matrix.one_apply,h]
  have h1 : Fintype.card (Fin 1) ≤ Fintype.card (Fin r) := by simpa using hr
  have he := rectangular_det_shift P Q z hz h1
  rw [Matrix.charpoly,hch,he,Matrix.det_fin_one]
  have hz0 : Matrix.scalar (Fin 1) z 0 0 = z := by simp [Matrix.scalar]
  simp only [Fintype.card_fin,Matrix.sub_apply,Matrix.mul_apply,hz0,
    P,Q,one_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,z]
  rw [show (↑r:Polynomial ℝ) = C (r:ℝ) by simp]
  congr 1
  rw [map_mul,map_sub,map_one]
  ring

theorem balanced_charpoly {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (matrix (balanced r n)).charpoly =
      X^(r*n-r) * (X + C (n:ℝ))^(r-1) * (X - C (((r:ℝ)-1)*n)) := by
  classical
  let U : Matrix (Fin r × Fin n) (Fin r) ℝ := fun i j =>
    if i.1=j then 1 else 0
  let V : Matrix (Fin r) (Fin r × Fin n) ℝ := fun i j =>
    if i=j.1 then 0 else 1
  have hUV : U*V = matrix (balanced r n) := by
    ext i j
    simp only [U,V,Matrix.mul_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    by_cases h : i.1 = j.1 <;> simp [matrix,balanced,h]
  have hVU : V*U = (n:ℝ) • leading r := by
    ext i j
    simp only [V,U,Matrix.mul_apply,Fintype.sum_prod_type, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul, mul_ite,mul_one,mul_zero,Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.smul_apply,smul_eq_mul,
      leading,Matrix.sub_apply,allOnes, Matrix.one_apply]
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h]
  have hk : Fintype.card (Fin r) ≤ Fintype.card (Fin r × Fin n) := by
    simp only [Fintype.card_fin,Fintype.card_prod]
    simpa using Nat.mul_le_mul_left r (show 1 ≤ n by omega)
  rw [← hUV,rectangular_charpoly U V hk,hVU, leading_scaled_charpoly hr]
  simp [mul_assoc]

noncomputable def balancedRoots (r n : ℕ) : List ℝ :=
  [((r:ℝ)-1)*n] ++ List.replicate (r*n-r) 0 ++ List.replicate (r-1) (-(n:ℝ))

theorem balanced_spectrum {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    IsSpectrum (balanced r n) (balancedRoots r n) := by
  refine ⟨?_,?_,?_⟩
  · simp only [balancedRoots,List.length_append,List.length_singleton,List.length_replicate,
      Fintype.card_prod,Fintype.card_fin]
    have hk : r ≤ r*n := by simpa using Nat.mul_le_mul_left r (show 1 ≤ n by omega)
    omega
  · have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hnn : 0 ≤ (n:ℝ) := by positivity
    have hpos : 0 ≤ ((r:ℝ)-1)*n := mul_nonneg (by linarith) hnn
    simp [balancedRoots,List.pairwise_append,List.pairwise_cons,List.mem_replicate]
    intro a ha
    rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hpos
    · linarith
  · rw [balanced_charpoly hr hn]
    simp [balancedRoots, rootProduct, sub_neg_eq_add]
    ring

end MultipartiteRigidityLean
