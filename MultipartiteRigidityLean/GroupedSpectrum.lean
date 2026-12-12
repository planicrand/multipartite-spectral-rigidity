import MultipartiteRigidityLean.DistanceLimits

namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped Matrix BigOperators

def groupIndicators {I J : Type} [DecidableEq J]
    (g : I → J) (w : I → ℝ) : Matrix I J ℝ :=
  fun i j => if g i = j then w i else 0

theorem groupIndicators_orthogonal {I J : Type} [Fintype I] [DecidableEq J]
    (g : I → J) (w : I → ℝ) (h : ∀ j, (∑ i, if g i=j then (w i)^2 else 0) = 1) :
    (groupIndicators g w)ᵀ * groupIndicators g w = 1 := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,groupIndicators,Matrix.one_apply]
  by_cases hab : a=b
  · subst b
    simp_rw [← pow_two,apply_ite (fun x : ℝ => x^2),zero_pow (by decide : 2 ≠ 0)]
    simp [h]
  · simp only [if_neg hab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : g i=a
    · have hj : g i≠ b := by intro h'; exact hab (hi.symm.trans h')
      simp [hi,hab]
    · simp [hi]

theorem groupIndicators_factor {I J : Type} [Fintype J] [DecidableEq J]
    (g : I → J) (w : I → ℝ) (M : Matrix J J ℝ) (i j : I) :
    (groupIndicators g w * M * (groupIndicators g w)ᵀ) i j =
      w i * M (g i) (g j) * w j := by
  have hh (a : J) : (groupIndicators g w * M) i a = w i * M (g i) a := by
    simp [Matrix.mul_apply,groupIndicators,ite_mul,eq_comm]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,hh,groupIndicators,mul_ite,mul_zero]
  simp [eq_comm]

theorem groupedSpectrum_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (g : I → J) (w : I → ℝ)
    (M : Matrix J J ℝ) (h : ∀ j, (∑ i, if g i=j then (w i)^2 else 0) = 1)
    (hk : Fintype.card J ≤ Fintype.card I) :
    (Matrix.of fun i j => w i * M (g i) (g j) * w j).charpoly =
      X^(Fintype.card I-Fintype.card J) * M.charpoly := by
  let R := groupIndicators g w
  have he : Matrix.of (fun i j => w i * M (g i) (g j) * w j) = R*M*Rᵀ :=
    Matrix.ext (fun i j => (groupIndicators_factor g w M i j).symm)
  rw [he,rectangular_charpoly _ _ hk,← Matrix.mul_assoc,groupIndicators_orthogonal g w h,Matrix.one_mul]

theorem rootProduct_replicate (m : ℕ) (x : ℝ) :
    rootProduct (List.replicate m x) = (X - C x)^m := by
  simp [rootProduct,List.map_replicate,List.prod_replicate]

theorem rootProduct_map_add (xs : List ℝ) (t : ℝ) :
    rootProduct (xs.map (· + t)) = (rootProduct xs).comp (X - C t) := by
  induction xs with
  | nil => simp [rootProduct]
  | cons x xs ih =>
    have h (y : ℝ) (ys : List ℝ) : rootProduct (y :: ys) = (X-C y)*rootProduct ys := by
      simp [rootProduct]
    simp only [List.map_cons,h,ih,Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.X_comp,
      Polynomial.C_comp, map_add]
    ring

theorem groupedSpectrum_unshift {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {Q : Matrix I I ℝ} {M : Matrix J J ℝ}
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) (t : ℝ) (d : ℕ)
    (h : (Q+t • (1 : Matrix I I ℝ)).charpoly =
      X^d * (M+t • (1 : Matrix J J ℝ)).charpoly) :
    Q.charpoly = (X-C (-t))^d * M.charpoly := by
  rw [← rootProduct_shift_matrix hQ,← rootProduct_shift_matrix hM] at h
  have hr (xs : List ℝ) :
      ((rootProduct (xs.map (·+t))).comp (X-C (-t))) = rootProduct xs := by
    rw [← rootProduct_map_add]
    simp
  have hp := congrArg (fun p : Polynomial ℝ => p.comp (X-C (-t))) h
  dsimp only at hp
  rw [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp,hr,hr,
    orderedMatrixEigenvalues_charpoly,orderedMatrixEigenvalues_charpoly] at hp
  exact hp

theorem rootProduct_eval_eq_zero_iff (xs : List ℝ) (t : ℝ) :
    (rootProduct xs).eval t = 0 ↔ t ∈ xs := by
  induction xs with
  | nil => simp [rootProduct]
  | cons x xs ih =>
    change ((X-C x)*rootProduct xs).eval t = 0 ↔ _
    simp [ih,sub_eq_zero]

end MultipartiteRigidityLean
