import MultipartiteRigidityLean.Compression

/-! Threshold interlacing for the actual spectra of induced subgraphs.
No variational characterization of ordered eigenvalues is needed. -/
namespace MultipartiteRigidityLean
open Matrix Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 0

theorem charpoly_conjugate {N : Nat}
    (U V B : Matrix (Fin N) (Fin N) ℝ) (hUV : U * V = 1) :
    (U * B * V).charpoly = B.charpoly := by
  let C := (Polynomial.C : ℝ →+* Polynomial ℝ)
  let P := C.mapMatrix U
  let Q := C.mapMatrix V
  let R := C.mapMatrix B
  let X := Matrix.scalar (Fin N) (Polynomial.X : Polynomial ℝ)
  have hPQ : P * Q = 1 := by
    change C.mapMatrix U * C.mapMatrix V = 1
    rw [← map_mul, hUV, map_one]
  have hcomm : X * P = P * X := by
    exact (Matrix.scalar_commute _ Polynomial.commute_X P).eq
  have hmap : C.mapMatrix (U * B * V) = P * R * Q := by
    simp [P, R, Q, RingHom.mapMatrix_apply, Matrix.map_mul]
  change (X - C.mapMatrix (U * B * V)).det = (X - R).det
  rw [hmap]
  calc
    (X - P * R * Q).det = (X * P * Q - P * R * Q).det := by
      rw [Matrix.mul_assoc X, hPQ, Matrix.mul_one]
    _ = (P * (X - R) * Q).det := by
      rw [hcomm, Matrix.mul_sub, Matrix.sub_mul]
    _ = P.det * (X - R).det * Q.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (P.det * Q.det) * (X - R).det := by ring
    _ = (X - R).det := by rw [← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]


theorem rootProduct_roots (xs : List ℝ) :
    (rootProduct xs).roots = (xs : Multiset ℝ) := by
  change ((xs : Multiset ℝ).map (fun x => Polynomial.X - Polynomial.C x)).prod.roots = _
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- The descending ordering is unique, including multiplicities. -/

noncomputable def tally (s q : ℝ) (xs : List ℝ) : Nat := by
  classical
  exact (xs.filter fun x => decide (q < s*x)).length

def induced {N k : Nat} (A : Adj (Fin N)) (f : Fin k → Fin N) : Adj (Fin k) :=
  fun i j => A (f i) (f j)

theorem induced_simple {N k : Nat} (A : Adj (Fin N)) (hA : IsSimple A) (f : Fin k → Fin N) :
    IsSimple (induced A f) := ⟨fun i j => hA.1 _ _, fun i => hA.2 _⟩

theorem card_tally {N : Nat} (l : Fin N → ℝ) (s q : ℝ) :
    Fintype.card {i : Fin N // 0 < s*l i-q} = tally s q (List.ofFn l) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  induction N with
  | zero => simp [tally]
  | succ N ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    have ht := ih (fun i : Fin N => l i.succ)
    rw [ht]
    by_cases h : q < s*l 0
    · have h' : 0 < s*l 0-q := sub_pos.mpr h
      simp [tally, h,h', Nat.add_comm]
    · have h' : ¬ 0 < s*l 0-q := fun h' => h (sub_pos.mp h')
      simp [tally,h,h']

theorem tally_perm (s q : ℝ) {xs ys : List ℝ} (h : xs.Perm ys) :
    tally s q xs = tally s q ys := by
  classical
  exact (h.filter _).length_eq

/-- A diagonalization together with the permutation of its diagonal entries
that is represented by an `IsSpectrum` list. -/
theorem spectrum_diagonal {N : Nat} (A : Adj (Fin N)) (hA : IsSimple A)
    (xs : List ℝ) (hx : IsSpectrum A xs) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (l : Fin N → ℝ),
      U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      matrix A = U * diagonal l * U.transpose ∧ (List.ofFn l).Perm xs := by
  classical
  have hs : (matrix A).IsHermitian := by
    change (matrix A).conjTranspose = matrix A
    ext i j
    simp [Matrix.conjTranspose_apply, matrix, hA.1 j i]
  let U : Matrix (Fin N) (Fin N) ℝ := hs.eigenvectorUnitary
  let l := hs.eigenvalues
  have hstar : star U = U.transpose := by
    ext i j
    simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hs.eigenvectorUnitary.2
  have hUt : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hs.eigenvectorUnitary.2
  rw [hstar] at hU hUt
  have hA' : matrix A = U * diagonal l * U.transpose := by
    rw [← hstar]
    simpa [U,l,Function.comp_def] using hs.spectral_theorem
  have hc : (matrix A).charpoly = (diagonal l).charpoly :=
    (congrArg Matrix.charpoly hA').trans (charpoly_conjugate U U.transpose (diagonal l) hU)
  have hd : (diagonal l : Matrix (Fin N) (Fin N) ℝ).charmatrix =
      diagonal (fun i => X-C (l i)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.charmatrix_apply]
    · simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,h]
  have hp : rootProduct (List.ofFn l) = (diagonal l).charpoly := by
    rw [Matrix.charpoly, hd, Matrix.det_diagonal]
    simp [rootProduct,List.map_ofFn,Fin.prod_ofFn]
  have hh : rootProduct (List.ofFn l) = rootProduct xs := hp.trans (hc.symm.trans hx.2.2.symm)
  have hm : ((List.ofFn l : List ℝ) : Multiset ℝ) = (xs : Multiset ℝ) := by
    simpa only [rootProduct_roots] using congrArg Polynomial.roots hh
  exact ⟨U,l,hU,hUt,hA',Multiset.coe_eq_coe.mp hm⟩

/-- Coordinate inclusion for an injective vertex map. -/
noncomputable def inclusion {N k : Nat} (f : Fin k → Fin N) : Matrix (Fin N) (Fin k) ℝ :=
  fun i j => if i = f j then 1 else 0

theorem inclusion_orthogonal {N k : Nat} (f : Fin k → Fin N) (hf : Function.Injective f) :
    (inclusion f).transpose * inclusion f = 1 := by
  classical
  ext i j
  simp [inclusion,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
    hf.eq_iff,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]

theorem inclusion_compress {N k : Nat} (A : Adj (Fin N)) (f : Fin k → Fin N) :
    (inclusion f).transpose * matrix A * inclusion f = matrix (induced A f) := by
  classical
  ext i j
  simp [inclusion,Matrix.mul_apply,Matrix.transpose_apply,ite_mul,mul_ite,
    Finset.sum_ite_eq',Finset.sum_ite_eq,matrix,induced]
  calc
    _ = ∑ x : Fin N, if x = f i then (if A x (f j) = true then (1 : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = f i <;> simp [h]
    _ = _ := by simp

/-- Every strict spectral threshold is monotone under induced restriction;
`s = -1` gives the corresponding negative-root statement. -/
theorem induced_tally_le {N k : Nat} (A : Adj (Fin N)) (hA : IsSimple A)
    (f : Fin k → Fin N) (hf : Function.Injective f)
    (xs ys : List ℝ) (hx : IsSpectrum A xs) (hy : IsSpectrum (induced A f) ys)
    (s q : ℝ) : tally s q ys ≤ tally s q xs := by
  classical
  obtain ⟨U,l,hU,hUt,hAd,hxl⟩ := spectrum_diagonal A hA xs hx
  obtain ⟨V,m,hV,hVt,hBd,hym⟩ := spectrum_diagonal (induced A f) (induced_simple A hA f) ys hy
  let J := inclusion f
  let W := U.transpose * J * V
  have hJ : J.transpose*J=1 := inclusion_orthogonal f hf
  have hJB : J.transpose*matrix A*J=matrix (induced A f) := inclusion_compress A f
  have hWW : W.transpose*W=1 := by
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    -- Reassociate to cancel the two orthogonal pairs.
    calc
      V.transpose * (J.transpose * (U * (U.transpose * (J * V)))) =
          V.transpose * (J.transpose * ((U*U.transpose) * (J*V))) := by simp [Matrix.mul_assoc]
      _ = V.transpose * ((J.transpose*J)*V) := by rw [hU,Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hJ,Matrix.one_mul,hVt]
  have hWD : W.transpose * diagonal l * W = diagonal m := by
    calc
      _ = V.transpose * (J.transpose * (matrix A) * J) * V := by
        simp only [W,Matrix.transpose_mul,Matrix.transpose_transpose,hAd,Matrix.mul_assoc]
      _ = V.transpose * (V*diagonal m*V.transpose) * V := by rw [hJB,hBd]
      _ = diagonal m := by
        calc
          _ = (V.transpose*V)*diagonal m*(V.transpose*V) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hVt,Matrix.one_mul,Matrix.mul_one]
  have hshift {k : Nat} (a : Fin k → ℝ) :
      diagonal (fun i => s*a i-q) = s • diagonal a - q • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [Matrix.diagonal_apply,Matrix.one_apply]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have he : W.transpose * diagonal (fun i => s*l i-q) * W = diagonal (fun i => s*m i-q) := by
    rw [hshift,hshift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,hWD,Matrix.mul_one,hWW]
  have h := Compression.positive_index_le _ _ W he
  rw [card_tally,card_tally,tally_perm s q hym,tally_perm s q hxl] at h
  exact h

end MultipartiteRigidityLean
