import MultipartiteRigidityLean.QuadraticIndex
import MultipartiteRigidityLean.ObstructionThreshold
import MultipartiteRigidityLean.OrderedInterlacing

namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

theorem real_orthogonal_eigenbasis {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix I I ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      M = U * diagonal hM.eigenvalues * Uᵀ := by
  let U : Matrix I I ℝ := hM.eigenvectorUnitary
  have hstar : star U = U.transpose := by
    ext i j
    simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hUt : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  rw [hstar] at hU hUt
  refine ⟨U,hU,hUt,?_⟩
  rw [← hstar]
  simpa [U,Function.comp_def] using hM.spectral_theorem

theorem real_transpose_dot {I J : Type} [Fintype I] [Fintype J]
    (U : Matrix I J ℝ) (v : I → ℝ) (w : J → ℝ) :
    v ⬝ᵥ (U *ᵥ w) = (Uᵀ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec]
  simpa only [Matrix.transpose_transpose] using
    congrArg (fun z => z ⬝ᵥ w) (Matrix.vecMul_transpose (A := Uᵀ) (x := v))

theorem real_dot_mulVec_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (a v : I → ℝ) : v ⬝ᵥ (diagonal a *ᵥ v) = ∑ i, a i * (v i)^2 := by
  simp only [dotProduct,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Variational eigenvalue counting from a one-sided uniform Rayleigh bound.
The Hermitian matrices may be individually unbounded. -/
theorem spectral_count_of_quadratic_le {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (q d : ℝ)
    (hquad : ∀ x : I → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) + d*(x ⬝ᵥ x)) :
    Nat.card {i : I // q < hB.eigenvalues i} ≤ Nat.card {i : I // q-d < hA.eigenvalues i} := by
  classical
  obtain ⟨U,hU,hUt,hM⟩ := real_orthogonal_eigenbasis hA
  obtain ⟨V,hV,hVt,hN⟩ := real_orthogonal_eigenbasis hB
  let J := {i : I // q < hB.eigenvalues i}
  let E : Matrix I J ℝ := fun i j => if i=j.val then 1 else 0
  let W := Uᵀ * (V * E)
  have he (x : J → ℝ) (i : I) : (E *ᵥ x) i =
      if h : q < hB.eigenvalues i then x ⟨i,h⟩ else 0 := by
    by_cases hi : q < hB.eigenvalues i
    · simp only [hi,dif_pos,mulVec,dotProduct,E,ite_mul,one_mul,zero_mul]
      have hh (j : J) : i = j.val ↔ j = ⟨i,hi⟩ := by
        constructor
        · intro h; exact Subtype.ext h.symm
        · intro h; exact (congrArg Subtype.val h).symm
      simp only [hh]
      rw [Finset.sum_eq_single (⟨i,hi⟩ : J)]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · simp only [hi,dif_neg,mulVec,dotProduct,E,ite_mul,one_mul,zero_mul]
      have hh (j : J) : ¬ i = j.val := fun h => hi (by rw [h]; exact j.property)
      simp [hh]
  have hh : Fintype.card J ≤ Nat.card {i : I // 0 < hA.eigenvalues i-(q-d)} := by
    apply Compression.positive_index_le_of_quadratic _ W
    intro x hx
    let y := (V * E) *ᵥ x
    let z := E *ᵥ x
    let a := Uᵀ *ᵥ y
    have hy : y = V *ᵥ z := by simp [y,z,Matrix.mulVec_mulVec]
    have hvty : Vᵀ *ᵥ y = z := by rw [hy,Matrix.mulVec_mulVec,hVt,Matrix.one_mulVec]
    have hat : y = U *ᵥ a := by simp [a,Matrix.mulVec_mulVec,hU]
    have hAn : y ⬝ᵥ y = a ⬝ᵥ a := by
      conv_lhs => rhs; rw [hat]
      exact real_transpose_dot U y a
    have hBn : y ⬝ᵥ y = z ⬝ᵥ z := by
      conv_lhs => rhs; rw [hy]
      rw [real_transpose_dot,hvty]
    have hAq : y ⬝ᵥ (A *ᵥ y) = ∑ i, hA.eigenvalues i * (a i)^2 := by
      conv_lhs => rw [hM]
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,real_transpose_dot]
      exact real_dot_mulVec_diagonal _ _
    have hBq : y ⬝ᵥ (B *ᵥ y) = ∑ i, hB.eigenvalues i * (z i)^2 := by
      conv_lhs => rw [hN]
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,real_transpose_dot,hvty]
      exact real_dot_mulVec_diagonal _ _
    have hp : 0 < ∑ i, (hB.eigenvalues i-q)*(z i)^2 := by
      have hh : ∃ j : J, x j ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨j,hj⟩ := hh
      have hzj : z j.val = x j := by simpa [z,he,j.property] using (he x j.val)
      have hn (i : I) : 0 ≤ (hB.eigenvalues i-q)*(z i)^2 := by
        by_cases hi : q < hB.eigenvalues i
        · exact mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg _)
        · simp [z,he,hi]
      have hpj : 0 < (hB.eigenvalues j.val-q)*(z j.val)^2 :=
        mul_pos (sub_pos.mpr j.property) (sq_pos_of_ne_zero (hzj ▸ hj))
      exact hpj.trans_le (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ _))
    have hA' : ∑ i, (hA.eigenvalues i-(q-d))*(a i)^2 =
        y ⬝ᵥ (A *ᵥ y) - (q-d)*(y ⬝ᵥ y) := by
      rw [hAq,hAn]
      simp [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,dotProduct,pow_two]
    have hB' : ∑ i, (hB.eigenvalues i-q)*(z i)^2 =
        y ⬝ᵥ (B *ᵥ y) - q*(y ⬝ᵥ y) := by
      rw [hBq,hBn]
      simp [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,dotProduct,pow_two]
    change 0 < ∑ i, (hA.eigenvalues i-(q-d))*((W *ᵥ x) i)^2
    have hWa : W *ᵥ x = a := by simp [W,a,y,Matrix.mulVec_mulVec]
    rw [hB'] at hp
    rw [hWa,hA']
    nlinarith only [hp,hquad y]
  rw [Nat.card_eq_fintype_card]
  have hcard : Nat.card {i : I // 0 < hA.eigenvalues i-(q-d)} =
      Nat.card {i : I // q-d < hA.eigenvalues i} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => sub_pos))
  rw [← hcard]
  exact hh


/-- Entrywise perturbation gives a dimension-times-entry-bound error in
the quadratic form, independent of the sizes of the matrices. -/
theorem quadratic_le_of_entrywise {I : Type} [Fintype I]
    (A B : Matrix I I ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, |B i j - A i j| ≤ ε)
    (x : I → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) + ((Fintype.card I : ℝ)*ε)*(x ⬝ᵥ x) := by
  classical
  have hm (i j : I) :
      x i * (B i j * x j) - x i * (A i j * x j) ≤ ε * ((x i)^2 + (x j)^2)/2 := by
    rw [show x i*(B i j*x j)-x i*(A i j*x j) = (B i j-A i j)*(x i*x j) by ring]
    calc
      _ ≤ |(B i j-A i j)*(x i*x j)| := le_abs_self _
      _ ≤ ε*(|x i| * |x j|) := by
        simp only [abs_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
      _ ≤ _ := by
        have he : |x i| * |x j| ≤ ((x i)^2+(x j)^2)/2 := by
          nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
        have ht := mul_le_mul_of_nonneg_left he hε
        simpa only [mul_div_assoc] using ht
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun j _ => hm i j))
  simp only [Finset.sum_sub_distrib] at hsum
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  have hr : (∑ i : I, ∑ j : I, ε*((x i)^2+(x j)^2)/2) =
      (Fintype.card I : ℝ)*ε*(∑ i, x i*x i) := by
    have hpoint (i j : I) : ε*((x i)^2+(x j)^2)/2 =
        (ε/2)*(x i*x i)+(ε/2)*(x j*x j) := by ring
    simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hr] at hsum
  simpa only [← Finset.mul_sum] using (sub_le_iff_le_add.mp hsum).trans_eq (add_comm _ _)

noncomputable def orderedMatrixEigenvalues {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) : List ℝ :=
  (List.ofFn (fun i => hA.eigenvalues ((Fintype.equivFin I).symm i))).insertionSort (· ≥ ·)

theorem orderedMatrixEigenvalues_length {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    (orderedMatrixEigenvalues hA).length = Fintype.card I := by
  unfold orderedMatrixEigenvalues
  rw [(List.perm_insertionSort _ _).length_eq,List.length_ofFn]

theorem orderedMatrixEigenvalues_sorted {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    (orderedMatrixEigenvalues hA).Pairwise (· ≥ ·) :=
  List.sorted_insertionSort _ _

theorem orderedMatrixEigenvalues_tally {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (q : ℝ) :
    tally 1 q (orderedMatrixEigenvalues hA) = Nat.card {i : I // q < hA.eigenvalues i} := by
  classical
  unfold orderedMatrixEigenvalues
  rw [tally_perm 1 q (List.perm_insertionSort _ _)]
  let F := Fintype.equivFin I
  have he := F.symm.subtypeEquiv (p := fun i => q < hA.eigenvalues (F.symm i))
    (q := fun i => q < hA.eigenvalues i) (fun _ => Iff.rfl)
  rw [← Nat.card_congr he,Nat.card_eq_fintype_card]
  symm
  simpa only [one_mul,sub_pos] using (card_tally (fun i => hA.eigenvalues (F.symm i)) 1 q)

theorem orderedMatrixEigenvalue_le_of_quadratic {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (d : ℝ)
    (hquad : ∀ x : I → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) + d*(x ⬝ᵥ x))
    (i : ℕ) (hi : i < Fintype.card I) :
    (orderedMatrixEigenvalues hB)[i]! ≤ (orderedMatrixEigenvalues hA)[i]! + d := by
  by_contra! hh
  let q := (orderedMatrixEigenvalues hA)[i]! + d
  have hB' : i+1 ≤ tally 1 q (orderedMatrixEigenvalues hB) := by
    simpa [tally] using (filter_gt_index _ (orderedMatrixEigenvalues_sorted hB) q i
      (by rwa [orderedMatrixEigenvalues_length])).mpr hh
  have hcompare := spectral_count_of_quadratic_le hA hB q d hquad
  rw [← orderedMatrixEigenvalues_tally hB, ← orderedMatrixEigenvalues_tally hA] at hcompare
  have hA' := hB'.trans hcompare
  have hf := (filter_gt_index _ (orderedMatrixEigenvalues_sorted hA) (q-d) i
    (by rwa [orderedMatrixEigenvalues_length])).mp (by simpa [tally] using hA')
  dsimp [q] at hf
  linarith only [hf]

/-- Weyl-type Lipschitz estimate for each ordered eigenvalue in terms of an
entrywise bound, uniform even along a sequence with diverging eigenvalues. -/
theorem orderedMatrixEigenvalue_abs_sub_le {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i j, |B i j-A i j| ≤ ε) (i : ℕ) (hi : i < Fintype.card I) :
    |(orderedMatrixEigenvalues hB)[i]! - (orderedMatrixEigenvalues hA)[i]!| ≤
      (Fintype.card I : ℝ)*ε := by
  have hp := orderedMatrixEigenvalue_le_of_quadratic hA hB _ (quadratic_le_of_entrywise A B hε h) i hi
  have h' (i j : I) : |A i j-B i j| ≤ ε := by rw [abs_sub_comm]; exact h i j
  have hn := orderedMatrixEigenvalue_le_of_quadratic hB hA _ (quadratic_le_of_entrywise B A hε h') i hi
  exact abs_le.mpr ⟨by linarith only [hn],by linarith only [hp]⟩


open Filter
open scoped Topology

/-- Entrywise convergence of a perturbation to zero gives convergence of
each ordered eigenvalue difference to zero, with no convergence assumption
on the matrices themselves. -/
theorem tendsto_orderedMatrixEigenvalue_sub {I J : Type} [Fintype I] [DecidableEq I]
    (l : Filter J) (A B : J → Matrix I I ℝ)
    (hA : ∀ t, (A t).IsHermitian) (hB : ∀ t, (B t).IsHermitian)
    (h : ∀ i j, Tendsto (fun t => B t i j - A t i j) l (𝓝 0))
    (i : ℕ) (hi : i < Fintype.card I) :
    Tendsto (fun t => (orderedMatrixEigenvalues (hB t))[i]! -
      (orderedMatrixEigenvalues (hA t))[i]!) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/((Fintype.card I : ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : ∀ᶠ t in l, ∀ i j, |B t i j - A t i j| < δ := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp (h i j)) δ hδ
  filter_upwards [ht] with t ht'
  have he := orderedMatrixEigenvalue_abs_sub_le (hA t) (hB t) hδ.le
    (fun i j => (ht' i j).le) i hi
  have hsmall : (Fintype.card I : ℝ)*δ < ε := by
    have hh : ((Fintype.card I : ℝ)+1)*δ = ε := by
      dsimp [δ]; field_simp
    linarith only [hh,hδ]
  simpa only [Real.dist_eq,sub_zero] using he.trans_lt hsmall

end MultipartiteRigidityLean
