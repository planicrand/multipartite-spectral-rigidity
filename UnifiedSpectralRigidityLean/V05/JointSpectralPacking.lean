import UnifiedSpectralRigidityLean.V05.JointPacking
import MultipartiteRigidityLean.CoreDensity
import MultipartiteRigidityLean.MatrixPerturbation

/-! Dimension-free spectral packing estimates. No fixed-r rank bound is used. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Diagonal entries of an orthogonal projection are in [0,1]. -/
theorem projection_diagonal_bounds {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hs : Pᵀ=P) (hi : P*P=P) (i : I) :
    0≤P i i ∧ P i i≤1 := by
  have hentry (j : I) : P j i=P i j := congrFun (congrFun hs i) j
  have hd : P i i = ∑ j, (P i j)^2 := by
    calc
      _ = (P*P) i i := by rw [hi]
      _ = _ := by simp [Matrix.mul_apply,hentry,pow_two]
  have hp : 0≤P i i := by rw [hd]; positivity
  have hsq : (P i i)^2≤P i i := by
    conv_rhs => rw [hd]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (P i j)) (Finset.mem_univ i)
  refine ⟨hp, ?_⟩
  by_contra! h
  have hh := mul_pos (show 0<P i i by linarith) (sub_pos.mpr h)
  nlinarith only [hsq,hh]

/-- Row squares of an orthonormal family, even for rectangular matrices. -/
theorem orthogonal_row_budget {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (W : Matrix I J ℝ) (hW : Wᵀ*W=1) (i : I) :
    (∑ j, (W i j)^2)≤1 := by
  let P := W*Wᵀ
  have hs : Pᵀ=P := by simp [P,Matrix.transpose_mul]
  have hi : P*P=P := by
    calc
      _ = W*(Wᵀ*W)*Wᵀ := by simp only [P, Matrix.mul_assoc]
      _ = _ := by rw [hW,Matrix.mul_one]
  have hd : P i i = ∑ j, (W i j)^2 := by simp [P,Matrix.mul_apply,pow_two]
  rw [← hd]
  exact (projection_diagonal_bounds P hs hi i).2

/-- Sum of squares of all entries of an orthonormal column family. -/
theorem orthogonal_column_mass {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (W : Matrix I J ℝ) (hW : Wᵀ*W=1) : ∑ i, ∑ j, (W i j)^2 = Fintype.card J := by
  have hc (j : J) : ∑ i, (W i j)^2 = 1 := by
    have h := congrFun (congrFun hW j) j
    simpa [Matrix.mul_apply,pow_two] using h
  rw [Finset.sum_comm]
  simp [hc]

/-- A finite diagonal Rayleigh budget. The top direction has index a;
all other positive eigenvalues have squared mass at most D². -/
theorem diagonal_packing_budget {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (lam f : I → ℝ) (W : Matrix I J ℝ) (a : I)
    (D : ℝ) (hD : 0≤D) (hW : Wᵀ*W=1)
    (hf : ∑ i, (f i)^2=1) (horth : ∀ j, ∑ i, W i j*f i=0)
    (htop : 2*D≤lam a) (hrest : ∀ i, i≠a → lam i≤D)
    (htail : ∑ i, (if i=a then 0 else max 0 (lam i))^2≤D^2)
    (hmean : lam a-(∑ i, lam i*(f i)^2)≤4*D)
    (hRayleigh : ∀ j, (∑ i, lam i*(W i j)^2)=1/3) :
    (Fintype.card J:ℝ)≤48*D+9*D^2 := by
  let p (i : I) := ∑ j, (W i j)^2
  let mu (i : I) := if i=a then 0 else max 0 (lam i)
  have hp (i : I) : 0≤p i ∧ p i≤1 := ⟨by dsimp [p]; positivity,orthogonal_row_budget W hW i⟩
  let Z : Matrix I (J ⊕ Fin 1) ℝ := fun i j => Sum.elim (W i) (fun _ => f i) j
  have hZ : Zᵀ*Z=1 := by
    ext j k
    cases j with
    | inl j =>
      cases k with
      | inl k => simpa [Z, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hW j) k
      | inr k => simpa [Z,Matrix.mul_apply,Matrix.one_apply] using horth j
    | inr j =>
      cases k with
      | inl k => simpa [Z,Matrix.mul_apply,Matrix.one_apply,mul_comm] using horth k
      | inr k =>
        have hk : j=k := Subsingleton.elim _ _
        subst k
        simpa [Z,Matrix.mul_apply,pow_two] using hf
  have hrow : p a+(f a)^2≤1 := by
    simpa [Z,p,Fintype.sum_sum_type] using orthogonal_row_budget Z hZ a
  have hloss : (lam a-D)*(1-(f a)^2)≤4*D := by
    have hpoint (i : I) : lam i*(f i)^2 ≤
        D*(f i)^2 + if i=a then (lam a-D)*(f a)^2 else 0 := by
      by_cases h : i=a
      · subst i; simp <;> ring_nf <;> rfl
      · simp only [h,if_false,add_zero]
        exact mul_le_mul_of_nonneg_right (hrest i h) (sq_nonneg _)
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hf,mul_one,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    linarith only [hh,hmean]
  have htopMass : lam a*p a≤8*D := by
    have h1 : lam a*p a≤lam a*(1-(f a)^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrow]) (by linarith)
    have h2 : lam a*(1-(f a)^2)≤2*((lam a-D)*(1-(f a)^2)) := by
      nlinarith only [mul_nonneg (show 0≤lam a-2*D by linarith) (show 0≤1-(f a)^2 by linarith [hrow,(hp a).1])]
    linarith only [h1,h2,hloss]
  have hm : ∀ i, 0 ≤ mu i := by intro i; dsimp [mu]; split <;> positivity
  have htrace : ∑ i, p i≤(Fintype.card J:ℝ) := (orthogonal_column_mass W hW).le
  have htailMass := positive_projection_budget mu p D (Fintype.card J:ℝ) hD
    (Nat.cast_nonneg _) hm hp htail htrace
  have hpoint (i : I) : lam i*p i ≤ (if i=a then lam a*p a else 0)+mu i*p i := by
    by_cases hi : i=a
    · subst i; simp [mu]
    · simp only [mu,hi,if_false,zero_add]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hp i).1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hsum
  have hmass : ∑ i, lam i*p i = (Fintype.card J:ℝ)/3 := by
    simp_rw [p,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hRayleigh,div_eq_mul_inv,nsmul_eq_mul]
  rw [hmass] at hsum
  have hq : (Fintype.card J:ℝ)/3≤8*D+D*Real.sqrt (Fintype.card J:ℝ) := by
    linarith only [hsum,htopMass,htailMass]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card J) : (0:ℝ)≤Fintype.card J)
  nlinarith only [hq,hs,sq_nonneg (Real.sqrt (Fintype.card J:ℝ)-3*D)]

/-- Transfer the previous budget through an actual orthogonal diagonalization.
The hypotheses are spectral and Rayleigh conditions, not graph structure. -/
theorem matrix_packing_budget {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A U : Matrix I I ℝ) (lam : I → ℝ)
    (V : Matrix I J ℝ) (f : I → ℝ) (a : I) (D : ℝ)
    (hD : 0≤D) (hU : U*Uᵀ=1) (hUt : Uᵀ*U=1) (hA : A=U*diagonal lam*Uᵀ)
    (hV : Vᵀ*V=1) (hf : f⬝ᵥf=1) (horth : Vᵀ*ᵥf=0)
    (htop : 2*D≤lam a) (hrest : ∀ i, i≠a → lam i≤D)
    (htail : ∑ i, (if i=a then 0 else max 0 (lam i))^2≤D^2)
    (hmean : lam a-f⬝ᵥ(A*ᵥf)≤4*D)
    (hRayleigh : ∀ j, (fun i => V i j)⬝ᵥ(A*ᵥ(fun i => V i j))=1/3) :
    (Fintype.card J:ℝ)≤48*D+9*D^2 := by
  let W := Uᵀ*V
  let g := Uᵀ*ᵥf
  have hW : Wᵀ*W=1 := by
    calc
      _ = Vᵀ*(U*Uᵀ)*V := by simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,hV]
  have hf' : ∑ i, (g i)^2=1 := by
    have he : U*ᵥg=f := by simp [g,Matrix.mulVec_mulVec,hU]
    have hh := real_transpose_dot U f g
    rw [he] at hh
    simpa [g,dotProduct,pow_two,hf] using hh.symm.trans hf
  have horth' (j : J) : ∑ i, W i j*g i=0 := by
    have hh : Wᵀ*ᵥg=0 := by
      simp only [W,g,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc,hU,Matrix.mul_one]
      exact horth
    have he := congrFun hh j
    simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply] using he
  have hquad (x : I → ℝ) : x⬝ᵥ(A*ᵥx)=∑ i, lam i*((Uᵀ*ᵥx) i)^2 := by
    rw [hA,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,real_transpose_dot]
    exact real_dot_mulVec_diagonal _ _
  rw [hquad] at hmean
  apply diagonal_packing_budget lam g W a D hD hW hf' horth' htop hrest htail hmean
  intro j
  have hh := hRayleigh j
  rw [hquad] at hh
  simpa [W,Matrix.mul_apply,Matrix.mulVec,dotProduct] using hh

/-- Explicit relaxed constant: the coarse edge-moment estimate is sufficient
for the packing argument, and avoids the sharp trace-zero coefficient. -/
theorem mean_degree_deficit {R N D l edges : ℝ} (hD : 0≤D) (hN : 0<N)
    (hND : D≤N) (hl : l≤R+D) (hedge : R*N-2*D*N-D^2≤edges) :
    l-edges/N≤4*D := by
  have hh : D^2≤D*N := by nlinarith only [mul_nonneg hD (sub_nonneg.mpr hND)]
  have h : R-3*D≤edges/N := (le_div_iff₀ hN).mpr (by nlinarith only [hh,hedge])
  linarith

end
end UnifiedSpectralRigidityLean.V05
