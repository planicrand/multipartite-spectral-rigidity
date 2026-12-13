import UnifiedSpectralRigidityLean.V05.JointIncidenceBudget

/-! Exact core bilinear identities on the ambient vertex set. These avoid
normalization and are used by the remaining two compression arguments. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

abbrev SupportedOnCore {I : Type} {r : ℕ} (lab : I→Option (Fin r)) (v : I→ℝ) : Prop :=
  ∀ x, lab x=none → v x=0

def partSum {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (v : I→ℝ) (i : Fin r) : ℝ :=
  ∑ x, if lab x=some i then v x else 0

theorem core_sum_parts {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (v : I→ℝ)
    (hv : SupportedOnCore lab v) : (∑ i, partSum lab v i)=∑ x, v x := by
  classical
  unfold partSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  cases h : lab x with
  | none => simp [h,hv x h]
  | some i => simp [h,eq_comm]

/-- The full bilinear form of a complete multipartite core, for arbitrary
supported vectors, not just the part-constant ones. -/
theorem core_bilinear {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r))
    (hcore : ∀ x y i j, lab x=some i → lab y=some j → G x y=decide (i≠j))
    (u v : I→ℝ) (hu : SupportedOnCore lab u) (hv : SupportedOnCore lab v) :
    u⬝ᵥ(matrix G*ᵥv)=(∑ x, u x)*(∑ y, v y)-∑ i, partSum lab u i*partSum lab v i := by
  classical
  let f (i : Fin r) (x : I) := if lab x=some i then u x else 0
  let g (i : Fin r) (x : I) := if lab x=some i then v x else 0
  have hpoint (x y : I) : u x*(matrix G x y*v y)=u x*v y-∑ i, f i x*g i y := by
    cases hx : lab x with
    | none => simp [hu x hx,f,hx]
    | some i =>
      cases hy : lab y with
      | none => simp [hv y hy,g,hy]
      | some j =>
        by_cases h : i=j
        · subst j
          simp [matrix,hcore x y i i hx hy,f,g,hx,hy,eq_comm,ite_mul,mul_ite]
        · simp [matrix,hcore x y i j hx hy,f,g,hx,hy,h,Ne.symm h,eq_comm,ite_mul,mul_ite]
  have hsum : (∑ x, ∑ y, ∑ i, f i x*g i y)=∑ i, partSum lab u i*partSum lab v i := by
    calc
      _ = ∑ x, ∑ i, ∑ y, f i x*g i y := by
        apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ i, ∑ x, f i x*(∑ y, g i y) := by
        simp_rw [← Finset.mul_sum]; exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_mul]; rfl
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  simp_rw [hpoint,Finset.sum_sub_distrib]
  rw [hsum]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]

/-- A constant on a labelled part, extended by zero on exceptional vertices. -/
def onParts {I : Type} {r : ℕ} (lab : I→Option (Fin r)) (z : Fin r→ℝ) : I→ℝ :=
  fun x => (lab x).elim 0 z

theorem onParts_supported {I : Type} {r : ℕ} (lab : I→Option (Fin r)) (z : Fin r→ℝ) :
    SupportedOnCore lab (onParts lab z) := by intro x hx; simp [onParts,hx]

theorem onParts_sum {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (z : Fin r→ℝ)
    (i : Fin r) : partSum lab (onParts lab z) i=partMass lab i*z i := by
  unfold partSum partMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : lab x=some i <;> simp [onParts,h]

theorem onParts_norm {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (z : Fin r→ℝ) :
    (onParts lab z)⬝ᵥ(onParts lab z)=∑ i, partMass lab i*(z i)^2 := by
  have h : (fun x => (onParts lab z x)*(onParts lab z x))=onParts lab (fun i => (z i)^2) := by
    funext x; cases hx : lab x <;> simp [onParts,hx,pow_two]
  unfold dotProduct
  rw [h,← core_sum_parts lab _ (onParts_supported lab _)]
  simp_rw [onParts_sum]

/-- The negative Rayleigh form on the zero-sum part-constant subspace. -/
theorem onParts_zero_sum_quadratic {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r))
    (hcore : ∀ x y i j, lab x=some i → lab y=some j → G x y=decide (i≠j))
    (z : Fin r→ℝ) (hz : ∑ i, partMass lab i*z i=0) :
    (onParts lab z)⬝ᵥ(matrix G*ᵥ(onParts lab z))= -(∑ i, (partMass lab i)^2*(z i)^2) := by
  rw [core_bilinear G lab hcore _ _ (onParts_supported lab z) (onParts_supported lab z),
    ← core_sum_parts lab _ (onParts_supported lab z)]
  simp_rw [onParts_sum,hz,zero_mul,zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; ring

/-- The core bilinear form is zero whenever one supported vector has zero
sum on every part. -/
theorem core_bilinear_centered {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r))
    (hcore : ∀ x y i j, lab x=some i → lab y=some j → G x y=decide (i≠j))
    (u v : I→ℝ) (hu : SupportedOnCore lab u) (hv : SupportedOnCore lab v)
    (hz : ∀ i, partSum lab v i=0) : u⬝ᵥ(matrix G*ᵥv)=0 := by
  rw [core_bilinear G lab hcore u v hu hv,← core_sum_parts lab v hv]
  simp [hz]

end
end UnifiedSpectralRigidityLean.V05
