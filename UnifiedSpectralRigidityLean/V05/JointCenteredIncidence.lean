import UnifiedSpectralRigidityLean.V05.JointCoreBilinear

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Adjacency to x restricted to the core. -/
def coreAdjVector {I : Type} {r : ℕ} (G : Adj I) (lab : I→Option (Fin r)) (x : I) : I→ℝ :=
  fun v => if lab v=none then 0 else matrix G x v

def adjPartMass {I : Type} [Fintype I] {r : ℕ} (G : Adj I) (lab : I→Option (Fin r)) (x : I) (i : Fin r) : ℝ :=
  partSum lab (coreAdjVector G lab x) i

def centeredAdj {I : Type} [Fintype I] {r : ℕ} (G : Adj I) (lab : I→Option (Fin r)) (x : I) : I→ℝ :=
  fun v => coreAdjVector G lab x v - onParts lab (fun i => adjPartMass G lab x i / partMass lab i) v

theorem adjPartMass_bounds {I : Type} [Fintype I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I) (i : Fin r) :
    0≤adjPartMass G lab x i ∧ adjPartMass G lab x i≤partMass lab i := by
  constructor
  · unfold adjPartMass partSum coreAdjVector matrix
    apply Finset.sum_nonneg
    intro v _
    by_cases h : lab v=some i <;> by_cases h' : lab v=none <;> cases hb : G x v <;> simp [h,h',hb]
  · unfold adjPartMass partSum partMass
    apply Finset.sum_le_sum
    intro v _
    by_cases h : lab v=some i
    · cases hb : G x v <;> simp [h,coreAdjVector,matrix,hb]
    · simp [h]

theorem coreAdj_supported {I : Type} {r : ℕ} (G : Adj I) (lab : I→Option (Fin r)) (x : I) :
    SupportedOnCore lab (coreAdjVector G lab x) := by intro v hv; simp [coreAdjVector,hv]

theorem centeredAdj_supported {I : Type} [Fintype I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I) : SupportedOnCore lab (centeredAdj G lab x) := by
  intro v hv; simp [centeredAdj,coreAdjVector,onParts,hv]

theorem partSum_sub {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (v w : I→ℝ) (i : Fin r) :
    partSum lab (fun x => v x-w x) i=partSum lab v i-partSum lab w i := by
  unfold partSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _; split <;> simp_all

theorem centeredAdj_partSum_zero {I : Type} [Fintype I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I) (ha : ∀ i, 0<partMass lab i) (i : Fin r) :
    partSum lab (centeredAdj G lab x) i=0 := by
  unfold centeredAdj; rw [partSum_sub,onParts_sum]
  change adjPartMass G lab x i - partMass lab i*(adjPartMass G lab x i/partMass lab i)=0
  field_simp [(ha i).ne']

theorem onParts_dot {I : Type} [Fintype I] {r : ℕ} (lab : I→Option (Fin r)) (v : I→ℝ) (z : Fin r→ℝ) :
    v⬝ᵥ(onParts lab z)=∑ i, partSum lab v i*z i := by
  classical
  unfold dotProduct partSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  cases hx : lab x with
  | none => simp [hx,onParts]
  | some i => simp [hx,onParts,eq_comm,ite_mul]

theorem coreAdj_square {I : Type} {r : ℕ} (G : Adj I) (lab : I→Option (Fin r)) (x v : I) :
    (coreAdjVector G lab x v)^2=coreAdjVector G lab x v := by
  cases h : G x v <;> by_cases hc : lab v=none <;> simp [coreAdjVector,matrix,h,hc]

theorem centeredAdj_variance {I : Type} [Fintype I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I) (ha : ∀ i, 0<partMass lab i) :
    (centeredAdj G lab x)⬝ᵥ(centeredAdj G lab x)=
      ∑ i, adjPartMass G lab x i*(partMass lab i-adjPartMass G lab x i)/partMass lab i := by
  let f := coreAdjVector G lab x
  let z : Fin r→ℝ := fun i => adjPartMass G lab x i/partMass lab i
  let g := centeredAdj G lab x
  let w := onParts lab z
  have he : ∀ v, f v=g v+w v := by intro v; simp [f,g,w,z,centeredAdj]
  have horth : g⬝ᵥw=0 := by
    rw [onParts_dot]; simp [g,centeredAdj_partSum_zero G lab x ha]
  have hn : f⬝ᵥf=(g⬝ᵥg)+2*(g⬝ᵥw)+(w⬝ᵥw) := by
    unfold dotProduct
    have hp (v : I) : f v*f v=g v*g v+2*(g v*w v)+w v*w v := by rw [he v]; ring
    simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum]
  have hf : f⬝ᵥf=∑ i, adjPartMass G lab x i := by
    unfold dotProduct
    simp_rw [← pow_two,show ∀ v, (f v)^2=f v from coreAdj_square G lab x]
    exact (core_sum_parts lab f (coreAdj_supported G lab x)).symm
  have hw : w⬝ᵥw=∑ i, partMass lab i*(z i)^2 := onParts_norm lab z
  rw [hf,horth,hw,mul_zero,add_zero] at hn
  have hsum : (∑ i, adjPartMass G lab x i)-(∑ i, partMass lab i*(z i)^2)=
      ∑ i, adjPartMass G lab x i*(partMass lab i-adjPartMass G lab x i)/partMass lab i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    field_simp [(ha i).ne'] <;> ring
  linarith only [hn,hsum]

theorem centeredAdj_coupling {I : Type} [Fintype I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I) (ha : ∀ i, 0<partMass lab i) :
    (centeredAdj G lab x)⬝ᵥ(coreAdjVector G lab x)=(centeredAdj G lab x)⬝ᵥ(centeredAdj G lab x) := by
  let g := centeredAdj G lab x
  let z : Fin r→ℝ := fun i => adjPartMass G lab x i/partMass lab i
  have horth : g⬝ᵥ(onParts lab z)=0 := by rw [onParts_dot]; simp [g,centeredAdj_partSum_zero G lab x ha]
  have he (v : I) : coreAdjVector G lab x v=g v+onParts lab z v := by simp [g,z,centeredAdj]
  have h : g⬝ᵥ(coreAdjVector G lab x)=g⬝ᵥg+g⬝ᵥ(onParts lab z) := by
    unfold dotProduct
    simp_rw [he,mul_add,Finset.sum_add_distrib]
  exact h.trans (by rw [horth,add_zero])

/-- The centered column is in the nullspace of the core quadratic form. -/
theorem centeredAdj_core_form {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (x : I)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (ha : ∀ i, 0<partMass lab i) (u : I→ℝ) (hu : SupportedOnCore lab u) :
    u⬝ᵥ(matrix G*ᵥ(centeredAdj G lab x))=0 :=
  core_bilinear_centered G lab hcore u _ hu (centeredAdj_supported G lab x) (centeredAdj_partSum_zero G lab x ha)

end
end UnifiedSpectralRigidityLean.V05
