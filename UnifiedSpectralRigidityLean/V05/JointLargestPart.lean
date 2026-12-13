import UnifiedSpectralRigidityLean.V05.JointCoreBilinear
import MultipartiteRigidityLean.CorePair

/-! Largest-part estimate on an actual labelled core. The test vector is
constant on the largest part and on an arbitrary collection of normal parts.
No normalization by a square root is required. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix
noncomputable section

/-- A finite sum supported on one coordinate and a disjoint set. -/
theorem singleton_and_set_sum {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (S : Finset I) (hj : j∉S) (f : I→ℝ) (A B : ℝ) :
    (∑ i, f i*(if i=j then A else if i∈S then B else 0))=
      f j*A + (∑ i∈S, f i)*B := by
  classical
  have he (i : I) : f i*(if i=j then A else if i∈S then B else 0)=
      (if i=j then f i*A else 0)+(if i∈S then f i*B else 0) := by
    by_cases h : i=j
    · subst i; simp [hj]
    · by_cases h' : i∈S <;> simp [h,h']
  simp_rw [he,Finset.sum_add_distrib]
  rw [← Finset.sum_filter (p := fun i => i ∈ S)]
  have hS : Finset.univ.filter (fun i => i∈S)=S := by ext i; simp
  rw [hS,← Finset.sum_mul]
  simp

/-- Graph-level version of `largest_part_excess`. The least eigenvalue
bound is the only spectral hypothesis. -/
theorem largest_part_graph {N k r n : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) {D : ℝ} (hD : 0≤D)
    (hmin : ∀ x∈xs, -(n:ℝ)-D≤x)
    (lab : Fin N→Option (Fin k))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (j : Fin k) (S : Finset (Fin k)) (hj : j∉S)
    (hn : 0<n) (hr : 0<r) (hm : (r:ℝ)/2≤S.card)
    (hsize : ∀ i∈S, partMass lab i=n)
    (ha : (n:ℝ)≤partMass lab j) (ha' : partMass lab j≤(r:ℝ)*n) :
    partMass lab j-(n:ℝ)≤3*D := by
  classical
  let a := partMass lab j
  let b := (S.card:ℝ)*(n:ℝ)
  let z (i : Fin k) : ℝ := if i=j then b else if i∈S then -a else 0
  have hsum : ∑ i∈S, partMass lab i=b := by
    calc
      _ = ∑ _i∈S, (n:ℝ) := Finset.sum_congr rfl hsize
      _ = _ := by simp [b,nsmul_eq_mul]
  have hsqsum : ∑ i∈S, (partMass lab i)^2=b*(n:ℝ) := by
    calc
      _ = ∑ _i∈S, (n:ℝ)^2 := Finset.sum_congr rfl (fun i hi => by rw [hsize i hi])
      _ = _ := by simp [b,nsmul_eq_mul,pow_two,mul_assoc]
  have hz : ∑ i, partMass lab i*z i=0 := by
    change (∑ i, partMass lab i*(if i=j then b else if i∈S then -a else 0))=0
    rw [singleton_and_set_sum j S hj,hsum]
    change a*b+b*(-a)=0
    ring
  have hzsq (i : Fin k) : (z i)^2=if i=j then b^2 else if i∈S then a^2 else 0 := by
    by_cases h : i=j <;> by_cases h' : i∈S <;> simp [z,h,h']
  have hv : (onParts lab z)⬝ᵥ(onParts lab z)=a*b^2+b*a^2 := by
    rw [onParts_norm]
    simp_rw [hzsq]
    rw [singleton_and_set_sum j S hj,hsum]
  have hq : (onParts lab z)⬝ᵥ(matrix G*ᵥ(onParts lab z))= -(a^2*b^2+b*n*a^2) := by
    rw [onParts_zero_sum_quadratic G lab hcore z hz]
    simp_rw [hzsq]
    rw [singleton_and_set_sum j S hj,hsqsum]
  have hl := spectrum_quadratic_lower G hG hx hmin (onParts lab z)
  rw [hv,hq] at hl
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hap : 0<a := hnR.trans_le ha
  have hbp : 0<b := by dsimp [b]; exact mul_pos (by linarith) hnR
  have hprod : a*b*((a-n)*b-D*(a+b))≤0 := by
    change (-(n:ℝ)-D)*(a*b^2+b*a^2)≤ -(a^2*b^2+b*n*a^2) at hl
    nlinarith only [hl]
  have hbnd : (a-n)*b≤D*(a+b) := by
    by_contra! hbad
    exact (not_lt_of_ge hprod) (mul_pos (mul_pos hap hbp) (sub_pos.mpr hbad))
  have hdiv : (a-n)*b/(a+b)≤D := (div_le_iff₀ (by positivity)).mpr hbnd
  exact largest_part_excess hnR hrR hm ha ha' hD hdiv

end
end UnifiedSpectralRigidityLean.V05
