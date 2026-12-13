import UnifiedSpectralRigidityLean.V05.JointUniformWeyl
import UnifiedSpectralRigidityLean.V05.JointTopRotation

/-! Entrywise Cayley estimates, valid on arbitrary finite index sets.
The inverse bound uses skew symmetry, not smallness of the generator. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section

def EntryBound {I J : Type} (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ a

namespace EntryBound
variable {I J K : Type}

theorem mono {A : Matrix I J ℝ} {a b : ℝ} (h : EntryBound A a) (hab : a ≤ b) :
    EntryBound A b := fun i j => (h i j).trans hab

theorem zero (a : ℝ) (ha : 0 ≤ a) : EntryBound (0 : Matrix I J ℝ) a := by
  intro i j; simpa using ha

theorem neg {A : Matrix I J ℝ} {a : ℝ} (h : EntryBound A a) : EntryBound (-A) a := by
  intro i j; simpa using h i j

theorem transpose {A : Matrix I J ℝ} {a : ℝ} (h : EntryBound A a) : EntryBound Aᵀ a :=
  fun i j => h j i

theorem add {A B : Matrix I J ℝ} {a b : ℝ} (hA : EntryBound A a) (hB : EntryBound B b) :
    EntryBound (A+B) (a+b) := by
  intro i j
  exact (abs_add_le _ _).trans (add_le_add (hA i j) (hB i j))

theorem sub {A B : Matrix I J ℝ} {a b : ℝ} (hA : EntryBound A a) (hB : EntryBound B b) :
    EntryBound (A-B) (a+b) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

theorem smul {A : Matrix I J ℝ} {a : ℝ} (hA : EntryBound A a) (c : ℝ) :
    EntryBound (c • A) (|c| *a) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)

theorem mul [Fintype J] {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hB : EntryBound B b) (hA : EntryBound A a) :
    EntryBound (A*B) ((Fintype.card J:ℝ)*a*b) := by
  intro i k
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ j, |A i j*B j k| := by
      apply abs_le.mpr
      have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset J))
        (fun j _ => neg_abs_le (A i j*B j k))
      have h₂ := Finset.sum_le_sum (s := (Finset.univ : Finset J))
        (fun j _ => le_abs_self (A i j*B j k))
      rw [Finset.sum_neg_distrib] at h₁
      exact ⟨h₁,h₂⟩
    _ ≤ ∑ _j : J, a*b := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _) ha)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem blocks {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J I ℝ}
    {D : Matrix J J ℝ} {a : ℝ} (hA : EntryBound A a) (hB : EntryBound B a)
    (hC : EntryBound C a) (hD : EntryBound D a) : EntryBound (Matrix.fromBlocks A B C D) a := by
  rintro (i|i) (j|j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

theorem diagonalBlocks {A : Matrix I I ℝ} {D : Matrix J J ℝ} {a : ℝ}
    (ha : 0≤a) (hA : EntryBound A a) (hD : EntryBound D a) :
    EntryBound (V05.diagonalBlocks A D) a :=
  blocks hA (zero _ ha) (zero _ ha) hD

theorem offDiagonalBlocks {B : Matrix I J ℝ} {a : ℝ} (ha : 0≤a) (hB : EntryBound B a) :
    EntryBound (V05.offDiagonalBlocks B) a :=
  blocks (zero _ ha) hB hB.transpose (zero _ ha)

theorem generator {B : Matrix I J ℝ} {a : ℝ} (ha : 0≤a) (hB : EntryBound B a) :
    EntryBound (sylvesterGenerator B) a :=
  blocks (zero _ ha) hB.neg hB.transpose (zero _ ha)
end EntryBound

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each column v of (1+K/2)⁻¹ satisfies ∑vᵢ²=vⱼ. This gives an
entrywise bound of one even when K is arbitrarily large. -/
theorem cayley_inverse_entry_bound (K A : Matrix I I ℝ) (hk : Kᵀ = -K)
    (hA : cayleyA K*A=1) : EntryBound A 1 := by
  classical
  intro i j
  let v : I → ℝ := fun p => A p j
  have he (p : I) : v p + (1/2:ℝ)*(∑ q, K p q*v q) = if p=j then 1 else 0 := by
    have h := congrFun (congrFun hA p) j
    simpa [cayleyA,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,add_mul,Finset.sum_add_distrib,ite_mul,mul_assoc,Finset.mul_sum,v] using h
  have hsum : ∑ p, v p*(v p+(1/2:ℝ)*(∑ q, K p q*v q)) = v j := by
    simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hx : (∑ p, v p*(1/2:ℝ)*(∑ q, K p q*v q)) =
      (1/2:ℝ)*(∑ p, ∑ q, v p*(K p q*v q)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp only [mul_add,Finset.sum_add_distrib,← pow_two,← mul_assoc] at hsum
  rw [hx,skew_quadratic_zero K hk v,mul_zero,add_zero] at hsum
  have hsingle (p : I) : v p^2 ≤ ∑ q, v q^2 :=
    Finset.single_le_sum (fun q _ => sq_nonneg (v q)) (Finset.mem_univ p)
  have hj := hsingle j
  rw [hsum] at hj
  have hj1 : v j ≤ 1 := by nlinarith only [hj,sq_nonneg (v j-1)]
  have hi := hsingle i
  rw [hsum] at hi
  change |v i|≤1
  apply abs_le.mpr
  constructor <;> nlinarith only [hi,hj1,sq_nonneg (v i-1),sq_nonneg (v i+1)]

/-- The commutator bound depends only on the cardinality of the index set. -/
theorem entry_commutator_bound (X K : Matrix I I ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hX : EntryBound X a) (hK : EntryBound K b) :
    EntryBound (commutator X K) (2*(Fintype.card I:ℝ)*a*b) := by
  have h := (EntryBound.mul ha hK hX).sub (EntryBound.mul hb hX hK)
  convert h using 1 <;> ring

/-- Explicit finite-dimensional residual, without a bound on X₀. -/
theorem entry_cayley_error_bound (X K : Matrix I I ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hX : EntryBound X a) (hK : EntryBound K b) :
    EntryBound (cayleyError X K)
      ((5/4:ℝ)*(Fintype.card I:ℝ)^2*a*b^2+(1/4:ℝ)*(Fintype.card I:ℝ)^3*a*b^3) := by
  let N : ℝ := Fintype.card I
  have hN : 0≤N := by positivity
  have hc := entry_commutator_bound X K a b ha hb hX hK
  have hcc := entry_commutator_bound (commutator X K) K (2*N*a*b) b (by positivity) hb hc hK
  have hKXK := EntryBound.mul (show 0≤N*b*a by positivity) hK (EntryBound.mul hb hX hK)
  have hKcK := EntryBound.mul (show 0≤N*b*(2*N*a*b) by positivity) hK
    (EntryBound.mul hb hc hK)
  have h := (((hcc.smul (1/4)).sub (hKXK.smul (1/4))).add (hKcK.smul (1/8)))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4),abs_of_pos (by norm_num : (0:ℝ) < 1/8)] at h
  convert h using 1 <;> dsimp [N] <;> ring

/-- Weyl after a Cayley elimination, with an imperfect Sylvester solve.
The bound is explicit even if the size of X₀ diverges. -/
theorem entry_cayley_weyl (X₀ X₁ K : Matrix I I ℝ) (a b d : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (hk : Kᵀ = -K)
    (hX : EntryBound X₁ a) (hK : EntryBound K b)
    (hdef : EntryBound (commutator X₀ K+X₁) d)
    (hQ : (X₀+X₁).IsHermitian) (hM : (cayleyTarget X₀ X₁ K).IsHermitian)
    (i : ℕ) (hi : i<Fintype.card I) :
    |(orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hM)[i]!| ≤
      (Fintype.card I:ℝ)^3*(d+(5/4:ℝ)*(Fintype.card I:ℝ)^2*a*b^2+
        (1/4:ℝ)*(Fintype.card I:ℝ)^3*a*b^3) := by
  let N : ℝ := Fintype.card I
  let E := (5/4:ℝ)*N^2*a*b^2+(1/4:ℝ)*N^3*a*b^3
  obtain ⟨AI,BI,hAI,hAI',hBI,hBI'⟩ := cayley_inverses K hk
  have hAi := cayley_inverse_entry_bound K AI hk hAI'
  have hBi : EntryBound BI 1 := by
    apply cayley_inverse_entry_bound (-K) BI (by rw [Matrix.transpose_neg,hk])
    simpa [cayleyA,cayleyB,smul_neg,sub_eq_add_neg] using hBI'
  let U := cayleyA K*BI
  have hU : Uᵀ*U=1 := cayley_orthogonal K BI hk hBI' hBI
  have hUU : U*Uᵀ=1 := Matrix.mul_eq_one_comm.mp hU
  have hUt : Uᵀ=AI*cayleyB K := cayley_transpose_inverse K AI BI hk hAI hBI
  have hrot : (Uᵀ*(X₀+X₁)*U).IsHermitian := by
    apply (real_isHermitian_iff_transpose _).2
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,(real_isHermitian_iff_transpose _).1 hQ,Matrix.mul_assoc]
  have hE : EntryBound (cayleyError X₁ K) E := entry_cayley_error_bound X₁ K a b ha hb hX hK
  have hR : EntryBound ((commutator X₀ K+X₁)+cayleyError X₁ K) (d+E) := hdef.add hE
  have hR' := EntryBound.mul (show 0≤N*1*(d+E) by dsimp [N,E]; positivity) hBi
    (EntryBound.mul (by norm_num : (0:ℝ)≤1) hR hAi)
  have he : EntryBound (Uᵀ*(X₀+X₁)*U-cayleyTarget X₀ X₁ K) (N^2*(d+E)) := by
    rw [hUt,show U=cayleyA K*BI from rfl,cayley_conjugation_with_defect X₀ X₁ K AI BI hAI hBI']
    convert hR' using 1 <;> ring
  have hw := rotated_weyl_bound hQ hM hUU hrot (show 0≤N^2*(d+E) by dsimp [E]; positivity)
    (fun i j => he i j) i hi
  convert hw using 1 <;> dsimp [N,E] <;> ring

end
end UnifiedSpectralRigidityLean.V05
