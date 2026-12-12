import Mathlib

namespace MultipartiteRigidityLean
open Filter
open scoped Topology

/-- A quadratic expansion with a coefficient converging to c.
The parameter may tend to zero along any filter. -/
def QuadraticJet {J R : Type} [Add R] [SMul ℝ R] [TopologicalSpace R]
    (l : Filter J) (t : J → ℝ) (f : J → R) (a b c : R) : Prop :=
  ∃ k : J → R, Tendsto k l (𝓝 c) ∧
    ∀ᶠ j in l, f j = a + t j • b + (t j)^2 • k j

namespace QuadraticJet
variable {J R : Type} [Ring R] [Algebra ℝ R] [TopologicalSpace R]
  [IsTopologicalRing R] [ContinuousSMul ℝ R]
  {l : Filter J} {t : J → ℝ} {f g : J → R} {a b c x y z : R}

theorem mul (hf : QuadraticJet l t f a b c) (hg : QuadraticJet l t g x y z)
    (ht : Tendsto t l (𝓝 0)) :
    QuadraticJet l t (fun j => f j * g j) (a*x) (a*y + b*x) (a*z+b*y+c*x) := by
  obtain ⟨C,hC,heC⟩ := hf
  obtain ⟨Z,hZ,heZ⟩ := hg
  let k (j : J) :=
    a*Z j + b*y + C j*x + t j • (b*Z j + C j*y) + (t j)^2 • (C j*Z j)
  refine ⟨k,?_,?_⟩
  · have h := ((((tendsto_const_nhds (x := a)).mul hZ).add (tendsto_const_nhds (x := b*y))).add
        (hC.mul (tendsto_const_nhds (x := x)))).add
        (ht.smul (((tendsto_const_nhds (x := b)).mul hZ).add (hC.mul (tendsto_const_nhds (x := y)))))
    have h' := h.add ((ht.pow 2).smul (hC.mul hZ))
    simpa [k,show (2:ℕ) ≠ 0 by decide] using h'
  · filter_upwards [heC,heZ] with j hjC hjZ
    rw [hjC,hjZ]
    dsimp [k]
    simp only [add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul]
    module

theorem sub (hf : QuadraticJet l t f a b c) (hg : QuadraticJet l t g x y z) :
    QuadraticJet l t (fun j => f j-g j) (a-x) (b-y) (c-z) := by
  obtain ⟨C,hC,heC⟩ := hf
  obtain ⟨Z,hZ,heZ⟩ := hg
  refine ⟨fun j => C j-Z j,hC.sub hZ,?_⟩
  filter_upwards [heC,heZ] with j hjC hjZ
  rw [hjC,hjZ]
  module

/-- Cancelling the first two coefficients leaves an actual second-order
coefficient, not merely a bounded error. -/
theorem rescale (hf : QuadraticJet l t f a b c)
    (ht : ∀ᶠ j in l, t j ≠ 0) :
    Tendsto (fun j => ((t j)^2)⁻¹ • (f j-a-t j • b)) l (𝓝 c) := by
  obtain ⟨C,hC,heC⟩ := hf
  apply hC.congr'
  filter_upwards [heC,ht] with j hj hne
  rw [hj]
  have ht2 : (t j)^2 ≠ 0 := pow_ne_zero _ hne
  rw [show a+t j • b+(t j)^2 • C j-a-t j • b = (t j)^2 • C j by abel,
      smul_smul,inv_mul_cancel₀ ht2,one_smul]

end QuadraticJet
end MultipartiteRigidityLean
