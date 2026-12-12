import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace UnifiedSpectralRigidityLean
open scoped BigOperators

theorem square_sub_self_two_mul (x : ℤ) : ∃ k : ℤ, x^2 = x+2*k := by
  have h : x = 2*(x/2) ∨ x = 2*(x/2)+1 := by omega
  rcases h with h | h
  · refine ⟨2*(x/2)^2-x/2, ?_⟩
    calc
      x^2 = (2*(x/2))^2 := congrArg (·^2) h
      _ = (2*(x/2))+2*(2*(x/2)^2-x/2) := by ring
      _ = _ := by rw [← h]
  · refine ⟨2*(x/2)^2+x/2, ?_⟩
    calc
      x^2 = (2*(x/2)+1)^2 := congrArg (·^2) h
      _ = (2*(x/2)+1)+2*(2*(x/2)^2+x/2) := by ring
      _ = _ := by rw [← h]

/-- The off-diagonal entries in the trace sum pair with their transposes. -/
theorem trace_square_sub_trace_two_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ k : ℤ, (A*A).trace = A.trace+2*k := by
  induction n with
  | zero => exact ⟨0, by simp [Matrix.trace]⟩
  | succ n ih =>
    let B : Matrix (Fin n) (Fin n) ℤ := fun i j => A i.succ j.succ
    obtain ⟨u,hu⟩ := ih B
    obtain ⟨v,hv⟩ := square_sub_self_two_mul (A 0 0)
    refine ⟨v+u+(∑ i : Fin n, A 0 i.succ * A i.succ 0), ?_⟩
    have he : (A*A).trace =
        (A 0 0)^2 + 2*(∑ i : Fin n, A 0 i.succ * A i.succ 0) + (B*B).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_add_distrib, B, pow_two]
      have hc : (∑ i : Fin n, A i.succ 0 * A 0 i.succ) =
          ∑ i : Fin n, A 0 i.succ * A i.succ 0 :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [hc]
      ring
    have ht : A.trace = A 0 0 + B.trace := by
      simp [Matrix.trace, Fin.sum_univ_succ, B]
    rw [he, ht, hv, hu]
    ring

end UnifiedSpectralRigidityLean
