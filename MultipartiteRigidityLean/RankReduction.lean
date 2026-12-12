import MultipartiteRigidityLean.Principal
import MultipartiteRigidityLean.Spectrum
import MultipartiteRigidityLean.DeterminantBound

/-! Uniform rank from the spectral tail of a full-rank induced principal
minor; the matrix and arithmetic deductions are unconditional. -/
namespace MultipartiteRigidityLean
open scoped BigOperators Matrix

theorem one_le_abs_det_adjacency {m : ℕ} (A : Adj (Fin m))
    (hn : (matrix A).det ≠ 0) : 1 ≤ |(matrix A).det| := by
  let B : Matrix (Fin m) (Fin m) ℤ := fun i j => if A i j then 1 else 0
  have h : (Int.castRingHom ℝ).mapMatrix B = matrix A := by
    ext i j
    by_cases hh : A i j <;> simp [B,matrix,hh]
  rw [← h,← RingHom.map_det] at hn ⊢
  change ((B.det:ℤ):ℝ) ≠ 0 at hn
  have hz : B.det ≠ 0 := by exact_mod_cast hn
  have hi : (1:ℤ) ≤ |B.det| := by
    by_cases hb : 0 ≤ B.det
    · rw [abs_of_nonneg hb]; omega
    · rw [abs_of_neg (lt_of_not_ge hb)]; omega
  simpa using (show (1:ℝ) ≤ ((|B.det| : ℤ):ℝ) by exact_mod_cast hi)

theorem determinant_envelope_of_split {m r k : ℕ} (hk : 0 < k) {D : ℝ}
    (A : Adj (Fin m)) (hA : IsSimple A)
    (hn : (matrix A).det ≠ 0) {xs : List ℝ} (hx : IsSpectrum A xs)
    (large : Fin r → ℝ) (tail : Fin k → ℝ)
    (hp : xs.Perm (List.ofFn large ++ List.ofFn tail))
    (hl : ∀ i, |large i| ≤ (r+k:ℝ))
    (ht : ∑ i, (tail i)^2 ≤ D^2) :
    1 ≤ (r+k:ℝ)^(2*r)*(D^2/(k:ℝ))^k := by
  have ha := one_le_abs_det_adjacency A hn
  have hsq : (1:ℝ) ≤ (matrix A).det^2 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha 2
  rw [matrix_det_eq_spectrum_prod A hA hx, hp.prod_eq,List.prod_append,
    Fin.prod_ofFn,Fin.prod_ofFn,mul_pow,← Finset.prod_pow,← Finset.prod_pow] at hsq
  exact determinant_envelope hk large tail hl ht hsq

theorem matrix_symmetric {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A) :
    (matrix A)ᵀ = matrix A := by ext i j; simp [matrix,hA.1 j i]

/-- The remaining input is a split of the induced spectrum whose tail energy
is bounded. This theorem does not claim that split follows from d₂. -/
theorem uniform_rank_from_induced_splits (r : ℕ) (D : ℝ) :
    ∃ R : ℕ, ∀ {N : ℕ} (A : Adj (Fin N)), IsSimple A →
      (∀ f : Fin (matrix A).rank → Fin N, Function.Injective f → r < (matrix A).rank →
        ∃ xs : List ℝ, IsSpectrum (induced A f) xs ∧
        ∃ (l : Fin r → ℝ) (t : Fin ((matrix A).rank-r) → ℝ),
          xs.Perm (List.ofFn l ++ List.ofFn t) ∧
          (∀ i, |l i| ≤ (matrix A).rank) ∧ ∑ i, (t i)^2 ≤ D^2) →
      (matrix A).rank ≤ R := by
  obtain ⟨R,hR⟩ := rank_bound_from_det_inequality r D
  refine ⟨max r R, ?_⟩
  intro N A hA hsplit
  by_cases h : r < (matrix A).rank
  · obtain ⟨f,hf,hd⟩ := Principal.exists_full_rank_principal (matrix A) (matrix_symmetric A hA)
    obtain ⟨xs,hxs,l,t,hlt,hl,ht⟩ := hsplit f hf h
    have hsum : (r:ℝ) + (((matrix A).rank-r : ℕ):ℝ) = ((matrix A).rank:ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le h.le]
    have hh := determinant_envelope_of_split (by omega : 0 < (matrix A).rank-r)
      (induced A f) (induced_simple A hA f) hd hxs l t hlt
      (by rw [hsum]; exact hl) ht
    rw [hsum] at hh
    exact (hR _ h hh).trans (le_max_right _ _)
  · exact (le_of_not_gt h).trans (le_max_left _ _)

end MultipartiteRigidityLean
