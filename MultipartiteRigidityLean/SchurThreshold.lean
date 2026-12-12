import MultipartiteRigidityLean.ObstructionExclusion

namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix

/-- Explicit two-dimensional positive diagonal compression of the shifted
three-dimensional test matrix. No spectral or inertia assumption is needed. -/
theorem schur_test {p d e a s : ℝ}
    (hp : 0 < p) (hd : 0 < d) :
    ∃ W : Matrix (Fin 3) (Fin 2) ℝ,
      Wᵀ * (!![p,0,a; 0,-d,s; a,s,-e] : Matrix (Fin 3) (Fin 3) ℝ) * W =
        diagonal ![p,s^2/d-e-a^2/p] := by
  refine ⟨!![1,-a/p;0,s/d;0,1],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.diagonal_apply] <;>
    field_simp [hp.ne',hd.ne'] <;> ring

theorem schur_tally {N : ℕ} (A : Adj (Fin N)) (hA : IsSimple A) {xs : List ℝ}
    (hx : IsSpectrum A xs) {q : ℝ} (V : Matrix (Fin N) (Fin 3) ℝ) {p d e a s : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hs : e+a^2/p < s^2/d)
    (hV : Vᵀ * (matrix A - q • 1) * V =
      (!![p,0,a; 0,-d,s; a,s,-e] : Matrix (Fin 3) (Fin 3) ℝ)) :
    2 ≤ tally 1 q xs := by
  obtain ⟨W,hW⟩ := schur_test (e := e) (a := a) (s := s) hp hd
  apply tally_lower_of_diag_compression A hA hx q (V * W) ![p,s^2/d-e-a^2/p]
  · intro i
    fin_cases i
    · simpa using hp
    · simp; linarith
  · calc
      _ = Wᵀ * (Vᵀ * (matrix A - q • 1) * V) * W := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hV,hW]


theorem positive_tally_le_one_of_energy {r : ℕ} {xs : List ℝ}
    (hs : xs.Pairwise (· ≥ ·)) {D : ℝ} (hD : 0 ≤ D)
    (hE : exceptionalEnergy r xs ≤ D^2) : tally 1 D xs ≤ 1 := by
  by_contra! h
  have hc : 2 ≤ (xs.filter fun x => decide (D < x)).length := by simpa [tally] using h
  have hn : 1 < xs.length := by
    have hh := hc.trans (List.length_filter_le (p := fun x : ℝ => decide (D < x)) xs)
    omega
  have ht := (filter_gt_index xs hs D 1 hn).mp hc
  let q := (D+xs[1]!)/2
  have hq : D < q := by dsimp [q]; linarith only [ht]
  have hq' : q < xs[1]! := by dsimp [q]; linarith only [ht]
  have ht' : 2 ≤ tally 1 q xs := by
    simpa [tally] using (filter_gt_index xs hs q 1 hn).mpr hq'
  exact (not_lt_of_ge hE) (second_positive_energy_gt hs hD hq ht')

end MultipartiteRigidityLean
