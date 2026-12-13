import UnifiedSpectralRigidityLean.V05.JointCostTransfer

/-! Uniform spectral comparison with varying finite index types. In contrast to
`MatrixPerturbation.tendsto_orderedMatrixEigenvalue_sub`, the dimension may
vary with the sequence index. The cardinality bound is the only requirement. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section

/-- Quantitative Weyl comparison after an exact orthogonal change of basis. -/
theorem rotated_weyl_bound {I : Type} [Fintype I] [DecidableEq I]
    {Q A U : Matrix I I ℝ} (hQ : Q.IsHermitian) (hA : A.IsHermitian)
    (hU : U*Uᵀ=1) (hrot : (Uᵀ*Q*U).IsHermitian)
    {e : ℝ} (he : 0≤e) (herr : ∀ i j, |(Uᵀ*Q*U) i j-A i j|≤e)
    (k : ℕ) (hk : k<Fintype.card I) :
    |(orderedMatrixEigenvalues hQ)[k]!-(orderedMatrixEigenvalues hA)[k]!| ≤
      (Fintype.card I:ℝ)*e := by
  have hUt : Uᵀ*U=1 := Matrix.mul_eq_one_comm.mp hU
  have h := orderedMatrixEigenvalues_orthogonal_conj (U:=Uᵀ) hQ hUt
    (show (Uᵀ*Q*(Uᵀ)ᵀ).IsHermitian from by simpa using hrot)
  have hh : orderedMatrixEigenvalues hrot = orderedMatrixEigenvalues hQ := by
    simpa only [Matrix.transpose_transpose] using h
  rw [← hh]
  exact orderedMatrixEigenvalue_abs_sub_le hA hrot he herr k hk

/-- No fixed-dimensional subsequence is necessary at the Weyl-transfer stage. -/
theorem varying_weyl_bound {I : ℕ → Type} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)]
    (Q A : ∀ k, Matrix (I k) (I k) ℝ)
    (hQ : ∀ k, (Q k).IsHermitian) (hA : ∀ k, (A k).IsHermitian)
    (e : ℕ → ℝ) (B : ℕ)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, Fintype.card (I k)≤B ∧ 0≤e k ∧
      ∀ i j, |Q k i j-A k i j|≤e k) :
    ∀ᶠ k in atTop, ∀ i < Fintype.card (I k),
      |(orderedMatrixEigenvalues (hQ k))[i]!-(orderedMatrixEigenvalues (hA k))[i]!|≤(B:ℝ)*e k := by
  filter_upwards [h] with k hk i hi
  have hb : (Fintype.card (I k):ℝ)≤B := by exact_mod_cast hk.1
  exact (orderedMatrixEigenvalue_abs_sub_le (hA k) (hQ k) hk.2.1 hk.2.2 i hi).trans
    (mul_le_mul_of_nonneg_right hb hk.2.1)

/-- Apply the paired-cost convergence theorem to ordered spectral lists,
with an arbitrary common reference list. -/
theorem varying_list_costs_tendsto (a b ref : ℕ → List ℝ) (e : ℕ → ℝ)
    (B : ℕ) (M : ℝ) (hM : 0≤M) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, (a k).length=(ref k).length ∧
      (b k).length=(ref k).length ∧ (ref k).length≤B ∧ 0≤e k ∧
      ∀ i < (ref k).length, |(a k)[i]!-(b k)[i]!|≤e k ∧ |(b k)[i]!-(ref k)[i]!|≤M) :
    Tendsto (fun k => l1 (a k) (ref k)-l1 (b k) (ref k)) atTop (𝓝 0) ∧
    Tendsto (fun k => sqL2 (a k) (ref k)-sqL2 (b k) (ref k)) atTop (𝓝 0) := by
  let x (k : ℕ) (i : Fin (ref k).length) := (a k)[i.val]!-(ref k)[i.val]!
  let y (k : ℕ) (i : Fin (ref k).length) := (b k)[i.val]!-(ref k)[i.val]!
  have hb : ∀ᶠ k in atTop, Fintype.card (Fin (ref k).length)≤B ∧ 0≤e k ∧
      ∀ i : Fin (ref k).length, |x k i-y k i|≤e k ∧ |y k i|≤M := by
    filter_upwards [h] with k hk
    refine ⟨by simpa using hk.2.2.1,hk.2.2.2.1,fun i => ?_⟩
    have hh := hk.2.2.2.2 i.val i.isLt
    change |((a k)[i.val]!-(ref k)[i.val]!)-((b k)[i.val]!-(ref k)[i.val]!)|≤e k ∧ _
    rw [show (a k)[i.val]!-(ref k)[i.val]!-((b k)[i.val]!-(ref k)[i.val]!) =
        (a k)[i.val]!-(b k)[i.val]! by ring]
    exact hh
  obtain ⟨h1,h2⟩ := paired_costs_tendsto x y e B M hM he hb
  constructor
  · apply h1.congr'
    filter_upwards [h] with k hk
    change (∑ i, |x k i|)-(∑ i, |y k i|) =
      spectralCost abs (a k) (ref k)-spectralCost abs (b k) (ref k)
    rw [spectralCost_eq_fin abs _ _ hk.1 rfl,spectralCost_eq_fin abs _ _ hk.2.1 rfl] <;> rfl
  · apply h2.congr'
    filter_upwards [h] with k hk
    change (∑ i, (x k i)^2)-(∑ i, (y k i)^2) =
      spectralCost (fun z : ℝ => z^2) (a k) (ref k)-
        spectralCost (fun z : ℝ => z^2) (b k) (ref k)
    rw [spectralCost_eq_fin _ _ _ hk.1 rfl,spectralCost_eq_fin _ _ _ hk.2.1 rfl] <;> rfl

/-- A single Weyl comparison now yields both objectives, uniformly for
bounded-dimensional compressions. The reference can diverge arbitrarily. -/
theorem varying_matrix_costs_tendsto {I : ℕ → Type} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)]
    (Q A : ∀ k, Matrix (I k) (I k) ℝ)
    (hQ : ∀ k, (Q k).IsHermitian) (hA : ∀ k, (A k).IsHermitian)
    (ref : ℕ → List ℝ) (e : ℕ → ℝ) (B : ℕ) (M : ℝ)
    (hM : 0≤M) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, Fintype.card (I k)≤B ∧ 0≤e k ∧
      ∀ i j, |Q k i j-A k i j|≤e k)
    (href : ∀ᶠ k in atTop, (ref k).length=Fintype.card (I k) ∧
      ∀ i < (ref k).length, |(orderedMatrixEigenvalues (hA k))[i]!-(ref k)[i]!|≤M) :
    Tendsto (fun k => l1 (orderedMatrixEigenvalues (hQ k)) (ref k)-
      l1 (orderedMatrixEigenvalues (hA k)) (ref k)) atTop (𝓝 0) ∧
    Tendsto (fun k => sqL2 (orderedMatrixEigenvalues (hQ k)) (ref k)-
      sqL2 (orderedMatrixEigenvalues (hA k)) (ref k)) atTop (𝓝 0) := by
  have he' : Tendsto (fun k => (B:ℝ)*e k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (B:ℝ))).mul he
  apply varying_list_costs_tendsto _ _ ref _ B M hM he'
  filter_upwards [h,href,varying_weyl_bound Q A hQ hA e B he h] with k hk hr hw
  refine ⟨by rw [orderedMatrixEigenvalues_length,hr.1],
    by rw [orderedMatrixEigenvalues_length,hr.1],by rw [hr.1]; exact hk.1,
    mul_nonneg (Nat.cast_nonneg B) hk.2.1,fun i hi => ?_⟩
  exact ⟨hw i (hr.1 ▸ hi),hr.2 i hi⟩

end
end UnifiedSpectralRigidityLean.V05
