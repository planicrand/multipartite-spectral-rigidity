import UnifiedSpectralRigidityLean.V05.JointTwoStage

/-! The combined error from JointTwoStage, written in inverse square-root
scales. This separates the two-variable convergence from the graph model. -/
namespace UnifiedSpectralRigidityLean.V05
open Filter Matrix MultipartiteRigidityLean
open scoped Topology Matrix
noncomputable section

def twoScaleError (N m h A b v W W' x y z : ℝ) : ℝ :=
  N^3*(h*b*v*z + h*b*W*x + (5/4:ℝ)*N^2*b^3*x + (1/4:ℝ)*N^3*b^4*x^2 +
    (m*A*v+h*v*W')*y + (5/4:ℝ)*N^2*v^3*y + (1/4:ℝ)*N^3*v^4*y^2)

/-- Exact rewriting, with L=l², n=p², top coupling bounded by b*l,
negative coupling bounded by v*p. The sole mixed scale is p/l. -/
theorem two_stage_error_scaled (N m h A b v W W' l p : ℝ)
    (hl : 0<l) (hp : 0<p) :
    stageError N (b*l) ((b*l)/l^2) (h*(b*l)*(v*p+W)/l^2) +
      stageError N (v*p) ((v*p)/p^2) ((m*A*(v*p)+h*(v*p)*W')/p^2) =
    twoScaleError N m h A b v W W' l⁻¹ p⁻¹ (p/l) := by
  unfold stageError twoScaleError
  field_simp [hl.ne',hp.ne'] <;> ring

/-- The estimate tends to zero for arbitrary relative growth of r and n,
provided the inverse top scale, inverse negative scale and ratio of the
negative to top scale tend to zero. -/
theorem twoScaleError_tendsto (N m h A b v W W' : ℝ) (x y z : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun k => twoScaleError N m h A b v W W' (x k) (y k) (z k)) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := h*b*v)).mul hz
  have h2 := (tendsto_const_nhds (x := h*b*W)).mul hx
  have h3 := (tendsto_const_nhds (x := (5/4:ℝ)*N^2*b^3)).mul hx
  have h4 := (tendsto_const_nhds (x := (1/4:ℝ)*N^3*b^4)).mul (hx.pow 2)
  have h5 := (tendsto_const_nhds (x := m*A*v+h*v*W')).mul hy
  have h6 := (tendsto_const_nhds (x := (5/4:ℝ)*N^2*v^3)).mul hy
  have h7 := (tendsto_const_nhds (x := (1/4:ℝ)*N^3*v^4)).mul (hy.pow 2)
  have hh := (tendsto_const_nhds (x := N^3)).mul ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)
  simpa [twoScaleError] using hh

/-- Uniform dimension bound for the three-scale error. All coefficients
are nonnegative, so replacing the actual dimensions by a common bound is
legitimate even if the index types vary. -/
theorem twoScaleError_dimension_le (N m h B A b v W W' x y z : ℝ)
    (hN : 0≤N) (hm : 0 ≤ m) (hh : 0≤h) (hB : 0≤B)
    (hNB : N≤B) (hmB : m≤B) (hhB : h≤B)
    (hA : 0≤A) (hb : 0≤b) (hv : 0≤v) (hW : 0≤W) (hW' : 0≤W')
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    twoScaleError N m h A b v W W' x y z ≤ twoScaleError B B B A b v W W' x y z := by
  unfold twoScaleError
  gcongr

/-- Full ordered-spectrum estimate for an already aligned compressed
matrix. All three dimension factors can be replaced by one fixed bound.
The variables l and p are positive square roots of the two scalar gaps. -/
theorem aligned_twoScale_weyl {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (l p : ℝ) (hl : 0<l) (hp : 0<p) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) (hD : Dᵀ=D) (hH : Hᵀ=H)
    (B A b₀ v₀ W W' : ℝ) (hB : 0≤B) (hA : 0≤A) (hb₀ : 0≤b₀)
    (hv₀ : 0≤v₀) (hW : 0≤W) (hW' : 0≤W')
    (hcard : (Fintype.card (I ⊕ (J ⊕ K)):ℝ)≤B)
    (hDb : EntryBound D A) (hb : EntryBound b (b₀*l)) (hR : EntryBound R (v₀*p))
    (hHb : EntryBound H W) (hHb' : EntryBound (H-(l^2)⁻¹ • (bᵀ*b)) W')
    (hQ : (alignedTwoStage (l^2) (p^2) D b R H).IsHermitian)
    (hM : (firstStage (l^2) (p^2) D b R H).IsHermitian)
    (hF : (secondStage (l^2) (p^2) D b R H).IsHermitian)
    (i : ℕ) (hi : i<Fintype.card (I ⊕ (J ⊕ K))) :
    |(orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hF)[i]!|≤
      twoScaleError B B B A b₀ v₀ W W' l⁻¹ p⁻¹ (p/l) := by
  let N : ℝ := Fintype.card (I ⊕ (J ⊕ K))
  let m : ℝ := Fintype.card J
  let h : ℝ := Fintype.card K
  have hm : m≤N := by dsimp [m,N]; simp only [Fintype.card_sum,Nat.cast_add]; linarith [(show (0 : ℝ) ≤ Fintype.card I by positivity), (show (0 : ℝ) ≤ Fintype.card K by positivity)]
  have hh : h≤N := by dsimp [h,N]; simp only [Fintype.card_sum,Nat.cast_add]; linarith [(show (0 : ℝ) ≤ Fintype.card I by positivity), (show (0 : ℝ) ≤ Fintype.card J by positivity)]
  have hw := two_stage_weyl (l^2) (p^2) D b R H (sq_pos_of_pos hl) (sq_pos_of_pos hp)
    hD hH A (b₀*l) (v₀*p) W W' hA (by positivity) (by positivity) hW hW'
    hDb hb hR hHb hHb' hQ hM hF i hi
  change _ ≤ stageError N (b₀*l) ((b₀*l)/l^2) (h*(b₀*l)*(v₀*p+W)/l^2)+
    stageError N (v₀*p) ((v₀*p)/p^2) ((m*A*(v₀*p)+h*(v₀*p)*W')/p^2) at hw
  rw [two_stage_error_scaled N m h A b₀ v₀ W W' l p hl hp] at hw
  exact hw.trans (twoScaleError_dimension_le N m h B A b₀ v₀ W W' _ _ _
    (by positivity) (by positivity) (by positivity) hB hcard (hm.trans hcard) (hh.trans hcard)
    hA hb₀ hv₀ hW hW' (by positivity) (by positivity) (by positivity))

/-- The unnormalized square-root difference is not needed: the ratio
sqrt((n+a)/n) differs from one by at most |a|/n. -/
theorem sqrt_ratio_error (n a : ℝ) (hn : 0<n) (ha : 0≤n+a) :
    |Real.sqrt (1+a/n)-1|≤|a|/n := by
  have hnon : 0≤1+a/n := by
    rw [show 1+a/n=(n+a)/n by field_simp]
    positivity
  let w := Real.sqrt (1+a/n)
  have hw : 0≤w := Real.sqrt_nonneg _
  have hsq : w^2=1+a/n := Real.sq_sqrt hnon
  have hprod : (w-1)*(w+1)=a/n := by nlinarith only [hsq]
  have hh := congrArg abs hprod
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤w+1),abs_div,abs_of_pos hn] at hh
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1≤w+1)).trans_eq hh

end
end UnifiedSpectralRigidityLean.V05
