import UnifiedSpectralRigidityLean.V05.JointCayley

/-! The last step from a uniformly bounded number of matched spectral
corrections to both distances. The two limits must use the same matching;
a squared-distance limit alone is insufficient to infer the L1 limit. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Filter
open scoped BigOperators Topology

private theorem abs_abs_sub_bound (x y : ℝ) : abs (|x| - |y|) ≤ |x-y| := by
  have hx : |x| ≤ |x-y|+|y| := by
    calc
      _ = |(x-y)+y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hy : |y| ≤ |x-y|+|x| := by
    calc
      _ = |(y-x)+x| := by congr 1; ring
      _ ≤ |y-x|+|x| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem abs_sq_sub_bound (x y e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hxy : |x-y| ≤ e) (hy : |y| ≤ M) :
    |x^2-y^2| ≤ e*(2*M+e) := by
  have hsum : |x+y| ≤ 2*M+e := by
    calc
      _ = |(x-y)+2*y| := by congr 1; ring
      _ ≤ |x-y|+|2*y| := abs_add_le _ _
      _ = |x-y|+2*|y| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by linarith
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  exact mul_le_mul hxy hsum (abs_nonneg _) he

private theorem sum_sub_abs_bound {I : Type} [Fintype I]
    (f g : I → ℝ) (d : ℝ) (h : ∀ i, |f i-g i| ≤ d) :
    |(∑ i, f i)-(∑ i, g i)| ≤ (Fintype.card I : ℝ)*d := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply abs_le.mpr
  have hlow := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => (abs_le.mp (h i)).1)
  have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => (abs_le.mp (h i)).2)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hlow hhigh
  constructor <;> linarith

theorem paired_l1_error {I : Type} [Fintype I] (x y : I → ℝ) (e : ℝ)
    (h : ∀ i, |x i-y i| ≤ e) :
    |(∑ i, |x i|)-(∑ i, |y i|)| ≤ (Fintype.card I : ℝ)*e :=
  sum_sub_abs_bound (fun i => |x i|) (fun i => |y i|) e
    (fun i => (abs_abs_sub_bound (x i) (y i)).trans (h i))

theorem paired_sq_error {I : Type} [Fintype I] (x y : I → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (h : ∀ i, |x i-y i| ≤ e ∧ |y i| ≤ M) :
    |(∑ i, (x i)^2)-(∑ i, (y i)^2)| ≤ (Fintype.card I : ℝ)*e*(2*M+e) := by
  have h' := sum_sub_abs_bound (fun i => (x i)^2) (fun i => (y i)^2) (e*(2*M+e))
    (fun i => abs_sq_sub_bound _ _ _ _ he hM (h i).1 (h i).2)
  simpa only [mul_assoc] using h'

/-- The index type may vary arbitrarily with k; its cardinality alone is
bounded. This is the simultaneous cost transfer required after compression. -/
theorem paired_costs_tendsto {I : ℕ → Type} [∀ k, Fintype (I k)]
    (x y : ∀ k, I k → ℝ) (e : ℕ → ℝ) (B : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, Fintype.card (I k) ≤ B ∧ 0 ≤ e k ∧
      ∀ i, |x k i-y k i| ≤ e k ∧ |y k i| ≤ M) :
    Tendsto (fun k => (∑ i, |x k i|)-(∑ i, |y k i|)) atTop (𝓝 0) ∧
    Tendsto (fun k => (∑ i, (x k i)^2)-(∑ i, (y k i)^2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (B:ℝ)*e k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (B:ℝ))).mul he
  have h2 : Tendsto (fun k => (B:ℝ)*e k*(2*M+e k)) atTop (𝓝 0) := by
    simpa using h1.mul ((tendsto_const_nhds (x := 2*M)).add he)
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h1
    filter_upwards [h] with k hk
    rw [Real.norm_eq_abs]
    have hb : (Fintype.card (I k):ℝ) ≤ B := by exact_mod_cast hk.1
    exact (paired_l1_error (x k) (y k) (e k) (fun i => (hk.2.2 i).1)).trans
      (mul_le_mul_of_nonneg_right hb hk.2.1)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h2
    filter_upwards [h] with k hk
    rw [Real.norm_eq_abs]
    have hb : (Fintype.card (I k):ℝ) ≤ B := by exact_mod_cast hk.1
    have hp : 0 ≤ 2*M+e k := by linarith [hk.2.1]
    exact (paired_sq_error (x k) (y k) (e k) M hk.2.1 hM hk.2.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hk.2.1) hp)

end UnifiedSpectralRigidityLean.V05
