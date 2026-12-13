import UnifiedSpectralRigidityLean.V05.JointAlignedBlocks

/-! Entrywise estimates for the aligned correction blocks. The active data
are bounded independently of r; only sums over active coordinates occur. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I]

private theorem abs_sum_bound (f b : I → ℝ) (h : ∀ i, |f i|≤b i) :
    |∑ i, f i|≤∑ i, b i := by
  apply abs_le.mpr
  have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => (abs_le.mp (h i)).1)
  have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => (abs_le.mp (h i)).2)
  rw [Finset.sum_neg_distrib] at h1
  exact ⟨h1,h2⟩

/-- Product of two entries of the active-active block differs from the
identity product by at most 3δ², when δ≤1. -/
theorem active_product_error (u : Column (I ⊕ Unit)) (hc : 0≤u (.inr ()) 0)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hu : ∀ i : I, |u (.inl i) 0|≤δ)
    (i j k : I) :
    |aggregateAlign u (.inl k) (.inl i)*aggregateAlign u (.inl k) (.inl j)-
      (1:Matrix I I ℝ) k i*(1:Matrix I I ℝ) k j|≤3*δ^2 := by
  let a := (1:Matrix I I ℝ) k i
  let b := (1:Matrix I I ℝ) k j
  let x := aggregateAlign u (.inl k) (.inl i)-a
  let y := aggregateAlign u (.inl k) (.inl j)-b
  have ha : |a|≤1 := by by_cases h : k=i <;> simp [a,Matrix.one_apply,h]
  have hb : |b|≤1 := by by_cases h : k=j <;> simp [b,Matrix.one_apply,h]
  have hx : |x|≤δ^2 := aggregateAlign_active_error u hc δ hδ hu k i
  have hy : |y|≤δ^2 := aggregateAlign_active_error u hc δ hδ hu k j
  have hd : δ^2≤1 := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ1),hδ1]
  have hx1 : |x|≤1 := hx.trans hd
  have he : aggregateAlign u (.inl k) (.inl i)*aggregateAlign u (.inl k) (.inl j)-a*b =
      a*y+b*x+x*y := by dsimp [x,y]; ring
  change |aggregateAlign u (.inl k) (.inl i)*aggregateAlign u (.inl k) (.inl j)-a*b|≤_
  rw [he]
  have h1 : |a*y|≤δ^2 := by rw [abs_mul]; simpa using mul_le_mul ha hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h2 : |b*x|≤δ^2 := by rw [abs_mul]; simpa using mul_le_mul hb hx (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h3 : |x*y|≤δ^2 := by rw [abs_mul]; simpa using mul_le_mul hx1 hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  calc
    _ ≤ |a*y+b*x|+|x*y| := abs_add_le _ _
    _ ≤ (|a*y|+|b*x|)+|x*y| := add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by linarith only [h1,h2,h3]

def alignedOffset (u : Column (I ⊕ Unit)) (α : I → ℝ) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  (aggregateAlign u)ᵀ*Matrix.diagonal (Sum.elim α (fun _ => 0))*aggregateAlign u

theorem alignedOffset_entry (u : Column (I ⊕ Unit)) (α : I → ℝ) (i j : I ⊕ Unit) :
    alignedOffset u α i j = ∑ k : I,
      α k * (aggregateAlign u (.inl k) i*aggregateAlign u (.inl k) j) := by
  unfold alignedOffset
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Fintype.sum_sum_type]
  simp
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The large diagonal's correction in the top coordinate is O(C δ²). -/
theorem alignedOffset_top_bound (u : Column (I ⊕ Unit)) (α : I → ℝ)
    (hc : 0≤u (.inr ()) 0) (δ : ℝ) (hδ : 0≤δ) (hu : ∀ i : I, |u (.inl i) 0|≤δ) :
    |alignedOffset u α (.inr ()) (.inr ())|≤δ^2*(∑ i, |α i|) := by
  rw [alignedOffset_entry,Finset.mul_sum]
  apply abs_sum_bound
  intro i
  rw [aggregateAlign_active_aggregate u hc i,abs_mul,← pow_two,
    abs_of_nonneg (sq_nonneg (u (.inl i) 0))]
  have h := pow_le_pow_left₀ (abs_nonneg (u (.inl i) 0)) (hu i) 2
  rw [sq_abs] at h
  calc
    _ ≤ |α i| *δ^2 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- The active block's correction differs from diag(α) by O(C δ²). -/
theorem alignedOffset_active_bound (u : Column (I ⊕ Unit)) (α : I → ℝ)
    (hc : 0≤u (.inr ()) 0) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hu : ∀ i : I, |u (.inl i) 0|≤δ) (i j : I) :
    |alignedOffset u α (.inl i) (.inl j)-Matrix.diagonal α i j|≤
      3*δ^2*(∑ k, |α k|) := by
  classical
  rw [alignedOffset_entry,Finset.mul_sum]
  have hdiag : Matrix.diagonal α i j = ∑ k : I, α k*((1:Matrix I I ℝ) k i*(1:Matrix I I ℝ) k j) := by
    by_cases h : i=j
    · subst j
      simp [Matrix.one_apply,Matrix.diagonal_apply,mul_ite,ite_mul,Finset.sum_ite_eq']
    · rw [Matrix.diagonal_apply_ne _ h]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k=i
      · subst k; simp [Matrix.one_apply,h]
      · simp [Matrix.one_apply,hk]
  rw [hdiag,← Finset.sum_sub_distrib]
  apply abs_sum_bound
  intro k
  rw [← mul_sub,abs_mul]
  have hh := mul_le_mul_of_nonneg_left (active_product_error u hc δ hδ hδ1 hu i j k) (abs_nonneg (α k))
  simpa only [mul_comm (|α k|) (3*δ^2)] using hh

/-- The off-diagonal entry between the top and an active coordinate is O(Cδ). -/
theorem alignedOffset_cross_bound (u : Column (I ⊕ Unit)) (α : I → ℝ)
    (hc : 0≤u (.inr ()) 0) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hu : ∀ i : I, |u (.inl i) 0|≤δ) (j : I) :
    |alignedOffset u α (.inr ()) (.inl j)|≤2*δ*(∑ k, |α k|) := by
  rw [alignedOffset_entry,Finset.mul_sum]
  apply abs_sum_bound
  intro k
  rw [aggregateAlign_active_aggregate u hc k,abs_mul,abs_mul]
  have hI : |(1:Matrix I I ℝ) k j|≤1 := by by_cases h : k=j <;> simp [Matrix.one_apply,h]
  have he : |aggregateAlign u (.inl k) (.inl j)|≤2 := by
    have h := abs_add_le (aggregateAlign u (.inl k) (.inl j)-(1:Matrix I I ℝ) k j) ((1:Matrix I I ℝ) k j)
    rw [sub_add_cancel] at h
    have h' := aggregateAlign_active_error u hc δ hδ hu k j
    have hd : δ^2≤1 := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ1),hδ1]
    linarith only [h,h',hI,hd]
  have hp : |u (.inl k) 0| * |aggregateAlign u (.inl k) (.inl j)|≤δ*2 :=
    mul_le_mul (hu k) he (abs_nonneg _) hδ
  calc
    _ ≤ |α k| *(δ*2) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = _ := by ring

/-- Coupling estimate for any matrix supported on active rows. It is used
once after scaling by sqrt(rn), and once after scaling by sqrt(n). -/
theorem alignedSparse_top_bound (u : Column (I ⊕ Unit)) (B : Matrix (I ⊕ Unit) J ℝ)
    (hc : 0≤u (.inr ()) 0) (δ M : ℝ) (hδ : 0≤δ) (hM : 0≤M)
    (hu : ∀ i : I, |u (.inl i) 0|≤δ) (hB : ∀ i : I, ∀ j, |B (.inl i) j|≤M)
    (hz : ∀ j, B (.inr ()) j=0) (j : J) :
    |((aggregateAlign u)ᵀ*B) (.inr ()) j|≤(Fintype.card I:ℝ)*δ*M := by
  have he : ((aggregateAlign u)ᵀ*B) (.inr ()) j=∑ i : I, u (.inl i) 0*B (.inl i) j := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,hz,aggregateAlign_active_aggregate u hc]
  rw [he]
  calc
    _ ≤ ∑ _i : I, δ*M := by
      apply abs_sum_bound
      intro i
      rw [abs_mul]
      exact mul_le_mul (hu i) (hB i j) (abs_nonneg _) hδ
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem alignedSparse_active_bound (u : Column (I ⊕ Unit)) (B : Matrix (I ⊕ Unit) J ℝ)
    (hc : 0≤u (.inr ()) 0) (δ M : ℝ) (hδ : 0≤δ) (hM : 0≤M)
    (hu : ∀ i : I, |u (.inl i) 0|≤δ) (hB : ∀ i : I, ∀ j, |B (.inl i) j|≤M)
    (hz : ∀ j, B (.inr ()) j=0) (i : I) (j : J) :
    |((aggregateAlign u)ᵀ*B) (.inl i) j-B (.inl i) j|≤(Fintype.card I:ℝ)*δ^2*M := by
  have he : ((aggregateAlign u)ᵀ*B) (.inl i) j=∑ k : I, aggregateAlign u (.inl k) (.inl i)*B (.inl k) j := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,hz]
  have hb : B (.inl i) j=∑ k : I, (1:Matrix I I ℝ) k i*B (.inl k) j := by
    simp [Matrix.one_apply,ite_mul,Finset.sum_ite_eq']
  rw [he,hb,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _k : I, δ^2*M := by
      apply abs_sum_bound
      intro k
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (aggregateAlign_active_error u hc δ hδ hu k i) (hB k j) (abs_nonneg _) (sq_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end UnifiedSpectralRigidityLean.V05
