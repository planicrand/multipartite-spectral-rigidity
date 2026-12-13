import UnifiedSpectralRigidityLean.V05.JointMatching

/-! End-to-end sequential argument for both joint spectral limits.
The explicit error is uniform in the relative growth of r and n. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section

private theorem sqrt_atTop_of_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k => Real.sqrt (f k)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [(tendsto_atTop.mp hf) (x^2)] with k hk
  exact Real.le_sqrt_of_sq_le hk

set_option maxHeartbeats 800000 in
/-- Fixed bound on dimension and all correction entries; every term in e
has a vanishing scalar factor. This is the common proof behind the two
original limit statements. -/
theorem joint_matching_proof : JointMatchingStatement := by
  classical
  intro C r n hr hn T h
  let B : ℝ := ((C*C+2*C+1:ℕ):ℝ)
  let A : ℝ := (C:ℝ)*B
  let M := jointModelBound C
  let Q (k : ℕ) : ℝ := ((r k-(activeParts (T k)).card:ℕ):ℝ)
  let L (k : ℕ) : ℝ := jointL (T k) (n k)
  let N (k : ℕ) : ℝ := n k
  let l (k : ℕ) := Real.sqrt (L k)
  let p (k : ℕ) := Real.sqrt (N k)
  let δ (k : ℕ) := Real.sqrt (2/Q k)
  let a (k : ℕ) := 3*(δ k)^2*A
  let b (k : ℕ) := N k/L k+2*B*δ k*(p k/l k)
  let v (k : ℕ) := (C:ℝ)/N k+2*B*(δ k)^2
  let e (k : ℕ) := B*(2*δ k*A)+
    twoScaleError B B B ((C:ℝ)+1) 2 2 1 5 (l k)⁻¹ (p k)⁻¹ (p k/l k)+
    B*(a k+B*(b k*(2+b k)+v k*(2+v k)))
  have hB : 1≤B := by dsimp [B]; exact_mod_cast (show 1 ≤ C*C+2*C+1 by omega)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hA : 0≤A := by dsimp [A]; positivity
  have hM : 0≤M := jointModelBound_nonneg C
  have hrR : Tendsto (fun k => (r k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hQ : Tendsto Q atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [h,(tendsto_atTop.mp hr) (C+C*C),
      (tendsto_atTop.mp hrR) (x+((C+C*C:ℕ):ℝ))] with k hk hrk hkr
    have hm := activeParts_card_le (T k) hk.1
    have hmR : ((activeParts (T k)).card:ℝ)≤((C+C*C:ℕ):ℝ) := by exact_mod_cast hm
    dsimp [Q]
    rw [Nat.cast_sub (hm.trans hrk)]
    linarith
  have hQ1 : Tendsto (fun k => Q k-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [(tendsto_atTop.mp hQ) (x+1)] with k hk
    linarith
  have hpos : ∀ᶠ k in atTop, 2≤Q k ∧ 0<N k ∧ 0<L k ∧ N k≤L k := by
    filter_upwards [(tendsto_atTop.mp hQ) 2,(tendsto_atTop.mp hN) 1] with k hk hnk
    have hlow : (Q k-1)*N k≤L k := jointL_lower (T k) (n:=n k)
    have hle : N k≤(Q k-1)*N k := by
      nlinarith only [mul_nonneg (show 0≤Q k-2 by linarith) (show 0≤N k by linarith)]
    exact ⟨hk,by linarith,by linarith,hle.trans hlow⟩
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hpos,(tendsto_atTop.mp hN) x] with k hk hx
    exact hx.trans hk.2.2.2
  have hl : Tendsto l atTop atTop := sqrt_atTop_of_atTop hL
  have hp : Tendsto p atTop atTop := sqrt_atTop_of_atTop hN
  have hli : Tendsto (fun k => (l k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have hpi : Tendsto (fun k => (p k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hp
  have hqi : Tendsto (fun k => (Q k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hQ
  have hq1i : Tendsto (fun k => (Q k-1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hQ1
  have hni : Tendsto (fun k => (N k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun k => 2/Q k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2:ℝ))).mul hqi
    simpa only [δ, Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp ht
  have hratio : Tendsto (fun k => N k/L k) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hq1i
    · filter_upwards [hpos] with k hk
      exact div_nonneg hk.2.1.le hk.2.2.1.le
    · filter_upwards [hpos] with k hk
      rw [← one_div]
      apply (div_le_div_iff₀ hk.2.2.1 (by linarith : 0<Q k-1)).mpr
      rw [one_mul,mul_comm (N k)]
      exact jointL_lower (T k) (n:=n k)
  have hpl : Tendsto (fun k => p k/l k) atTop (𝓝 0) := by
    have hh := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hratio
    simp only [Real.sqrt_zero,Function.comp_def] at hh
    apply hh.congr'
    filter_upwards [hpos] with k hk
    exact Real.sqrt_div hk.2.1.le (L k)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((tendsto_const_nhds (x := (3:ℝ))).mul (hδ.pow 2)).mul (tendsto_const_nhds (x := A))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using hratio.add (((tendsto_const_nhds (x := 2*B)).mul hδ).mul hpl)
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v,div_eq_mul_inv] using ((tendsto_const_nhds (x := (C:ℝ))).mul hni).add
      ((tendsto_const_nhds (x := 2*B)).mul (hδ.pow 2))
  have he : Tendsto e atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k => B*(2*δ k*A)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul
        (((tendsto_const_nhds (x := (2:ℝ))).mul hδ).mul (tendsto_const_nhds (x := A)))
    have h₂ := twoScaleError_tendsto B B B ((C:ℝ)+1) 2 2 1 5
      (fun k => (l k)⁻¹) (fun k => (p k)⁻¹) (fun k => p k/l k) hli hpi hpl
    have h₃ : Tendsto (fun k => B*(a k+B*(b k*(2+b k)+v k*(2+v k)))) atTop (𝓝 0) := by
      have hbb := hb.mul ((tendsto_const_nhds (x := (2:ℝ))).add hb)
      have hvv := hv.mul ((tendsto_const_nhds (x := (2:ℝ))).add hv)
      simpa using (tendsto_const_nhds (x := B)).mul (ha.add ((tendsto_const_nhds (x := B)).mul (hbb.add hvv)))
    simpa [e] using (h₁.add h₂).add h₃
  have hδ1 : ∀ᶠ k in atTop, δ k<1 := hδ.eventually_lt tendsto_const_nhds (by norm_num)
  have ha1 : ∀ᶠ k in atTop, a k<1 := ha.eventually_lt tendsto_const_nhds (by norm_num)
  have hb1 : ∀ᶠ k in atTop, b k<1 := hb.eventually_lt tendsto_const_nhds (by norm_num)
  have hv1 : ∀ᶠ k in atTop, v k<1 := hv.eventually_lt tendsto_const_nhds (by norm_num)
  have he1 : ∀ᶠ k in atTop, e k<1 := he.eventually_lt tendsto_const_nhds (by norm_num)
  refine ⟨M,e,hM,he,?_⟩
  filter_upwards [h,hpos,hδ1,ha1,hb1,hv1,he1,
    (tendsto_atTop.mp hr) (max 2 (C+C*C+1)),(tendsto_atTop.mp hn) (max 1 C),
    (tendsto_atTop.mp hN) (2*(M+1)+1)] with k hk hpk hδk hak hbk hvk hek hrk hnk hlarge
  have hi : ∃ i : Fin (r k), i ∉ activeParts (T k) :=
    inactive_exists_of_large_r (T k) hk.1 (by have hh := (le_max_right 2 (C+C*C+1)).trans hrk; omega)
  have hr2 : 2≤r k := (le_max_left _ _).trans hrk
  have hnpos : 0<n k := (le_max_left _ _).trans hnk
  have hnC : C≤n k := (le_max_right _ _).trans hnk
  have hNk : 0 < N k := hpk.2.1
  have hLk : 0<L k := hpk.2.2.1
  have hδnon : 0≤δ k := Real.sqrt_nonneg _
  have hanon : 0≤a k := by dsimp [a]; positivity
  have hbnon : 0≤b k := by dsimp [b,l,p]; positivity
  have hvnon : 0≤v k := by dsimp [v]; positivity
  have henon : 0≤e k := by dsimp [e,twoScaleError,l,p]; positivity
  have hu : ∀ i : Active (T k), |jointUnit (T k) (n k) (.inl i) 0|≤δ k :=
    jointUnit_active_bound (T k) hk.1 hnpos hnC hi
  have hsum : (∑ i : Active (T k), |((T k).offset i.val:ℝ)|)≤A := modelOffset_sum_bound (T k) hk.1
  have hm : (Fintype.card (Active (T k)):ℝ)≤B := by dsimp [B]; exact_mod_cast active_dim_le (T k) hk.1
  have hD : EntryBound (jointD (T k) (n k)-(-activeOffset (T k))) (a k) :=
    (jointD_error (T k) (n k) (δ k) hδnon hδk.le hu).mono
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hbN : EntryBound (bNorm (T k) (n k)-denseRow (T k)) (b k) := by
    apply (bNorm_error (T k) hk.1 hnpos hnC hk.2 hLk (δ k) hδnon hu).mono
    dsimp [b,N,L,p,l]
    gcongr
  have hvN : EntryBound (rNorm (T k) (n k)-activeSigned (T k)) (v k) := by
    apply (rNorm_error (T k) hk.1 hnpos hnC hk.2 (δ k) hδnon hu).mono
    dsimp [v,N]
    gcongr
  have hsep : 2*(M+e k)<(n k:ℝ) := by change 2*(M+e k)<N k; linarith
  have hmodel := jointModel_ordered_eq (T k) hk.1 hr2 (n := n k) (by change 2*M < N k; linarith)
  refine ⟨henon,hi,jointMatched_of_ordered_close (T k) hr2 hi (e k) M henon hM hsep ?_⟩
  intro i hi'
  have hcard : (jointReference (r k) (n k) (T k).exc (activeParts (T k)).card).length =
      Fintype.card (AlignedIndex (T k)) := by
    simp [jointReference,AlignedIndex,Active,Fintype.card_sum,Fintype.card_coe] <;> omega
  have hw := actual_joint_weyl (T k) hk.1 hnpos hk.2 hi hLk (δ k) hδnon hδk.le hu
    (a k) (b k) (v k) hanon hak.le hbnon hbk.le hvnon hvk.le hD hbN hvN i (hcard ▸ hi')
  rw [hmodel] at hw
  refine ⟨hw.trans ?_,jointModel_reference_bound (T k) hk.1 (n k) i hi'⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * δ k)) hB₀) le_rfl) le_rfl

/-- Original target, with no changed hypothesis and no new proof axiom. -/
theorem joint_sq_limit_proof : JointSqLimitStatement := joint_sq_limit_of_matching joint_matching_proof

theorem joint_l1_limit_proof : JointL1LimitStatement := joint_l1_limit_of_matching joint_matching_proof

end
end UnifiedSpectralRigidityLean.V05
