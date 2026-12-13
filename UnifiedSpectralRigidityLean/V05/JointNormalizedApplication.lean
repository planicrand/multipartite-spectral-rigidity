import UnifiedSpectralRigidityLean.V05.JointAlignedApplication

/-! Bounds for the actual normalized couplings in the two-stage theorem.
No term grows like n/r. The two small errors are respectively
(p/l)^2+2m δ(p/l) and C/n+2m δ². -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section

abbrev activeSigned {r : ℕ} (T : Template r) : Matrix (Active T) (Fin T.exc) ℝ :=
  fun a x => (signedIncidence T a.val x:ℝ)

def scaledSparse {r : ℕ} (T : Template r) (n : ℕ) : Matrix (JointCore T) (Fin T.exc) ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ • (massDiagonal T n*compressedSigned T)

def bNorm {r : ℕ} (T : Template r) (n : ℕ) := (Real.sqrt (jointL T n))⁻¹ • jointB T n
def rNorm {r : ℕ} (T : Template r) (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • jointR T n

theorem activeSigned_entryBound {r : ℕ} (T : Template r) : EntryBound (activeSigned T) 1 := by
  intro i j
  have h := signedIncidence_bounds T i.val j
  apply abs_le.mpr
  change -(1:ℝ)≤(signedIncidence T i.val j:ℝ) ∧ (signedIncidence T i.val j:ℝ)≤1
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem denseRow_entryBound {r : ℕ} (T : Template r) : EntryBound (denseRow T) 1 := by
  intro i j
  cases h : dense T j <;> simp [denseRow,flag,h]

theorem exception_entryBound {r : ℕ} (T : Template r) : EntryBound (matrix T.exceptional) 1 := by
  intro i j; cases h : T.exceptional i j <;> simp [matrix,h]

theorem offset_abs_bound {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) (i : Fin r) :
    |(T.offset i:ℝ)|≤C := by
  have hh := offset_natAbs_le T hb i
  apply abs_le.mpr
  exact ⟨by exact_mod_cast (show -(C:ℤ)≤T.offset i by omega),
    by exact_mod_cast (show T.offset i≤(C:ℤ) by omega)⟩

theorem scaledSparse_aggregate_zero {r : ℕ} (T : Template r) (n : ℕ) (j : Fin T.exc) :
    scaledSparse T n (.inr ()) j=0 := by
  simp [scaledSparse,massDiagonal,Matrix.diagonal_mul,compressedSigned,Matrix.smul_apply,smul_eq_mul]

theorem scaledSparse_active_entry {r n : ℕ} (T : Template r) (hn : 0<n)
    (hp : ∀ i, 0<partSize T n i) (i : Active T) (j : Fin T.exc) :
    scaledSparse T n (.inl i) j = Real.sqrt (1+(T.offset i.val:ℝ)/(n:ℝ))*activeSigned T i j := by
  have hnon : 0≤(n:ℤ)+T.offset i.val := by
    have h := hp i.val
    unfold partSize at h
    omega
  have hsz : (partSize T n i.val:ℝ)=(n:ℝ)+(T.offset i.val:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnon
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hns : Real.sqrt (n:ℝ)≠0 := (Real.sqrt_pos.2 hnR).ne'
  have hratio : 1+(T.offset i.val:ℝ)/(n:ℝ) = ((n:ℝ)+(T.offset i.val:ℝ))/(n:ℝ) := by
    field_simp [hnR.ne']
  rw [hratio,Real.sqrt_div (by rw [← hsz]; positivity),← hsz]
  simp only [scaledSparse,massDiagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,
    compressedMassRoot,compressedSigned,activeSigned,Sum.elim_inl]
  ring

theorem scaledSparse_active_error {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hp : ∀ i, 0<partSize T n i) (i : Active T) (j : Fin T.exc) :
    |scaledSparse T n (.inl i) j-activeSigned T i j|≤(C:ℝ)/(n:ℝ) := by
  rw [scaledSparse_active_entry T hn hp]
  rw [show Real.sqrt (1+(T.offset i.val:ℝ)/(n:ℝ))*activeSigned T i j-activeSigned T i j =
      (Real.sqrt (1+(T.offset i.val:ℝ)/(n:ℝ))-1)*activeSigned T i j by ring,abs_mul]
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hsz : 0≤(n:ℤ)+T.offset i.val := by
    have h := hp i.val; unfold partSize at h; omega
  have he := sqrt_ratio_error (n:ℝ) (T.offset i.val:ℝ) hnR (by exact_mod_cast hsz)
  calc
    _ ≤ (|(T.offset i.val:ℝ)|/(n:ℝ))*1 :=
      mul_le_mul he (activeSigned_entryBound T i j) (abs_nonneg _) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right (offset_abs_bound T hb i.val) hnR.le

theorem scaledSparse_active_bound {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hnC : C≤n) (hp : ∀ i, 0<partSize T n i) (i : Active T) (j : Fin T.exc) :
    |scaledSparse T n (.inl i) j|≤2 := by
  have he := scaledSparse_active_error T hb hn hp i j
  have hv := activeSigned_entryBound T i j
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hCn : (C:ℝ)/(n:ℝ)≤1 := (div_le_iff₀ hnR).mpr (by simpa using (show (C:ℝ)≤(n:ℝ) by exact_mod_cast hnC))
  have h := abs_add_le (scaledSparse T n (.inl i) j-activeSigned T i j) (activeSigned T i j)
  rw [sub_add_cancel] at h
  linarith only [h,he,hv,hCn]

theorem rotated_scaledSparse_eq {r : ℕ} (T : Template r) (n : ℕ) :
    (jointAlign T n)ᵀ*scaledSparse T n = (Real.sqrt (n:ℝ))⁻¹ • jointRotSparse T n := by
  simp only [scaledSparse,Matrix.mul_smul,jointRotSparse]

theorem rNorm_error {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hnC : C≤n) (hp : ∀ i, 0<partSize T n i)
    (δ : ℝ) (hδ : 0≤δ) (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ) :
    EntryBound (rNorm T n-activeSigned T) ((C:ℝ)/(n:ℝ)+2*(Fintype.card (Active T):ℝ)*δ^2) := by
  have hh := alignedSparse_active_bound (jointUnit T n) (scaledSparse T n)
    (jointUnit_aggregate_nonneg T n) δ 2 hδ (by norm_num) hu
    (scaledSparse_active_bound T hb hn hnC hp) (scaledSparse_aggregate_zero T n)
  change ∀ i j, |((jointAlign T n)ᵀ*scaledSparse T n) (.inl i) j-scaledSparse T n (.inl i) j|≤_ at hh
  rw [rotated_scaledSparse_eq] at hh
  intro i j
  have h₁ := hh i j
  change |rNorm T n i j-scaledSparse T n (.inl i) j|≤_ at h₁
  have h₂ := scaledSparse_active_error T hb hn hp i j
  change |rNorm T n i j-activeSigned T i j|≤_
  have he : rNorm T n i j-activeSigned T i j =
    (rNorm T n i j-scaledSparse T n (.inl i) j)+(scaledSparse T n (.inl i) j-activeSigned T i j) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

theorem sqrt_top_ratio {s L n : ℝ} (hs : 0≤s) (hL : 0<L) (hn : 0<n)
    (he : s^2=L+n) : |s/Real.sqrt L-1|≤n/L := by
  let v := s/Real.sqrt L
  have hv : 0≤v := by dsimp [v]; positivity
  have hsq : v^2=1+n/L := by
    dsimp [v]
    rw [div_pow,Real.sq_sqrt hL.le,he]
    field_simp [hL.ne']
  have hprod : (v-1)*(v+1)=n/L := by nlinarith only [hsq]
  have ha := congrArg abs hprod
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤v+1),abs_of_nonneg (by positivity : 0≤n/L)] at ha
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1≤v+1)).trans_eq ha

/-- Coupling to the top mode, with the dense component normalized by sqrt L.
The sparse correction is estimated after scaling by sqrt n. -/
theorem bNorm_error {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hnC : C≤n) (hp : ∀ i, 0<partSize T n i)
    (hL : 0<jointL T n) (δ : ℝ) (hδ : 0≤δ)
    (hu : ∀ i : Active T, |jointUnit T n (.inl i) 0|≤δ) :
    EntryBound (bNorm T n-denseRow T) ((n:ℝ)/jointL T n+
      2*(Fintype.card (Active T):ℝ)*δ*(Real.sqrt (n:ℝ)/Real.sqrt (jointL T n))) := by
  let p := Real.sqrt (n:ℝ)
  let l := Real.sqrt (jointL T n)
  let s := Real.sqrt (jointMass T n)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp0 : 0<p := Real.sqrt_pos.2 hnR
  have hl0 : 0<l := Real.sqrt_pos.2 hL
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hmass : 0≤jointMass T n := columnMass_nonneg _
  have hs : s^2=jointL T n+(n:ℝ) := by
    dsimp [s]; rw [Real.sq_sqrt hmass,jointL]; ring
  have hratio := sqrt_top_ratio hs0 hL hnR hs
  have hh := alignedSparse_top_bound (jointUnit T n) (scaledSparse T n)
    (jointUnit_aggregate_nonneg T n) δ 2 hδ (by norm_num) hu
    (scaledSparse_active_bound T hb hn hnC hp) (scaledSparse_aggregate_zero T n)
  change ∀ j, |((jointAlign T n)ᵀ*scaledSparse T n) (.inr ()) j|≤_ at hh
  rw [rotated_scaledSparse_eq] at hh
  intro i j
  let z := jointRotSparse T n (.inr ()) j
  have hz : |p⁻¹*z|≤(Fintype.card (Active T):ℝ)*δ*2 := hh j
  have hentry : (bNorm T n-denseRow T) i j =
    (s/l-1)*denseRow T i j+(p/l)*(p⁻¹*z) := by
    simp only [bNorm,jointB,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    change l⁻¹*(s*denseRow T i j+z)-denseRow T i j = _
    field_simp [hl0.ne',hp0.ne'] <;> ring
  rw [hentry]
  have h₁ : |(s/l-1)*denseRow T i j|≤(n:ℝ)/jointL T n := by
    rw [abs_mul]
    calc
      _ ≤ ((n:ℝ)/jointL T n)*1 := mul_le_mul hratio (denseRow_entryBound T i j) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h₂ : |(p/l)*(p⁻¹*z)|≤2*(Fintype.card (Active T):ℝ)*δ*(p/l) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤p/l)]
    calc
      _ ≤ (p/l)*((Fintype.card (Active T):ℝ)*δ*2) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

end
end UnifiedSpectralRigidityLean.V05
