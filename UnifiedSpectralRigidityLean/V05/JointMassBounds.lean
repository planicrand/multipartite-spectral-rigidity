import UnifiedSpectralRigidityLean.V05.JointAlignedBlocks
import UnifiedSpectralRigidityLean.V05.JointCoreModel
import UnifiedSpectralRigidityLean.V05.JointClusterCosts

/-! Scalar size bounds for the normalized compressed core. These are uniform
in both r and n and require no assumption on their relative growth. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix
noncomputable section

theorem offset_natAbs_le {r C : ℕ} (T : Template r) (hb : BoundedJoint C T) (a : Fin r) :
    (T.offset a).natAbs≤C :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (T.offset i).natAbs) (Finset.mem_univ a)).trans hb.2.1

theorem partSize_upper_joint {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T) (a : Fin r) :
    partSize T n a≤n+C := by
  have h := offset_natAbs_le T hb a
  unfold partSize
  omega

/-- A general normalized column, used with the actual square-root mass vector. -/
def columnMass {I : Type} [Fintype I] (d : Column I) : ℝ := ∑ i, (d i 0)^2

def normalizedColumn {I : Type} [Fintype I] (d : Column I) : Column I :=
  (Real.sqrt (columnMass d))⁻¹ • d

theorem columnMass_nonneg {I : Type} [Fintype I] (d : Column I) : 0≤columnMass d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normalizedColumn_unit {I : Type} [Fintype I] (d : Column I) (hd : 0<columnMass d) :
    (normalizedColumn d)ᵀ*normalizedColumn d=1 := by
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  have hsq : (Real.sqrt (columnMass d))^2=columnMass d := Real.sq_sqrt hd.le
  rw [Matrix.one_apply_eq]
  change (∑ i, ((Real.sqrt (columnMass d))⁻¹*d i 0)*((Real.sqrt (columnMass d))⁻¹*d i 0)) = 1
  have he (i : I) : ((Real.sqrt (columnMass d))⁻¹*d i 0)*
      ((Real.sqrt (columnMass d))⁻¹*d i 0) = (Real.sqrt (columnMass d))⁻¹^2*(d i 0)^2 := by ring
  simp only [he,← Finset.mul_sum,inv_pow,hsq]
  change (columnMass d)⁻¹ * columnMass d = 1
  exact inv_mul_cancel₀ hd.ne'

theorem normalizedColumn_scale {I : Type} [Fintype I] (d : Column I) (hd : 0<columnMass d) :
    d=Real.sqrt (columnMass d) • normalizedColumn d := by
  rw [normalizedColumn,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.2 hd).ne',one_smul]

theorem compressedMass_aggregate_sq {r n : ℕ} (T : Template r) :
    (compressedMassRoot T n (.inr ()) 0)^2 = ((r-(activeParts T).card : ℕ):ℝ)*(n:ℝ) := by
  simp [compressedMassRoot,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg (r-(activeParts T).card))]

theorem compressedMass_active_sq {r n : ℕ} (T : Template r) (a : Active T) :
    (compressedMassRoot T n (.inl a) 0)^2 = (partSize T n a.val:ℝ) := by
  simp [compressedMassRoot,Real.sq_sqrt (Nat.cast_nonneg (partSize T n a.val))]

theorem compressedMass_lower {r n : ℕ} (T : Template r) :
    ((r-(activeParts T).card : ℕ):ℝ)*(n:ℝ)≤columnMass (compressedMassRoot T n) := by
  rw [← compressedMass_aggregate_sq T (n:=n)]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (compressedMassRoot T n i 0)) (Finset.mem_univ (Sum.inr () : JointCore T))

theorem compressedMass_pos {r n : ℕ} (T : Template r) (hn : 0<n)
    (hi : ∃ a : Fin r, a ∉ activeParts T) : 0<columnMass (compressedMassRoot T n) := by
  have ha : 0<r-(activeParts T).card := by have h := active_card_lt T hi; omega
  exact (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hn)).trans_le (compressedMass_lower T)

/-- Exact mass, obtained by partitioning the sum of all part sizes. -/
theorem compressedMass_total {r n : ℕ} (T : Template r) (hp : ∀ i, 0<partSize T n i) :
    columnMass (compressedMassRoot T n) = (r:ℝ)*(n:ℝ)-(T.exc:ℝ) := by
  classical
  let A := activeParts T
  have hnon (i : Fin r) : 0≤(n:ℤ)+T.offset i := by
    have h := hp i
    unfold partSize at h
    omega
  have hcard := card_vertices T hnon
  simp only [Vertices,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hcard
  have hcast : (∑ i : Fin r, (partSize T n i:ℝ))+(T.exc:ℝ)=(r:ℝ)*(n:ℝ) := by
    exact_mod_cast hcard
  have hactive : (∑ i : Active T, (partSize T n i.val:ℝ)) = ∑ i ∈ A, (partSize T n i:ℝ) := by
    change (∑ i : {i : Fin r // i ∈ A}, (partSize T n i.val:ℝ)) = _
    exact Finset.sum_attach A (fun i => (partSize T n i:ℝ))
  have hinactive : (∑ i ∈ Aᶜ, (partSize T n i:ℝ))=((r-A.card : ℕ):ℝ)*(n:ℝ) := by
    calc
      _ = ∑ _i ∈ Aᶜ, (n:ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [inactive_size T (by simpa [A] using hi)]
      _ = _ := by simp [Finset.card_compl,nsmul_eq_mul]
  have hsplit : (∑ i ∈ A, (partSize T n i:ℝ))+(∑ i ∈ Aᶜ, (partSize T n i:ℝ)) =
      ∑ i : Fin r, (partSize T n i:ℝ) := by
    exact Finset.sum_add_sum_compl A (fun i => (partSize T n i:ℝ))
  unfold columnMass
  rw [Fintype.sum_sum_type]
  simp only [compressedMass_active_sq, hactive]
  have hunit : (∑ i : Unit, (compressedMassRoot T n (.inr i) 0)^2) =
      ((r-A.card : ℕ):ℝ)*(n:ℝ) := by
    simpa [A] using (compressedMass_aggregate_sq T (n:=n))
  rw [hunit,← hinactive,hsplit]
  linarith only [hcast]

/-- For n≥C, the active normalized coordinates have squared magnitude at
most 2/(r-m), with no dependence on the relative growth rate of n. -/
theorem normalized_active_sq_bound {r n C : ℕ} (T : Template r) (hb : BoundedJoint C T)
    (hn : 0<n) (hnC : C≤n) (hi : ∃ a : Fin r, a ∉ activeParts T) (a : Active T) :
    (normalizedColumn (compressedMassRoot T n) (.inl a) 0)^2 ≤
      2/((r-(activeParts T).card : ℕ):ℝ) := by
  let d := compressedMassRoot T n
  let q : ℝ := ((r-(activeParts T).card : ℕ):ℝ)
  have hq : 0<q := by
    have hh := active_card_lt T hi
    dsimp [q]
    exact_mod_cast (show 0<r-(activeParts T).card by omega)
  have hm : 0<columnMass d := compressedMass_pos T hn hi
  have hlow : q*(n:ℝ)≤columnMass d := compressedMass_lower T
  have hupper : (partSize T n a.val:ℝ)≤2*(n:ℝ) := by
    have h := partSize_upper_joint (n:=n) T hb a.val
    exact_mod_cast (show partSize T n a.val≤2*n by omega)
  have hsq : (normalizedColumn d (.inl a) 0)^2=(partSize T n a.val:ℝ)/columnMass d := by
    simp [normalizedColumn,Matrix.smul_apply,smul_eq_mul,mul_pow,inv_pow,
      Real.sq_sqrt hm.le,d,compressedMass_active_sq,div_eq_mul_inv,mul_comm]
  change (normalizedColumn d (.inl a) 0)^2≤2/q
  rw [hsq]
  apply (div_le_div_iff₀ hm hq).mpr
  have h := mul_le_mul_of_nonneg_right hupper hq.le
  nlinarith only [h,hlow]

end
end UnifiedSpectralRigidityLean.V05
