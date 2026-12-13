import UnifiedSpectralRigidityLean.V05.JointConstrainedIndex
import UnifiedSpectralRigidityLean.V05.JointCoreBilinear
import UnifiedSpectralRigidityLean.V05.JointCoreTrim

/-! Direct negative spectral count bounds for a complete multipartite core.
Avoid constructing the negative spectrum of the induced core, or a sorted
list of its part sizes. The next layer needs only the three thresholds
n±1/2, 1/2 and a fixed large constant. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped Matrix BigOperators
noncomputable section

/-- A single part sum satisfies the elementary weighted Cauchy bound. -/
theorem partSum_sq_le {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (lab : I→Option (Fin r)) (v : I→ℝ) (i : Fin r) :
    (partSum lab v i)^2≤partMass lab i * partSum lab (fun j => (v j)^2) i := by
  classical
  let f (j : I) : ℝ := if lab j=some i then 1 else 0
  let g (j : I) : ℝ := if lab j=some i then v j else 0
  have hp (j : I) : f j*g j=g j := by by_cases h : lab j=some i <;> simp [f,g,h]
  have hf (j : I) : (f j)^2=f j := by by_cases h : lab j=some i <;> simp [f,h]
  have hg (j : I) : (g j)^2=if lab j=some i then (v j)^2 else 0 := by by_cases h : lab j=some i <;> simp [g,h]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp_rw [hp,hf,hg] at h
  exact h

/-- On the core, if all part sums of parts of size greater than q vanish,
then the negative quadratic form is at most q times the squared norm. -/
theorem negative_core_form_le {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
    (G : Adj I) (lab : I→Option (Fin r)) (q : ℝ) (hq : 0≤q)
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (v : I→ℝ) (hv : SupportedOnCore lab v)
    (hz : ∀ i, q<partMass lab i → partSum lab v i=0) :
    -(v⬝ᵥ(matrix G*ᵥv))≤q*(v⬝ᵥv) := by
  classical
  have hsq : SupportedOnCore lab (fun j => (v j)^2) := by intro j hj; simp [hv j hj]
  have hbound : ∑ i, (partSum lab v i)^2≤q*(v⬝ᵥv) := by
    rw [show v⬝ᵥv=∑ j, (v j)^2 by simp [dotProduct,pow_two],← core_sum_parts lab _ hsq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0≤partSum lab (fun j => (v j)^2) i := by unfold partSum; exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
    by_cases hi : q<partMass lab i
    · simpa only [hz i hi, zero_pow (by decide : 2 ≠ 0)] using mul_nonneg hq hp
    · exact (partSum_sq_le lab v i).trans (mul_le_mul_of_nonneg_right (le_of_not_gt hi) hp)
  rw [core_bilinear G lab hcore v v hv hv]
  simp_rw [← pow_two]
  linarith only [hbound,sq_nonneg (∑ j, v j)]

/-- Threshold lower bound p_q ≤ 1+B_q. The one constraint is that the
part-constant vector has total sum zero. -/
theorem core_negative_count_lower {N r : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) (lab : Fin N→Option (Fin r))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (q : ℝ) (hq : 0≤q) :
    Nat.card {i : Fin r // q<partMass lab i}≤1+tally (-1) q xs := by
  classical
  obtain ⟨U,ell,hU,hUt,hA,hperm⟩ := spectrum_diagonal G hG xs hx
  let L := {i : Fin r // q<partMass lab i}
  let E : Matrix (Fin N) L ℝ := fun v j => if lab v=some j.val then 1 else 0
  let P : Matrix Unit L ℝ := fun _ j => partMass lab j.val
  let W := Uᵀ*E
  have hpos : ∀ x : L→ℝ, x≠0 → P*ᵥx=0 →
      0<∑ i, (-ell i-q)*((W*ᵥx) i)^2 := by
    intro x hx0 hP
    let z (i : Fin r) : ℝ := if hi : q<partMass lab i then x ⟨i,hi⟩ else 0
    let v := E*ᵥx
    have hz (i : L) : z i.val=x i := by simp [z,i.property]
    have hv : v=onParts lab z := by
      funext j
      cases h : lab j with
      | none => simp [v,E,Matrix.mulVec,dotProduct,onParts,h]
      | some i =>
        by_cases hi : q<partMass lab i
        · have he (a : L) : i=a.val ↔ a=⟨i,hi⟩ := by constructor; intro h; exact Subtype.ext h.symm; intro h; exact (congrArg Subtype.val h).symm
          simp [v,E,Matrix.mulVec,dotProduct,onParts,h,z,hi,he]
          rw [Finset.sum_eq_single (⟨i,hi⟩ : L)]
          · simp
          · intro a _ hne
            simp [hne]
          · simp
        · have he (a : L) : i≠a.val := fun h => hi (by simpa [h] using a.property)
          simp [v,E,Matrix.mulVec,dotProduct,onParts,h,z,hi,he]
    have hsum : ∑ i, partMass lab i*z i=0 := by
      have hh : (∑ i, partMass lab i*z i)=∑ j : L, partMass lab j.val*x j := by
        have hsub : (∑ j : L, partMass lab j.val*z j.val)=
            ∑ i∈Finset.univ.filter (fun i => q<partMass lab i), partMass lab i*z i := by
          exact (Finset.sum_subtype (p := fun i => q < partMass lab i)
            (Finset.univ.filter (fun i => q < partMass lab i)) (by simp)
            (fun i => partMass lab i * z i)).symm
        rw [Finset.sum_filter] at hsub
        have hp (i : Fin r) : (if q<partMass lab i then partMass lab i*z i else 0)=partMass lab i*z i := by
          by_cases hi : q<partMass lab i <;> simp [hi,z]
        simp_rw [hp,hz] at hsub
        exact hsub.symm
      rw [hh]
      exact congrFun hP ()
    have hnorm := onParts_norm lab z
    have hqf := onParts_zero_sum_quadratic G lab hcore z hsum
    rw [← hv] at hnorm hqf
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx0
    have hnon (i : Fin r) : 0≤(partMass lab i-q)*partMass lab i*(z i)^2 := by
      by_cases hi : q<partMass lab i
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hi.le) (hq.trans hi.le)) (sq_nonneg _)
      · simp [z,hi]
    have hstrict : 0<(partMass lab j.val-q)*partMass lab j.val*(z j.val)^2 :=
      mul_pos (mul_pos (sub_pos.mpr j.property) (hq.trans_lt j.property)) (sq_pos_of_ne_zero (by simpa [hz] using hj))
    have hsumpos := hstrict.trans_le (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ j.val))
    have hineq : 0< -(v⬝ᵥ(matrix G*ᵥv))-q*(v⬝ᵥv) := by
      rw [hnorm,hqf]
      have he (i : Fin r) : (partMass lab i-q)*partMass lab i*(z i)^2=
          (partMass lab i)^2*(z i)^2-q*(partMass lab i*(z i)^2) := by ring
      simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum] at hsumpos
      linarith only [hsumpos]
    obtain ⟨h1,h2⟩ := orthogonal_spectral_form (matrix G) U ell hU hA v
    have hW : W*ᵥx=Uᵀ*ᵥv := by simp [W,v,Matrix.mulVec_mulVec]
    rw [h1,h2] at hineq
    have he (i : Fin N) : (-ell i-q)*((W*ᵥx) i)^2 =
        -(ell i*((Uᵀ*ᵥv) i)^2)-q*((Uᵀ*ᵥv) i)^2 := by rw [hW]; ring
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
    exact hineq
  have hc := constrained_positive_index (fun i => -ell i-q) W P hpos
  rw [Nat.card_eq_fintype_card]
  have he : Nat.card {i : Fin N // 0< -ell i-q}=tally (-1) q xs := by
    rw [Nat.card_eq_fintype_card,← tally_perm (-1) q hperm]
    simpa using card_tally ell (-1) q
  rw [he] at hc
  simpa [L] using hc

/-- Threshold upper bound B_q ≤ e+p_q. Impose zero exceptional
coordinates and zero sum on every part of size greater than q. -/
theorem core_negative_count_upper {N r : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) (lab : Fin N→Option (Fin r))
    (hcore : ∀ v w i j, lab v=some i → lab w=some j → G v w=decide (i≠j))
    (q : ℝ) (hq : 0≤q) :
    tally (-1) q xs≤Nat.card {v : Fin N // lab v=none}+Nat.card {i : Fin r // q<partMass lab i} := by
  classical
  obtain ⟨U,ell,hU,hUt,hA,hperm⟩ := spectrum_diagonal G hG xs hx
  let L := {i : Fin r // q<partMass lab i}
  let X := {v : Fin N // lab v=none}
  let B : Matrix (X ⊕ L) (Fin N) ℝ := fun a j => match a with
    | .inl x => if j=x.val then 1 else 0
    | .inr i => if lab j=some i.val then 1 else 0
  let P := B*U
  have h (x : Fin N→ℝ) (hx0 : P*ᵥx=0) : ∑ i, (-ell i-q)*(x i)^2≤0 := by
    let v := U*ᵥx
    have hv : B*ᵥv=0 := by simpa [P,v,Matrix.mulVec_mulVec] using hx0
    have hsupport : SupportedOnCore lab v := by
      intro j hj
      have h := congrFun hv (Sum.inl (⟨j,hj⟩ : X))
      simpa [B,Matrix.mulVec,dotProduct,ite_mul] using h
    have hsum (i : Fin r) (hi : q<partMass lab i) : partSum lab v i=0 := by
      have h := congrFun hv (Sum.inr (⟨i,hi⟩ : L))
      simpa [B,Matrix.mulVec,dotProduct,partSum,ite_mul] using h
    have hbound := negative_core_form_le G lab q hq hcore v hsupport hsum
    have hv' : Uᵀ*ᵥv=x := by simp [v,Matrix.mulVec_mulVec,hUt]
    obtain ⟨h1,h2⟩ := orthogonal_spectral_form (matrix G) U ell hU hA v
    rw [hv'] at h1 h2
    rw [h1,h2] at hbound
    have he (i : Fin N) : (-ell i-q)*(x i)^2= -(ell i*(x i)^2)-q*(x i)^2 := by ring
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
    linarith only [hbound]
  have hc := positive_index_le_constraints (fun i => -ell i-q) P h
  have he : Nat.card {i : Fin N // 0< -ell i-q}=tally (-1) q xs := by
    rw [Nat.card_eq_fintype_card,← tally_perm (-1) q hperm]
    simpa using card_tally ell (-1) q
  rw [he,Fintype.card_sum] at hc
  simpa [L,X,Nat.card_eq_fintype_card] using hc

end
end UnifiedSpectralRigidityLean.V05
