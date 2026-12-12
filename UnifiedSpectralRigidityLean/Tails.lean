import MultipartiteRigidityLean.TailEnergy
import MultipartiteRigidityLean.RankTail

namespace UnifiedSpectralRigidityLean
open MultipartiteRigidityLean

/-- The two-order principal selection lemma of the unified manuscript. -/
theorem principal_selection {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hs : A.transpose = A) (k : ℕ) (hk : k ≤ A.rank) :
    ∃ m, (m = k ∨ m = k+1) ∧
      ∃ f : Fin m → Fin N, Function.Injective f ∧ (Principal.principal A f).det ≠ 0 := by
  classical
  induction k with
  | zero =>
    exact ⟨0, Or.inl rfl, Fin.elim0, fun i => Fin.elim0 i, by simp [Matrix.det_fin_zero]⟩
  | succ k ih =>
    obtain ⟨m, hm, f, hf, hd⟩ := ih (by omega)
    rcases hm with hmk | hmk
    · subst m
      by_contra! h
      have h' (l : ℕ) (hl : l = k+1 ∨ l = k+2) (g : Fin l → Fin N) :
          (Principal.principal A g).det = 0 := by
        by_contra hne
        exact hne (h l (by simpa using hl) g (Principal.injective_of_det_ne_zero A g hne))
      have hz := Principal.residual_zero A hs f hd (h' _ (Or.inl rfl)) (h' _ (Or.inr rfl))
      have he := Principal.factor_of_residual_zero A f hz
      have hb : A.rank ≤ k := by
        rw [he]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
      omega
    · subst m
      exact ⟨k+1, Or.inl rfl, f, hf, hd⟩

/-- Sum of the squared positive and negative tails, with independent cutoffs. -/
noncomputable def tailEnergy (r s : ℕ) (xs : List ℝ) : ℝ :=
  positiveTail r xs + positiveTail s (reverseNeg xs)

theorem tailEnergy_induced_le {N m : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    (f : Fin m → Fin N) (hf : Function.Injective f) {xs ys : List ℝ}
    (hx : IsSpectrum G xs) (hy : IsSpectrum (induced G f) ys) (r s : ℕ) :
    tailEnergy r s ys ≤ tailEnergy r s xs := by
  have hN : m ≤ N := by simpa using Fintype.card_le_of_injective f hf
  have hxs : xs.length = N := by simpa using hx.1
  have hys : ys.length = m := by simpa using hy.1
  have hl : ys.length ≤ xs.length := by omega
  have hn : (reverseNeg ys).length ≤ (reverseNeg xs).length := by simpa [reverseNeg] using hl
  exact add_le_add
    (positiveTail_mono hl (fun i hi => (induced_ordered_entries G hG f hf hx hy i (by omega)).1) r)
    (positiveTail_mono hn (fun i hi => (induced_ordered_entries G hG f hf hx hy i
      (by simp [reverseNeg, hys] at hi; exact hi)).2) s)

theorem tailEnergy_eq_exceptional (xs : List ℝ) :
    tailEnergy 1 2 xs = exceptionalEnergy 3 xs := rfl

open scoped BigOperators

noncomputable def positiveMass (k : ℕ) (xs : List ℝ) : ℝ :=
  ∑ i ∈ Finset.range xs.length, if k ≤ i then max 0 xs[i]! else 0

/-- The functional L of the unified manuscript. -/
noncomputable def tailMass (xs : List ℝ) : ℝ :=
  2 * max (positiveMass 1 xs) (positiveMass 2 (reverseNeg xs))

private theorem positiveMass_mono {xs ys : List ℝ} (hl : ys.length ≤ xs.length)
    (h : ∀ i < ys.length, ys[i]! ≤ xs[i]!) (k : ℕ) :
    positiveMass k ys ≤ positiveMass k xs := by
  unfold positiveMass
  calc
    _ ≤ ∑ i ∈ Finset.range ys.length, if k ≤ i then max 0 xs[i]! else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      split
      · exact max_le_max le_rfl (h i (Finset.mem_range.mp hi))
      · exact le_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hl))
      (fun i _ _ => by split <;> positivity)

theorem tailMass_induced_le {N m : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    (f : Fin m → Fin N) (hf : Function.Injective f) {xs ys : List ℝ}
    (hx : IsSpectrum G xs) (hy : IsSpectrum (induced G f) ys) :
    tailMass ys ≤ tailMass xs := by
  have hN : m ≤ N := by simpa using Fintype.card_le_of_injective f hf
  have hxs : xs.length = N := by simpa using hx.1
  have hys : ys.length = m := by simpa using hy.1
  have hl : ys.length ≤ xs.length := by omega
  have hn : (reverseNeg ys).length ≤ (reverseNeg xs).length := by simpa [reverseNeg] using hl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le_max
    (positiveMass_mono hl (fun i hi => (induced_ordered_entries G hG f hf hx hy i (by omega)).1) 1)
    (positiveMass_mono hn (fun i hi => (induced_ordered_entries G hG f hf hx hy i
      (by simpa [reverseNeg, hys] using hi)).2) 2)

/-- An explicit finite-to-general proof interface for lower bounds. -/
theorem rank_gap_from_two_orders (k r s : ℕ) (c : ℝ)
    (small : ∀ m, (m = k ∨ m = k+1) → ∀ F : Adj (Fin m), IsSimple F →
      (matrix F).det ≠ 0 → ∀ ys, IsSpectrum F ys → c ≤ tailEnergy r s ys)
    {N : ℕ} (G : Adj (Fin N)) (hG : IsSimple G) (hr : k ≤ (matrix G).rank)
    {xs : List ℝ} (hx : IsSpectrum G xs) : c ≤ tailEnergy r s xs := by
  obtain ⟨m, hm, f, hf, hd⟩ := principal_selection (matrix G) (matrix_symmetric G hG) k hr
  have hF := induced_simple G hG f
  obtain ⟨ys, hy⟩ := spectrum_exists (induced G f) hF
  exact (small m hm (induced G f) hF hd ys hy).trans (tailEnergy_induced_le G hG f hf hx hy r s)

/-- The paper's finite optimization theorem in attained-minimum form, for
any isomorphism-invariant objective presented on labeled graphs that is
monotone under induced embeddings. The supplied graph witnesses nonemptiness. -/
theorem finite_tail_optimization (k : ℕ) (cost : (N : ℕ) → Adj (Fin N) → ℝ)
    (mono : ∀ {m N : ℕ} (G : Adj (Fin N)), IsSimple G →
      ∀ (f : Fin m → Fin N), Function.Injective f → cost m (induced G f) ≤ cost N G)
    {L : ℕ} (W : Adj (Fin L)) (hW : IsSimple W) (hrW : k ≤ (matrix W).rank) :
    ∃ (m : ℕ) (F : Adj (Fin m)), (m = k ∨ m = k+1) ∧ IsSimple F ∧
      (matrix F).det ≠ 0 ∧ k ≤ (matrix F).rank ∧
      ∀ {N : ℕ} (G : Adj (Fin N)), IsSimple G → k ≤ (matrix G).rank →
        cost m F ≤ cost N G := by
  classical
  let cand : Type := Adj (Fin k) ⊕ Adj (Fin (k+1))
  let num : cand → ℕ := Sum.elim (fun _ => k) (fun _ => k+1)
  let graph : (c : cand) → Adj (Fin (num c)) := fun c =>
    match c with | .inl a => a | .inr a => a
  let s : Finset cand := Finset.univ.filter fun c => IsSimple (graph c) ∧ (matrix (graph c)).det ≠ 0
  have reduce {N : ℕ} (G : Adj (Fin N)) (hs : IsSimple G) (hr : k ≤ (matrix G).rank) :
      ∃ c ∈ s, cost (num c) (graph c) ≤ cost N G := by
    obtain ⟨m, hm, f, hi, hd⟩ := principal_selection (matrix G) (matrix_symmetric G hs) k hr
    have hF : IsSimple (induced G f) := induced_simple G hs f
    have hD : (matrix (induced G f)).det ≠ 0 := hd
    rcases hm with hmk | hmk
    · subst m
      exact ⟨Sum.inl (induced G f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hD⟩,
        mono G hs f hi⟩
    · subst m
      exact ⟨Sum.inr (induced G f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, hD⟩,
        mono G hs f hi⟩
  obtain ⟨w, hw, _⟩ := reduce W hW hrW
  obtain ⟨c, hc, hmin⟩ := s.exists_min_image (fun c => cost (num c) (graph c)) ⟨w, hw⟩
  have hs := (Finset.mem_filter.mp hc).2
  have hm : num c = k ∨ num c = k+1 := by cases c <;> simp [num]
  have hu : IsUnit (matrix (graph c)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs.2)
  have hr : (matrix (graph c)).rank = num c := by rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  refine ⟨num c, graph c, hm, hs.1, hs.2, by omega, ?_⟩
  intro N G hG hg
  obtain ⟨d, hd, hd'⟩ := reduce G hG hg
  exact (hmin d hd).trans hd'


private theorem positiveTail_nonneg (k : ℕ) (xs : List ℝ) :
    0 ≤ positiveTail k xs := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

private theorem entry_le_positiveTail (xs : List ℝ) {k i : ℕ}
    (hk : k ≤ i) (hi : i < xs.length) : (max 0 xs[i]!)^2 ≤ positiveTail k xs := by
  unfold positiveTail
  have h := Finset.single_le_sum
    (f := fun j => if k ≤ j then (max 0 xs[j]!)^2 else 0)
    (fun j _ => by dsimp; split <;> positivity) (Finset.mem_range.mpr hi)
  simpa only [if_pos hk] using h

theorem tailEnergy_positive_of_nonsingular {m r s : ℕ} (F : Adj (Fin m))
    (hs : IsSimple F) (hd : (matrix F).det ≠ 0) (xs : List ℝ)
    (hx : IsSpectrum F xs) (h : r+s < m) : 0 < tailEnergy r s xs := by
  have hl : xs.length = m := by simpa using hx.1
  have hr : r < xs.length := by omega
  have ht : ∀ x ∈ xs, x ≠ 0 := by
    intro x hx' hz
    subst x
    exact hd ((matrix_det_eq_spectrum_prod F hs hx).trans (List.prod_eq_zero hx'))
  have hv : xs[r]! ≠ 0 := by
    rw [getElem!_pos xs r hr]
    exact ht _ (List.getElem_mem hr)
  have hp := positiveTail_nonneg r xs
  have hn := positiveTail_nonneg s (reverseNeg xs)
  unfold tailEnergy
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hidx : xs.length-1-r < (reverseNeg xs).length := by simp [reverseNeg]; omega
    have hb := entry_le_positiveTail (reverseNeg xs) (i := xs.length-1-r) (k := s) (by omega) hidx
    rw [reverseNeg_get hr, max_eq_right (by linarith)] at hb
    have : 0 < (-xs[r]!)^2 := sq_pos_of_ne_zero (by simpa using hv)
    linarith
  · have hb := entry_le_positiveTail xs (le_refl r) hr
    rw [max_eq_right hpos.le] at hb
    have : 0 < (xs[r]!)^2 := sq_pos_of_ne_zero hv
    linarith

def completeGraph (m : ℕ) : Adj (Fin m) := fun i j => decide (i ≠ j)

theorem completeGraph_simple (m : ℕ) : IsSimple (completeGraph m) := by
  exact ⟨fun i j => by simp [completeGraph, ne_comm], fun i => by simp [completeGraph]⟩

theorem completeGraph_nonsingular {m : ℕ} (hm : 2 ≤ m) :
    (matrix (completeGraph m)).det ≠ 0 := by
  classical
  intro hz
  obtain ⟨v, hv, hzero⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := matrix (completeGraph m))).mpr hz
  let z := ∑ j : Fin m, v j
  have hvz (i : Fin m) : v i = z := by
    have hh := congrFun hzero i
    change (∑ j, (if completeGraph m i j then (1:ℝ) else 0) * v j) = 0 at hh
    have he : (∑ j, (if completeGraph m i j then (1:ℝ) else 0) * v j) = z - v i := by
      have he' (j : Fin m) : (if completeGraph m i j then (1:ℝ) else 0) * v j =
          v j - if i = j then v j else 0 := by
        by_cases h : i = j <;> simp [completeGraph, h]
      simp_rw [he', Finset.sum_sub_distrib]
      simp [z, Finset.sum_ite_eq]
    linarith
  have hsum : z = (m:ℝ) * z := by
    dsimp only [z] at ⊢
    change (∑ j : Fin m, v j) = (m:ℝ) * z
    simp [hvz, nsmul_eq_mul]
  have hmR : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz' : z = 0 := by
    have hh : ((m:ℝ)-1)*z = 0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_left (by linarith)
  exact hv (funext fun i => (hvz i).trans hz')

noncomputable def graphTail (r s N : ℕ) (G : Adj (Fin N)) : ℝ := by
  classical
  exact
    if h : IsSimple G then tailEnergy r s (spectrum G h) else 0

theorem graphTail_eq {N : ℕ} (r s : ℕ) (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) : graphTail r s N G = tailEnergy r s xs := by
  classical
  simp only [graphTail, dif_pos hG, spectrum_unique (spectrum_spec G hG) hx]

/-- The finite, positive minimum for the sum of squares of the spectral tails. -/
theorem finite_energy_minimum (r s k : ℕ) (hk : r+s < k) :
    ∃ (m : ℕ) (F : Adj (Fin m)), (m = k ∨ m = k+1) ∧ IsSimple F ∧
      (matrix F).det ≠ 0 ∧ k ≤ (matrix F).rank ∧ 0 < graphTail r s m F ∧
      ∀ {N : ℕ} (G : Adj (Fin N)), IsSimple G → k ≤ (matrix G).rank →
        graphTail r s m F ≤ graphTail r s N G := by
  have mono {m N : ℕ} (G : Adj (Fin N)) (hG : IsSimple G) (f : Fin m → Fin N)
      (hf : Function.Injective f) : graphTail r s m (induced G f) ≤ graphTail r s N G := by
    have hs := induced_simple G hG f
    rw [graphTail_eq r s G hG (spectrum_spec G hG),
      graphTail_eq r s (induced G f) hs (spectrum_spec _ hs)]
    exact tailEnergy_induced_le G hG f hf (spectrum_spec _ hG) (spectrum_spec _ hs) r s
  let W := completeGraph (k+2)
  have hu : IsUnit (matrix W) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (completeGraph_nonsingular (by omega)))
  have hW : k ≤ (matrix W).rank := by
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
    omega
  obtain ⟨m,F,hm,hs,hd,hr,hmin⟩ :=
    finite_tail_optimization k (graphTail r s) (fun G hG f hf => mono G hG f hf)
      W (completeGraph_simple _) hW
  refine ⟨m,F,hm,hs,hd,hr,?_,hmin⟩
  rw [graphTail_eq r s F hs (spectrum_spec _ hs)]
  exact tailEnergy_positive_of_nonsingular F hs hd _ (spectrum_spec F hs) (by omega)


/-- The algebraic constant in the sharp rank-six theorem. This definition
alone does not assert the sharp lower bound for graphs. -/
noncomputable def sharpRankSixConstant : ℝ :=
  let u := (1+Real.sqrt 33)/2
  let v := (1-Real.sqrt 33)/2
  ((Real.sqrt 5-1)/2)^2 + ((u-Real.sqrt (u^2-4))/2)^2 +
    ((v+Real.sqrt (v^2-4))/2)^2

theorem two_thirds_lt_sharpRankSixConstant : (2:ℝ)/3 < sharpRankSixConstant := by
  let u : ℝ := (1+Real.sqrt 33)/2
  let z : ℝ := (Real.sqrt 33-1)/2
  have h5 : (11:ℝ)/5 ≤ Real.sqrt 5 := by
    have h := Real.sqrt_le_sqrt (show ((11:ℝ)/5)^2 ≤ 5 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h33a : (5:ℝ) ≤ Real.sqrt 33 := by
    have h := Real.sqrt_le_sqrt (show (5:ℝ)^2 ≤ 33 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h33b : Real.sqrt 33 ≤ (6:ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hu1 : (3:ℝ) ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ (7:ℝ)/2 := by dsimp [u]; linarith
  have hz1 : (2:ℝ) ≤ z := by dsimp [z]; linarith
  have hz2 : z ≤ (5:ℝ)/2 := by dsimp [z]; linarith
  have hu : Real.sqrt (u^2-4) ≤ u-(3:ℝ)/5 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hu2]⟩
  have hz : Real.sqrt (z^2-4) ≤ z-1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hz2]⟩
  have hA := pow_le_pow_left₀ (show (0:ℝ) ≤ 3/5 by norm_num)
    (show (3:ℝ)/5 ≤ (Real.sqrt 5-1)/2 by linarith) 2
  have hB := pow_le_pow_left₀ (show (0:ℝ) ≤ 3/10 by norm_num)
    (show (3:ℝ)/10 ≤ (u-Real.sqrt (u^2-4))/2 by linarith) 2
  have hC := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 ≤ (z-Real.sqrt (z^2-4))/2 by linarith) 2
  have he : ((1-Real.sqrt 33)/2 : ℝ) = -z := by dsimp [z]; ring
  unfold sharpRankSixConstant
  change (2:ℝ)/3 < ((Real.sqrt 5-1)/2)^2 + ((u-Real.sqrt (u^2-4))/2)^2 +
    ((((1-Real.sqrt 33)/2)+Real.sqrt (((1-Real.sqrt 33)/2)^2-4))/2)^2
  rw [he, neg_sq]
  have hsign : (-z + Real.sqrt (z^2-4))/2 = -((z-Real.sqrt (z^2-4))/2) := by ring
  rw [hsign, neg_sq]
  linarith only [hA,hB,hC]

end UnifiedSpectralRigidityLean
