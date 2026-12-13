import UnifiedSpectralRigidityLean.V05.CandidateFacts

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Filter Topology
open scoped BigOperators Topology

/-- Cofinal counterexample argument. The integer budget eliminates any need
for a second compactness argument after the uniform spectral limit. -/
theorem six_family_from_joint (hst : JointStabilityStatement)
    (hlim : JointSqLimitStatement) (hclass : SmallJointCostClassification) :
    SixFamilyReductionStatement := by
  classical
  by_contra h
  unfold SixFamilyReductionStatement at h
  push_neg at h
  choose r hr n hn G hG xs ys hx hy hd hbad using fun k : ℕ => h k k
  have hrinf : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (hr k)
  have hninf : Tendsto n atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (hn k)
  obtain ⟨C,R,N,hst'⟩ := hst (Real.sqrt 2) (by positivity)
  let K := max R (max N 3)
  have hdata (k : ℕ) : ∃ T : Template (r k), K ≤ k →
      BoundedJoint C T ∧ (∀ i, 0 < partSize T (n k) i) ∧ Iso (G k) (graph T (n k)) := by
    by_cases hk : K ≤ k
    · have hh : R ≤ r k := (le_max_left R _).trans (hk.trans (hr k))
      have hh' : N ≤ n k := (le_max_left N 3).trans ((le_max_right R _).trans (hk.trans (hn k)))
      have hd' : sqL2 (xs k) (ys k) ≤ (Real.sqrt 2)^2 := by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        exact hd k
      obtain ⟨T,hT,hpos,hi⟩ := hst' (r k) hh (n k) hh' (G k) (hG k) (xs k) (ys k) (hx k) (hy k) hd'
      exact ⟨T,fun _ => ⟨hT,hpos,hi⟩⟩
    · exact ⟨plainTemplate (r k),fun hh => False.elim (hk hh)⟩
  choose T hT using hdata
  have he : ∀ᶠ k in atTop, BoundedJoint C (T k) ∧ (∀ i, 0 < partSize (T k) (n k) i) ∧
      IsSpectrum (graph (T k) (n k)) (xs k) ∧ IsSpectrum (balanced (r k) (n k)) (ys k) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨hb,hp,hi⟩ := hT k hk
    exact ⟨hb,hp,isSpectrum_of_iso (graphIso_symm hi) (hx k),hy k⟩
  have hc := hlim C r n hrinf hninf T xs ys he
  have hclose := (Metric.tendsto_nhds.mp hc) 1 (by norm_num : (0:ℝ) < 1)
  have hcontr : ∀ᶠ _k : ℕ in atTop, False := by
    filter_upwards [hclose,eventually_ge_atTop K] with k hk hK
    have hdist : |sqL2 (xs k) (ys k) - (jointCost (T k) : ℝ)| < 1 := by
      simpa [Real.dist_eq] using hk
    have hreal : (jointCost (T k) : ℝ) < 3 := by linarith [(abs_lt.mp hdist).1,hd k]
    have hint : jointCost (T k) < 3 := by exact_mod_cast hreal
    have hr3 : 3 ≤ r k := (le_max_right N 3).trans ((le_max_right R _).trans (hK.trans (hr k)))
    obtain ⟨_,hp,hi⟩ := hT k hK
    have hf := hclass (r k) (T k) hr3 (by omega) (n k) hp
    apply hbad k
    rcases hf with hb | hh | hI | hZ | hU | hm | hp'
    · exact Or.inl (graphIso_trans hi hb)
    · obtain ⟨i,hh⟩ := hh
      exact Or.inr (Or.inl ⟨i,graphIso_trans hi hh⟩)
    · obtain ⟨i,j,hij,hI⟩ := hI
      exact Or.inr (Or.inr (Or.inl ⟨i,j,hij,graphIso_trans hi hI⟩))
    · obtain ⟨i,hZ⟩ := hZ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,graphIso_trans hi hZ⟩)))
    · obtain ⟨i,hU⟩ := hU
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,graphIso_trans hi hU⟩))))
    · obtain ⟨p,q,hpq,hm⟩ := hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,hpq,graphIso_trans hi hm⟩)))))
    · obtain ⟨p,q,hpq,hne,hp'⟩ := hp'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p,q,hpq,hne,graphIso_trans hi hp'⟩)))))
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp hcontr
  exact hk k le_rfl

/-- The fixed-r proof reuses the entire v0.3 finite stability cover. Only
classification at the larger second-value cutoff is required as input. -/
theorem second_nearest_from_first_two (hclass : FirstTwoLimitsStatement) : SecondNearestStatement := by
  classical
  intro r hr
  have hr' : 2 ≤ r := by omega
  have hr0 : 0 < r := by omega
  obtain ⟨C,n₀,hstab⟩ := uniform_stability r hr 3 (by norm_num)
  let S : Set (Template r) := {T | T.exc ≤ C ∧ ∀ i, (T.offset i).natAbs ≤ C}
  let F := (finite_bounded_templates r C).toFinset
  have hfixed (i j : Fin r) : ∀ᶠ n in atTop, i ≠ j →
      ∀ (G : Adj (Fin (r*n))), IsSimple G → ¬ Iso G (balanced r n) → ¬ IsH r n G →
      ∀ xs ys zs, IsSpectrum G xs → IsSpectrum (balanced r n) ys →
        IsSpectrum (graph (imbalanced r i j) n) zs → sqL2 zs ys ≤ sqL2 xs ys ∧
        (sqL2 zs ys = sqL2 xs ys ↔ Iso G (graph (imbalanced r i j) n)) := by
    by_cases hij : i = j
    · exact Eventually.of_forall (fun n h => False.elim (h hij))
    let U := imbalanced r i j
    have hval : limitSqL2 U = secondValue (r:ℝ) := imbalanced_limitSqL2 hr i j hij
    have hshape (T : Template r) : ∀ᶠ n in atTop,
        Iso (graph T n) (balanced r n) ∨ IsH r n (graph T n) ∨ IsI r n (graph T n) ∨
        sqL2 (templateRoots U n) (balancedRoots r n) < sqL2 (templateRoots T n) (balancedRoots r n) := by
      by_cases ht : limitSqL2 T ≤ secondValue (r:ℝ)
      · filter_upwards [hclass r hr T ht] with n h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have hlt : limitSqL2 U < limitSqL2 T := hval.trans_lt (lt_of_not_ge ht)
        filter_upwards [(template_sqL2_limit hr' U).eventually_lt (template_sqL2_limit hr' T) hlt] with n h
        exact Or.inr (Or.inr (Or.inr h))
    have hE : ∀ᶠ n in atTop, ∀ T ∈ F.toList,
        IsSpectrum (graph T n) (templateRoots T n) ∧
        (Iso (graph T n) (balanced r n) ∨ IsH r n (graph T n) ∨ IsI r n (graph T n) ∨
          sqL2 (templateRoots U n) (balancedRoots r n) < sqL2 (templateRoots T n) (balancedRoots r n)) :=
      eventually_list_mem atTop F.toList _ (fun T _ => (templateRoots_eventually_spectrum T).and (hshape T))
    have hR : (3:ℝ) ≤ r := by exact_mod_cast hr
    have hcost : ∀ᶠ n in atTop, sqL2 (templateRoots U n) (balancedRoots r n) < 9 := by
      apply (template_sqL2_limit hr' U).eventually_lt tendsto_const_nhds
      rw [hval]
      exact (second_lt_two hR).trans (by norm_num)
    filter_upwards [hE,eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ),
      templateRoots_eventually_spectrum U,hcost] with n hE hn hnpos hU hc _ G hG hG0 hGH xs ys zs hx hy hz
    have heY := ordered_roots_unique hy.2.1 (balanced_spectrum hr0 hnpos).2.1
      (hy.2.2.trans (balanced_spectrum hr0 hnpos).2.2.symm)
    have heZ := ordered_roots_unique hz.2.1 hU.2.1 (hz.2.2.trans hU.2.2.symm)
    subst ys
    subst zs
    have identify (hle : sqL2 xs (balancedRoots r n) ≤ sqL2 (templateRoots U n) (balancedRoots r n)) :
        Iso G (graph U n) := by
      obtain ⟨T,hT,hT',_,hi⟩ := hstab n hn G hG xs _ hx (balanced_spectrum hr0 hnpos) (by linarith)
      have hm : T ∈ S := ⟨hT,hT'⟩
      have hm' : T ∈ F.toList := by simpa [F,S] using hm
      obtain ⟨ht,hcases⟩ := hE T hm'
      rcases hcases with hb | hh | hI | hstrict
      · exact False.elim (hG0 (graphIso_trans hi hb))
      · obtain ⟨a,ha⟩ := hh
        exact False.elim (hGH ⟨a,graphIso_trans hi ha⟩)
      · obtain ⟨a,b,hab,ha⟩ := hI
        exact graphIso_trans hi (graphIso_trans ha (imbalanced_iso hab hij))
      · rw [iso_spectrum_unique hi hx ht] at hle
        exact False.elim (not_lt_of_ge hle hstrict)
    have sameCost (h : Iso G (graph U n)) : xs = templateRoots U n := iso_spectrum_unique h hx hU
    constructor
    · by_contra! h
      rw [sameCost (identify h.le)] at h
      exact (lt_irrefl _) h
    · exact ⟨fun h => identify h.ge, fun h => by rw [sameCost h]⟩
  exact Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hfixed i))

/-- No graph-label or isomorphism assumption is needed to exclude H below
its winning boundary: the deletion graph is explicitly relabeled. -/
theorem winning_region_from_phase (hphase : JointPhaseStatement) (hcmp : JointComparisonStatement)
    (hfacts : CandidateFactsStatement) : ∃ r₀ n₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ n₀,
      HWins r n ↔ r+4 ≤ 2*n := by
  obtain ⟨R,N,hp⟩ := hphase
  obtain ⟨R',N',hc⟩ := hcmp
  obtain ⟨R'',N'',hf⟩ := hfacts
  refine ⟨max 3 (max R (max R' R'')),max 2 (max N (max N' N'')),?_⟩
  intro r hr n hn
  simp only [max_le_iff] at hr hn
  have hR : 3 ≤ r := by omega
  have hN : 2 ≤ n := by omega
  have hphase' := hp r (by omega) n (by omega)
  have hcmp' := hc r (by omega) n (by omega)
  have hfacts' := hf r (by omega) n (by omega)
  constructor
  · rintro ⟨i,hi⟩
    by_contra! hregion
    let p : Fin r × Fin n := (⟨0,by omega⟩,⟨0,by omega⟩)
    let q : Fin r × Fin n := (⟨1,by omega⟩,⟨0,by omega⟩)
    have hpq : p.1 ≠ q.1 := by
      intro h
      have hh := congrArg Fin.val h
      change (0:ℕ) = 1 at hh
      omega
    obtain ⟨zs,hz,hmin⟩ := hi.2.2
    obtain ⟨ys,hy⟩ := spectrum_exists_finite (balanced r n) (balanced_simple r n)
    obtain ⟨es,he⟩ := spectrum_exists_finite (edgeMinus r n p q) (edgeMinus_simple hpq)
    obtain ⟨G,hG⟩ := iso_from_fin_of_card (n := r*n) (edgeMinus r n p q) (by simp [Fintype.card_prod])
    have hnot : ¬ Iso G (balanced r n) := fun h => hfacts'.2.1 p q hpq (graphIso_trans (graphIso_symm hG) h)
    have hle := (hmin G (iso_simple hG (edgeMinus_simple hpq)) hnot es ys (isSpectrum_of_iso hG he) hy).1
    have hlt := ((hcmp' ys hy i zs hz).2.2.2 p q hpq es he).2.2 (by omega)
    exact (not_lt_of_ge hle) hlt
  · intro h
    exact ⟨⟨0,by omega⟩,hphase'.1 h _⟩

end UnifiedSpectralRigidityLean.V05
