import MultipartiteRigidityLean.Nearest

namespace MultipartiteRigidityLean
open Filter Topology

def attainableDistances (cost : List ℝ → List ℝ → ℝ) (r n : ℕ) : Set ℝ :=
  {d | ∃ G : Adj (Fin (r*n)), IsSimple G ∧ ¬ Iso G (balanced r n) ∧
    ∃ xs ys : List ℝ, IsSpectrum G xs ∧ IsSpectrum (balanced r n) ys ∧ d = cost xs ys}

noncomputable def cospectrality (cost : List ℝ → List ℝ → ℝ) (r n : ℕ) : ℝ :=
  sInf (attainableDistances cost r n)

theorem iso_simple {A B : Type} {G : Adj A} {H : Adj B} (h : Iso G H)
    (hH : IsSimple H) : IsSimple G := by
  obtain ⟨e,he⟩ := h
  exact ⟨fun a b => by rw [he,he,hH.1],fun a => by rw [he,hH.2]⟩

theorem iso_from_fin_of_card {V : Type} [Fintype V] (G : Adj V) {n : ℕ}
    (h : Fintype.card V = n) : ∃ H : Adj (Fin n), Iso H G := by
  let e := (Fintype.equivFin V).trans (finCongr h)
  exact ⟨fun a b => G (e.symm a) (e.symm b),e.symm,fun _ _ => rfl⟩

theorem isSpectrum_of_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : Adj V} {B : Adj W} (h : Iso A B) {xs : List ℝ}
    (hx : IsSpectrum B xs) : IsSpectrum A xs := by
  have hc : Fintype.card V = Fintype.card W := by obtain ⟨e,_⟩ := h; exact Fintype.card_congr e
  exact ⟨hx.1.trans hc.symm,hx.2.1,hx.2.2.trans (iso_charpoly h).symm⟩

theorem spare_attains_minima {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    ∀ᶠ n in atTop,
      IsLeast (attainableDistances l1 r n)
        (l1 (templateRoots (spare r i) n) (balancedRoots r n)) ∧
      IsLeast (attainableDistances sqL2 r n)
        (sqL2 (templateRoots (spare r i) n) (balancedRoots r n)) := by
  have hr0 : 0 < r := by omega
  let T := spare r i
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  filter_upwards [eventual_nearest_fixed_part hr i,templateRoots_eventually_spectrum T,
    eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ)] with n hnear hs hn hnpos
  have hnon (a : Fin r) : 0 ≤ (n:ℤ)+T.offset a := by
    have h := hn₀ n hn a
    unfold partSize at h
    omega
  obtain ⟨H,hiso⟩ := iso_from_fin_of_card (graph T n) (card_vertices T hnon)
  have hH := iso_simple hiso (graph_simple T)
  have hH0 : ¬ Iso H (balanced r n) := by
    intro hi
    exact spare_not_balanced hr hnpos i (graphIso_trans (graphIso_symm hiso) hi)
  have hx := isSpectrum_of_iso hiso hs
  have hy := balanced_spectrum hr0 hnpos
  constructor
  · refine ⟨⟨H,hH,hH0,_,_,hx,hy,rfl⟩,?_⟩
    rintro d ⟨G,hG,hG0,xs,ys,hGspec,hY,rfl⟩
    have hEq : ys = balancedRoots r n :=
      iso_spectrum_unique ⟨Equiv.refl _, fun _ _ => rfl⟩ hY hy
    simpa only [hEq,T] using (hnear G hG hG0 xs ys _ hGspec hY hs).1.1
  · refine ⟨⟨H,hH,hH0,_,_,hx,hy,rfl⟩,?_⟩
    rintro d ⟨G,hG,hG0,xs,ys,hGspec,hY,rfl⟩
    have hEq : ys = balancedRoots r n :=
      iso_spectrum_unique ⟨Equiv.refl _, fun _ _ => rfl⟩ hY hy
    simpa only [hEq,T] using (hnear G hG hG0 xs ys _ hGspec hY hs).2.1

theorem cospectrality_limits {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (cospectrality l1 r) atTop (𝓝 (2*gap (r:ℝ))) ∧
      Tendsto (cospectrality sqL2 r) atTop (𝓝 (2*(gap (r:ℝ))^2)) := by
  let i : Fin r := ⟨0,by omega⟩
  have hr' : 2 ≤ r := by omega
  obtain ⟨hL1,hL2⟩ := spare_limit_values hr i
  constructor
  · rw [← hL1]
    apply (template_l1_limit hr' (spare r i)).congr'
    filter_upwards [spare_attains_minima hr i] with n hn
    exact (hn.1.csInf_eq).symm
  · rw [← hL2]
    apply (template_sqL2_limit hr' (spare r i)).congr'
    filter_upwards [spare_attains_minima hr i] with n hn
    exact (hn.2.csInf_eq).symm

theorem four_part_limits :
    Tendsto (cospectrality l1 4) atTop (𝓝 (4/3)) ∧
      Tendsto (cospectrality sqL2 4) atTop (𝓝 (8/9)) := by
  have h := cospectrality_limits (by decide : 3 ≤ (4:ℕ))
  have h1 : 2*gap (4:ℝ)=4/3 := by norm_num [gap]
  have h2 : 2*(gap (4:ℝ))^2=8/9 := by norm_num [gap]
  simpa only [Nat.cast_ofNat,h1,h2] using h

end MultipartiteRigidityLean
