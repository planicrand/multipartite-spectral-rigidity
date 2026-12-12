import MultipartiteRigidityLean.AbsorbTemplate
import MultipartiteRigidityLean.ReducedOptimizer

namespace MultipartiteRigidityLean
open Matrix Filter Topology
open scoped Matrix

theorem iso_charpoly {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : Adj V} {B : Adj W} (h : Iso A B) : (matrix A).charpoly = (matrix B).charpoly := by
  obtain ⟨e,he⟩ := h
  have hm : Matrix.reindex e e (matrix A) = matrix B := by
    ext i j
    change matrix A (e.symm i) (e.symm j) = _
    unfold matrix
    rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [← hm,Matrix.charpoly_reindex]

theorem iso_spectrum_unique {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {A : Adj V} {B : Adj W} (h : Iso A B) {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum B ys) : xs=ys := by
  apply ordered_roots_unique hx.2.1 hy.2.1
  rw [hx.2.2,hy.2.2,iso_charpoly h]

theorem graphIso_trans {V W X : Type} {A : Adj V} {B : Adj W} {C : Adj X}
    (h : Iso A B) (k : Iso B C) : Iso A C := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f,fun a b => (he a b).trans (hf _ _)⟩

theorem graphIso_symm {V W : Type} {A : Adj V} {B : Adj W} (h : Iso A B) : Iso B A := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,?_⟩
  intro a b
  simpa using (he (e.symm a) (e.symm b)).symm

theorem equalTemplateLimits_of_eventualIso {r : ℕ} (hr : 2 ≤ r) {T U : Template r}
    (h : ∀ᶠ n in atTop, Iso (graph T n) (graph U n)) :
    limitSqL2 T = limitSqL2 U ∧ limitL1 T = limitL1 U := by
  have he : ∀ᶠ n in atTop, templateRoots T n = templateRoots U n := by
    filter_upwards [h,templateRoots_eventually_spectrum T,templateRoots_eventually_spectrum U]
      with n hi hs ht
    exact iso_spectrum_unique hi hs ht
  constructor
  · have hl := (template_sqL2_limit hr T).congr' (he.mono (fun n hn =>
      congrArg (fun x => sqL2 x (balancedRoots r n)) hn))
    exact tendsto_nhds_unique hl (template_sqL2_limit hr U)
  · have hl := (template_l1_limit hr T).congr' (he.mono (fun n hn =>
      congrArg (fun x => l1 x (balancedRoots r n)) hn))
    exact tendsto_nhds_unique hl (template_l1_limit hr U)

theorem absorb_eventually_iso {r : ℕ} (T : Template r) (i : Fin r) (j : Fin T.exc)
    (hi : ∀ a, T.incidence a j = decide (a≠i))
    (hj : ∀ l, T.exceptional j l = T.incidence i l) :
    ∀ᶠ n in atTop, Iso (graph T n) (graph (absorb T i j) n) := by
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact absorb_iso T i j (hn₀ n hn) hi hj

theorem reduced_template_exists {r : ℕ} (hr : 3 ≤ r) (T : Template r)
    (hv : limitSqL2 T ≤ 2*(gap (r:ℝ))^2) :
    ∃ U : Template r, (∀ j, columnWeight U j ≠ (r:ℝ)-1) ∧
      (∀ᶠ n in atTop, Iso (graph T n) (graph U n)) ∧
      limitSqL2 T = limitSqL2 U ∧ limitL1 T = limitL1 U := by
  let goal (h : ℕ) := ∀ (S : Template r), S.exc = h →
    limitSqL2 S ≤ 2*(gap (r:ℝ))^2 →
    ∃ U : Template r, (∀ j, columnWeight U j ≠ (r:ℝ)-1) ∧
      (∀ᶠ n in atTop, Iso (graph S n) (graph U n)) ∧
      limitSqL2 S = limitSqL2 U ∧ limitL1 S = limitL1 U
  have hproof (h : ℕ) : goal h := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro S hS hs
      by_cases hred : ∀ j, columnWeight S j ≠ (r:ℝ)-1
      · exact ⟨S,hred,Eventually.of_forall (fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩),rfl,rfl⟩
      · push_neg at hred
        obtain ⟨j,hj⟩ := hred
        obtain ⟨i,hi,hij⟩ := ordinary_absorption_witness hr S hs j hj
        let U := absorb S i j
        have he := absorb_eventually_iso S i j hi hij
        have hle := equalTemplateLimits_of_eventualIso (by omega : 2 ≤ r) he
        have hdec : U.exc < h := by
          have hj' := j.isLt
          change S.exc-1 < h
          omega
        obtain ⟨W,hW,hiso,h2,h1⟩ := ih U.exc hdec U rfl (by rw [← hle.1]; exact hs)
        exact ⟨W,hW,(he.and hiso).mono (fun n hn => graphIso_trans hn.1 hn.2),
          hle.1.trans h2,hle.2.trans h1⟩
  exact hproof T.exc T rfl hv

end MultipartiteRigidityLean
