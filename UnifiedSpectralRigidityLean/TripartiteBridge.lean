import MultipartiteRigidityLean.Model
import Conjecture20.Main

namespace UnifiedSpectralRigidityLean
open MultipartiteRigidityLean

private theorem groupOf_three (a n : ℕ) (extra : List ℕ) (j : Fin 3) (t : ℕ)
    (ht : t < if j = 0 then a else n) :
    Conjecture20.groupOf (a::n::n::extra)
      ((if j = 0 then 0 else if j = 1 then a else a+n) + t) = j.val := by
  fin_cases j <;>
    norm_num [Fin.ext_iff] at ht ⊢
  all_goals
    simp only [Conjecture20.groupOf]
    split_ifs <;> omega

private theorem tri_test (i j : Fin 3) :
    decide ((min i.val j.val, max i.val j.val) ∈ Conjecture20.triEdges) =
      decide (i ≠ j) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem paw_test (i j : Fin 3) :
    decide ((min i.val j.val, max i.val j.val) ∈ Conjecture20.pawEdges) =
      decide (i ≠ j) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem paw_test_exc (i : Fin 3) :
    decide ((i.val, 3) ∈ Conjecture20.pawEdges) = decide (i = 0) := by
  fin_cases i <;> rfl

theorem balanced_models_iso (n : ℕ) :
    Iso (balanced 3 n) (Conjecture20.balanced n) := by
  let f : Fin 3 × Fin n → Fin (3*n) := fun x =>
    ⟨(if x.1 = 0 then 0 else if x.1 = 1 then n else n+n)+x.2.val, by
      have ht := x.2.isLt
      split_ifs <;> omega⟩
  have hf (x : Fin 3 × Fin n) :
      Conjecture20.groupOf [n,n,n] (f x).val = x.1.val :=
    groupOf_three n n [] x.1 x.2.val (by simpa using x.2.isLt)
  have hi : Function.Injective f := by
    intro x y h
    have hp : x.1 = y.1 := Fin.ext (by rw [← hf x, h, hf y])
    have hval := congrArg Fin.val h
    change (if x.1 = 0 then 0 else if x.1 = 1 then n else n+n)+x.2.val =
      (if y.1 = 0 then 0 else if y.1 = 1 then n else n+n)+y.2.val at hval
    rw [hp] at hval
    exact Prod.ext hp (Fin.ext (Nat.add_left_cancel hval))
  have hs : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simp⟩ |>.2
  refine ⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩
  intro x y
  change decide (x.1 ≠ y.1) =
    decide ((min (Conjecture20.groupOf [n,n,n] (f x).val)
      (Conjecture20.groupOf [n,n,n] (f y).val), max
      (Conjecture20.groupOf [n,n,n] (f x).val)
      (Conjecture20.groupOf [n,n,n] (f y).val)) ∈ Conjecture20.triEdges)
  rw [hf, hf, tri_test]

theorem spare_models_iso (n : ℕ) (hn : 1 ≤ n) :
    Iso (graph (spare 3 (0 : Fin 3)) n) (Conjecture20.H n) := by
  let T := spare 3 (0 : Fin 3)
  have hpart (j : Fin 3) : partSize T n j = if j = 0 then n-1 else n := by
    unfold partSize T spare
    by_cases h : j = 0 <;> simp [h] <;> omega
  let base : Fin 3 → ℕ := fun j => if j = 0 then 0 else if j = 1 then n-1 else n-1+n
  let f : Vertices T n → Fin (3*n) := fun x =>
    match x with
    | .inl x => ⟨base x.1 + x.2.val, by
        have ht := Nat.lt_of_lt_of_le x.2.isLt (le_of_eq (hpart x.1))
        unfold base
        split_ifs at * <;> omega⟩
    | .inr _ => ⟨n-1+n+n, by omega⟩
  let tag : Vertices T n → ℕ := fun x => match x with | .inl u => u.1.val | .inr _ => 3
  have hg (x : Vertices T n) :
      Conjecture20.groupOf [n-1,n,n,1] (f x).val = tag x := by
    cases x with
    | inl u =>
      apply groupOf_three (n-1) n [1] u.1 u.2.val
      rw [← hpart]; exact u.2.isLt
    | inr u =>
      change Conjecture20.groupOf [n-1,n,n,1] (n-1+n+n) = 3
      simp only [Conjecture20.groupOf]
      split_ifs <;> omega
  have hi : Function.Injective f := by
    intro x y h
    have ht : tag x = tag y := by rw [← hg x, h, hg y]
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hp : x.1 = y.1 := Fin.ext ht
        obtain ⟨i,u⟩ := x
        obtain ⟨j,v⟩ := y
        change i = j at hp
        subst j
        have hh := congrArg Fin.val h
        change base i + u.val = base i + v.val at hh
        have hv : u = v := Fin.ext (Nat.add_left_cancel hh)
        subst v
        rfl
      | inr y =>
        change x.1.val = 3 at ht
        omega
    | inr x =>
      cases y with
      | inl y =>
        change 3 = y.1.val at ht
        omega
      | inr y =>
        change Fin 1 at x y
        exact congrArg Sum.inr (Subsingleton.elim x y)
  have hc : Fintype.card (Vertices T n) = Fintype.card (Fin (3*n)) := by
    rw [Fintype.card_fin]
    apply card_vertices
    intro j
    change 0 ≤ (n : ℤ) + (if j = 0 then -1 else 0)
    split_ifs <;> omega
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩).2
  refine ⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩
  intro x y
  change graph T n x y =
    decide ((min (Conjecture20.groupOf [n-1,n,n,1] (f x).val)
      (Conjecture20.groupOf [n-1,n,n,1] (f y).val), max
      (Conjecture20.groupOf [n-1,n,n,1] (f x).val)
      (Conjecture20.groupOf [n-1,n,n,1] (f y).val)) ∈ Conjecture20.pawEdges)
  rw [hg, hg]
  cases x with
  | inl x =>
    cases y with
    | inl y => exact (paw_test x.1 y.1).symm
    | inr y =>
      change decide (x.1 = 0) =
        decide ((min x.1.val 3, max x.1.val 3) ∈ Conjecture20.pawEdges)
      have hh : x.1.val ≤ 3 := Nat.le_of_lt x.1.isLt
      rw [min_eq_left hh, max_eq_right hh, paw_test_exc]
  | inr x =>
    cases y with
    | inl y =>
      change decide (y.1 = 0) =
        decide ((min 3 y.1.val, max 3 y.1.val) ∈ Conjecture20.pawEdges)
      have hh : y.1.val ≤ 3 := Nat.le_of_lt y.1.isLt
      rw [min_eq_right hh, max_eq_left hh, paw_test_exc]
    | inr y => rfl

private theorem transfer_spectrum {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : Adj V} {H : Adj W}
    (his : Iso G H) {xs : List ℝ} (hx : IsSpectrum G xs) : IsSpectrum H xs := by
  obtain ⟨e, he⟩ := his
  have hm : Matrix.reindex e e (matrix G) = matrix H := by
    ext i j
    change (if G (e.symm i) (e.symm j) then (1 : ℝ) else 0) = (if H i j then 1 else 0)
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨hx.1.trans (Fintype.card_congr e), hx.2.1,
    hx.2.2.trans ((Matrix.charpoly_reindex e (matrix G)).symm.trans (congrArg Matrix.charpoly hm))⟩

private theorem spectrum_to_tripartite {N : ℕ} {G : Adj (Fin N)} {xs : List ℝ}
    (h : IsSpectrum G xs) : Conjecture20.IsSpectrum G xs :=
  ⟨by simpa using h.1, h.2.1, h.2.2⟩

private theorem cost_symm (f : ℝ → ℝ → ℝ) (h : ∀ a b, f a b = f b a)
    (xs ys : List ℝ) : List.zipWith f xs ys = List.zipWith f ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.zipWith_cons_cons, h x y, ih ys]

/-- The exact tripartite result in the same graph and distance model as the
general eventual theorem. The candidate uses its first part. -/
theorem tripartite_exact (n : ℕ) (hn : 3 ≤ n) (G : Adj (Fin (3*n)))
    (hG : IsSimple G) (hnot : ¬ Iso G (balanced 3 n))
    (xs ys zs : List ℝ) (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced 3 n) ys)
    (hz : IsSpectrum (graph (spare 3 (0 : Fin 3)) n) zs) :
    (l1 zs ys ≤ l1 xs ys ∧ (l1 zs ys = l1 xs ys ↔ Iso G (graph (spare 3 (0 : Fin 3)) n))) ∧
    (sqL2 zs ys ≤ sqL2 xs ys ∧ (sqL2 zs ys = sqL2 xs ys ↔ Iso G (graph (spare 3 (0 : Fin 3)) n))) := by
  have hk := balanced_models_iso n
  have hH := spare_models_iso n (by omega)
  have hK' : ¬ Conjecture20.Iso G (Conjecture20.balanced n) := by
    intro h
    obtain ⟨e,he⟩ := h
    obtain ⟨d,hd⟩ := hk
    exact hnot ⟨e.trans d.symm, fun i j => by
      apply (he i j).trans
      simpa only [Equiv.apply_symm_apply] using (hd (d.symm (e i)) (d.symm (e j))).symm⟩
  have hIso : Conjecture20.Iso G (Conjecture20.H n) ↔ Iso G (graph (spare 3 (0 : Fin 3)) n) := by
    obtain ⟨d,hd⟩ := hH
    constructor
    · rintro ⟨e,he⟩
      exact ⟨e.trans d.symm, fun i j => by
        apply (he i j).trans
        simpa only [Equiv.apply_symm_apply] using (hd (d.symm (e i)) (d.symm (e j))).symm⟩
    · rintro ⟨e,he⟩
      exact ⟨e.trans d, fun i j => (he i j).trans (hd (e i) (e j))⟩
  have hys := spectrum_to_tripartite (transfer_spectrum hk hy)
  have hzs := spectrum_to_tripartite (transfer_spectrum hH hz)
  have hy' : ys = Conjecture20.targetSpectrum n :=
    Conjecture20.spectrum_unique hys (Conjecture20.balanced_spectrum n hn)
  have h1 (as bs : List ℝ) : Conjecture20.distance .l1 as bs = l1 bs as := by
    unfold Conjecture20.distance l1
    rw [cost_symm _ (fun a b => by rw [abs_sub_comm]) as bs]
  have h2 (as bs : List ℝ) : Conjecture20.distance .sqL2 as bs = sqL2 bs as := by
    unfold Conjecture20.distance sqL2
    rw [cost_symm _ (fun a b => by ring) as bs]
  have w1 := Conjecture20.conjecture20 n hn .l1 G hG xs zs (spectrum_to_tripartite hx) hzs hK'
  have w2 := Conjecture20.conjecture20 n hn .sqL2 G hG xs zs (spectrum_to_tripartite hx) hzs hK'
  unfold Conjecture20.dist at w1 w2
  rw [← hy', h1, h1, hIso] at w1
  rw [← hy', h2, h2, hIso] at w2
  exact ⟨w1, w2⟩

end UnifiedSpectralRigidityLean
