import MultipartiteRigidityLean.GroupedSpectrum
import MultipartiteRigidityLean.Cospectrality

namespace MultipartiteRigidityLean
open Matrix Polynomial Filter Topology
open scoped Matrix BigOperators

def bipartiteSide {a b : ℕ} : Fin a ⊕ Fin b → Fin 2
  | .inl _ => 0
  | .inr _ => 1

def bipartite (a b : ℕ) : Adj (Fin a ⊕ Fin b) :=
  fun u v => decide (bipartiteSide u ≠ bipartiteSide v)

theorem bipartite_simple (a b : ℕ) : IsSimple (bipartite a b) := by
  constructor
  · intro i j; simp [bipartite,ne_comm]
  · intro i; simp [bipartite]

noncomputable def bipartiteWeight {a b : ℕ} : Fin a ⊕ Fin b → ℝ
  | .inl _ => (Real.sqrt (a:ℝ))⁻¹
  | .inr _ => (Real.sqrt (b:ℝ))⁻¹

noncomputable def bipartiteSpeed (a b : ℕ) : ℝ := Real.sqrt (a:ℝ)*Real.sqrt (b:ℝ)

theorem bipartiteWeight_normal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : Fin 2) :
    (∑ i : Fin a ⊕ Fin b, if bipartiteSide i=j then (bipartiteWeight i)^2 else 0) = 1 := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  fin_cases j <;>
    simp [Fintype.sum_sum_type,bipartiteSide,bipartiteWeight,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),nsmul_eq_mul,ha',hb']

theorem bipartite_charpoly {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (matrix (bipartite a b)).charpoly =
      X^(a+b-2) * ((X-C (bipartiteSpeed a b))*(X-C (-bipartiteSpeed a b))) := by
  let w := bipartiteWeight (a:=a) (b:=b)
  let g := bipartiteSide (a:=a) (b:=b)
  let s := bipartiteSpeed a b
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0,s;s,0]
  have hsa : Real.sqrt (a:ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast ha)
  have hsb : Real.sqrt (b:ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hb)
  have he : matrix (bipartite a b) = Matrix.of (fun i j => w i*M (g i) (g j)*w j) := by
    ext i j
    cases i <;> cases j <;>
      simp [w,g,s,M,matrix,bipartite,bipartiteSide,bipartiteWeight,bipartiteSpeed] <;>
      field_simp
  have hk : Fintype.card (Fin 2) ≤ Fintype.card (Fin a ⊕ Fin b) := by
    simp [Fintype.card_sum]
    omega
  rw [he,groupedSpectrum_charpoly g w M (bipartiteWeight_normal ha hb) hk]
  simp only [Fintype.card_sum,Fintype.card_fin]
  congr 1
  rw [Matrix.charpoly,Matrix.det_fin_two]
  simp [Matrix.charmatrix_apply,Matrix.one_apply,M,s]
  ring

noncomputable def bipartiteRoots (a b : ℕ) : List ℝ :=
  bipartiteSpeed a b :: (List.replicate (a+b-2) 0 ++ [-bipartiteSpeed a b])

theorem bipartite_spectrum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsSpectrum (bipartite a b) (bipartiteRoots a b) := by
  have hs : 0 ≤ bipartiteSpeed a b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_,?_,?_⟩
  · simp [bipartiteRoots,Fintype.card_sum]
    omega
  · simp [bipartiteRoots,List.pairwise_cons,List.pairwise_append,List.mem_replicate,hs,
      (neg_nonpos.mpr hs), (show -bipartiteSpeed a b ≤ bipartiteSpeed a b by linarith)]
    intro x hx
    rcases hx with ⟨_,rfl⟩ | rfl <;> linarith only [hs]
  · rw [bipartite_charpoly ha hb]
    rw [show bipartiteRoots a b = [bipartiteSpeed a b] ++
      (List.replicate (a+b-2) 0 ++ [-bipartiteSpeed a b]) by rfl,
      rootProduct_append,rootProduct_append,rootProduct_replicate_zero]
    simp [rootProduct]
    ring

theorem bipartite_cost {a b n : ℕ} (h : a+b=2*n) (f : ℝ → ℝ) (hf : f 0 = 0) :
    spectralCost f (bipartiteRoots a b) (balancedRoots 2 n) =
      f (bipartiteSpeed a b - (n:ℝ)) + f ((n:ℝ)-bipartiteSpeed a b) := by
  have he := cost_three_blocks f (bipartiteSpeed a b) (n:ℝ) (-(n:ℝ))
    (List.replicate (2*n-2) (0:ℝ)) [-bipartiteSpeed a b]
  simp only [List.length_replicate,List.length_singleton,List.map_replicate,hf,List.sum_replicate,
    smul_zero, add_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at he
  have hr : balancedRoots 2 n =
      (n:ℝ) :: (List.replicate (2*n-2) 0 ++ List.replicate 1 (-(n:ℝ))) := by
    norm_num [balancedRoots]
  rw [hr]
  unfold bipartiteRoots
  rw [h,he]
  congr 1
  ring

theorem bipartiteSpeed_gap {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n:ℝ) - bipartiteSpeed (n-k) (n+k) =
      (((k:ℝ)^2)/(n:ℝ)) / (1 + Real.sqrt (1-(((k:ℝ)^2)/(n:ℝ))/(n:ℝ))) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkR : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  let x := bipartiteSpeed (n-k) (n+k)
  have hx0 : 0 ≤ x := by unfold x bipartiteSpeed; positivity
  have hxx : x^2 = (n:ℝ)^2-(k:ℝ)^2 := by
    unfold x bipartiteSpeed
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_sub hk,Nat.cast_add]
    ring
  have hq : ((x/(n:ℝ))^2) = 1-(((k:ℝ)^2)/(n:ℝ))/(n:ℝ) := by
    rw [div_pow,hxx]
    field_simp <;> ring
  have hroot : Real.sqrt (1-(((k:ℝ)^2)/(n:ℝ))/(n:ℝ)) = x/(n:ℝ) := by
    rw [← hq,Real.sqrt_sq (div_nonneg hx0 hnR.le)]
  have hden : (n:ℝ)+x ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hnR hx0)
  have hden' : 1+x/(n:ℝ) ≠ 0 := by positivity
  change (n:ℝ)-x = _
  rw [hroot]
  field_simp
  nlinarith only [hxx]

theorem bipartite_gap_of_square_ratio (k : ℕ → ℕ) (c : ℝ)
    (hk : ∀ᶠ n in atTop, k n ≤ n)
    (h : Tendsto (fun n : ℕ => (k n : ℝ)^2/(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)-bipartiteSpeed (n-k n) (n+k n)) atTop (𝓝 (c/2)) := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd := h.mul hi
  have hratio : Tendsto (fun n : ℕ => ((k n : ℝ)^2/(n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hd
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub hratio
  have hs' : Tendsto (fun n : ℕ => 1+Real.sqrt (1-((k n : ℝ)^2/(n:ℝ))/(n:ℝ))) atTop (𝓝 2) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).add (Real.continuous_sqrt.continuousAt.tendsto.comp hs)
    norm_num at hh ⊢
    exact hh
  apply (h.div hs' (by norm_num)).congr'
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n hkn hnn
  exact (bipartiteSpeed_gap hnn hkn).symm

theorem nat_sqrt_square_ratio :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ)^2/(n:ℝ)) atTop (𝓝 1) := by
  have hi := templateParam_tendsto.mono_right nhdsWithin_le_nhds
  have hlow : Tendsto (fun n : ℕ => (1:ℝ)-2*templateParam n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hsq : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have hk : (n.sqrt:ℝ) ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le hsq
    have hna : (n:ℝ) ≤ (n.sqrt:ℝ)*(n.sqrt:ℝ)+(n.sqrt:ℝ)+(n.sqrt:ℝ) :=
      by exact_mod_cast Nat.sqrt_le_add n
    have hdiff : ((n:ℝ)-(n.sqrt:ℝ)^2)/(n:ℝ) ≤ (2:ℝ)*Real.sqrt (n:ℝ)/(n:ℝ) := by
      apply div_le_div_of_nonneg_right _ hnR.le
      nlinarith only [hna,hk]
    rw [mul_div_assoc,Real.sqrt_div_self,sub_div,div_self hnR.ne'] at hdiff
    exact (sub_le_comm).mp hdiff
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    simpa only [one_mul] using (show (n.sqrt:ℝ)^2 ≤ n by exact_mod_cast Nat.sqrt_le' n)

theorem bipartite_sqrt_gap_limit :
    Tendsto (fun n : ℕ => (n:ℝ)-bipartiteSpeed (n-n.sqrt) (n+n.sqrt)) atTop (𝓝 (1/2)) :=
  bipartite_gap_of_square_ratio Nat.sqrt 1 (.of_forall Nat.sqrt_le_self) nat_sqrt_square_ratio

theorem bipartite_unit_gap_limit :
    Tendsto (fun n : ℕ => (n:ℝ)-bipartiteSpeed (n-1) (n+1)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using bipartite_gap_of_square_ratio (fun _ => 1) 0
    (eventually_ge_atTop (1:ℕ)) (by simpa [one_div] using hi)

theorem template_independent_bound {r n m C : ℕ} (T : Template r) (hr : 0 < r)
    (he : T.exc ≤ C) (hoff : ∀ i, (T.offset i).natAbs ≤ C)
    (f : Fin m → Vertices T n) (hfi : Function.Injective f)
    (hfree : ∀ a b, graph T n (f a) (f b) = false) : m ≤ n+2*C := by
  classical
  have hsize (i : Fin r) : partSize T n i ≤ n+C := by
    have h₁ := hoff i
    have h₂ : T.offset i ≤ (T.offset i).natAbs := Int.le_natAbs
    unfold partSize
    omega
  obtain ⟨i,hi⟩ : ∃ i : Fin r, ∀ a p, f a = Sum.inl p → p.1=i := by
    by_cases h : ∃ a p, f a = Sum.inl p
    · obtain ⟨a,p,hp⟩ := h
      refine ⟨p.1,fun b q hq => ?_⟩
      have heq := hfree b a
      rw [hq,hp] at heq
      simpa [graph] using heq
    · push_neg at h
      exact ⟨⟨0,hr⟩,fun a p hp => False.elim (h a p hp)⟩
  let G (v : Vertices T n) (hv : ∀ p, v = Sum.inl p → p.1=i) :
      Fin (partSize T n i) ⊕ Fin T.exc :=
    match v with
    | .inl p => .inl (finCongr (congrArg (partSize T n) (hv p rfl)) p.2)
    | .inr p => .inr p
  let g (a : Fin m) : Fin (partSize T n i) ⊕ Fin T.exc := G (f a) (hi a)
  have hgg (a : Fin m) (v : Vertices T n) (h : f a = v) :
      g a = G v (fun p hp => hi a p (h.trans hp)) := by subst v; rfl
  have hg : Function.Injective g := by
    intro a b hab
    apply hfi
    cases ha : f a with
    | inl p =>
      cases hb : f b with
      | inl q =>
        have hp := hi a p ha
        have hq := hi b q hb
        rcases p with ⟨j,p⟩
        rcases q with ⟨k,q⟩
        simp only at hp hq
        subst j; subst k
        rw [hgg a _ ha,hgg b _ hb] at hab
        simpa [G] using hab
      | inr q =>
        rw [hgg a _ ha,hgg b _ hb] at hab
        simp [G] at hab
    | inr p =>
      cases hb : f b with
      | inl q =>
        rw [hgg a _ ha,hgg b _ hb] at hab
        simp [G] at hab
      | inr q =>
        rw [hgg a _ ha,hgg b _ hb] at hab
        simpa [G] using hab
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin,Fintype.card_sum] at hcard
  have hh := hsize i
  omega

theorem bipartite_large_side_obstruction {n k C : ℕ} (h : 2*C < k) :
    ¬ ∃ T : Template 2, T.exc ≤ C ∧ (∀ i, (T.offset i).natAbs ≤ C) ∧
      Iso (bipartite (n-k) (n+k)) (graph T n) := by
  rintro ⟨T,hT,ho,e,hE⟩
  let f : Fin (n+k) → Vertices T n := fun i => e (.inr i)
  have hf : Function.Injective f := by
    intro a b hab
    exact Sum.inr.inj (e.injective hab)
  have hfree (a b : Fin (n+k)) : graph T n (f a) (f b) = false := by
    rw [← hE (.inr a) (.inr b)]
    simp [bipartite,bipartiteSide]
  have hle := template_independent_bound T (by decide : 0 < 2) hT ho f hf hfree
  omega

theorem bipartite_sqrt_eventually_no_bounded_template (C : ℕ) :
    ∀ᶠ n in atTop, ¬ ∃ T : Template 2, T.exc ≤ C ∧ (∀ i, (T.offset i).natAbs ≤ C) ∧
      Iso (bipartite (n-n.sqrt) (n+n.sqrt)) (graph T n) := by
  filter_upwards [eventually_ge_atTop ((2*C+1)^2)] with n hn
  have hh := Nat.le_sqrt'.2 hn
  exact bipartite_large_side_obstruction (by omega)

theorem bipartite_sqrt_cost_limit :
    Tendsto (fun n : ℕ => sqL2 (bipartiteRoots (n-n.sqrt) (n+n.sqrt)) (balancedRoots 2 n))
      atTop (𝓝 (1/2)) := by
  have h := bipartite_sqrt_gap_limit.pow 2
  have hh := h.add h
  norm_num at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have hcount : (n-n.sqrt)+(n+n.sqrt)=2*n := by have := Nat.sqrt_le_self n; omega
  have he := bipartite_cost hcount (fun x => x^2) (by norm_num)
  change _ = spectralCost (fun x => x^2) _ _
  rw [he]
  ring

theorem bipartite_unit_attains_bounds :
    ∀ᶠ n in atTop,
      l1 (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n) ∈ attainableDistances l1 2 n ∧
      sqL2 (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n) ∈ attainableDistances sqL2 2 n := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hs := bipartite_spectrum (a := n-1) (b := n+1) (by omega) (by omega)
  have ht := balanced_spectrum (show 0 < 2 by decide) (show 0 < n by omega)
  have hc : Fintype.card (Fin (n-1) ⊕ Fin (n+1)) = 2*n := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨G,hG⟩ := iso_from_fin_of_card (bipartite (n-1) (n+1)) hc
  have hg := iso_simple hG (bipartite_simple (n-1) (n+1))
  have hg0 : ¬ Iso G (balanced 2 n) := by
    intro h
    have hi := graphIso_trans (graphIso_symm hG) (graphIso_trans h (graphIso_symm plain_graph_iso))
    exact bipartite_large_side_obstruction (n:=n) (k:=1) (C:=0) (by decide)
      ⟨plainTemplate 2,by simp [plainTemplate],by simp [plainTemplate],hi⟩
  have hGS := isSpectrum_of_iso hG hs
  exact ⟨⟨G,hg,hg0,_,_,hGS,ht,rfl⟩,⟨G,hg,hg0,_,_,hGS,ht,rfl⟩⟩

theorem bipartite_unit_cost_limits :
    Tendsto (fun n : ℕ => l1 (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => sqL2 (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n)) atTop (𝓝 0) := by
  have h := bipartite_unit_gap_limit
  have hl := h.abs.add h.abs
  have hq := (h.pow 2).add (h.pow 2)
  simp only [abs_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at hl hq
  constructor
  · apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hcount : (n-1)+(n+1)=2*n := by omega
    change _ = spectralCost (fun x => |x|) _ _
    rw [bipartite_cost hcount _ abs_zero,abs_sub_comm (bipartiteSpeed _ _) (n:ℝ)]
  · apply hq.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hcount : (n-1)+(n+1)=2*n := by omega
    change _ = spectralCost (fun x => x^2) _ _
    rw [bipartite_cost hcount _ (by norm_num)]
    ring

theorem two_part_cospectrality_limits :
    Tendsto (cospectrality l1 2) atTop (𝓝 0) ∧ Tendsto (cospectrality sqL2 2) atTop (𝓝 0) := by
  have hmain (f : List ℝ → List ℝ → ℝ) (hf : ∀ xs ys, 0 ≤ f xs ys)
      (hmem : ∀ᶠ n in atTop, f (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n) ∈
        attainableDistances f 2 n)
      (hlim : Tendsto (fun n : ℕ => f (bipartiteRoots (n-1) (n+1)) (balancedRoots 2 n)) atTop (𝓝 0)) :
      Tendsto (cospectrality f 2) atTop (𝓝 0) := by
    have hh (n : ℕ) (x : ℝ) (hx : x ∈ attainableDistances f 2 n) : 0 ≤ x := by
      obtain ⟨G,_,_,xs,ys,_,_,rfl⟩ := hx
      exact hf xs ys
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [hmem] with n hn
      exact le_csInf ⟨_,hn⟩ (hh n)
    · filter_upwards [hmem] with n hn
      exact csInf_le ⟨0,hh n⟩ hn
  refine ⟨hmain l1 l1_nonneg (bipartite_unit_attains_bounds.mono fun _ h => h.1)
    bipartite_unit_cost_limits.1,?_⟩
  apply hmain sqL2 _ (bipartite_unit_attains_bounds.mono fun _ h => h.2)
    bipartite_unit_cost_limits.2
  intro xs ys
  induction xs generalizing ys with
  | nil => simp [sqL2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sqL2]
    | cons y ys => exact add_nonneg (sq_nonneg (x-y)) (ih ys)

theorem bipartite_sqrt_euclidean_limit :
    Tendsto (fun n : ℕ =>
      Real.sqrt (sqL2 (bipartiteRoots (n-n.sqrt) (n+n.sqrt)) (balancedRoots 2 n)))
      atTop (𝓝 ((Real.sqrt 2)⁻¹)) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto).comp bipartite_sqrt_cost_limit
  simpa only [one_div,Real.sqrt_inv] using h

theorem bipartite_sqrt_family_spectrum :
    ∀ᶠ n in atTop,
      IsSpectrum (bipartite (n-n.sqrt) (n+n.sqrt)) (bipartiteRoots (n-n.sqrt) (n+n.sqrt)) := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hs := Nat.sqrt_lt_self hn
  exact bipartite_spectrum (by omega) (by omega)

end MultipartiteRigidityLean
