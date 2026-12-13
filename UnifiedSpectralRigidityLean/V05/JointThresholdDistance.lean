import UnifiedSpectralRigidityLean.V05.JointCoreThreshold
import MultipartiteRigidityLean.BalancedSpectrum
import MultipartiteRigidityLean.Interlacing

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
open scoped BigOperators

/-- Counting discrepancies costs at least c for every unmatched Boolean test.
No ordering assumption or distinctness assumption on the roots is used. -/
theorem filter_count_distance (p q : ℝ → Bool) (c : ℝ) (hc : 0 ≤ c)
    (xs ys : List ℝ) (hlen : xs.length = ys.length)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, p a = true → q b = false → c ≤ (a-b)^2) :
    c * ((xs.filter p).length : ℝ) ≤ c * ((ys.filter q).length : ℝ) + sqL2 xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sqL2]
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have ht := ih bs (by simpa using hlen) (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have hs := sq_nonneg (a-b)
      have he : sqL2 (a::as) (b::bs) = (a-b)^2 + sqL2 as bs := rfl
      rw [he]
      cases hp : p a <;> cases hq : q b
      all_goals simp [List.filter_cons,hp,hq]
      · linarith
      · nlinarith only [ht,hs,hc]
      · have hh := h a (by simp) b (by simp) hp hq
        nlinarith only [hh,ht]
      · nlinarith only [ht,hs]

theorem sqL2_swap (xs ys : List ℝ) : sqL2 xs ys = sqL2 ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      change (a-b)^2 + sqL2 as bs = (b-a)^2 + sqL2 bs as
      rw [ih bs]
      ring

theorem balanced_mem_three {r n : ℕ} {b : ℝ} (hb : b ∈ balancedRoots r n) :
    b = ((r:ℝ)-1)*n ∨ b=0 ∨ b=-(n:ℝ) := by
  simp only [balancedRoots,List.cons_append,List.nil_append,List.mem_cons,List.mem_append,
    List.mem_replicate] at hb
  rcases hb with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

theorem balanced_negative_tally {r n : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq : 0 ≤ q) :
    tally (-1) q (balancedRoots r n) = if q < (n:ℝ) then r-1 else 0 := by
  classical
  have htop : ¬ q < (-1:ℝ)*(((r:ℝ)-1)*n) := by
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith only [hq,mul_nonneg (sub_nonneg.mpr hrR) (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hzero : ¬ q < (-1:ℝ)*0 := by simpa using not_lt.mpr hq
  have hneg : (-1:ℝ)*(-(n:ℝ)) = n := by ring
  by_cases h : q < (n:ℝ) <;>
    simp only [tally,balancedRoots,List.cons_append,List.nil_append,List.filter_cons,
      List.filter_append,List.filter_replicate,decide_eq_true_eq,htop,hzero,hneg,h,
      if_false,if_true,List.length_nil,List.length_replicate]

/-- A gap of at least 1/2 costs at least 1/4 in the squared metric. -/
theorem half_gap_cost {x : ℝ} (h : (1/2:ℝ) ≤ x) : (1/4:ℝ) ≤ x^2 := by
  nlinarith only [mul_nonneg (show 0≤x-1/2 by linarith) (show 0≤x+1/2 by linarith)]

/-- All four strict negative threshold estimates needed for uniform core
recovery, expressed with a single integer budget. -/
theorem joint_distance_thresholds {r n K : ℕ} (hr : 1≤r) (hn : K+1<n)
    (hK : 1≤K) {D : ℝ} (hD : 0≤D) (hDK : D<(K:ℝ)) (h4 : 4*D^2≤K)
    (xs : List ℝ) (hlen : xs.length=(balancedRoots r n).length)
    (hd : sqL2 xs (balancedRoots r n)≤D^2) :
    tally (-1) ((n:ℝ)+1/2) xs≤K ∧
    r-1≤tally (-1) ((n:ℝ)-1/2) xs+K ∧
    tally (-1) (1/2) xs≤r-1+K ∧
    tally (-1) (K:ℝ) xs≤r-1 := by
  classical
  let ys := balancedRoots r n
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hrR : (1:ℝ)≤r := by exact_mod_cast hr
  have hKn : (K:ℝ)<n := by exact_mod_cast (show K<n by omega)
  have htop : 0≤((r:ℝ)-1)*n := mul_nonneg (sub_nonneg.mpr hrR) (Nat.cast_nonneg _)
  have hbase (b : ℝ) (hb : b∈ys) : -(n:ℝ)≤b := by
    rcases balanced_mem_three hb with h|h|h <;> rw [h] <;> linarith
  have hnonneg (b : ℝ) (hb : b∈ys) (h : b≠-(n:ℝ)) : 0≤b := by
    rcases balanced_mem_three hb with h'|h'|h'
    · exact h'.symm ▸ htop
    · exact h'.symm ▸ le_refl _
    · exact (h h').elim
  have hc1 := filter_count_distance (fun a => decide ((n:ℝ)+1/2 < (-1)*a))
    (fun b => decide ((n:ℝ)+1/2 < (-1)*b)) (1/4) (by norm_num) xs ys hlen (by
      intro a ha b hb hp hq
      have hh := of_decide_eq_true hp
      have hgap : (1/2:ℝ)≤b-a := by linarith [hbase b hb]
      have hcost := half_gap_cost hgap
      nlinarith only [hcost])
  change (1/4:ℝ)*(tally (-1) ((n:ℝ)+1/2) xs:ℝ) ≤
    (1/4:ℝ)*(tally (-1) ((n:ℝ)+1/2) ys:ℝ)+sqL2 xs ys at hc1
  have hzero : tally (-1) ((n:ℝ)+1/2) ys=0 := by
    rw [show ys=balancedRoots r n from rfl,balanced_negative_tally hr (by positivity)]
    simp [show ¬ (n:ℝ)+1/2<n by linarith]
  rw [hzero,Nat.cast_zero] at hc1
  have h1 : tally (-1) ((n:ℝ)+1/2) xs≤K := by
    exact_mod_cast (show (tally (-1) ((n:ℝ)+1/2) xs:ℝ)≤K by linarith only [hc1,hd,h4])
  have hc2 := filter_count_distance (fun b => decide ((n:ℝ)-1/2 < (-1)*b))
    (fun a => decide ((n:ℝ)-1/2 < (-1)*a)) (1/4) (by norm_num) ys xs hlen.symm (by
      intro b hb a ha hp hq
      have hp' := of_decide_eq_true hp
      have hq' := of_decide_eq_false hq
      have hb' : b=-(n:ℝ) := by
        refine Classical.byContradiction ?_
        intro h
        have hh := hnonneg b hb h
        linarith
      rw [hb']
      have hgap : (1/2:ℝ)≤a+n := by linarith
      have hcost := half_gap_cost hgap
      nlinarith only [hcost])
  change (1/4:ℝ)*(tally (-1) ((n:ℝ)-1/2) ys:ℝ) ≤
    (1/4:ℝ)*(tally (-1) ((n:ℝ)-1/2) xs:ℝ)+sqL2 ys xs at hc2
  have hneg2 : tally (-1) ((n:ℝ)-1/2) ys=r-1 := by
    rw [show ys=balancedRoots r n from rfl,balanced_negative_tally hr (by linarith)]
    simp [show (n:ℝ)-1/2<n by linarith]
  rw [hneg2,sqL2_swap ys xs] at hc2
  have h2 : r-1≤tally (-1) ((n:ℝ)-1/2) xs+K := by
    exact_mod_cast (show ((r-1:ℕ):ℝ)≤(tally (-1) ((n:ℝ)-1/2) xs:ℝ)+K by
      linarith only [hc2,hd,h4])
  have hc3 := filter_count_distance (fun a => decide ((1/2:ℝ)<(-1)*a))
    (fun b => decide ((1/2:ℝ)<(-1)*b)) (1/4) (by norm_num) xs ys hlen (by
      intro a ha b hb hp hq
      have hp' := of_decide_eq_true hp
      have hq' := of_decide_eq_false hq
      have hb' : b≠-(n:ℝ) := by intro he; rw [he] at hq'; linarith
      have hgap : (1/2:ℝ)≤b-a := by linarith [hnonneg b hb hb']
      have hcost := half_gap_cost hgap
      nlinarith only [hcost])
  change (1/4:ℝ)*(tally (-1) (1/2) xs:ℝ) ≤
    (1/4:ℝ)*(tally (-1) (1/2) ys:ℝ)+sqL2 xs ys at hc3
  have hneg3 : tally (-1) (1/2) ys=r-1 := by
    rw [show ys=balancedRoots r n from rfl,balanced_negative_tally hr (by norm_num)]
    exact if_pos (show (1/2:ℝ)<n by linarith)
  rw [hneg3] at hc3
  have h3 : tally (-1) (1/2) xs≤r-1+K := by
    exact_mod_cast (show (tally (-1) (1/2) xs:ℝ)≤((r-1:ℕ):ℝ)+K by linarith only [hc3,hd,h4])
  have hc4 := filter_count_distance (fun a => decide ((K:ℝ)<(-1)*a))
    (fun b => decide ((K:ℝ)<(-1)*b)) ((K:ℝ)^2) (by positivity) xs ys hlen (by
      intro a ha b hb hp hq
      have hp' := of_decide_eq_true hp
      have hq' := of_decide_eq_false hq
      have hb' : b≠-(n:ℝ) := by intro he; rw [he] at hq'; linarith
      have hgap : (K:ℝ)≤b-a := by linarith [hnonneg b hb hb']
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg K : (0:ℝ)≤K) hgap 2
      nlinarith only [hsq])
  change (K:ℝ)^2*(tally (-1) (K:ℝ) xs:ℝ) ≤
    (K:ℝ)^2*(tally (-1) (K:ℝ) ys:ℝ)+sqL2 xs ys at hc4
  rw [show ys=balancedRoots r n from rfl,balanced_negative_tally hr (by positivity),if_pos hKn] at hc4
  have h4' : tally (-1) (K:ℝ) xs≤r-1 := by
    refine le_of_not_gt ?_
    intro hbad
    have hh : ((r-1:ℕ):ℝ)+1≤(tally (-1) (K:ℝ) xs:ℝ) := by
      exact_mod_cast (show r-1+1≤tally (-1) (K:ℝ) xs by omega)
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (K:ℝ))
    have hs : D^2<(K:ℝ)^2 := by nlinarith only [mul_pos (sub_pos.mpr hDK) (show 0<(K:ℝ)+D by linarith)]
    nlinarith only [hm,hc4,hd,hs]
  exact ⟨h1,h2,h3,h4'⟩

end UnifiedSpectralRigidityLean.V05
