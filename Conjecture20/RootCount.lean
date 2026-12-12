import Conjecture20.DirectCharpoly

/-! Exact Descartes for completely split polynomials, proved directly by
finite-state sign bookkeeping. No new mathlib version or external oracle.
The polynomial translation uses ascending coefficient lists and Horner
recursion. This file is an uncompiled proof script. -/
namespace Conjecture20.RootCount
open Polynomial
open Conjecture20.Cert

set_option maxHeartbeats 0
set_option maxRecDepth 4096

inductive S where
  | neg | zero | pos
  deriving DecidableEq, Repr

open S

def flip : S → S
  | S.neg => S.pos | S.zero => S.zero | S.pos => S.neg

def code : S → Int
  | S.neg => -1 | S.zero => 0 | S.pos => 1

def nxt (a s : S) : S := if s = zero then a else s

def inc (a s : S) : Nat := if a ≠ zero ∧ s ≠ zero ∧ a ≠ s then 1 else 0

def cost (a : S) : List S → Nat
  | [] => 0
  | s::ss => inc a s + cost (nxt a s) ss

def finish (a : S) : List S → S
  | [] => a
  | s::ss => finish (nxt a s) ss

-- A,B: previous nonzero input/output sign; P: previous raw input sign.
def legal (A B P : S) : Prop :=
  (P = zero ∨ P = A) ∧ (A = zero ↔ B = zero) ∧ (P = zero → A = B)

def bump (positiveRoot : Bool) (s : S) : S := if positiveRoot then flip s else s

def compatible (positiveRoot : Bool) (P U V : S) : Prop :=
  (U = zero → V = P) ∧ (P = zero → V = bump positiveRoot U) ∧
    (P = bump positiveRoot U → V = P)

def bonusPos (A B : S) : Nat := if A ≠ zero ∧ A = B then 1 else 0

def bonusNeg (A B : S) : Nat := if A ≠ zero ∧ A ≠ B then 1 else 0

def seen (A : S) : Nat := if A = zero then 0 else 1

-- These statements have only 3^5 cases. Constructor cases and simplification,
-- not native_decide or a new axiom.
private theorem localPos : ∀ A B P U V : S,
    legal A B P → compatible true P U V →
    legal (nxt A U) (nxt B V) U ∧
    inc A U + bonusPos (nxt A U) (nxt B V) ≤ inc B V + bonusPos A B := by
  intro A B P U V
  cases A <;> cases B <;> cases P <;> cases U <;> cases V <;>
    simp [legal,compatible,bump,flip,nxt,inc,bonusPos] <;> decide

private theorem localNeg : ∀ A B P U V : S,
    legal A B P → compatible false P U V →
    legal (nxt A U) (nxt B V) U ∧
    inc B V + bonusNeg (nxt A U) (nxt B V) ≤ inc A U + bonusNeg A B := by
  intro A B P U V
  cases A <;> cases B <;> cases P <;> cases U <;> cases V <;>
    simp [legal,compatible,bump,flip,nxt,inc,bonusNeg] <;> decide

private theorem endPos : ∀ A B P : S, legal A B P →
    seen A ≤ inc B P + bonusPos A B := by
  intro A B P
  cases A <;> cases B <;> cases P <;> simp [legal,seen,inc,bonusPos] <;> decide

private theorem endNeg : ∀ A B P : S, legal A B P →
    inc B P ≤ bonusNeg A B := by
  intro A B P
  cases A <;> cases B <;> cases P <;> simp [legal,inc,bonusNeg] <;> decide

noncomputable section

def sg (x : ℝ) : S := if 0 < x then pos else if x < 0 then neg else zero

private theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = pos := by simp [sg,h]
private theorem sg_neg {x : ℝ} (h : x < 0) : sg x = neg := by
  simp [sg, not_lt_of_ge (le_of_lt h),h]
@[simp] private theorem sg_zero : sg (0 : ℝ) = zero := by norm_num [sg]

private theorem sg_eq_zero {x : ℝ} : sg x = zero ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sg_neg h, ne_of_lt h]
  · simp [h]
  · simp [sg_pos h, ne_of_gt h]

private theorem sg_eq_pos {x : ℝ} : sg x = pos ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sg_neg h, not_lt_of_ge (le_of_lt h)]
  · simp [h]
  · simp [sg_pos h,h]

private theorem sg_eq_neg {x : ℝ} : sg x = neg ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sg_neg h,h]
  · simp [h]
  · simp [sg_pos h, not_lt_of_ge (le_of_lt h)]

private theorem sg_flip (x : ℝ) : sg (-x) = flip (sg x) := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [sg_neg h, sg_pos (neg_pos.mpr h)] <;> rfl
  · simp [h, flip]
  · rw [sg_pos h, sg_neg (neg_neg_of_pos h)] <;> rfl

private theorem sg_mul (x r : ℝ) (h : 0 < r) : sg (r*x) = sg x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [sg_neg hx, sg_neg (mul_neg_of_pos_of_neg h hx)]
  · simp [hx]
  · rw [sg_pos hx, sg_pos (mul_pos h hx)]

private theorem sg_add_same (x y : ℝ) (h : sg x = sg y) : sg (x+y) = sg x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [sg_neg hx] at h ⊢
    exact sg_neg (add_neg hx (sg_eq_neg.mp h.symm))
  · have hy : y = 0 := sg_eq_zero.mp (by simpa [hx] using h.symm)
    simp [hx,hy]
  · rw [sg_pos hx] at h ⊢
    exact sg_pos (add_pos hx (sg_eq_pos.mp h.symm))

private theorem compat_real_pos (r p u : ℝ) (hr : 0 < r) :
    compatible true (sg p) (sg u) (sg (p-r*u)) := by
  have ht : sg (-(r*u)) = flip (sg u) := by rw [sg_flip, sg_mul u r hr]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [sg_eq_zero.mp h]
  · intro h
    simpa [sg_eq_zero.mp h,bump] using ht
  · intro h
    have he : sg p = sg (-(r*u)) := by simpa [bump,ht] using h
    simpa [sub_eq_add_neg] using sg_add_same p (-(r*u)) he

private theorem compat_real_neg (r p u : ℝ) (hr : r < 0) :
    compatible false (sg p) (sg u) (sg (p-r*u)) := by
  have ht : sg (-(r*u)) = sg u := by
    rw [← neg_mul]
    exact sg_mul u (-r) (neg_pos.mpr hr)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [sg_eq_zero.mp h]
  · intro h
    simpa [sg_eq_zero.mp h,bump] using ht
  · intro h
    have he : sg p = sg (-(r*u)) := by simpa [bump,ht] using h
    simpa [sub_eq_add_neg] using sg_add_same p (-(r*u)) he

/-- Positive factor: at least one additional variation (for nonzero input).
The stronger statement telescopes the local potential along the scan. -/
private theorem scan_pos (r : ℝ) (hr : 0 < r) (l : List ℝ) (p : ℝ) (A B : S)
    (h : legal A B (sg p)) :
    cost A (l.map sg) + seen (finish A (l.map sg)) ≤
      cost B ((linCoeffs r p l).map sg) + bonusPos A B := by
  induction l generalizing p A B with
  | nil =>
    simpa [linCoeffs,cost,finish] using endPos A B (sg p) h
  | cons u l ih =>
    obtain ⟨hl,hi⟩ := localPos A B (sg p) (sg u) (sg (p-r*u)) h
      (compat_real_pos r p u hr)
    have ht := ih u (nxt A (sg u)) (nxt B (sg (p-r*u))) hl
    simp only [linCoeffs,List.map_cons,cost,finish]
    omega

/-- Negative factor: no increase in variations. -/
private theorem scan_neg (r : ℝ) (hr : r < 0) (l : List ℝ) (p : ℝ) (A B : S)
    (h : legal A B (sg p)) :
    cost B ((linCoeffs r p l).map sg) ≤ cost A (l.map sg) + bonusNeg A B := by
  induction l generalizing p A B with
  | nil => simpa [linCoeffs,cost] using endNeg A B (sg p) h
  | cons u l ih =>
    obtain ⟨hl,hi⟩ := localNeg A B (sg p) (sg u) (sg (p-r*u)) h
      (compat_real_neg r p u hr)
    have ht := ih u (nxt A (sg u)) (nxt B (sg (p-r*u))) hl
    simp only [linCoeffs,List.map_cons,cost]
    omega

private def V (l : List ℝ) : Nat := cost zero (l.map sg)

private theorem finish_last_pos (l : List S) (a : S) : finish a (l ++ [pos]) = pos := by
  induction l generalizing a with
  | nil => simp [finish,nxt]
  | cons x l ih => simpa [finish] using ih (nxt a x)

private theorem factor_pos (r : ℝ) (hr : 0 < r) (l : List ℝ)
    (hl : ∃ u : List ℝ, l = u ++ [1]) : V l + 1 ≤ V (linCoeffs r 0 l) := by
  obtain ⟨u,rfl⟩ := hl
  have hs := scan_pos r hr (u++[1]) 0 zero zero (by simp [legal])
  have h1 : sg (1 : ℝ) = pos := sg_pos (by norm_num)
  simpa [V,List.map_append,h1,finish_last_pos,seen,bonusPos] using hs

private theorem factor_neg (r : ℝ) (hr : r < 0) (l : List ℝ) :
    V (linCoeffs r 0 l) ≤ V l := by
  simpa [V,bonusNeg] using scan_neg r hr l 0 zero zero (by simp [legal])

private theorem lin_zero (p : ℝ) (l : List ℝ) : linCoeffs 0 p l = p::l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [linCoeffs,ih]

private theorem factor_zero (l : List ℝ) : V (linCoeffs 0 0 l) = V l := by
  rw [lin_zero]
  simp [V,cost,nxt,inc]

private theorem cost_le_length (a : S) (l : List S) : cost a l ≤ l.length := by
  induction l generalizing a with
  | nil => simp [cost]
  | cons s l ih =>
    have h := ih (nxt a s)
    have hi : inc a s ≤ 1 := by unfold inc; split <;> omega
    simp only [cost,List.length_cons]
    omega

private theorem V_le (a : ℝ) (l : List ℝ) : V (a::l) ≤ l.length := by
  simpa [V,cost,inc] using cost_le_length (nxt zero (sg a)) (l.map sg)

-- Polynomial semantics, kept separate from the sign bookkeeping.
private def ascPoly : List ℝ → Polynomial ℝ
  | [] => 0
  | a::l => C a + X*ascPoly l

private theorem asc_lin (r p : ℝ) (l : List ℝ) :
    ascPoly (linCoeffs r p l) = C p + (X-C r)*ascPoly l := by
  induction l generalizing p with
  | nil => simp [linCoeffs,ascPoly]
  | cons a l ih =>
    simp only [linCoeffs,ascPoly,ih,map_sub,map_mul]
    ring

private theorem lin_length {R : Type*} [Ring R] (r p : R) (l : List R) :
    (linCoeffs r p l).length = l.length+1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [linCoeffs,ih]

private theorem lin_ends_one (r p : ℝ) (l : List ℝ) :
    ∃ u : List ℝ, linCoeffs r p (l++[1]) = u++[1] := by
  induction l generalizing p with
  | nil => exact ⟨[p-r*1],rfl⟩
  | cons a l ih =>
    obtain ⟨u,hu⟩ := ih a
    exact ⟨(p-r*a)::u, by simp [linCoeffs,hu]⟩

private def rootCoeffs : List ℝ → List ℝ
  | [] => [1]
  | r::rs => linCoeffs r 0 (rootCoeffs rs)

private theorem rootCoeffs_length (rs : List ℝ) : (rootCoeffs rs).length = rs.length+1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [rootCoeffs,lin_length,ih]

private theorem rootCoeffs_last (rs : List ℝ) : ∃ u : List ℝ, rootCoeffs rs = u++[1] := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨u,hu⟩ := ih
    rw [rootCoeffs,hu]
    exact lin_ends_one r 0 u

private theorem rootProduct_cons (r : ℝ) (rs : List ℝ) :
    rootProduct (r::rs) = (X-C r)*rootProduct rs := by simp [rootProduct]

private theorem rootProduct_append (rs ts : List ℝ) :
    rootProduct (rs++ts) = rootProduct rs * rootProduct ts := by simp [rootProduct]

private theorem rootCoeffs_poly (rs : List ℝ) : ascPoly (rootCoeffs rs) = rootProduct rs := by
  induction rs with
  | nil => simp [rootCoeffs,ascPoly,rootProduct]
  | cons r rs ih => simp [rootCoeffs,asc_lin,ih,rootProduct_cons]

private theorem asc_inj (l t : List ℝ) (hlen : l.length = t.length)
    (hp : ascPoly l = ascPoly t) : l = t := by
  induction l generalizing t with
  | nil =>
    have ht : t.length = 0 := by simpa using hlen.symm
    have ht' : t = [] := List.length_eq_zero.mp ht
    simp [ht']
  | cons a l ih =>
    cases t with
    | nil => simp at hlen
    | cons b t =>
      have hab : a = b := by
        have hh := congrArg (Polynomial.eval 0) hp
        simpa [ascPoly] using hh
      subst b
      change C a + X * ascPoly l = C a + X * ascPoly t at hp
      have hh : X * ascPoly l = X * ascPoly t := add_left_cancel hp
      have ht : ascPoly l = ascPoly t := mul_left_cancel₀ X_ne_zero hh
      have hl : l.length = t.length := by simpa using hlen
      rw [ih t hl ht]

private def positives (rs : List ℝ) : List ℝ := rs.filter fun r => decide (0<r)
private def nonpositives (rs : List ℝ) : List ℝ := rs.filter fun r => decide (r≤0)

private theorem partition_length (rs : List ℝ) :
    (positives rs).length+(nonpositives rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : 0<r
    · have hh : ¬ r≤0 := not_le_of_gt h
      simp [positives,nonpositives,h,hh] at ih ⊢ <;> omega
    · have hh : r≤0 := le_of_not_gt h
      simp [positives,nonpositives,h,hh] at ih ⊢ <;> omega

private theorem partition_product (rs : List ℝ) :
    rootProduct (positives rs) * rootProduct (nonpositives rs) = rootProduct rs := by
  induction rs with
  | nil => simp [positives,nonpositives,rootProduct]
  | cons r rs ih =>
    by_cases h : 0<r
    · have hh : ¬ r≤0 := not_le_of_gt h
      simp [positives,nonpositives,List.filter_cons,h,hh,rootProduct_cons] at ⊢
      rw [mul_assoc]
      rw [show rootProduct (rs.filter (fun x => decide (0<x))) *
        rootProduct (rs.filter (fun x => decide (x≤0))) = rootProduct rs from ih]
    · have hh : r≤0 := le_of_not_gt h
      simp [positives,nonpositives,List.filter_cons,h,hh,rootProduct_cons] at ⊢
      have hi : rootProduct (rs.filter (fun x => decide (0<x))) *
        rootProduct (rs.filter (fun x => decide (x≤0))) = rootProduct rs := ih
      rw [← hi]
      ring

private theorem lower_positive (ps ns : List ℝ) (h : ∀ r∈ps, 0<r) :
    ps.length ≤ V (rootCoeffs (ps++ns)) := by
  induction ps with
  | nil => simp
  | cons r ps ih =>
    have h1 := h r (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have h3 := factor_pos r h1 (rootCoeffs (ps++ns)) (rootCoeffs_last _)
    simp only [List.cons_append,rootCoeffs,List.length_cons]
    omega

private theorem upper_nonpositive (ns ps : List ℝ) (h : ∀ r∈ns, r≤0) :
    V (rootCoeffs (ns++ps)) ≤ ps.length := by
  induction ns with
  | nil =>
    obtain ⟨u,hu⟩ := rootCoeffs_last ps
    have hlen : (u++[1]).length = ps.length+1 := by rw [← hu,rootCoeffs_length]
    rw [List.nil_append,hu]
    cases u with
    | nil => simp [V,cost,inc]
    | cons a u =>
      have h1 := V_le a (u++[1])
      simp only [List.cons_append,List.length_append,List.length_cons,List.length_singleton] at hlen h1 ⊢
      omega
  | cons r ns ih =>
    have h1 := h r (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.cons_append,rootCoeffs]
    rcases lt_or_eq_of_le h1 with hh|hh
    · exact (factor_neg r hh _).trans h2
    · rw [hh,factor_zero]
      exact h2

/-- Exact sign changes for the coefficient list of any product of real
linear factors, including repeated and zero roots. -/
private theorem V_roots (rs : List ℝ) : V (rootCoeffs rs) = (positives rs).length := by
  have hl := partition_length rs
  have hp := partition_product rs
  have h1 : rootCoeffs rs = rootCoeffs (positives rs++nonpositives rs) := by
    apply asc_inj
    · simp [rootCoeffs_length,List.length_append,hl]
    · rw [rootCoeffs_poly,rootCoeffs_poly,rootProduct_append,hp]
  have h2 : rootCoeffs rs = rootCoeffs (nonpositives rs++positives rs) := by
    apply asc_inj
    · simp [rootCoeffs_length,List.length_append,Nat.add_comm (nonpositives rs).length,hl]
    · rw [rootCoeffs_poly,rootCoeffs_poly,rootProduct_append,mul_comm,hp]
  apply le_antisymm
  · rw [h2]
    apply upper_nonpositive
    intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · rw [h1]
    apply lower_positive
    intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2

-- The executable integer sign counter agrees with the real sign scan.
private theorem sgn_cast (x : Int) : Cert.sgn x = code (sg (x : ℝ)) := by
  rcases lt_trichotomy x 0 with h|h|h
  · have h' : (x:ℝ)<0 := by exact_mod_cast h
    simp [Cert.sgn,not_lt_of_ge (le_of_lt h),h,sg_neg h',code]
  · simp [h,Cert.sgn,code]
  · have h' : 0<(x:ℝ) := by exact_mod_cast h
    simp [Cert.sgn,h,sg_pos h',code]

private theorem fold_cost (xs : List Int) (a : S) (n : Nat) :
    (xs.foldl (fun (st : Int × Nat) x =>
      let s := Cert.sgn x
      if s == 0 then st else (s,st.2 + if st.1*s<0 then 1 else 0)) (code a,n)).2 =
      n + cost a (xs.map fun x : Int => sg (x:ℝ)) := by
  induction xs generalizing a n with
  | nil => simp [cost]
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,cost]
    rw [sgn_cast]
    generalize hs : sg (x:ℝ) = s
    have hneg := ih neg
    have hzero := ih zero
    have hpos := ih pos
    simp [code] at hneg hzero hpos
    cases a <;> cases s <;>
      simp [code,nxt,inc,hneg,hzero,hpos,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem changes_cast (xs : List Int) :
    Cert.changes xs = V (xs.map fun x : Int => (x:ℝ)) := by
  simpa [Cert.changes,V,List.map_map,Function.comp_def,code] using fold_cost xs zero 0

-- Horner shift semantics (no binomial-coefficient or indexing lemma needed).
private theorem shift_length (k d : Int) (l : List Int) : (shiftAsc k d l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [shiftAsc,lin_length,ih]

private theorem cast_lin (r p : Int) (l : List Int) :
    (linCoeffs r p l).map (fun x : Int => (x:ℝ)) =
      linCoeffs (r:ℝ) (p:ℝ) (l.map fun x : Int => (x:ℝ)) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [linCoeffs,ih,Int.cast_sub,Int.cast_mul]

private theorem asc_append (l : List ℝ) (a : ℝ) :
    ascPoly (l++[a]) = ascPoly l + C a * X^l.length := by
  induction l with
  | nil => simp [ascPoly]
  | cons b l ih =>
    simp only [List.cons_append,ascPoly,ih,List.length_cons,pow_succ]
    ring

private theorem intPoly_reverse (p : List Int) :
    ascPoly (p.reverse.map fun x : Int => (x:ℝ)) = intPoly p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [Direct.intPoly_cons']
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,asc_append,
      List.length_map,List.length_reverse,ih]
    ring

private theorem eval_shift (k d : Int) (hd : (d:ℝ) ≠ 0) (l : List Int) (x : ℝ) :
    eval x (ascPoly ((shiftAsc k d l).map fun z : Int => (z:ℝ))) =
      (d:ℝ)^(l.length-1) * eval ((x+(k:ℝ))/(d:ℝ)) (ascPoly (l.map fun z : Int => (z:ℝ))) := by
  induction l with
  | nil => simp [shiftAsc,ascPoly]
  | cons a l ih =>
    rw [shiftAsc,cast_lin,asc_lin]
    simp only [Int.cast_neg,Int.cast_mul,Int.cast_pow,eval_add,eval_sub,eval_mul,eval_C,eval_X]
    rw [ih]
    simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,ascPoly,eval_add,eval_mul,eval_C,eval_X]
    by_cases h : l = []
    · subst l
      simp [ascPoly]
    · have hlen : 0 < l.length := List.length_pos.mpr h
      have hsucc : l.length-1+1 = l.length := by omega
      have he : (d:ℝ)^l.length = (d:ℝ)^(l.length-1)*(d:ℝ) := by
        rw [← pow_succ,hsucc]
      rw [he]
      field_simp [hd] <;> ring

private theorem eval_scaled_roots (rs : List ℝ) (k d x : ℝ) (hd : d ≠ 0) :
    d^rs.length * eval ((x+k)/d) (rootProduct rs) =
      eval x (rootProduct (rs.map fun r => d*r-k)) := by
  induction rs with
  | nil => simp [rootProduct]
  | cons r rs ih =>
    simp only [List.length_cons,pow_succ,List.map_cons,rootProduct_cons,eval_mul,eval_sub,eval_X,eval_C]
    rw [← ih]
    field_simp [hd] <;> ring

private theorem translated_coeffs (p : List Int) (rs : List ℝ) (k d : Int)
    (hr : RootsOf p rs) (hd : (d:ℝ) ≠ 0) :
    (shiftAsc k d p.reverse).map (fun z : Int => (z:ℝ)) =
      rootCoeffs (rs.map fun r => (d:ℝ)*r-(k:ℝ)) := by
  apply asc_inj
  · simp [shift_length,rootCoeffs_length,hr.1]
  · rw [rootCoeffs_poly]
    apply Polynomial.funext
    intro x
    rw [eval_shift k d hd, intPoly_reverse, ← hr.2.2, List.length_reverse]
    have hlen : p.length-1 = rs.length := by have := hr.1; omega
    rw [hlen]
    exact eval_scaled_roots rs (k:ℝ) (d:ℝ) x hd

private theorem positive_shift (rs : List ℝ) (k d : ℝ) (hd : 0<d) :
    (positives (rs.map fun r => d*r-k)).length =
      (rs.filter fun r => decide (r>k/d)).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have he : 0<d*r-k ↔ k/d<r := by
      rw [div_lt_iff₀ hd]
      constructor <;> intro hh <;> linarith
    by_cases h : k/d<r
    · have hh := he.mpr h
      simp [positives,h,hh] at ih ⊢ <;> omega
    · have hh : ¬ 0<d*r-k := fun ht => h (he.mp ht)
      simp [positives,h,hh] at ih ⊢ <;> omega

/-- Full root-count soundness, for the actual integer implementation. -/
theorem countGT_sound (p : List Int) (rs : List ℝ) (k d : Int)
    (hr : RootsOf p rs) (hd : 0<d) :
    Cert.countGT p k d = (rs.filter fun r => decide (r>(k:ℝ)/(d:ℝ))).length := by
  have hd' : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  rw [Cert.countGT,changes_cast,translated_coeffs p rs k d hr (ne_of_gt hd'),V_roots]
  exact positive_shift rs (k:ℝ) (d:ℝ) hd'

end
end Conjecture20.RootCount
