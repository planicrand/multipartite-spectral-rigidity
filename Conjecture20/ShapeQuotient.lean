import Conjecture20.DirectCharpoly
import Conjecture20.RootCount

/-! Block compression by a rectangular product.  Proof scripts for mathlib
v4.19.0; this module has not been elaborated in the delivery environment. -/
namespace Conjecture20.ShapeQuotient
open Polynomial Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- Sylvester's identity in polynomial form, without inverting X. -/
theorem rectangular_charpoly {N k : Nat} (U : Matrix (Fin N) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin N) ℝ) (hk : k ≤ N) :
    (U*V).charpoly = X^(N-k) * (V*U).charpoly := by
  classical
  let P : Matrix (Fin N) (Fin k) (Polynomial ℝ) := U.map Polynomial.C
  let Q : Matrix (Fin k) (Fin N) (Polynomial ℝ) := V.map Polynomial.C
  let D : Matrix (Fin N) (Fin N) (Polynomial ℝ) := Matrix.scalar _ X
  let E : Matrix (Fin k) (Fin k) (Polynomial ℝ) := Matrix.scalar _ X
  have hDQ : Q * D = E * Q := by
    ext i j
    simp [D,E,Matrix.mul_apply,Matrix.scalar,Matrix.diagonal_apply,Finset.sum_ite_eq,
      Finset.sum_ite_eq',mul_comm]
  have hdetD : D.det = X^N := by simp [D, Matrix.scalar, Matrix.det_diagonal]
  have hdetE : E.det = X^k := by simp [E, Matrix.scalar, Matrix.det_diagonal]
  have hscale : Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) (Polynomial ℝ)) 0 0 E *
      Matrix.fromBlocks D P Q (1 : Matrix (Fin k) (Fin k) (Polynomial ℝ)) =
      Matrix.fromBlocks D P (E*Q) E := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hclear : Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) (Polynomial ℝ)) 0 (-Q) 1 *
      Matrix.fromBlocks D P (E*Q) E = Matrix.fromBlocks D P 0 (E-Q*P) := by
    rw [Matrix.fromBlocks_multiply]; simp [hDQ,sub_eq_add_neg,add_comm]
  have h := congrArg Matrix.det hscale
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,
    Matrix.det_fromBlocks_one₂₂,hdetE] at h
  have h' := congrArg Matrix.det hclear
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,
    one_mul,one_mul,Matrix.det_fromBlocks_zero₂₁,hdetD] at h'
  have hprod : X^k * (D-P*Q).det = X^N * (E-Q*P).det := h.trans h'
  have hpow : (X : Polynomial ℝ)^N = X^k * X^(N-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow,mul_assoc] at hprod
  have he := mul_left_cancel₀ (pow_ne_zero k X_ne_zero) hprod
  have hL : (U*V).charmatrix = D-P*Q := by
    simp [Matrix.charmatrix,D,P,Q,RingHom.mapMatrix_apply,Matrix.map_mul]
  have hR : (V*U).charmatrix = E-Q*P := by
    simp [Matrix.charmatrix,E,P,Q,RingHom.mapMatrix_apply,Matrix.map_mul]
  simpa only [Matrix.charpoly,hL,hR] using he

/-- A group label is in range on the initial segment covered by the sizes. -/
theorem group_lt (sizes : List Nat) (i : Nat) (hi : i < sizes.sum) :
    groupOf sizes i < sizes.length := by
  induction sizes generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    simp only [groupOf,List.length_cons,List.sum_cons] at *
    split
    · omega
    · have h := ih (i-a) (by omega)
      omega

/-- The fiber of group j is its half-open interval of consecutive integers. -/
theorem group_interval (sizes : List Nat) (i j : Nat) (hi : i < sizes.sum)
    (hj : j < sizes.length) :
    groupOf sizes i = j ↔ (sizes.take j).sum ≤ i ∧
      i < (sizes.take j).sum + sizes[j] := by
  induction sizes generalizing i j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp [groupOf] <;> split <;> omega
    | succ j =>
      simp only [List.length_cons,List.sum_cons] at hi hj
      have hj' : j < as.length := by omega
      simp only [groupOf,List.take_succ_cons,List.sum_cons,List.getElem_cons_succ]
      split
      · omega
      · have h := ih (i-a) j (by omega) hj'
        omega

private theorem prefix_bound (sizes : List Nat) (j : Nat) (hj : j < sizes.length) :
    (sizes.take j).sum + sizes[j] ≤ sizes.sum := by
  induction sizes generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.sum_cons,List.getElem_cons_succ]
      have h := ih j (by simpa using hj)
      omega

/-- Exact cardinality of the fiber, via translation by the prefix sum. -/
theorem group_count (sizes : List Nat) (j : Fin sizes.length) :
    (Finset.univ.filter (fun i : Fin sizes.sum => groupOf sizes i.val = j.val)).card = sizes[j.val] := by
  classical
  let L := (sizes.take j.val).sum
  let T := sizes[j.val]
  have hb : L+T ≤ sizes.sum := prefix_bound sizes j.val j.isLt
  let f : {i : Fin sizes.sum // groupOf sizes i.val = j.val} ≃ Fin T :=
    { toFun := fun i => ⟨i.val.val-L, by
        have h := (group_interval sizes i.val.val j.val i.val.isLt j.isLt).mp i.property
        change i.val.val-L < T
        dsimp [L,T] at *; omega⟩
      invFun := fun v => ⟨⟨L+v.val, by omega⟩,
        (group_interval sizes (L+v.val) j.val (by omega) j.isLt).mpr (by
          change L ≤ L+v.val ∧ L+v.val < L+T; omega)⟩
      left_inv := by
        intro i; apply Subtype.ext; apply Fin.ext
        have h := (group_interval sizes i.val.val j.val i.val.isLt j.isLt).mp i.property
        change L+(i.val.val-L) = i.val.val
        dsimp [L] at *; omega
      right_inv := by intro i; apply Fin.ext; change L+i.val-L=i.val; omega }
  have h := Fintype.card_congr f
  simpa [T,Fintype.card_subtype] using h

noncomputable def quotient (sizes : List Nat) (edges : List (Nat×Nat)) :
    Matrix (Fin sizes.length) (Fin sizes.length) ℝ :=
  fun i j => if (min i.val j.val,max i.val j.val) ∈ edges then (sizes[j.val] : ℝ) else 0

/-- No square roots, no division by a group size. -/
theorem block_charpoly (sizes : List Nat) (edges : List (Nat×Nat))
    (hk : sizes.length ≤ sizes.sum) :
    (adjMatrix (blockGraph sizes.sum sizes edges)).charpoly =
      X^(sizes.sum-sizes.length) * (quotient sizes edges).charpoly := by
  classical
  let U : Matrix (Fin sizes.sum) (Fin sizes.length) ℝ :=
    fun i j => if groupOf sizes i.val = j.val then 1 else 0
  let V : Matrix (Fin sizes.length) (Fin sizes.sum) ℝ :=
    fun i j => if (min i.val (groupOf sizes j.val),max i.val (groupOf sizes j.val)) ∈ edges then 1 else 0
  have hUV : U*V = adjMatrix (blockGraph sizes.sum sizes edges) := by
    ext i j
    let g : Fin sizes.length := ⟨groupOf sizes i.val,group_lt sizes i.val i.isLt⟩
    rw [Matrix.mul_apply,Finset.sum_eq_single g]
    · simp [U,V,g,adjMatrix,blockGraph]
    · intro b hb hne
      have hne' : groupOf sizes i.val ≠ b.val := by
        intro he; apply hne; apply Fin.ext; exact he.symm
      simp [U,hne']
    · simp
  have hVU : V*U = quotient sizes edges := by
    ext i j
    rw [Matrix.mul_apply]
    have h : ∑ x : Fin sizes.sum, V i x * U x j =
        ∑ x ∈ Finset.univ.filter (fun x : Fin sizes.sum => groupOf sizes x.val = j.val),
          (if (min i.val j.val,max i.val j.val) ∈ edges then (1:ℝ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases he : groupOf sizes x.val = j.val <;> simp [U,V,he]
    rw [h,Finset.sum_const,group_count]
    by_cases he : (min i.val j.val,max i.val j.val) ∈ edges <;> simp [quotient,he,nsmul_eq_mul]
  simpa only [hUV,hVU] using rectangular_charpoly U V hk

/-- Explicit small quotient determinants.  `det_succ_row_zero` expands only
3, 4 or 5 rows; all entries are symbolic polynomials. -/
theorem tri_charpoly (a b c : Nat) :
    (quotient [a,b,c] triEdges).charpoly = intPoly (Cert.tri a b c) := by
  classical
  simp [Matrix.charpoly, Matrix.det_succ_row_zero, Matrix.det_fin_zero,
    Matrix.charmatrix_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,quotient,triEdges,intPoly,Cert.tri,List.zipIdx] <;>
    norm_num [Fin.val_ofNat'] <;> push_cast <;> ring

theorem paw_charpoly (a b c d : Nat) :
    (quotient [a,b,c,d] pawEdges).charpoly = intPoly (Cert.paw a b c d) := by
  classical
  have hq : quotient [a,b,c,d] pawEdges =
      (!![0, b, c, d; a, 0, c, 0; a, b, 0, 0; a, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hq]
  simp [Matrix.charpoly, Matrix.det_succ_row_zero, Matrix.det_fin_zero,
    Matrix.charmatrix_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,quotient,pawEdges,triEdges,intPoly,Cert.paw,List.zipIdx] <;>
    norm_num [Fin.val_ofNat'] <;> push_cast <;> ring

theorem bull_charpoly (a b c d e : Nat) :
    (quotient [a,b,c,d,e] bullEdges).charpoly = X * intPoly (Cert.bull a b c d e) := by
  classical
  have hq : quotient [a,b,c,d,e] bullEdges =
      (!![0, b, c, d, 0; a, 0, c, 0, e; a, b, 0, 0, 0; a, 0, 0, 0, 0; 0, b, 0, 0, 0] :
        Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hq]
  simp [Matrix.charpoly, Matrix.det_succ_row_zero, Matrix.det_fin_zero,
    Matrix.charmatrix_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,quotient,bullEdges,pawEdges,triEdges,intPoly,Cert.bull,List.zipIdx] <;>
    norm_num [Fin.val_ofNat'] <;> push_cast <;> ring

private theorem shape_factor (n : Nat) (s : Shape) (hs : s.valid n) :
    (adjMatrix (s.graph (3*n))).charpoly = X^(3*n-(s.poly.length-1))*intPoly s.poly := by
  cases s with
  | tri a b c =>
    rcases hs with ⟨ha,hb,hc,hs,_,_⟩
    have he : [a,b,c].sum=3*n := by simp; omega
    have h := block_charpoly [a,b,c] triEdges (by simp; omega)
    rw [tri_charpoly,he] at h
    simpa [Shape.graph,Shape.poly,Cert.tri] using h
  | paw a b c d =>
    rcases hs with ⟨ha,hb,hc,hd,hs,_⟩
    have he : [a,b,c,d].sum=3*n := by simp; omega
    have h := block_charpoly [a,b,c,d] pawEdges (by simp; omega)
    rw [paw_charpoly,he] at h
    simpa [Shape.graph,Shape.poly,Cert.paw] using h
  | bull a b c d e =>
    rcases hs with ⟨ha,hb,hc,hd,he,hs,_⟩
    have hsum : [a,b,c,d,e].sum=3*n := by simp; omega
    have h := block_charpoly [a,b,c,d,e] bullEdges (by simp; omega)
    rw [bull_charpoly,hsum] at h
    have hp : (X : Polynomial ℝ)^(3*n-5)*(X*intPoly (Cert.bull a b c d e)) =
        X^(3*n-4)*intPoly (Cert.bull a b c d e) := by
      rw [← mul_assoc,← pow_succ]; congr 2 <;> omega
    simp only [List.length_cons, List.length_nil] at h
    rw [hp] at h
    simpa [Shape.graph,Shape.poly,Cert.bull] using h

/-- Strip exactly the zero roots. -/
theorem strip_product (xs : List ℝ) :
    rootProduct xs = X^(xs.length-(xs.filter fun x => decide (x ≠ 0)).length) *
      rootProduct (xs.filter fun x => decide (x ≠ 0)) := by
  induction xs with
  | nil => simp [rootProduct]
  | cons a xs ih =>
    have hlen := List.length_filter_le (p := fun x : ℝ => decide (x ≠ 0)) xs
    have hc (a : ℝ) (xs : List ℝ) : rootProduct (a::xs)=(X-C a)*rootProduct xs := by simp [rootProduct]
    rw [hc]
    by_cases ha : a=0
    · subst a
      simp only [List.filter_cons, decide_eq_true_eq, ne_self_iff_false, if_false,
        List.length_cons, map_zero, sub_zero]
      have he : xs.length+1-(List.filter (fun x : ℝ => decide (x ≠ 0)) xs).length =
          xs.length-(List.filter (fun x : ℝ => decide (x ≠ 0)) xs).length+1 := by omega
      rw [he,pow_succ,ih]; ring
    · simp only [List.filter_cons, decide_eq_true_eq, if_pos ha, List.length_cons]
      rw [show xs.length+1-((List.filter (fun x : ℝ => decide (x ≠ 0)) xs).length+1) =
        xs.length-(List.filter (fun x : ℝ => decide (x ≠ 0)) xs).length by omega,hc,ih]
      ring

theorem nonzero_constant (xs : List ℝ) (h : ∀ x∈xs, x≠0) :
    (rootProduct xs).eval 0 ≠ 0 := by
  induction xs with
  | nil => simp [rootProduct]
  | cons a xs ih =>
    have hh := ih (fun x hx => h x (by simp [hx]))
    rw [show rootProduct (a :: xs) = (X - C a) * rootProduct xs by simp [rootProduct]]
    simpa only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] using
      mul_ne_zero (neg_ne_zero.mpr (h a (by simp))) hh

/-- Coefficients of the reduced polynomial, computed before evaluation. -/
theorem tri_poly (a b c : Nat) : intPoly (Cert.tri a b c) =
    X^3-C ((a:ℝ)*b+a*c+b*c)*X-C (2*(a:ℝ)*b*c) := by
  norm_num [intPoly,Cert.tri,List.zipIdx] <;> push_cast <;>
    (try simp only [map_add,map_sub,map_mul,map_neg, map_ofNat]) <;> ring

theorem paw_poly (a b c d : Nat) : intPoly (Cert.paw a b c d) =
    X^4-C ((a:ℝ)*b+a*c+b*c+a*d)*X^2-C (2*(a:ℝ)*b*c)*X+C ((a:ℝ)*b*c*d) := by
  norm_num [intPoly,Cert.paw,List.zipIdx] <;> push_cast <;>
    (try simp only [map_add,map_sub,map_mul,map_neg, map_ofNat]) <;> ring

theorem bull_poly (a b c d e : Nat) : intPoly (Cert.bull a b c d e) =
    X^4-C ((a:ℝ)*b+a*c+b*c+a*d+b*e)*X^2-C (2*(a:ℝ)*b*c)*X+
      C ((a:ℝ)*b*((c:ℝ)*d+c*e+d*e)) := by
  norm_num [intPoly,Cert.bull,List.zipIdx] <;> push_cast <;>
    (try simp only [map_add,map_sub,map_mul,map_neg, map_ofNat]) <;> ring

private theorem shape_const (n : Nat) (s : Shape) (hs : s.valid n) :
    (intPoly s.poly).eval 0 ≠ 0 := by
  cases s with
  | tri a b c =>
    rcases hs with ⟨ha,hb,hc,_,_,_⟩
    have h : 0<2*(a:ℝ)*b*c := by positivity
    rw [Shape.poly, tri_poly]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add, zero_sub]
    exact ne_of_lt (neg_neg_of_pos h)
  | paw a b c d =>
    rcases hs with ⟨ha,hb,hc,hd,_,_⟩
    have h : 0<(a:ℝ)*b*c*d := by positivity
    rw [Shape.poly, paw_poly]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add, zero_sub]
    exact ne_of_gt h
  | bull a b c d e =>
    rcases hs with ⟨ha,hb,hc,hd,he,_,_⟩
    have h : 0<(a:ℝ)*b*((c:ℝ)*d+c*e+d*e) := by positivity
    rw [Shape.poly, bull_poly]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add, zero_sub]
    exact ne_of_gt h

private theorem strip_roots (n : Nat) (s : Shape) (hs : s.valid n)
    (A : Adj (3*n)) (xs : List ℝ) (hx : IsSpectrum A xs) (hi : Iso A (s.graph (3*n))) :
    RootsOf s.poly (xs.filter fun x => decide (x ≠ 0)) := by
  classical
  let rs := xs.filter fun x => decide (x ≠ 0)
  obtain ⟨e,he⟩ := hi
  have hm : Matrix.reindex e.symm e.symm (adjMatrix (s.graph (3*n))) = adjMatrix A := by
    ext i j; simp [Matrix.reindex,adjMatrix,he]
  have hc : (adjMatrix A).charpoly = (adjMatrix (s.graph (3*n))).charpoly := by
    rw [← hm,Matrix.charpoly_reindex]
  have hf := hx.2.2.trans (hc.trans (shape_factor n s hs))
  rw [strip_product,hx.1] at hf
  change X^(3*n-rs.length)*rootProduct rs = X^(3*n-(s.poly.length-1))*intPoly s.poly at hf
  have hr0 : (rootProduct rs).eval 0 ≠ 0 := nonzero_constant _ (by simp [rs])
  have hs0 := shape_const n s hs
  have hlen : rs.length = s.poly.length-1 := by
    have hrle : rs.length ≤ 3*n := by simpa [rs,hx.1] using List.length_filter_le (p := fun x : ℝ => decide (x≠0)) xs
    have hsle : s.poly.length-1 ≤ 3*n := by cases s <;> simp [Shape.valid,Shape.poly,Cert.tri,Cert.paw,Cert.bull] at * <;> omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hpow : 3*n-rs.length = (3*n-(s.poly.length-1))+(s.poly.length-1-rs.length) := by omega
      rw [hpow,pow_add,mul_assoc] at hf
      have h := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hf
      have hh := congrArg (Polynomial.eval 0) h
      simp [zero_pow (show s.poly.length-1-rs.length ≠ 0 by omega)] at hh
      exact hs0 hh.symm
    · have hpow : 3*n-(s.poly.length-1) = (3*n-rs.length)+(rs.length-(s.poly.length-1)) := by omega
      rw [hpow,pow_add,mul_assoc] at hf
      have h := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hf
      have hh := congrArg (Polynomial.eval 0) h
      simp [zero_pow (show rs.length-(s.poly.length-1) ≠ 0 by omega)] at hh
      exact hr0 hh
  have hp : 0 < s.poly.length := by cases s <;> simp [Shape.poly,Cert.tri,Cert.paw,Cert.bull]
  refine ⟨by change rs.length + 1 = s.poly.length; omega, hx.2.1.filter _, ?_⟩
  rw [hlen] at hf
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hf


private theorem root3 (r t u : ℝ) : rootProduct [r,t,u] =
    X^3 - C (r+t+u)*X^2 + C (r*t+r*u+t*u)*X - C (r*t*u) := by
  simp [rootProduct,map_add,map_mul,map_sub,map_neg] <;> ring

private theorem root4 (r s t u : ℝ) : rootProduct [r,s,t,u] =
    X^4-C (r+s+t+u)*X^3+C (r*s+r*t+r*u+s*t+s*u+t*u)*X^2-
    C (r*s*t+r*s*u+r*t*u+s*t*u)*X+C (r*s*t*u) := by
  simp [rootProduct,map_add,map_mul,map_sub,map_neg] <;> ring

theorem cubic_data (r t u m h : ℝ)
    (hp : rootProduct [r,t,u] = X^3-C m*X-C h) :
    r+t+u=0 ∧ r*t+r*u+t*u = -m ∧ r*t*u=h := by
  rw [root3] at hp
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hp
  have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨by linarith,by linarith,by linarith⟩

theorem quartic_data (r s t u m h c : ℝ)
    (hp : rootProduct [r,s,t,u] = X^4-C m*X^2-C h*X+C c) :
    r+s+t+u=0 ∧ r*s+r*t+r*u+s*t+s*u+t*u = -m ∧ r*s*t*u=c := by
  rw [root4] at hp
  have h3 := congrArg (fun p : Polynomial ℝ => p.coeff 3) hp
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
  have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h3 h2 h0
  norm_num at h3 h2 h0
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Signs forced by trace zero and positive product. -/
theorem cubic_signs (r t u : ℝ) (hrt : t ≤ r) (htu : u ≤ t)
    (hs : r+t+u=0) (hp : 0<r*t*u) : 0<r ∧ t<0 ∧ u<0 := by
  have hr : 0<r := by
    by_contra h; have h' : r≤0 := le_of_not_gt h
    have h'' := mul_nonneg_of_nonpos_of_nonpos (show r≤0 by linarith) (show t≤0 by linarith)
    have h''' := mul_nonpos_of_nonneg_of_nonpos h'' (show u≤0 by linarith)
    linarith
  have hu : u<0 := by linarith [show 0<r by assumption]
  have ht : t<0 := by
    by_contra h
    have hp' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le (le_of_not_gt h)) hu.le
    linarith
  exact ⟨hr,ht,hu⟩

theorem quartic_signs (r s t u : ℝ) (hrs : s ≤ r) (hst : t≤s) (htu : u ≤ t)
    (hs : r+s+t+u=0) (hp : 0<r*s*t*u) : 0<r ∧ 0<s ∧ t<0 ∧ u<0 := by
  have hr : 0<r := by
    by_contra h
    have h' : r≤0 := le_of_not_gt h
    have he : r=0 := by linarith
    rw [he] at hp; simp at hp
  have hu : u<0 := by
    by_contra h
    have h' : 0≤u := le_of_not_gt h
    linarith
  have hs' : 0<s := by
    by_contra h
    have h' : s≤0 := le_of_not_gt h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hr.le h'
    have h2 := mul_nonneg_of_nonpos_of_nonpos h1 (show t≤0 by linarith)
    have h3 := mul_nonpos_of_nonneg_of_nonpos h2 hu.le
    linarith
  have ht : t<0 := by
    by_contra h
    have h' : 0 ≤ t := le_of_not_gt h
    have h1 := mul_nonneg (mul_nonneg hr.le hs'.le) h'
    have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hu.le
    linarith
  exact ⟨hr,hs',ht,hu⟩

/-- Uniform coefficient bounds imply that no root lies outside [-N,N]. -/
private theorem cube_bounds (N m h z : ℝ) (hN : 0 ≤ N) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hmN : 2*m ≤ N^2) (hhN : 2*h ≤ N^3) (hz : z^3-m*z-h=0) : (abs z) ≤ N := by
  by_contra hn
  have hlt : N < (abs z) := lt_of_not_ge hn
  have hpos : 0 < (abs z) := lt_of_le_of_lt hN hlt
  have hsq : N^2 < (abs z)^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (abs z)+N by linarith)]
  have hcub : N^3 < (abs z)^3 := by
    have hh' := mul_pos (sub_pos.mpr hlt) (show 0 < (abs z)^2+(abs z)*N+N^2 by positivity)
    nlinarith only [hh']
  have h1 : 2*m*(abs z) < (abs z)^3 := by nlinarith only [mul_pos (show 0 < (abs z)^2-2*m by linarith) hpos]
  have h2 : 2*h < (abs z)^3 := lt_of_le_of_lt hhN hcub
  have h3 : (abs z)^3 ≤ m*(abs z)+h := by
    have he : z^3=m*z+h := by linarith
    calc
      (abs z)^3 = |z^3| := by rw [abs_pow]
      _ = |m*z+h| := by rw [he]
      _ ≤ |m*z|+|h| := abs_add_le _ _
      _ = m*(abs z)+h := by rw [abs_mul,abs_of_nonneg hm,abs_of_nonneg hh]
  linarith

private theorem fourth_bounds (N m h c z : ℝ) (hN : 0 ≤ N) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hc : 0≤c) (hmN : 2*m ≤ N^2) (hhN : 2*h ≤ N^3)
    (hz : z^4-m*z^2-h*z+c=0) : (abs z) ≤ N := by
  by_contra hn
  have hlt : N < (abs z) := lt_of_not_ge hn
  have hpos : 0 < (abs z) := lt_of_le_of_lt hN hlt
  have hsq : N^2 < (abs z)^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (abs z)+N by linarith)]
  have hcub : N^3 < (abs z)^3 := by
    have hh' := mul_pos (sub_pos.mpr hlt) (show 0 < (abs z)^2+(abs z)*N+N^2 by positivity)
    nlinarith only [hh']
  have h1 : 2*m*(abs z)^2 < (abs z)^4 := by nlinarith only [mul_pos (show 0 < (abs z)^2-2*m by linarith) (sq_pos_of_pos hpos)]
  have h2 : 2*h*(abs z) < (abs z)^4 := by nlinarith only [mul_pos (show 0 < (abs z)^3-2*h by linarith) hpos]
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self z) hh
  have he : (abs z)^2=z^2 := sq_abs z
  have hpow : (abs z)^4=z^4 := by
    rw [show (abs z)^4=((abs z)^2)^2 by ring,he]; ring
  rw [he,hpow] at h1
  rw [hpow] at h2
  nlinarith only [h1,h2,h3,hz,hc]

private theorem abc_bound (N a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hN : a+b+c ≤ N) : 4*a*b*c ≤ N^3 := by
  have hN0 : 0 ≤ N := by linarith
  have h1 : 4*a*b≤(a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : (a+b)^2 ≤ N^2 := by nlinarith [mul_nonneg (show 0 ≤ N-(a+b) by linarith) (show 0 ≤ N+a+b by linarith)]
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hc
  have h4 := mul_le_mul_of_nonneg_left (show c ≤ N by linarith) (sq_nonneg N)
  nlinarith only [h3,h4]

private theorem root_mem_eval (xs : List ℝ) (z : ℝ) (hz : z∈xs) :
    (rootProduct xs).eval z=0 := by
  induction xs with
  | nil => simp at hz
  | cons a xs ih =>
    rcases List.mem_cons.mp hz with he|he
    · subst z; simp [rootProduct]
    · simp only [rootProduct,List.map_cons,List.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
      change (z-a)*(rootProduct xs).eval z=0
      rw [ih he,mul_zero]

/-- Root bound for each of the three graph templates, without any numerical solver. -/
theorem roots_bound (n : Nat) (s : Shape) (hs : s.valid n) (rs : List ℝ)
    (hr : RootsOf s.poly rs) : ∀ z∈rs, (abs z)≤(3*n : Nat) := by
  intro z hz
  have hroot := root_mem_eval rs z hz
  rw [hr.2.2] at hroot
  let N : ℝ := (3*n : Nat)
  change (abs z) ≤ N
  cases s with
  | tri a b c =>
    rcases hs with ⟨ha,hb,hc,hs,_,_⟩
    have hsum : (a:ℝ)+b+c=N := by dsimp [N]; exact_mod_cast hs
    have hM : 2*((a:ℝ)*b+a*c+b*c) ≤ N^2 := by nlinarith only [congrArg (fun x:ℝ=>x^2) hsum,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (c:ℝ)]
    have hC := abc_bound N a b c (by positivity) (by positivity) (by positivity) hsum.le
    change (intPoly (Cert.tri a b c)).eval z=0 at hroot
    rw [tri_poly] at hroot
    simp at hroot
    apply cube_bounds N ((a:ℝ)*b+a*c+b*c) (2*(a:ℝ)*b*c) z (by positivity) (by positivity) (by positivity) hM (by linarith) hroot
  | paw a b c d =>
    rcases hs with ⟨ha,hb,hc,hd,hs,_⟩
    have hsum : (a:ℝ)+b+c+d=N := by dsimp [N]; exact_mod_cast hs
    have hM : 2*((a:ℝ)*b+a*c+b*c+a*d) ≤ N^2 := by
      nlinarith only [congrArg (fun x:ℝ=>x^2) hsum,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (c:ℝ),sq_nonneg (d:ℝ),show 0≤(b:ℝ)*d by positivity,show 0≤(c:ℝ)*d by positivity]
    have hC := abc_bound N a b c (by positivity) (by positivity) (by positivity) (by linarith [show 0≤(d:ℝ) by positivity])
    change (intPoly (Cert.paw a b c d)).eval z=0 at hroot
    rw [paw_poly] at hroot
    simp at hroot
    exact fourth_bounds N _ _ _ z (by positivity) (by positivity) (by positivity) (by positivity) hM (by linarith) hroot
  | bull a b c d e =>
    rcases hs with ⟨ha,hb,hc,hd,he,hs,_⟩
    have hsum : (a:ℝ)+b+c+d+e=N := by dsimp [N]; exact_mod_cast hs
    have hM : 2*((a:ℝ)*b+a*c+b*c+a*d+b*e) ≤ N^2 := by
      nlinarith only [congrArg (fun x:ℝ=>x^2) hsum,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (c:ℝ),sq_nonneg (d:ℝ),sq_nonneg (e:ℝ),show 0≤(a:ℝ)*e by positivity,show 0≤(b:ℝ)*d by positivity,show 0≤(c:ℝ)*d by positivity,show 0≤(c:ℝ)*e by positivity,show 0≤(d:ℝ)*e by positivity]
    have hC := abc_bound N a b c (by positivity) (by positivity) (by positivity) (by linarith [show 0≤(d:ℝ) by positivity,show 0≤(e:ℝ) by positivity])
    change (intPoly (Cert.bull a b c d e)).eval z=0 at hroot
    rw [bull_poly] at hroot
    simp at hroot
    exact fourth_bounds N _ _ _ z (by positivity) (by positivity) (by positivity) (by positivity) hM (by linarith) hroot

/-- Sorted zero insertion preserves the polynomial when two negative roots remain. -/
private theorem product_append (xs ys : List ℝ) : rootProduct (xs++ys) = rootProduct xs*rootProduct ys := by simp [rootProduct]
private theorem product_zeros (k : Nat) : rootProduct (List.replicate k 0) = X^k := by simp [rootProduct]

theorem pad_three (n : Nat) (xs : List ℝ) (r t u : ℝ)
    (hlen : xs.length=3*n) (hord : xs.Pairwise (·≥·)) (hn : 3≤3*n)
    (hr : 0<r) (ht : t<0) (hu : u ≤ t)
    (hp : rootProduct xs = X^(3*n-3)*rootProduct [r,t,u]) :
    xs = [r]++List.replicate (3*n-3) 0++[t,u] := by
  apply ordered_roots_unique hord
  · simp [List.pairwise_append,List.pairwise_cons,List.mem_replicate,hr.le,ht.le,hu,show u≤0 by linarith,show t ≤ r by linarith,show u ≤ r by linarith] <;> intro x hx <;> rcases hx with ⟨_,rfl⟩|rfl|rfl <;> linarith
  · rw [hp,product_append,product_append,product_zeros]
    simp [rootProduct]; ring

theorem pad_four (n : Nat) (xs : List ℝ) (r s t u : ℝ)
    (hlen : xs.length=3*n) (hord : xs.Pairwise (·≥·)) (hn : 4≤3*n)
    (hr : 0<r) (hs : 0<s) (hrs : s ≤ r) (ht : t<0) (hu : u ≤ t)
    (hp : rootProduct xs = X^(3*n-4)*rootProduct [r,s,t,u]) :
    xs = [r,s]++List.replicate (3*n-4) 0++[t,u] := by
  apply ordered_roots_unique hord
  · simp [List.pairwise_append,List.pairwise_cons,List.mem_replicate,hr.le,hs.le,hrs,ht.le,hu,
      show u≤0 by linarith,show t ≤ r by linarith,show u ≤ r by linarith,show t≤s by linarith,show u≤s by linarith] <;> constructor <;> intro x hx <;> rcases hx with ⟨_,rfl⟩|rfl|rfl <;> linarith
  · rw [hp,product_append,product_append,product_zeros]
    simp [rootProduct]; ring

/-- Simultaneously return the padding identity and the reduced roots. -/
theorem shape_roots (n : Nat) (s : Shape) (hs : s.valid n) (A : Adj (3*n))
    (xs : List ℝ) (hx : IsSpectrum A xs) (hi : Iso A (s.graph (3*n))) :
    ∃ rs, RootsOf s.poly rs ∧ 3 ≤ rs.length ∧ (∀ r∈rs, |r|≤(3*n : Nat)) ∧
      ((∃ r t u : ℝ, rs=[r,t,u] ∧ xs=[r]++List.replicate (3*n-3) 0++[t,u]) ∨
       (∃ r v t u : ℝ, rs=[r,v,t,u] ∧ xs=[r,v]++List.replicate (3*n-4) 0++[t,u])) := by
  classical
  let rs := xs.filter fun x => decide (x≠0)
  have hr := strip_roots n s hs A xs hx hi
  have hlen : rs.length+1=s.poly.length := hr.1
  have hmin : 3 ≤ rs.length := by cases s <;> simp [Shape.poly,Cert.tri,Cert.paw,Cert.bull] at hlen <;> omega
  have hm := roots_bound n s hs rs hr
  have hp := strip_product xs
  rw [hx.1] at hp
  change rootProduct xs = X^(3*n-rs.length)*rootProduct rs at hp
  refine ⟨rs,hr,hmin,hm,?_⟩
  cases s with
  | tri a b c =>
    have hn3 : 3≤3*n := by simp [Shape.valid] at hs; omega
    rcases hs with ⟨ha,hb,hc,_,_,_⟩
    have hlen' : rs.length=3 := by simp [Shape.poly,Cert.tri] at hlen; omega
    have hex : ∃ r t u, rs=[r,t,u] := by
      rcases rs with _|⟨r,_|⟨t,_|⟨u,_|⟨v,vs⟩⟩⟩⟩ <;> simp at hlen' <;> try omega
      exact ⟨r,t,u,rfl⟩
    obtain ⟨r,t,u,he⟩ := hex
    have hpol := hr.2.2
    change rootProduct rs=intPoly (Cert.tri a b c) at hpol
    rw [he,tri_poly] at hpol
    obtain ⟨hsum,_,hprod⟩ := cubic_data _ _ _ _ _ hpol
    have hord := hr.2.1
    change rs.Pairwise (· ≥ ·) at hord
    rw [he] at hord
    simp [List.pairwise_cons] at hord
    obtain ⟨hrp,htp,hup⟩ := cubic_signs r t u (by tauto) (by tauto) hsum (by rw [hprod]; positivity)
    rw [he] at hp
    exact Or.inl ⟨r,t,u,he,pad_three n xs r t u hx.1 hx.2.1 hn3 hrp htp (by tauto) (by simpa using hp)⟩
  | paw a b c d =>
    have hn4 : 4≤3*n := by simp [Shape.valid] at hs; omega
    rcases hs with ⟨ha,hb,hc,hd,_,_⟩
    have hlen' : rs.length=4 := by simp [Shape.poly,Cert.paw] at hlen; omega
    have hex : ∃ r v t u, rs=[r,v,t,u] := by
      rcases rs with _|⟨r,_|⟨v,_|⟨t,_|⟨u,_|⟨w,ws⟩⟩⟩⟩⟩ <;> simp at hlen' <;> try omega
      exact ⟨r,v,t,u,rfl⟩
    obtain ⟨r,v,t,u,he⟩ := hex
    have hpol := hr.2.2
    change rootProduct rs=intPoly (Cert.paw a b c d) at hpol
    rw [he,paw_poly] at hpol
    obtain ⟨hsum,_,hprod⟩ := quartic_data _ _ _ _ _ _ _ hpol
    have hord := hr.2.1
    change rs.Pairwise (· ≥ ·) at hord
    rw [he] at hord
    simp [List.pairwise_cons] at hord
    obtain ⟨hrp,hvp,htp,hup⟩ := quartic_signs r v t u (by tauto) (by tauto) (by tauto) hsum (by rw [hprod]; positivity)
    rw [he] at hp
    exact Or.inr ⟨r,v,t,u,he,pad_four n xs r v t u hx.1 hx.2.1 hn4 hrp hvp (by tauto) htp (by tauto) (by simpa using hp)⟩
  | bull a b c d e =>
    have hn4 : 4≤3*n := by simp [Shape.valid] at hs; omega
    rcases hs with ⟨ha,hb,hc,hd,he,_,_⟩
    have hlen' : rs.length=4 := by simp [Shape.poly,Cert.bull] at hlen; omega
    have hex : ∃ r v t u, rs=[r,v,t,u] := by
      rcases rs with _|⟨r,_|⟨v,_|⟨t,_|⟨u,_|⟨w,ws⟩⟩⟩⟩⟩ <;> simp at hlen' <;> try omega
      exact ⟨r,v,t,u,rfl⟩
    obtain ⟨r,v,t,u,heq⟩ := hex
    have hpol := hr.2.2
    change rootProduct rs=intPoly (Cert.bull a b c d e) at hpol
    rw [heq,bull_poly] at hpol
    obtain ⟨hsum,_,hprod⟩ := quartic_data _ _ _ _ _ _ _ hpol
    have hord := hr.2.1
    change rs.Pairwise (· ≥ ·) at hord
    rw [heq] at hord
    simp [List.pairwise_cons] at hord
    obtain ⟨hrp,hvp,htp,hup⟩ := quartic_signs r v t u (by tauto) (by tauto) (by tauto) hsum (by rw [hprod]; positivity)
    rw [heq] at hp
    exact Or.inr ⟨r,v,t,u,heq,pad_four n xs r v t u hx.1 hx.2.1 hn4 hrp hvp (by tauto) htp (by tauto) (by simpa using hp)⟩

end Conjecture20.ShapeQuotient
