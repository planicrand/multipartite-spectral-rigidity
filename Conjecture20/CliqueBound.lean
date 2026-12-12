import Conjecture20.Interlacing

/-! Weighted clique bound by merging nonadjacent vertices. No external
Motzkin--Straus axiom is needed. -/
namespace Conjecture20.CliqueBound
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 0

noncomputable def mass {N : Nat} (s : Finset (Fin N)) (x : Fin N → ℝ) : ℝ := ∑ i ∈ s, x i
noncomputable def energy {N : Nat} (A : Adj N) (s : Finset (Fin N)) (x : Fin N → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, adjMatrix A i j * x i * x j
noncomputable def degreeMass {N : Nat} (A : Adj N) (s : Finset (Fin N)) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ s, adjMatrix A i j * x j

def Clique {N : Nat} (A : Adj N) (s : Finset (Fin N)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j = true

private theorem energy_insert {N : Nat} (A : Adj N) (hA : IsSimple A)
    (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ s) (x : Fin N → ℝ) :
    energy A (insert i s) x = energy A s x + 2*x i*degreeMass A s x i := by
  classical
  have hs (j : Fin N) : adjMatrix A j i = adjMatrix A i j := by simp [adjMatrix,hA.1 j i]
  have hz : adjMatrix A i i = 0 := by simp [adjMatrix,hA.2]
  have hrow : (∑ j ∈ s, adjMatrix A i j*x i*x j) = x i*degreeMass A s x i := by
    unfold degreeMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hcol : (∑ j ∈ s, adjMatrix A j i*x j*x i) = x i*degreeMass A s x i := by
    unfold degreeMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j]
    ring
  calc
    energy A (insert i s) x = (∑ j ∈ s, adjMatrix A i j*x i*x j) +
        (∑ j ∈ s, adjMatrix A j i*x j*x i) + energy A s x := by
      unfold energy
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp_rw [Finset.sum_insert hi]
      rw [Finset.sum_add_distrib]
      simp [hz]
      ring
    _ = _ := by rw [hrow,hcol]; ring

private theorem mass_insert {N : Nat} (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ s) (x : Fin N → ℝ) :
    mass (insert i s) x = x i + mass s x := by simp [mass,Finset.sum_insert hi]

private theorem energy_congr {N : Nat} (A : Adj N) (s : Finset (Fin N)) (x y : Fin N → ℝ)
    (h : ∀ i∈s, x i=y i) : energy A s x=energy A s y := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h i hi,h j hj]

/-- Denominator-free Cauchy--Schwarz, by summing squared differences. -/
theorem mass_sq_le {N : Nat} (s : Finset (Fin N)) (x : Fin N → ℝ) :
    mass s x ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i)^2 := by
  first
  | have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
        (r := x) (f := fun _ => (1:ℝ)) (g := fun i => (x i)^2)
        (fun i hi => zero_le_one) (fun i hi => sq_nonneg _) (fun i hi => by simp)
    simpa [mass] using h
  |
    have he : (∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2) =
        2*((s.card : ℝ) * ∑ i ∈ s, (x i)^2 - mass s x^2) := by
      simp_rw [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      unfold mass
      ring
    have hnon : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2 :=
      Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => sq_nonneg _))
    linarith

private theorem clique_energy {N : Nat} (A : Adj N) (hA : IsSimple A)
    (s : Finset (Fin N)) (x : Fin N → ℝ) (hc : Clique A s) :
    energy A s x = mass s x^2 - ∑ i ∈ s, (x i)^2 := by
  unfold energy mass
  have hh (i : Fin N) (hi : i∈s) :
      (∑ j ∈ s, adjMatrix A i j * x i * x j) = x i * (∑ j ∈ s, x j) - x i^2 := by
    rw [Finset.mul_sum,← Finset.sum_erase_add _ (fun j => x i*x j) hi,
      ← Finset.sum_erase_add _ (fun j => adjMatrix A i j*x i*x j) hi]
    have hsum : (∑ j ∈ s.erase i, adjMatrix A i j*x i*x j) = ∑ j ∈ s.erase i, x i*x j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      simp [adjMatrix,hc i hi j hj'.2 (Ne.symm hj'.1)]
    rw [hsum]
    simp [adjMatrix,hA.2]
    ring
  rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- Transfer all mass at j to i, when i,j are nonadjacent and i has the
larger weighted degree. The new vector lives on s.erase j. -/
private theorem merge {N : Nat} (A : Adj N) (hA : IsSimple A)
    (s : Finset (Fin N)) (x : Fin N → ℝ) (i j : Fin N)
    (hi : i∈s) (hj : j∈s) (hne : i≠j) (had : A i j=false)
    (hx : ∀ v∈s, 0≤x v)
    (hd : degreeMass A s x j ≤ degreeMass A s x i) :
    ∃ y : Fin N → ℝ, (∀ v∈s.erase j, 0≤y v) ∧ mass (s.erase j) y = mass s x ∧
      energy A s x ≤ energy A (s.erase j) y := by
  classical
  let t := (s.erase j).erase i
  have hit : i∉t := by simp [t]
  have hjt : j∉t := by simp [t]
  have hi' : i∈s.erase j := Finset.mem_erase.mpr ⟨hne,hi⟩
  have he : insert i t = s.erase j := Finset.insert_erase hi'
  have he' : insert j (insert i t) = s := by rw [he,Finset.insert_erase hj]
  have hj' : j∉insert i t := by simp [Ne.symm hne,hjt]
  let y : Fin N → ℝ := fun v => if v=i then x i+x j else x v
  have hy (v : Fin N) (hv : v∈t) : y v=x v := by
    simp [y,(Finset.mem_erase.mp hv).1]
  have hyi : y i=x i+x j := by simp [y]
  have hmass : mass t y=mass t x := Finset.sum_congr rfl hy
  have henergy := energy_congr A t y x hy
  have hdeg (v : Fin N) : degreeMass A t y v=degreeMass A t x v := by
    unfold degreeMass
    apply Finset.sum_congr rfl
    intro k hk
    rw [hy k hk]
  have hzero : adjMatrix A i j=0 := by simp [adjMatrix,had]
  have hzero' : adjMatrix A j i=0 := by simp [adjMatrix,hA.1 j i,had]
  have hdii : degreeMass A s x i=degreeMass A t x i := by
    rw [← he']; simp [degreeMass,Finset.sum_insert hj',Finset.sum_insert hit,hzero,adjMatrix,hA.2,had]
  have hdjj : degreeMass A s x j=degreeMass A t x j := by
    rw [← he']; simp [degreeMass,Finset.sum_insert hj',Finset.sum_insert hit,hzero',adjMatrix,hA.2,hA.1 j i,had]
  have hdj : degreeMass A (insert i t) x j=degreeMass A t x j := by
    simp [degreeMass,Finset.sum_insert hit,hzero']
  refine ⟨y, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : v=i
    · subst v; rw [hyi]; exact add_nonneg (hx i hi) (hx j hj)
    · simp [y,h]; exact hx v (Finset.mem_erase.mp hv).2
  · rw [← he,← he',mass_insert _ _ hit,mass_insert _ _ hj',mass_insert _ _ hit,hyi,hmass]
    ring
  · rw [← he,← he',energy_insert A hA _ _ hj',energy_insert A hA _ _ hit,
      energy_insert A hA _ _ hit,henergy,hdeg,hyi,hdj]
    rw [hdii,hdjj] at hd
    nlinarith only [mul_nonneg (hx j hj) (sub_nonneg.mpr hd)]

/-- Motzkin--Straus inequality for arbitrary finite support and a supplied
clique-size upper bound. The proof shrinks the support, not the graph. -/
theorem weighted_bound {N : Nat} (A : Adj N) (hA : IsSimple A) (r : Nat) (hr : 0<r)
    (hcl : ∀ s : Finset (Fin N), Clique A s → s.card ≤ r)
    (s : Finset (Fin N)) (x : Fin N → ℝ) (hx : ∀ i∈s, 0≤x i) :
    (r : ℝ)*energy A s x ≤ ((r : ℝ)-1)*mass s x^2 := by
  classical
  induction s using Finset.strongInductionOn generalizing x
  rename_i s ih
  by_cases hc : Clique A s
  · have hcard : (s.card : ℝ) ≤ r := by exact_mod_cast hcl s hc
    have hsq := mass_sq_le s x
    have hnon : 0 ≤ ∑ i ∈ s, x i^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    rw [clique_energy A hA s x hc]
    nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr hcard) hnon]
  · unfold Clique at hc
    push_neg at hc
    obtain ⟨i,hi,j,hj,hne,had⟩ := hc
    have had' : A i j=false := by cases h : A i j <;> simp_all
    have hrr : (0:ℝ) ≤ r := by positivity
    by_cases hd : degreeMass A s x j ≤ degreeMass A s x i
    · obtain ⟨y,hy,hm,he⟩ := merge A hA s x i j hi hj hne had' hx hd
      have hrec := ih (s.erase j) (Finset.erase_ssubset hj) y hy
      rw [hm] at hrec
      exact (mul_le_mul_of_nonneg_left he hrr).trans hrec
    · obtain ⟨y,hy,hm,he⟩ := merge A hA s x j i hj hi (Ne.symm hne)
        ((hA.1 j i).trans had') hx (le_of_not_ge hd)
      have hrec := ih (s.erase i) (Finset.erase_ssubset hi) y hy
      rw [hm] at hrec
      exact (mul_le_mul_of_nonneg_left he hrr).trans hrec

/-- An actual eigenvector for an entry of the spectrum. -/
theorem eigenvector_of_mem {N : Nat} (A : Adj N) (hA : IsSimple A)
    (xs : List ℝ) (hs : IsSpectrum A xs) (l : ℝ) (hl : l∈xs) :
    ∃ v : Fin N → ℝ, v≠0 ∧ ∀ i, ∑ j : Fin N, adjMatrix A i j*v j = l*v i := by
  classical
  obtain ⟨U,d,hU,hUt,hAd,hp⟩ := spectrum_diagonal A hA xs hs
  have hm : l∈List.ofFn d := hp.mem_iff.mpr hl
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
  let v : Fin N → ℝ := fun i => U i j
  have hAU : adjMatrix A*U = U*diagonal d := by rw [hAd,Matrix.mul_assoc (U*diagonal d),hUt,Matrix.mul_one]
  refine ⟨v,?_,?_⟩
  · intro hz
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M j j) hUt
    have hv (i : Fin N) : U i j=0 := congrFun hz i
    simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,hv] at he
  · intro i
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) hAU
    simpa [v,Matrix.mul_apply,Matrix.diagonal_apply,hj,mul_comm] using he

/-- Positive eigenvalues are bounded by (r-1)/r times the number of
non-isolated vertices. Working on the nonzero support also handles isolates. -/
theorem eigen_bound {N : Nat} (A : Adj N) (hA : IsSimple A) (xs : List ℝ)
    (hs : IsSpectrum A xs) (l : ℝ) (hl : l∈xs) (hlp : 0<l)
    (r : Nat) (hr : 0<r) (hcl : ∀ s : Finset (Fin N), Clique A s → s.card≤r)
    (m : Nat) (hm : (Finset.univ.filter fun i : Fin N => ∃ j, A i j=true).card ≤ m) :
    (r : ℝ)*l ≤ ((r : ℝ)-1)*m := by
  classical
  obtain ⟨v,hv,he⟩ := eigenvector_of_mem A hA xs hs l hl
  let s : Finset (Fin N) := Finset.univ.filter fun i => v i≠0
  let w : Fin N → ℝ := fun i => |v i|
  have hsub : s ⊆ Finset.univ.filter fun i : Fin N => ∃ j, A i j=true := by
    intro i hi
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    by_contra hn
    push_neg at hn
    have hz (j : Fin N) : A i j=false := by cases h : A i j <;> simp_all
    have hh := he i
    have hz' : (∑ j : Fin N, adjMatrix A i j*v j)=0 := by simp [adjMatrix,hz]
    rw [hz'] at hh
    exact hi ((mul_eq_zero.mp hh.symm).resolve_left hlp.ne')
  have hcard : (s.card : ℝ) ≤ m := by exact_mod_cast (Finset.card_le_card hsub).trans hm
  have hnorm : 0 < ∑ i ∈ s, w i^2 := by
    obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
      by_contra hn; push_neg at hn; exact hv (funext hn)
    have his : i∈s := by simp [s,hi]
    exact (sq_pos_of_ne_zero (abs_ne_zero.mpr hi)).trans_le
      (Finset.single_le_sum (fun k hk => sq_nonneg (w k)) his)
  have hweighted := weighted_bound A hA r hr hcl s w (fun i hi => abs_nonneg _)
  have hmass := mass_sq_le s w
  have hq : l * (∑ i ∈ s, w i^2) ≤ energy A s w := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hrest : (∑ j ∈ s, adjMatrix A i j*v j) = ∑ j : Fin N, adjMatrix A i j*v j := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j hj hjs
      have hz : v j=0 := by simpa [s] using hjs
      simp [hz]
    have habs : l*w i ≤ ∑ j ∈ s, adjMatrix A i j*w j := by
      have hab := Finset.abs_sum_le_sum_abs (fun j => adjMatrix A i j*v j) s
      rw [hrest,he i,abs_mul,abs_of_pos hlp] at hab
      have hnon (j : Fin N) : |adjMatrix A i j| = adjMatrix A i j :=
        abs_of_nonneg (by by_cases h : A i j = true <;> simp [adjMatrix,h])
      simpa only [w,abs_mul,hnon] using hab
    have hsum : (∑ j ∈ s, adjMatrix A i j*w i*w j) = w i*(∑ j ∈ s, adjMatrix A i j*w j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
    rw [hsum]
    nlinarith only [mul_nonneg (abs_nonneg (v i)) (sub_nonneg.mpr habs)]
  have hr' : (0:ℝ) ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
  have h1 := mul_le_mul_of_nonneg_left hq (show (0:ℝ)≤r by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmass hr'
  have h3 := mul_le_mul_of_nonneg_right hcard hnorm.le
  have h4 := mul_le_mul_of_nonneg_left h3 hr'
  have h := h1.trans (hweighted.trans (h2.trans h4))
  have hh : ((r:ℝ)*l)*(∑ i ∈ s, w i^2) ≤ (((r:ℝ)-1)*m)*(∑ i ∈ s, w i^2) := by simpa [mul_assoc] using h
  exact le_of_mul_le_mul_right hh hnorm

end Conjecture20.CliqueBound
