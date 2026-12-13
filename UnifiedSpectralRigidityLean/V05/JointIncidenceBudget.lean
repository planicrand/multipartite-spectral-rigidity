import UnifiedSpectralRigidityLean.V05.JointSizeBudget
import MultipartiteRigidityLean.SchurThreshold
import MultipartiteRigidityLean.CoreMass

/-! The quantitative minority bounds. The first lemma consumes an actual
three-column compression, so it does not require normalized columns or a
separate Schur-complement theorem. -/
namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix
open scoped BigOperators Matrix

/-- With unnormalized constant and centered-indicator columns, the squared
coupling c is itself the squared norm of the centered indicator. -/
theorem centered_incidence_budget {N r : ℕ} (G : Adj (Fin N)) (hG : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) {D p w c : ℝ} (hD : 0<D)
    (hE : exceptionalEnergy r xs≤D^2) (hp : 0<p) (hc : 0≤c)
    (hw : w^2≤2*p) (V : Matrix (Fin N) (Fin 3) ℝ)
    (hV : Vᵀ*(matrix G-D • 1)*V =
      (!![p,0,w;0,-D*c,c;w,c,-D] : Matrix (Fin 3) (Fin 3) ℝ)) :
    c≤D*(D+2) := by
  by_contra! hbad
  have hc' : 0<c := lt_of_le_of_lt (by positivity) hbad
  have hd : 0<D*c := mul_pos hD hc'
  have hw' : w^2/p≤2 := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hw)
  have hcrit : D+w^2/p < c^2/(D*c) := by
    have he : c^2/(D*c)=c/D := by field_simp [hD.ne',hc'.ne'] <;> ring
    rw [he]
    apply (lt_div_iff₀ hD).mpr
    have hmul := mul_le_mul_of_nonneg_right (add_le_add_left hw' D) hD.le
    nlinarith only [hmul,hbad]
  have ht := schur_tally G hG hx (q := D) V hp hd hcrit (by simpa only [neg_mul] using hV)
  have hle := positive_tally_le_one_of_energy hx.2.1 hD.le hE
  omega

/-- For a graph whose least eigenvalue is at least -n-D, the final
part-constant test has a positive semidefinite 2 by 2 shifted matrix.
The scalar determinant bound can be proved by a single test vector. -/
theorem two_by_two_psd_budget {a b d : ℝ} (hd : 0<d)
    (h : ∀ x y : ℝ, 0≤a*x^2+2*b*x*y+d*y^2) : b^2≤a*d := by
  have hh := h 1 (-b/d)
  have he : (a*(1:ℝ)^2+2*b*1*(-b/d)+d*(-b/d)^2)*d=a*d-b^2 := by
    field_simp [hd.ne'] <;> ring
  have hh' := mul_nonneg hh hd.le
  rw [he] at hh'
  linarith

/-- Sum the elementary minority inequality over parts, without an r factor. -/
theorem total_minority_le {I : Type} [Fintype I] (a u : I→ℝ)
    (ha : ∀ i, 0<a i) (hu : ∀ i, 0≤u i ∧ u i≤a i) :
    (∑ i, min (u i) (a i-u i))≤2*(∑ i, u i*(a i-u i)/a i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := minority_bound (D:=1) (q:=u i*(a i-u i)/a i-1) (ha i)
    (hu i).1 (hu i).2 (by ring_nf; exact le_rfl)
  linarith only [hi]

/-- A uniformly adjacent vertex cannot be adjacent to many parts and miss
many parts. This bound is uniform in the total number of parts. -/
theorem uniform_column_minorities {r n C k : ℕ} {D s w : ℝ}
    (hn : 2*C≤n) (hn' : 0<n) (hD : 0≤D) (hDn : D≤n) (hk : k≤r)
    (hs : 0<s) (hw : 0≤w ∧ w≤s)
    (hjoin : (k:ℝ)*((n:ℝ)-C)≤w)
    (hmiss : ((r-k:ℕ):ℝ)*((n:ℝ)-C)≤s-w)
    (hdet : w*(s-w)/s≤((C:ℝ)+D)*((n:ℝ)+D)) :
    ((min k (r-k):ℕ):ℝ)≤8*((C:ℝ)+D) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn'
  have hC : 2*(C:ℝ)≤n := by exact_mod_cast hn
  have hmin : ((min k (r-k):ℕ):ℝ)*((n:ℝ)-C) ≤ min w (s-w) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (show ((min k (r-k) : ℕ) : ℝ) ≤ (k:ℝ) by exact_mod_cast min_le_left k (r-k)) (show (0:ℝ) ≤ (n:ℝ)-C by linarith)).trans hjoin
    · exact (mul_le_mul_of_nonneg_right (show ((min k (r-k) : ℕ) : ℝ) ≤ ((r-k:ℕ):ℝ) by exact_mod_cast min_le_right k (r-k)) (show (0:ℝ) ≤ (n:ℝ)-C by linarith)).trans hmiss
  have hminor := minority_bound (D:=1) (q:=((C:ℝ)+D)*((n:ℝ)+D)-1) hs hw.1 hw.2
    (by linarith only [hdet])
  have hprod : ((C:ℝ)+D)*((n:ℝ)+D)≤2*((C:ℝ)+D)*n := by
    nlinarith only [mul_nonneg (show 0≤(C:ℝ)+D by positivity) (sub_nonneg.mpr hDn)]
  have hmin' : ((min k (r-k):ℕ):ℝ)*(n:ℝ)/2≤((min k (r-k):ℕ):ℝ)*((n:ℝ)-C) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (min k (r-k)) : (0:ℝ) ≤ min k (r-k)) (show 0≤(n:ℝ)-2*C by linarith)]
  have hbound : ((min k (r-k):ℕ):ℝ)*(n:ℝ)≤8*((C:ℝ)+D)*n := by
    nlinarith only [hmin,hminor,hprod,hmin']
  exact le_of_mul_le_mul_right hbound hnR

/-- The core is dense enough for the unnormalized Schur argument. -/
theorem core_schur_denominator {s a D : ℝ} (hs : 0<s) (hD : 0≤D)
    (h : a+D≤s/2) :
    0<s^2-a*s-D*s ∧ s^2≤2*(s^2-a*s-D*s) := by
  have hh := mul_nonneg (show 0≤s-2*(a+D) by linarith) hs.le
  constructor
  · nlinarith only [hh,sq_pos_of_pos hs]
  · nlinarith only [hh]

end UnifiedSpectralRigidityLean.V05
