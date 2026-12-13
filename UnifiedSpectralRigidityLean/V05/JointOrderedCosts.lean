import UnifiedSpectralRigidityLean.V05.JointSpareInterval

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section

/-- Two distinct roots determine a monic quadratic. -/
theorem monic_quadratic_roots (A B x y : ℝ) (hxy : x≠y)
    (hx : x^2+A*x+B=0) (hy : y^2+A*y+B=0) :
    rootProduct [x,y] = X^2+C A*X+C B := by
  have h : (x-y)*(x+y+A)=0 := by linear_combination hx-hy
  have ha : A=-(x+y) := by
    have hh := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hb : B=x*y := by rw [ha] at hx; nlinarith only [hx]
  rw [ha,hb]
  simp [rootProduct,map_add,map_neg,map_mul] <;> ring

/-- Three distinct roots determine a monic cubic. The proof uses only the
three evaluation identities; no root approximation is assumed. -/
theorem monic_cubic_roots (A B D x y z : ℝ) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : x^3+A*x^2+B*x+D=0) (hy : y^3+A*y^2+B*y+D=0)
    (hz : z^3+A*z^2+B*z+D=0) :
    rootProduct [x,y,z] = X^3+C A*X^2+C B*X+C D := by
  have h₁ : (x-y)*(x^2+x*y+y^2+A*(x+y)+B)=0 := by linear_combination hx-hy
  have h₂ : (x-z)*(x^2+x*z+z^2+A*(x+z)+B)=0 := by linear_combination hx-hz
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hxz)
  have h₅ : (y-z)*(x+y+z+A)=0 := by linear_combination h₃-h₄
  have ha : A=-(x+y+z) := by
    have hh := (mul_eq_zero.mp h₅).resolve_left (sub_ne_zero.mpr hyz)
    linarith
  have hb : B=x*y+x*z+y*z := by rw [ha] at h₃; nlinarith only [h₃]
  have hd : D=-(x*y*z) := by rw [ha,hb] at hx; linear_combination hx
  rw [ha,hb,hd]
  simp [rootProduct,map_add,map_neg,map_mul] <;> ring

/-- Sorting inside a reference cluster does not change the cost. This
handles ties and roots lying on either side of the repeated -n eigenvalue. -/
theorem cost_from_three_clusters {V : Type} [Fintype V] [DecidableEq V]
    {r n : ℕ} (hr : 0<r) (hn : 0<n) (G : Adj V) (xs ys : List ℝ)
    (hx : IsSpectrum G xs) (hy : IsSpectrum (balanced r n) ys)
    (a : ℝ) (m d : List ℝ)
    (hm : m.length=r*n-r) (hd : d.length=r-1)
    (htop : ∀ x ∈ m++d, x≤a) (hsep : ∀ x ∈ m, ∀ y ∈ d, y≤x)
    (hp : rootProduct (a::(m++d))=(matrix G).charpoly) :
    sqL2 xs ys = (a-(((r:ℝ)-1)*(n:ℝ)))^2+
      (m.map (fun x => x^2)).sum+(d.map (fun x => (x+(n:ℝ))^2)).sum := by
  let m' := m.insertionSort (· ≥ ·)
  let d' := d.insertionSort (· ≥ ·)
  have hmp : m'.Perm m := List.perm_insertionSort _ _
  have hdp : d'.Perm d := List.perm_insertionSort _ _
  have hsorted : (a::(m'++d')).Pairwise (· ≥ ·) := by
    apply List.pairwise_cons.2
    refine ⟨?_,List.pairwise_append.2 ⟨List.sorted_insertionSort _ _,List.sorted_insertionSort _ _,?_⟩⟩
    · intro x hx'
      apply htop x
      rcases List.mem_append.mp hx' with h|h
      · exact List.mem_append_left _ (hmp.mem_iff.mp h)
      · exact List.mem_append_right _ (hdp.mem_iff.mp h)
    · intro x hxm y hyd
      exact hsep x (hmp.mem_iff.mp hxm) y (hdp.mem_iff.mp hyd)
  have hprod : rootProduct (a::(m'++d')) = (matrix G).charpoly := by
    have hperm := List.Perm.cons a (hmp.append hdp)
    exact ((hperm.map (fun x => X-C x)).prod_eq).trans hp
  have hxs := ordered_roots_unique hx.2.1 hsorted (hx.2.2.trans hprod.symm)
  have hy' := balanced_spectrum hr hn
  have hys := ordered_roots_unique hy.2.1 hy'.2.1 (hy.2.2.trans hy'.2.2.symm)
  rw [hxs,hys]
  change spectralCost (fun x : ℝ => x^2) _ _ = _
  have h := cost_three_blocks (fun x : ℝ => x^2) a (((r:ℝ)-1)*(n:ℝ)) (-(n:ℝ)) m' d'
  rw [hmp.length_eq,hdp.length_eq,hm,hd] at h
  rw [(hmp.map (fun x : ℝ => x^2)).sum_eq,(hdp.map (fun x : ℝ => (x-(-(n:ℝ)))^2)).sum_eq] at h
  simpa only [balancedRoots,sub_neg_eq_add] using h

theorem normalized_root {s t z : ℝ} {k l : ℕ} (hs : s≠0) (ht : t≠0)
    (h : s^k*t^l*z=0) : z=0 :=
  (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht))

end
end UnifiedSpectralRigidityLean.V05
