import MultipartiteRigidityLean.ZeroSumDistance
import MultipartiteRigidityLean.Interlacing

namespace UnifiedSpectralRigidityLean
open MultipartiteRigidityLean Matrix
open scoped BigOperators

theorem adjacency_spectrum_sum_zero {N : ℕ} (G : Adj (Fin N)) (hs : IsSimple G)
    {xs : List ℝ} (hx : IsSpectrum G xs) : xs.sum = 0 := by
  obtain ⟨U,l,_,hUt,hm,hp⟩ := spectrum_diagonal G hs xs hx
  have ht : (matrix G).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, matrix, hs.2]
  rw [hm, Matrix.trace_mul_comm (U * Matrix.diagonal l), ← Matrix.mul_assoc, hUt,
    one_mul, Matrix.trace_diagonal, ← Fin.sum_ofFn, hp.sum_eq] at ht
  exact ht

private theorem zip_sub_sum (xs ys : List ℝ) (h : xs.length = ys.length) :
    (List.zipWith (·-·) xs ys).sum = xs.sum-ys.sum := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.sum_cons, ih ys h]
      ring

private theorem zip_sub_map (f : ℝ → ℝ) (xs ys : List ℝ) :
    (List.zipWith (·-·) xs ys).map f = List.zipWith (fun a b => f (a-b)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons _ ys => simp [ih ys]

theorem spectral_distances_trace_zero {N : ℕ} (G F : Adj (Fin N))
    (hG : IsSimple G) (hF : IsSimple F) {xs ys : List ℝ}
    (hx : IsSpectrum G xs) (hy : IsSpectrum F ys) :
    2 * sqL2 xs ys ≤ (l1 xs ys)^2 := by
  let d := List.zipWith (·-·) xs ys
  have hd : d.sum = 0 := by
    rw [zip_sub_sum xs ys (hx.1.trans hy.1.symm), adjacency_spectrum_sum_zero G hG hx,
      adjacency_spectrum_sum_zero F hF hy, sub_zero]
  let f : Fin d.length → ℝ := fun i => d[i]
  have hf : List.ofFn f = d := List.ofFn_getElem _
  have hz : ∑ i, f i = 0 := by rw [← Fin.sum_ofFn, hf, hd]
  have hw := zero_sum_sq_bound f hz
  rw [← Fin.sum_ofFn, ← Fin.sum_ofFn] at hw
  have hm (g : ℝ → ℝ) :
      List.ofFn (fun i => g (f i)) = List.zipWith (fun a b => g (a-b)) xs ys := by
    calc
      _ = (List.ofFn f).map g := (List.map_ofFn _ _).symm
      _ = _ := by rw [hf]; exact zip_sub_map g xs ys
  rw [hm (fun x : ℝ => x^2), hm abs] at hw
  exact hw

end UnifiedSpectralRigidityLean
