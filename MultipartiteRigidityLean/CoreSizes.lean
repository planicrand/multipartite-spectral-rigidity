import MultipartiteRigidityLean.Scalar

/-! Quantitative core-size bounds once the spectral edge and product
estimates are supplied. This does not assume balanced parts. -/
namespace MultipartiteRigidityLean

open scoped BigOperators

/-- From the edge upper and lower bounds in the large-core lemma. -/
theorem missing_vertices_le {r n a K : ℝ}
    (hr : 1 < r) (hn : 0 < n) (ha : 0 ≤ a) (hrn : a ≤ r*n) (hK : 0 ≤ K)
    (hEdge : r*(r-1)*n^2/2 - K*n ≤ (r-1)*a^2/(2*r)) :
    r*n-a ≤ 2*K/(r-1) := by
  have hR : 0 < r := by linarith
  have hd : 0 < r-1 := by linarith
  have he : (r-1)*(r*n-a)*(r*n+a) ≤ 2*r*K*n := by
    have hb := (le_div_iff₀ (show 0 < 2*r by positivity)).mp hEdge
    nlinarith only [hb]
  have hf := mul_le_mul_of_nonneg_left (show r*n ≤ r*n+a by linarith)
    (mul_nonneg hd.le (sub_nonneg.mpr hrn))
  apply (le_div_iff₀ hd).mpr
  have hh : ((r*n-a)*(r-1)) * (r*n) ≤ (2*K) * (r*n) := by nlinarith only [he,hf]
  exact le_of_mul_le_mul_right hh (mul_pos hR hn)

theorem second_part_product_bound {r n v k h D : ℝ}
    (hr : 1 < r) (hn : 0 < n) (hk : 0 ≤ k)
    (hv : n-(h+k)/(r-1) ≤ v) (hp : (n+k)*v ≤ (n+D)^2) :
    (r-2)*k ≤ h + (r-1)*(2*D+D^2/n) + k*(k+h)/n := by
  have hR : 0 < r-1 := by linarith
  have hv' := (le_div_iff₀ hR).mp (show n-v ≤ (h+k)/(r-1) by linarith)
  have hh := mul_le_mul_of_nonneg_right hv' (show 0 ≤ n+k by linarith)
  have hh' := mul_le_mul_of_nonneg_left hp hR.le
  have H :
      ((r-2)*k)*n ≤ h*n + (r-1)*(2*D*n+D^2) + k*(k+h) := by
    nlinarith only [hh,hh']
  have hn0 := hn.ne'

  have hnum : (h*n+(r-1)*(2*D*n+D^2)+k*(k+h))/n =
      h + (r-1)*(2*D+D^2/n) + k*(k+h)/n := by
    field_simp [hn0] <;> ring
  rw [← hnum]
  exact (le_div_iff₀ hn).mpr H

/-- A uniform explicit bound for the excess of the largest part. -/
theorem bounded_largest_excess {r n k h H K D : ℝ}
    (hr : 3 ≤ r) (hn : 1 ≤ n) (hk : 0 ≤ k) (hH : 0 ≤ h) (hh : h ≤ H)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hSq : k^2 ≤ 2*K*n)
    (hprod : (r-2)*k ≤ h+(r-1)*(2*D+D^2/n)+k*(k+h)/n) :
    k ≤ H+(r-1)*(2*D+D^2)+2*K+H*(2*K+1) := by
  have hn' : 0 < n := by linarith
  have hk2 : k^2/n ≤ 2*K := (div_le_iff₀ hn').mpr hSq
  have hkn : k/n ≤ 2*K+1 := by
    have haux : k ≤ k^2+1 := by nlinarith [sq_nonneg (k-(1:ℝ)/2)]
    have hdiv := div_le_div_of_nonneg_right haux hn'.le
    have h1 : 1/n ≤ (1:ℝ) := (div_le_iff₀ hn').mpr (by linarith)
    rw [add_div] at hdiv
    linarith only [hdiv,hk2,h1]
  have hkh : k*(k+h)/n ≤ 2*K+H*(2*K+1) := by
    have hmul := mul_le_mul hh hkn (by positivity : 0 ≤ k/n) (by linarith : 0 ≤ H)
    have he : k*(k+h)/n = k^2/n+h*(k/n) := by ring
    rw [he]
    linarith only [hmul,hk2]
  have hd : D^2/n ≤ D^2 := by
    apply (div_le_iff₀ hn').mpr
    nlinarith only [mul_nonneg (sq_nonneg D) (show 0 ≤ n-1 by linarith)]
  have hbig := mul_le_mul_of_nonneg_left (add_le_add_left hd (2*D))
    (show 0 ≤ r-1 by linarith)
  have hk' : k ≤ (r-2)*k := by
    nlinarith only [mul_nonneg (show 0 ≤ r-3 by linarith) hk]
  linarith only [hk',hprod,hbig,hkh,hh]

end MultipartiteRigidityLean
