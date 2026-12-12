import MultipartiteRigidityLean.UniformIncidence
import MultipartiteRigidityLean.TemplateRecovery

namespace MultipartiteRigidityLean
open scoped BigOperators

/-- The structural stability theorem of §2, with the same input and
template conclusion as in the manuscript. -/
theorem uniform_stability : UniformStabilityStatement := by
  classical
  intro r hr D hD
  obtain ⟨L,hLt⟩ := exists_nat_gt (max (64*D) (2*D*(D+4)))
  have hL : 64*D < (L:ℝ) := (le_max_left _ _).trans_lt hLt
  have hbig : 2*D*(D+4) < (L:ℝ) := (le_max_right _ _).trans_lt hLt
  have hl : 0 < L := by
    have hh : (0:ℝ) < L := by linarith only [hL,hD]
    exact_mod_cast hh
  obtain ⟨R,n₀,hcount⟩ := exact_core_count_of_distance hr hl hD.le hL
  let E : ℕ := 2^R*(L-1)
  let K : ℝ := D*r + D^2/2 + r*(E:ℝ)
  let H : ℝ := 2*K/((r:ℝ)-1)
  let C₀ : ℝ := H+((r:ℝ)-1)*(H+((r:ℝ)-1)*(2*D+D^2)+2*K+H*(2*K+1))
  obtain ⟨C,hC⟩ := exists_nat_gt (max H C₀)
  refine ⟨C,max 1 n₀,?_⟩
  intro n hn A hA xs ys hx hy hd
  have hn0 := (le_max_right 1 n₀).trans hn
  have hn1 := (le_max_left 1 n₀).trans hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hrR : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  obtain ⟨hf,he,hparts⟩ := hcount n hn0 A hA xs ys hx hy hd
  obtain ⟨c,hc,hlarge,hcore,hiso,hsat⟩ := core_labels_saturated A hA hf hparts
  have hE := balanced_distance_energy (show 0 < r by omega) (show 0 < n by omega) A hx hy hd
  have hinc : ∀ x v w i, c x = none → c v = some i → c w = some i → A x v = A x w :=
    uniform_incidence_of_large_classes (show 1 < r by omega) A hA hx hD hL hbig hE
      c hc hlarge hcore hsat
  obtain ⟨hExt,hSq⟩ := core_mass_and_square_bounds hr hn1 A hA hx hy hD.le hd
    (smallVertices A L) c hcore hiso
  have he' : ((smallVertices A L).card : ℝ) ≤ E := by exact_mod_cast he
  have hK : D*r + D^2/2 + r*((smallVertices A L).card : ℝ) ≤ K := by
    dsimp [K]
    gcongr
  have hH' : (Nat.card {v // c v = none} : ℝ) ≤ H := by
    apply hExt.trans
    dsimp [H]
    gcongr <;> linarith only [hrR]
  have hMiss := hH'
  rw [outsideCount_eq,Fintype.card_fin,Nat.cast_mul] at hMiss
  have hMass := (coreMass_le c).2
  rw [Fintype.card_fin,Nat.cast_mul] at hMass
  have hlow' := balanced_distance_eig_lower (show 0 < r by omega) (show 0 < n by omega) A hx hy hD.le hd
  have hlow : ∀ x ∈ xs, -((n:ℝ)+D) ≤ x := by
    intro x hx'
    linarith only [hlow' x hx']
  have hbound : ∀ i, |partMass c i - (n:ℝ)| ≤ C₀ := by
    apply uniform_offsets_of_pair_bound hr hnR hD.le
      (show 0 ≤ H by
        dsimp [H]
        apply div_nonneg _ (sub_nonneg.mpr hrR.le)
        dsimp [K]
        positivity)
      (show 0 ≤ K by dsimp [K]; positivity) (partMass c) (sub_nonneg.mpr hMass) hMiss
    · exact hSq.trans (by gcongr)
    · intro i j hij
      apply core_pair_product_le A hA hx (show 0 ≤ (n:ℝ)+D by positivity)
        hlow c hcore hij (hc i) (hc j)
  exact template_of_uniform_core A hA c hc hcore hinc
    (hH'.trans ((le_max_left _ _).trans hC.le))
    (fun i => (hbound i).trans ((le_max_right _ _).trans hC.le))

end MultipartiteRigidityLean
