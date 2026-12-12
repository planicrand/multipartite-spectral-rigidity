import MultipartiteRigidityLean.CoreDensity
import MultipartiteRigidityLean.CoreSizes

namespace MultipartiteRigidityLean
open scoped BigOperators

noncomputable def partMass {V : Type} [Fintype V] {r : ℕ}
    (c : V → Option (Fin r)) (i : Fin r) : ℝ :=
  ∑ v, if c v = some i then 1 else 0

noncomputable def coreMass {V : Type} [Fintype V] {r : ℕ}
    (c : V → Option (Fin r)) : ℝ :=
  ∑ i, partMass c i

theorem coreMass_eq_sum {V : Type} [Fintype V] {r : ℕ} (c : V → Option (Fin r)) :
    coreMass c = ∑ v, if c v = none then (0:ℝ) else 1 := by
  classical
  unfold coreMass partMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  cases hc : c v with
  | none => simp
  | some i => simp [eq_comm]

theorem coreMass_le {V : Type} [Fintype V] {r : ℕ} (c : V → Option (Fin r)) :
    0 ≤ coreMass c ∧ coreMass c ≤ Fintype.card V := by
  classical
  rw [coreMass_eq_sum]
  constructor
  · apply Finset.sum_nonneg
    intro v _
    split <;> norm_num
  · calc
      _ ≤ ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum (fun v _ => by split <;> norm_num)
      _ = _ := by simp

theorem outsideCount_eq {V : Type} [Fintype V] {r : ℕ} (c : V → Option (Fin r)) :
    (Nat.card {v // c v = none} : ℝ) = Fintype.card V - coreMass c := by
  classical
  rw [coreMass_eq_sum, Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he : ((Finset.univ.filter fun v => c v = none).card : ℝ) =
      ∑ v, if c v = none then (1:ℝ) else 0 := by simp [Finset.sum_ite]
  rw [he,← show (∑ _ : V, (1:ℝ)) = Fintype.card V by simp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : c v = none <;> simp [hv]

/-- Retained isolated vertices contribute nothing to the edge count.
The main quadratic upper bound therefore involves only the active core. -/
theorem orderedEdges_le_of_core_labels {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (A : Adj V) (hA : IsSimple A) (E : Finset V) (c : V → Option (Fin r))
    (ha : ∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j))
    (hi : ∀ v w, v ∉ E → w ∉ E → c v = none → A v w = false) :
    orderedEdges A ≤ (coreMass c)^2 - ∑ i, (partMass c i)^2 +
      2*(E.card : ℝ)*(Fintype.card V : ℝ) := by
  classical
  let z (i : Fin r) (v : V) : ℝ := if c v = some i then 1 else 0
  let live (v : V) : ℝ := if c v = none then 0 else 1
  let del (v : V) : ℝ := if v ∈ E then 1 else 0
  let same (v w : V) : ℝ := ∑ i, z i v * z i w
  have hss : ∑ v, ∑ w, same v w = ∑ i, (partMass c i)^2 := by
    have hinner (v : V) : (∑ w, ∑ i, z i v * z i w) = ∑ i, z i v * partMass c i := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rfl
    simp_rw [same,hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← show partMass c i = ∑ v, z i v from rfl, pow_two]
  have hmass : ∑ v, live v = coreMass c := (coreMass_eq_sum c).symm
  have hdel : ∑ v, del v = (E.card : ℝ) := by simp [del,Finset.sum_ite]
  have hpoint (v w : V) : matrix A v w ≤ live v * live w - same v w + del v + del w := by
    cases hv : c v with
    | none =>
      have hsame : same v w = 0 := by simp [same,z,hv]
      by_cases hvE : v ∈ E
      · cases hb : A v w <;> norm_num [matrix,hb,live,hv,hsame,del,hvE] <;> split <;> norm_num
      · by_cases hwE : w ∈ E
        · cases hb : A v w <;> norm_num [matrix,hb,live,hv,hsame,del,hvE,hwE]
        · simp [matrix,hi v w hvE hwE hv,live,hv,hsame,del,hvE,hwE]
    | some i =>
      cases hw : c w with
      | none =>
        have hsame : same v w = 0 := by simp [same,z,hw]
        by_cases hwE : w ∈ E
        · cases hb : A v w <;> norm_num [matrix,hb,live,hw,hsame,del,hwE] <;> split <;> norm_num
        · by_cases hvE : v ∈ E
          · cases hb : A v w <;> norm_num [matrix,hb,live,hw,hsame,del,hvE,hwE]
          · simp [matrix,(hA.1 v w).trans (hi w v hwE hvE hw),live,hw,hsame,del,hvE,hwE]
      | some j =>
        have hd (v : V) : 0 ≤ del v := by unfold del; split <;> norm_num
        have hb : matrix A v w = live v * live w - same v w := by
          by_cases hij : i = j
          · subst j
            simp [matrix,ha v w i i hv hw,live,hv,hw,same,z,ite_mul,eq_comm]
          · simp [matrix,ha v w i j hv hw,live,hv,hw,same,z,ite_mul,eq_comm,hij,Ne.symm hij]
        linarith only [hb,hd v,hd w]
  unfold orderedEdges
  calc
    _ ≤ ∑ v, ∑ w, (live v * live w - same v w + del v + del w) :=
      Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hpoint v w))
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,hss,hdel]
      simp_rw [← Finset.mul_sum,hmass,← Finset.sum_mul]
      rw [hdel,hmass]
      ring


/-- The core edge bound, with edges counted twice. -/
theorem core_edge_capacity {V : Type} [Fintype V] {r : ℕ}
    (hr : 0 < r) (c : V → Option (Fin r)) :
    (coreMass c)^2 - ∑ i, (partMass c i)^2 ≤
      ((r:ℝ)-1)*(coreMass c)^2/r := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1:ℝ)) (partMass c)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  change (coreMass c)^2 ≤ (r:ℝ)*∑ i, (partMass c i)^2 at h
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  apply (le_div_iff₀ hrR).mpr
  nlinarith only [h]

/-- Core vertex deficit and squared part-size deviation before applying the
two-part interlacing estimate. The constants are uniform in the graph. -/
theorem core_mass_and_square_bounds {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (A : Adj (Fin (r*n))) (hA : IsSimple A) {xs ys : List ℝ}
    (hx : IsSpectrum A xs) (hy : IsSpectrum (balanced r n) ys)
    {D : ℝ} (hD : 0 ≤ D) (hd : sqL2 xs ys ≤ D^2)
    (E : Finset (Fin (r*n))) (c : Fin (r*n) → Option (Fin r))
    (ha : ∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j))
    (hi : ∀ v w, v ∉ E → w ∉ E → c v = none → A v w = false) :
    let K : ℝ := D*r + D^2/2 + r*(E.card : ℝ)
    (Nat.card {v // c v = none} : ℝ) ≤ 2*K/((r:ℝ)-1) ∧
    ∑ i, (partMass c i - (n:ℝ))^2 ≤ 2*K*n := by
  dsimp only
  let K : ℝ := D*r + D^2/2 + r*(E.card : ℝ)
  change _ ≤ 2*K/((r:ℝ)-1) ∧ _ ≤ 2*K*n
  have hr0 : 0 < r := by omega
  have hn0 : 0 < n := by omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha' := coreMass_le c
  rw [Fintype.card_fin, Nat.cast_mul] at ha'
  have hl := orderedEdges_lower_of_distance hr0 hn0 A hA hx hy hD hd
  have hu := orderedEdges_le_of_core_labels A hA E c ha hi
  rw [Fintype.card_fin, Nat.cast_mul] at hu
  have hD2 := mul_le_mul_of_nonneg_left hnR (sq_nonneg D)
  have hstrict : (r:ℝ)*((r:ℝ)-1)*n^2 - 2*K*n ≤
      (coreMass c)^2 - ∑ i, (partMass c i)^2 := by
    dsimp [K]
    nlinarith only [hl,hu,hD2]
  constructor
  · rw [outsideCount_eq,Fintype.card_fin,Nat.cast_mul]
    apply missing_vertices_le (by linarith only [hrR]) (by positivity) ha'.1 ha'.2 hK
    have hh := hstrict.trans (core_edge_capacity hr0 c)
    rw [show ((r:ℝ)-1)*(coreMass c)^2/(2*r) =
      (((r:ℝ)-1)*(coreMass c)^2/r)/2 by rw [div_div, mul_comm (r:ℝ) 2]]
    linarith only [hh]
  · have hsum : (∑ i, (partMass c i - (n:ℝ))^2) =
        (∑ i, (partMass c i)^2) - 2*(n:ℝ)*coreMass c + r*(n:ℝ)^2 := by
      have he (i : Fin r) : (partMass c i - (n:ℝ))^2 =
          (partMass c i)^2 - (2*(n:ℝ))*partMass c i + (n:ℝ)^2 := by ring
      simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp [coreMass,nsmul_eq_mul]
    rw [hsum]
    let d : ℝ := (r:ℝ)*n - coreMass c
    have hd' : 0 ≤ d := sub_nonneg.mpr ha'.2
    have hda : d ≤ (r:ℝ)*n := by dsimp [d]; linarith only [ha'.1]
    have hrn : (r:ℝ)*n ≤ 2*((r:ℝ)-1)*n := by
      have h := mul_nonneg (sub_nonneg.mpr hrR) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      nlinarith only [h]
    have hp := mul_le_mul_of_nonneg_left (hda.trans hrn) hd'
    dsimp [d] at hp
    nlinarith only [hstrict,hp]


/-- Structural core with exactly r nonempty parts, O(1) vertices outside
the core, and an O(n) sum-of-squares bound for the part-size deviations.
All constants depend only on r,D. -/
theorem uniform_core_mass_of_distance (r : ℕ) (hr : 3 ≤ r) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C K : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Adj (Fin (r*n))), IsSimple A →
      ∀ xs ys, IsSpectrum A xs → IsSpectrum (balanced r n) ys → sqL2 xs ys ≤ D^2 →
      ∃ c : Fin (r*n) → Option (Fin r),
        (∀ i, ∃ v, c v = some i) ∧
        (∀ v w i j, c v = some i → c w = some j → A v w = decide (i ≠ j)) ∧
        (Nat.card {v // c v = none} : ℝ) ≤ C ∧
        ∑ i, (partMass c i - (n:ℝ))^2 ≤ 2*K*n := by
  obtain ⟨L,hL⟩ := exists_nat_gt (64*D)
  have hlR : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have hl : 0 < L := by exact_mod_cast hlR
  obtain ⟨R,n₀,h⟩ := exact_core_labels_of_distance hr hl hD hL
  let e : ℕ := 2^R*(L-1)
  let K : ℝ := D*r + D^2/2 + r*(e:ℝ)
  refine ⟨2*K/((r:ℝ)-1),K,max 1 n₀,?_⟩
  intro n hn A hA xs ys hx hy hd
  have hn0 := (le_max_right 1 n₀).trans hn
  have hn1 := (le_max_left 1 n₀).trans hn
  obtain ⟨hrem,c,hc,_,ha,hi⟩ := h n hn0 A hA xs ys hx hy hd
  obtain ⟨h1,h2⟩ := core_mass_and_square_bounds hr hn1 A hA hx hy hD hd
    (smallVertices A L) c ha hi
  have he : ((smallVertices A L).card : ℝ) ≤ e := by exact_mod_cast hrem
  have hK : D*r + D^2/2 + r*((smallVertices A L).card : ℝ) ≤ K := by
    dsimp [K]
    gcongr
  have hrR : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  refine ⟨c,hc,ha, h1.trans ?_, h2.trans ?_⟩
  · gcongr <;> linarith only [hrR]
  · gcongr

end MultipartiteRigidityLean
