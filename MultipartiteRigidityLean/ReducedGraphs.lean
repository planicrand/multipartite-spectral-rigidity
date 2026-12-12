import MultipartiteRigidityLean.ReducedOptimizer

namespace MultipartiteRigidityLean
open Matrix
open scoped Matrix BigOperators

def plainTemplate (r : ℕ) : Template r where
  offset _ := 0
  exc := 0
  offset_sum := by simp
  incidence _ _ := false
  exceptional _ _ := false
  exceptional_simple := ⟨fun _ _ => rfl,fun _ => rfl⟩

theorem template_eq_plain {r : ℕ} (T : Template r) (h0 : T.exc = 0)
    (hoff : ∀ a, T.offset a = 0) : T = plainTemplate r := by
  cases T with
  | mk off ex hsum C H hsimple =>
    dsimp at h0 hoff
    subst ex
    have hOff : off = fun _ => 0 := funext hoff
    have hC : C = fun _ _ => false := by funext a b; exact Fin.elim0 b
    have hH : H = fun _ _ => false := by funext a b; exact Fin.elim0 a
    subst off; subst C; subst H
    rfl

theorem template_eq_spare {r : ℕ} (T : Template r) (i : Fin r) (h1 : T.exc = 1)
    (hinc : ∀ a j, T.incidence a j = decide (a=i))
    (hoff : ∀ a, T.offset a = if a=i then -1 else 0) :
    T = spare r i := by
  cases T with
  | mk off ex hsum C H hsimple =>
    dsimp at h1 hinc hoff
    subst ex
    have hOff : off = fun a => if a=i then -1 else 0 := funext hoff
    have hC : C = fun a _ => decide (a=i) := by funext a j; exact hinc a j
    have hH : H = fun _ _ => false := by
      funext a b
      rw [Subsingleton.elim b a]
      exact hsimple.2 a
    subst off; subst C; subst H
    rfl

theorem plain_graph_iso {r n : ℕ} : Iso (graph (plainTemplate r) n) (balanced r n) := by
  let f : Vertices (plainTemplate r) n ≃ Fin r × Fin n := {
    toFun := fun v => match v with
      | .inl ⟨a,k⟩ => (a,finCongr (by simp [partSize,plainTemplate]) k)
      | .inr k => Fin.elim0 k
    invFun := fun p => .inl ⟨p.1,finCongr (by simp [partSize,plainTemplate]) p.2⟩
    left_inv := by rintro (⟨i,k⟩|k); congr; exact Fin.elim0 k
    right_inv := by rintro ⟨i,k⟩; congr }
  refine ⟨f,?_⟩
  rintro (⟨i,k⟩|k) (⟨a,b⟩|b)
  · rfl
  · exact Fin.elim0 b
  · exact Fin.elim0 k
  · exact Fin.elim0 k

theorem spare_centeredBlock_zero {r : ℕ} (i : Fin r) :
    centeredBlock (spare r i) = 0 := by
  have h : offsetDiagonal (spare r i) +
      incidenceReal (spare r i) * (incidenceReal (spare r i))ᵀ = 0 := by
    ext j k
    simp only [offsetDiagonal,Matrix.add_apply,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.transpose_apply,incidenceReal,spare,decide_eq_true_eq,Fin.sum_univ_one,
      Matrix.zero_apply]
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j; subst k; simp
    · have hjk : j≠k := by omega
      simp [hj,hk,hjk,Ne.symm hk]
    · have hjk : j≠k := by omega
      simp [hj,hk,hjk,Ne.symm hj]
    · by_cases hjk : j=k <;> simp [hj,hk,hjk,Ne.symm hk,Ne.symm hj]
  simp [centeredBlock,h]

theorem spare_top_and_small {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    topShift (spare r i) = -gap (r:ℝ) ∧
      smallBlock (spare r i) = gap (r:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hk (j : Fin (spare r i).exc) : columnWeight (spare r i) j = 1 := by
    simp [columnWeight,incidenceReal,spare]
  constructor
  · unfold topShift
    simp only [hk,topColumn_one hrR]
    change (∑ _ : Fin 1, -gap (r:ℝ)) = _
    simp
  · ext a b
    haveI : Subsingleton (Fin (spare r i).exc) := inferInstanceAs (Subsingleton (Fin 1))
    obtain rfl : b=a := Subsingleton.elim b a
    rw [smallBlock_diagonal,hk,schurDiag_one hrR]
    simp [Matrix.smul_apply]

theorem nuclearSum_zero {I : Type} [Fintype I] [DecidableEq I]
    (h : (0 : Matrix I I ℝ).IsHermitian) : nuclearSum h = 0 := by
  rw [nuclearSum,sum_matrix_eigenvalue_map]
  have hv : ∀ i, h.eigenvalues i = 0 := fun i => by
    rw [Matrix.IsHermitian.eigenvalues_eq]
    simp
  simp [hv]

theorem spare_limit_values {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    limitL1 (spare r i) = 2*gap (r:ℝ) ∧ limitSqL2 (spare r i) = 2*(gap (r:ℝ))^2 := by
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hpos := (gap_pos hrR).le
  obtain ⟨hz,hS⟩ := spare_top_and_small hr i
  have hz0 (B : Square r) (hB : B.IsHermitian) (h0 : B=0) : nuclearSum hB = 0 := by
    subst B
    exact nuclearSum_zero _
  have hn := hz0 _ (centeredBlock_hermitian (spare r i)) (spare_centeredBlock_zero i)
  let hsmall := (real_isHermitian_iff_transpose _).2 (smallBlock_transpose (spare r i))
  have hs : orderedMatrixEigenvalues hsmall = [gap (r:ℝ)] := by
    apply ordered_roots_unique (orderedMatrixEigenvalues_sorted _) (by simp)
    rw [orderedMatrixEigenvalues_charpoly,hS,charpoly_fin_one_smul]
    simp [rootProduct]
  constructor
  · unfold limitL1
    rw [hz,abs_neg,abs_of_nonneg hpos,hn]
    change gap (r:ℝ) + 0 + nuclearSum hsmall = _
    simp [nuclearSum,hs,abs_of_nonneg hpos]
    ring
  · rw [singleton_unit_limitSqL2 hr _ i rfl (by intros; rfl),spare_centeredBlock_zero]
    simp [frobeniusSq]

theorem spare_iso_swap {r n : ℕ} (i j : Fin r) : Iso (graph (spare r i) n) (graph (spare r j) n) := by
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left _ _
  have hb (a : Fin r) : e a = j ↔ a=i := by rw [← he]; exact e.injective.eq_iff
  have hs (a : Fin r) : partSize (spare r i) n a = partSize (spare r j) n (e a) := by
    simp only [partSize,spare,hb]
  let g : (Σ a : Fin r, Fin (partSize (spare r i) n a)) ≃ (Σ a : Fin r, Fin (partSize (spare r j) n a)) :=
    Equiv.sigmaCongr e (fun a => finCongr (hs a))
  let f : Vertices (spare r i) n ≃ Vertices (spare r j) n :=
    Equiv.sumCongr g (Equiv.refl (Fin 1))
  refine ⟨f,?_⟩
  rintro (⟨a,u⟩|u) (⟨b,v⟩|v)
  · change decide (a≠b) = decide (e a≠e b)
    simp [e.injective.eq_iff]
  · change decide (a=i) = decide (e a=j)
    simp only [hb]
  · change decide (b=i) = decide (e b=j)
    simp only [hb]
  · rfl

theorem spare_not_balanced {r n : ℕ} (hr : 3 ≤ r) (hn : 0 < n) (i : Fin r) :
    ¬ Iso (graph (spare r i) n) (balanced r n) := by
  classical
  let s : Finset (Fin r) := Finset.univ.erase i
  have hc : 1 < s.card := by
    simp [s,Finset.card_erase_of_mem]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.1 hc
  have hai : a≠i := (Finset.mem_erase.1 ha).1
  have hbi : b≠i := (Finset.mem_erase.1 hb).1
  let u : Vertices (spare r i) n := .inl ⟨a,⟨0,by simpa [partSize,spare,hai] using hn⟩⟩
  let v : Vertices (spare r i) n := .inl ⟨b,⟨0,by simpa [partSize,spare,hbi] using hn⟩⟩
  let j : Vertices (spare r i) n := .inr (0 : Fin 1)
  rintro ⟨e,he⟩
  have huv := he u v
  have huj := he u j
  have hvj := he v j
  simp [balanced,graph,u,v,j,spare,hab,hai,hbi] at huv huj hvj
  exact huv (huj.trans hvj.symm)

end MultipartiteRigidityLean
