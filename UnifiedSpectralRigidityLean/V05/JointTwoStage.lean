import UnifiedSpectralRigidityLean.V05.JointEntryCayley

/-! Combine the two actual scalar-gap rotations before applying Weyl.
All error bounds are in entries, so there is no matrix norm instance and
no loss from the original graph order. -/
namespace UnifiedSpectralRigidityLean.V05
open Matrix MultipartiteRigidityLean
open scoped Matrix BigOperators
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- In the aligned matrix, the (small) top-active entries may be discarded
separately. Here they have already been discarded. -/
def alignedTwoStage (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) : Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) ℝ :=
  diagonalBlocks (L • (1 : Matrix I I ℝ))
    (Matrix.fromBlocks ((-n) • (1 : Matrix J J ℝ)+D) R Rᵀ H) +
      offDiagonalBlocks (rightRow (J:=J) b)

def firstStage (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) : Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) ℝ :=
  diagonalBlocks (L • (1 : Matrix I I ℝ)+L⁻¹ • (b*bᵀ))
    (Matrix.fromBlocks ((-n) • (1 : Matrix J J ℝ)+D) R Rᵀ (H-L⁻¹ • (bᵀ*b)))

def secondStage (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) : Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) ℝ :=
  diagonalBlocks (L • (1 : Matrix I I ℝ)+L⁻¹ • (b*bᵀ))
    (diagonalBlocks ((-n) • (1 : Matrix J J ℝ)+D-n⁻¹ • (R*Rᵀ))
      (H-L⁻¹ • (bᵀ*b)+n⁻¹ • (Rᵀ*R)))

def stageError (N a b d : ℝ) : ℝ := N^3*(d+(5/4:ℝ)*N^2*a*b^2+(1/4:ℝ)*N^3*a*b^3)

theorem entry_joinRow {a : Matrix I J ℝ} {b : Matrix I K ℝ} {M : ℝ}
    (ha : EntryBound a M) (hb : EntryBound b M) : EntryBound (joinRow a b) M := by
  intro i j; cases j with | inl j => exact ha i j | inr j => exact hb i j

theorem entry_rightRow {b : Matrix I K ℝ} {M : ℝ} (hM : 0≤M) (hb : EntryBound b M) :
    EntryBound (rightRow (J:=J) b) M := entry_joinRow (EntryBound.zero M hM) hb

theorem diagonalBlocks_add (A B : Matrix I I ℝ) (C D : Matrix J J ℝ) :
    diagonalBlocks A C + diagonalBlocks B D = diagonalBlocks (A+B) (C+D) := by
  ext i j; cases i <;> cases j <;> simp [diagonalBlocks]

theorem diagonalBlocks_mul (A B : Matrix I I ℝ) (C D : Matrix J J ℝ) :
    diagonalBlocks A C * diagonalBlocks B D = diagonalBlocks (A*B) (C*D) := by
  simp [diagonalBlocks,Matrix.fromBlocks_multiply]

theorem diagonalBlocks_smul (a : ℝ) (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    a • diagonalBlocks A B = diagonalBlocks (a • A) (a • B) := by
  ext i j; cases i <;> cases j <;> simp [diagonalBlocks,Matrix.smul_apply]

theorem diagonalBlocks_commutator (A B : Matrix I I ℝ) (C D : Matrix J J ℝ) :
    commutator (diagonalBlocks A C) (diagonalBlocks B D) =
      diagonalBlocks (commutator A B) (commutator C D) := by
  unfold commutator
  rw [diagonalBlocks_mul,diagonalBlocks_mul]
  ext i j; cases i <;> cases j <;> simp [diagonalBlocks]

/-- First rotation: the defect contains bRᵀ/L and bH/L, but no -nI. -/
theorem first_stage_weyl (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) (hL : 0<L)
    (hD : Dᵀ=D) (hH : Hᵀ=H) (B V W : ℝ)
    (hB : 0≤B) (hV : 0≤V) (hW : 0≤W)
    (hb : EntryBound b B) (hR : EntryBound R V) (hH' : EntryBound H W)
    (hQ : (alignedTwoStage L n D b R H).IsHermitian)
    (hM : (firstStage L n D b R H).IsHermitian)
    (i : ℕ) (hi : i<Fintype.card (I ⊕ (J ⊕ K))) :
    |(orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hM)[i]!| ≤
      stageError (Fintype.card (I ⊕ (J ⊕ K)):ℝ) B (B/L)
        ((Fintype.card K:ℝ)*B*(V+W)/L) := by
  let P := (-n) • (1 : Matrix J J ℝ)+D
  let Y := Matrix.fromBlocks P R Rᵀ H
  let X₀ := diagonalBlocks (L • (1 : Matrix I I ℝ)) Y
  let C := rightRow (J:=J) b
  let X₁ := offDiagonalBlocks C
  let G := sylvesterGenerator (L⁻¹ • C)
  have hC : EntryBound C B := entry_rightRow hB hb
  have hG : EntryBound G (B/L) := by
    apply EntryBound.generator (by positivity)
    have h := hC.smul L⁻¹
    rw [abs_of_pos (inv_pos.mpr hL)] at h
    convert h using 1 <;> ring
  have hY : Yᵀ=Y := by
    simp [Y,P,Matrix.fromBlocks_transpose,Matrix.transpose_add,Matrix.transpose_smul,hD,hH]
  have hdef : commutator X₀ G+X₁ =
      offDiagonalBlocks (L⁻¹ • joinRow (b*Rᵀ) (b*H)) := by
    dsimp [X₀,G,X₁,C,Y]
    rw [sylvester_commutator _ _ _ (by simp) hY]
    have he := top_sparse_sylvester_defect L hL.ne' b P R H
    have he' : (L • (1:Matrix I I ℝ))*(L⁻¹ • rightRow (J:=J) b)-
        (L⁻¹ • rightRow (J:=J) b)*Matrix.fromBlocks P R Rᵀ H =
      rightRow (J:=J) b - L⁻¹ • joinRow (b*Rᵀ) (b*H) := by
      calc
        _ = ((L • (1:Matrix I I ℝ))*(L⁻¹ • rightRow (J:=J) b)-
            (L⁻¹ • rightRow (J:=J) b)*Matrix.fromBlocks P R Rᵀ H-rightRow (J:=J) b)+
            rightRow (J:=J) b := by abel
        _ = _ := by rw [he]; abel
    rw [he']
    ext a c; cases a <;> cases c <;>
      simp [offDiagonalBlocks,Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,
        Matrix.transpose_sub] <;> ring
  have h1 := EntryBound.mul hB hR.transpose hb
  have h2 := EntryBound.mul hB hH' hb
  have h3 : EntryBound (joinRow (b*Rᵀ) (b*H)) ((Fintype.card K:ℝ)*B*(V+W)) :=
    entry_joinRow (h1.mono (by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card K)) hB) hW]))
      (h2.mono (by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card K)) hB) hV]))
  have hd : EntryBound (commutator X₀ G+X₁) ((Fintype.card K:ℝ)*B*(V+W)/L) := by
    rw [hdef]
    apply EntryBound.offDiagonalBlocks (by positivity)
    have h := h3.smul L⁻¹
    rw [abs_of_pos (inv_pos.mpr hL)] at h
    convert h using 1 <;> ring
  have he : cayleyTarget X₀ X₁ G = firstStage L n D b R H :=
    top_sparse_correction L b P R H
  have hM' : (cayleyTarget X₀ X₁ G).IsHermitian := by rw [he]; exact hM
  have hw := entry_cayley_weyl X₀ X₁ G B (B/L) _ hB (by positivity) (by positivity)
    (sylvesterGenerator_skew _) (EntryBound.offDiagonalBlocks hB hC) hG hd hQ hM' i hi
  simpa only [he,stageError] using hw

/-- Second rotation: embed it in the full compressed matrix, fixing the
already separated top block. No reordering of eigenvalues is needed between
rotations. -/
theorem second_stage_weyl (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) (hn : 0<n)
    (hD : Dᵀ=D) (hH : Hᵀ=H) (A V W : ℝ)
    (hA : 0≤A) (hV : 0≤V) (hW : 0≤W)
    (hD' : EntryBound D A) (hR : EntryBound R V)
    (hH' : EntryBound (H-L⁻¹ • (bᵀ*b)) W)
    (hQ : (firstStage L n D b R H).IsHermitian)
    (hM : (secondStage L n D b R H).IsHermitian)
    (i : ℕ) (hi : i<Fintype.card (I ⊕ (J ⊕ K))) :
    |(orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hM)[i]!| ≤
      stageError (Fintype.card (I ⊕ (J ⊕ K)):ℝ) V (V/n)
        (((Fintype.card J:ℝ)*A*V+(Fintype.card K:ℝ)*V*W)/n) := by
  let Z := L • (1 : Matrix I I ℝ)+L⁻¹ • (b*bᵀ)
  let P := (-n) • (1 : Matrix J J ℝ)+D
  let Y := H-L⁻¹ • (bᵀ*b)
  let X₀ := diagonalBlocks Z (diagonalBlocks P Y)
  let X₁ := diagonalBlocks (0 : Matrix I I ℝ) (offDiagonalBlocks R)
  let g := sylvesterGenerator ((-n)⁻¹ • R)
  let G := diagonalBlocks (0 : Matrix I I ℝ) g
  have hsum : X₀+X₁=firstStage L n D b R H := by
    dsimp [X₀,X₁]; rw [diagonalBlocks_add,add_zero]
    ext i j; rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · rfl
    · cases i <;> cases j <;> simp [diagonalBlocks,offDiagonalBlocks,firstStage,P,Y,Z]
  have hP : Pᵀ=P := by simp [P,Matrix.transpose_add,Matrix.transpose_smul,hD]
  have hY : Yᵀ=Y := by simp [Y,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_mul,hH]
  have hg : gᵀ = -g := sylvesterGenerator_skew _
  have hG : Gᵀ = -G := by simp [G,diagonalBlocks,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg,hg]
  have hG' : EntryBound G (V/n) := by
    apply EntryBound.diagonalBlocks (by positivity) (EntryBound.zero _ (by positivity))
    apply EntryBound.generator (by positivity)
    have h := hR.smul (-n)⁻¹
    rw [abs_inv,abs_neg,abs_of_pos hn] at h
    convert h using 1 <;> ring
  have hX : EntryBound X₁ V := EntryBound.diagonalBlocks hV (EntryBound.zero _ hV)
    (EntryBound.offDiagonalBlocks hV hR)
  have hdef : commutator X₀ G+X₁ = diagonalBlocks (0 : Matrix I I ℝ)
      (offDiagonalBlocks (n⁻¹ • (D*R-R*Y))) := by
    dsimp [X₀,G,X₁,g]
    rw [diagonalBlocks_commutator,diagonalBlocks_add,sylvester_commutator _ _ _ hP hY]
    have h := scalar_gap_defect (-n) 0 D Y R (by linarith)
    simp only [sub_zero,zero_smul,zero_add] at h
    have h' : P*((-n)⁻¹ • R)-((-n)⁻¹ • R)*Y = R-n⁻¹ • (D*R-R*Y) := by
      have hh : P*((-n)⁻¹ • R)-((-n)⁻¹ • R)*Y-R =
          (-n)⁻¹ • (D*R-R*Y) := h
      calc
        _ = (P*((-n)⁻¹ • R)-((-n)⁻¹ • R)*Y-R)+R := by abel
        _ = _ := by rw [hh,inv_neg,neg_smul]; abel
    rw [h']
    ext i j; rcases i with i|i <;> rcases j with j|j
    · simp [commutator,diagonalBlocks]
    · simp [diagonalBlocks]
    · simp [diagonalBlocks]
    · cases i <;> cases j <;> simp [diagonalBlocks,offDiagonalBlocks,Matrix.add_apply,
        Matrix.neg_apply,Matrix.sub_apply,Matrix.transpose_sub] <;> ring
  have hd := (EntryBound.mul hA hR hD').sub (EntryBound.mul hV hH' hR)
  have hd' : EntryBound (commutator X₀ G+X₁)
      (((Fintype.card J:ℝ)*A*V+(Fintype.card K:ℝ)*V*W)/n) := by
    rw [hdef]
    apply EntryBound.diagonalBlocks (by positivity) (EntryBound.zero _ (by positivity))
    apply EntryBound.offDiagonalBlocks (by positivity)
    have h := hd.smul n⁻¹
    rw [abs_of_pos (inv_pos.mpr hn)] at h
    convert h using 1 <;> ring
  have he : cayleyTarget X₀ X₁ G = secondStage L n D b R H := by
    unfold cayleyTarget
    dsimp [X₀,X₁,G,g]
    rw [diagonalBlocks_commutator,diagonalBlocks_smul,diagonalBlocks_add]
    simp only [commutator,Matrix.zero_mul,sub_self,smul_zero,add_zero]
    -- The inner target is exactly sylvester_target with B=-R/n.
    change diagonalBlocks Z (cayleyTarget (diagonalBlocks P Y) (offDiagonalBlocks R)
      (sylvesterGenerator ((-n)⁻¹ • R))) = _
    rw [sylvester_target]
    ext i j; rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · rfl
    · cases i <;> cases j <;>
        simp [secondStage,diagonalBlocks,P,Y,Matrix.transpose_smul,Matrix.mul_smul,
          Matrix.smul_mul,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,inv_neg] <;> ring
  have hQ' : (X₀+X₁).IsHermitian := by rw [hsum]; exact hQ
  have hM' : (cayleyTarget X₀ X₁ G).IsHermitian := by rw [he]; exact hM
  have hw := entry_cayley_weyl X₀ X₁ G V (V/n) _ hV (by positivity) (by positivity)
    hG hX hG' hd' hQ' hM' i hi
  simpa only [hsum,he,stageError] using hw

/-- Both eliminations combined, with no reference to the rate of growth of
any leading diagonal block other than the explicit scalar denominators. -/
theorem two_stage_weyl (L n : ℝ) (D : Matrix J J ℝ) (b : Matrix I K ℝ)
    (R : Matrix J K ℝ) (H : Matrix K K ℝ) (hL : 0<L) (hn : 0<n)
    (hD : Dᵀ=D) (hH : Hᵀ=H) (A B V W W' : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hV : 0≤V) (hW : 0≤W) (hW' : 0≤W')
    (hDb : EntryBound D A) (hb : EntryBound b B) (hR : EntryBound R V)
    (hHb : EntryBound H W) (hHb' : EntryBound (H-L⁻¹ • (bᵀ*b)) W')
    (hQ : (alignedTwoStage L n D b R H).IsHermitian)
    (hM : (firstStage L n D b R H).IsHermitian)
    (hF : (secondStage L n D b R H).IsHermitian)
    (i : ℕ) (hi : i<Fintype.card (I ⊕ (J ⊕ K))) :
    |(orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hF)[i]!| ≤
      stageError (Fintype.card (I ⊕ (J ⊕ K)):ℝ) B (B/L)
        ((Fintype.card K:ℝ)*B*(V+W)/L) +
      stageError (Fintype.card (I ⊕ (J ⊕ K)):ℝ) V (V/n)
        (((Fintype.card J:ℝ)*A*V+(Fintype.card K:ℝ)*V*W')/n) := by
  have h₁ := first_stage_weyl L n D b R H hL hD hH B V W hB hV hW hb hR hHb hQ hM i hi
  have h₂ := second_stage_weyl L n D b R H hn hD hH A V W' hA hV hW' hDb hR hHb' hM hF i hi
  calc
    _ = |((orderedMatrixEigenvalues hQ)[i]!-(orderedMatrixEigenvalues hM)[i]!)+
        ((orderedMatrixEigenvalues hM)[i]!-(orderedMatrixEigenvalues hF)[i]!)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)

end
end UnifiedSpectralRigidityLean.V05
