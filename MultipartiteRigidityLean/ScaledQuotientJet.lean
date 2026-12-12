import MultipartiteRigidityLean.ExponentialJet
import MultipartiteRigidityLean.BlockExpansion
import MultipartiteRigidityLean.ExactQuotient

namespace MultipartiteRigidityLean
open Filter
open scoped Topology Matrix

theorem QuadraticJet.const {J R : Type} [AddCommMonoid R] [Module ℝ R] [TopologicalSpace R]
    (l : Filter J) (t : J → ℝ) (a : R) :
    QuadraticJet l t (fun _ => a) a 0 0 :=
  ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall (by simp)⟩

theorem QuadraticJet.linear {J R : Type} [AddCommMonoid R] [Module ℝ R] [TopologicalSpace R]
    (l : Filter J) (t : J → ℝ) (b : R) :
    QuadraticJet l t (fun j => t j • b) 0 b 0 :=
  ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall (by simp)⟩

theorem QuadraticJet.square {J R : Type} [AddCommMonoid R] [Module ℝ R] [TopologicalSpace R]
    (l : Filter J) (t : J → ℝ) (c : R) :
    QuadraticJet l t (fun j => (t j)^2 • c) 0 0 c :=
  ⟨fun _ => c,tendsto_const_nhds,Eventually.of_forall (by simp)⟩

theorem QuadraticJet.congr {J R : Type} [Add R] [SMul ℝ R] [TopologicalSpace R]
    {l : Filter J} {t : J → ℝ} {f g : J → R} {a b c : R}
    (h : QuadraticJet l t f a b c) (he : f =ᶠ[l] g) :
    QuadraticJet l t g a b c := by
  obtain ⟨k,hk,hf⟩ := h
  exact ⟨k,hk,he.symm.trans hf⟩

/-- Finitely many entrywise quadratic expansions assemble into a matrix
quadratic expansion, in the canonical finite matrix topology. -/
theorem QuadraticJet.matrix_of_entry {J I K : Type} [Finite I] [Finite K]
    {l : Filter J} {t : J → ℝ} {f : J → Matrix I K ℝ} {A B C : Matrix I K ℝ}
    (h : ∀ i k, QuadraticJet l t (fun x => f x i k) (A i k) (B i k) (C i k)) :
    QuadraticJet l t f A B C := by
  classical
  choose g hg he using h
  let G (x : J) : Matrix I K ℝ := fun i k => g i k x
  refine ⟨G,tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hg i)),?_⟩
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  filter_upwards [hall] with x hx
  ext i k
  exact hx i k

end MultipartiteRigidityLean

namespace MultipartiteRigidityLean
open Filter
open scoped Matrix Topology

noncomputable def scaledRoot {r : ℕ} (T : Template r) (t : ℝ) (i : Fin r) : ℝ :=
  Real.sqrt (1+(T.offset i:ℝ)*t^2)

noncomputable def scaledTemplate {r : ℕ} (T : Template r) (t : ℝ) : Ambient r T.exc
  | .inl i, .inl j => leading r i j * scaledRoot T t i * scaledRoot T t j
  | .inl i, .inr j => scaledRoot T t i * (t * incidenceReal T i j)
  | .inr i, .inl j => scaledRoot T t j * (t * incidenceReal T j i)
  | .inr i, .inr j => t^2 * matrix T.exceptional i j

noncomputable def rawQuadraticBlock {r : ℕ} (T : Template r) : Ambient r T.exc :=
  Matrix.fromBlocks ((1/2:ℝ) • (offsetDiagonal T * leading r + leading r * offsetDiagonal T))
    0 0 (matrix T.exceptional)

theorem scaledTemplate_quadraticJet {r : ℕ} (T : Template r) :
    QuadraticJet (𝓝 (0:ℝ)) id (scaledTemplate T)
      (unperturbed r T.exc) (coupling (incidenceReal T)) (rawQuadraticBlock T) := by
  have ht : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
  have h (i : Fin r) := sqrt_quadraticJet (T.offset i : ℝ)
  apply QuadraticJet.matrix_of_entry
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hp := (((QuadraticJet.const (𝓝 (0:ℝ)) id (leading r i j)).mul (h i) ht).mul (h j) ht)
      convert hp using 1 <;>
        simp [scaledTemplate,scaledRoot,unperturbed,coupling,rawQuadraticBlock,offsetDiagonal,
          Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] <;> ring
    | inr j =>
      have hp := (h i).mul (QuadraticJet.linear (𝓝 (0:ℝ)) id (incidenceReal T i j)) ht
      simpa [scaledTemplate,scaledRoot,unperturbed,coupling,rawQuadraticBlock,smul_eq_mul] using hp
  | inr i =>
    cases j with
    | inl j =>
      have hp := (h j).mul (QuadraticJet.linear (𝓝 (0:ℝ)) id (incidenceReal T j i)) ht
      simpa [scaledTemplate,scaledRoot,unperturbed,coupling,rawQuadraticBlock,smul_eq_mul] using hp
    | inr j =>
      simpa [scaledTemplate,unperturbed,coupling,rawQuadraticBlock,smul_eq_mul] using
        (QuadraticJet.square (𝓝 (0:ℝ)) id (matrix T.exceptional i j))


noncomputable def rotatedScaledTemplate {r : ℕ} (T : Template r) (t : ℝ) : Ambient r T.exc :=
  NormedSpace.exp ℝ (t • (-generator (incidenceReal T))) * scaledTemplate T t *
    NormedSpace.exp ℝ (t • generator (incidenceReal T))

noncomputable def correctedBlock {r : ℕ} (T : Template r) : Ambient r T.exc :=
  rawQuadraticBlock T + (1/2:ℝ) • bracket (coupling (incidenceReal T)) (generator (incidenceReal T))

/-- First conjugation: the linear term cancels, with the required second
coefficient in the topology of the real square matrices. -/
theorem rotatedScaledTemplate_quadraticJet {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    QuadraticJet (𝓝 (0:ℝ)) id (rotatedScaledTemplate T) (unperturbed r T.exc) 0 (correctedBlock T) := by
  let A := unperturbed r T.exc
  let B := coupling (incidenceReal T)
  let C := rawQuadraticBlock T
  let K := generator (incidenceReal T)
  have hbr : bracket A K = -B := bracket_cancel hr _
  have hlin : A*K+(B-K*A) = 0 := by
    have h : A*K+(B-K*A) = bracket A K+B := by unfold bracket; abel
    rw [h,hbr,neg_add_cancel]
  have hquad : A*((1/2:ℝ) • K^2)+(B-K*A)*K+(C-K*B+((1/2:ℝ) • K^2)*A) =
      C+(1/2:ℝ) • bracket B K := by
    have hstep : A*((1/2:ℝ) • K^2)+(B-K*A)*K+(C-K*B+((1/2:ℝ) • K^2)*A) =
        C+bracket B K+(1/2:ℝ) • bracket (bracket A K) K := by
      simp only [bracket,pow_two,mul_sub,sub_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
        smul_sub,Matrix.mul_assoc]
      module
    rw [hstep,hbr]
    have hn : bracket (-B) K = -bracket B K := by
      simp only [bracket,neg_mul,mul_neg]; abel
    rw [hn]
    module
  have h := matrix_exp_conj_quadraticJet K A B C (scaledTemplate T) (scaledTemplate_quadraticJet T)
  rw [hlin,hquad] at h
  exact h

theorem tendsto_rotatedScaledTemplate_coefficient {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (rotatedScaledTemplate T t-unperturbed r T.exc))
      (𝓝[≠] 0) (𝓝 (correctedBlock T)) := by
  obtain ⟨k,hk,he⟩ := rotatedScaledTemplate_quadraticJet hr T
  have hq : QuadraticJet (𝓝[≠] (0:ℝ)) id (rotatedScaledTemplate T) (unperturbed r T.exc)
      0 (correctedBlock T) :=
    ⟨k,hk.mono_left nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds⟩
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), id t ≠ 0 := self_mem_nhdsWithin
  simpa only [id_eq,smul_zero,sub_zero] using hq.rescale hn


noncomputable def templateParam (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹

theorem templateParam_sq (n : ℕ) : (templateParam n)^2 = (n:ℝ)⁻¹ := by
  simp [templateParam,inv_pow,Real.sq_sqrt]

theorem scaledTemplate_exact {r n : ℕ} (T : Template r) (hn : 0 < n)
    (ha : ∀ i, 0 ≤ (n:ℤ)+T.offset i) :
    scaledTemplate T (templateParam n) = (templateParam n)^2 • exactQuotient T n := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hroot (i : Fin r) :
      scaledRoot T (templateParam n) i = templateParam n * Real.sqrt (partSize T n i : ℝ) := by
    have hsize : (partSize T n i:ℝ) = (n:ℝ)+(T.offset i:ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (ha i))
    have hfac : 1+(T.offset i:ℝ)*(n:ℝ)⁻¹ = (n:ℝ)⁻¹*((n:ℝ)+(T.offset i:ℝ)) := by
      field_simp
    rw [scaledRoot,templateParam_sq,hfac,Real.sqrt_mul (by positivity),Real.sqrt_inv,hsize]
    rfl
  rw [exactQuotient_blocks]
  ext i j
  cases i <;> cases j <;>
    simp [scaledTemplate,hroot,partDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem templateParam_tendsto : Tendsto templateParam atTop (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [(tendsto_atTop.mp hcast) (b^2)] with n hn
      exact Real.le_sqrt_of_sq_le hn
    exact tendsto_inv_atTop_zero.comp hs
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hh : templateParam n ≠ 0 := inv_ne_zero h.ne'
    exact hh

noncomputable def rotatedExactQuotient {r : ℕ} (T : Template r) (n : ℕ) : Ambient r T.exc :=
  NormedSpace.exp ℝ (templateParam n • (-generator (incidenceReal T))) * exactQuotient T n *
    NormedSpace.exp ℝ (templateParam n • generator (incidenceReal T))

/-- The first rotated *unscaled* quotient has its stated leading block
and a convergent bounded difference. -/
theorem rotatedExactQuotient_tendsto {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    Tendsto (fun n : ℕ => rotatedExactQuotient T n - (n:ℝ) • unperturbed r T.exc)
      atTop (𝓝 (correctedBlock T)) := by
  apply ((tendsto_rotatedScaledTemplate_coefficient hr T).comp templateParam_tendsto).congr'
  obtain ⟨n₀,hn₀⟩ := exists_positive_parts T
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ)] with n hn' hn
  have ha (i : Fin r) : 0 ≤ (n:ℤ)+T.offset i := by
    have hp := hn₀ n hn' i
    by_contra! hh
    simp [partSize, Int.toNat_of_nonpos hh.le] at hp
  have hε : (templateParam n)^2 ≠ 0 := by
    rw [templateParam_sq]
    exact inv_ne_zero (by exact_mod_cast hn.ne')
  change ((templateParam n)^2)⁻¹ •
      (rotatedScaledTemplate T (templateParam n) - unperturbed r T.exc) = _
  rw [rotatedScaledTemplate, scaledTemplate_exact T hn ha, Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_smul,inv_mul_cancel₀ hε,one_smul,templateParam_sq,inv_inv]
  rfl


theorem generator_skew {r h : ℕ} (C : Matrix (Fin r) (Fin h) ℝ) :
    (generator C)ᵀ = -generator C := by
  have hsym : (leadingInv r)ᵀ = leadingInv r := by
    ext i j
    simp [leadingInv,allOnes,Matrix.transpose_apply,Matrix.one_apply,eq_comm]
  unfold generator
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg]
  simp [Matrix.transpose_mul,hsym,Matrix.transpose_neg]

noncomputable def largeCorrection {r : ℕ} (T : Template r) : Square r :=
  (1/2:ℝ) • (offsetDiagonal T * leading r + leading r * offsetDiagonal T) +
  (1/2:ℝ) • (incidenceReal T * (incidenceReal T)ᵀ * leadingInv r +
    leadingInv r * incidenceReal T * (incidenceReal T)ᵀ)

theorem correctedBlock_eq_blocks {r : ℕ} (T : Template r) :
    correctedBlock T = Matrix.fromBlocks (largeCorrection T) 0 0 (smallBlock T) := by
  rw [correctedBlock,bracket_second]
  ext i j
  cases i <;> cases j <;>
    simp [rawQuadraticBlock,largeCorrection,smallBlock,Matrix.smul_apply,Matrix.mul_assoc,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul] <;> ring

/-- First rotation differs from the model block diagonal by a matrix
converging to zero, in its actual unscaled size. -/
theorem rotatedExactQuotient_block_error {r : ℕ} (hr : 2 ≤ r) (T : Template r) :
    Tendsto (fun n : ℕ => rotatedExactQuotient T n -
      Matrix.fromBlocks ((n:ℝ) • leading r + largeCorrection T) 0 0 (smallBlock T))
      atTop (𝓝 0) := by
  have h := (rotatedExactQuotient_tendsto hr T).sub (tendsto_const_nhds (x := correctedBlock T))
  simp only [sub_self] at h
  have hb (n : ℕ) : (n:ℝ) • unperturbed r T.exc + correctedBlock T =
      Matrix.fromBlocks ((n:ℝ) • leading r + largeCorrection T) 0 0 (smallBlock T) := by
    rw [correctedBlock_eq_blocks]
    ext i j
    cases i <;> cases j <;>
      simp [unperturbed,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  simpa only [sub_sub,hb] using h

end MultipartiteRigidityLean
