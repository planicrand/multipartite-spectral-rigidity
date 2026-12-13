import UnifiedSpectralRigidityLean.V05.JointComparisonTransfer

namespace UnifiedSpectralRigidityLean.V05
open MultipartiteRigidityLean
noncomputable section

private theorem root_in_bracket (f : ℝ → ℝ) (hf : Continuous f) (p e : ℝ)
    (he : 0 ≤ e) (hlo : f (p-e) < 0) (hhi : 0 < f (p+e)) :
    ∃ y : ℝ, f y = 0 ∧ |y-p| ≤ e := by
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc (show p-e ≤ p+e by linarith)
    (f := f) hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (p-e)) (f (p+e)) from ⟨hlo.le,hhi.le⟩)
  exact ⟨y,hz,abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

private theorem root_sq_error (x y e M : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hxy : |x-y| ≤ e) (hy : |y| ≤ M) : |x^2-y^2| ≤ e*(2*M+e) := by
  have hsum : |x+y| ≤ 2*M+e := by
    calc
      _ = |(x-y)+2*y| := by congr 1; ring
      _ ≤ |x-y|+|2*y| := abs_add_le _ _
      _ = |x-y|+2*|y| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by linarith
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  exact mul_le_mul hxy hsum (abs_nonneg _) he

theorem branch_exists_H0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_H0 s t y = 0 ∧ |y-branchP_H0 s t| ≤ branchE_H0 s t := by
  have hlo := branch_sign_H0_low hs ht hS hT
  have hhi := branch_sign_H0_high hs ht hS hT
  have he : 0 ≤ branchE_H0 s t := by unfold branchE_H0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_H0 s t y) := by
    unfold branchF_H0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_H0 s t y) hc
    (branchP_H0 s t) (branchE_H0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_H0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_H0 s t| ≤ branchE_H0 s t) :
    |((1)+y)^2-(branchD_H0 s t)^2| ≤ branchE_H0 s t*(2*branchM_H0 s t+branchE_H0 s t) := by
  have h1 := branch_bound_H0_lo hs ht hS hT
  have h2 := branch_bound_H0_hi hs ht hS hT
  have hM : |branchD_H0 s t| ≤ branchM_H0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_H0 s t := by unfold branchE_H0; positivity
  have heq : (1)+y-branchD_H0 s t = y-branchP_H0 s t := by
    unfold branchD_H0 branchP_H0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_H1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_H1 s t y = 0 ∧ |y-branchP_H1 s t| ≤ branchE_H1 s t := by
  have hlo := branch_sign_H1_low hs ht hS hT
  have hhi := branch_sign_H1_high hs ht hS hT
  have he : 0 ≤ branchE_H1 s t := by unfold branchE_H1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_H1 s t y) := by
    unfold branchF_H1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_H1 s t y) hc
    (branchP_H1 s t) (branchE_H1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_H1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_H1 s t| ≤ branchE_H1 s t) :
    |((0)+y)^2-(branchD_H1 s t)^2| ≤ branchE_H1 s t*(2*branchM_H1 s t+branchE_H1 s t) := by
  have h1 := branch_bound_H1_lo hs ht hS hT
  have h2 := branch_bound_H1_hi hs ht hS hT
  have hM : |branchD_H1 s t| ≤ branchM_H1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_H1 s t := by unfold branchE_H1; positivity
  have heq : (0)+y-branchD_H1 s t = y-branchP_H1 s t := by
    unfold branchD_H1 branchP_H1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_H2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_H2 s t y = 0 ∧ |y-branchP_H2 s t| ≤ branchE_H2 s t := by
  have hlo := branch_sign_H2_low hs ht hS hT
  have hhi := branch_sign_H2_high hs ht hS hT
  have he : 0 ≤ branchE_H2 s t := by unfold branchE_H2; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_H2 s t y) := by
    unfold branchF_H2; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_H2 s t y) hc
    (branchP_H2 s t) (branchE_H2 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_H2 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_H2 s t| ≤ branchE_H2 s t) :
    |((-1)+y)^2-(branchD_H2 s t)^2| ≤ branchE_H2 s t*(2*branchM_H2 s t+branchE_H2 s t) := by
  have h1 := branch_bound_H2_lo hs ht hS hT
  have h2 := branch_bound_H2_hi hs ht hS hT
  have hM : |branchD_H2 s t| ≤ branchM_H2 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_H2 s t := by unfold branchE_H2; positivity
  have heq : (-1)+y-branchD_H2 s t = y-branchP_H2 s t := by
    unfold branchD_H2 branchP_H2; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_A0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_A0 s t y = 0 ∧ |y-branchP_A0 s t| ≤ branchE_A0 s t := by
  have hlo := branch_sign_A0_low hs ht hS hT
  have hhi := branch_sign_A0_high hs ht hS hT
  have he : 0 ≤ branchE_A0 s t := by unfold branchE_A0; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_A0 s t y) := by
    unfold branchF_A0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_A0 s t y) hc
    (branchP_A0 s t) (branchE_A0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_A0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_A0 s t| ≤ branchE_A0 s t) :
    |((1)+y)^2-(branchD_A0 s t)^2| ≤ branchE_A0 s t*(2*branchM_A0 s t+branchE_A0 s t) := by
  have h1 := branch_bound_A0_lo hs ht hS hT
  have h2 := branch_bound_A0_hi hs ht hS hT
  have hM : |branchD_A0 s t| ≤ branchM_A0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_A0 s t := by unfold branchE_A0; positivity
  have heq : (1)+y-branchD_A0 s t = y-branchP_A0 s t := by
    unfold branchD_A0 branchP_A0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_A1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_A1 s t y = 0 ∧ |y-branchP_A1 s t| ≤ branchE_A1 s t := by
  have hlo := branch_sign_A1_low hs ht hS hT
  have hhi := branch_sign_A1_high hs ht hS hT
  have he : 0 ≤ branchE_A1 s t := by unfold branchE_A1; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_A1 s t y) := by
    unfold branchF_A1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_A1 s t y) hc
    (branchP_A1 s t) (branchE_A1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_A1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_A1 s t| ≤ branchE_A1 s t) :
    |((0)+y)^2-(branchD_A1 s t)^2| ≤ branchE_A1 s t*(2*branchM_A1 s t+branchE_A1 s t) := by
  have h1 := branch_bound_A1_lo hs ht hS hT
  have h2 := branch_bound_A1_hi hs ht hS hT
  have hM : |branchD_A1 s t| ≤ branchM_A1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_A1 s t := by unfold branchE_A1; positivity
  have heq : (0)+y-branchD_A1 s t = y-branchP_A1 s t := by
    unfold branchD_A1 branchP_A1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_B0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_B0 s t y = 0 ∧ |y-branchP_B0 s t| ≤ branchE_B0 s t := by
  have hlo := branch_sign_B0_low hs ht hS hT
  have hhi := branch_sign_B0_high hs ht hS hT
  have he : 0 ≤ branchE_B0 s t := by unfold branchE_B0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_B0 s t y) := by
    unfold branchF_B0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_B0 s t y) hc
    (branchP_B0 s t) (branchE_B0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_B0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_B0 s t| ≤ branchE_B0 s t) :
    |((-1)+y)^2-(branchD_B0 s t)^2| ≤ branchE_B0 s t*(2*branchM_B0 s t+branchE_B0 s t) := by
  have h1 := branch_bound_B0_lo hs ht hS hT
  have h2 := branch_bound_B0_hi hs ht hS hT
  have hM : |branchD_B0 s t| ≤ branchM_B0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_B0 s t := by unfold branchE_B0; positivity
  have heq : (-1)+y-branchD_B0 s t = y-branchP_B0 s t := by
    unfold branchD_B0 branchP_B0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_B1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_B1 s t y = 0 ∧ |y-branchP_B1 s t| ≤ branchE_B1 s t := by
  have hlo := branch_sign_B1_low hs ht hS hT
  have hhi := branch_sign_B1_high hs ht hS hT
  have he : 0 ≤ branchE_B1 s t := by unfold branchE_B1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_B1 s t y) := by
    unfold branchF_B1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_B1 s t y) hc
    (branchP_B1 s t) (branchE_B1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_B1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_B1 s t| ≤ branchE_B1 s t) :
    |((0)+y)^2-(branchD_B1 s t)^2| ≤ branchE_B1 s t*(2*branchM_B1 s t+branchE_B1 s t) := by
  have h1 := branch_bound_B1_lo hs ht hS hT
  have h2 := branch_bound_B1_hi hs ht hS hT
  have hM : |branchD_B1 s t| ≤ branchM_B1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_B1 s t := by unfold branchE_B1; positivity
  have heq : (0)+y-branchD_B1 s t = y-branchP_B1 s t := by
    unfold branchD_B1 branchP_B1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_B2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_B2 s t y = 0 ∧ |y-branchP_B2 s t| ≤ branchE_B2 s t := by
  have hlo := branch_sign_B2_low hs ht hS hT
  have hhi := branch_sign_B2_high hs ht hS hT
  have he : 0 ≤ branchE_B2 s t := by unfold branchE_B2; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_B2 s t y) := by
    unfold branchF_B2; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_B2 s t y) hc
    (branchP_B2 s t) (branchE_B2 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_B2 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_B2 s t| ≤ branchE_B2 s t) :
    |((0)+y)^2-(branchD_B2 s t)^2| ≤ branchE_B2 s t*(2*branchM_B2 s t+branchE_B2 s t) := by
  have h1 := branch_bound_B2_lo hs ht hS hT
  have h2 := branch_bound_B2_hi hs ht hS hT
  have hM : |branchD_B2 s t| ≤ branchM_B2 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_B2 s t := by unfold branchE_B2; positivity
  have heq : (0)+y-branchD_B2 s t = y-branchP_B2 s t := by
    unfold branchD_B2 branchP_B2; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_Plus0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_Plus0 s t y = 0 ∧ |y-branchP_Plus0 s t| ≤ branchE_Plus0 s t := by
  have hlo := branch_sign_Plus0_low hs ht hS hT
  have hhi := branch_sign_Plus0_high hs ht hS hT
  have he : 0 ≤ branchE_Plus0 s t := by unfold branchE_Plus0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_Plus0 s t y) := by
    unfold branchF_Plus0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_Plus0 s t y) hc
    (branchP_Plus0 s t) (branchE_Plus0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_Plus0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_Plus0 s t| ≤ branchE_Plus0 s t) :
    |((1)+y)^2-(branchD_Plus0 s t)^2| ≤ branchE_Plus0 s t*(2*branchM_Plus0 s t+branchE_Plus0 s t) := by
  have h1 := branch_bound_Plus0_lo hs ht hS hT
  have h2 := branch_bound_Plus0_hi hs ht hS hT
  have hM : |branchD_Plus0 s t| ≤ branchM_Plus0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_Plus0 s t := by unfold branchE_Plus0; positivity
  have heq : (1)+y-branchD_Plus0 s t = y-branchP_Plus0 s t := by
    unfold branchD_Plus0 branchP_Plus0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_Plus1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_Plus1 s t y = 0 ∧ |y-branchP_Plus1 s t| ≤ branchE_Plus1 s t := by
  have hlo := branch_sign_Plus1_low hs ht hS hT
  have hhi := branch_sign_Plus1_high hs ht hS hT
  have he : 0 ≤ branchE_Plus1 s t := by unfold branchE_Plus1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_Plus1 s t y) := by
    unfold branchF_Plus1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_Plus1 s t y) hc
    (branchP_Plus1 s t) (branchE_Plus1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_Plus1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_Plus1 s t| ≤ branchE_Plus1 s t) :
    |((0)+y)^2-(branchD_Plus1 s t)^2| ≤ branchE_Plus1 s t*(2*branchM_Plus1 s t+branchE_Plus1 s t) := by
  have h1 := branch_bound_Plus1_lo hs ht hS hT
  have h2 := branch_bound_Plus1_hi hs ht hS hT
  have hM : |branchD_Plus1 s t| ≤ branchM_Plus1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_Plus1 s t := by unfold branchE_Plus1; positivity
  have heq : (0)+y-branchD_Plus1 s t = y-branchP_Plus1 s t := by
    unfold branchD_Plus1 branchP_Plus1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_Plus2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_Plus2 s t y = 0 ∧ |y-branchP_Plus2 s t| ≤ branchE_Plus2 s t := by
  have hlo := branch_sign_Plus2_low hs ht hS hT
  have hhi := branch_sign_Plus2_high hs ht hS hT
  have he : 0 ≤ branchE_Plus2 s t := by unfold branchE_Plus2; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_Plus2 s t y) := by
    unfold branchF_Plus2; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_Plus2 s t y) hc
    (branchP_Plus2 s t) (branchE_Plus2 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_Plus2 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_Plus2 s t| ≤ branchE_Plus2 s t) :
    |((0)+y)^2-(branchD_Plus2 s t)^2| ≤ branchE_Plus2 s t*(2*branchM_Plus2 s t+branchE_Plus2 s t) := by
  have h1 := branch_bound_Plus2_lo hs ht hS hT
  have h2 := branch_bound_Plus2_hi hs ht hS hT
  have hM : |branchD_Plus2 s t| ≤ branchM_Plus2 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_Plus2 s t := by unfold branchE_Plus2; positivity
  have heq : (0)+y-branchD_Plus2 s t = y-branchP_Plus2 s t := by
    unfold branchD_Plus2 branchP_Plus2; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_I0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_I0 s t y = 0 ∧ |y-branchP_I0 s t| ≤ branchE_I0 s t := by
  have hlo := branch_sign_I0_low hs ht hS hT
  have hhi := branch_sign_I0_high hs ht hS hT
  have he : 0 ≤ branchE_I0 s t := by unfold branchE_I0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_I0 s t y) := by
    unfold branchF_I0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_I0 s t y) hc
    (branchP_I0 s t) (branchE_I0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_I0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_I0 s t| ≤ branchE_I0 s t) :
    |((0)+y)^2-(branchD_I0 s t)^2| ≤ branchE_I0 s t*(2*branchM_I0 s t+branchE_I0 s t) := by
  have h1 := branch_bound_I0_lo hs ht hS hT
  have h2 := branch_bound_I0_hi hs ht hS hT
  have hM : |branchD_I0 s t| ≤ branchM_I0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_I0 s t := by unfold branchE_I0; positivity
  have heq : (0)+y-branchD_I0 s t = y-branchP_I0 s t := by
    unfold branchD_I0 branchP_I0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_I1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_I1 s t y = 0 ∧ |y-branchP_I1 s t| ≤ branchE_I1 s t := by
  have hlo := branch_sign_I1_low hs ht hS hT
  have hhi := branch_sign_I1_high hs ht hS hT
  have he : 0 ≤ branchE_I1 s t := by unfold branchE_I1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_I1 s t y) := by
    unfold branchF_I1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_I1 s t y) hc
    (branchP_I1 s t) (branchE_I1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_I1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_I1 s t| ≤ branchE_I1 s t) :
    |((0)+y)^2-(branchD_I1 s t)^2| ≤ branchE_I1 s t*(2*branchM_I1 s t+branchE_I1 s t) := by
  have h1 := branch_bound_I1_lo hs ht hS hT
  have h2 := branch_bound_I1_hi hs ht hS hT
  have hM : |branchD_I1 s t| ≤ branchM_I1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_I1 s t := by unfold branchE_I1; positivity
  have heq : (0)+y-branchD_I1 s t = y-branchP_I1 s t := by
    unfold branchD_I1 branchP_I1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_I2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_I2 s t y = 0 ∧ |y-branchP_I2 s t| ≤ branchE_I2 s t := by
  have hlo := branch_sign_I2_low hs ht hS hT
  have hhi := branch_sign_I2_high hs ht hS hT
  have he : 0 ≤ branchE_I2 s t := by unfold branchE_I2; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_I2 s t y) := by
    unfold branchF_I2; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_I2 s t y) hc
    (branchP_I2 s t) (branchE_I2 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_I2 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_I2 s t| ≤ branchE_I2 s t) :
    |((0)+y)^2-(branchD_I2 s t)^2| ≤ branchE_I2 s t*(2*branchM_I2 s t+branchE_I2 s t) := by
  have h1 := branch_bound_I2_lo hs ht hS hT
  have h2 := branch_bound_I2_hi hs ht hS hT
  have hM : |branchD_I2 s t| ≤ branchM_I2 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_I2 s t := by unfold branchE_I2; positivity
  have heq : (0)+y-branchD_I2 s t = y-branchP_I2 s t := by
    unfold branchD_I2 branchP_I2; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_Z0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_Z0 s t y = 0 ∧ |y-branchP_Z0 s t| ≤ branchE_Z0 s t := by
  have hlo := branch_sign_Z0_low hs ht hS hT
  have hhi := branch_sign_Z0_high hs ht hS hT
  have he : 0 ≤ branchE_Z0 s t := by unfold branchE_Z0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_Z0 s t y) := by
    unfold branchF_Z0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_Z0 s t y) hc
    (branchP_Z0 s t) (branchE_Z0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_Z0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_Z0 s t| ≤ branchE_Z0 s t) :
    |((0)+y)^2-(branchD_Z0 s t)^2| ≤ branchE_Z0 s t*(2*branchM_Z0 s t+branchE_Z0 s t) := by
  have h1 := branch_bound_Z0_lo hs ht hS hT
  have h2 := branch_bound_Z0_hi hs ht hS hT
  have hM : |branchD_Z0 s t| ≤ branchM_Z0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_Z0 s t := by unfold branchE_Z0; positivity
  have heq : (0)+y-branchD_Z0 s t = y-branchP_Z0 s t := by
    unfold branchD_Z0 branchP_Z0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_Z1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_Z1 s t y = 0 ∧ |y-branchP_Z1 s t| ≤ branchE_Z1 s t := by
  have hlo := branch_sign_Z1_low hs ht hS hT
  have hhi := branch_sign_Z1_high hs ht hS hT
  have he : 0 ≤ branchE_Z1 s t := by unfold branchE_Z1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_Z1 s t y) := by
    unfold branchF_Z1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_Z1 s t y) hc
    (branchP_Z1 s t) (branchE_Z1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_Z1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_Z1 s t| ≤ branchE_Z1 s t) :
    |((0)+y)^2-(branchD_Z1 s t)^2| ≤ branchE_Z1 s t*(2*branchM_Z1 s t+branchE_Z1 s t) := by
  have h1 := branch_bound_Z1_lo hs ht hS hT
  have h2 := branch_bound_Z1_hi hs ht hS hT
  have hM : |branchD_Z1 s t| ≤ branchM_Z1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_Z1 s t := by unfold branchE_Z1; positivity
  have heq : (0)+y-branchD_Z1 s t = y-branchP_Z1 s t := by
    unfold branchD_Z1 branchP_Z1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_U0 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_U0 s t y = 0 ∧ |y-branchP_U0 s t| ≤ branchE_U0 s t := by
  have hlo := branch_sign_U0_low hs ht hS hT
  have hhi := branch_sign_U0_high hs ht hS hT
  have he : 0 ≤ branchE_U0 s t := by unfold branchE_U0; positivity
  have hc : Continuous (fun y : ℝ => (-1:ℝ)*branchF_U0 s t y) := by
    unfold branchF_U0; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (-1:ℝ)*branchF_U0 s t y) hc
    (branchP_U0 s t) (branchE_U0 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_U0 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_U0 s t| ≤ branchE_U0 s t) :
    |((-1)+y)^2-(branchD_U0 s t)^2| ≤ branchE_U0 s t*(2*branchM_U0 s t+branchE_U0 s t) := by
  have h1 := branch_bound_U0_lo hs ht hS hT
  have h2 := branch_bound_U0_hi hs ht hS hT
  have hM : |branchD_U0 s t| ≤ branchM_U0 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_U0 s t := by unfold branchE_U0; positivity
  have heq : (-1)+y-branchD_U0 s t = y-branchP_U0 s t := by
    unfold branchD_U0 branchP_U0; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_U1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_U1 s t y = 0 ∧ |y-branchP_U1 s t| ≤ branchE_U1 s t := by
  have hlo := branch_sign_U1_low hs ht hS hT
  have hhi := branch_sign_U1_high hs ht hS hT
  have he : 0 ≤ branchE_U1 s t := by unfold branchE_U1; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_U1 s t y) := by
    unfold branchF_U1; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_U1 s t y) hc
    (branchP_U1 s t) (branchE_U1 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_U1 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_U1 s t| ≤ branchE_U1 s t) :
    |((0)+y)^2-(branchD_U1 s t)^2| ≤ branchE_U1 s t*(2*branchM_U1 s t+branchE_U1 s t) := by
  have h1 := branch_bound_U1_lo hs ht hS hT
  have h2 := branch_bound_U1_hi hs ht hS hT
  have hM : |branchD_U1 s t| ≤ branchM_U1 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_U1 s t := by unfold branchE_U1; positivity
  have heq : (0)+y-branchD_U1 s t = y-branchP_U1 s t := by
    unfold branchD_U1 branchP_U1; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

theorem branch_exists_U2 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) :
    ∃ y : ℝ, branchF_U2 s t y = 0 ∧ |y-branchP_U2 s t| ≤ branchE_U2 s t := by
  have hlo := branch_sign_U2_low hs ht hS hT
  have hhi := branch_sign_U2_high hs ht hS hT
  have he : 0 ≤ branchE_U2 s t := by unfold branchE_U2; positivity
  have hc : Continuous (fun y : ℝ => (1:ℝ)*branchF_U2 s t y) := by
    unfold branchF_U2; fun_prop
  obtain ⟨y,hy,hyb⟩ := root_in_bracket (fun y => (1:ℝ)*branchF_U2 s t y) hc
    (branchP_U2 s t) (branchE_U2 s t) he (by dsimp only; linarith only [hlo]) (by dsimp only; linarith only [hhi])
  refine ⟨y,?_,hyb⟩
  linarith only [hy]

theorem branch_sq_error_U2 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (hy : |y-branchP_U2 s t| ≤ branchE_U2 s t) :
    |((0)+y)^2-(branchD_U2 s t)^2| ≤ branchE_U2 s t*(2*branchM_U2 s t+branchE_U2 s t) := by
  have h1 := branch_bound_U2_lo hs ht hS hT
  have h2 := branch_bound_U2_hi hs ht hS hT
  have hM : |branchD_U2 s t| ≤ branchM_U2 s t := abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  have he : 0 ≤ branchE_U2 s t := by unfold branchE_U2; positivity
  have heq : (0)+y-branchD_U2 s t = y-branchP_U2 s t := by
    unfold branchD_U2 branchP_U2; ring
  apply root_sq_error _ _ _ _ he ((abs_nonneg _).trans hM) _ hM
  rw [heq]; exact hy

def rootCostH (y0 y1 y2 : ℝ) : ℝ := ((1)+y0)^2 + ((0)+y1)^2 + ((-1)+y2)^2
theorem rootCost_bound_H {s t y0 y1 y2 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_H0 s t| ≤ branchE_H0 s t)
    (h1 : |y1-branchP_H1 s t| ≤ branchE_H1 s t)
    (h2 : |y2-branchP_H2 s t| ≤ branchE_H2 s t)
    : |rootCostH y0 y1 y2-approxCostH s t| ≤ approxErrorH s t := by
  have he0 := abs_le.mp (branch_sq_error_H0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_H1 hs ht hS hT h1)
  have he2 := abs_le.mp (branch_sq_error_H2 hs ht hS hT h2)
  have hP : approxCostH s t = (branchD_H0 s t)^2 + (branchD_H1 s t)^2 + (branchD_H2 s t)^2 := by
    unfold approxCostH branchD_H0 branchD_H1 branchD_H2
    ring
  have hE : approxErrorH s t = branchE_H0 s t*(2*branchM_H0 s t+branchE_H0 s t) + branchE_H1 s t*(2*branchM_H1 s t+branchE_H1 s t) + branchE_H2 s t*(2*branchM_H2 s t+branchE_H2 s t) := by
    unfold approxErrorH branchE_H0 branchM_H0 branchE_H1 branchM_H1 branchE_H2 branchM_H2
    ring
  rw [hP,hE,rootCostH]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1, he2.1]
  · linarith only [he0.2, he1.2, he2.2]

def rootCostI (y0 y1 y2 : ℝ) : ℝ := ((0)+y0)^2 + ((0)+y1)^2 + ((0)+y2)^2
theorem rootCost_bound_I {s t y0 y1 y2 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_I0 s t| ≤ branchE_I0 s t)
    (h1 : |y1-branchP_I1 s t| ≤ branchE_I1 s t)
    (h2 : |y2-branchP_I2 s t| ≤ branchE_I2 s t)
    : |rootCostI y0 y1 y2-approxCostI s t| ≤ approxErrorI s t := by
  have he0 := abs_le.mp (branch_sq_error_I0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_I1 hs ht hS hT h1)
  have he2 := abs_le.mp (branch_sq_error_I2 hs ht hS hT h2)
  have hP : approxCostI s t = (branchD_I0 s t)^2 + (branchD_I1 s t)^2 + (branchD_I2 s t)^2 := by
    unfold approxCostI branchD_I0 branchD_I1 branchD_I2
    ring
  have hE : approxErrorI s t = branchE_I0 s t*(2*branchM_I0 s t+branchE_I0 s t) + branchE_I1 s t*(2*branchM_I1 s t+branchE_I1 s t) + branchE_I2 s t*(2*branchM_I2 s t+branchE_I2 s t) := by
    unfold approxErrorI branchE_I0 branchM_I0 branchE_I1 branchM_I1 branchE_I2 branchM_I2
    ring
  rw [hP,hE,rootCostI]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1, he2.1]
  · linarith only [he0.2, he1.2, he2.2]

def rootCostZ (y0 y1 : ℝ) : ℝ := ((0)+y0)^2 + ((0)+y1)^2
theorem rootCost_bound_Z {s t y0 y1 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_Z0 s t| ≤ branchE_Z0 s t)
    (h1 : |y1-branchP_Z1 s t| ≤ branchE_Z1 s t)
    : |rootCostZ y0 y1-approxCostZ s t| ≤ approxErrorZ s t := by
  have he0 := abs_le.mp (branch_sq_error_Z0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_Z1 hs ht hS hT h1)
  have hP : approxCostZ s t = (branchD_Z0 s t)^2 + (branchD_Z1 s t)^2 := by
    unfold approxCostZ branchD_Z0 branchD_Z1
    ring
  have hE : approxErrorZ s t = branchE_Z0 s t*(2*branchM_Z0 s t+branchE_Z0 s t) + branchE_Z1 s t*(2*branchM_Z1 s t+branchE_Z1 s t) := by
    unfold approxErrorZ branchE_Z0 branchM_Z0 branchE_Z1 branchM_Z1
    ring
  rw [hP,hE,rootCostZ]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1]
  · linarith only [he0.2, he1.2]

def rootCostU (y0 y1 y2 : ℝ) : ℝ := ((-1)+y0)^2 + ((0)+y1)^2 + ((0)+y2)^2
theorem rootCost_bound_U {s t y0 y1 y2 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_U0 s t| ≤ branchE_U0 s t)
    (h1 : |y1-branchP_U1 s t| ≤ branchE_U1 s t)
    (h2 : |y2-branchP_U2 s t| ≤ branchE_U2 s t)
    : |rootCostU y0 y1 y2-approxCostU s t| ≤ approxErrorU s t := by
  have he0 := abs_le.mp (branch_sq_error_U0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_U1 hs ht hS hT h1)
  have he2 := abs_le.mp (branch_sq_error_U2 hs ht hS hT h2)
  have hP : approxCostU s t = (branchD_U0 s t)^2 + (branchD_U1 s t)^2 + (branchD_U2 s t)^2 := by
    unfold approxCostU branchD_U0 branchD_U1 branchD_U2
    ring
  have hE : approxErrorU s t = branchE_U0 s t*(2*branchM_U0 s t+branchE_U0 s t) + branchE_U1 s t*(2*branchM_U1 s t+branchE_U1 s t) + branchE_U2 s t*(2*branchM_U2 s t+branchE_U2 s t) := by
    unfold approxErrorU branchE_U0 branchM_U0 branchE_U1 branchM_U1 branchE_U2 branchM_U2
    ring
  rw [hP,hE,rootCostU]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1, he2.1]
  · linarith only [he0.2, he1.2, he2.2]

def rootCostMinus (y0 y1 y2 y3 y4 : ℝ) : ℝ := ((1)+y0)^2 + ((0)+y1)^2 + ((-1)+y2)^2 + ((0)+y3)^2 + ((0)+y4)^2
theorem rootCost_bound_Minus {s t y0 y1 y2 y3 y4 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_A0 s t| ≤ branchE_A0 s t)
    (h1 : |y1-branchP_A1 s t| ≤ branchE_A1 s t)
    (h2 : |y2-branchP_B0 s t| ≤ branchE_B0 s t)
    (h3 : |y3-branchP_B1 s t| ≤ branchE_B1 s t)
    (h4 : |y4-branchP_B2 s t| ≤ branchE_B2 s t)
    : |rootCostMinus y0 y1 y2 y3 y4-approxCostMinus s t| ≤ approxErrorMinus s t := by
  have he0 := abs_le.mp (branch_sq_error_A0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_A1 hs ht hS hT h1)
  have he2 := abs_le.mp (branch_sq_error_B0 hs ht hS hT h2)
  have he3 := abs_le.mp (branch_sq_error_B1 hs ht hS hT h3)
  have he4 := abs_le.mp (branch_sq_error_B2 hs ht hS hT h4)
  have hP : approxCostMinus s t = (branchD_A0 s t)^2 + (branchD_A1 s t)^2 + (branchD_B0 s t)^2 + (branchD_B1 s t)^2 + (branchD_B2 s t)^2 := by
    unfold approxCostMinus branchD_A0 branchD_A1 branchD_B0 branchD_B1 branchD_B2
    ring
  have hE : approxErrorMinus s t = branchE_A0 s t*(2*branchM_A0 s t+branchE_A0 s t) + branchE_A1 s t*(2*branchM_A1 s t+branchE_A1 s t) + branchE_B0 s t*(2*branchM_B0 s t+branchE_B0 s t) + branchE_B1 s t*(2*branchM_B1 s t+branchE_B1 s t) + branchE_B2 s t*(2*branchM_B2 s t+branchE_B2 s t) := by
    unfold approxErrorMinus branchE_A0 branchM_A0 branchE_A1 branchM_A1 branchE_B0 branchM_B0 branchE_B1 branchM_B1 branchE_B2 branchM_B2
    ring
  rw [hP,hE,rootCostMinus]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1, he2.1, he3.1, he4.1]
  · linarith only [he0.2, he1.2, he2.2, he3.2, he4.2]

def rootCostPlus (y0 y1 y2 : ℝ) : ℝ := ((1)+y0)^2 + ((0)+y1)^2 + ((0)+y2)^2 + 1
theorem rootCost_bound_Plus {s t y0 y1 y2 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall)
    (h0 : |y0-branchP_Plus0 s t| ≤ branchE_Plus0 s t)
    (h1 : |y1-branchP_Plus1 s t| ≤ branchE_Plus1 s t)
    (h2 : |y2-branchP_Plus2 s t| ≤ branchE_Plus2 s t)
    : |rootCostPlus y0 y1 y2-approxCostPlus s t| ≤ approxErrorPlus s t := by
  have he0 := abs_le.mp (branch_sq_error_Plus0 hs ht hS hT h0)
  have he1 := abs_le.mp (branch_sq_error_Plus1 hs ht hS hT h1)
  have he2 := abs_le.mp (branch_sq_error_Plus2 hs ht hS hT h2)
  have hP : approxCostPlus s t = (branchD_Plus0 s t)^2 + (branchD_Plus1 s t)^2 + (branchD_Plus2 s t)^2 + 1 := by
    unfold approxCostPlus branchD_Plus0 branchD_Plus1 branchD_Plus2
    ring
  have hE : approxErrorPlus s t = branchE_Plus0 s t*(2*branchM_Plus0 s t+branchE_Plus0 s t) + branchE_Plus1 s t*(2*branchM_Plus1 s t+branchE_Plus1 s t) + branchE_Plus2 s t*(2*branchM_Plus2 s t+branchE_Plus2 s t) := by
    unfold approxErrorPlus branchE_Plus0 branchM_Plus0 branchE_Plus1 branchM_Plus1 branchE_Plus2 branchM_Plus2
    ring
  rw [hP,hE,rootCostPlus]
  apply abs_le.mpr
  constructor
  · linarith only [he0.1, he1.1, he2.1]
  · linarith only [he0.2, he1.2, he2.2]

end
end UnifiedSpectralRigidityLean.V05
