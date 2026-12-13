import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Generated exact rational polynomial certificates. All sign proofs use
coefficient domination on a fixed rectangle. This is an alternative to
the analytic implicit function theorem in manuscript §10. -/
namespace UnifiedSpectralRigidityLean.V05
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def jointSmall : ℝ := 1/1000000

private theorem monomial_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) (i j : ℕ) :
    s^i*t^j ≤ jointSmall^(i+j) := by
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hs hS i) (pow_le_pow_left₀ ht hT j)
    (pow_nonneg ht _) (pow_nonneg (by norm_num [jointSmall]) _)

def branchF_H0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (3) * (s^1 * t^2 * y^2) + (4) * (s^1 * t^2 * y^1) + (2) * (s^1 * t^2 * y^0) + (2) * (s^1 * t^1 * y^2) + (2) * (s^1 * t^1 * y^1) + (2) * (s^1 * t^1 * y^0) + (1) * (s^1 * t^0 * y^1) + (-1) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^1 * y^2) + (-1) * (s^0 * t^1 * y^1) + (-1) * (s^0 * t^1 * y^0) + (-1) * (s^0 * t^0 * y^1)
def branchP_H0 (s t : ℝ) : ℝ := (-1) * (s^2 * t^0) + (2) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^2) + (-1) * (s^0 * t^1)
def branchE_H0 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_H1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (1) * (s^1 * t^2 * y^1) + (-1) * (s^1 * t^1 * y^2) + (-2) * (s^1 * t^1 * y^1) + (1) * (s^1 * t^1 * y^0) + (-1) * (s^0 * t^1 * y^2) + (1) * (s^0 * t^1 * y^1) + (-1) * (s^0 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_H1 (s t : ℝ) : ℝ := (-1) * (s^1 * t^1) + (-1) * (s^0 * t^2) + (1) * (s^0 * t^1)
def branchE_H1 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_H2 (s t y : ℝ) : ℝ := (1) * (s^2 * t^2 * y^3) + (-3) * (s^2 * t^2 * y^2) + (4) * (s^2 * t^2 * y^1) + (-2) * (s^2 * t^2 * y^0) + (-1) * (s^2 * t^1 * y^2) + (2) * (s^2 * t^1 * y^0) + (2) * (s^1 * t^1 * y^2) + (-3) * (s^1 * t^1 * y^1) + (1) * (s^1 * t^1 * y^0) + (-1) * (s^1 * t^0 * y^1) + (-1) * (s^1 * t^0 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_H2 (s t : ℝ) : ℝ := (1) * (s^2 * t^0) + (-1) * (s^1 * t^1) + (1) * (s^1 * t^0)
def branchE_H2 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_A0 (s t y : ℝ) : ℝ := (1) * (s^0 * t^1 * y^2) + (1) * (s^0 * t^1 * y^1) + (1) * (s^0 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_A0 (s t : ℝ) : ℝ := (1) * (s^0 * t^2) + (-1) * (s^0 * t^1)
def branchE_A0 (s t : ℝ) : ℝ := (64) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_A1 (s t y : ℝ) : ℝ := (1) * (s^0 * t^1 * y^2) + (-1) * (s^0 * t^1 * y^1) + (1) * (s^0 * t^1 * y^0) + (-1) * (s^0 * t^0 * y^1)
def branchP_A1 (s t : ℝ) : ℝ := (-1) * (s^0 * t^2) + (1) * (s^0 * t^1)
def branchE_A1 (s t : ℝ) : ℝ := (64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_B0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (-2) * (s^1 * t^2 * y^2) + (2) * (s^1 * t^2 * y^1) + (-1) * (s^1 * t^2 * y^0) + (2) * (s^1 * t^1 * y^2) + (-2) * (s^1 * t^1 * y^1) + (-1) * (s^1 * t^1 * y^0) + (1) * (s^1 * t^0 * y^1) + (-1) * (s^0 * t^1 * y^2) + (1) * (s^0 * t^1 * y^1) + (1) * (s^0 * t^1 * y^0) + (-1) * (s^0 * t^0 * y^1)
def branchP_B0 (s t : ℝ) : ℝ := (1) * (s^0 * t^2) + (1) * (s^0 * t^1)
def branchE_B0 (s t : ℝ) : ℝ := (64) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_B1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (1) * (s^1 * t^2 * y^2) + (1) * (s^1 * t^2 * y^1) + (-1) * (s^1 * t^1 * y^2) + (-2) * (s^1 * t^1 * y^0) + (-1) * (s^0 * t^1 * y^2) + (-1) * (s^0 * t^1 * y^1) + (1) * (s^0 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_B1 (s t : ℝ) : ℝ := (2) * (s^1 * t^1) + (-1) * (s^0 * t^2) + (-1) * (s^0 * t^1)
def branchE_B1 (s t : ℝ) : ℝ := (64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_B2 (s t y : ℝ) : ℝ := (1) * (s^2 * t^2 * y^3) + (1) * (s^2 * t^2 * y^2) + (1) * (s^2 * t^2 * y^1) + (-1) * (s^2 * t^1 * y^2) + (-2) * (s^2 * t^1 * y^0) + (2) * (s^1 * t^1 * y^2) + (1) * (s^1 * t^1 * y^1) + (2) * (s^1 * t^1 * y^0) + (-1) * (s^1 * t^0 * y^1) + (1) * (s^0 * t^0 * y^1)
def branchP_B2 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1)
def branchE_B2 (s t : ℝ) : ℝ := (64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_Plus0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (2) * (s^1 * t^2 * y^2) + (1) * (s^1 * t^2 * y^1) + (2) * (s^1 * t^1 * y^2) + (2) * (s^1 * t^1 * y^1) + (2) * (s^1 * t^1 * y^0) + (1) * (s^1 * t^0 * y^1) + (-1) * (s^0 * t^1 * y^2) + (-1) * (s^0 * t^1 * y^1) + (-2) * (s^0 * t^1 * y^0) + (-1) * (s^0 * t^0 * y^1)
def branchP_Plus0 (s t : ℝ) : ℝ := (2) * (s^0 * t^2) + (-2) * (s^0 * t^1)
def branchE_Plus0 (s t : ℝ) : ℝ := (64) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_Plus1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (-1) * (s^1 * t^2 * y^2) + (-1) * (s^1 * t^1 * y^2) + (2) * (s^1 * t^1 * y^0) + (-1) * (s^0 * t^1 * y^2) + (1) * (s^0 * t^1 * y^1) + (-2) * (s^0 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_Plus1 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1) + (-2) * (s^0 * t^2) + (2) * (s^0 * t^1)
def branchE_Plus1 (s t : ℝ) : ℝ := (64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_Plus2 (s t y : ℝ) : ℝ := (1) * (s^2 * t^2 * y^3) + (-1) * (s^2 * t^2 * y^2) + (-1) * (s^2 * t^1 * y^2) + (2) * (s^2 * t^1 * y^0) + (2) * (s^1 * t^1 * y^2) + (-1) * (s^1 * t^1 * y^1) + (-2) * (s^1 * t^1 * y^0) + (-1) * (s^1 * t^0 * y^1) + (1) * (s^0 * t^0 * y^1)
def branchP_Plus2 (s t : ℝ) : ℝ := (2) * (s^1 * t^1)
def branchE_Plus2 (s t : ℝ) : ℝ := (64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_I0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^1 * y^3) + (1) * (s^1 * t^1 * y^1) + (-2) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^0 * y^2) + (1) * (s^0 * t^0 * y^0)
def branchP_I0 (s t : ℝ) : ℝ := (((-1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchE_I0 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_I1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^1 * y^3) + (1) * (s^1 * t^1 * y^1) + (-2) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^0 * y^2) + (1) * (s^0 * t^0 * y^0)
def branchP_I1 (s t : ℝ) : ℝ := (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchE_I1 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_I2 (s t y : ℝ) : ℝ := (1) * (s^2 * t^2 * y^3) + (1) * (s^2 * t^2 * y^1) + (-2) * (s^2 * t^1 * y^0) + (2) * (s^1 * t^1 * y^2) + (2) * (s^1 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_I2 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1)
def branchE_I2 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_Z0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^1 * y^2) + (-1) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^0 * y^1) + (1) * (s^0 * t^0 * y^0)
def branchP_Z0 (s t : ℝ) : ℝ := (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchE_Z0 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_Z1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^1 * y^2) + (-1) * (s^1 * t^0 * y^0) + (1) * (s^0 * t^0 * y^1) + (1) * (s^0 * t^0 * y^0)
def branchP_Z1 (s t : ℝ) : ℝ := (-1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchE_Z1 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_U0 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (-3) * (s^1 * t^2 * y^2) + (4) * (s^1 * t^2 * y^1) + (-2) * (s^1 * t^2 * y^0) + (2) * (s^1 * t^1 * y^2) + (-5) * (s^1 * t^1 * y^1) + (3) * (s^1 * t^1 * y^0) + (1) * (s^1 * t^0 * y^1) + (-1) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^1 * y^2) + (2) * (s^0 * t^1 * y^1) + (-1) * (s^0 * t^0 * y^1)
def branchP_U0 (s t : ℝ) : ℝ := (-1) * (s^2 * t^0) + (1) * (s^1 * t^1) + (-1) * (s^1 * t^0)
def branchE_U0 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_U1 (s t y : ℝ) : ℝ := (1) * (s^1 * t^2 * y^3) + (1) * (s^1 * t^2 * y^1) + (-1) * (s^1 * t^1 * y^2) + (-1) * (s^1 * t^1 * y^1) + (-1) * (s^1 * t^1 * y^0) + (1) * (s^1 * t^0 * y^0) + (-1) * (s^0 * t^1 * y^2) + (1) * (s^0 * t^1 * y^0) + (1) * (s^0 * t^0 * y^1) + (-1) * (s^0 * t^0 * y^0)
def branchP_U1 (s t : ℝ) : ℝ := (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchE_U1 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

def branchF_U2 (s t y : ℝ) : ℝ := (1) * (s^2 * t^2 * y^3) + (1) * (s^2 * t^2 * y^1) + (-1) * (s^2 * t^1 * y^2) + (-1) * (s^2 * t^1 * y^1) + (-1) * (s^2 * t^1 * y^0) + (1) * (s^2 * t^0 * y^0) + (2) * (s^1 * t^1 * y^2) + (2) * (s^1 * t^1 * y^0) + (-1) * (s^1 * t^0 * y^1) + (-2) * (s^1 * t^0 * y^0) + (1) * (s^0 * t^0 * y^1)
def branchP_U2 (s t : ℝ) : ℝ := (1) * (s^2 * t^0) + (-2) * (s^1 * t^1) + (2) * (s^1 * t^0)
def branchE_U2 (s t : ℝ) : ℝ := (64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3)

theorem branch_sign_H0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_H0 s t (branchP_H0 s t - branchE_H0 s t) := by
  have hb17_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg17 : 0 < (63 - ((64) * (s^1 * t^0))) := by
    linarith only [hb17_0]
  have hb23_0 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_1 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_2 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_3 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_4 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_5 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_6 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_7 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_8 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_9 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_10 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_11 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_12 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_13 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_14 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_15 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_16 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_17 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_18 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_19 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_20 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_21 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_22 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_23 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_24 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_25 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_26 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_27 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (192 - ((262144) * (s^8 * t^1) + (2359296) * (s^7 * t^2) + (12288) * (s^7 * t^1) + (9437184) * (s^6 * t^3) + (49152) * (s^6 * t^2) + (12480) * (s^6 * t^1) + (22020096) * (s^5 * t^4) + (24576) * (s^5 * t^3) + (85824) * (s^5 * t^2) + (33030144) * (s^4 * t^5) + (256704) * (s^4 * t^3) + (3840) * (s^4 * t^0) + (33030144) * (s^3 * t^6) + (429888) * (s^3 * t^4) + (23936) * (s^3 * t^1) + (22020096) * (s^2 * t^7) + (432960) * (s^2 * t^5) + (60940) * (s^2 * t^2) + (253) * (s^2 * t^0) + (9437184) * (s^1 * t^8) + (261312) * (s^1 * t^6) + (81646) * (s^1 * t^3) + (897) * (s^1 * t^1) + (130) * (s^1 * t^0) + (2359296) * (s^0 * t^9) + (87360) * (s^0 * t^7) + (61160) * (s^0 * t^4) + (1152) * (s^0 * t^2))) := by
    linarith only [hb23_0, hb23_1, hb23_2, hb23_3, hb23_4, hb23_5, hb23_6, hb23_7, hb23_8, hb23_9, hb23_10, hb23_11, hb23_12, hb23_13, hb23_14, hb23_15, hb23_16, hb23_17, hb23_18, hb23_19, hb23_20, hb23_21, hb23_22, hb23_23, hb23_24, hb23_25, hb23_26, hb23_27]
  have hb29_0 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb29_1 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb29_2 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb29_3 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg29 : 0 < (189 - ((262144) * (s^0 * t^9) + (12480) * (s^0 * t^7) + (24442) * (s^0 * t^4) + (641) * (s^0 * t^2))) := by
    linarith only [hb29_0, hb29_1, hb29_2, hb29_3]
  have hb32_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by
    linarith only [hb32_0, hb32_1]
  calc
    0 < (11903) * (s^7 * t^2) + (8192) * (s^7 * t^1) + (196608) * (s^6 * t^5) + (72966) * (s^6 * t^3) + (49341) * (s^6 * t^2) + (491520) * (s^5 * t^6) + (185463) * (s^5 * t^4) + (122313) * (s^5 * t^3) + (130) * (s^5 * t^1) + (540672) * (s^4 * t^7) + (250364) * (s^4 * t^5) + (160390) * (s^4 * t^4) + (637) * (s^4 * t^2) + (319488) * (s^3 * t^8) + (189321) * (s^3 * t^6) + (117870) * (s^3 * t^5) + (1275) * (s^3 * t^3) + (s^3 * t^0) * (63 - ((64) * (s^1 * t^0))) + (98304) * (s^2 * t^9) + (76038) * (s^2 * t^7) + (46257) * (s^2 * t^6) + (1267) * (s^2 * t^4) + (6) * (s^2 * t^2) + (s^2 * t^1) * (192 - ((262144) * (s^8 * t^1) + (2359296) * (s^7 * t^2) + (12288) * (s^7 * t^1) + (9437184) * (s^6 * t^3) + (49152) * (s^6 * t^2) + (12480) * (s^6 * t^1) + (22020096) * (s^5 * t^4) + (24576) * (s^5 * t^3) + (85824) * (s^5 * t^2) + (33030144) * (s^4 * t^5) + (256704) * (s^4 * t^3) + (3840) * (s^4 * t^0) + (33030144) * (s^3 * t^6) + (429888) * (s^3 * t^4) + (23936) * (s^3 * t^1) + (22020096) * (s^2 * t^7) + (432960) * (s^2 * t^5) + (60940) * (s^2 * t^2) + (253) * (s^2 * t^0) + (9437184) * (s^1 * t^8) + (261312) * (s^1 * t^6) + (81646) * (s^1 * t^3) + (897) * (s^1 * t^1) + (130) * (s^1 * t^0) + (2359296) * (s^0 * t^9) + (87360) * (s^0 * t^7) + (61160) * (s^0 * t^4) + (1152) * (s^0 * t^2))) + (12288) * (s^1 * t^10) + (12673) * (s^1 * t^8) + (7613) * (s^1 * t^7) + (635) * (s^1 * t^5) + (134) * (s^1 * t^3) + (s^1 * t^2) * (189 - ((262144) * (s^0 * t^9) + (12480) * (s^0 * t^7) + (24442) * (s^0 * t^4) + (641) * (s^0 * t^2))) + (128) * (s^0 * t^6) + (66) * (s^0 * t^4) + (s^0 * t^3) * (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_H0 s t (branchP_H0 s t - branchE_H0 s t) := by
      unfold branchF_H0 branchP_H0 branchE_H0
      ring

theorem branch_sign_H0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_H0 s t (branchP_H0 s t + branchE_H0 s t) := by
  have hb16_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg16 : 0 < (65 - ((64) * (s^1 * t^0))) := by
    linarith only [hb16_0]
  have hb20_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg20 : 0 < (192 - ((8192) * (s^5 * t^0) + (259) * (s^2 * t^0) + (126) * (s^1 * t^0))) := by
    linarith only [hb20_0, hb20_1, hb20_2]
  have hb25_0 : (s^9 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 9 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_1 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_2 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_3 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_4 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_5 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_6 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_7 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_8 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_9 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_10 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_11 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_12 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_13 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_14 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_15 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_16 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_17 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_18 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_19 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_20 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_21 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_22 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_23 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_24 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_25 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_26 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_27 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_28 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_29 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_30 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_31 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_32 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg25 : 0 < (195 - ((262144) * (s^9 * t^0) + (2359296) * (s^8 * t^1) + (9437184) * (s^7 * t^2) + (22020096) * (s^6 * t^3) + (12671) * (s^6 * t^0) + (33030144) * (s^5 * t^4) + (196608) * (s^5 * t^3) + (74502) * (s^5 * t^1) + (48957) * (s^5 * t^0) + (33030144) * (s^4 * t^5) + (491520) * (s^4 * t^4) + (183159) * (s^4 * t^2) + (123465) * (s^4 * t^1) + (22020096) * (s^3 * t^6) + (540672) * (s^3 * t^5) + (241148) * (s^3 * t^3) + (167302) * (s^3 * t^2) + (9437184) * (s^2 * t^7) + (319488) * (s^2 * t^6) + (179337) * (s^2 * t^4) + (127854) * (s^2 * t^3) + (895) * (s^2 * t^0) + (2359296) * (s^1 * t^8) + (98304) * (s^1 * t^7) + (71430) * (s^1 * t^5) + (52017) * (s^1 * t^4) + (1152) * (s^1 * t^1) + (6) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (12288) * (s^0 * t^8) + (11905) * (s^0 * t^6) + (8765) * (s^0 * t^5) + (639) * (s^0 * t^2))) := by
    linarith only [hb25_0, hb25_1, hb25_2, hb25_3, hb25_4, hb25_5, hb25_6, hb25_7, hb25_8, hb25_9, hb25_10, hb25_11, hb25_12, hb25_13, hb25_14, hb25_15, hb25_16, hb25_17, hb25_18, hb25_19, hb25_20, hb25_21, hb25_22, hb25_23, hb25_24, hb25_25, hb25_26, hb25_27, hb25_28, hb25_29, hb25_30, hb25_31, hb25_32]
  have hb29_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg29 : 0 < (66 - ((127) * (s^0 * t^2))) := by
    linarith only [hb29_0]
  calc
    0 < (12288) * (s^9 * t^2) + (49152) * (s^8 * t^3) + (12096) * (s^8 * t^2) + (24576) * (s^7 * t^4) + (86208) * (s^7 * t^3) + (259392) * (s^6 * t^4) + (4352) * (s^6 * t^1) + (430272) * (s^5 * t^5) + (25216) * (s^5 * t^2) + (126) * (s^5 * t^1) + (427200) * (s^4 * t^6) + (61964) * (s^4 * t^3) + (643) * (s^4 * t^2) + (254784) * (s^3 * t^7) + (82158) * (s^3 * t^4) + (1285) * (s^3 * t^3) + (s^3 * t^0) * (65 - ((64) * (s^1 * t^0))) + (84672) * (s^2 * t^8) + (61672) * (s^2 * t^5) + (1293) * (s^2 * t^4) + (s^2 * t^1) * (192 - ((8192) * (s^5 * t^0) + (259) * (s^2 * t^0) + (126) * (s^1 * t^0))) + (12096) * (s^1 * t^9) + (24698) * (s^1 * t^6) + (645) * (s^1 * t^5) + (122) * (s^1 * t^3) + (s^1 * t^2) * (195 - ((262144) * (s^9 * t^0) + (2359296) * (s^8 * t^1) + (9437184) * (s^7 * t^2) + (22020096) * (s^6 * t^3) + (12671) * (s^6 * t^0) + (33030144) * (s^5 * t^4) + (196608) * (s^5 * t^3) + (74502) * (s^5 * t^1) + (48957) * (s^5 * t^0) + (33030144) * (s^4 * t^5) + (491520) * (s^4 * t^4) + (183159) * (s^4 * t^2) + (123465) * (s^4 * t^1) + (22020096) * (s^3 * t^6) + (540672) * (s^3 * t^5) + (241148) * (s^3 * t^3) + (167302) * (s^3 * t^2) + (9437184) * (s^2 * t^7) + (319488) * (s^2 * t^6) + (179337) * (s^2 * t^4) + (127854) * (s^2 * t^3) + (895) * (s^2 * t^0) + (2359296) * (s^1 * t^8) + (98304) * (s^1 * t^7) + (71430) * (s^1 * t^5) + (52017) * (s^1 * t^4) + (1152) * (s^1 * t^1) + (6) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (12288) * (s^0 * t^8) + (11905) * (s^0 * t^6) + (8765) * (s^0 * t^5) + (639) * (s^0 * t^2))) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (62) * (s^0 * t^4) + (s^0 * t^3) * (66 - ((127) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_H0 s t (branchP_H0 s t + branchE_H0 s t) := by
      unfold branchF_H0 branchP_H0 branchE_H0
      ring

theorem branch_sign_H1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_H1 s t (branchP_H1 s t - branchE_H1 s t) := by
  have hb33_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg33 : 0 < (192 - ((128) * (s^2 * t^0))) := by
    linarith only [hb33_0]
  have hb40_0 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_1 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_2 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_3 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_4 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_5 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_6 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_7 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_8 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_9 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_10 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_11 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_12 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_13 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb40_14 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg40 : 0 < (195 - ((12288) * (s^6 * t^1) + (73536) * (s^5 * t^2) + (183360) * (s^4 * t^3) + (384) * (s^4 * t^2) + (243840) * (s^3 * t^4) + (1535) * (s^3 * t^3) + (182400) * (s^2 * t^5) + (2301) * (s^2 * t^4) + (512) * (s^2 * t^0) + (72768) * (s^1 * t^6) + (1533) * (s^1 * t^5) + (768) * (s^1 * t^1) + (12096) * (s^0 * t^7) + (383) * (s^0 * t^6) + (511) * (s^0 * t^2))) := by
    linarith only [hb40_0, hb40_1, hb40_2, hb40_3, hb40_4, hb40_5, hb40_6, hb40_7, hb40_8, hb40_9, hb40_10, hb40_11, hb40_12, hb40_13, hb40_14]
  have hb44_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg44 : 0 < (66 - ((127) * (s^0 * t^2))) := by
    linarith only [hb44_0]
  calc
    0 < (262144) * (s^10 * t^2) + (2359296) * (s^9 * t^3) + (9437184) * (s^8 * t^4) + (12288) * (s^8 * t^3) + (22020096) * (s^7 * t^5) + (86016) * (s^7 * t^4) + (4096) * (s^7 * t^1) + (33030144) * (s^6 * t^6) + (258048) * (s^6 * t^5) + (24576) * (s^6 * t^2) + (4096) * (s^6 * t^1) + (33030144) * (s^5 * t^7) + (430080) * (s^5 * t^6) + (61440) * (s^5 * t^3) + (24704) * (s^5 * t^2) + (22020096) * (s^4 * t^8) + (430080) * (s^4 * t^7) + (82112) * (s^4 * t^4) + (61952) * (s^4 * t^3) + (64) * (s^4 * t^2) + (9437184) * (s^3 * t^9) + (258048) * (s^3 * t^8) + (62013) * (s^3 * t^5) + (82688) * (s^3 * t^4) + (321) * (s^3 * t^3) + (64) * (s^3 * t^1) + (64) * (s^3 * t^0) + (2359296) * (s^2 * t^10) + (86016) * (s^2 * t^9) + (25146) * (s^2 * t^6) + (61955) * (s^2 * t^5) + (578) * (s^2 * t^4) + (190) * (s^2 * t^2) + (s^2 * t^1) * (192 - ((128) * (s^2 * t^0))) + (262144) * (s^1 * t^11) + (12288) * (s^1 * t^10) + (4285) * (s^1 * t^7) + (24707) * (s^1 * t^6) + (448) * (s^1 * t^5) + (188) * (s^1 * t^3) + (s^1 * t^2) * (195 - ((12288) * (s^6 * t^1) + (73536) * (s^5 * t^2) + (183360) * (s^4 * t^3) + (384) * (s^4 * t^2) + (243840) * (s^3 * t^4) + (1535) * (s^3 * t^3) + (182400) * (s^2 * t^5) + (2301) * (s^2 * t^4) + (512) * (s^2 * t^0) + (72768) * (s^1 * t^6) + (1533) * (s^1 * t^5) + (768) * (s^1 * t^1) + (12096) * (s^0 * t^7) + (383) * (s^0 * t^6) + (511) * (s^0 * t^2))) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (62) * (s^0 * t^4) + (s^0 * t^3) * (66 - ((127) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_H1 s t (branchP_H1 s t - branchE_H1 s t) := by
      unfold branchF_H1 branchP_H1 branchE_H1
      ring

theorem branch_sign_H1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_H1 s t (branchP_H1 s t + branchE_H1 s t) := by
  have hb21_0 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_1 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_2 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_3 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_4 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_5 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_6 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_7 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_8 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_9 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_10 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_11 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_12 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_13 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_14 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_15 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_16 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_17 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_18 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_19 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_20 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_21 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_22 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_23 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_24 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg21 : 0 < (192 - ((12288) * (s^6 * t^2) + (86016) * (s^5 * t^3) + (4096) * (s^5 * t^0) + (258048) * (s^4 * t^4) + (24576) * (s^4 * t^1) + (4096) * (s^4 * t^0) + (430080) * (s^3 * t^5) + (384) * (s^3 * t^3) + (61440) * (s^3 * t^2) + (24448) * (s^3 * t^1) + (430080) * (s^2 * t^6) + (1537) * (s^2 * t^4) + (81728) * (s^2 * t^3) + (60928) * (s^2 * t^2) + (128) * (s^2 * t^0) + (258048) * (s^1 * t^7) + (2307) * (s^1 * t^5) + (60861) * (s^1 * t^4) + (81152) * (s^1 * t^3) + (512) * (s^1 * t^1) + (86016) * (s^0 * t^8) + (1539) * (s^0 * t^6) + (23994) * (s^0 * t^5) + (60931) * (s^0 * t^4) + (768) * (s^0 * t^2))) := by
    linarith only [hb21_0, hb21_1, hb21_2, hb21_3, hb21_4, hb21_5, hb21_6, hb21_7, hb21_8, hb21_9, hb21_10, hb21_11, hb21_12, hb21_13, hb21_14, hb21_15, hb21_16, hb21_17, hb21_18, hb21_19, hb21_20, hb21_21, hb21_22, hb21_23, hb21_24]
  have hb26_0 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb26_1 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb26_2 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb26_3 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb26_4 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg26 : 0 < (189 - ((12288) * (s^0 * t^8) + (385) * (s^0 * t^6) + (3901) * (s^0 * t^5) + (24451) * (s^0 * t^4) + (513) * (s^0 * t^2))) := by
    linarith only [hb26_0, hb26_1, hb26_2, hb26_3, hb26_4]
  have hb29_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb29_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg29 : 0 < (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by
    linarith only [hb29_0, hb29_1]
  calc
    0 < (262144) * (s^10 * t^2) + (2359296) * (s^9 * t^3) + (9437184) * (s^8 * t^4) + (22020096) * (s^7 * t^5) + (12288) * (s^7 * t^3) + (33030144) * (s^6 * t^6) + (73920) * (s^6 * t^4) + (33030144) * (s^5 * t^7) + (185280) * (s^5 * t^5) + (22020096) * (s^4 * t^8) + (247680) * (s^4 * t^6) + (64) * (s^4 * t^2) + (9437184) * (s^3 * t^9) + (186240) * (s^3 * t^7) + (319) * (s^3 * t^3) + (64) * (s^3 * t^1) + (64) * (s^3 * t^0) + (2359296) * (s^2 * t^10) + (74688) * (s^2 * t^8) + (574) * (s^2 * t^4) + (194) * (s^2 * t^2) + (s^2 * t^1) * (192 - ((12288) * (s^6 * t^2) + (86016) * (s^5 * t^3) + (4096) * (s^5 * t^0) + (258048) * (s^4 * t^4) + (24576) * (s^4 * t^1) + (4096) * (s^4 * t^0) + (430080) * (s^3 * t^5) + (384) * (s^3 * t^3) + (61440) * (s^3 * t^2) + (24448) * (s^3 * t^1) + (430080) * (s^2 * t^6) + (1537) * (s^2 * t^4) + (81728) * (s^2 * t^3) + (60928) * (s^2 * t^2) + (128) * (s^2 * t^0) + (258048) * (s^1 * t^7) + (2307) * (s^1 * t^5) + (60861) * (s^1 * t^4) + (81152) * (s^1 * t^3) + (512) * (s^1 * t^1) + (86016) * (s^0 * t^8) + (1539) * (s^0 * t^6) + (23994) * (s^0 * t^5) + (60931) * (s^0 * t^4) + (768) * (s^0 * t^2))) + (262144) * (s^1 * t^11) + (12480) * (s^1 * t^9) + (448) * (s^1 * t^5) + (196) * (s^1 * t^3) + (s^1 * t^2) * (189 - ((12288) * (s^0 * t^8) + (385) * (s^0 * t^6) + (3901) * (s^0 * t^5) + (24451) * (s^0 * t^4) + (513) * (s^0 * t^2))) + (128) * (s^0 * t^6) + (66) * (s^0 * t^4) + (s^0 * t^3) * (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_H1 s t (branchP_H1 s t + branchE_H1 s t) := by
      unfold branchF_H1 branchP_H1 branchE_H1
      ring

theorem branch_sign_H2_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_H2 s t (branchP_H2 s t - branchE_H2 s t) := by
  have hb32_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (65 - ((64) * (s^1 * t^0))) := by
    linarith only [hb32_0]
  have hb37_0 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_1 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_2 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_3 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_4 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_5 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_6 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_7 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_8 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_9 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_10 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_11 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_12 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_13 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_14 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_15 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_16 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_17 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_18 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_19 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_20 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_21 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg37 : 0 < (192 - ((12288) * (s^8 * t^1) + (61440) * (s^7 * t^2) + (12096) * (s^7 * t^1) + (110592) * (s^6 * t^3) + (73536) * (s^6 * t^2) + (61440) * (s^5 * t^4) + (184704) * (s^5 * t^3) + (8320) * (s^5 * t^0) + (246144) * (s^4 * t^4) + (49792) * (s^4 * t^1) + (184128) * (s^3 * t^5) + (124035) * (s^3 * t^2) + (73536) * (s^2 * t^6) + (164733) * (s^2 * t^3) + (195) * (s^2 * t^0) + (12288) * (s^1 * t^7) + (123136) * (s^1 * t^4) + (576) * (s^1 * t^1) + (191) * (s^1 * t^0) + (49152) * (s^0 * t^5) + (576) * (s^0 * t^2) + (193) * (s^0 * t^1))) := by
    linarith only [hb37_0, hb37_1, hb37_2, hb37_3, hb37_4, hb37_5, hb37_6, hb37_7, hb37_8, hb37_9, hb37_10, hb37_11, hb37_12, hb37_13, hb37_14, hb37_15, hb37_16, hb37_17, hb37_18, hb37_19, hb37_20, hb37_21]
  have hb38_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb38_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb38_2 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg38 : 0 < (192 - ((8192) * (s^0 * t^5) + (192) * (s^0 * t^2) + (64) * (s^0 * t^1))) := by
    linarith only [hb38_0, hb38_1, hb38_2]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (9437184) * (s^9 * t^4) + (22020096) * (s^8 * t^5) + (12671) * (s^8 * t^2) + (4096) * (s^8 * t^1) + (33030144) * (s^7 * t^6) + (74499) * (s^7 * t^3) + (24381) * (s^7 * t^2) + (33030144) * (s^6 * t^7) + (61440) * (s^6 * t^6) + (184317) * (s^6 * t^4) + (61254) * (s^6 * t^3) + (129) * (s^6 * t^1) + (22020096) * (s^5 * t^8) + (110592) * (s^5 * t^7) + (244993) * (s^5 * t^5) + (82493) * (s^5 * t^4) + (387) * (s^5 * t^2) + (256) * (s^5 * t^1) + (9437184) * (s^4 * t^9) + (61440) * (s^4 * t^8) + (183936) * (s^4 * t^6) + (62400) * (s^4 * t^5) + (379) * (s^4 * t^3) + (769) * (s^4 * t^2) + (2359296) * (s^3 * t^10) + (12288) * (s^3 * t^9) + (73728) * (s^3 * t^7) + (24960) * (s^3 * t^6) + (128) * (s^3 * t^4) + (770) * (s^3 * t^3) + (s^3 * t^0) * (65 - ((64) * (s^1 * t^0))) + (262144) * (s^2 * t^11) + (12288) * (s^2 * t^8) + (4096) * (s^2 * t^7) + (256) * (s^2 * t^4) + (s^2 * t^1) * (192 - ((12288) * (s^8 * t^1) + (61440) * (s^7 * t^2) + (12096) * (s^7 * t^1) + (110592) * (s^6 * t^3) + (73536) * (s^6 * t^2) + (61440) * (s^5 * t^4) + (184704) * (s^5 * t^3) + (8320) * (s^5 * t^0) + (246144) * (s^4 * t^4) + (49792) * (s^4 * t^1) + (184128) * (s^3 * t^5) + (124035) * (s^3 * t^2) + (73536) * (s^2 * t^6) + (164733) * (s^2 * t^3) + (195) * (s^2 * t^0) + (12288) * (s^1 * t^7) + (123136) * (s^1 * t^4) + (576) * (s^1 * t^1) + (191) * (s^1 * t^0) + (49152) * (s^0 * t^5) + (576) * (s^0 * t^2) + (193) * (s^0 * t^1))) + (s^1 * t^2) * (192 - ((8192) * (s^0 * t^5) + (192) * (s^0 * t^2) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_H2 s t (branchP_H2 s t - branchE_H2 s t) := by
      unfold branchF_H2 branchP_H2 branchE_H2
      ring

theorem branch_sign_H2_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_H2 s t (branchP_H2 s t + branchE_H2 s t) := by
  have hb32_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (63 - ((64) * (s^1 * t^0))) := by
    linarith only [hb32_0]
  have hb36_0 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_1 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_2 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_3 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_4 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_5 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_6 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_7 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_8 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_9 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_10 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_11 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_12 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_13 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_14 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_15 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_16 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_17 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_18 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_19 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_20 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_21 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb36_22 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg36 : 0 < (192 - ((11903) * (s^6 * t^1) + (4096) * (s^6 * t^0) + (72963) * (s^5 * t^2) + (24765) * (s^5 * t^1) + (61440) * (s^4 * t^5) + (184317) * (s^4 * t^3) + (61638) * (s^4 * t^2) + (110592) * (s^3 * t^6) + (246529) * (s^3 * t^4) + (81341) * (s^3 * t^3) + (61440) * (s^2 * t^7) + (184704) * (s^2 * t^5) + (60480) * (s^2 * t^4) + (189) * (s^2 * t^0) + (12288) * (s^1 * t^8) + (73728) * (s^1 * t^6) + (24192) * (s^1 * t^5) + (576) * (s^1 * t^1) + (193) * (s^1 * t^0) + (12288) * (s^0 * t^7) + (4096) * (s^0 * t^6) + (576) * (s^0 * t^2) + (191) * (s^0 * t^1))) := by
    linarith only [hb36_0, hb36_1, hb36_2, hb36_3, hb36_4, hb36_5, hb36_6, hb36_7, hb36_8, hb36_9, hb36_10, hb36_11, hb36_12, hb36_13, hb36_14, hb36_15, hb36_16, hb36_17, hb36_18, hb36_19, hb36_20, hb36_21, hb36_22]
  have hb38_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb38_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg38 : 0 < (192 - ((192) * (s^0 * t^2) + (64) * (s^0 * t^1))) := by
    linarith only [hb38_0, hb38_1]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (12288) * (s^10 * t^2) + (9437184) * (s^9 * t^4) + (61440) * (s^9 * t^3) + (12480) * (s^9 * t^2) + (22020096) * (s^8 * t^5) + (110592) * (s^8 * t^4) + (73920) * (s^8 * t^3) + (33030144) * (s^7 * t^6) + (61440) * (s^7 * t^5) + (183936) * (s^7 * t^4) + (8064) * (s^7 * t^1) + (33030144) * (s^6 * t^7) + (245376) * (s^6 * t^5) + (48512) * (s^6 * t^2) + (127) * (s^6 * t^1) + (22020096) * (s^5 * t^8) + (184512) * (s^5 * t^6) + (121731) * (s^5 * t^3) + (381) * (s^5 * t^2) + (256) * (s^5 * t^1) + (9437184) * (s^4 * t^9) + (73920) * (s^4 * t^7) + (162941) * (s^4 * t^4) + (389) * (s^4 * t^3) + (767) * (s^4 * t^2) + (2359296) * (s^3 * t^10) + (12288) * (s^3 * t^8) + (122624) * (s^3 * t^5) + (128) * (s^3 * t^4) + (766) * (s^3 * t^3) + (s^3 * t^0) * (63 - ((64) * (s^1 * t^0))) + (262144) * (s^2 * t^11) + (49152) * (s^2 * t^6) + (256) * (s^2 * t^4) + (s^2 * t^1) * (192 - ((11903) * (s^6 * t^1) + (4096) * (s^6 * t^0) + (72963) * (s^5 * t^2) + (24765) * (s^5 * t^1) + (61440) * (s^4 * t^5) + (184317) * (s^4 * t^3) + (61638) * (s^4 * t^2) + (110592) * (s^3 * t^6) + (246529) * (s^3 * t^4) + (81341) * (s^3 * t^3) + (61440) * (s^2 * t^7) + (184704) * (s^2 * t^5) + (60480) * (s^2 * t^4) + (189) * (s^2 * t^0) + (12288) * (s^1 * t^8) + (73728) * (s^1 * t^6) + (24192) * (s^1 * t^5) + (576) * (s^1 * t^1) + (193) * (s^1 * t^0) + (12288) * (s^0 * t^7) + (4096) * (s^0 * t^6) + (576) * (s^0 * t^2) + (191) * (s^0 * t^1))) + (8192) * (s^1 * t^7) + (s^1 * t^2) * (192 - ((192) * (s^0 * t^2) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_H2 s t (branchP_H2 s t + branchE_H2 s t) := by
      unfold branchF_H2 branchP_H2 branchE_H2
      ring

theorem branch_sign_A0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_A0 s t (branchP_A0 s t - branchE_A0 s t) := by
  have hb2_0 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (64 - ((4096) * (s^1 * t^3) + (8192) * (s^0 * t^4) + (128) * (s^0 * t^2))) := by
    linarith only [hb2_0, hb2_1, hb2_2]
  have hb5_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg5 : 0 < (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by
    linarith only [hb5_0, hb5_1]
  calc
    0 < (128) * (s^1 * t^5) + (64) * (s^1 * t^3) + (s^1 * t^2) * (64 - ((4096) * (s^1 * t^3) + (8192) * (s^0 * t^4) + (128) * (s^0 * t^2))) + (128) * (s^0 * t^6) + (66) * (s^0 * t^4) + (s^0 * t^3) * (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_A0 s t (branchP_A0 s t - branchE_A0 s t) := by
      unfold branchF_A0 branchP_A0 branchE_A0
      ring

theorem branch_sign_A0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_A0 s t (branchP_A0 s t + branchE_A0 s t) := by
  have hb8_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb8_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg8 : 0 < (66 - ((128) * (s^1 * t^1) + (127) * (s^0 * t^2))) := by
    linarith only [hb8_0, hb8_1]
  calc
    0 < (4096) * (s^2 * t^5) + (8192) * (s^1 * t^6) + (128) * (s^1 * t^5) + (64) * (s^1 * t^3) + (64) * (s^1 * t^2) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (62) * (s^0 * t^4) + (s^0 * t^3) * (66 - ((128) * (s^1 * t^1) + (127) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_A0 s t (branchP_A0 s t + branchE_A0 s t) := by
      unfold branchF_A0 branchP_A0 branchE_A0
      ring

theorem branch_sign_A1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_A1 s t (branchP_A1 s t - branchE_A1 s t) := by
  have hb9_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb9_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg9 : 0 < (128 - ((128) * (s^1 * t^1) + (256) * (s^0 * t^2))) := by
    linarith only [hb9_0, hb9_1]
  have hb13_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg13 : 0 < (66 - ((127) * (s^0 * t^2))) := by
    linarith only [hb13_0]
  calc
    0 < (4096) * (s^4 * t^3) + (16384) * (s^3 * t^4) + (24576) * (s^2 * t^5) + (128) * (s^2 * t^4) + (64) * (s^2 * t^2) + (64) * (s^2 * t^1) + (16384) * (s^1 * t^6) + (256) * (s^1 * t^5) + (128) * (s^1 * t^3) + (s^1 * t^2) * (128 - ((128) * (s^1 * t^1) + (256) * (s^0 * t^2))) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (62) * (s^0 * t^4) + (s^0 * t^3) * (66 - ((127) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_A1 s t (branchP_A1 s t - branchE_A1 s t) := by
      unfold branchF_A1 branchP_A1 branchE_A1
      ring

theorem branch_sign_A1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_A1 s t (branchP_A1 s t + branchE_A1 s t) := by
  have hb5_0 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_1 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_2 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_4 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_5 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg5 : 0 < (128 - ((4096) * (s^3 * t^1) + (16384) * (s^2 * t^2) + (24576) * (s^1 * t^3) + (128) * (s^1 * t^1) + (16384) * (s^0 * t^4) + (256) * (s^0 * t^2))) := by
    linarith only [hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5]
  have hb8_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb8_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg8 : 0 < (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by
    linarith only [hb8_0, hb8_1]
  calc
    0 < (128) * (s^2 * t^4) + (64) * (s^2 * t^2) + (64) * (s^2 * t^1) + (256) * (s^1 * t^5) + (128) * (s^1 * t^3) + (s^1 * t^2) * (128 - ((4096) * (s^3 * t^1) + (16384) * (s^2 * t^2) + (24576) * (s^1 * t^3) + (128) * (s^1 * t^1) + (16384) * (s^0 * t^4) + (256) * (s^0 * t^2))) + (128) * (s^0 * t^6) + (66) * (s^0 * t^4) + (s^0 * t^3) * (62 - ((4096) * (s^0 * t^4) + (129) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_A1 s t (branchP_A1 s t + branchE_A1 s t) := by
      unfold branchF_A1 branchP_A1 branchE_A1
      ring

theorem branch_sign_B0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_B0 s t (branchP_B0 s t - branchE_B0 s t) := by
  have hb11_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg11 : 0 < (62 - ((64) * (s^1 * t^0))) := by
    linarith only [hb11_0]
  have hb14_0 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_1 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_2 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_3 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_4 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_5 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_6 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_7 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_8 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_9 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_10 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_11 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_12 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_13 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg14 : 0 < (64 - ((262144) * (s^4 * t^5) + (786432) * (s^3 * t^6) + (8192) * (s^3 * t^3) + (786432) * (s^2 * t^7) + (16768) * (s^2 * t^4) + (4096) * (s^2 * t^2) + (384) * (s^2 * t^1) + (262144) * (s^1 * t^8) + (8575) * (s^1 * t^5) + (8191) * (s^1 * t^3) + (257) * (s^1 * t^2) + (126) * (s^1 * t^0) + (4096) * (s^0 * t^4) + (66) * (s^0 * t^1))) := by
    linarith only [hb14_0, hb14_1, hb14_2, hb14_3, hb14_4, hb14_5, hb14_6, hb14_7, hb14_8, hb14_9, hb14_10, hb14_11, hb14_12, hb14_13]
  calc
    0 < (12288) * (s^3 * t^8) + (12288) * (s^3 * t^7) + (8192) * (s^3 * t^5) + (24576) * (s^2 * t^9) + (24384) * (s^2 * t^8) + (16448) * (s^2 * t^6) + (128) * (s^2 * t^3) + (12288) * (s^1 * t^10) + (12096) * (s^1 * t^9) + (8259) * (s^1 * t^7) + (260) * (s^1 * t^4) + (s^1 * t^2) * (62 - ((64) * (s^1 * t^0))) + (128) * (s^0 * t^6) + (127) * (s^0 * t^5) + (s^0 * t^3) * (64 - ((262144) * (s^4 * t^5) + (786432) * (s^3 * t^6) + (8192) * (s^3 * t^3) + (786432) * (s^2 * t^7) + (16768) * (s^2 * t^4) + (4096) * (s^2 * t^2) + (384) * (s^2 * t^1) + (262144) * (s^1 * t^8) + (8575) * (s^1 * t^5) + (8191) * (s^1 * t^3) + (257) * (s^1 * t^2) + (126) * (s^1 * t^0) + (4096) * (s^0 * t^4) + (66) * (s^0 * t^1))) := by positivity
    _ = (1) * branchF_B0 s t (branchP_B0 s t - branchE_B0 s t) := by
      unfold branchF_B0 branchP_B0 branchE_B0
      ring

theorem branch_sign_B0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_B0 s t (branchP_B0 s t + branchE_B0 s t) := by
  have hb7_0 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_1 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_2 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_3 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_5 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_6 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_7 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_8 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_9 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_10 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_11 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_12 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_13 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_14 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_15 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb7_16 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg7 : 0 < (66 - ((262144) * (s^3 * t^6) + (786432) * (s^2 * t^7) + (12288) * (s^2 * t^6) + (12288) * (s^2 * t^5) + (8192) * (s^2 * t^3) + (786432) * (s^1 * t^8) + (24576) * (s^1 * t^7) + (24768) * (s^1 * t^6) + (16320) * (s^1 * t^4) + (384) * (s^1 * t^2) + (64) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (12288) * (s^0 * t^8) + (12480) * (s^0 * t^7) + (8131) * (s^0 * t^5) + (255) * (s^0 * t^3) + (130) * (s^0 * t^1))) := by
    linarith only [hb7_0, hb7_1, hb7_2, hb7_3, hb7_4, hb7_5, hb7_6, hb7_7, hb7_8, hb7_9, hb7_10, hb7_11, hb7_12, hb7_13, hb7_14, hb7_15, hb7_16]
  have hb11_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg11 : 0 < (64 - ((62) * (s^0 * t^1))) := by
    linarith only [hb11_0]
  calc
    0 < (8192) * (s^3 * t^6) + (16000) * (s^2 * t^7) + (4096) * (s^2 * t^5) + (128) * (s^2 * t^3) + (7807) * (s^1 * t^8) + (8191) * (s^1 * t^6) + (252) * (s^1 * t^4) + (s^1 * t^2) * (66 - ((262144) * (s^3 * t^6) + (786432) * (s^2 * t^7) + (12288) * (s^2 * t^6) + (12288) * (s^2 * t^5) + (8192) * (s^2 * t^3) + (786432) * (s^1 * t^8) + (24576) * (s^1 * t^7) + (24768) * (s^1 * t^6) + (16320) * (s^1 * t^4) + (384) * (s^1 * t^2) + (64) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (12288) * (s^0 * t^8) + (12480) * (s^0 * t^7) + (8131) * (s^0 * t^5) + (255) * (s^0 * t^3) + (130) * (s^0 * t^1))) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (129) * (s^0 * t^5) + (s^0 * t^3) * (64 - ((62) * (s^0 * t^1))) := by positivity
    _ = (-1) * branchF_B0 s t (branchP_B0 s t + branchE_B0 s t) := by
      unfold branchF_B0 branchP_B0 branchE_B0
      ring

theorem branch_sign_B1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_B1 s t (branchP_B1 s t - branchE_B1 s t) := by
  have hb27_0 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_1 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_2 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_3 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_4 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_5 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_6 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_7 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_8 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_9 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_10 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_11 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg27 : 0 < (130 - ((24576) * (s^5 * t^3) + (86016) * (s^4 * t^4) + (4096) * (s^4 * t^2) + (98304) * (s^3 * t^5) + (17160) * (s^3 * t^3) + (24576) * (s^2 * t^6) + (25716) * (s^2 * t^4) + (60) * (s^2 * t^1) + (16390) * (s^1 * t^5) + (64) * (s^1 * t^0) + (3711) * (s^0 * t^6) + (130) * (s^0 * t^1))) := by
    linarith only [hb27_0, hb27_1, hb27_2, hb27_3, hb27_4, hb27_5, hb27_6, hb27_7, hb27_8, hb27_9, hb27_10, hb27_11]
  have hb31_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg31 : 0 < (64 - ((62) * (s^0 * t^1))) := by
    linarith only [hb31_0]
  calc
    0 < (262144) * (s^7 * t^5) + (1572864) * (s^6 * t^6) + (3932160) * (s^5 * t^7) + (13056) * (s^5 * t^5) + (4096) * (s^5 * t^3) + (5242880) * (s^4 * t^8) + (49920) * (s^4 * t^6) + (16640) * (s^4 * t^4) + (3840) * (s^4 * t^3) + (3932160) * (s^3 * t^9) + (73152) * (s^3 * t^7) + (25164) * (s^3 * t^5) + (15868) * (s^3 * t^4) + (1572864) * (s^2 * t^10) + (24576) * (s^2 * t^9) + (48768) * (s^2 * t^8) + (16756) * (s^2 * t^6) + (24318) * (s^2 * t^5) + (126) * (s^2 * t^3) + (64) * (s^2 * t^1) + (262144) * (s^1 * t^11) + (12288) * (s^1 * t^10) + (12480) * (s^1 * t^9) + (4163) * (s^1 * t^7) + (16386) * (s^1 * t^6) + (192) * (s^1 * t^5) + (254) * (s^1 * t^4) + (s^1 * t^2) * (130 - ((24576) * (s^5 * t^3) + (86016) * (s^4 * t^4) + (4096) * (s^4 * t^2) + (98304) * (s^3 * t^5) + (17160) * (s^3 * t^3) + (24576) * (s^2 * t^6) + (25716) * (s^2 * t^4) + (60) * (s^2 * t^1) + (16390) * (s^1 * t^5) + (64) * (s^1 * t^0) + (3711) * (s^0 * t^6) + (130) * (s^0 * t^1))) + (4096) * (s^0 * t^7) + (128) * (s^0 * t^6) + (129) * (s^0 * t^5) + (s^0 * t^3) * (64 - ((62) * (s^0 * t^1))) := by positivity
    _ = (-1) * branchF_B1 s t (branchP_B1 s t - branchE_B1 s t) := by
      unfold branchF_B1 branchP_B1 branchE_B1
      ring

theorem branch_sign_B1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_B1 s t (branchP_B1 s t + branchE_B1 s t) := by
  have hb20_0 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_2 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_3 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_4 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_5 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_6 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_7 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_8 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_9 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_10 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_11 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_12 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_13 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_14 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_15 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_16 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_17 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_18 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg20 : 0 < (126 - ((11520) * (s^4 * t^3) + (4096) * (s^4 * t^1) + (48384) * (s^3 * t^4) + (16128) * (s^3 * t^2) + (4352) * (s^3 * t^1) + (74304) * (s^2 * t^5) + (24012) * (s^2 * t^3) + (16892) * (s^2 * t^2) + (68) * (s^2 * t^1) + (24576) * (s^1 * t^7) + (49536) * (s^1 * t^6) + (15988) * (s^1 * t^4) + (24830) * (s^1 * t^3) + (64) * (s^1 * t^0) + (12288) * (s^0 * t^8) + (12096) * (s^0 * t^7) + (4035) * (s^0 * t^5) + (16386) * (s^0 * t^4) + (126) * (s^0 * t^1))) := by
    linarith only [hb20_0, hb20_1, hb20_2, hb20_3, hb20_4, hb20_5, hb20_6, hb20_7, hb20_8, hb20_9, hb20_10, hb20_11, hb20_12, hb20_13, hb20_14, hb20_15, hb20_16, hb20_17, hb20_18]
  have hb23_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (64 - ((4096) * (s^0 * t^4) + (66) * (s^0 * t^1))) := by
    linarith only [hb23_0, hb23_1]
  calc
    0 < (262144) * (s^7 * t^5) + (1572864) * (s^6 * t^6) + (24576) * (s^6 * t^5) + (3932160) * (s^5 * t^7) + (86016) * (s^5 * t^6) + (4096) * (s^5 * t^4) + (5242880) * (s^4 * t^8) + (98304) * (s^4 * t^7) + (15624) * (s^4 * t^5) + (3932160) * (s^3 * t^9) + (24576) * (s^3 * t^8) + (23412) * (s^3 * t^6) + (1572864) * (s^2 * t^10) + (16390) * (s^2 * t^7) + (130) * (s^2 * t^3) + (64) * (s^2 * t^1) + (262144) * (s^1 * t^11) + (4479) * (s^1 * t^8) + (192) * (s^1 * t^5) + (258) * (s^1 * t^4) + (s^1 * t^2) * (126 - ((11520) * (s^4 * t^3) + (4096) * (s^4 * t^1) + (48384) * (s^3 * t^4) + (16128) * (s^3 * t^2) + (4352) * (s^3 * t^1) + (74304) * (s^2 * t^5) + (24012) * (s^2 * t^3) + (16892) * (s^2 * t^2) + (68) * (s^2 * t^1) + (24576) * (s^1 * t^7) + (49536) * (s^1 * t^6) + (15988) * (s^1 * t^4) + (24830) * (s^1 * t^3) + (64) * (s^1 * t^0) + (12288) * (s^0 * t^8) + (12096) * (s^0 * t^7) + (4035) * (s^0 * t^5) + (16386) * (s^0 * t^4) + (126) * (s^0 * t^1))) + (128) * (s^0 * t^6) + (127) * (s^0 * t^5) + (s^0 * t^3) * (64 - ((4096) * (s^0 * t^4) + (66) * (s^0 * t^1))) := by positivity
    _ = (1) * branchF_B1 s t (branchP_B1 s t + branchE_B1 s t) := by
      unfold branchF_B1 branchP_B1 branchE_B1
      ring

theorem branch_sign_B2_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_B2 s t (branchP_B2 s t - branchE_B2 s t) := by
  have hb22_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg22 : 0 < (64 - ((64) * (s^1 * t^0))) := by
    linarith only [hb22_0]
  have hb24_0 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_1 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_2 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_3 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_4 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_5 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_6 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_7 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_8 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_9 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_10 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_11 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_12 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_13 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_14 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_15 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg24 : 0 < (128 - ((4096) * (s^5 * t^2) + (16376) * (s^4 * t^3) + (7936) * (s^4 * t^1) + (24576) * (s^3 * t^4) + (32260) * (s^3 * t^2) + (444) * (s^3 * t^1) + (16384) * (s^2 * t^5) + (48896) * (s^2 * t^3) + (896) * (s^2 * t^2) + (6) * (s^2 * t^1) + (4096) * (s^1 * t^6) + (32768) * (s^1 * t^4) + (448) * (s^1 * t^3) + (126) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^1))) := by
    linarith only [hb24_0, hb24_1, hb24_2, hb24_3, hb24_4, hb24_5, hb24_6, hb24_7, hb24_8, hb24_9, hb24_10, hb24_11, hb24_12, hb24_13, hb24_14, hb24_15]
  calc
    0 < (262144) * (s^8 * t^5) + (1572864) * (s^7 * t^6) + (24576) * (s^7 * t^5) + (3932160) * (s^6 * t^7) + (98304) * (s^6 * t^6) + (768) * (s^6 * t^5) + (4096) * (s^6 * t^3) + (5242880) * (s^5 * t^8) + (147456) * (s^5 * t^7) + (1536) * (s^5 * t^6) + (16128) * (s^5 * t^4) + (3932160) * (s^4 * t^9) + (98304) * (s^4 * t^8) + (768) * (s^4 * t^7) + (24064) * (s^4 * t^5) + (1572864) * (s^3 * t^10) + (24576) * (s^3 * t^9) + (16128) * (s^3 * t^6) + (64) * (s^3 * t^2) + (262144) * (s^2 * t^11) + (4096) * (s^2 * t^7) + (128) * (s^2 * t^3) + (s^2 * t^1) * (64 - ((64) * (s^1 * t^0))) + (64) * (s^1 * t^4) + (s^1 * t^2) * (128 - ((4096) * (s^5 * t^2) + (16376) * (s^4 * t^3) + (7936) * (s^4 * t^1) + (24576) * (s^3 * t^4) + (32260) * (s^3 * t^2) + (444) * (s^3 * t^1) + (16384) * (s^2 * t^5) + (48896) * (s^2 * t^3) + (896) * (s^2 * t^2) + (6) * (s^2 * t^1) + (4096) * (s^1 * t^6) + (32768) * (s^1 * t^4) + (448) * (s^1 * t^3) + (126) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_B2 s t (branchP_B2 s t - branchE_B2 s t) := by
      unfold branchF_B2 branchP_B2 branchE_B2
      ring

theorem branch_sign_B2_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_B2 s t (branchP_B2 s t + branchE_B2 s t) := by
  have hb22_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg22 : 0 < (64 - ((64) * (s^1 * t^0))) := by
    linarith only [hb22_0]
  have hb25_0 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_1 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_2 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_3 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_4 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_5 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_6 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_7 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_8 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_9 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_10 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_11 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_12 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_13 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg25 : 0 < (128 - ((24576) * (s^6 * t^3) + (98304) * (s^5 * t^4) + (4096) * (s^5 * t^1) + (147456) * (s^4 * t^5) + (16640) * (s^4 * t^2) + (98304) * (s^3 * t^6) + (25088) * (s^3 * t^3) + (452) * (s^3 * t^1) + (24576) * (s^2 * t^7) + (16640) * (s^2 * t^4) + (896) * (s^2 * t^2) + (4096) * (s^1 * t^5) + (448) * (s^1 * t^3) + (130) * (s^1 * t^0) + (64) * (s^0 * t^1))) := by
    linarith only [hb25_0, hb25_1, hb25_2, hb25_3, hb25_4, hb25_5, hb25_6, hb25_7, hb25_8, hb25_9, hb25_10, hb25_11, hb25_12, hb25_13, hb25_14]
  calc
    0 < (262144) * (s^8 * t^5) + (1572864) * (s^7 * t^6) + (3932160) * (s^6 * t^7) + (768) * (s^6 * t^5) + (4096) * (s^6 * t^4) + (5242880) * (s^5 * t^8) + (1536) * (s^5 * t^6) + (16376) * (s^5 * t^5) + (8448) * (s^5 * t^3) + (3932160) * (s^4 * t^9) + (768) * (s^4 * t^7) + (24576) * (s^4 * t^6) + (33284) * (s^4 * t^4) + (1572864) * (s^3 * t^10) + (16384) * (s^3 * t^7) + (49408) * (s^3 * t^5) + (6) * (s^3 * t^3) + (64) * (s^3 * t^2) + (262144) * (s^2 * t^11) + (4096) * (s^2 * t^8) + (32768) * (s^2 * t^6) + (128) * (s^2 * t^3) + (s^2 * t^1) * (64 - ((64) * (s^1 * t^0))) + (8192) * (s^1 * t^7) + (64) * (s^1 * t^4) + (s^1 * t^2) * (128 - ((24576) * (s^6 * t^3) + (98304) * (s^5 * t^4) + (4096) * (s^5 * t^1) + (147456) * (s^4 * t^5) + (16640) * (s^4 * t^2) + (98304) * (s^3 * t^6) + (25088) * (s^3 * t^3) + (452) * (s^3 * t^1) + (24576) * (s^2 * t^7) + (16640) * (s^2 * t^4) + (896) * (s^2 * t^2) + (4096) * (s^1 * t^5) + (448) * (s^1 * t^3) + (130) * (s^1 * t^0) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_B2 s t (branchP_B2 s t + branchE_B2 s t) := by
      unfold branchF_B2 branchP_B2 branchE_B2
      ring

theorem branch_sign_Plus0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_Plus0 s t (branchP_Plus0 s t - branchE_Plus0 s t) := by
  have hb12_0 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_1 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_2 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_3 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_4 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_5 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_6 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_7 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_8 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_9 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_10 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_11 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg12 : 0 < (62 - ((262144) * (s^3 * t^6) + (786432) * (s^2 * t^7) + (24576) * (s^2 * t^5) + (786432) * (s^1 * t^8) + (49920) * (s^1 * t^6) + (4096) * (s^1 * t^3) + (128) * (s^1 * t^1) + (64) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (25344) * (s^0 * t^7) + (8160) * (s^0 * t^4) + (390) * (s^0 * t^2))) := by
    linarith only [hb12_0, hb12_1, hb12_2, hb12_3, hb12_4, hb12_5, hb12_6, hb12_7, hb12_8, hb12_9, hb12_10, hb12_11]
  have hb15_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg15 : 0 < (58 - ((4096) * (s^0 * t^4) + (260) * (s^0 * t^2))) := by
    linarith only [hb15_0, hb15_1]
  calc
    0 < (24576) * (s^3 * t^8) + (8192) * (s^3 * t^6) + (8192) * (s^3 * t^5) + (49152) * (s^2 * t^9) + (17920) * (s^2 * t^7) + (15104) * (s^2 * t^6) + (448) * (s^2 * t^4) + (24576) * (s^1 * t^10) + (9736) * (s^1 * t^8) + (6888) * (s^1 * t^7) + (688) * (s^1 * t^5) + (10) * (s^1 * t^3) + (s^1 * t^2) * (62 - ((262144) * (s^3 * t^6) + (786432) * (s^2 * t^7) + (24576) * (s^2 * t^5) + (786432) * (s^1 * t^8) + (49920) * (s^1 * t^6) + (4096) * (s^1 * t^3) + (128) * (s^1 * t^1) + (64) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (25344) * (s^0 * t^7) + (8160) * (s^0 * t^4) + (390) * (s^0 * t^2))) + (256) * (s^0 * t^6) + (72) * (s^0 * t^4) + (s^0 * t^3) * (58 - ((4096) * (s^0 * t^4) + (260) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_Plus0 s t (branchP_Plus0 s t - branchE_Plus0 s t) := by
      unfold branchF_Plus0 branchP_Plus0 branchE_Plus0
      ring

theorem branch_sign_Plus0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_Plus0 s t (branchP_Plus0 s t + branchE_Plus0 s t) := by
  have hb7_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg7 : 0 < (66 - ((64) * (s^1 * t^0))) := by
    linarith only [hb7_0]
  have hb11_0 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_1 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_2 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_3 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_4 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_5 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_6 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_7 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_8 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_9 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_10 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_11 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_12 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_13 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_14 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_15 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb11_16 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg11 : 0 < (70 - ((262144) * (s^4 * t^5) + (786432) * (s^3 * t^6) + (24576) * (s^3 * t^5) + (8192) * (s^3 * t^3) + (8192) * (s^3 * t^2) + (786432) * (s^2 * t^7) + (49152) * (s^2 * t^6) + (14848) * (s^2 * t^4) + (17664) * (s^2 * t^3) + (128) * (s^2 * t^0) + (262144) * (s^1 * t^8) + (24576) * (s^1 * t^7) + (6664) * (s^1 * t^5) + (9448) * (s^1 * t^4) + (378) * (s^1 * t^1) + (10) * (s^1 * t^0) + (252) * (s^0 * t^2))) := by
    linarith only [hb11_0, hb11_1, hb11_2, hb11_3, hb11_4, hb11_5, hb11_6, hb11_7, hb11_8, hb11_9, hb11_10, hb11_11, hb11_12, hb11_13, hb11_14, hb11_15, hb11_16]
  calc
    0 < (24576) * (s^3 * t^7) + (48384) * (s^2 * t^8) + (4096) * (s^2 * t^5) + (448) * (s^2 * t^4) + (23808) * (s^1 * t^9) + (8160) * (s^1 * t^6) + (720) * (s^1 * t^5) + (s^1 * t^2) * (66 - ((64) * (s^1 * t^0))) + (4096) * (s^0 * t^7) + (256) * (s^0 * t^6) + (56) * (s^0 * t^4) + (s^0 * t^3) * (70 - ((262144) * (s^4 * t^5) + (786432) * (s^3 * t^6) + (24576) * (s^3 * t^5) + (8192) * (s^3 * t^3) + (8192) * (s^3 * t^2) + (786432) * (s^2 * t^7) + (49152) * (s^2 * t^6) + (14848) * (s^2 * t^4) + (17664) * (s^2 * t^3) + (128) * (s^2 * t^0) + (262144) * (s^1 * t^8) + (24576) * (s^1 * t^7) + (6664) * (s^1 * t^5) + (9448) * (s^1 * t^4) + (378) * (s^1 * t^1) + (10) * (s^1 * t^0) + (252) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_Plus0 s t (branchP_Plus0 s t + branchE_Plus0 s t) := by
      unfold branchF_Plus0 branchP_Plus0 branchE_Plus0
      ring

theorem branch_sign_Plus1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_Plus1 s t (branchP_Plus1 s t - branchE_Plus1 s t) := by
  have hb33_0 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_1 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_2 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_3 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_4 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_5 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb33_6 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg33 : 0 < (130 - ((23808) * (s^4 * t^3) + (95232) * (s^3 * t^4) + (142848) * (s^2 * t^5) + (95232) * (s^1 * t^6) + (260) * (s^1 * t^1) + (23808) * (s^0 * t^7) + (508) * (s^0 * t^2))) := by
    linarith only [hb33_0, hb33_1, hb33_2, hb33_3, hb33_4, hb33_5, hb33_6]
  have hb37_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg37 : 0 < (70 - ((252) * (s^0 * t^2))) := by
    linarith only [hb37_0]
  calc
    0 < (262144) * (s^7 * t^5) + (1572864) * (s^6 * t^6) + (24576) * (s^6 * t^5) + (3932160) * (s^5 * t^7) + (122880) * (s^5 * t^6) + (4096) * (s^5 * t^4) + (4096) * (s^5 * t^3) + (5242880) * (s^4 * t^8) + (245760) * (s^4 * t^7) + (14856) * (s^4 * t^5) + (16640) * (s^4 * t^4) + (4352) * (s^4 * t^3) + (3932160) * (s^3 * t^9) + (245760) * (s^3 * t^8) + (19992) * (s^3 * t^6) + (26088) * (s^3 * t^5) + (16900) * (s^3 * t^4) + (4) * (s^3 * t^3) + (1572864) * (s^2 * t^10) + (122880) * (s^2 * t^9) + (11800) * (s^2 * t^7) + (18640) * (s^2 * t^6) + (24864) * (s^2 * t^5) + (256) * (s^2 * t^4) + (64) * (s^2 * t^2) + (64) * (s^2 * t^1) + (262144) * (s^1 * t^11) + (24576) * (s^1 * t^10) + (2568) * (s^1 * t^8) + (5096) * (s^1 * t^7) + (16412) * (s^1 * t^6) + (500) * (s^1 * t^5) + (124) * (s^1 * t^3) + (s^1 * t^2) * (130 - ((23808) * (s^4 * t^3) + (95232) * (s^3 * t^4) + (142848) * (s^2 * t^5) + (95232) * (s^1 * t^6) + (260) * (s^1 * t^1) + (23808) * (s^0 * t^7) + (508) * (s^0 * t^2))) + (4096) * (s^0 * t^7) + (256) * (s^0 * t^6) + (56) * (s^0 * t^4) + (s^0 * t^3) * (70 - ((252) * (s^0 * t^2))) := by positivity
    _ = (-1) * branchF_Plus1 s t (branchP_Plus1 s t - branchE_Plus1 s t) := by
      unfold branchF_Plus1 branchP_Plus1 branchE_Plus1
      ring

theorem branch_sign_Plus1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_Plus1 s t (branchP_Plus1 s t + branchE_Plus1 s t) := by
  have hb17_0 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_1 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_2 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_3 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_4 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_5 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_6 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_7 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_8 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_9 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_10 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_11 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_12 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_13 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_14 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_15 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_16 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_17 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_18 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_19 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_20 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_21 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_22 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg17 : 0 < (126 - ((24576) * (s^5 * t^3) + (122880) * (s^4 * t^4) + (4096) * (s^4 * t^2) + (4096) * (s^4 * t^1) + (245760) * (s^3 * t^5) + (17928) * (s^3 * t^3) + (16128) * (s^3 * t^2) + (3840) * (s^3 * t^1) + (245760) * (s^2 * t^6) + (29208) * (s^2 * t^4) + (23016) * (s^2 * t^3) + (15876) * (s^2 * t^2) + (4) * (s^2 * t^1) + (122880) * (s^1 * t^7) + (21016) * (s^1 * t^5) + (14032) * (s^1 * t^4) + (24352) * (s^1 * t^3) + (252) * (s^1 * t^1) + (24576) * (s^0 * t^8) + (5640) * (s^0 * t^6) + (3048) * (s^0 * t^5) + (16412) * (s^0 * t^4) + (516) * (s^0 * t^2))) := by
    linarith only [hb17_0, hb17_1, hb17_2, hb17_3, hb17_4, hb17_5, hb17_6, hb17_7, hb17_8, hb17_9, hb17_10, hb17_11, hb17_12, hb17_13, hb17_14, hb17_15, hb17_16, hb17_17, hb17_18, hb17_19, hb17_20, hb17_21, hb17_22]
  have hb20_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg20 : 0 < (58 - ((4096) * (s^0 * t^4) + (260) * (s^0 * t^2))) := by
    linarith only [hb20_0, hb20_1]
  calc
    0 < (262144) * (s^7 * t^5) + (1572864) * (s^6 * t^6) + (3932160) * (s^5 * t^7) + (25344) * (s^5 * t^5) + (5242880) * (s^4 * t^8) + (101376) * (s^4 * t^6) + (3932160) * (s^3 * t^9) + (152064) * (s^3 * t^7) + (1572864) * (s^2 * t^10) + (101376) * (s^2 * t^8) + (256) * (s^2 * t^4) + (64) * (s^2 * t^2) + (64) * (s^2 * t^1) + (262144) * (s^1 * t^11) + (25344) * (s^1 * t^9) + (524) * (s^1 * t^5) + (132) * (s^1 * t^3) + (s^1 * t^2) * (126 - ((24576) * (s^5 * t^3) + (122880) * (s^4 * t^4) + (4096) * (s^4 * t^2) + (4096) * (s^4 * t^1) + (245760) * (s^3 * t^5) + (17928) * (s^3 * t^3) + (16128) * (s^3 * t^2) + (3840) * (s^3 * t^1) + (245760) * (s^2 * t^6) + (29208) * (s^2 * t^4) + (23016) * (s^2 * t^3) + (15876) * (s^2 * t^2) + (4) * (s^2 * t^1) + (122880) * (s^1 * t^7) + (21016) * (s^1 * t^5) + (14032) * (s^1 * t^4) + (24352) * (s^1 * t^3) + (252) * (s^1 * t^1) + (24576) * (s^0 * t^8) + (5640) * (s^0 * t^6) + (3048) * (s^0 * t^5) + (16412) * (s^0 * t^4) + (516) * (s^0 * t^2))) + (256) * (s^0 * t^6) + (72) * (s^0 * t^4) + (s^0 * t^3) * (58 - ((4096) * (s^0 * t^4) + (260) * (s^0 * t^2))) := by positivity
    _ = (1) * branchF_Plus1 s t (branchP_Plus1 s t + branchE_Plus1 s t) := by
      unfold branchF_Plus1 branchP_Plus1 branchE_Plus1
      ring

theorem branch_sign_Plus2_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_Plus2 s t (branchP_Plus2 s t - branchE_Plus2 s t) := by
  have hb23_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (64 - ((64) * (s^1 * t^0))) := by
    linarith only [hb23_0]
  have hb24_0 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_1 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_2 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_3 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_4 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_5 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_6 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_7 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_8 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_9 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_10 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_11 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_12 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_13 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_14 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_15 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg24 : 0 < (128 - ((24576) * (s^6 * t^3) + (98304) * (s^5 * t^4) + (147456) * (s^4 * t^5) + (8448) * (s^4 * t^1) + (98304) * (s^3 * t^6) + (33276) * (s^3 * t^2) + (24576) * (s^2 * t^7) + (49408) * (s^2 * t^3) + (8) * (s^2 * t^1) + (64) * (s^2 * t^0) + (32768) * (s^1 * t^4) + (128) * (s^1 * t^1) + (126) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^2) + (64) * (s^0 * t^1))) := by
    linarith only [hb24_0, hb24_1, hb24_2, hb24_3, hb24_4, hb24_5, hb24_6, hb24_7, hb24_8, hb24_9, hb24_10, hb24_11, hb24_12, hb24_13, hb24_14, hb24_15]
  calc
    0 < (262144) * (s^8 * t^5) + (1572864) * (s^7 * t^6) + (3932160) * (s^6 * t^7) + (768) * (s^6 * t^5) + (4096) * (s^6 * t^4) + (4096) * (s^6 * t^3) + (5242880) * (s^5 * t^8) + (1536) * (s^5 * t^6) + (16376) * (s^5 * t^5) + (16128) * (s^5 * t^4) + (3932160) * (s^4 * t^9) + (768) * (s^4 * t^7) + (24576) * (s^4 * t^6) + (24064) * (s^4 * t^5) + (516) * (s^4 * t^3) + (1572864) * (s^3 * t^10) + (16384) * (s^3 * t^7) + (16128) * (s^3 * t^6) + (1024) * (s^3 * t^4) + (262144) * (s^2 * t^11) + (4096) * (s^2 * t^8) + (4096) * (s^2 * t^7) + (512) * (s^2 * t^5) + (s^2 * t^1) * (64 - ((64) * (s^1 * t^0))) + (s^1 * t^2) * (128 - ((24576) * (s^6 * t^3) + (98304) * (s^5 * t^4) + (147456) * (s^4 * t^5) + (8448) * (s^4 * t^1) + (98304) * (s^3 * t^6) + (33276) * (s^3 * t^2) + (24576) * (s^2 * t^7) + (49408) * (s^2 * t^3) + (8) * (s^2 * t^1) + (64) * (s^2 * t^0) + (32768) * (s^1 * t^4) + (128) * (s^1 * t^1) + (126) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^2) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_Plus2 s t (branchP_Plus2 s t - branchE_Plus2 s t) := by
      unfold branchF_Plus2 branchP_Plus2 branchE_Plus2
      ring

theorem branch_sign_Plus2_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_Plus2 s t (branchP_Plus2 s t + branchE_Plus2 s t) := by
  have hb23_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (64 - ((64) * (s^1 * t^0))) := by
    linarith only [hb23_0]
  have hb25_0 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_1 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_2 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_3 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_4 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_5 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_6 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_7 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_8 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_9 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_10 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_11 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_12 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_13 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb25_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg25 : 0 < (128 - ((4096) * (s^5 * t^2) + (4096) * (s^5 * t^1) + (16376) * (s^4 * t^3) + (16640) * (s^4 * t^2) + (24576) * (s^3 * t^4) + (25088) * (s^3 * t^3) + (16384) * (s^2 * t^5) + (16640) * (s^2 * t^4) + (64) * (s^2 * t^0) + (4096) * (s^1 * t^6) + (4096) * (s^1 * t^5) + (128) * (s^1 * t^1) + (130) * (s^1 * t^0) + (64) * (s^0 * t^2) + (64) * (s^0 * t^1))) := by
    linarith only [hb25_0, hb25_1, hb25_2, hb25_3, hb25_4, hb25_5, hb25_6, hb25_7, hb25_8, hb25_9, hb25_10, hb25_11, hb25_12, hb25_13, hb25_14]
  calc
    0 < (262144) * (s^8 * t^5) + (1572864) * (s^7 * t^6) + (24576) * (s^7 * t^5) + (3932160) * (s^6 * t^7) + (98304) * (s^6 * t^6) + (768) * (s^6 * t^5) + (5242880) * (s^5 * t^8) + (147456) * (s^5 * t^7) + (1536) * (s^5 * t^6) + (7936) * (s^5 * t^3) + (3932160) * (s^4 * t^9) + (98304) * (s^4 * t^8) + (768) * (s^4 * t^7) + (32252) * (s^4 * t^4) + (508) * (s^4 * t^3) + (1572864) * (s^3 * t^10) + (24576) * (s^3 * t^9) + (48896) * (s^3 * t^5) + (1024) * (s^3 * t^4) + (8) * (s^3 * t^3) + (262144) * (s^2 * t^11) + (32768) * (s^2 * t^6) + (512) * (s^2 * t^5) + (s^2 * t^1) * (64 - ((64) * (s^1 * t^0))) + (8192) * (s^1 * t^7) + (s^1 * t^2) * (128 - ((4096) * (s^5 * t^2) + (4096) * (s^5 * t^1) + (16376) * (s^4 * t^3) + (16640) * (s^4 * t^2) + (24576) * (s^3 * t^4) + (25088) * (s^3 * t^3) + (16384) * (s^2 * t^5) + (16640) * (s^2 * t^4) + (64) * (s^2 * t^0) + (4096) * (s^1 * t^6) + (4096) * (s^1 * t^5) + (128) * (s^1 * t^1) + (130) * (s^1 * t^0) + (64) * (s^0 * t^2) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_Plus2 s t (branchP_Plus2 s t + branchE_Plus2 s t) := by
      unfold branchF_Plus2 branchP_Plus2 branchE_Plus2
      ring

theorem branch_sign_I0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_I0 s t (branchP_I0 s t - branchE_I0 s t) := by
  have hb9_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb9_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb9_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg9 : 0 < (127 - ((4096) * (s^3 * t^0) + (64) * (s^2 * t^0) + (((513:ℝ)/4)) * (s^1 * t^0))) := by
    linarith only [hb9_0, hb9_1, hb9_2]
  have hb12_0 : (s^8 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_1 : (s^7 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_2 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_3 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_4 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_5 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb12_6 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg12 : 0 < (382 - ((262144) * (s^8 * t^0) + (6144) * (s^7 * t^0) + (12336) * (s^6 * t^0) + (((3:ℝ)/4)) * (s^4 * t^0) + (((96771:ℝ)/4)) * (s^3 * t^0) + (318) * (s^2 * t^0) + (382) * (s^1 * t^0))) := by
    linarith only [hb12_0, hb12_1, hb12_2, hb12_3, hb12_4, hb12_5, hb12_6]
  have hb14_0 : (s^8 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_1 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_2 : (s^7 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_3 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_4 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_5 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_6 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_7 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_8 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_9 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_10 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_11 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_12 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_13 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_14 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_15 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_16 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_17 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_18 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_19 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_20 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_21 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_22 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_23 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_24 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_25 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_26 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_27 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_28 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_29 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg14 : 0 < (384 - ((2359296) * (s^8 * t^0) + (9437184) * (s^7 * t^1) + (24576) * (s^7 * t^0) + (22020096) * (s^6 * t^2) + (18432) * (s^6 * t^1) + (73680) * (s^6 * t^0) + (33030144) * (s^5 * t^3) + (184080) * (s^5 * t^1) + (33030144) * (s^4 * t^4) + (245808) * (s^4 * t^2) + (381) * (s^4 * t^0) + (22020096) * (s^3 * t^5) + (184704) * (s^3 * t^3) + (1155) * (s^3 * t^1) + (60288) * (s^3 * t^0) + (9437184) * (s^2 * t^6) + (73920) * (s^2 * t^4) + (1152) * (s^2 * t^2) + (80765) * (s^2 * t^1) + (582) * (s^2 * t^0) + (2359296) * (s^1 * t^7) + (12288) * (s^1 * t^5) + (384) * (s^1 * t^3) + (61056) * (s^1 * t^2) + (448) * (s^1 * t^1) + (381) * (s^1 * t^0) + (262144) * (s^0 * t^8) + (24576) * (s^0 * t^3) + (128) * (s^0 * t^2) + (128) * (s^0 * t^1))) := by
    linarith only [hb14_0, hb14_1, hb14_2, hb14_3, hb14_4, hb14_5, hb14_6, hb14_7, hb14_8, hb14_9, hb14_10, hb14_11, hb14_12, hb14_13, hb14_14, hb14_15, hb14_16, hb14_17, hb14_18, hb14_19, hb14_20, hb14_21, hb14_22, hb14_23, hb14_24, hb14_25, hb14_26, hb14_27, hb14_28, hb14_29]
  have hb15_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg15 : 0 < (128 - ((4096) * (s^0 * t^3))) := by
    linarith only [hb15_0]
  calc
    0 < (((96767:ℝ)/8)) * (s^7 * t^1) + (61440) * (s^6 * t^4) + (((294147:ℝ)/4)) * (s^6 * t^2) + (153600) * (s^5 * t^5) + (((369789:ℝ)/2)) * (s^5 * t^3) + (147456) * (s^4 * t^6) + (246721) * (s^4 * t^4) + (67584) * (s^3 * t^7) + (184704) * (s^3 * t^5) + (s^3 * t^0) * (127 - ((4096) * (s^3 * t^0) + (64) * (s^2 * t^0) + (((513:ℝ)/4)) * (s^1 * t^0))) + (12288) * (s^2 * t^8) + (73728) * (s^2 * t^6) + (s^2 * t^1) * (382 - ((262144) * (s^8 * t^0) + (6144) * (s^7 * t^0) + (12336) * (s^6 * t^0) + (((3:ℝ)/4)) * (s^4 * t^0) + (((96771:ℝ)/4)) * (s^3 * t^0) + (318) * (s^2 * t^0) + (382) * (s^1 * t^0))) + (12288) * (s^1 * t^7) + (s^1 * t^2) * (384 - ((2359296) * (s^8 * t^0) + (9437184) * (s^7 * t^1) + (24576) * (s^7 * t^0) + (22020096) * (s^6 * t^2) + (18432) * (s^6 * t^1) + (73680) * (s^6 * t^0) + (33030144) * (s^5 * t^3) + (184080) * (s^5 * t^1) + (33030144) * (s^4 * t^4) + (245808) * (s^4 * t^2) + (381) * (s^4 * t^0) + (22020096) * (s^3 * t^5) + (184704) * (s^3 * t^3) + (1155) * (s^3 * t^1) + (60288) * (s^3 * t^0) + (9437184) * (s^2 * t^6) + (73920) * (s^2 * t^4) + (1152) * (s^2 * t^2) + (80765) * (s^2 * t^1) + (582) * (s^2 * t^0) + (2359296) * (s^1 * t^7) + (12288) * (s^1 * t^5) + (384) * (s^1 * t^3) + (61056) * (s^1 * t^2) + (448) * (s^1 * t^1) + (381) * (s^1 * t^0) + (262144) * (s^0 * t^8) + (24576) * (s^0 * t^3) + (128) * (s^0 * t^2) + (128) * (s^0 * t^1))) + (s^0 * t^3) * (128 - ((4096) * (s^0 * t^3))) := by positivity
    _ = (1) * branchF_I0 s t (branchP_I0 s t - branchE_I0 s t) := by
      unfold branchF_I0 branchP_I0 branchE_I0
      ring

theorem branch_sign_I0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_I0 s t (branchP_I0 s t + branchE_I0 s t) := by
  have hb14_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb14_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg14 : 0 < (129 - ((64) * (s^2 * t^0) + (((511:ℝ)/4)) * (s^1 * t^0))) := by
    linarith only [hb14_0, hb14_1]
  have hb17_0 : (s^8 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_1 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_2 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_3 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_4 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_5 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_6 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_7 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_8 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_9 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_10 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_11 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_12 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_13 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_14 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_15 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_16 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_17 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_18 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_19 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_20 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_21 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_22 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_23 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_24 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_25 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_26 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_27 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_28 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg17 : 0 < (386 - ((262144) * (s^8 * t^0) + (2359296) * (s^7 * t^1) + (9437184) * (s^6 * t^2) + (22020096) * (s^5 * t^3) + (((99839:ℝ)/8)) * (s^5 * t^0) + (33030144) * (s^4 * t^4) + (61440) * (s^4 * t^3) + (((295683:ℝ)/4)) * (s^4 * t^1) + (33030144) * (s^3 * t^5) + (153600) * (s^3 * t^4) + (((367485:ℝ)/2)) * (s^3 * t^2) + (387) * (s^3 * t^1) + (22020096) * (s^2 * t^6) + (147456) * (s^2 * t^5) + (244801) * (s^2 * t^3) + (1149) * (s^2 * t^2) + (322) * (s^2 * t^0) + (9437184) * (s^1 * t^7) + (67584) * (s^1 * t^6) + (183936) * (s^1 * t^4) + (1152) * (s^1 * t^3) + (570) * (s^1 * t^1) + (386) * (s^1 * t^0) + (2359296) * (s^0 * t^8) + (12288) * (s^0 * t^7) + (73728) * (s^0 * t^5) + (384) * (s^0 * t^4) + (448) * (s^0 * t^2) + (387) * (s^0 * t^1))) := by
    linarith only [hb17_0, hb17_1, hb17_2, hb17_3, hb17_4, hb17_5, hb17_6, hb17_7, hb17_8, hb17_9, hb17_10, hb17_11, hb17_12, hb17_13, hb17_14, hb17_15, hb17_16, hb17_17, hb17_18, hb17_19, hb17_20, hb17_21, hb17_22, hb17_23, hb17_24, hb17_25, hb17_26, hb17_27, hb17_28]
  have hb19_0 : (s^0 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb19_1 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb19_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb19_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg19 : 0 < (384 - ((262144) * (s^0 * t^8) + (12288) * (s^0 * t^5) + (128) * (s^0 * t^2) + (128) * (s^0 * t^1))) := by
    linarith only [hb19_0, hb19_1, hb19_2, hb19_3]
  calc
    0 < (6144) * (s^9 * t^1) + (24576) * (s^8 * t^2) + (12240) * (s^8 * t^1) + (18432) * (s^7 * t^3) + (73776) * (s^7 * t^2) + (184560) * (s^6 * t^3) + (((3:ℝ)/4)) * (s^6 * t^1) + (4096) * (s^6 * t^0) + (245712) * (s^5 * t^4) + (((99843:ℝ)/4)) * (s^5 * t^1) + (183936) * (s^4 * t^5) + (62592) * (s^4 * t^2) + (73536) * (s^3 * t^6) + (83069) * (s^3 * t^3) + (s^3 * t^0) * (129 - ((64) * (s^2 * t^0) + (((511:ℝ)/4)) * (s^1 * t^0))) + (12288) * (s^2 * t^7) + (61824) * (s^2 * t^4) + (s^2 * t^1) * (386 - ((262144) * (s^8 * t^0) + (2359296) * (s^7 * t^1) + (9437184) * (s^6 * t^2) + (22020096) * (s^5 * t^3) + (((99839:ℝ)/8)) * (s^5 * t^0) + (33030144) * (s^4 * t^4) + (61440) * (s^4 * t^3) + (((295683:ℝ)/4)) * (s^4 * t^1) + (33030144) * (s^3 * t^5) + (153600) * (s^3 * t^4) + (((367485:ℝ)/2)) * (s^3 * t^2) + (387) * (s^3 * t^1) + (22020096) * (s^2 * t^6) + (147456) * (s^2 * t^5) + (244801) * (s^2 * t^3) + (1149) * (s^2 * t^2) + (322) * (s^2 * t^0) + (9437184) * (s^1 * t^7) + (67584) * (s^1 * t^6) + (183936) * (s^1 * t^4) + (1152) * (s^1 * t^3) + (570) * (s^1 * t^1) + (386) * (s^1 * t^0) + (2359296) * (s^0 * t^8) + (12288) * (s^0 * t^7) + (73728) * (s^0 * t^5) + (384) * (s^0 * t^4) + (448) * (s^0 * t^2) + (387) * (s^0 * t^1))) + (24576) * (s^1 * t^5) + (s^1 * t^2) * (384 - ((262144) * (s^0 * t^8) + (12288) * (s^0 * t^5) + (128) * (s^0 * t^2) + (128) * (s^0 * t^1))) + (4096) * (s^0 * t^6) + (128) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_I0 s t (branchP_I0 s t + branchE_I0 s t) := by
      unfold branchF_I0 branchP_I0 branchE_I0
      ring

theorem branch_sign_I1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_I1 s t (branchP_I1 s t - branchE_I1 s t) := by
  have hb18_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb18_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg18 : 0 < (129 - ((64) * (s^2 * t^0) + (((511:ℝ)/4)) * (s^1 * t^0))) := by
    linarith only [hb18_0, hb18_1]
  have hb23_0 : (s^7 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_1 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_2 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_3 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (382 - ((6144) * (s^7 * t^0) + (12240) * (s^6 * t^0) + (((3:ℝ)/4)) * (s^4 * t^0) + (62) * (s^2 * t^0) + (382) * (s^1 * t^0))) := by
    linarith only [hb23_0, hb23_1, hb23_2, hb23_3, hb23_4]
  have hb28_0 : (s^7 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_1 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_2 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_3 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_4 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_5 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_6 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_7 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_8 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_9 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_10 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_11 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_12 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_13 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_14 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_15 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_16 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_17 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_18 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg28 : 0 < (384 - ((49152) * (s^7 * t^0) + (165888) * (s^6 * t^1) + (73392) * (s^6 * t^0) + (307200) * (s^5 * t^2) + (183408) * (s^5 * t^1) + (337920) * (s^4 * t^3) + (244560) * (s^4 * t^2) + (387) * (s^4 * t^0) + (221184) * (s^3 * t^4) + (183552) * (s^3 * t^3) + (1155) * (s^3 * t^1) + (79872) * (s^2 * t^5) + (73536) * (s^2 * t^4) + (1152) * (s^2 * t^2) + (12288) * (s^1 * t^6) + (12288) * (s^1 * t^5) + (384) * (s^1 * t^3) + (387) * (s^1 * t^0) + (128) * (s^0 * t^1))) := by
    linarith only [hb28_0, hb28_1, hb28_2, hb28_3, hb28_4, hb28_5, hb28_6, hb28_7, hb28_8, hb28_9, hb28_10, hb28_11, hb28_12, hb28_13, hb28_14, hb28_15, hb28_16, hb28_17, hb28_18]
  calc
    0 < (262144) * (s^10 * t^1) + (2359296) * (s^9 * t^2) + (9437184) * (s^8 * t^3) + (22020096) * (s^7 * t^4) + (((99839:ℝ)/8)) * (s^7 * t^1) + (33030144) * (s^6 * t^5) + (((298749:ℝ)/4)) * (s^6 * t^2) + (4096) * (s^6 * t^0) + (33030144) * (s^5 * t^6) + (((372093:ℝ)/2)) * (s^5 * t^3) + (((96765:ℝ)/4)) * (s^5 * t^1) + (22020096) * (s^4 * t^7) + (247103) * (s^4 * t^4) + (60288) * (s^4 * t^2) + (9437184) * (s^3 * t^8) + (184704) * (s^3 * t^5) + (80771) * (s^3 * t^3) + (198) * (s^3 * t^2) + (s^3 * t^0) * (129 - ((64) * (s^2 * t^0) + (((511:ℝ)/4)) * (s^1 * t^0))) + (2359296) * (s^2 * t^9) + (73728) * (s^2 * t^6) + (61056) * (s^2 * t^4) + (320) * (s^2 * t^3) + (s^2 * t^1) * (382 - ((6144) * (s^7 * t^0) + (12240) * (s^6 * t^0) + (((3:ℝ)/4)) * (s^4 * t^0) + (62) * (s^2 * t^0) + (382) * (s^1 * t^0))) + (262144) * (s^1 * t^10) + (12288) * (s^1 * t^7) + (24576) * (s^1 * t^5) + (128) * (s^1 * t^4) + (s^1 * t^2) * (384 - ((49152) * (s^7 * t^0) + (165888) * (s^6 * t^1) + (73392) * (s^6 * t^0) + (307200) * (s^5 * t^2) + (183408) * (s^5 * t^1) + (337920) * (s^4 * t^3) + (244560) * (s^4 * t^2) + (387) * (s^4 * t^0) + (221184) * (s^3 * t^4) + (183552) * (s^3 * t^3) + (1155) * (s^3 * t^1) + (79872) * (s^2 * t^5) + (73536) * (s^2 * t^4) + (1152) * (s^2 * t^2) + (12288) * (s^1 * t^6) + (12288) * (s^1 * t^5) + (384) * (s^1 * t^3) + (387) * (s^1 * t^0) + (128) * (s^0 * t^1))) + (4096) * (s^0 * t^6) + (128) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_I1 s t (branchP_I1 s t - branchE_I1 s t) := by
      unfold branchF_I1 branchP_I1 branchE_I1
      ring

theorem branch_sign_I1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_I1 s t (branchP_I1 s t + branchE_I1 s t) := by
  have hb23_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (127 - ((4096) * (s^3 * t^0) + (64) * (s^2 * t^0) + (((513:ℝ)/4)) * (s^1 * t^0))) := by
    linarith only [hb23_0, hb23_1, hb23_2]
  have hb28_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_3 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_4 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_5 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_6 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_7 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_8 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_9 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_10 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_11 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_12 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_13 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_14 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_15 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_16 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg28 : 0 < (386 - ((((96767:ℝ)/8)) * (s^5 * t^0) + (((291069:ℝ)/4)) * (s^4 * t^1) + (((365181:ℝ)/2)) * (s^3 * t^2) + (381) * (s^3 * t^1) + (((99837:ℝ)/4)) * (s^3 * t^0) + (244415) * (s^2 * t^3) + (1149) * (s^2 * t^2) + (62592) * (s^2 * t^1) + (66) * (s^2 * t^0) + (183936) * (s^1 * t^4) + (1152) * (s^1 * t^3) + (83075) * (s^1 * t^2) + (386) * (s^1 * t^0) + (73728) * (s^0 * t^5) + (384) * (s^0 * t^4) + (61824) * (s^0 * t^3) + (381) * (s^0 * t^1))) := by
    linarith only [hb28_0, hb28_1, hb28_2, hb28_3, hb28_4, hb28_5, hb28_6, hb28_7, hb28_8, hb28_9, hb28_10, hb28_11, hb28_12, hb28_13, hb28_14, hb28_15, hb28_16]
  have hb31_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_2 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg31 : 0 < (384 - ((12288) * (s^0 * t^5) + (24576) * (s^0 * t^3) + (128) * (s^0 * t^1))) := by
    linarith only [hb31_0, hb31_1, hb31_2]
  have hb32_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (128 - ((4096) * (s^0 * t^3))) := by
    linarith only [hb32_0]
  calc
    0 < (262144) * (s^10 * t^1) + (2359296) * (s^9 * t^2) + (6144) * (s^9 * t^1) + (9437184) * (s^8 * t^3) + (49152) * (s^8 * t^2) + (12336) * (s^8 * t^1) + (22020096) * (s^7 * t^4) + (165888) * (s^7 * t^3) + (74064) * (s^7 * t^2) + (33030144) * (s^6 * t^5) + (307200) * (s^6 * t^4) + (185232) * (s^6 * t^3) + (((3:ℝ)/4)) * (s^6 * t^1) + (33030144) * (s^5 * t^6) + (337920) * (s^5 * t^5) + (246960) * (s^5 * t^4) + (22020096) * (s^4 * t^7) + (221184) * (s^4 * t^6) + (185088) * (s^4 * t^5) + (9437184) * (s^3 * t^8) + (79872) * (s^3 * t^7) + (73920) * (s^3 * t^6) + (186) * (s^3 * t^2) + (s^3 * t^0) * (127 - ((4096) * (s^3 * t^0) + (64) * (s^2 * t^0) + (((513:ℝ)/4)) * (s^1 * t^0))) + (2359296) * (s^2 * t^9) + (12288) * (s^2 * t^8) + (12288) * (s^2 * t^7) + (320) * (s^2 * t^3) + (s^2 * t^1) * (386 - ((((96767:ℝ)/8)) * (s^5 * t^0) + (((291069:ℝ)/4)) * (s^4 * t^1) + (((365181:ℝ)/2)) * (s^3 * t^2) + (381) * (s^3 * t^1) + (((99837:ℝ)/4)) * (s^3 * t^0) + (244415) * (s^2 * t^3) + (1149) * (s^2 * t^2) + (62592) * (s^2 * t^1) + (66) * (s^2 * t^0) + (183936) * (s^1 * t^4) + (1152) * (s^1 * t^3) + (83075) * (s^1 * t^2) + (386) * (s^1 * t^0) + (73728) * (s^0 * t^5) + (384) * (s^0 * t^4) + (61824) * (s^0 * t^3) + (381) * (s^0 * t^1))) + (262144) * (s^1 * t^10) + (128) * (s^1 * t^4) + (s^1 * t^2) * (384 - ((12288) * (s^0 * t^5) + (24576) * (s^0 * t^3) + (128) * (s^0 * t^1))) + (s^0 * t^3) * (128 - ((4096) * (s^0 * t^3))) := by positivity
    _ = (1) * branchF_I1 s t (branchP_I1 s t + branchE_I1 s t) := by
      unfold branchF_I1 branchP_I1 branchE_I1
      ring

theorem branch_sign_I2_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_I2 s t (branchP_I2 s t - branchE_I2 s t) := by
  have hb23_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_3 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_5 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_6 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_7 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_8 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_9 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb23_10 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (194 - ((8192) * (s^5 * t^0) + (49152) * (s^4 * t^1) + (122880) * (s^3 * t^2) + (448) * (s^3 * t^1) + (163840) * (s^2 * t^3) + (1344) * (s^2 * t^2) + (122880) * (s^1 * t^4) + (1344) * (s^1 * t^3) + (6) * (s^1 * t^2) + (49152) * (s^0 * t^5) + (448) * (s^0 * t^4))) := by
    linarith only [hb23_0, hb23_1, hb23_2, hb23_3, hb23_4, hb23_5, hb23_6, hb23_7, hb23_8, hb23_9, hb23_10]
  have hb24_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hg24 : 0 < (192 - ((8192) * (s^0 * t^5))) := by
    linarith only [hb24_0]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (9437184) * (s^9 * t^4) + (24576) * (s^9 * t^3) + (22020096) * (s^8 * t^5) + (147456) * (s^8 * t^4) + (33030144) * (s^7 * t^6) + (368640) * (s^7 * t^5) + (768) * (s^7 * t^4) + (33030144) * (s^6 * t^7) + (491520) * (s^6 * t^6) + (2304) * (s^6 * t^5) + (22020096) * (s^5 * t^8) + (368640) * (s^5 * t^7) + (2304) * (s^5 * t^6) + (8) * (s^5 * t^5) + (9437184) * (s^4 * t^9) + (147456) * (s^4 * t^8) + (768) * (s^4 * t^7) + (2359296) * (s^3 * t^10) + (24576) * (s^3 * t^9) + (64) * (s^3 * t^0) + (262144) * (s^2 * t^11) + (s^2 * t^1) * (194 - ((8192) * (s^5 * t^0) + (49152) * (s^4 * t^1) + (122880) * (s^3 * t^2) + (448) * (s^3 * t^1) + (163840) * (s^2 * t^3) + (1344) * (s^2 * t^2) + (122880) * (s^1 * t^4) + (1344) * (s^1 * t^3) + (6) * (s^1 * t^2) + (49152) * (s^0 * t^5) + (448) * (s^0 * t^4))) + (s^1 * t^2) * (192 - ((8192) * (s^0 * t^5))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_I2 s t (branchP_I2 s t - branchE_I2 s t) := by
      unfold branchF_I2 branchP_I2 branchE_I2
      ring

theorem branch_sign_I2_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_I2 s t (branchP_I2 s t + branchE_I2 s t) := by
  have hb24_0 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_1 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_2 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_3 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_4 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_5 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_6 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_7 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_8 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_9 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_10 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb24_11 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg24 : 0 < (192 - ((24576) * (s^8 * t^1) + (147456) * (s^7 * t^2) + (368640) * (s^6 * t^3) + (491520) * (s^5 * t^4) + (368640) * (s^4 * t^5) + (8) * (s^4 * t^3) + (448) * (s^4 * t^0) + (147456) * (s^3 * t^6) + (1344) * (s^3 * t^1) + (24576) * (s^2 * t^7) + (1344) * (s^2 * t^2) + (448) * (s^1 * t^3))) := by
    linarith only [hb24_0, hb24_1, hb24_2, hb24_3, hb24_4, hb24_5, hb24_6, hb24_7, hb24_8, hb24_9, hb24_10, hb24_11]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (9437184) * (s^9 * t^4) + (22020096) * (s^8 * t^5) + (33030144) * (s^7 * t^6) + (768) * (s^7 * t^4) + (8192) * (s^7 * t^1) + (33030144) * (s^6 * t^7) + (2304) * (s^6 * t^5) + (49152) * (s^6 * t^2) + (22020096) * (s^5 * t^8) + (2304) * (s^5 * t^6) + (122880) * (s^5 * t^3) + (9437184) * (s^4 * t^9) + (768) * (s^4 * t^7) + (163840) * (s^4 * t^4) + (2359296) * (s^3 * t^10) + (122880) * (s^3 * t^5) + (6) * (s^3 * t^3) + (64) * (s^3 * t^0) + (262144) * (s^2 * t^11) + (49152) * (s^2 * t^6) + (190) * (s^2 * t^1) + (8192) * (s^1 * t^7) + (s^1 * t^2) * (192 - ((24576) * (s^8 * t^1) + (147456) * (s^7 * t^2) + (368640) * (s^6 * t^3) + (491520) * (s^5 * t^4) + (368640) * (s^4 * t^5) + (8) * (s^4 * t^3) + (448) * (s^4 * t^0) + (147456) * (s^3 * t^6) + (1344) * (s^3 * t^1) + (24576) * (s^2 * t^7) + (1344) * (s^2 * t^2) + (448) * (s^1 * t^3))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_I2 s t (branchP_I2 s t + branchE_I2 s t) := by
      unfold branchF_I2 branchP_I2 branchE_I2
      ring

theorem branch_sign_Z0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_Z0 s t (branchP_Z0 s t - branchE_Z0 s t) := by
  have hb13_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg13 : 0 < (190 - ((128) * (s^2 * t^0))) := by
    linarith only [hb13_0]
  have hb15_0 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_1 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_2 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_3 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_4 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_5 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_6 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg15 : 0 < (192 - ((128) * (s^4 * t^0) + (384) * (s^3 * t^1) + (384) * (s^2 * t^2) + (386) * (s^2 * t^0) + (128) * (s^1 * t^3) + (384) * (s^1 * t^1) + (128) * (s^0 * t^2))) := by
    linarith only [hb15_0, hb15_1, hb15_2, hb15_3, hb15_4, hb15_5, hb15_6]
  calc
    0 < (4096) * (s^7 * t^1) + (24576) * (s^6 * t^2) + (61440) * (s^5 * t^3) + (128) * (s^5 * t^1) + (81920) * (s^4 * t^4) + (384) * (s^4 * t^2) + (61440) * (s^3 * t^5) + (385) * (s^3 * t^3) + (1) * (s^3 * t^1) + (64) * (s^3 * t^0) + (24576) * (s^2 * t^6) + (128) * (s^2 * t^4) + (2) * (s^2 * t^2) + (s^2 * t^1) * (190 - ((128) * (s^2 * t^0))) + (4096) * (s^1 * t^7) + (s^1 * t^2) * (192 - ((128) * (s^4 * t^0) + (384) * (s^3 * t^1) + (384) * (s^2 * t^2) + (386) * (s^2 * t^0) + (128) * (s^1 * t^3) + (384) * (s^1 * t^1) + (128) * (s^0 * t^2))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_Z0 s t (branchP_Z0 s t - branchE_Z0 s t) := by
      unfold branchF_Z0 branchP_Z0 branchE_Z0
      ring

theorem branch_sign_Z0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_Z0 s t (branchP_Z0 s t + branchE_Z0 s t) := by
  have hb5_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_3 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_5 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_6 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_7 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_8 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_9 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_10 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_11 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_12 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_13 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg5 : 0 < (194 - ((4096) * (s^5 * t^0) + (24576) * (s^4 * t^1) + (61440) * (s^3 * t^2) + (128) * (s^3 * t^1) + (81920) * (s^2 * t^3) + (384) * (s^2 * t^2) + (128) * (s^2 * t^0) + (61440) * (s^1 * t^4) + (384) * (s^1 * t^3) + (382) * (s^1 * t^1) + (1) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (128) * (s^0 * t^4) + (384) * (s^0 * t^2) + (2) * (s^0 * t^1))) := by
    linarith only [hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7, hb5_8, hb5_9, hb5_10, hb5_11, hb5_12, hb5_13, hb5_14]
  have hb6_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb6_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg6 : 0 < (192 - ((4096) * (s^0 * t^5) + (128) * (s^0 * t^2))) := by
    linarith only [hb6_0, hb6_1]
  calc
    0 < (128) * (s^5 * t^1) + (384) * (s^4 * t^2) + (383) * (s^3 * t^3) + (64) * (s^3 * t^0) + (128) * (s^2 * t^4) + (s^2 * t^1) * (194 - ((4096) * (s^5 * t^0) + (24576) * (s^4 * t^1) + (61440) * (s^3 * t^2) + (128) * (s^3 * t^1) + (81920) * (s^2 * t^3) + (384) * (s^2 * t^2) + (128) * (s^2 * t^0) + (61440) * (s^1 * t^4) + (384) * (s^1 * t^3) + (382) * (s^1 * t^1) + (1) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (128) * (s^0 * t^4) + (384) * (s^0 * t^2) + (2) * (s^0 * t^1))) + (s^1 * t^2) * (192 - ((4096) * (s^0 * t^5) + (128) * (s^0 * t^2))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_Z0 s t (branchP_Z0 s t + branchE_Z0 s t) := by
      unfold branchF_Z0 branchP_Z0 branchE_Z0
      ring

theorem branch_sign_Z1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_Z1 s t (branchP_Z1 s t - branchE_Z1 s t) := by
  have hb5_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_3 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_5 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_6 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_7 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_8 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_9 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_10 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_11 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_12 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_13 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb5_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg5 : 0 < (194 - ((4096) * (s^5 * t^0) + (24576) * (s^4 * t^1) + (61440) * (s^3 * t^2) + (128) * (s^3 * t^1) + (81920) * (s^2 * t^3) + (384) * (s^2 * t^2) + (128) * (s^2 * t^0) + (61440) * (s^1 * t^4) + (384) * (s^1 * t^3) + (382) * (s^1 * t^1) + (1) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (128) * (s^0 * t^4) + (384) * (s^0 * t^2) + (2) * (s^0 * t^1))) := by
    linarith only [hb5_0, hb5_1, hb5_2, hb5_3, hb5_4, hb5_5, hb5_6, hb5_7, hb5_8, hb5_9, hb5_10, hb5_11, hb5_12, hb5_13, hb5_14]
  have hb6_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb6_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg6 : 0 < (192 - ((4096) * (s^0 * t^5) + (128) * (s^0 * t^2))) := by
    linarith only [hb6_0, hb6_1]
  calc
    0 < (128) * (s^5 * t^1) + (384) * (s^4 * t^2) + (383) * (s^3 * t^3) + (64) * (s^3 * t^0) + (128) * (s^2 * t^4) + (s^2 * t^1) * (194 - ((4096) * (s^5 * t^0) + (24576) * (s^4 * t^1) + (61440) * (s^3 * t^2) + (128) * (s^3 * t^1) + (81920) * (s^2 * t^3) + (384) * (s^2 * t^2) + (128) * (s^2 * t^0) + (61440) * (s^1 * t^4) + (384) * (s^1 * t^3) + (382) * (s^1 * t^1) + (1) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (128) * (s^0 * t^4) + (384) * (s^0 * t^2) + (2) * (s^0 * t^1))) + (s^1 * t^2) * (192 - ((4096) * (s^0 * t^5) + (128) * (s^0 * t^2))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_Z1 s t (branchP_Z1 s t - branchE_Z1 s t) := by
      unfold branchF_Z1 branchP_Z1 branchE_Z1
      ring

theorem branch_sign_Z1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_Z1 s t (branchP_Z1 s t + branchE_Z1 s t) := by
  have hb13_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg13 : 0 < (190 - ((128) * (s^2 * t^0))) := by
    linarith only [hb13_0]
  have hb15_0 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_1 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_2 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_3 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_4 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_5 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb15_6 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg15 : 0 < (192 - ((128) * (s^4 * t^0) + (384) * (s^3 * t^1) + (384) * (s^2 * t^2) + (386) * (s^2 * t^0) + (128) * (s^1 * t^3) + (384) * (s^1 * t^1) + (128) * (s^0 * t^2))) := by
    linarith only [hb15_0, hb15_1, hb15_2, hb15_3, hb15_4, hb15_5, hb15_6]
  calc
    0 < (4096) * (s^7 * t^1) + (24576) * (s^6 * t^2) + (61440) * (s^5 * t^3) + (128) * (s^5 * t^1) + (81920) * (s^4 * t^4) + (384) * (s^4 * t^2) + (61440) * (s^3 * t^5) + (385) * (s^3 * t^3) + (1) * (s^3 * t^1) + (64) * (s^3 * t^0) + (24576) * (s^2 * t^6) + (128) * (s^2 * t^4) + (2) * (s^2 * t^2) + (s^2 * t^1) * (190 - ((128) * (s^2 * t^0))) + (4096) * (s^1 * t^7) + (s^1 * t^2) * (192 - ((128) * (s^4 * t^0) + (384) * (s^3 * t^1) + (384) * (s^2 * t^2) + (386) * (s^2 * t^0) + (128) * (s^1 * t^3) + (384) * (s^1 * t^1) + (128) * (s^0 * t^2))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_Z1 s t (branchP_Z1 s t + branchE_Z1 s t) := by
      unfold branchF_Z1 branchP_Z1 branchE_Z1
      ring

theorem branch_sign_U0_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_U0 s t (branchP_U0 s t - branchE_U0 s t) := by
  have hb13_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg13 : 0 < (63 - ((64) * (s^1 * t^0))) := by
    linarith only [hb13_0]
  have hb17_0 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_1 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_2 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_3 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_4 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_5 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_6 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_7 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_8 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_9 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_10 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_11 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_12 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_13 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_14 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_15 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_16 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_17 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_18 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_19 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_20 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_21 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_22 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_23 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_24 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_25 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_26 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_27 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_28 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_29 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_30 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_31 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_32 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb17_33 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg17 : 0 < (195 - ((262144) * (s^8 * t^1) + (2359296) * (s^7 * t^2) + (12288) * (s^7 * t^1) + (9437184) * (s^6 * t^3) + (61440) * (s^6 * t^2) + (12480) * (s^6 * t^1) + (22020096) * (s^5 * t^4) + (110592) * (s^5 * t^3) + (73920) * (s^5 * t^2) + (12673) * (s^5 * t^1) + (33030144) * (s^4 * t^5) + (61440) * (s^4 * t^4) + (183936) * (s^4 * t^3) + (74493) * (s^4 * t^2) + (3840) * (s^4 * t^0) + (33030144) * (s^3 * t^6) + (245376) * (s^3 * t^4) + (184323) * (s^3 * t^3) + (24454) * (s^3 * t^1) + (22020096) * (s^2 * t^7) + (184512) * (s^2 * t^5) + (244991) * (s^2 * t^4) + (62583) * (s^2 * t^2) + (9437184) * (s^1 * t^8) + (73920) * (s^1 * t^6) + (183936) * (s^1 * t^5) + (83587) * (s^1 * t^3) + (315) * (s^1 * t^0) + (2359296) * (s^0 * t^9) + (12288) * (s^0 * t^7) + (73728) * (s^0 * t^6) + (62080) * (s^0 * t^4) + (256) * (s^0 * t^3) + (583) * (s^0 * t^1))) := by
    linarith only [hb17_0, hb17_1, hb17_2, hb17_3, hb17_4, hb17_5, hb17_6, hb17_7, hb17_8, hb17_9, hb17_10, hb17_11, hb17_12, hb17_13, hb17_14, hb17_15, hb17_16, hb17_17, hb17_18, hb17_19, hb17_20, hb17_21, hb17_22, hb17_23, hb17_24, hb17_25, hb17_26, hb17_27, hb17_28, hb17_29, hb17_30, hb17_31, hb17_32, hb17_33]
  have hb20_0 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_1 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_2 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb20_4 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg20 : 0 < (192 - ((262144) * (s^0 * t^9) + (12288) * (s^0 * t^6) + (24576) * (s^0 * t^4) + (128) * (s^0 * t^3) + (448) * (s^0 * t^1))) := by
    linarith only [hb20_0, hb20_1, hb20_2, hb20_3, hb20_4]
  have hb21_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb21_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg21 : 0 < (64 - ((4096) * (s^0 * t^4) + (128) * (s^0 * t^1))) := by
    linarith only [hb21_0, hb21_1]
  calc
    0 < (8192) * (s^7 * t^1) + (48573) * (s^6 * t^2) + (61440) * (s^5 * t^6) + (121542) * (s^5 * t^3) + (130) * (s^5 * t^1) + (110592) * (s^4 * t^7) + (163261) * (s^4 * t^4) + (245) * (s^4 * t^2) + (195) * (s^4 * t^1) + (61440) * (s^3 * t^8) + (123456) * (s^3 * t^5) + (8) * (s^3 * t^3) + (567) * (s^3 * t^2) + (s^3 * t^0) * (63 - ((64) * (s^1 * t^0))) + (12288) * (s^2 * t^9) + (49536) * (s^2 * t^6) + (579) * (s^2 * t^3) + (s^2 * t^1) * (195 - ((262144) * (s^8 * t^1) + (2359296) * (s^7 * t^2) + (12288) * (s^7 * t^1) + (9437184) * (s^6 * t^3) + (61440) * (s^6 * t^2) + (12480) * (s^6 * t^1) + (22020096) * (s^5 * t^4) + (110592) * (s^5 * t^3) + (73920) * (s^5 * t^2) + (12673) * (s^5 * t^1) + (33030144) * (s^4 * t^5) + (61440) * (s^4 * t^4) + (183936) * (s^4 * t^3) + (74493) * (s^4 * t^2) + (3840) * (s^4 * t^0) + (33030144) * (s^3 * t^6) + (245376) * (s^3 * t^4) + (184323) * (s^3 * t^3) + (24454) * (s^3 * t^1) + (22020096) * (s^2 * t^7) + (184512) * (s^2 * t^5) + (244991) * (s^2 * t^4) + (62583) * (s^2 * t^2) + (9437184) * (s^1 * t^8) + (73920) * (s^1 * t^6) + (183936) * (s^1 * t^5) + (83587) * (s^1 * t^3) + (315) * (s^1 * t^0) + (2359296) * (s^0 * t^9) + (12288) * (s^0 * t^7) + (73728) * (s^0 * t^6) + (62080) * (s^0 * t^4) + (256) * (s^0 * t^3) + (583) * (s^0 * t^1))) + (8192) * (s^1 * t^7) + (192) * (s^1 * t^4) + (s^1 * t^2) * (192 - ((262144) * (s^0 * t^9) + (12288) * (s^0 * t^6) + (24576) * (s^0 * t^4) + (128) * (s^0 * t^3) + (448) * (s^0 * t^1))) + (s^0 * t^3) * (64 - ((4096) * (s^0 * t^4) + (128) * (s^0 * t^1))) := by positivity
    _ = (1) * branchF_U0 s t (branchP_U0 s t - branchE_U0 s t) := by
      unfold branchF_U0 branchP_U0 branchE_U0
      ring

theorem branch_sign_U0_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_U0 s t (branchP_U0 s t + branchE_U0 s t) := by
  have hb23_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg23 : 0 < (65 - ((64) * (s^1 * t^0))) := by
    linarith only [hb23_0]
  have hb28_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb28_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg28 : 0 < (189 - ((8192) * (s^5 * t^0) + (325) * (s^1 * t^0))) := by
    linarith only [hb28_0, hb28_1]
  have hb32_0 : (s^9 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 9 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_1 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_2 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_3 : (s^6 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_4 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_5 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_6 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_7 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_8 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_9 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_10 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_11 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_12 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_13 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_14 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_15 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_16 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_17 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_18 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_19 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_20 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_21 : (s^0 * t^9) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 9
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_22 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_23 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_24 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (192 - ((262144) * (s^9 * t^0) + (2359296) * (s^8 * t^1) + (9437184) * (s^7 * t^2) + (22020096) * (s^6 * t^3) + (33030144) * (s^5 * t^4) + (49725) * (s^5 * t^0) + (33030144) * (s^4 * t^5) + (61440) * (s^4 * t^4) + (124230) * (s^4 * t^1) + (22020096) * (s^3 * t^6) + (110592) * (s^3 * t^5) + (164413) * (s^3 * t^2) + (9437184) * (s^2 * t^7) + (61440) * (s^2 * t^6) + (122304) * (s^2 * t^3) + (8) * (s^2 * t^1) + (2359296) * (s^1 * t^8) + (12288) * (s^1 * t^7) + (48768) * (s^1 * t^4) + (256) * (s^1 * t^2) + (569) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (8192) * (s^0 * t^5) + (128) * (s^0 * t^3) + (448) * (s^0 * t^1))) := by
    linarith only [hb32_0, hb32_1, hb32_2, hb32_3, hb32_4, hb32_5, hb32_6, hb32_7, hb32_8, hb32_9, hb32_10, hb32_11, hb32_12, hb32_13, hb32_14, hb32_15, hb32_16, hb32_17, hb32_18, hb32_19, hb32_20, hb32_21, hb32_22, hb32_23, hb32_24]
  have hb34_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg34 : 0 < (64 - ((128) * (s^0 * t^1))) := by
    linarith only [hb34_0]
  calc
    0 < (12288) * (s^9 * t^2) + (61440) * (s^8 * t^3) + (12096) * (s^8 * t^2) + (110592) * (s^7 * t^4) + (73536) * (s^7 * t^3) + (11905) * (s^7 * t^2) + (61440) * (s^6 * t^5) + (184704) * (s^6 * t^4) + (72957) * (s^6 * t^3) + (4352) * (s^6 * t^1) + (246144) * (s^5 * t^5) + (184323) * (s^5 * t^4) + (24710) * (s^5 * t^2) + (126) * (s^5 * t^1) + (184128) * (s^4 * t^6) + (246527) * (s^4 * t^5) + (60279) * (s^4 * t^3) + (267) * (s^4 * t^2) + (189) * (s^4 * t^1) + (73536) * (s^3 * t^7) + (184704) * (s^3 * t^6) + (80259) * (s^3 * t^4) + (585) * (s^3 * t^2) + (s^3 * t^0) * (65 - ((64) * (s^1 * t^0))) + (12288) * (s^2 * t^8) + (73728) * (s^2 * t^7) + (60800) * (s^2 * t^5) + (573) * (s^2 * t^3) + (s^2 * t^1) * (189 - ((8192) * (s^5 * t^0) + (325) * (s^1 * t^0))) + (12288) * (s^1 * t^8) + (24576) * (s^1 * t^6) + (192) * (s^1 * t^4) + (s^1 * t^2) * (192 - ((262144) * (s^9 * t^0) + (2359296) * (s^8 * t^1) + (9437184) * (s^7 * t^2) + (22020096) * (s^6 * t^3) + (33030144) * (s^5 * t^4) + (49725) * (s^5 * t^0) + (33030144) * (s^4 * t^5) + (61440) * (s^4 * t^4) + (124230) * (s^4 * t^1) + (22020096) * (s^3 * t^6) + (110592) * (s^3 * t^5) + (164413) * (s^3 * t^2) + (9437184) * (s^2 * t^7) + (61440) * (s^2 * t^6) + (122304) * (s^2 * t^3) + (8) * (s^2 * t^1) + (2359296) * (s^1 * t^8) + (12288) * (s^1 * t^7) + (48768) * (s^1 * t^4) + (256) * (s^1 * t^2) + (569) * (s^1 * t^0) + (262144) * (s^0 * t^9) + (8192) * (s^0 * t^5) + (128) * (s^0 * t^3) + (448) * (s^0 * t^1))) + (4096) * (s^0 * t^7) + (s^0 * t^3) * (64 - ((128) * (s^0 * t^1))) := by positivity
    _ = (-1) * branchF_U0 s t (branchP_U0 s t + branchE_U0 s t) := by
      unfold branchF_U0 branchP_U0 branchE_U0
      ring

theorem branch_sign_U1_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_U1 s t (branchP_U1 s t - branchE_U1 s t) := by
  have hb32_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (190 - ((64) * (s^2 * t^0) + (127) * (s^1 * t^0))) := by
    linarith only [hb32_0, hb32_1]
  have hb37_0 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_1 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_2 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_3 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_4 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_5 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_6 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_7 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_8 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_9 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_10 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_11 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_12 : (s^1 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_13 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_14 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_15 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_16 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_17 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb37_18 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg37 : 0 < (192 - ((12288) * (s^7 * t^1) + (73728) * (s^6 * t^2) + (12288) * (s^6 * t^0) + (184320) * (s^5 * t^3) + (74112) * (s^5 * t^1) + (245760) * (s^4 * t^4) + (185472) * (s^4 * t^2) + (184320) * (s^3 * t^5) + (246913) * (s^3 * t^3) + (73728) * (s^2 * t^6) + (184704) * (s^2 * t^4) + (197) * (s^2 * t^0) + (12288) * (s^1 * t^7) + (73728) * (s^1 * t^5) + (195) * (s^1 * t^1) + (379) * (s^1 * t^0) + (12288) * (s^0 * t^6) + (64) * (s^0 * t^2) + (384) * (s^0 * t^1))) := by
    linarith only [hb37_0, hb37_1, hb37_2, hb37_3, hb37_4, hb37_5, hb37_6, hb37_7, hb37_8, hb37_9, hb37_10, hb37_11, hb37_12, hb37_13, hb37_14, hb37_15, hb37_16, hb37_17, hb37_18]
  have hb39_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg39 : 0 < (64 - ((128) * (s^0 * t^1))) := by
    linarith only [hb39_0]
  calc
    0 < (262144) * (s^10 * t^2) + (2359296) * (s^9 * t^3) + (9437184) * (s^8 * t^4) + (12288) * (s^8 * t^2) + (22020096) * (s^7 * t^5) + (73728) * (s^7 * t^3) + (4096) * (s^7 * t^1) + (33030144) * (s^6 * t^6) + (184512) * (s^6 * t^4) + (24768) * (s^6 * t^2) + (4096) * (s^6 * t^1) + (33030144) * (s^5 * t^7) + (246336) * (s^5 * t^5) + (62400) * (s^5 * t^3) + (24064) * (s^5 * t^2) + (128) * (s^5 * t^1) + (22020096) * (s^4 * t^8) + (184896) * (s^4 * t^6) + (83651) * (s^4 * t^4) + (59901) * (s^4 * t^3) + (513) * (s^4 * t^2) + (9437184) * (s^3 * t^9) + (73920) * (s^3 * t^7) + (62784) * (s^3 * t^5) + (80381) * (s^3 * t^4) + (775) * (s^3 * t^3) + (64) * (s^3 * t^0) + (2359296) * (s^2 * t^10) + (12288) * (s^2 * t^8) + (24960) * (s^2 * t^6) + (60928) * (s^2 * t^5) + (512) * (s^2 * t^4) + (s^2 * t^1) * (190 - ((64) * (s^2 * t^0) + (127) * (s^1 * t^0))) + (262144) * (s^1 * t^11) + (4096) * (s^1 * t^7) + (24576) * (s^1 * t^6) + (128) * (s^1 * t^5) + (s^1 * t^2) * (192 - ((12288) * (s^7 * t^1) + (73728) * (s^6 * t^2) + (12288) * (s^6 * t^0) + (184320) * (s^5 * t^3) + (74112) * (s^5 * t^1) + (245760) * (s^4 * t^4) + (185472) * (s^4 * t^2) + (184320) * (s^3 * t^5) + (246913) * (s^3 * t^3) + (73728) * (s^2 * t^6) + (184704) * (s^2 * t^4) + (197) * (s^2 * t^0) + (12288) * (s^1 * t^7) + (73728) * (s^1 * t^5) + (195) * (s^1 * t^1) + (379) * (s^1 * t^0) + (12288) * (s^0 * t^6) + (64) * (s^0 * t^2) + (384) * (s^0 * t^1))) + (4096) * (s^0 * t^7) + (s^0 * t^3) * (64 - ((128) * (s^0 * t^1))) := by positivity
    _ = (-1) * branchF_U1 s t (branchP_U1 s t - branchE_U1 s t) := by
      unfold branchF_U1 branchP_U1 branchE_U1
      ring

theorem branch_sign_U1_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_U1 s t (branchP_U1 s t + branchE_U1 s t) := by
  have hb27_0 : (s^6 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_1 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_2 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_3 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_4 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_5 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_6 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_7 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_8 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_9 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_10 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_11 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_12 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_13 : (s^1 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_14 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_15 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_16 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_17 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_18 : (s^0 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_19 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_20 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_21 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb27_22 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg27 : 0 < (194 - ((12288) * (s^6 * t^1) + (73728) * (s^5 * t^2) + (4096) * (s^5 * t^0) + (184128) * (s^4 * t^3) + (24384) * (s^4 * t^1) + (4096) * (s^4 * t^0) + (245184) * (s^3 * t^4) + (60480) * (s^3 * t^2) + (25088) * (s^3 * t^1) + (183744) * (s^2 * t^5) + (80195) * (s^2 * t^3) + (62973) * (s^2 * t^2) + (64) * (s^2 * t^0) + (73536) * (s^1 * t^6) + (60096) * (s^1 * t^4) + (83453) * (s^1 * t^3) + (187) * (s^1 * t^1) + (129) * (s^1 * t^0) + (12288) * (s^0 * t^7) + (24192) * (s^0 * t^5) + (61952) * (s^0 * t^4) + (189) * (s^0 * t^2) + (389) * (s^0 * t^1))) := by
    linarith only [hb27_0, hb27_1, hb27_2, hb27_3, hb27_4, hb27_5, hb27_6, hb27_7, hb27_8, hb27_9, hb27_10, hb27_11, hb27_12, hb27_13, hb27_14, hb27_15, hb27_16, hb27_17, hb27_18, hb27_19, hb27_20, hb27_21, hb27_22]
  have hb31_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_1 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg31 : 0 < (192 - ((4096) * (s^0 * t^5) + (24576) * (s^0 * t^4) + (64) * (s^0 * t^2) + (384) * (s^0 * t^1))) := by
    linarith only [hb31_0, hb31_1, hb31_2, hb31_3]
  have hb32_0 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (64 - ((4096) * (s^0 * t^4) + (128) * (s^0 * t^1))) := by
    linarith only [hb32_0, hb32_1]
  calc
    0 < (262144) * (s^10 * t^2) + (2359296) * (s^9 * t^3) + (9437184) * (s^8 * t^4) + (12288) * (s^8 * t^3) + (22020096) * (s^7 * t^5) + (73728) * (s^7 * t^4) + (12288) * (s^7 * t^2) + (33030144) * (s^6 * t^6) + (184320) * (s^6 * t^5) + (73344) * (s^6 * t^3) + (33030144) * (s^5 * t^7) + (245760) * (s^5 * t^6) + (183168) * (s^5 * t^4) + (128) * (s^5 * t^1) + (22020096) * (s^4 * t^8) + (184320) * (s^4 * t^7) + (244609) * (s^4 * t^5) + (511) * (s^4 * t^2) + (9437184) * (s^3 * t^9) + (73728) * (s^3 * t^8) + (183936) * (s^3 * t^6) + (761) * (s^3 * t^3) + (64) * (s^3 * t^0) + (2359296) * (s^2 * t^10) + (12288) * (s^2 * t^9) + (73728) * (s^2 * t^7) + (512) * (s^2 * t^4) + (s^2 * t^1) * (194 - ((12288) * (s^6 * t^1) + (73728) * (s^5 * t^2) + (4096) * (s^5 * t^0) + (184128) * (s^4 * t^3) + (24384) * (s^4 * t^1) + (4096) * (s^4 * t^0) + (245184) * (s^3 * t^4) + (60480) * (s^3 * t^2) + (25088) * (s^3 * t^1) + (183744) * (s^2 * t^5) + (80195) * (s^2 * t^3) + (62973) * (s^2 * t^2) + (64) * (s^2 * t^0) + (73536) * (s^1 * t^6) + (60096) * (s^1 * t^4) + (83453) * (s^1 * t^3) + (187) * (s^1 * t^1) + (129) * (s^1 * t^0) + (12288) * (s^0 * t^7) + (24192) * (s^0 * t^5) + (61952) * (s^0 * t^4) + (189) * (s^0 * t^2) + (389) * (s^0 * t^1))) + (262144) * (s^1 * t^11) + (12288) * (s^1 * t^8) + (128) * (s^1 * t^5) + (s^1 * t^2) * (192 - ((4096) * (s^0 * t^5) + (24576) * (s^0 * t^4) + (64) * (s^0 * t^2) + (384) * (s^0 * t^1))) + (s^0 * t^3) * (64 - ((4096) * (s^0 * t^4) + (128) * (s^0 * t^1))) := by positivity
    _ = (1) * branchF_U1 s t (branchP_U1 s t + branchE_U1 s t) := by
      unfold branchF_U1 branchP_U1 branchE_U1
      ring

theorem branch_sign_U2_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (-1) * branchF_U2 s t (branchP_U2 s t - branchE_U2 s t) := by
  have hb27_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg27 : 0 < (65 - ((64) * (s^1 * t^0))) := by
    linarith only [hb27_0]
  have hb31_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb31_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg31 : 0 < (191 - ((8320) * (s^5 * t^0) + (3) * (s^2 * t^0) + (198) * (s^1 * t^0))) := by
    linarith only [hb31_0, hb31_1, hb31_2]
  have hb32_0 : (s^9 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 9 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_1 : (s^8 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_2 : (s^8 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 8 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_3 : (s^7 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_4 : (s^7 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 7 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_5 : (s^6 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_6 : (s^5 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_7 : (s^5 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_8 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_9 : (s^4 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_10 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_11 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_12 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_13 : (s^3 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_14 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_15 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_16 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_17 : (s^2 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_18 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_19 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_20 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_21 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_22 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_23 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb32_24 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg32 : 0 < (192 - ((12288) * (s^9 * t^0) + (49152) * (s^8 * t^1) + (24384) * (s^8 * t^0) + (36864) * (s^7 * t^2) + (147648) * (s^7 * t^1) + (369600) * (s^6 * t^2) + (491328) * (s^5 * t^3) + (2316) * (s^5 * t^2) + (49292) * (s^5 * t^0) + (367104) * (s^4 * t^4) + (3832) * (s^4 * t^3) + (122472) * (s^4 * t^1) + (460) * (s^4 * t^0) + (146688) * (s^3 * t^5) + (1536) * (s^3 * t^4) + (163200) * (s^3 * t^2) + (1340) * (s^3 * t^1) + (24576) * (s^2 * t^6) + (122624) * (s^2 * t^3) + (1344) * (s^2 * t^2) + (49152) * (s^1 * t^4) + (448) * (s^1 * t^3) + (192) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^1))) := by
    linarith only [hb32_0, hb32_1, hb32_2, hb32_3, hb32_4, hb32_5, hb32_6, hb32_7, hb32_8, hb32_9, hb32_10, hb32_11, hb32_12, hb32_13, hb32_14, hb32_15, hb32_16, hb32_17, hb32_18, hb32_19, hb32_20, hb32_21, hb32_22, hb32_23, hb32_24]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (9437184) * (s^9 * t^4) + (22020096) * (s^8 * t^5) + (767) * (s^8 * t^2) + (4096) * (s^8 * t^1) + (33030144) * (s^7 * t^6) + (122880) * (s^7 * t^5) + (774) * (s^7 * t^3) + (25338) * (s^7 * t^2) + (33030144) * (s^6 * t^7) + (307200) * (s^6 * t^6) + (63768) * (s^6 * t^3) + (1) * (s^6 * t^1) + (22020096) * (s^5 * t^8) + (294912) * (s^5 * t^7) + (84200) * (s^5 * t^4) + (450) * (s^5 * t^1) + (9437184) * (s^4 * t^9) + (135168) * (s^4 * t^8) + (62208) * (s^4 * t^5) + (1343) * (s^4 * t^2) + (2359296) * (s^3 * t^10) + (24576) * (s^3 * t^9) + (24576) * (s^3 * t^6) + (1338) * (s^3 * t^3) + (12) * (s^3 * t^2) + (s^3 * t^0) * (65 - ((64) * (s^1 * t^0))) + (262144) * (s^2 * t^11) + (4096) * (s^2 * t^7) + (448) * (s^2 * t^4) + (s^2 * t^1) * (191 - ((8320) * (s^5 * t^0) + (3) * (s^2 * t^0) + (198) * (s^1 * t^0))) + (s^1 * t^2) * (192 - ((12288) * (s^9 * t^0) + (49152) * (s^8 * t^1) + (24384) * (s^8 * t^0) + (36864) * (s^7 * t^2) + (147648) * (s^7 * t^1) + (369600) * (s^6 * t^2) + (491328) * (s^5 * t^3) + (2316) * (s^5 * t^2) + (49292) * (s^5 * t^0) + (367104) * (s^4 * t^4) + (3832) * (s^4 * t^3) + (122472) * (s^4 * t^1) + (460) * (s^4 * t^0) + (146688) * (s^3 * t^5) + (1536) * (s^3 * t^4) + (163200) * (s^3 * t^2) + (1340) * (s^3 * t^1) + (24576) * (s^2 * t^6) + (122624) * (s^2 * t^3) + (1344) * (s^2 * t^2) + (49152) * (s^1 * t^4) + (448) * (s^1 * t^3) + (192) * (s^1 * t^0) + (8192) * (s^0 * t^5) + (64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (-1) * branchF_U2 s t (branchP_U2 s t - branchE_U2 s t) := by
      unfold branchF_U2 branchP_U2 branchE_U2
      ring

theorem branch_sign_U2_high {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1) * branchF_U2 s t (branchP_U2 s t + branchE_U2 s t) := by
  have hb30_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg30 : 0 < (63 - ((64) * (s^1 * t^0))) := by
    linarith only [hb30_0]
  have hb34_0 : (s^6 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 6 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_1 : (s^5 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_2 : (s^5 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_3 : (s^4 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_4 : (s^4 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_5 : (s^4 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_6 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_7 : (s^3 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_8 : (s^3 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_9 : (s^3 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_10 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_11 : (s^2 * t^7) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 7
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_12 : (s^2 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_13 : (s^2 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_14 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_15 : (s^1 * t^8) ≤ ((1:ℝ)/1000000000000000000000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 8
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_16 : (s^1 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_17 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_18 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_19 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_20 : (s^0 * t^6) ≤ ((1:ℝ)/1000000000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 6
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_21 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb34_22 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg34 : 0 < (193 - ((4096) * (s^6 * t^0) + (122880) * (s^5 * t^4) + (23802) * (s^5 * t^1) + (307200) * (s^4 * t^5) + (2292) * (s^4 * t^3) + (59160) * (s^4 * t^2) + (1) * (s^4 * t^0) + (294912) * (s^3 * t^6) + (3848) * (s^3 * t^4) + (79592) * (s^3 * t^3) + (436) * (s^3 * t^1) + (135168) * (s^2 * t^7) + (1536) * (s^2 * t^5) + (60672) * (s^2 * t^4) + (1348) * (s^2 * t^2) + (24576) * (s^1 * t^8) + (24576) * (s^1 * t^5) + (1344) * (s^1 * t^3) + (12) * (s^1 * t^1) + (186) * (s^1 * t^0) + (4096) * (s^0 * t^6) + (448) * (s^0 * t^4) + (192) * (s^0 * t^1))) := by
    linarith only [hb34_0, hb34_1, hb34_2, hb34_3, hb34_4, hb34_5, hb34_6, hb34_7, hb34_8, hb34_9, hb34_10, hb34_11, hb34_12, hb34_13, hb34_14, hb34_15, hb34_16, hb34_17, hb34_18, hb34_19, hb34_20, hb34_21, hb34_22]
  have hb36_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg36 : 0 < (192 - ((64) * (s^0 * t^1))) := by
    linarith only [hb36_0]
  calc
    0 < (262144) * (s^11 * t^2) + (2359296) * (s^10 * t^3) + (12288) * (s^10 * t^2) + (9437184) * (s^9 * t^4) + (49152) * (s^9 * t^3) + (24768) * (s^9 * t^2) + (22020096) * (s^8 * t^5) + (36864) * (s^8 * t^4) + (147264) * (s^8 * t^3) + (769) * (s^8 * t^2) + (33030144) * (s^7 * t^6) + (367680) * (s^7 * t^4) + (762) * (s^7 * t^3) + (8064) * (s^7 * t^1) + (33030144) * (s^6 * t^7) + (491712) * (s^6 * t^5) + (49036) * (s^6 * t^2) + (22020096) * (s^5 * t^8) + (370176) * (s^5 * t^6) + (123240) * (s^5 * t^3) + (446) * (s^5 * t^1) + (9437184) * (s^4 * t^9) + (148224) * (s^4 * t^7) + (164480) * (s^4 * t^4) + (1345) * (s^4 * t^2) + (3) * (s^4 * t^1) + (2359296) * (s^3 * t^10) + (24576) * (s^3 * t^8) + (123136) * (s^3 * t^5) + (1350) * (s^3 * t^3) + (s^3 * t^0) * (63 - ((64) * (s^1 * t^0))) + (262144) * (s^2 * t^11) + (49152) * (s^2 * t^6) + (448) * (s^2 * t^4) + (s^2 * t^1) * (193 - ((4096) * (s^6 * t^0) + (122880) * (s^5 * t^4) + (23802) * (s^5 * t^1) + (307200) * (s^4 * t^5) + (2292) * (s^4 * t^3) + (59160) * (s^4 * t^2) + (1) * (s^4 * t^0) + (294912) * (s^3 * t^6) + (3848) * (s^3 * t^4) + (79592) * (s^3 * t^3) + (436) * (s^3 * t^1) + (135168) * (s^2 * t^7) + (1536) * (s^2 * t^5) + (60672) * (s^2 * t^4) + (1348) * (s^2 * t^2) + (24576) * (s^1 * t^8) + (24576) * (s^1 * t^5) + (1344) * (s^1 * t^3) + (12) * (s^1 * t^1) + (186) * (s^1 * t^0) + (4096) * (s^0 * t^6) + (448) * (s^0 * t^4) + (192) * (s^0 * t^1))) + (8192) * (s^1 * t^7) + (s^1 * t^2) * (192 - ((64) * (s^0 * t^1))) + (64) * (s^0 * t^3) := by positivity
    _ = (1) * branchF_U2 s t (branchP_U2 s t + branchE_U2 s t) := by
      unfold branchF_U2 branchP_U2 branchE_U2
      ring

def branchD_H0 (s t : ℝ) : ℝ := (-1) * (s^2 * t^0) + (2) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^2) + (-1) * (s^0 * t^1) + (1) * (s^0 * t^0)
def branchM_H0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_H0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H0 s t - branchD_H0 s t := by
  have hb3_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_1 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg3 : 0 < (1 - ((2) * (s^1 * t^1) + (1) * (s^0 * t^2))) := by
    linarith only [hb3_0, hb3_1]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (1) * (s^0 * t^1) + (s^0 * t^0) * (1 - ((2) * (s^1 * t^1) + (1) * (s^0 * t^2))) := by positivity
    _ = branchM_H0 s t - branchD_H0 s t := by
      unfold branchM_H0 branchD_H0
      ring

theorem branch_bound_H0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H0 s t + branchD_H0 s t := by
  have hb2_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (3 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (1) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1, hb2_2]
  calc
    0 < (2) * (s^1 * t^1) + (1) * (s^0 * t^2) + (s^0 * t^0) * (3 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (1) * (s^0 * t^1))) := by positivity
    _ = branchM_H0 s t + branchD_H0 s t := by
      unfold branchM_H0 branchD_H0
      ring

def branchD_H1 (s t : ℝ) : ℝ := (-1) * (s^1 * t^1) + (-1) * (s^0 * t^2) + (1) * (s^0 * t^1)
def branchM_H1 (s t : ℝ) : ℝ := (4) * (s^1 * t^0) + (4) * (s^0 * t^1)

theorem branch_bound_H1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H1 s t - branchD_H1 s t := by
  calc
    0 < (1) * (s^1 * t^1) + (4) * (s^1 * t^0) + (1) * (s^0 * t^2) + (3) * (s^0 * t^1) := by positivity
    _ = branchM_H1 s t - branchD_H1 s t := by
      unfold branchM_H1 branchD_H1
      ring

theorem branch_bound_H1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H1 s t + branchD_H1 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (5 - ((1) * (s^1 * t^0) + (1) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1]
  calc
    0 < (4) * (s^1 * t^0) + (s^0 * t^1) * (5 - ((1) * (s^1 * t^0) + (1) * (s^0 * t^1))) := by positivity
    _ = branchM_H1 s t + branchD_H1 s t := by
      unfold branchM_H1 branchD_H1
      ring

def branchD_H2 (s t : ℝ) : ℝ := (1) * (s^2 * t^0) + (-1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchM_H2 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_H2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H2 s t - branchD_H2 s t := by
  have hb1_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by
    linarith only [hb1_0, hb1_1]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (3 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by positivity
    _ = branchM_H2 s t - branchD_H2 s t := by
      unfold branchM_H2 branchD_H2
      ring

theorem branch_bound_H2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_H2 s t + branchD_H2 s t := by
  have hb2_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (1 - ((1) * (s^1 * t^1))) := by
    linarith only [hb2_0]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (1 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_H2 s t + branchD_H2 s t := by
      unfold branchM_H2 branchD_H2
      ring

def branchD_A0 (s t : ℝ) : ℝ := (1) * (s^0 * t^2) + (-1) * (s^0 * t^1) + (1) * (s^0 * t^0)
def branchM_A0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_A0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_A0 s t - branchD_A0 s t := by
  have hb1_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((1) * (s^0 * t^2))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^0 * t^1) + (s^0 * t^0) * (1 - ((1) * (s^0 * t^2))) := by positivity
    _ = branchM_A0 s t - branchD_A0 s t := by
      unfold branchM_A0 branchD_A0
      ring

theorem branch_bound_A0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_A0 s t + branchD_A0 s t := by
  have hb1_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^0 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^0 * t^2) + (s^0 * t^0) * (3 - ((1) * (s^0 * t^1))) := by positivity
    _ = branchM_A0 s t + branchD_A0 s t := by
      unfold branchM_A0 branchD_A0
      ring

def branchD_A1 (s t : ℝ) : ℝ := (-1) * (s^0 * t^2) + (1) * (s^0 * t^1)
def branchM_A1 (s t : ℝ) : ℝ := (4) * (s^0 * t^1)

theorem branch_bound_A1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_A1 s t - branchD_A1 s t := by
  calc
    0 < (1) * (s^0 * t^2) + (3) * (s^0 * t^1) := by positivity
    _ = branchM_A1 s t - branchD_A1 s t := by
      unfold branchM_A1 branchD_A1
      ring

theorem branch_bound_A1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_A1 s t + branchD_A1 s t := by
  have hb0_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (5 - ((1) * (s^0 * t^1))) := by
    linarith only [hb0_0]
  calc
    0 < (s^0 * t^1) * (5 - ((1) * (s^0 * t^1))) := by positivity
    _ = branchM_A1 s t + branchD_A1 s t := by
      unfold branchM_A1 branchD_A1
      ring

def branchD_B0 (s t : ℝ) : ℝ := (1) * (s^0 * t^2) + (1) * (s^0 * t^1) + (-1) * (s^0 * t^0)
def branchM_B0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_B0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B0 s t - branchD_B0 s t := by
  have hb0_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (3 - ((1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by
    linarith only [hb0_0, hb0_1]
  calc
    0 < (s^0 * t^0) * (3 - ((1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by positivity
    _ = branchM_B0 s t - branchD_B0 s t := by
      unfold branchM_B0 branchD_B0
      ring

theorem branch_bound_B0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B0 s t + branchD_B0 s t := by
  calc
    0 < (1) * (s^0 * t^2) + (1) * (s^0 * t^1) + (1) * (s^0 * t^0) := by positivity
    _ = branchM_B0 s t + branchD_B0 s t := by
      unfold branchM_B0 branchD_B0
      ring

def branchD_B1 (s t : ℝ) : ℝ := (2) * (s^1 * t^1) + (-1) * (s^0 * t^2) + (-1) * (s^0 * t^1)
def branchM_B1 (s t : ℝ) : ℝ := (4) * (s^0 * t^1)

theorem branch_bound_B1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B1 s t - branchD_B1 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (5 - ((2) * (s^1 * t^0))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^0 * t^2) + (s^0 * t^1) * (5 - ((2) * (s^1 * t^0))) := by positivity
    _ = branchM_B1 s t - branchD_B1 s t := by
      unfold branchM_B1 branchD_B1
      ring

theorem branch_bound_B1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B1 s t + branchD_B1 s t := by
  have hb1_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^0 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^1) * (3 - ((1) * (s^0 * t^1))) := by positivity
    _ = branchM_B1 s t + branchD_B1 s t := by
      unfold branchM_B1 branchD_B1
      ring

def branchD_B2 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1)
def branchM_B2 (s t : ℝ) : ℝ := (4) * (s^0 * t^1)

theorem branch_bound_B2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B2 s t - branchD_B2 s t := by
  calc
    0 < (2) * (s^1 * t^1) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_B2 s t - branchD_B2 s t := by
      unfold branchM_B2 branchD_B2
      ring

theorem branch_bound_B2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_B2 s t + branchD_B2 s t := by
  have hb0_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (4 - ((2) * (s^1 * t^0))) := by
    linarith only [hb0_0]
  calc
    0 < (s^0 * t^1) * (4 - ((2) * (s^1 * t^0))) := by positivity
    _ = branchM_B2 s t + branchD_B2 s t := by
      unfold branchM_B2 branchD_B2
      ring

def branchD_Plus0 (s t : ℝ) : ℝ := (2) * (s^0 * t^2) + (-2) * (s^0 * t^1) + (1) * (s^0 * t^0)
def branchM_Plus0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_Plus0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus0 s t - branchD_Plus0 s t := by
  have hb1_0 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((2) * (s^0 * t^2))) := by
    linarith only [hb1_0]
  calc
    0 < (2) * (s^0 * t^1) + (s^0 * t^0) * (1 - ((2) * (s^0 * t^2))) := by positivity
    _ = branchM_Plus0 s t - branchD_Plus0 s t := by
      unfold branchM_Plus0 branchD_Plus0
      ring

theorem branch_bound_Plus0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus0 s t + branchD_Plus0 s t := by
  have hb1_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((2) * (s^0 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (2) * (s^0 * t^2) + (s^0 * t^0) * (3 - ((2) * (s^0 * t^1))) := by positivity
    _ = branchM_Plus0 s t + branchD_Plus0 s t := by
      unfold branchM_Plus0 branchD_Plus0
      ring

def branchD_Plus1 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1) + (-2) * (s^0 * t^2) + (2) * (s^0 * t^1)
def branchM_Plus1 (s t : ℝ) : ℝ := (4) * (s^0 * t^1)

theorem branch_bound_Plus1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus1 s t - branchD_Plus1 s t := by
  calc
    0 < (2) * (s^1 * t^1) + (2) * (s^0 * t^2) + (2) * (s^0 * t^1) := by positivity
    _ = branchM_Plus1 s t - branchD_Plus1 s t := by
      unfold branchM_Plus1 branchD_Plus1
      ring

theorem branch_bound_Plus1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus1 s t + branchD_Plus1 s t := by
  have hb0_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (6 - ((2) * (s^1 * t^0) + (2) * (s^0 * t^1))) := by
    linarith only [hb0_0, hb0_1]
  calc
    0 < (s^0 * t^1) * (6 - ((2) * (s^1 * t^0) + (2) * (s^0 * t^1))) := by positivity
    _ = branchM_Plus1 s t + branchD_Plus1 s t := by
      unfold branchM_Plus1 branchD_Plus1
      ring

def branchD_Plus2 (s t : ℝ) : ℝ := (2) * (s^1 * t^1)
def branchM_Plus2 (s t : ℝ) : ℝ := (4) * (s^0 * t^1)

theorem branch_bound_Plus2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus2 s t - branchD_Plus2 s t := by
  have hb0_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (4 - ((2) * (s^1 * t^0))) := by
    linarith only [hb0_0]
  calc
    0 < (s^0 * t^1) * (4 - ((2) * (s^1 * t^0))) := by positivity
    _ = branchM_Plus2 s t - branchD_Plus2 s t := by
      unfold branchM_Plus2 branchD_Plus2
      ring

theorem branch_bound_Plus2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Plus2 s t + branchD_Plus2 s t := by
  calc
    0 < (2) * (s^1 * t^1) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_Plus2 s t + branchD_Plus2 s t := by
      unfold branchM_Plus2 branchD_Plus2
      ring

def branchD_I0 (s t : ℝ) : ℝ := (((-1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchM_I0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_I0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I0 s t - branchD_I0 s t := by
  have hb2_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (1 - ((1) * (s^1 * t^1))) := by
    linarith only [hb2_0]
  calc
    0 < (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (1 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_I0 s t - branchD_I0 s t := by
      unfold branchM_I0 branchD_I0
      ring

theorem branch_bound_I0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I0 s t + branchD_I0 s t := by
  have hb1_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by
    linarith only [hb1_0, hb1_1]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (3 - ((((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by positivity
    _ = branchM_I0 s t + branchD_I0 s t := by
      unfold branchM_I0 branchD_I0
      ring

def branchD_I1 (s t : ℝ) : ℝ := (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchM_I1 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_I1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I1 s t - branchD_I1 s t := by
  have hb0_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (3 - ((((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0))) := by
    linarith only [hb0_0, hb0_1, hb0_2]
  calc
    0 < (s^0 * t^0) * (3 - ((((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0))) := by positivity
    _ = branchM_I1 s t - branchD_I1 s t := by
      unfold branchM_I1 branchD_I1
      ring

theorem branch_bound_I1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I1 s t + branchD_I1 s t := by
  calc
    0 < (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (1) * (s^0 * t^0) := by positivity
    _ = branchM_I1 s t + branchD_I1 s t := by
      unfold branchM_I1 branchD_I1
      ring

def branchD_I2 (s t : ℝ) : ℝ := (-2) * (s^1 * t^1)
def branchM_I2 (s t : ℝ) : ℝ := (4) * (s^1 * t^0) + (4) * (s^0 * t^1)

theorem branch_bound_I2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I2 s t - branchD_I2 s t := by
  calc
    0 < (2) * (s^1 * t^1) + (4) * (s^1 * t^0) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_I2 s t - branchD_I2 s t := by
      unfold branchM_I2 branchD_I2
      ring

theorem branch_bound_I2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_I2 s t + branchD_I2 s t := by
  have hb0_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (4 - ((2) * (s^0 * t^1))) := by
    linarith only [hb0_0]
  calc
    0 < (s^1 * t^0) * (4 - ((2) * (s^0 * t^1))) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_I2 s t + branchD_I2 s t := by
      unfold branchM_I2 branchD_I2
      ring

def branchD_Z0 (s t : ℝ) : ℝ := (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchM_Z0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_Z0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Z0 s t - branchD_Z0 s t := by
  have hb1_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((1) * (s^1 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (1 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_Z0 s t - branchD_Z0 s t := by
      unfold branchM_Z0 branchD_Z0
      ring

theorem branch_bound_Z0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Z0 s t + branchD_Z0 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^1 * t^0))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (3 - ((1) * (s^1 * t^0))) := by positivity
    _ = branchM_Z0 s t + branchD_Z0 s t := by
      unfold branchM_Z0 branchD_Z0
      ring

def branchD_Z1 (s t : ℝ) : ℝ := (-1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchM_Z1 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_Z1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Z1 s t - branchD_Z1 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^1 * t^0))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (3 - ((1) * (s^1 * t^0))) := by positivity
    _ = branchM_Z1 s t - branchD_Z1 s t := by
      unfold branchM_Z1 branchD_Z1
      ring

theorem branch_bound_Z1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_Z1 s t + branchD_Z1 s t := by
  have hb1_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((1) * (s^1 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (1 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_Z1 s t + branchD_Z1 s t := by
      unfold branchM_Z1 branchD_Z1
      ring

def branchD_U0 (s t : ℝ) : ℝ := (-1) * (s^2 * t^0) + (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (-1) * (s^0 * t^0)
def branchM_U0 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_U0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U0 s t - branchD_U0 s t := by
  have hb2_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (3 - ((1) * (s^1 * t^1))) := by
    linarith only [hb2_0]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (3 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_U0 s t - branchD_U0 s t := by
      unfold branchM_U0 branchD_U0
      ring

theorem branch_bound_U0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U0 s t + branchD_U0 s t := by
  have hb1_0 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by
    linarith only [hb1_0, hb1_1]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (1 - ((1) * (s^2 * t^0) + (1) * (s^1 * t^0))) := by positivity
    _ = branchM_U0 s t + branchD_U0 s t := by
      unfold branchM_U0 branchD_U0
      ring

def branchD_U1 (s t : ℝ) : ℝ := (1) * (s^1 * t^1) + (-1) * (s^1 * t^0) + (1) * (s^0 * t^0)
def branchM_U1 (s t : ℝ) : ℝ := (2) * (s^0 * t^0)

theorem branch_bound_U1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U1 s t - branchD_U1 s t := by
  have hb1_0 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (1 - ((1) * (s^1 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (1 - ((1) * (s^1 * t^1))) := by positivity
    _ = branchM_U1 s t - branchD_U1 s t := by
      unfold branchM_U1 branchD_U1
      ring

theorem branch_bound_U1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U1 s t + branchD_U1 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (3 - ((1) * (s^1 * t^0))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (3 - ((1) * (s^1 * t^0))) := by positivity
    _ = branchM_U1 s t + branchD_U1 s t := by
      unfold branchM_U1 branchD_U1
      ring

def branchD_U2 (s t : ℝ) : ℝ := (1) * (s^2 * t^0) + (-2) * (s^1 * t^1) + (2) * (s^1 * t^0)
def branchM_U2 (s t : ℝ) : ℝ := (4) * (s^1 * t^0) + (4) * (s^0 * t^1)

theorem branch_bound_U2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U2 s t - branchD_U2 s t := by
  have hb1_0 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (2 - ((1) * (s^1 * t^0))) := by
    linarith only [hb1_0]
  calc
    0 < (2) * (s^1 * t^1) + (s^1 * t^0) * (2 - ((1) * (s^1 * t^0))) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_U2 s t - branchD_U2 s t := by
      unfold branchM_U2 branchD_U2
      ring

theorem branch_bound_U2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < branchM_U2 s t + branchD_U2 s t := by
  have hb1_0 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (6 - ((2) * (s^0 * t^1))) := by
    linarith only [hb1_0]
  calc
    0 < (1) * (s^2 * t^0) + (s^1 * t^0) * (6 - ((2) * (s^0 * t^1))) + (4) * (s^0 * t^1) := by positivity
    _ = branchM_U2 s t + branchD_U2 s t := by
      unfold branchM_U2 branchD_U2
      ring

theorem branch_location_H0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_H0 s t - (0)) - branchE_H0 s t := by
  have hb3_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_5 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg3 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by
    linarith only [hb3_0, hb3_1, hb3_2, hb3_3, hb3_4, hb3_5]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) - (branchP_H0 s t - (0)) - branchE_H0 s t := by
      unfold branchP_H0 branchE_H0
      ring

theorem branch_location_H0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_H0 s t - (0)) - branchE_H0 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_5 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_6 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4, hb2_5, hb2_6]
  calc
    0 < (2) * (s^1 * t^1) + (1) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) + (branchP_H0 s t - (0)) - branchE_H0 s t := by
      unfold branchP_H0 branchE_H0
      ring

theorem branch_location_H1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_H1 s t - (0)) - branchE_H1 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4]
  calc
    0 < (1) * (s^1 * t^1) + (1) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) - (branchP_H1 s t - (0)) - branchE_H1 s t := by
      unfold branchP_H1 branchE_H1
      ring

theorem branch_location_H1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_H1 s t - (0)) - branchE_H1 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  calc
    0 < (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) + (branchP_H1 s t - (0)) - branchE_H1 s t := by
      unfold branchP_H1 branchE_H1
      ring

theorem branch_location_H2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_H2 s t - (0)) - branchE_H2 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_H2 s t - (0)) - branchE_H2 s t := by
      unfold branchP_H2 branchE_H2
      ring

theorem branch_location_H2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_H2 s t - (0)) - branchE_H2 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_H2 s t - (0)) - branchE_H2 s t := by
      unfold branchP_H2 branchE_H2
      ring

theorem branch_location_A0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_A0 s t - (0)) - branchE_A0 s t := by
  have hb1_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) - (branchP_A0 s t - (0)) - branchE_A0 s t := by
      unfold branchP_A0 branchE_A0
      ring

theorem branch_location_A0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_A0 s t - (0)) - branchE_A0 s t := by
  have hb1_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (1) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) + (branchP_A0 s t - (0)) - branchE_A0 s t := by
      unfold branchP_A0 branchE_A0
      ring

theorem branch_location_A1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_A1 s t - (0)) - branchE_A1 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3]
  calc
    0 < (1) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) - (branchP_A1 s t - (0)) - branchE_A1 s t := by
      unfold branchP_A1 branchE_A1
      ring

theorem branch_location_A1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_A1 s t - (0)) - branchE_A1 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3]
  calc
    0 < (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) + (branchP_A1 s t - (0)) - branchE_A1 s t := by
      unfold branchP_A1 branchE_A1
      ring

theorem branch_location_B0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_B0 s t - (0)) - branchE_B0 s t := by
  have hb0_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3]
  calc
    0 < (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) - (branchP_B0 s t - (0)) - branchE_B0 s t := by
      unfold branchP_B0 branchE_B0
      ring

theorem branch_location_B0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_B0 s t - (0)) - branchE_B0 s t := by
  have hb2_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1]
  calc
    0 < (1) * (s^0 * t^2) + (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_B0 s t - (0)) - branchE_B0 s t := by
      unfold branchP_B0 branchE_B0
      ring

theorem branch_location_B1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_B1 s t - (0)) - branchE_B1 s t := by
  have hb2_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3]
  calc
    0 < (1) * (s^0 * t^2) + (1) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_B1 s t - (0)) - branchE_B1 s t := by
      unfold branchP_B1 branchE_B1
      ring

theorem branch_location_B1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_B1 s t - (0)) - branchE_B1 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (1) * (s^0 * t^2) + (1) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) + (branchP_B1 s t - (0)) - branchE_B1 s t := by
      unfold branchP_B1 branchE_B1
      ring

theorem branch_location_B2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_B2 s t - (0)) - branchE_B2 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_B2 s t - (0)) - branchE_B2 s t := by
      unfold branchP_B2 branchE_B2
      ring

theorem branch_location_B2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_B2 s t - (0)) - branchE_B2 s t := by
  have hb0_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3]
  calc
    0 < (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_B2 s t - (0)) - branchE_B2 s t := by
      unfold branchP_B2 branchE_B2
      ring

theorem branch_location_Plus0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_Plus0 s t - (0)) - branchE_Plus0 s t := by
  have hb1_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^2))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (2) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) - (branchP_Plus0 s t - (0)) - branchE_Plus0 s t := by
      unfold branchP_Plus0 branchE_Plus0
      ring

theorem branch_location_Plus0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_Plus0 s t - (0)) - branchE_Plus0 s t := by
  have hb1_0 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (2) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) + (branchP_Plus0 s t - (0)) - branchE_Plus0 s t := by
      unfold branchP_Plus0 branchE_Plus0
      ring

theorem branch_location_Plus1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_Plus1 s t - (0)) - branchE_Plus1 s t := by
  have hb2_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3]
  calc
    0 < (2) * (s^1 * t^1) + (2) * (s^0 * t^2) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3) + (2) * (s^0 * t^1))) := by positivity
    _ = (1/4:ℝ) - (branchP_Plus1 s t - (0)) - branchE_Plus1 s t := by
      unfold branchP_Plus1 branchE_Plus1
      ring

theorem branch_location_Plus1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_Plus1 s t - (0)) - branchE_Plus1 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3) + (2) * (s^0 * t^2))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (2) * (s^0 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3) + (2) * (s^0 * t^2))) := by positivity
    _ = (1/4:ℝ) + (branchP_Plus1 s t - (0)) - branchE_Plus1 s t := by
      unfold branchP_Plus1 branchE_Plus1
      ring

theorem branch_location_Plus2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_Plus2 s t - (0)) - branchE_Plus2 s t := by
  have hb0_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3]
  calc
    0 < (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_Plus2 s t - (0)) - branchE_Plus2 s t := by
      unfold branchP_Plus2 branchE_Plus2
      ring

theorem branch_location_Plus2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_Plus2 s t - (0)) - branchE_Plus2 s t := by
  have hb1_0 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^2 * t^1) + (128) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_Plus2 s t - (0)) - branchE_Plus2 s t := by
      unfold branchP_Plus2 branchE_Plus2
      ring

theorem branch_location_I0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_I0 s t - (1)) - branchE_I0 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4]
  calc
    0 < (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_I0 s t - (1)) - branchE_I0 s t := by
      unfold branchP_I0 branchE_I0
      ring

theorem branch_location_I0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_I0 s t - (1)) - branchE_I0 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (((1:ℝ)/2)) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (((1:ℝ)/2)) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_I0 s t - (1)) - branchE_I0 s t := by
      unfold branchP_I0 branchE_I0
      ring

theorem branch_location_I1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_I1 s t - (-1)) - branchE_I1 s t := by
  have hb0_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_4 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_5 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_6 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (((1:ℝ)/2)) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3, hb0_4, hb0_5, hb0_6]
  calc
    0 < (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (((1:ℝ)/2)) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_I1 s t - (-1)) - branchE_I1 s t := by
      unfold branchP_I1 branchE_I1
      ring

theorem branch_location_I1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_I1 s t - (-1)) - branchE_I1 s t := by
  have hb3_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg3 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by
    linarith only [hb3_0, hb3_1, hb3_2, hb3_3]
  calc
    0 < (((1:ℝ)/2)) * (s^2 * t^0) + (1) * (s^1 * t^1) + (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_I1 s t - (-1)) - branchE_I1 s t := by
      unfold branchP_I1 branchE_I1
      ring

theorem branch_location_I2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_I2 s t - (0)) - branchE_I2 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_I2 s t - (0)) - branchE_I2 s t := by
      unfold branchP_I2 branchE_I2
      ring

theorem branch_location_I2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_I2 s t - (0)) - branchE_I2 s t := by
  have hb0_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3, hb0_4]
  calc
    0 < (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_I2 s t - (0)) - branchE_I2 s t := by
      unfold branchP_I2 branchE_I2
      ring

theorem branch_location_Z0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_Z0 s t - (1)) - branchE_Z0 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_Z0 s t - (1)) - branchE_Z0 s t := by
      unfold branchP_Z0 branchE_Z0
      ring

theorem branch_location_Z0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_Z0 s t - (1)) - branchE_Z0 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_Z0 s t - (1)) - branchE_Z0 s t := by
      unfold branchP_Z0 branchE_Z0
      ring

theorem branch_location_Z1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_Z1 s t - (-1)) - branchE_Z1 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_Z1 s t - (-1)) - branchE_Z1 s t := by
      unfold branchP_Z1 branchE_Z1
      ring

theorem branch_location_Z1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_Z1 s t - (-1)) - branchE_Z1 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_Z1 s t - (-1)) - branchE_Z1 s t := by
      unfold branchP_Z1 branchE_Z1
      ring

theorem branch_location_U0_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_U0 s t - (0)) - branchE_U0 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4]
  calc
    0 < (1) * (s^2 * t^0) + (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_U0 s t - (0)) - branchE_U0 s t := by
      unfold branchP_U0 branchE_U0
      ring

theorem branch_location_U0_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_U0 s t - (0)) - branchE_U0 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_U0 s t - (0)) - branchE_U0 s t := by
      unfold branchP_U0 branchE_U0
      ring

theorem branch_location_U1_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_U1 s t - (1)) - branchE_U1 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_U1 s t - (1)) - branchE_U1 s t := by
      unfold branchP_U1 branchE_U1
      ring

theorem branch_location_U1_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_U1 s t - (1)) - branchE_U1 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4]
  calc
    0 < (1) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (1) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_U1 s t - (1)) - branchE_U1 s t := by
      unfold branchP_U1 branchE_U1
      ring

theorem branch_location_U2_hi {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) - (branchP_U2 s t - (0)) - branchE_U2 s t := by
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (2) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  calc
    0 < (2) * (s^1 * t^1) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (1) * (s^2 * t^0) + (192) * (s^1 * t^2) + (2) * (s^1 * t^0) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) - (branchP_U2 s t - (0)) - branchE_U2 s t := by
      unfold branchP_U2 branchE_U2
      ring

theorem branch_location_U2_lo {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < (1/4:ℝ) + (branchP_U2 s t - (0)) - branchE_U2 s t := by
  have hb2_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4]
  calc
    0 < (1) * (s^2 * t^0) + (2) * (s^1 * t^0) + (s^0 * t^0) * (((1:ℝ)/4) - ((64) * (s^3 * t^0) + (192) * (s^2 * t^1) + (192) * (s^1 * t^2) + (2) * (s^1 * t^1) + (64) * (s^0 * t^3))) := by positivity
    _ = (1/4:ℝ) + (branchP_U2 s t - (0)) - branchE_U2 s t := by
      unfold branchP_U2 branchE_U2
      ring

def approxCostH (s t : ℝ) : ℝ := (2) * (s^4 * t^0) + (-6) * (s^3 * t^1) + (4) * (s^3 * t^0) + (4) * (s^2 * t^2) + (-4) * (s^2 * t^1) + (-2) * (s^2 * t^0) + (6) * (s^1 * t^3) + (-8) * (s^1 * t^2) + (8) * (s^1 * t^1) + (-4) * (s^1 * t^0) + (2) * (s^0 * t^4) + (-4) * (s^0 * t^3) + (4) * (s^0 * t^2) + (-2) * (s^0 * t^1) + (2) * (s^0 * t^0)
def approxErrorH (s t : ℝ) : ℝ := (12288) * (s^6 * t^0) + (73728) * (s^5 * t^1) + (184320) * (s^4 * t^2) + (512) * (s^4 * t^0) + (245760) * (s^3 * t^3) + (2048) * (s^3 * t^1) + (512) * (s^3 * t^0) + (184320) * (s^2 * t^4) + (3072) * (s^2 * t^2) + (1536) * (s^2 * t^1) + (73728) * (s^1 * t^5) + (2048) * (s^1 * t^3) + (1536) * (s^1 * t^2) + (12288) * (s^0 * t^6) + (512) * (s^0 * t^4) + (512) * (s^0 * t^3)

def approxCostI (s t : ℝ) : ℝ := (((1:ℝ)/2)) * (s^4 * t^0) + (2) * (s^3 * t^0) + (6) * (s^2 * t^2) + (-4) * (s^1 * t^0) + (2) * (s^0 * t^0)
def approxErrorI (s t : ℝ) : ℝ := (12288) * (s^6 * t^0) + (73728) * (s^5 * t^1) + (184320) * (s^4 * t^2) + (512) * (s^4 * t^0) + (245760) * (s^3 * t^3) + (2048) * (s^3 * t^1) + (512) * (s^3 * t^0) + (184320) * (s^2 * t^4) + (3072) * (s^2 * t^2) + (1536) * (s^2 * t^1) + (73728) * (s^1 * t^5) + (2048) * (s^1 * t^3) + (1536) * (s^1 * t^2) + (12288) * (s^0 * t^6) + (512) * (s^0 * t^4) + (512) * (s^0 * t^3)

def approxCostZ (s t : ℝ) : ℝ := (2) * (s^2 * t^2) + (-4) * (s^2 * t^1) + (2) * (s^2 * t^0) + (4) * (s^1 * t^1) + (-4) * (s^1 * t^0) + (2) * (s^0 * t^0)
def approxErrorZ (s t : ℝ) : ℝ := (8192) * (s^6 * t^0) + (49152) * (s^5 * t^1) + (122880) * (s^4 * t^2) + (163840) * (s^3 * t^3) + (512) * (s^3 * t^0) + (122880) * (s^2 * t^4) + (1536) * (s^2 * t^1) + (49152) * (s^1 * t^5) + (1536) * (s^1 * t^2) + (8192) * (s^0 * t^6) + (512) * (s^0 * t^3)

def approxCostU (s t : ℝ) : ℝ := (2) * (s^4 * t^0) + (-6) * (s^3 * t^1) + (6) * (s^3 * t^0) + (6) * (s^2 * t^2) + (-12) * (s^2 * t^1) + (8) * (s^2 * t^0) + (2) * (s^0 * t^0)
def approxErrorU (s t : ℝ) : ℝ := (12288) * (s^6 * t^0) + (73728) * (s^5 * t^1) + (184320) * (s^4 * t^2) + (512) * (s^4 * t^0) + (245760) * (s^3 * t^3) + (2048) * (s^3 * t^1) + (512) * (s^3 * t^0) + (184320) * (s^2 * t^4) + (3072) * (s^2 * t^2) + (1536) * (s^2 * t^1) + (73728) * (s^1 * t^5) + (2048) * (s^1 * t^3) + (1536) * (s^1 * t^2) + (12288) * (s^0 * t^6) + (512) * (s^0 * t^4) + (512) * (s^0 * t^3)

def approxCostMinus (s t : ℝ) : ℝ := (8) * (s^2 * t^2) + (-4) * (s^1 * t^3) + (-4) * (s^1 * t^2) + (4) * (s^0 * t^4) + (4) * (s^0 * t^2) + (-4) * (s^0 * t^1) + (2) * (s^0 * t^0)
def approxErrorMinus (s t : ℝ) : ℝ := (12288) * (s^4 * t^2) + (49152) * (s^3 * t^3) + (81920) * (s^2 * t^4) + (1536) * (s^2 * t^2) + (65536) * (s^1 * t^5) + (3072) * (s^1 * t^3) + (512) * (s^1 * t^2) + (20480) * (s^0 * t^6) + (1536) * (s^0 * t^4) + (512) * (s^0 * t^3)

def approxCostPlus (s t : ℝ) : ℝ := (8) * (s^2 * t^2) + (8) * (s^1 * t^3) + (-8) * (s^1 * t^2) + (8) * (s^0 * t^4) + (-16) * (s^0 * t^3) + (12) * (s^0 * t^2) + (-4) * (s^0 * t^1) + (2) * (s^0 * t^0)
def approxErrorPlus (s t : ℝ) : ℝ := (8192) * (s^4 * t^2) + (32768) * (s^3 * t^3) + (53248) * (s^2 * t^4) + (1024) * (s^2 * t^2) + (40960) * (s^1 * t^5) + (2048) * (s^1 * t^3) + (256) * (s^1 * t^2) + (12288) * (s^0 * t^6) + (1024) * (s^0 * t^4) + (256) * (s^0 * t^3)

theorem cost_certificate_I_H {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < approxCostI s t - approxCostH s t - approxErrorI s t - approxErrorH s t := by
  have hb0_0 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (2 - ((24576) * (s^4 * t^0) + (((2051:ℝ)/2)) * (s^2 * t^0) + (1026) * (s^1 * t^0))) := by
    linarith only [hb0_0, hb0_1, hb0_2]
  have hb1_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_6 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_7 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_8 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_9 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_10 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_11 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_12 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_13 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (2 - ((147456) * (s^5 * t^0) + (368640) * (s^4 * t^1) + (491520) * (s^3 * t^2) + (4090) * (s^3 * t^0) + (368640) * (s^2 * t^3) + (6142) * (s^2 * t^1) + (3068) * (s^2 * t^0) + (147456) * (s^1 * t^4) + (4102) * (s^1 * t^2) + (3064) * (s^1 * t^1) + (8) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (1026) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_7, hb1_8, hb1_9, hb1_10, hb1_11, hb1_12, hb1_13, hb1_14]
  calc
    0 < (s^2 * t^0) * (2 - ((24576) * (s^4 * t^0) + (((2051:ℝ)/2)) * (s^2 * t^0) + (1026) * (s^1 * t^0))) + (s^0 * t^1) * (2 - ((147456) * (s^5 * t^0) + (368640) * (s^4 * t^1) + (491520) * (s^3 * t^2) + (4090) * (s^3 * t^0) + (368640) * (s^2 * t^3) + (6142) * (s^2 * t^1) + (3068) * (s^2 * t^0) + (147456) * (s^1 * t^4) + (4102) * (s^1 * t^2) + (3064) * (s^1 * t^1) + (8) * (s^1 * t^0) + (24576) * (s^0 * t^5) + (1026) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by positivity
    _ = approxCostI s t - approxCostH s t - approxErrorI s t - approxErrorH s t := by
      unfold approxCostI approxCostH approxErrorI approxErrorH
      ring

theorem cost_certificate_Z_H {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < approxCostZ s t - approxCostH s t - approxErrorZ s t - approxErrorH s t := by
  have hb0_0 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (4 - ((20480) * (s^4 * t^0) + (514) * (s^2 * t^0) + (1028) * (s^1 * t^0))) := by
    linarith only [hb0_0, hb0_1, hb0_2]
  have hb1_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_6 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_7 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_8 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_9 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_10 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_11 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_12 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_13 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_14 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (2 - ((122880) * (s^5 * t^0) + (307200) * (s^4 * t^1) + (409600) * (s^3 * t^2) + (2042) * (s^3 * t^0) + (307200) * (s^2 * t^3) + (3074) * (s^2 * t^1) + (3072) * (s^2 * t^0) + (122880) * (s^1 * t^4) + (2054) * (s^1 * t^2) + (3064) * (s^1 * t^1) + (4) * (s^1 * t^0) + (20480) * (s^0 * t^5) + (514) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_7, hb1_8, hb1_9, hb1_10, hb1_11, hb1_12, hb1_13, hb1_14]
  calc
    0 < (s^2 * t^0) * (4 - ((20480) * (s^4 * t^0) + (514) * (s^2 * t^0) + (1028) * (s^1 * t^0))) + (s^0 * t^1) * (2 - ((122880) * (s^5 * t^0) + (307200) * (s^4 * t^1) + (409600) * (s^3 * t^2) + (2042) * (s^3 * t^0) + (307200) * (s^2 * t^3) + (3074) * (s^2 * t^1) + (3072) * (s^2 * t^0) + (122880) * (s^1 * t^4) + (2054) * (s^1 * t^2) + (3064) * (s^1 * t^1) + (4) * (s^1 * t^0) + (20480) * (s^0 * t^5) + (514) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by positivity
    _ = approxCostZ s t - approxCostH s t - approxErrorZ s t - approxErrorH s t := by
      unfold approxCostZ approxCostH approxErrorZ approxErrorH
      ring

theorem cost_certificate_U_H {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < approxCostU s t - approxCostH s t - approxErrorU s t - approxErrorH s t := by
  have hb1_0 : (s^5 * t^0) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 5 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^4 * t^1) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^3 * t^2) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^2 * t^3) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_6 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_7 : (s^1 * t^4) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_8 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_9 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_10 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_11 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_12 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_13 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (4 - ((24576) * (s^5 * t^0) + (147456) * (s^4 * t^1) + (368640) * (s^3 * t^2) + (1024) * (s^3 * t^0) + (491520) * (s^2 * t^3) + (4096) * (s^2 * t^1) + (1022) * (s^2 * t^0) + (368640) * (s^1 * t^4) + (6142) * (s^1 * t^2) + (3080) * (s^1 * t^1) + (147456) * (s^0 * t^5) + (4102) * (s^0 * t^3) + (3064) * (s^0 * t^2) + (8) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_7, hb1_8, hb1_9, hb1_10, hb1_11, hb1_12, hb1_13]
  have hb2_0 : (s^0 * t^5) ≤ ((1:ℝ)/1000000000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 5
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_2 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_3 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (2 - ((24576) * (s^0 * t^5) + (1026) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1, hb2_2, hb2_3]
  calc
    0 < (10) * (s^2 * t^0) + (s^1 * t^0) * (4 - ((24576) * (s^5 * t^0) + (147456) * (s^4 * t^1) + (368640) * (s^3 * t^2) + (1024) * (s^3 * t^0) + (491520) * (s^2 * t^3) + (4096) * (s^2 * t^1) + (1022) * (s^2 * t^0) + (368640) * (s^1 * t^4) + (6142) * (s^1 * t^2) + (3080) * (s^1 * t^1) + (147456) * (s^0 * t^5) + (4102) * (s^0 * t^3) + (3064) * (s^0 * t^2) + (8) * (s^0 * t^1))) + (s^0 * t^1) * (2 - ((24576) * (s^0 * t^5) + (1026) * (s^0 * t^3) + (1020) * (s^0 * t^2) + (4) * (s^0 * t^1))) := by positivity
    _ = approxCostU s t - approxCostH s t - approxErrorU s t - approxErrorH s t := by
      unfold approxCostU approxCostH approxErrorU approxErrorH
      ring

theorem cost_certificate_plus_minus {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < approxCostPlus s t - approxCostMinus s t - approxErrorPlus s t - approxErrorMinus s t := by
  have hb0_0 : (s^4 * t^0) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 4 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^3 * t^1) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_2 : (s^2 * t^2) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_3 : (s^2 * t^0) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_4 : (s^1 * t^3) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_5 : (s^1 * t^1) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_6 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_7 : (s^0 * t^4) ≤ ((1:ℝ)/1000000000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 4
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_8 : (s^0 * t^2) ≤ ((1:ℝ)/1000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_9 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (8 - ((20480) * (s^4 * t^0) + (81920) * (s^3 * t^1) + (135168) * (s^2 * t^2) + (2560) * (s^2 * t^0) + (106496) * (s^1 * t^3) + (5108) * (s^1 * t^1) + (772) * (s^1 * t^0) + (32768) * (s^0 * t^4) + (2556) * (s^0 * t^2) + (784) * (s^0 * t^1))) := by
    linarith only [hb0_0, hb0_1, hb0_2, hb0_3, hb0_4, hb0_5, hb0_6, hb0_7, hb0_8, hb0_9]
  calc
    0 < (s^0 * t^2) * (8 - ((20480) * (s^4 * t^0) + (81920) * (s^3 * t^1) + (135168) * (s^2 * t^2) + (2560) * (s^2 * t^0) + (106496) * (s^1 * t^3) + (5108) * (s^1 * t^1) + (772) * (s^1 * t^0) + (32768) * (s^0 * t^4) + (2556) * (s^0 * t^2) + (784) * (s^0 * t^1))) := by positivity
    _ = approxCostPlus s t - approxCostMinus s t - approxErrorPlus s t - approxErrorMinus s t := by
      unfold approxCostPlus approxCostMinus approxErrorPlus approxErrorMinus
      ring

theorem cost_certificate_transition_neg1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < 2000*(s+t)^3 - (approxCostH s t - approxCostMinus s t - (2*t-4*s+8*s*t-2*s^2)) - approxErrorH s t - approxErrorMinus s t := by
  have hb0_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (1484 - ((12288) * (s^3 * t^0) + (514) * (s^1 * t^0))) := by
    linarith only [hb0_0, hb0_1]
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (4468 - ((73728) * (s^3 * t^0) + (196608) * (s^2 * t^1) + (294912) * (s^1 * t^2) + (2042) * (s^1 * t^0) + (266240) * (s^0 * t^3) + (4604) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  have hb2_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (3956 - ((139264) * (s^0 * t^3) + (5130) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1]
  have hb3_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg3 : 0 < (980 - ((32768) * (s^0 * t^3) + (2046) * (s^0 * t^1))) := by
    linarith only [hb3_0, hb3_1]
  calc
    0 < (s^3 * t^0) * (1484 - ((12288) * (s^3 * t^0) + (514) * (s^1 * t^0))) + (s^2 * t^1) * (4468 - ((73728) * (s^3 * t^0) + (196608) * (s^2 * t^1) + (294912) * (s^1 * t^2) + (2042) * (s^1 * t^0) + (266240) * (s^0 * t^3) + (4604) * (s^0 * t^1))) + (s^1 * t^2) * (3956 - ((139264) * (s^0 * t^3) + (5130) * (s^0 * t^1))) + (s^0 * t^3) * (980 - ((32768) * (s^0 * t^3) + (2046) * (s^0 * t^1))) := by positivity
    _ = 2000*(s+t)^3 - (approxCostH s t - approxCostMinus s t - (2*t-4*s+8*s*t-2*s^2)) - approxErrorH s t - approxErrorMinus s t := by
      unfold approxCostH approxCostMinus approxErrorH approxErrorMinus
      ring

theorem cost_certificate_transition_1 {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < 2000*(s+t)^3 + (approxCostH s t - approxCostMinus s t - (2*t-4*s+8*s*t-2*s^2)) - approxErrorH s t - approxErrorMinus s t := by
  have hb0_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb0_1 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hg0 : 0 < (1492 - ((12288) * (s^3 * t^0) + (510) * (s^1 * t^0))) := by
    linarith only [hb0_0, hb0_1]
  have hb1_0 : (s^3 * t^0) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 3 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_1 : (s^2 * t^1) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 2 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_2 : (s^1 * t^2) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 2
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_3 : (s^1 * t^0) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 1 0
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_4 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb1_5 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg1 : 0 < (4460 - ((73728) * (s^3 * t^0) + (196608) * (s^2 * t^1) + (294912) * (s^1 * t^2) + (2054) * (s^1 * t^0) + (266240) * (s^0 * t^3) + (4612) * (s^0 * t^1))) := by
    linarith only [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5]
  have hb2_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb2_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg2 : 0 < (3948 - ((139264) * (s^0 * t^3) + (5110) * (s^0 * t^1))) := by
    linarith only [hb2_0, hb2_1]
  have hb3_0 : (s^0 * t^3) ≤ ((1:ℝ)/1000000000000000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 3
    norm_num [jointSmall] at h ⊢
    exact h
  have hb3_1 : (s^0 * t^1) ≤ ((1:ℝ)/1000000) := by
    have h := monomial_bound hs.le ht.le hS hT 0 1
    norm_num [jointSmall] at h ⊢
    exact h
  have hg3 : 0 < (972 - ((32768) * (s^0 * t^3) + (2050) * (s^0 * t^1))) := by
    linarith only [hb3_0, hb3_1]
  calc
    0 < (s^3 * t^0) * (1492 - ((12288) * (s^3 * t^0) + (510) * (s^1 * t^0))) + (s^2 * t^1) * (4460 - ((73728) * (s^3 * t^0) + (196608) * (s^2 * t^1) + (294912) * (s^1 * t^2) + (2054) * (s^1 * t^0) + (266240) * (s^0 * t^3) + (4612) * (s^0 * t^1))) + (s^1 * t^2) * (3948 - ((139264) * (s^0 * t^3) + (5110) * (s^0 * t^1))) + (s^0 * t^3) * (972 - ((32768) * (s^0 * t^3) + (2050) * (s^0 * t^1))) := by positivity
    _ = 2000*(s+t)^3 + (approxCostH s t - approxCostMinus s t - (2*t-4*s+8*s*t-2*s^2)) - approxErrorH s t - approxErrorMinus s t := by
      unfold approxCostH approxCostMinus approxErrorH approxErrorMinus
      ring

def candidatePoly_H (r n x : ℝ) : ℝ := (-1) * (r^1 * n^2 * x^1) + (1) * (r^1 * n^2 * x^0) + (-1) * (r^1 * n^1 * x^2) + (1) * (r^1 * n^1 * x^1) + (-1) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^2 * x^1) + (-2) * (r^0 * n^2 * x^0) + (2) * (r^0 * n^1 * x^2) + (-2) * (r^0 * n^1 * x^1) + (2) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^3) + (1) * (r^0 * n^0 * x^1)

def branchCenter_H0 (r n : ℝ) : ℝ := (1) * (r^0 * n^0)
theorem branch_normalization_H0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_H0 s t y = s^1*t^2*candidatePoly_H s⁻¹ t⁻¹ (branchCenter_H0 s⁻¹ t⁻¹+y) := by
  unfold branchF_H0 candidatePoly_H branchCenter_H0
  field_simp [hs,ht] <;> ring

def branchCenter_H1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_H1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_H1 s t y = s^1*t^2*candidatePoly_H s⁻¹ t⁻¹ (branchCenter_H1 s⁻¹ t⁻¹+y) := by
  unfold branchF_H1 candidatePoly_H branchCenter_H1
  field_simp [hs,ht] <;> ring

def branchCenter_H2 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1) + (-1) * (r^0 * n^0)
theorem branch_normalization_H2 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_H2 s t y = s^2*t^2*candidatePoly_H s⁻¹ t⁻¹ (branchCenter_H2 s⁻¹ t⁻¹+y) := by
  unfold branchF_H2 candidatePoly_H branchCenter_H2
  field_simp [hs,ht] <;> ring

def candidatePoly_A (r n x : ℝ) : ℝ := (1) * (r^0 * n^1 * x^1) + (-1) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^2) + (-1) * (r^0 * n^0 * x^1) + (1) * (r^0 * n^0 * x^0)

def branchCenter_A0 (r n : ℝ) : ℝ := (1) * (r^0 * n^0)
theorem branch_normalization_A0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_A0 s t y = s^0*t^1*candidatePoly_A s⁻¹ t⁻¹ (branchCenter_A0 s⁻¹ t⁻¹+y) := by
  unfold branchF_A0 candidatePoly_A branchCenter_A0
  field_simp [hs,ht] <;> ring

def branchCenter_A1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_A1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_A1 s t y = s^0*t^1*candidatePoly_A s⁻¹ t⁻¹ (branchCenter_A1 s⁻¹ t⁻¹+y) := by
  unfold branchF_A1 candidatePoly_A branchCenter_A1
  field_simp [hs,ht] <;> ring

def candidatePoly_B (r n x : ℝ) : ℝ := (-1) * (r^1 * n^2 * x^1) + (-1) * (r^1 * n^2 * x^0) + (-1) * (r^1 * n^1 * x^2) + (-1) * (r^1 * n^1 * x^1) + (1) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^2 * x^1) + (1) * (r^0 * n^2 * x^0) + (2) * (r^0 * n^1 * x^2) + (2) * (r^0 * n^1 * x^1) + (-1) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^3) + (1) * (r^0 * n^0 * x^2) + (1) * (r^0 * n^0 * x^1)

def branchCenter_B0 (r n : ℝ) : ℝ := (-1) * (r^0 * n^0)
theorem branch_normalization_B0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_B0 s t y = s^1*t^2*candidatePoly_B s⁻¹ t⁻¹ (branchCenter_B0 s⁻¹ t⁻¹+y) := by
  unfold branchF_B0 candidatePoly_B branchCenter_B0
  field_simp [hs,ht] <;> ring

def branchCenter_B1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_B1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_B1 s t y = s^1*t^2*candidatePoly_B s⁻¹ t⁻¹ (branchCenter_B1 s⁻¹ t⁻¹+y) := by
  unfold branchF_B1 candidatePoly_B branchCenter_B1
  field_simp [hs,ht] <;> ring

def branchCenter_B2 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1)
theorem branch_normalization_B2 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_B2 s t y = s^2*t^2*candidatePoly_B s⁻¹ t⁻¹ (branchCenter_B2 s⁻¹ t⁻¹+y) := by
  unfold branchF_B2 candidatePoly_B branchCenter_B2
  field_simp [hs,ht] <;> ring

def candidatePoly_Plus (r n x : ℝ) : ℝ := (-1) * (r^1 * n^2 * x^1) + (1) * (r^1 * n^2 * x^0) + (-1) * (r^1 * n^1 * x^2) + (1) * (r^1 * n^1 * x^1) + (-2) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^2 * x^1) + (-1) * (r^0 * n^2 * x^0) + (2) * (r^0 * n^1 * x^2) + (-2) * (r^0 * n^1 * x^1) + (2) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^3) + (-1) * (r^0 * n^0 * x^2)

def branchCenter_Plus0 (r n : ℝ) : ℝ := (1) * (r^0 * n^0)
theorem branch_normalization_Plus0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_Plus0 s t y = s^1*t^2*candidatePoly_Plus s⁻¹ t⁻¹ (branchCenter_Plus0 s⁻¹ t⁻¹+y) := by
  unfold branchF_Plus0 candidatePoly_Plus branchCenter_Plus0
  field_simp [hs,ht] <;> ring

def branchCenter_Plus1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_Plus1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_Plus1 s t y = s^1*t^2*candidatePoly_Plus s⁻¹ t⁻¹ (branchCenter_Plus1 s⁻¹ t⁻¹+y) := by
  unfold branchF_Plus1 candidatePoly_Plus branchCenter_Plus1
  field_simp [hs,ht] <;> ring

def branchCenter_Plus2 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1)
theorem branch_normalization_Plus2 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_Plus2 s t y = s^2*t^2*candidatePoly_Plus s⁻¹ t⁻¹ (branchCenter_Plus2 s⁻¹ t⁻¹+y) := by
  unfold branchF_Plus2 candidatePoly_Plus branchCenter_Plus2
  field_simp [hs,ht] <;> ring

def candidatePoly_I (r n x : ℝ) : ℝ := (-1) * (r^1 * n^3 * x^0) + (-2) * (r^1 * n^2 * x^1) + (-1) * (r^1 * n^1 * x^2) + (1) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^3 * x^0) + (3) * (r^0 * n^2 * x^1) + (3) * (r^0 * n^1 * x^2) + (-1) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^3) + (1) * (r^0 * n^0 * x^1)

def branchCenter_I0 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_I0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_I0 s t y = s^1*t^1*candidatePoly_I s⁻¹ t⁻¹ (branchCenter_I0 s⁻¹ t⁻¹+y) := by
  unfold branchF_I0 candidatePoly_I branchCenter_I0
  field_simp [hs,ht] <;> ring

def branchCenter_I1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_I1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_I1 s t y = s^1*t^1*candidatePoly_I s⁻¹ t⁻¹ (branchCenter_I1 s⁻¹ t⁻¹+y) := by
  unfold branchF_I1 candidatePoly_I branchCenter_I1
  field_simp [hs,ht] <;> ring

def branchCenter_I2 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1)
theorem branch_normalization_I2 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_I2 s t y = s^2*t^2*candidatePoly_I s⁻¹ t⁻¹ (branchCenter_I2 s⁻¹ t⁻¹+y) := by
  unfold branchF_I2 candidatePoly_I branchCenter_I2
  field_simp [hs,ht] <;> ring

def candidatePoly_Z (r n x : ℝ) : ℝ := (-1) * (r^1 * n^2 * x^0) + (-1) * (r^1 * n^1 * x^1) + (1) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^2 * x^0) + (2) * (r^0 * n^1 * x^1) + (-1) * (r^0 * n^1 * x^0) + (1) * (r^0 * n^0 * x^2)

def branchCenter_Z0 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_Z0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_Z0 s t y = s^1*t^1*candidatePoly_Z s⁻¹ t⁻¹ (branchCenter_Z0 s⁻¹ t⁻¹+y) := by
  unfold branchF_Z0 candidatePoly_Z branchCenter_Z0
  field_simp [hs,ht] <;> ring

def branchCenter_Z1 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1)
theorem branch_normalization_Z1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_Z1 s t y = s^1*t^1*candidatePoly_Z s⁻¹ t⁻¹ (branchCenter_Z1 s⁻¹ t⁻¹+y) := by
  unfold branchF_Z1 candidatePoly_Z branchCenter_Z1
  field_simp [hs,ht] <;> ring

def candidatePoly_U (r n x : ℝ) : ℝ := (-1) * (r^1 * n^2 * x^1) + (-1) * (r^1 * n^2 * x^0) + (-1) * (r^1 * n^1 * x^2) + (1) * (r^1 * n^1 * x^0) + (1) * (r^0 * n^2 * x^1) + (2) * (r^0 * n^1 * x^2) + (-1) * (r^0 * n^1 * x^1) + (1) * (r^0 * n^0 * x^3) + (1) * (r^0 * n^0 * x^1)

def branchCenter_U0 (r n : ℝ) : ℝ := (-1) * (r^0 * n^0)
theorem branch_normalization_U0 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_U0 s t y = s^1*t^2*candidatePoly_U s⁻¹ t⁻¹ (branchCenter_U0 s⁻¹ t⁻¹+y) := by
  unfold branchF_U0 candidatePoly_U branchCenter_U0
  field_simp [hs,ht] <;> ring

def branchCenter_U1 (r n : ℝ) : ℝ := (-1) * (r^0 * n^1)
theorem branch_normalization_U1 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_U1 s t y = s^1*t^2*candidatePoly_U s⁻¹ t⁻¹ (branchCenter_U1 s⁻¹ t⁻¹+y) := by
  unfold branchF_U1 candidatePoly_U branchCenter_U1
  field_simp [hs,ht] <;> ring

def branchCenter_U2 (r n : ℝ) : ℝ := (1) * (r^1 * n^1) + (-1) * (r^0 * n^1)
theorem branch_normalization_U2 {s t y : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    branchF_U2 s t y = s^2*t^2*candidatePoly_U s⁻¹ t⁻¹ (branchCenter_U2 s⁻¹ t⁻¹+y) := by
  unfold branchF_U2 candidatePoly_U branchCenter_U2
  field_simp [hs,ht] <;> ring

end
end UnifiedSpectralRigidityLean.V05
