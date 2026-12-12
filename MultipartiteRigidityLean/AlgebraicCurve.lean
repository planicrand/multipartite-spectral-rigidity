import MultipartiteRigidityLean.AlgebraicSign
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace MultipartiteRigidityLean
open Set Filter Topology Polynomial

abbrev Curve (B : ℝ) := Set.Ioi B → ℝ

noncomputable def curveEval (B : ℝ) : Polynomial ℝ →+* Curve B where
  toFun p t := p.eval t.val
  map_zero' := by ext t; simp
  map_one' := by ext t; simp
  map_add' p q := by ext t; simp
  map_mul' p q := by ext t; simp

noncomputable instance curveAlgebra (B : ℝ) : Algebra (Polynomial ℝ) (Curve B) :=
  (curveEval B).toAlgebra

noncomputable def extendCurve {B : ℝ} (f : Curve B) (t : ℝ) : ℝ :=
  if h : B < t then f ⟨t,h⟩ else 0

theorem extendCurve_eq {B t : ℝ} (f : Curve B) (h : B<t) :
    extendCurve f t = f ⟨t,h⟩ := dif_pos h

theorem curve_eval₂_at {B : ℝ} (p : Polynomial (Polynomial ℝ)) (f : Curve B) (t : Set.Ioi B) :
    (p.eval₂ (algebraMap (Polynomial ℝ) (Curve B)) f) t = evalPlane p t.val (f t) := by
  have h := hom_eval₂ p (algebraMap (Polynomial ℝ) (Curve B)) (Pi.evalRingHom _ t) f
  exact h

theorem integral_curve_of_monic_relation {B : ℝ} (f : Curve B) (p : Polynomial (Polynomial ℝ))
    (hp : p.Monic) (h : ∀ t : Set.Ioi B, evalPlane p t.val (f t) = 0) :
    IsIntegral (Polynomial ℝ) f := by
  refine ⟨p,hp,?_⟩
  ext t
  rw [curve_eval₂_at]
  exact h t

theorem integral_curve_abs {B : ℝ} {f : Curve B} (h : IsIntegral (Polynomial ℝ) f) :
    IsIntegral (Polynomial ℝ) (fun t => |f t| : Curve B) := by
  apply IsIntegral.of_pow (show 0 < (2:ℕ) by decide)
  have he : ((fun t => |f t| : Curve B)^2) = f^2 := by ext t; exact sq_abs (f t)
  rw [he]
  exact h.pow 2

theorem integral_curve_eventually_sign {B : ℝ} {f : Curve B} (hf : Continuous f)
    (h : IsIntegral (Polynomial ℝ) f) :
    (∀ᶠ t in atTop, extendCurve f t = 0) ∨ (∀ᶠ t in atTop, extendCurve f t < 0) ∨
      (∀ᶠ t in atTop, 0 < extendCurve f t) := by
  obtain ⟨p,hp,hh⟩ := h
  have hc : ContinuousOn (extendCurve f) (Ioi B) := by
    apply continuousOn_iff_continuous_restrict.2
    have he : ((Ioi B).restrict (extendCurve f)) = f := by
      funext t
      exact extendCurve_eq f t.property
    rwa [he]
  apply eventual_sign_of_plane_polynomial p hp.ne_zero B (extendCurve f) hc
  filter_upwards [eventually_gt_atTop B] with t ht
  rw [extendCurve_eq f ht]
  rw [← curve_eval₂_at p f (⟨t,ht⟩ : Set.Ioi B)]
  exact congrFun hh ⟨t,ht⟩

end MultipartiteRigidityLean
