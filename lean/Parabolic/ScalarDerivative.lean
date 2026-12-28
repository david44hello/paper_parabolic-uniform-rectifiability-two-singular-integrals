-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

theorem scalar_hasDerivAt (s : ℝ) (x : Space d) (t : ℝ) (hz : (x,t) ≠ (0 : Point d)) :
    HasDerivAt (fun u : ℝ => u * gauge (x,u) ^ (-s)) (scalar s (x,t)) t := by
  have hP_nonneg (u : ℝ) : 0 ≤ ‖x‖ ^ 4 + 16 * u ^ 2 := by positivity
  have hP_pos : 0 < ‖x‖ ^ 4 + 16 * t ^ 2 := by
    by_cases hx : x = 0
    · have ht : t ≠ 0 := fun ht => hz (Prod.ext hx ht)
      positivity
    · positivity
  have hgauge_rpow (u : ℝ) : gauge (x, u) ^ (-s) = (‖x‖ ^ 4 + 16 * u ^ 2) ^ (-s / 4) := by
    simp only [gauge, Real.sqrt_eq_rpow, ← Real.rpow_mul (hP_nonneg u)]
    congr 1
    ring
  have hgauge4 : gauge (x, t) ^ 4 = ‖x‖ ^ 4 + 16 * t ^ 2 := gauge_fourth _
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    have h1 : ((fun u : ℝ => u) * fun u : ℝ => u) = (fun u : ℝ => u ^ 2) := by
      funext u
      rw [Pi.mul_apply, sq]
    have h2 : (1 : ℝ) * t + t * 1 = 2 * t := by ring
    rw [h1, h2] at h
    exact h
  have hP_deriv : HasDerivAt (fun u : ℝ => ‖x‖ ^ 4 + 16 * u ^ 2) (32 * t) t := by
    have h := (hsq.const_mul 16).const_add (‖x‖ ^ 4)
    have h1 : (16 : ℝ) * (2 * t) = 32 * t := by ring
    rw [h1] at h
    exact h
  have hrpow : HasDerivAt (fun y : ℝ => y ^ (-s / 4))
      ((-s / 4) * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4 - 1)) (‖x‖ ^ 4 + 16 * t ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hP_pos))
  have hP_rpow_deriv : HasDerivAt (fun u : ℝ => (‖x‖ ^ 4 + 16 * u ^ 2) ^ (-s / 4))
      ((-s / 4) * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4 - 1) * (32 * t)) t := by
    have h := hrpow.comp t hP_deriv
    exact h
  have hprod : HasDerivAt (fun u : ℝ => u * (‖x‖ ^ 4 + 16 * u ^ 2) ^ (-s / 4))
      (1 * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4) +
        t * ((-s / 4) * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4 - 1) * (32 * t))) t :=
    (hasDerivAt_id' t).mul hP_rpow_deriv
  have hfun : (fun u : ℝ => u * (‖x‖ ^ 4 + 16 * u ^ 2) ^ (-s / 4)) =
      (fun u : ℝ => u * gauge (x, u) ^ (-s)) := by
    funext u
    rw [hgauge_rpow u]
  have hval : 1 * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4) +
      t * ((-s / 4) * (‖x‖ ^ 4 + 16 * t ^ 2) ^ (-s / 4 - 1) * (32 * t)) =
      scalar s (x, t) := by
    rw [Real.rpow_sub hP_pos (-s / 4) 1, Real.rpow_one, ← hgauge_rpow t, ← hgauge4]
    dsimp only [scalar]
    ring
  rw [hfun, hval] at hprod
  exact hprod

end Parabolic
