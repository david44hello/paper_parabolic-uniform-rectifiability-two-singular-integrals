-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DominantDetection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s G ε δ r h : ℝ}

/-- The enlarged fitting ball contains the cube. The upper growth bound
there lets us express the detection threshold in units of cube mass. -/
theorem detection_scale (hG : 0 < G) (_he : 0 < ε) (hr : 0 < r) (hh : 1 ≤ h)
    (hu : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (G * t^s))
    {x : Point d} {S : Set (Point d)} (hsub : S ⊆ ball par x (h*r))
    {t : ℝ≥0∞} (hle : ENNReal.ofReal ((ε*δ)^2 * (h*r)^s) ≤ 4*t) :
    ENNReal.ofReal ((ε / (2*Real.sqrt G) * δ)^2) * μ S ≤ t := by
  have hh' := zero_lt_one.trans_le hh
  have hm := (measure_mono hsub).trans (hu x (h*r) (mul_pos hh' hr))
  refine (mul_le_mul_of_nonneg_left hm zero_le).trans ?_
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  refine le_trans (le_of_eq ?_) hle
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [mul_pow,div_pow,mul_pow (2:ℝ),Real.sq_sqrt hG.le]
  field_simp
  ring

end Parabolic
