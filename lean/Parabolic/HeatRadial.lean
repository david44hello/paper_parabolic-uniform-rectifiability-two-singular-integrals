-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {k : ℕ}

namespace HeatRadial

theorem volume_bound (k : ℕ) (r : ℝ) (hr : 0 < r) :
    volume {p : Point k | gauge p < r} ≤
      ENNReal.ofReal (WeightedGrowth.boxMass k * r^((k:ℝ)+2)) := by
  simpa only [ball,par,zero_sub,gauge_neg] using
    WeightedGrowth.volume_ball_le (k := k) rfl hr

/-- On the unit gauge ball, the quadratic bound on the time coordinate
also gives a linear bound for the ordinary product norm. -/
theorem norm_le_gauge (w : Point k) (hw : gauge w ≤ 1) : ‖w‖ ≤ gauge w := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨spatial_le_gauge w,?_⟩
  have hs : gauge w ^ 2 ≤ gauge w := by
    rw [sq]
    exact mul_le_of_le_one_right (gauge_nonneg w) hw
  linarith [four_mul_abs_snd_le_gauge_sq w, abs_nonneg w.2]

end HeatRadial

/-- At infinity the kernel decays one power faster than the homogeneous
dimension k+2. The sphere of gauge one belongs to this part. -/
theorem farHeat_integrable
    (hsize : ∃ B : ℝ, 0 < B ∧ ∀ p : Point k, 0 < gauge p →
      |heat ((k:ℝ)+2) p| ≤ B * (gauge p)^(-(k:ℝ)-3)) :
    Integrable (farHeat (k := k)) volume := by
  obtain ⟨B,hB,hsize⟩ := hsize
  have hm : Measurable (farHeat (k := k)) :=
    Measurable.ite (measurableSet_lt measurable_gauge measurable_const)
      measurable_const (measurable_heat _)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ w : Point k, ‖farHeat w‖ₑ ∂volume) < ∞
  refine (far_integral (by positivity : 0 < (k:ℝ)+2) one_pos
    (WeightedGrowth.boxMass_pos k) hB measurable_gauge (HeatRadial.volume_bound k)
    (f := farHeat) ?_ ?_).trans_lt ENNReal.ofReal_lt_top
  · intro w hw
    exact le_of_not_gt fun h => hw (ite_eq_left h)
  · intro w hw
    rw [farHeat, ite_eq_right (not_lt.mpr hw), mul_one,
      show -((k:ℝ)+2)-1 = -(k:ℝ)-3 by ring]
    exact hsize w (zero_lt_one.trans_le hw)

/-- The quadratic difference weight gains two gauge powers at the origin.
The resulting radial estimate has positive gain one. -/
theorem nearHeat_integrable
    (hsize : ∃ B : ℝ, 0 < B ∧ ∀ p : Point k, 0 < gauge p →
      |heat ((k:ℝ)+2) p| ≤ B * (gauge p)^(-(k:ℝ)-3)) :
    Integrable (fun w : Point k => ‖w‖^2 * |nearHeat w|) volume := by
  obtain ⟨B,hB,hsize⟩ := hsize
  have hm : Measurable (nearHeat (k := k)) :=
    Measurable.ite (measurableSet_lt measurable_gauge measurable_const)
      (measurable_heat _) measurable_const
  have hf : Measurable (fun w : Point k => ‖w‖^2 * |nearHeat w|) :=
    (measurable_id.norm.pow_const 2).mul hm.abs
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change (∫⁻ w : Point k, ‖‖w‖^2 * |nearHeat w|‖ₑ ∂volume) < ∞
  refine (near_integral (by positivity : 0 < (k:ℝ)+2) one_pos
    (WeightedGrowth.boxMass_pos k) hB one_pos measurable_gauge (HeatRadial.volume_bound k)
    (f := fun w => ‖w‖^2 * |nearHeat w|) ?_ ?_).trans_lt ENNReal.ofReal_lt_top
  · intro w hw
    have hlt : gauge w < 1 := by
      by_contra hn
      simp [nearHeat,hn] at hw
    refine ⟨lt_of_not_ge fun hn => ?_,hlt.le⟩
    have hz : ‖w‖ = 0 :=
      le_antisymm ((HeatRadial.norm_le_gauge w hlt.le).trans hn) (norm_nonneg _)
    simp [hz] at hw
  · intro w hw hu
    rw [div_one, Real.rpow_one, abs_mul, abs_of_nonneg (sq_nonneg _), abs_abs]
    by_cases hlt : gauge w < 1
    · rw [nearHeat, ite_eq_left hlt]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w)
        (HeatRadial.norm_le_gauge w hu) 2) (hsize w hw) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      rw [← Real.rpow_two, mul_left_comm _ B, ← Real.rpow_add hw,
        show (2:ℝ) + (-(k:ℝ)-3) = 1 + -((k:ℝ)+2) by ring,
        Real.rpow_add hw, Real.rpow_one, mul_assoc]
    · rw [nearHeat, ite_eq_right hlt, abs_zero, mul_zero]
      positivity

end Parabolic
