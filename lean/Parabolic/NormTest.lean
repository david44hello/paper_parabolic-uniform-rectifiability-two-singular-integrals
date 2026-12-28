-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Parabolic

theorem indicator_test {X : Type} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hfb : μ B ≠ ∞)
    {F : X → ℝ} {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hlarge : ∀ᵐ x ∂μ, x ∈ A → L ≤ F x)
    (hub : eLpNorm F 2 μ ≤ ENNReal.ofReal M * eLpNorm (B.indicator (fun _ => (1 : ℝ))) 2 μ) :
    L ^ 2 * (μ A).toReal ≤ M ^ 2 * (μ B).toReal := by
  have hcomp : eLpNorm (A.indicator fun _ => L) 2 μ ≤ eLpNorm F 2 μ := by
    apply eLpNorm_mono_ae (aestronglyMeasurable_const.indicator ha)
    filter_upwards [hlarge] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, Real.norm_of_nonneg hl, Real.norm_eq_abs]
      exact (hx h).trans (le_abs_self _)
    · simp [indicator_of_notMem h]
  have hn := hcomp.trans hub
  rw [eLpNorm_indicator_const ha.nullMeasurableSet (by norm_num) (by simp),
      eLpNorm_indicator_const hb.nullMeasurableSet (by norm_num) (by simp),
      Real.eNorm_eq_ofReal hl, eNorm_one, one_mul, ENNReal.toReal_ofNat] at hn
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfb)) hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal hm,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
  have hsq := pow_le_pow_left₀ (by positivity) hreal 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
end Parabolic
