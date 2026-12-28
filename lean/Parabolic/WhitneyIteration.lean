-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace Parabolic

/-- A measurable enlargement costing at most a factor A in length and doubling
the mass on small sets implies a power estimate, including on null sets. -/
theorem whitney_iteration {A : ℝ} (hA : 1 < A)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (step : ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal A⁻¹ →
      ∃ O : Set ℝ, MeasurableSet O ∧ volume O ≤ ENNReal.ofReal A * volume U ∧
        ν.real U ≤ ν.real O / 2)
    (U : Set ℝ) (hm : MeasurableSet U) (hfin : volume U ≠ ∞) :
    ν.real U ≤ 2 * ν.real univ * (volume.real U) ^ (Real.log 2 / Real.log A) := by
  have hA_pos : 0 < A := by linarith
  have hA_nonneg : 0 ≤ A := hA_pos.le
  have hAinv_pos : 0 < A⁻¹ := inv_pos.mpr hA_pos
  have hAinv_nonneg : 0 ≤ A⁻¹ := hAinv_pos.le
  have hA_mul_inv : A * A⁻¹ = 1 := mul_inv_cancel₀ hA_pos.ne'
  have hpow_le_one : ∀ k : ℕ, A⁻¹ ^ k ≤ 1 :=
    fun k => pow_le_one₀ hAinv_nonneg (inv_lt_one_of_one_lt₀ hA).le
  have hν_le_univ : ∀ S : Set ℝ, ν.real S ≤ ν.real univ := fun S =>
    ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ S))
  have hνuniv_nonneg : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  have hind : ∀ n : ℕ, ∀ S : Set ℝ, MeasurableSet S → volume S ≤ ENNReal.ofReal (A⁻¹ ^ n) →
      ν.real S ≤ (2 : ℝ)⁻¹ ^ n * ν.real univ := by
    intro n
    induction n with
    | zero =>
      intro S _ _
      rw [pow_zero, one_mul]
      exact hν_le_univ S
    | succ n ih =>
      intro S hSm hS
      have hle_inv : A⁻¹ ^ (n + 1) ≤ A⁻¹ := by
        calc A⁻¹ ^ (n + 1) = A⁻¹ ^ n * A⁻¹ := pow_succ _ _
          _ ≤ 1 * A⁻¹ := mul_le_mul_of_nonneg_right (hpow_le_one n) hAinv_nonneg
          _ = A⁻¹ := one_mul _
      have hS_small : volume S ≤ ENNReal.ofReal A⁻¹ :=
        hS.trans (ENNReal.ofReal_le_ofReal hle_inv)
      obtain ⟨O, hOm, hOvol, hOν⟩ := step S hSm hS_small
      have hO_bound : volume O ≤ ENNReal.ofReal (A⁻¹ ^ n) := by
        calc volume O ≤ ENNReal.ofReal A * volume S := hOvol
          _ ≤ ENNReal.ofReal A * ENNReal.ofReal (A⁻¹ ^ (n + 1)) := by gcongr
          _ = ENNReal.ofReal (A * A⁻¹ ^ (n + 1)) := (ENNReal.ofReal_mul hA_nonneg).symm
          _ = ENNReal.ofReal (A⁻¹ ^ n) := by
            congr 1
            rw [pow_succ', ← mul_assoc, hA_mul_inv, one_mul]
      have hOν_bound : ν.real O ≤ (2 : ℝ)⁻¹ ^ n * ν.real univ := ih O hOm hO_bound
      calc ν.real S ≤ ν.real O / 2 := hOν
        _ ≤ ((2 : ℝ)⁻¹ ^ n * ν.real univ) / 2 := by linarith
        _ = (2 : ℝ)⁻¹ ^ (n + 1) * ν.real univ := by
          rw [pow_succ, div_eq_mul_inv]
          ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA
  have hθ_pos : 0 < Real.log 2 / Real.log A := div_pos hlog2_pos hlogA_pos
  have hx_nonneg : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  by_cases hx0 : volume.real U = 0
  · have hnull : volume U = 0 := by
      rw [← ENNReal.ofReal_toReal hfin, show (volume U).toReal = 0 from hx0, ENNReal.ofReal_zero]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)).mul_const (ν.real univ)
    have hu := ge_of_tendsto' hlim (fun n => hind n U hm (by rw [hnull]; exact zero_le))
    rw [zero_mul] at hu
    exact hu.trans (by positivity)
  · have hx_pos : 0 < volume.real U := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
    by_cases hx1 : 1 ≤ volume.real U
    · have hpow_ge : 1 ≤ (volume.real U) ^ (Real.log 2 / Real.log A) := by
        rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonneg (Real.log_nonneg hx1) hθ_pos.le)
      calc ν.real U ≤ ν.real univ := hν_le_univ U
        _ ≤ 2 * ν.real univ := by linarith
        _ = 2 * ν.real univ * 1 := (mul_one _).symm
        _ ≤ 2 * ν.real univ * (volume.real U) ^ (Real.log 2 / Real.log A) :=
            mul_le_mul_of_nonneg_left hpow_ge (by linarith)
    · push Not at hx1
      have hlogx_neg : Real.log (volume.real U) < 0 := Real.log_neg hx_pos hx1
      have ht_pos : 0 < -Real.log (volume.real U) / Real.log A :=
        div_pos (by linarith) hlogA_pos
      set n : ℕ := Nat.floor (-Real.log (volume.real U) / Real.log A)
      have hfl_le : (n : ℝ) ≤ -Real.log (volume.real U) / Real.log A :=
        Nat.floor_le ht_pos.le
      have hfl_lt : -Real.log (volume.real U) / Real.log A < (n : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1 : volume.real U ≤ A⁻¹ ^ n := by
        have hdiv : -Real.log (volume.real U) / Real.log A * Real.log A =
            -Real.log (volume.real U) :=
          div_mul_cancel₀ (-Real.log (volume.real U)) hlogA_pos.ne'
        have hle : (n : ℝ) * Real.log A ≤ -Real.log (volume.real U) := by
          calc (n : ℝ) * Real.log A
              ≤ (-Real.log (volume.real U) / Real.log A) * Real.log A :=
                mul_le_mul_of_nonneg_right hfl_le hlogA_pos.le
            _ = -Real.log (volume.real U) := hdiv
        have hlog : Real.log (volume.real U) ≤ (n : ℝ) * Real.log A⁻¹ := by
          rw [Real.log_inv]
          linarith
        calc volume.real U = Real.exp (Real.log (volume.real U)) := (Real.exp_log hx_pos).symm
          _ ≤ Real.exp ((n : ℝ) * Real.log A⁻¹) := Real.exp_le_exp.mpr hlog
          _ = (Real.exp (Real.log A⁻¹)) ^ n := Real.exp_natCast_mul _ _
          _ = A⁻¹ ^ n := by rw [Real.exp_log hAinv_pos]
      have hU_le : volume U ≤ ENNReal.ofReal (A⁻¹ ^ n) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal h1
      have h3 : ν.real U ≤ (2 : ℝ)⁻¹ ^ n * ν.real univ := hind n U hm hU_le
      have hexp_le : (n : ℝ) * Real.log (2 : ℝ)⁻¹ ≤
          Real.log 2 + Real.log (volume.real U) * (Real.log 2 / Real.log A) := by
        have hkey : (-Real.log (volume.real U) / Real.log A) * Real.log 2 ≤
            ((n : ℝ) + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hfl_lt.le hlog2_pos.le
        have heq : (-Real.log (volume.real U) / Real.log A) * Real.log 2 =
            -(Real.log (volume.real U) * (Real.log 2 / Real.log A)) := by ring
        rw [Real.log_inv]
        linarith
      have h2 : (2 : ℝ)⁻¹ ^ n ≤ 2 * (volume.real U) ^ (Real.log 2 / Real.log A) := by
        calc (2 : ℝ)⁻¹ ^ n
            = (Real.exp (Real.log (2 : ℝ)⁻¹)) ^ n := by
              rw [Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
          _ = Real.exp ((n : ℝ) * Real.log (2 : ℝ)⁻¹) := (Real.exp_natCast_mul _ _).symm
          _ ≤ Real.exp (Real.log 2 + Real.log (volume.real U) * (Real.log 2 / Real.log A)) :=
              Real.exp_le_exp.mpr hexp_le
          _ = Real.exp (Real.log 2) *
              Real.exp (Real.log (volume.real U) * (Real.log 2 / Real.log A)) :=
              Real.exp_add _ _
          _ = 2 * (volume.real U) ^ (Real.log 2 / Real.log A) := by
              rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx_pos]
      calc ν.real U ≤ (2 : ℝ)⁻¹ ^ n * ν.real univ := h3
        _ ≤ (2 * (volume.real U) ^ (Real.log 2 / Real.log A)) * ν.real univ :=
            mul_le_mul_of_nonneg_right h2 hνuniv_nonneg
        _ = 2 * ν.real univ * (volume.real U) ^ (Real.log 2 / Real.log A) := by ring
end Parabolic
