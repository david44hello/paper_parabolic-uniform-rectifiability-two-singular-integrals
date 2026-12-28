-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Fractional

@[expose] public section
open Set
open scoped ContDiff
noncomputable section
namespace Parabolic
variable {k : ℕ}

/-- The real part of the principal square root gives a real formula
valid also on the time axis and at the origin. -/
theorem heatSymbol_real (ξ : Space k) (τ : ℝ) :
    heatSymbol ξ τ = 4 * Real.sqrt Real.pi * (4 * Real.pi)^((k : ℝ) / 2) *
      Real.sqrt ((Real.sqrt (‖ξ‖ ^ 4 + τ ^ 2) + ‖ξ‖ ^ 2) / 2) := by
  have hre : (frequencyParam ξ τ).re = ‖ξ‖ ^ 2 := by
    simp only [frequencyParam, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  have him : (frequencyParam ξ τ).im = τ := by
    simp only [frequencyParam, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
  rw [heatSymbol, one_div, Complex.cpow_inv_two_re, Complex.norm_eq_sqrt_sq_add_sq,
    hre, him, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]

private theorem symbol_radicand_pos {ξ : Space k} {τ : ℝ}
    (h : (ξ, τ) ≠ (0 : Point k)) : 0 < ‖ξ‖ ^ 4 + τ ^ 2 := by
  by_cases hx : ξ = 0
  · have ht : τ ≠ 0 := fun ht => h (Prod.ext hx ht)
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero ht)
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) _) (sq_nonneg _)

theorem heatSymbol_pos {ξ : Space k} {τ : ℝ} (h : (ξ, τ) ≠ (0 : Point k)) :
    0 < heatSymbol ξ τ := by
  rw [heatSymbol_real]
  have hp := Real.sqrt_pos.mpr (symbol_radicand_pos h)
  positivity

theorem heatSymbol_smooth (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : Point k => heatSymbol p.1 p.2) ({0}ᶜ : Set (Point k)) := by
  have hx : ContDiff ℝ ∞ (fun p : Point k => ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have hr : ContDiff ℝ ∞ (fun p : Point k => ‖p.1‖ ^ 4 + p.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (hx.pow 2).add (contDiff_snd.pow 2)
  simp_rw [heatSymbol_real]
  intro p hp
  have hi : 0 < ‖p.1‖ ^ 4 + p.2 ^ 2 := symbol_radicand_pos hp
  have ho : 0 < (Real.sqrt (‖p.1‖ ^ 4 + p.2 ^ 2) + ‖p.1‖ ^ 2) / 2 := by positivity
  have hs := ((hr.contDiffAt.sqrt hi.ne').add hx.contDiffAt).div_const (2 : ℝ)
  exact (contDiffAt_const.mul (hs.sqrt ho.ne')).contDiffWithinAt

theorem heatSymbol_inv_smooth (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : Point k => (heatSymbol p.1 p.2)⁻¹) ({0}ᶜ : Set (Point k)) :=
  (heatSymbol_smooth k).inv fun _ hp => (heatSymbol_pos hp).ne'

theorem heatSymbol_time_axis (k : ℕ) (τ : ℝ) :
    heatSymbol (0 : Space k) τ =
      2 * Real.sqrt (2 * Real.pi) * (4 * Real.pi)^((k : ℝ) / 2) * Real.sqrt |τ| := by
  rw [heatSymbol_real, norm_zero, zero_pow (by decide : 4 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_div (abs_nonneg τ), Real.sqrt_mul zero_le_two, ← mul_div_assoc,
    div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)]
  linear_combination -2 * Real.sqrt Real.pi * (4 * Real.pi)^((k : ℝ) / 2) *
    Real.sqrt |τ| * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem heatSymbol_dim_zero (ξ : Space 0) (τ : ℝ) :
    heatSymbol ξ τ = 2 * Real.sqrt (2 * Real.pi) * Real.sqrt |τ| := by
  have hξ : ξ = 0 := by ext i; exact Fin.elim0 i
  simp [hξ, heatSymbol_time_axis]

end Parabolic
