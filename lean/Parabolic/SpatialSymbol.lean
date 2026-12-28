-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Fractional

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ}

private def phasedGaussian (b φ : ℝ) (ξ x : Space k) : ℂ :=
  Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (inner ℝ ξ x : ℂ)) *
    Complex.exp ((φ : ℂ) * Complex.I)

private theorem phasedGaussian_re (b φ : ℝ) (ξ x : Space k) :
    (phasedGaussian b φ ξ x).re =
      Real.exp (-b * ‖x‖ ^ 2) * Real.cos (inner ℝ x ξ + φ) := by
  have he : -(b : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (inner ℝ ξ x : ℂ) +
      (φ : ℂ) * Complex.I =
      ↑(-b * ‖x‖ ^ 2) + ↑(inner ℝ x ξ + φ) * Complex.I := by
    rw [real_inner_comm ξ x]
    push_cast
    ring
  rw [phasedGaussian, ← Complex.exp_add, he, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem integrable_phasedGaussian {b : ℝ} (hb : 0 < b) (φ : ℝ) (ξ : Space k) :
    Integrable (phasedGaussian b φ ξ) := by
  have hb' : 0 < (b : ℂ).re := hb
  exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' Complex.I ξ).mul_const _

/-- The real part of the Gaussian transform with an arbitrary constant phase. -/
theorem spatial_gaussian_cosine {b : ℝ} (hb : 0 < b) (φ : ℝ) (ξ : Space k) :
    (∫ x : Space k, Real.exp (-b * ‖x‖ ^ 2) * Real.cos (inner ℝ x ξ + φ)) =
      (Real.pi / b) ^ ((k : ℝ) / 2) *
        Real.exp (-(‖ξ‖ ^ 2) / (4 * b)) * Real.cos φ := by
  have hb' : 0 < (b : ℂ).re := hb
  have hp : (↑Real.pi / (b : ℂ)) ^ (Module.finrank ℝ (Space k) / 2 : ℂ) =
      (↑((Real.pi / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    simp [Space]
  have hξ : Complex.I ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (b : ℂ)) =
      Complex.ofReal (-(‖ξ‖ ^ 2) / (4 * b)) := by
    rw [Complex.I_sq]
    push_cast
    ring
  calc
    _ = ∫ x, (phasedGaussian b φ ξ x).re := by simp_rw [phasedGaussian_re]
    _ = (∫ x, phasedGaussian b φ ξ x).re := integral_re (integrable_phasedGaussian hb φ ξ)
    _ = _ := by
      unfold phasedGaussian
      rw [integral_mul_const, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb' Complex.I ξ,
        hp, hξ, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]

theorem integrable_spatial_gaussian_cosine {b : ℝ} (hb : 0 < b) (φ : ℝ) (ξ : Space k) :
    Integrable (fun x : Space k => Real.exp (-b * ‖x‖ ^ 2) * Real.cos (inner ℝ x ξ + φ)) := by
  have h := (integrable_phasedGaussian hb φ ξ).re
  simpa only [RCLike.re_eq_complex_re, phasedGaussian_re] using h

private theorem spatial_gaussian (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x : Space k, Real.exp (-b * ‖x‖ ^ 2)) = (Real.pi / b) ^ ((k : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp [Space]

private theorem integrable_spatial_gaussian (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Space k => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [spatial_gaussian k hb]
  positivity

/-- The real part is unchanged by reversing the temporal phase. -/
theorem fractionalIntegrand_frequencyParam_re (ξ : Space k) (τ t : ℝ) :
    (fractionalIntegrand (frequencyParam ξ τ) t).re =
      (1 - Real.exp (-(‖ξ‖ ^ 2) * t) * Real.cos (t * τ)) * t ^ (-(3 : ℝ) / 2) := by
  simp [fractionalIntegrand, frequencyParam, Complex.mul_re, Complex.mul_im, Complex.exp_re,
    sq, mul_comm τ t]

private theorem spatial_symbol_integrand_eq (ξ : Space k) (τ t : ℝ) (ht : t ≠ 0) :
    (fun x : Space k => (1 - Real.cos (inner ℝ x ξ + t * τ)) * heat ((k : ℝ) + 2) (x, t)) =
      fun x => |t| ^ (-((k : ℝ) + 2 + 1) / 2) *
        (Real.exp (-(1 / (4 * |t|)) * ‖x‖ ^ 2) -
          Real.exp (-(1 / (4 * |t|)) * ‖x‖ ^ 2) * Real.cos (inner ℝ x ξ + t * τ)) := by
  funext x
  simp only [heat, ite_eq_right ht]
  rw [show -(‖x‖ ^ 2) / (4 * |t|) = -(1 / (4 * |t|)) * ‖x‖ ^ 2 by ring]
  ring

/-- Each spatial slice is integrable, including negative time and the zero slice. -/
theorem integrable_spatial_symbol (ξ : Space k) (τ t : ℝ) :
    Integrable (fun x : Space k =>
      (1 - Real.cos (inner ℝ x ξ + t * τ)) * heat ((k : ℝ) + 2) (x, t)) := by
  by_cases ht : t = 0
  · subst t
    simp [heat]
  rw [spatial_symbol_integrand_eq ξ τ t ht]
  have hb : 0 < 1 / (4 * |t|) := by positivity
  exact ((integrable_spatial_gaussian k hb).sub
    (integrable_spatial_gaussian_cosine hb (t * τ) ξ)).const_mul _

private theorem spatial_symbol_factor (k : ℕ) {u : ℝ} (hu : 0 < u) :
    u ^ (-((k : ℝ) + 2 + 1) / 2) * (Real.pi / (1 / (4 * u))) ^ ((k : ℝ) / 2) =
      (4 * Real.pi) ^ ((k : ℝ) / 2) * u ^ (-(3 : ℝ) / 2) := by
  rw [show Real.pi / (1 / (4 * u)) = (4 * Real.pi) * u by
        rw [one_div, div_inv_eq_mul]
        ring,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hu.le, mul_left_comm, ← Real.rpow_add hu,
    show -((k : ℝ) + 2 + 1) / 2 + (k : ℝ) / 2 = -(3 : ℝ) / 2 by ring]

/-- Both signs of time give the same spatial integral at fixed absolute time. -/
theorem spatial_symbol_abs (ξ : Space k) (τ t : ℝ) (ht : t ≠ 0) :
    (∫ x : Space k, (1 - Real.cos (inner ℝ x ξ + t * τ)) * heat ((k : ℝ) + 2) (x, t)) =
      (4 * Real.pi) ^ ((k : ℝ) / 2) * (fractionalIntegrand (frequencyParam ξ τ) |t|).re := by
  have hu := abs_pos.mpr ht
  have hb : 0 < 1 / (4 * |t|) := by positivity
  have hphase : Real.cos (t * τ) = Real.cos (|t| * τ) := by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
    · rw [abs_of_pos h]
  have hexp : -(‖ξ‖ ^ 2) / (4 * (1 / (4 * |t|))) = -(‖ξ‖ ^ 2) * |t| := by
    field_simp
  rw [spatial_symbol_integrand_eq ξ τ t ht, integral_const_mul,
    integral_sub (integrable_spatial_gaussian k hb)
      (integrable_spatial_gaussian_cosine hb (t * τ) ξ),
    spatial_gaussian k hb, spatial_gaussian_cosine hb, hphase, hexp,
    fractionalIntegrand_frequencyParam_re]
  have hc := spatial_symbol_factor k hu
  linear_combination (1 - Real.exp (-(‖ξ‖ ^ 2) * |t|) * Real.cos (|t| * τ)) * hc

theorem spatial_symbol (ξ : Space k) (τ t : ℝ) (ht : 0 < t) :
    (∫ x : Space k, (1 - Real.cos (inner ℝ x ξ + t * τ)) * heat ((k : ℝ) + 2) (x, t)) =
      (4 * Real.pi) ^ ((k : ℝ) / 2) * (fractionalIntegrand (frequencyParam ξ τ) t).re := by
  simpa only [abs_of_pos ht] using spatial_symbol_abs ξ τ t ht.ne'

theorem spatial_symbol_neg (ξ : Space k) (τ t : ℝ) (ht : 0 < t) :
    (∫ x : Space k, (1 - Real.cos (inner ℝ x ξ + (-t) * τ)) * heat ((k : ℝ) + 2) (x, -t)) =
      (4 * Real.pi) ^ ((k : ℝ) / 2) * (fractionalIntegrand (frequencyParam ξ τ) t).re := by
  simpa only [abs_neg, abs_of_pos ht] using spatial_symbol_abs ξ τ (-t) (neg_ne_zero.mpr ht.ne')

end Parabolic
