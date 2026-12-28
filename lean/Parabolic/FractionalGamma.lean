-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Fractional

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

private def halfLaplace (a : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Complex.exp (-a * (u : ℂ)) * ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)

/-- The unit-rate normalization is the Gamma integral at one half. -/
private theorem halfLaplace_one : halfLaplace 1 = (Real.sqrt Real.pi : ℂ) := by
  have hh : 0 < ((1 : ℂ) / 2).re := by norm_num
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hh zero_lt_one
  simp only [Complex.ofReal_one, div_one, Complex.one_cpow, one_mul] at h
  have hΓ : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  refine Eq.trans ?_ (h.trans hΓ)
  unfold halfLaplace
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [Complex.ofReal_cpow (show 0 ≤ u from le_of_lt hu), Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    show -(1 : ℂ) / 2 = 1 / 2 - 1 by ring]
  simp [mul_comm]

/-- Substituting u = x² cancels the singular half-power on the open half-line. -/
private theorem halfLaplace_gaussian {a : ℂ} (ha : 0 < a.re) :
    halfLaplace a = ((Real.pi : ℂ) / a) ^ ((1 : ℂ) / 2) := by
  unfold halfLaplace
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two]
  calc
    _ = ∫ x in Ioi (0 : ℝ), (2 : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : 0 < x := hx
      have hpow : (x ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) = x⁻¹ := by
        rw [← Real.rpow_mul hx'.le, show (2 : ℝ) * (-1 / 2) = -1 by norm_num,
          Real.rpow_neg_one]
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'.ne'
      rw [hpow, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
        Complex.ofReal_inv]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_gaussian_complex_Ioi ha, mul_div_cancel₀ _ two_ne_zero]

/-- Evaluation of the half-order Laplace integral in the open right half-plane. -/
theorem fractional_gamma {a : ℂ} (ha : 0 < a.re) :
    2 * a * (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-a * (u : ℂ)) *
      ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) =
      2 * (Real.sqrt Real.pi : ℂ) * a ^ ((1 : ℂ) / 2) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have harg : a.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl ha.le)).ne
  have hπ : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
    simpa only [div_one, halfLaplace_one] using
      (halfLaplace_gaussian (a := 1) (by norm_num)).symm
  have hpow : a * (a ^ ((1 : ℂ) / 2))⁻¹ = a ^ ((1 : ℂ) / 2) := by
    have h := Complex.cpow_sub (1 : ℂ) (1 / 2) ha0
    rw [Complex.cpow_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, div_eq_mul_inv a] at h
    exact h.symm
  change 2 * a * halfLaplace a = _
  rw [halfLaplace_gaussian ha, div_eq_mul_inv (Real.pi : ℂ) a,
    Complex.ofReal_mul_cpow Real.pi_pos.le, Complex.inv_cpow a _ harg, hπ]
  calc
    _ = 2 * (Real.sqrt Real.pi : ℂ) * (a * (a ^ ((1 : ℂ) / 2))⁻¹) := by ring
    _ = _ := by rw [hpow]

end Parabolic
