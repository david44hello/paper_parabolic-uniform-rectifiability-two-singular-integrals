-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Fractional

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic
namespace FractionalParts

variable {a : ℂ} {u v : ℝ}

/-- Kernel on the triangle 0 < v < u, integrated against positive half-line
measure in both variables. -/
def kernel (a : ℂ) (v u : ℝ) : ℂ :=
  (Ioi v).indicator (fun w => a * Complex.exp (-a * (v : ℂ)) *
    ((w ^ (-(3:ℝ)/2) : ℝ) : ℂ)) u

theorem measurable_kernel (a : ℂ) : Measurable (Function.uncurry (kernel a)) := by
  have he : Function.uncurry (kernel a) =
      {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z =>
        a * Complex.exp (-a * (z.1 : ℂ)) * ((z.2 ^ (-(3:ℝ)/2) : ℝ) : ℂ)) := by
    funext z
    simp [Function.uncurry,kernel, Set.indicator]
  rw [he]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)

theorem power_tail (hv : 0 < v) :
    (∫ u : ℝ in Ioi v, u ^ (-(3:ℝ)/2)) = 2 * v ^ (-(1:ℝ)/2) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hv, show -(3:ℝ)/2 + 1 = -1/2 by norm_num]
  ring

theorem integrable_section (a : ℂ) (hv : 0 < v) :
    IntegrableOn (kernel a v) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun u : ℝ => ((u ^ (-(3:ℝ)/2) : ℝ) : ℂ)) (Ioi v) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) hv).ofReal
  unfold kernel
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
  rw [inter_eq_self_of_subset_left (Ioi_subset_Ioi hv.le)]
  exact hi.const_mul _

/-- Integrating first over the finite interval gives the original integrand. -/
theorem integral_head (ha : 0 < a.re) (hu : 0 < u) :
    (∫ v in Ioi (0 : ℝ), kernel a v u) = fractionalIntegrand a u := by
  have hne : a ≠ 0 := by
    intro he
    simp [he] at ha
  have he : (fun v => kernel a v u) = (Iio u).indicator (fun v =>
      a * Complex.exp (-a * (v : ℂ)) * ((u ^ (-(3:ℝ)/2) : ℝ) : ℂ)) := by
    funext v
    simp [kernel, Set.indicator]
  rw [he, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, integral_mul_const, integral_const_mul,
    ← intervalIntegral.integral_of_le hu.le, integral_exp_mul_complex (neg_ne_zero.mpr hne)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, fractionalIntegrand]
  field_simp
  ring

/-- Integrating in the other order leaves the inverse square-root weight. -/
theorem integral_tail (a : ℂ) (hv : 0 < v) :
    (∫ u in Ioi (0 : ℝ), kernel a v u) =
      2 * a * (Complex.exp (-a * (v : ℂ)) * ((v ^ (-(1:ℝ)/2) : ℝ) : ℂ)) := by
  unfold kernel
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
    (Ioi_subset_Ioi hv.le), integral_const_mul, integral_complex_ofReal, power_tail hv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Exact integral of the norm in the unbounded direction. -/
theorem norm_tail (a : ℂ) (hv : 0 < v) :
    (∫ u in Ioi (0 : ℝ), ‖kernel a v u‖) =
      (2 * ‖a‖) * (v ^ (-(1:ℝ)/2) * Real.exp (-a.re * v)) := by
  unfold kernel
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
    (Ioi_subset_Ioi hv.le)]
  calc
    _ = ∫ u in Ioi v, (‖a‖ * Real.exp (-a.re * v)) * u ^ (-(3:ℝ)/2) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro u hu
      have hpos : 0 < u := hv.trans hu
      simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    _ = _ := by rw [integral_const_mul, power_tail hv]; ring

/-- The resulting majorant has exponent -1/2 at zero and exponential
decay at infinity. This justifies Fubini without any hypothesis on the
integrability of the fractional integrand. -/
theorem integrable_kernel (ha : 0 < a.re) :
    Integrable (Function.uncurry (kernel a))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (integrable_prod_iff (measurable_kernel a).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact integrable_section a hv
  · have hi : IntegrableOn
        (fun v : ℝ => v ^ (-(1:ℝ)/2) * Real.exp (-a.re * v)) (Ioi 0) := by
      simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : (-1:ℝ) < -1/2) (show (0:ℝ) < 1 from one_pos) ha
    refine (hi.const_mul (2 * ‖a‖)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (norm_tail a hv).symm

end FractionalParts

/-- Integrate over 0 < v < u in the two orders to remove the cancellation
at the origin and reduce the fractional integral to a Laplace integral. -/
theorem fractional_parts {a : ℂ} (ha : 0 < a.re) :
    (∫ u in Set.Ioi (0:ℝ), fractionalIntegrand a u) =
      2 * a * ∫ u in Set.Ioi (0:ℝ), Complex.exp (-a * (u:ℂ)) * ((u ^ (-(1:ℝ)/2) : ℝ) : ℂ) := by
  calc
    _ = ∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), FractionalParts.kernel a v u := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      exact fun u hu => (FractionalParts.integral_head ha hu).symm
    _ = ∫ v in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), FractionalParts.kernel a v u :=
      (integral_integral_swap (FractionalParts.integrable_kernel ha)).symm
    _ = _ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      exact fun v hv => FractionalParts.integral_tail a hv
end Parabolic
