-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing

@[expose] public section
open MeasureTheory Set Filter
open scoped SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ} {r : ℝ} {v : Point k → ℝ} {φ : Point k → ℂ}

namespace SmoothTest

theorem haar (k : ℕ) : (volume : Measure (Point k)).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure (Space k)).prod (volume : Measure ℝ))
  infer_instance

/-- The test at the shifted point controls the original weight by the
triangle inequality. The constant is independent of the scale. -/
theorem translate_bound (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ q y : Point k,
      ‖φ (q + scale r y)‖ ≤ C * (1 + r * gauge y)^(k+4) * heightWeight k q := by
  let F := fun z : Point k => ‖φ z‖ * (1 + gauge z)^(k+4)
  have hF : Continuous F :=
    hφ.norm.mul ((continuous_const.add continuous_gauge).pow _)
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport φ) from hc).bddAbove_image hF.continuousOn
  let C := |b| + 1
  have hC : 0 < C := by unfold C; positivity
  have hu (z : Point k) : F z ≤ C := by
    by_cases hz : φ z = 0
    · simpa [F,hz] using hC.le
    · exact (show F z ≤ b from hb (mem_image_of_mem _ (subset_tsupport φ hz))).trans
        ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨C,hC,?_⟩
  intro r hr q y
  let z := q + scale r y
  have hn := gauge_nonneg q
  have hy := gauge_nonneg y
  have hz := gauge_nonneg z
  have htri : gauge q ≤ gauge z + r * gauge y := by
    have h := gauge_add_le z (-(scale r y))
    rw [show z + -(scale r y) = q by unfold z; abel, gauge_neg, gauge_scale hr] at h
    exact h
  have hle : 1 + gauge q ≤ (1 + gauge z) * (1 + r * gauge y) := by
    linarith only [htri,show 0 ≤ gauge z * (r * gauge y) by positivity]
  rw [heightWeight, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖φ z‖ * ((1 + gauge z) * (1 + r * gauge y))^(k+4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (norm_nonneg _)
    _ = F z * (1 + r * gauge y)^(k+4) := by rw [mul_pow, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu z) (by positivity)

/-- At each fixed scale one can first put the smoothing integral in the
profile variable. The scale Jacobian cancels the profile normalization. -/
theorem change_variables (v : Point k → ℝ) (g : Point k → ℂ) (hr : 0 < r) (p : Point k) :
    smoothHeight v g r p = ∫ y, (v (p - scale r y) : ℂ) * g y := by
  have := haar k
  let F := fun z : Point k => (v (p-z) : ℂ) * g (scale r⁻¹ z)
  have he : (∫ y, (v (p - scale r y) : ℂ) * g y) =
      (↑(r ^ (-(k:ℝ)-2)) : ℂ) * ∫ z, F z := by
    simpa only [F,scale_inv_scale hr,Complex.real_smul] using integral_comp_scale F hr
  rw [he, ← integral_sub_left_eq_self F volume p, ← integral_const_mul]
  unfold smoothHeight
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [F,scaledProfile,par,sub_sub_cancel]
  ring

end SmoothTest

theorem smooth_test_bound (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ (v : Point k → ℝ) (q y : Point k),
      ‖(v q : ℂ) * φ (q + scale r y)‖ ≤
        C * (1 + r * gauge y)^(k+4) * (|v q| * heightWeight k q) := by
  obtain ⟨C,hC,h⟩ := SmoothTest.translate_bound hφ hc
  refine ⟨C,hC,?_⟩
  intro r hr v q y
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm (C * _)]
  exact mul_le_mul_of_nonneg_left (h r hr q y) (abs_nonneg _)

namespace SmoothTest

/-- A Schwartz function has all the polynomial gauge moments needed for
the translated test, at any nonnegative scale. -/
theorem moment (g : 𝓢(Point k, ℂ)) (N : ℕ) (hr : 0 ≤ r) :
    Integrable (fun y => ‖g y‖ * (1 + r * gauge y)^N) volume := by
  have := haar k
  let C := (1+r)*4
  have hC : 0 ≤ C := by unfold C; positivity
  have hi := ((g.integrable_pow_mul volume 0).add (g.integrable_pow_mul volume N)).const_mul
    (C^N * 2^(N-1))
  have hc : Continuous (fun y => ‖g y‖ * (1 + r * gauge y)^N) :=
    g.continuous.norm.mul ((continuous_const.add (continuous_const.mul continuous_gauge)).pow N)
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hy := gauge_nonneg y
  have hw : 1 + r * gauge y ≤ C * (1 + ‖y‖) := by
    calc
      _ ≤ (1+r) * (1+gauge y) := by linarith
      _ ≤ (1+r) * (4 * (1 + ‖y‖)) := mul_le_mul_of_nonneg_left
        (schwartz_gauge_weight_le (by simp : dist y y ≤ 1)) (by positivity)
      _ = _ := by unfold C; ring
  have hpow := pow_le_pow_left₀ (by positivity) hw N
  rw [mul_pow] at hpow
  have he := hpow.trans (mul_le_mul_of_nonneg_left
    (add_pow_le zero_le_one (norm_nonneg y) N) (pow_nonneg hC _))
  simp only [Pi.add_apply, pow_zero, one_mul, Real.norm_of_nonneg (show
    0 ≤ ‖g y‖ * (1 + r * gauge y)^N by positivity)]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (g y))).trans_eq ?_
  rw [one_pow]
  ring

/-- The unshifted product coordinates give a separable integrable majorant. -/
theorem integrable_test (g : 𝓢(Point k, ℂ)) (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hr : 0 < r) :
    Integrable (fun z : Point k × Point k =>
      g z.1 * ((v z.2 : ℂ) * φ (z.2 + scale r z.1))) (volume.prod volume) := by
  obtain ⟨C,_,hb⟩ := smooth_test_bound hφ hc
  have hi := ((moment g (k+4) hr.le).const_mul C).mul_prod hv
  have hs : Continuous (fun z : Point k × Point k => z.2 + scale r z.1) := by
    unfold scale
    fun_prop
  have hm' : Measurable (fun z : Point k × Point k =>
      g z.1 * ((v z.2 : ℂ) * φ (z.2 + scale r z.1))) :=
    (g.continuous.measurable.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp (hm.comp measurable_snd)).mul
        (hφ.comp hs).measurable)
  refine hi.mono' hm'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hb r hr v z.2 z.1) (norm_nonneg (g z.1))).trans_eq ?_
  ring

/-- For each fixed profile variable the shift is a translation of volume. -/
theorem shift_preserving (k : ℕ) (r : ℝ) :
    MeasurePreserving (fun z : Point k × Point k => (z.1, z.2 - scale r z.1))
      (volume.prod volume) (volume.prod volume) := by
  have := haar k
  have hm : Measurable (fun z : Point k × Point k => z.2 - scale r z.1) := by
    unfold scale
    fun_prop
  refine MeasurePreserving.skew_product (g := fun y p : Point k => p - scale r y)
    (MeasurePreserving.id volume) hm (Eventually.of_forall fun y => ?_)
  simp only [sub_eq_add_neg, map_add_right_eq_self]

/-- Fubini in the shifted coordinates, recording integrability of both
outer integrands as well as equality of their integrals. -/
theorem fubini (g : 𝓢(Point k, ℂ)) (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hr : 0 < r) :
    Integrable (fun p => smoothHeight v g r p * φ p) volume ∧
    Integrable (fun y => g y * ∫ q, (v q : ℂ) * φ (q + scale r y)) volume ∧
    (∫ p, smoothHeight v g r p * φ p) =
      ∫ y, g y * ∫ q, (v q : ℂ) * φ (q + scale r y) := by
  have := haar k
  let F := fun y q : Point k => g y * ((v q : ℂ) * φ (q + scale r y))
  let H := fun y p : Point k => F y (p - scale r y)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) :=
    (shift_preserving k r).integrable_comp_of_integrable (integrable_test g hm hv hφ hc hr)
  have hleft : (fun p => smoothHeight v g r p * φ p) = fun p => ∫ y, H y p := by
    funext p
    rw [change_variables v g hr, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [H,F,sub_add_cancel]
    ring
  have hright : (fun y => g y * ∫ q, (v q : ℂ) * φ (q + scale r y)) =
      fun y => ∫ p, H y p := by
    funext y
    rw [← integral_const_mul]
    exact (integral_sub_right_eq_self (F y) (scale r y)).symm
  rw [hleft, hright]
  exact ⟨hi.integral_prod_right, hi.integral_prod_left, (integral_integral_swap hi).symm⟩

end SmoothTest

/-- Fixed-scale testing identity for smoothing a weighted integrable height. -/
theorem smooth_test (g : 𝓢(Point k, ℂ)) (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hr : 0 < r) :
    (∫ p, smoothHeight v g r p * φ p) =
      ∫ y, g y * ∫ q, (v q : ℂ) * φ (q + scale r y) :=
  (SmoothTest.fubini g hm hv hφ hc hr).2.2

end Parabolic
