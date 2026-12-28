-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing
public import Parabolic.WeightEnvelope

@[expose] public section
open MeasureTheory Filter
open scoped SchwartzMap Topology
noncomputable section
namespace Parabolic

variable {k : ℕ}

private theorem scaled_time_norm (r t : ℝ) :
    ‖scale r⁻¹ ((0 : Space k), t)‖ = (r⁻¹) ^ 2 * |t| := by
  change ‖(r⁻¹ • (0 : Space k), (r⁻¹) ^ 2 * t)‖ = _
  rw [smul_zero, Prod.norm_def]
  simp only [norm_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  exact max_eq_right (by positivity)

private theorem time_weight_power (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ (-(k : ℝ) - 2) * (r⁻¹) ^ 2 = r ^ (-((k + 4 : ℕ) : ℝ)) := by
  rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- A fixed time increment gains two powers of the dilation radius,
uniformly in both the center and the integration variable. -/
theorem scaledProfile_time_bound (g : 𝓢(Point k, ℂ)) (t : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ in atTop, ∀ p q : Point k,
      ‖scaledProfile g r (par (p + (0, t)) q) - scaledProfile g r (par p q)‖ ≤
        D * (r ^ (-((k + 4 : ℕ) : ℝ)) * heightWeight k (scale r⁻¹ (par p q))) := by
  obtain ⟨A, hA, hdiff⟩ := schwartz_first_difference g (k + 4)
  refine ⟨A * (|t| + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop |t|] with r hr₁ ht
  have hr := zero_lt_one.trans_le hr₁
  let h : Point k := scale r⁻¹ (0, t)
  have hh : ‖h‖ ≤ 1 := by
    rw [show h = scale r⁻¹ (0, t) from rfl, scaled_time_norm, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith only [hr₁, ht]
  intro p q
  let x := scale r⁻¹ (par p q)
  have hx : 0 < 1 + gauge x := add_pos_of_pos_of_nonneg zero_lt_one (gauge_nonneg x)
  have hle : ‖g (x + h) - g x‖ ≤ A * ‖h‖ * heightWeight k x := by
    rw [heightWeight, Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    exact hdiff x h hh
  have hp := Real.rpow_nonneg hr.le (-(k : ℝ) - 2)
  rw [scaledProfile, scaledProfile, scale_translate_add, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hp]
  calc
    _ ≤ r ^ (-(k : ℝ) - 2) * (A * ‖h‖ * heightWeight k x) :=
      mul_le_mul_of_nonneg_left hle hp
    _ = A * |t| * (r ^ (-((k + 4 : ℕ) : ℝ)) * heightWeight k x) := by
      rw [← time_weight_power k hr]
      unfold h
      rw [scaled_time_norm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hA.le)
      (mul_nonneg (Real.rpow_nonneg hr.le _) (heightWeight_pos k x).le)

/-- The time difference tends to zero for every fixed translation. -/
theorem smoothHeight_time_limit {v : Point k → ℝ} (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (g : 𝓢(Point k, ℂ))
    (hi : ∀ r : ℝ, 0 < r → ∀ p : Point k,
      Integrable (fun q => (v q : ℂ) * scaledProfile g r (par p q)) volume)
    (p : Point k) (t : ℝ) :
    Tendsto (fun r => smoothHeight v g r (p + (0, t)) - smoothHeight v g r p) atTop (𝓝 0) := by
  obtain ⟨D, hD, hb⟩ := scaledProfile_time_bound g t
  let F (r : ℝ) (q : Point k) := (v q : ℂ) *
    (scaledProfile g r (par (p + (0, t)) q) - scaledProfile g r (par p q))
  have hc (r : ℝ) (x : Point k) : Continuous (fun q => scaledProfile g r (par x q)) := by
    have hsc : Continuous (fun q => scale r⁻¹ (par x q)) := by unfold scale par; fun_prop
    exact continuous_const.mul (g.continuous.comp hsc)
  have hF : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) volume := by
    refine Eventually.of_forall fun r => ?_
    exact ((Complex.continuous_ofReal.measurable.comp hm).mul
      ((hc r (p + (0, t))).sub (hc r p)).measurable).aestronglyMeasurable
  refine (weighted_error_limit (v := v) (k + 4) (by omega) hv p D hD F hF ?_).congr' ?_
  · filter_upwards [hb] with r hr
    intro q
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr p q) (abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [smoothHeight, smoothHeight, ← integral_sub (hi r hr (p + (0, t))) (hi r hr p)]
    simp only [F, mul_sub]

end Parabolic
