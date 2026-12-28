-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing
public import Parabolic.WeightEnvelope

@[expose] public section
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ}

private theorem spatial_step_norm (h : Space k) {r : ℝ} (hr : 0 < r) :
    ‖scale r⁻¹ (h, 0)‖ = r⁻¹ * ‖h‖ := by
  simp only [scale, mul_zero, Prod.norm_def, norm_zero, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le]
  exact max_eq_left (by positivity)

private theorem spatial_weight_factor (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ (-(k : ℝ) - 2) * (r⁻¹) ^ 2 = r ^ (-((k + 4 : ℕ) : ℝ)) := by
  rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- The spatial second difference supplies two inverse powers of the scale
in addition to the homogeneous dimension k + 2 of the profile. -/
theorem scaledProfile_spatial_second_bound (g : 𝓢(Point k, ℂ)) (h : Space k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℝ in atTop, ∀ p q : Point k,
      ‖scaledProfile g r (par (p + (h, 0)) q) - 2 * scaledProfile g r (par p q) +
        scaledProfile g r (par (p - (h, 0)) q)‖ ≤
        D * (r ^ (-((k + 4 : ℕ) : ℝ)) *
          (1 + gauge (scale r⁻¹ (par p q))) ^ (-((k + 4 : ℕ) : ℝ))) := by
  obtain ⟨A, hA, hg⟩ := schwartz_second_difference g (k + 4)
  refine ⟨A * ‖h‖ ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ‖h‖] with r hr hrh
  intro p q
  let y := scale r⁻¹ (par p q)
  let w := scale r⁻¹ (h, 0)
  have hw : ‖w‖ = r⁻¹ * ‖h‖ := spatial_step_norm h hr
  have hw1 : ‖w‖ ≤ 1 := by rw [hw, inv_mul_le_iff₀ hr, mul_one]; exact hrh
  have hy := gauge_nonneg y
  let W := (1 + gauge y) ^ (-((k + 4 : ℕ) : ℝ))
  have hW : 0 < W := by unfold W; positivity
  have hd : ‖g (y + w) - 2 * g y + g (y - w)‖ ≤ A * ‖w‖ ^ 2 * W := by
    unfold W
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    exact hg y w hw1
  have he : scaledProfile g r (par (p + (h, 0)) q) - 2 * scaledProfile g r (par p q) +
      scaledProfile g r (par (p - (h, 0)) q) =
      (↑(r ^ (-(k : ℝ) - 2)) : ℂ) * (g (y + w) - 2 * g y + g (y - w)) := by
    unfold scaledProfile y w
    rw [scale_translate_add, scale_translate_sub]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r ^ (-(k : ℝ) - 2) * (A * ‖w‖ ^ 2 * W) :=
      mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hr.le _)
    _ = A * ‖h‖ ^ 2 * (r ^ (-((k + 4 : ℕ) : ℝ)) * W) := by
      rw [hw, mul_pow, ← spatial_weight_factor k hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- The spatial second differences of the smoothed height vanish at large
scales. Integrability at each positive scale is used to combine the three
integrals before applying the weighted convergence estimate. -/
theorem smoothHeight_spatial_limit {k : ℕ} {v : Point k → ℝ} (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (g : 𝓢(Point k, ℂ))
    (hi : ∀ r : ℝ, 0 < r → ∀ p : Point k,
      Integrable (fun q => (v q : ℂ) * scaledProfile g r (par p q)) volume)
    (p : Point k) (h : Space k) :
    Tendsto (fun r => smoothHeight v g r (p + (h, 0)) - 2 * smoothHeight v g r p +
      smoothHeight v g r (p - (h, 0))) atTop (𝓝 0) := by
  let P := fun (r : ℝ) (z q : Point k) => scaledProfile g r (par z q)
  let F := fun r q => (v q : ℂ) *
    (P r (p + (h, 0)) q - 2 * P r p q + P r (p - (h, 0)) q)
  obtain ⟨D, hD, hb⟩ := scaledProfile_spatial_second_bound g h
  have hP (r : ℝ) (z : Point k) : Continuous (P r z) := by
    have hc : Continuous (fun q => scale r⁻¹ (par z q)) := by
      unfold scale par
      fun_prop
    exact continuous_const.mul (g.continuous.comp hc)
  have hF (r : ℝ) : AEStronglyMeasurable (F r) volume := by
    have hc : Continuous (fun q =>
        P r (p + (h, 0)) q - 2 * P r p q + P r (p - (h, 0)) q) :=
      ((hP r _).sub (continuous_const.mul (hP r _))).add (hP r _)
    exact ((Complex.continuous_ofReal.measurable.comp hm).mul hc.measurable).aestronglyMeasurable
  have hlim : Tendsto (fun r => ∫ q, F r q) atTop (𝓝 0) := by
    apply weighted_error_limit (v := v) (k + 4) (by omega) hv p D hD F
      (Eventually.of_forall hF)
    filter_upwards [hb] with r hr
    intro q
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc |v q| D]
    exact mul_le_mul_of_nonneg_left (hr p q) (abs_nonneg _)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let G := fun z q => (v q : ℂ) * P r z q
  have he : F r = fun q => G (p + (h, 0)) q - 2 * G p q + G (p - (h, 0)) q := by
    funext q
    unfold F G
    ring
  have hi' (z) : Integrable (G z) volume := hi r hr z
  have hsub : Integrable (fun q => G (p + (h, 0)) q - 2 * G p q) volume :=
    (hi' _).sub ((hi' p).const_mul (2 : ℂ))
  rw [he]
  change (∫ q, G (p + (h, 0)) q - 2 * G p q + G (p - (h, 0)) q) =
    (∫ q, G (p + (h, 0)) q) - 2 * (∫ q, G p q) + (∫ q, G (p - (h, 0)) q)
  rw [integral_add hsub (hi' _), integral_sub (hi' _) ((hi' p).const_mul (2 : ℂ)),
    integral_const_mul]

end Parabolic
