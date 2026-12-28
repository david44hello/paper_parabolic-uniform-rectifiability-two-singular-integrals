-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeConvolution
public import Parabolic.Testing

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Parabolic
variable {d n k : ℕ} {r s : ℝ}

/-- The cancellation of these two profiles holds on every vertical fiber. -/
structure FiberProfile (H : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  outside : ∀ z, 2 ≤ gauge z → H z = 0
  cancel : ∀ x : Space d, (∫ t : ℝ, H (x,t)) = 0

def dilated (s r : ℝ) (H : Point d → ℝ) (z : Point d) : ℝ :=
  r^(-s) * H (scale r⁻¹ z)

def scalarUnit (s : ℝ) : Point d → ℝ := scalarLower s (1/2) - scalarLower s 1

theorem primitive_profile (s : ℝ) : FiberProfile (scalarPrimitive s : Point d → ℝ) := by
  refine ⟨contDiff_scalarPrimitive s,?_,?_⟩
  · intro z hz
    rw [scalarPrimitive, χ_eq_one (by linarith : 2 ≤ 2*gauge z), χ_eq_one hz, sub_self, mul_zero]
  · intro x
    have he := integral_neg_eq_self (fun t : ℝ => scalarPrimitive s (x,t)) volume
    simp_rw [scalarPrimitive_time_odd, integral_neg] at he
    linarith

theorem scalar_profile (s : ℝ) : FiberProfile (scalarUnit s : Point d → ℝ) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hc : ContDiff ℝ ∞ (scalarUnit s : Point d → ℝ) :=
    (contDiff_scalarLower s hh).sub (contDiff_scalarLower s zero_lt_one)
  refine ⟨hc,?_,time_derivative_zero hc.continuous
    (scalar_difference_compact s hh zero_lt_one)
    (hasCompactSupport_scalarPrimitive s) (scalarPrimitive_hasDerivAt s)⟩
  intro z hz
  rw [scalarUnit, Pi.sub_apply, scalarLower_eq_scalar s hh (by linarith),
    scalarLower_eq_scalar s zero_lt_one (by linarith), sub_self]

variable {H : Point d → ℝ}
theorem FiberProfile.continuous (h : FiberProfile H) (s r : ℝ) :
    Continuous (dilated s r H) := by
  have ht : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
  exact continuous_const.mul (h.smooth.continuous.comp ht)

theorem FiberProfile.vanish (h : FiberProfile H) (s : ℝ) (hr : 0 < r)
    {z : Point d} (hz : 2*r ≤ gauge z) : dilated s r H z = 0 := by
  have ht : 2 ≤ gauge (scale r⁻¹ z) := by
    rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
    linarith
  rw [dilated, h.outside _ ht, mul_zero]

theorem FiberProfile.compact (h : FiberProfile H) (s : ℝ) (hr : 0 < r) :
    HasCompactSupport (dilated s r H) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point d) (max (2*r) (r^2)))
  intro z hz
  have hu : gauge z ≤ 2*r := le_of_not_gt fun hn => hz (h.vanish s hr hn.le)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  apply max_le ((spatial_le_gauge _).trans (hu.trans (le_max_left _ _)))
  have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) hu 2)
  exact (by linarith : |z.2| ≤ r^2).trans (le_max_right _ _)

theorem FiberProfile.plane {H : Point (n+n) → ℝ} (h : FiberProfile H)
    (s : ℝ) (hr : 0 < r) (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n))
    (p : Point (n+n)) : groupConv (verticalVolume a L) (dilated s r H) p = 0 := by
  refine vertical_convolution_zero a L (h.continuous s r) (h.compact s hr) ?_ p
  intro x
  simp only [dilated, scale, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun t => H (r⁻¹ • x,t)) (r⁻¹ ^ 2),
    h.cancel, smul_zero, mul_zero]

theorem dilated_scalarUnit (s : ℝ) (i : ℤ) :
    (dilated s (dyadicRadius i) (scalarUnit s) : Point d → ℝ) =
      scalarCut s (i+1) - scalarCut s i := by
  have he : dyadicRadius (i+1) = dyadicRadius i * (1/2) := by
    rw [dyadicRadius, dyadicRadius, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_neg_one, one_div]
  funext z
  have h := scalarLower_scale s (by norm_num : (0:ℝ) < 1/2) (dyadic_pos i)
    (scale (dyadicRadius i)⁻¹ z)
  rw [scale_scale_inv (dyadic_pos i)] at h
  rw [dilated, scalarUnit, Pi.sub_apply, mul_sub, Pi.sub_apply, scalarCut, scalarCut, he, h,
    scalarLower_rescale s (dyadic_pos i) z]

theorem dilated_primitive_deriv (s : ℝ) (r : ℝ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => dilated s r (scalarPrimitive s) (x,u))
      (dilated s r (scalarUnit s) (x,t) / r^2) t := by
  have h := ((scalarPrimitive_hasDerivAt s (r⁻¹ • x) (r⁻¹ ^ 2 * t)).comp t
    ((hasDerivAt_id' t).const_mul (r⁻¹ ^ 2))).const_mul (r^(-s))
  simpa only [Function.comp_def, dilated, scalarUnit, Pi.sub_apply, scale, div_eq_mul_inv,
    inv_pow, mul_one, mul_assoc] using h

/-- The central derivative acts on the entire annular primitive,
including the cutoff. Both sides are convolutions against the same measure. -/
theorem scalar_conv_deriv {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ]
    (s : ℝ) (hr : 0 < r) (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun u => groupConv μ (dilated s r (scalarPrimitive s)) (x,u))
      (groupConv μ (dilated s r (scalarUnit s)) (x,t) / r^2) t := by
  have hp := primitive_profile (d := n+n) s
  have hq := scalar_profile (d := n+n) s
  have h := derivative_groupConv (μ := μ) (G := fun z => dilated s r (scalarUnit s) z / r^2)
    (hp.continuous s r) (hp.compact s hr) ((hq.continuous s r).div_const _)
    ((hq.compact s hr).comp_left (g := fun a : ℝ => a / r^2) (zero_div _))
    (dilated_primitive_deriv s r) x t
  simpa only [groupConv, integral_div] using h

end Parabolic
