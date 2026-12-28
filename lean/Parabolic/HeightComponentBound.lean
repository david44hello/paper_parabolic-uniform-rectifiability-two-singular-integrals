-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightOrthogonal
public import Parabolic.FitCentroid

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

/-- A unit component is dominated by the normalized distance to the plane. -/
theorem heightComponent_le_distance {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Space d) (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1) (p : Point d) :
    |heightComponent δ a V v p| ≤ spatialDistance a V p / δ := by
  rw [heightComponent, abs_div, abs_of_pos hδ, spatialDistance_eq_norm_starProjection]
  apply div_le_div_of_nonneg_right _ hδ.le
  simpa only [hv, one_mul] using abs_real_inner_le_norm v (Vᗮ.starProjection (p.1 - a))

/-- The spatial mean of the unit ball has norm at most one. This gives
a bound for the normalized component everywhere, including outside the ball. -/
theorem heightComponent_pointwise {d : ℕ} {μ : Measure (Point d)} {s C δ : ℝ}
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) (hδ : 0 < δ)
    (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1) (p : Point d) :
    |heightComponent δ (spatialMean μ 0 1) V v p| ≤ (1 + gauge p) / δ := by
  have ha : ‖spatialMean μ 0 1‖ ≤ 1 := by
    simpa only [spatialMean, Prod.fst_zero, sub_zero] using hμ.spatial_mean_le hz zero_lt_one
  refine (heightComponent_le_distance hδ _ V hv p).trans ?_
  rw [spatialDistance_eq_norm_starProjection]
  apply div_le_div_of_nonneg_right _ hδ.le
  refine (Vᗮ.norm_starProjection_apply_le _).trans ((norm_sub_le _ _).trans ?_)
  rw [add_comm]
  exact add_le_add ha (spatial_le_gauge p)

/-- The unnormalized height moment controls each normalized scalar component. -/
theorem heightComponent_moment {d : ℕ} {μ : Measure (Point d)} {s C δ R B : ℝ}
    (hμ : ADR par s C μ) (hδ : 0 < δ) (hR : 0 < R) (a : Space d)
    (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1)
    (hm : heightMoment μ 0 R a V ≤ δ^2 * B) :
    (∫⁻ p in ball par 0 R, ENNReal.ofReal ((heightComponent δ a V v p)^2) ∂μ) ≤
      ENNReal.ofReal B := by
  have hi : Integrable (fun p => spatialDistance a V p ^ 2 / δ^2)
      (μ.restrict (ball par 0 R)) :=
    (heightMoment_integrable hμ 0 hR a V).div_const _
  calc
    _ ≤ ∫⁻ p in ball par 0 R, ENNReal.ofReal (spatialDistance a V p ^ 2 / δ^2) ∂μ := by
      refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
      have h := pow_le_pow_left₀ (abs_nonneg _) (heightComponent_le_distance hδ a V hv p) 2
      rwa [sq_abs, div_pow] at h
    _ = ENNReal.ofReal (heightMoment μ 0 R a V / δ^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)),
        integral_div, heightMoment]
    _ ≤ ENNReal.ofReal B := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (sq_pos_of_pos hδ), mul_comm B]
      exact hm

/-- The offset cancels in differences and the projection is contractive. -/
theorem heightComponent_sub_le_spatial {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Space d) (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1)
    (p q : Point d) :
    |heightComponent δ a V v p - heightComponent δ a V v q| ≤ δ⁻¹ * ‖p.1 - q.1‖ := by
  rw [heightComponent, heightComponent, ← sub_div, ← inner_sub_right, ← map_sub,
    show p.1 - a - (q.1 - a) = p.1 - q.1 by abel, abs_div, abs_of_pos hδ,
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hδ).le
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  exact Vᗮ.norm_starProjection_apply_le _

theorem heightComponent_lipschitz {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Space d) (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1)
    (p q : Point d) :
    |heightComponent δ a V v p - heightComponent δ a V v q| ≤ δ⁻¹ * gauge (par p q) :=
  (heightComponent_sub_le_spatial hδ a V hv p q).trans
    (mul_le_mul_of_nonneg_left (spatial_le_gauge (par p q)) (inv_pos.mpr hδ).le)

/-- The ordinary product metric also gives the same Lipschitz constant. -/
theorem heightComponent_lipschitzWith {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Space d) (V : Submodule ℝ (Space d)) {v : Space d} (hv : ‖v‖ = 1) :
    LipschitzWith (Real.toNNReal δ⁻¹) (heightComponent δ a V v) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (inv_pos.mpr hδ).le, dist_eq_norm, Prod.norm_def]
  exact (heightComponent_sub_le_spatial hδ a V hv p q).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr hδ).le)

end Parabolic
