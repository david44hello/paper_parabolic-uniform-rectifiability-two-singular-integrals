-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarSpread

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {s C c r r₀ : ℝ}

theorem spatialDistance_le_add_gauge (a : Space d) (V : Submodule ℝ (Space d))
    (q x : Point d) :
    spatialDistance a V q ≤ spatialDistance a V x + gauge (par q x) := by
  unfold spatialDistance
  refine Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl ?_)
  rw [dist_eq_norm, sub_sub_sub_cancel_right]
  exact spatial_le_gauge (par q x)

/-- The lower ADR bound in a small ball about a single vertex gives the
unnormalized second moment with the full power of the radius. -/
theorem moment_lower_of_vertex (hμ : ADR par s C μ) (hc : 0 < c)
    (hr : 0 < r) (hD : Below par μ r) {p q : Point d} (hq : q ∈ μ.support)
    (hqp : q ∈ ball par p (r / 2)) {a : Space d} {V : Submodule ℝ (Space d)}
    (hfar : c * r ≤ spatialDistance a V q) :
    ENNReal.ofReal ((c / 2) ^ 2 * (min (c / 2) (1 / 2)) ^ s / C * r ^ (s + 2)) ≤
      ∫⁻ x in ball par p r, ENNReal.ofReal (spatialDistance a V x ^ 2) ∂μ := by
  let t := min (c / 2) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have htr : t * r ≤ r / 2 := by
    calc t * r ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
         _ = r / 2 := by ring
  have hsub : ball par q (t * r) ⊆ ball par p r := by
    intro x hx
    exact half_ball_subset hqp ((show gauge (par q x) < t * r from hx).trans_le htr)
  have hmass := (hμ.bounds q hq _ (mul_pos ht hr)
    (hD.mono (htr.trans (half_le_self hr.le)))).1
  calc
    _ = ENNReal.ofReal ((c / 2 * r) ^ 2) * ENNReal.ofReal ((t * r) ^ s / C) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), Real.mul_rpow ht.le hr.le,
        Real.rpow_add hr, Real.rpow_two]
      unfold t
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((c / 2 * r) ^ 2) * μ (ball par q (t * r)) :=
      mul_le_mul_of_nonneg_left hmass zero_le
    _ = ∫⁻ _ in ball par q (t * r), ENNReal.ofReal ((c / 2 * r) ^ 2) ∂μ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in ball par q (t * r), ENNReal.ofReal (spatialDistance a V x ^ 2) ∂μ := by
      refine setLIntegral_mono' (measurable_ball _ _) fun x hx => ?_
      have hx' : gauge (par q x) < c / 2 * r :=
        (show gauge (par q x) < t * r from hx).trans_le
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hx', hfar, spatialDistance_le_add_gauge a V q x]
    _ ≤ _ := lintegral_mono_set hsub

/-- The vertex may depend on both the translate and the direction of the plane. -/
theorem betaSq_lower_of_vertices (hμ : ADR par s C μ) (hc : 0 < c)
    (hr : 0 < r) (hD : Below par μ r) {p : Point d}
    (hvertex : ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k →
      ∃ q ∈ μ.support, q ∈ ball par p (r / 2) ∧ c * r ≤ spatialDistance a V q) :
    ENNReal.ofReal ((c / 2) ^ 2 * (min (c / 2) (1 / 2)) ^ s / C) ≤ betaSq par μ s k p r := by
  refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
  obtain ⟨q, hq, hqp, hfar⟩ := hvertex a V hV
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (moment_lower_of_vertex hμ hc hr hD hq hqp hfar) zero_le)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_left_comm,
    ← Real.rpow_add hr, show -s - 2 + (s + 2) = 0 by ring, Real.rpow_zero, mul_one]

/-- The logarithmic scale measure has infinite mass at the origin. -/
theorem lintegral_inv_radius_eq_top (hr : 0 < r) :
    (∫⁻ t in Ioo (0 : ℝ) r, (ENNReal.ofReal t)⁻¹) = ∞ := by
  have he : (fun t : ℝ => (ENNReal.ofReal t)⁻¹)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) r)] fun t => ENNReal.ofReal (t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ENNReal.ofReal_inv_of_pos ht.1).symm
  rw [lintegral_congr_ae he]
  by_contra hfin
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] fun t => t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr ht.1.le
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo (0 : ℝ) r) :=
    (lintegral_ofReal_ne_top_iff_integrable measurable_inv.aestronglyMeasurable hnn).mp hfin
  have himp := intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hr
  simp only [Real.rpow_neg_one, lt_self_iff_false, iff_false] at himp
  exact himp hint

/-- A uniform lower bound at small scales forces divergence on every support
ball. Neither integral requires measurability of the function being bounded. -/
theorem packing_integral_eq_top_of_lower {δ : Diff d} (hμ : ADR δ s C μ)
    (hr₀ : 0 < r₀) (hD : Below δ μ r₀) {b : ℝ≥0∞} (hb : 0 < b)
    {g : Point d → ℝ → ℝ≥0∞}
    (hg : ∀ q ∈ μ.support, ∀ t : ℝ, 0 < t → t < r₀ → b ≤ g q t)
    {p : Point d} (hp : p ∈ μ.support) {R : ℝ} (hR : 0 < R) :
    (∫⁻ q in ball δ p R, (∫⁻ t in Ioo (0 : ℝ) R, g q t / ENNReal.ofReal t) ∂μ) = ∞ := by
  have hm : 0 < min R r₀ := lt_min hR hr₀
  have hmass : 0 < μ (ball δ p R) := by
    have hC := hμ.positive
    refine lt_of_lt_of_le ?_ (le_trans (hμ.bounds p hp _ hm
      (hD.mono (min_le_right _ _))).1 (measure_mono ?_))
    · exact ENNReal.ofReal_pos.mpr (by positivity)
    · intro x hx
      exact (show gauge (δ p x) < min R r₀ from hx).trans_le (min_le_left _ _)
  apply eq_top_iff.mpr
  calc
    ∞ = ∫⁻ _ in ball δ p R, (∞ : ℝ≥0∞) ∂μ := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hmass.ne']
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with q hq
      calc
        ∞ = b * ∫⁻ t in Ioo (0 : ℝ) (min R r₀), (ENNReal.ofReal t)⁻¹ := by
          rw [lintegral_inv_radius_eq_top hm, ENNReal.mul_top hb.ne']
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) (min R r₀), b * (ENNReal.ofReal t)⁻¹ :=
          lintegral_const_mul_le _ _
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) (min R r₀), g q t / ENNReal.ofReal t := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (hg q hq t ht.1 (ht.2.trans_le (min_le_right _ _))) zero_le
        _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))

/-- Uniformly separated vertices in the inner half balls preclude every
square estimate. The dimension and exponent need no relation. -/
theorem not_square_of_vertices (hμ : ADR par s C μ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (hD : Below par μ r₀)
    (hvertex : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k →
        ∃ q ∈ μ.support, q ∈ ball par p (r / 2) ∧ c * r ≤ spatialDistance a V q)
    (M : ℝ) : ¬ Square par μ s k M := by
  intro hsq
  obtain ⟨p, hp, _⟩ := hμ.diameter
  have hC := hμ.positive
  have hb : 0 < ENNReal.ofReal ((c / 2) ^ 2 * (min (c / 2) (1 / 2)) ^ s / C) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hdiv := packing_integral_eq_top_of_lower hμ hr₀ hD hb (g := betaSq par μ s k)
    (fun q hq t ht ht₀ => betaSq_lower_of_vertices hμ hc ht (hD.mono ht₀.le)
      (hvertex q hq t ht ht₀)) hp hr₀
  exact ENNReal.ofReal_ne_top (top_unique (hdiv ▸ hsq p hp r₀ hr₀))

end Parabolic
