-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightAngle
public import Parabolic.HeightDistance
public import Parabolic.FitCentroid
public import Parabolic.HeightTelescope

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {C r R s A δ : ℝ} {x : Point d}

/-- Extrapolate two good fits on the small ball to a one-sided estimate
for their distance functions on any larger ball. -/
theorem height_compare (hkd : k ≤ d) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ (a b : Space d) (U V : Submodule ℝ (Space d)), Module.finrank ℝ V = k →
      ∀ ε : ℝ, 0 ≤ ε →
      heightMoment μ x r a U ≤ ε^2 * r^((k:ℝ)+2+2) →
      heightMoment μ x r b V ≤ ε^2 * r^((k:ℝ)+2+2) →
      ∀ R : ℝ, r ≤ R → ∀ q ∈ ball par x R,
        spatialDistance a U q ≤ spatialDistance b V q + K * ε * R := by
  obtain ⟨D,hD,hang⟩ := height_angle hkd hC
  refine ⟨2*Real.sqrt C+2*D,by positivity,?_⟩
  intro μ hμ x hx r hr hd a b U V hV ε he hU hv R hrR q hq
  let m := spatialMean μ x r
  have hdist : ‖q.1 - m‖ ≤ 2*R := by
    have hm : ‖m-x.1‖ ≤ r := hμ.spatial_mean_le hx hr
    rw [norm_sub_rev] at hm
    exact (spatial_offset_bound hq m).trans (by linarith)
  refine (height_distance_le U V a b m q (mul_nonneg hD.le he)
    (hang μ hμ x hx r hr hd a b U V hV ε he hU hv)).trans ?_
  have hu := (height_offset hμ hx hr hd a U he hU).trans
    (mul_le_mul_of_nonneg_left hrR (by positivity))
  have hw := (height_offset hμ hx hr hd b V he hv).trans
    (mul_le_mul_of_nonneg_left hrR (by positivity))
  refine (add_le_add (add_le_add (add_le_add le_rfl hw)
    (mul_le_mul_of_nonneg_left hdist (by positivity))) hu).trans_eq ?_
  ring

/-- At the last scale, integrate the distance comparison. -/
theorem heightMoment_comparison (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (a b : Space d) (U V : Submodule ℝ (Space d)) (E : ℝ)
    (h : ∀ q ∈ ball par x r, spatialDistance a U q ≤ spatialDistance b V q + E) :
    heightMoment μ x r a U ≤ 2 * (heightMoment μ x r b V + μ.real (ball par x r) * E^2) := by
  have hi := heightMoment_integrable hμ x hr b V
  have hconst : IntegrableOn (fun _ => E^2) (ball par x r) μ :=
    integrableOn_const (hμ.measure_ball_lt_top x r).ne
  have hm : MeasurableSet (ball par x r) := measurableSet_annulus measurableSet_Iio _
  have hi' : IntegrableOn (fun q => spatialDistance b V q ^ 2 + E^2) (ball par x r) μ :=
    hi.add hconst
  unfold heightMoment
  rw [← smul_eq_mul (μ.real (ball par x r)),← setIntegral_const,← integral_add hi hconst,
    ← integral_const_mul]
  refine integral_mono_ae (heightMoment_integrable hμ x hr a U) (hi'.const_mul _) ?_
  filter_upwards [ae_restrict_mem hm] with q hq
  have hp : 0 ≤ spatialDistance a U q := Metric.infDist_nonneg
  refine (pow_le_pow_left₀ hp (h q hq) 2).trans ?_
  nlinarith only [sq_nonneg (spatialDistance b V q - E)]

end Parabolic
