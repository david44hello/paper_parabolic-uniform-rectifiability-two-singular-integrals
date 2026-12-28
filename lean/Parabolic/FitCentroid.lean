-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitMean
public import Parabolic.FitEnergy

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C r : ℝ} {x : Point d}

/-- Uniform spatial centroid estimate, also when the radius exceeds the diameter. -/
theorem ADR.spatial_mean_le (hμ : ADR par s C μ) (hx : x ∈ μ.support) (hr : 0 < r) :
    ‖(⨍ q in ball par x r, q.1 ∂μ) - x.1‖ ≤ r := by
  have : μ.Regular := hμ.regular
  have ho : IsOpen (ball par x r) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hp : 0 < μ (ball par x r) :=
    (Measure.mem_support_iff_forall _).mp hx _ (ho.mem_nhds (by simpa [ball, par] using hr))
  have hi : IntegrableOn (fun q : Point d => q.1) (ball par x r) μ :=
    (continuous_fst.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (ball_subset_metric_closedBall x hr.le)
  have hq : ∀ᵐ q ∂μ.restrict (ball par x r), q.1 ∈ Metric.closedBall x.1 r := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with q hq
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using spatial_offset_bound hq x.1
  rw [← dist_eq_norm, ← Metric.mem_closedBall]
  exact (convex_closedBall x.1 r).set_average_mem Metric.isClosed_closedBall hp.ne'
    (hμ.measure_ball_lt_top x r).ne hq hi

end Parabolic
