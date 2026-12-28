-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.LocalScalar

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {μ : Measure (Point (n+n))} {s C r : ℝ}

theorem continuous_radius (p : Point (n+n)) :
    Continuous (fun q => gauge (groupDiff n p q)) :=
  continuous_gauge.comp (group_right_closed p).continuous

theorem measurable_ball (p : Point (n+n)) (r : ℝ) :
    MeasurableSet (ball (groupDiff n) p r) :=
  measurableSet_lt (continuous_radius p).measurable measurable_const

theorem isCompact_closedBall_group (p : Point (n+n)) (r : ℝ) :
    IsCompact (closedBall (groupDiff n) p r) := by
  have hR : 0 < max r 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine (compact_group_ball p hR).of_isClosed_subset
    (isClosed_le (continuous_radius p) continuous_const) ?_
  intro q hq
  exact (show gauge (groupDiff n p q) ≤ r from hq).trans (le_max_left _ _)

theorem heightMoment_integrable (hμ : ADR (groupDiff n) s C μ)
    (x : Point (n+n)) (hr : 0 < r)
    (a : Space (n+n)) (V : Submodule ℝ (Space (n+n))) :
    Integrable (fun z => spatialDistance a V z ^ 2)
      (μ.restrict (ball (groupDiff n) x r)) := by
  have : μ.Regular := hμ.regular
  have hc : Continuous (spatialDistance a V) :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)
  change IntegrableOn (fun z => spatialDistance a V z ^ 2) (ball (groupDiff n) x r) μ
  exact ((hc.pow 2).continuousOn.integrableOn_compact (compact_group_ball x hr)).mono_set
    (fun z hz => (show gauge (groupDiff n x z) < r from hz).le)

end Parabolic.Odd.Heis
