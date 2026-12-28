-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Exhaustion
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace Parabolic
variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν σ : Measure (Point d)}

private def insideCut (R : ℝ) (f : C_c(Point d,ℝ)) (n : ℕ) (x : Point d) : ℝ :=
  min 1 ((n:ℝ) * max (R - gauge (par 0 x)) 0) * f x

private theorem insideCut_continuous (R : ℝ) (f : C_c(Point d,ℝ)) (n : ℕ) :
    Continuous (insideCut R f n) := by
  have hc : Continuous (fun x : Point d => gauge (par 0 x)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  exact (continuous_const.min (continuous_const.mul
    ((continuous_const.sub hc).max continuous_const))).mul f.continuous

private theorem insideCut_support (R : ℝ) (f : C_c(Point d,ℝ)) (n : ℕ) :
    tsupport (insideCut R f n) ⊆ closedBall par 0 R := by
  refine closure_minimal ?_ (isCompact_closedBall_par 0 R).isClosed
  intro x hx
  change gauge (par 0 x) ≤ R
  exact le_of_not_gt fun h => hx (by simp [insideCut,max_eq_right (sub_nonpos.mpr h.le)])

private theorem insideCut_limit (ν : Measure (Point d)) [IsFiniteMeasureOnCompacts ν]
    (R : ℝ) (f : C_c(Point d,ℝ)) :
    Tendsto (fun n => ∫ x, insideCut R f n x ∂ν) atTop
      (𝓝 (∫ x in ball par 0 R, f x ∂ν)) := by
  have hb : MeasurableSet (ball par (0 : Point d) R) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _
  rw [← integral_indicator hb]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (insideCut_continuous R f n).aestronglyMeasurable) f.integrable.norm ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [insideCut,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  · refine Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq ?_
    by_cases hx : x ∈ ball par 0 R
    · have h : 0 < R - gauge (par 0 x) := sub_pos.mpr hx
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 / (R - gauge (par 0 x))))] with n hn
      rw [insideCut,max_eq_left h.le,min_eq_left ((div_le_iff₀ h).mp hn),
        one_mul,indicator_of_mem hx]
    · have h : R ≤ gauge (par 0 x) := le_of_not_gt hx
      exact Eventually.of_forall fun n => by
        simp [insideCut,max_eq_right (sub_nonpos.mpr h),indicator_of_notMem hx]

/-- Local and global limits agree on every open ball whose closure lies
inside the restriction region, without restrictions on boundary mass. -/
theorem Inputs.WeakOn.restrict_eq {U : Set (Point d)}
    (h : Inputs.WeakOn μ ν univ) (h' : Inputs.WeakOn μ σ U)
    (hν : ν.Regular) (hσ : σ.Regular) {R : ℝ} (hR : closedBall par 0 R ⊆ U) :
    ν.restrict (ball par 0 R) = σ.restrict (ball par 0 R) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have he (n : ℕ) : (∫ x, insideCut R f n x ∂ν) = ∫ x, insideCut R f n x ∂σ := by
    have hc := insideCut_continuous R f n
    have hs : HasCompactSupport (insideCut R f n) :=
      (isCompact_closedBall_par 0 R).of_isClosed_subset
        (isClosed_tsupport _) (insideCut_support R f n)
    exact tendsto_nhds_unique (h _ hc hs (subset_univ _)) (h' _ hc hs ((insideCut_support R f n).trans hR))
  exact tendsto_nhds_unique ((insideCut_limit ν R f).congr' (Eventually.of_forall he))
    (insideCut_limit σ R f)

theorem exhaustion_contains (d : ℕ) (R : ℝ) :
    ∃ n, closedBall par (0 : Point d) R ⊆ exhaustionBall d n := by
  obtain ⟨t,ht⟩ := (isCompact_closedBall_par (0 : Point d) R).isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ⟨n,ht.trans (Metric.closedBall_subset_closedBall (by linarith : t ≤ (n:ℝ)+1))⟩

end Parabolic
