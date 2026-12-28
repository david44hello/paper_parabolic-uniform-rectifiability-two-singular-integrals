-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EmbedBeta
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C r : ℝ} {x : Point d}

/-- The unnormalized square error, written as a continuous function
of a candidate spatial projection. -/
def fitEnergy (μ : Measure (Point d)) (x : Point d) (r : ℝ) (a : Space d)
    (P : Space d →L[ℝ] Space d) : ℝ :=
  ∫ q in ball par x r, ‖(q.1 - a) - P (q.1 - a)‖^2 ∂μ

theorem spatial_offset_bound {q : Point d} (hq : q ∈ ball par x r) (a : Space d) :
    ‖q.1-a‖ ≤ r + ‖x.1-a‖ := by
  have h : ‖x.1-q.1‖ ≤ r :=
    (spatial_le_gauge (par x q)).trans (show gauge (par x q) < r from hq).le
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub q.1 x.1 a).trans
    (add_le_add h le_rfl)

theorem fitEnergy_bound (a : Space d) (P : Space d →L[ℝ] Space d)
    {B : ℝ} (hB : ‖P‖ ≤ B) {q : Point d} (hq : q ∈ ball par x r) :
    ‖(q.1 - a) - P (q.1 - a)‖^2 ≤ ((1+B)*(r+‖x.1-a‖))^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hb := (norm_nonneg P).trans hB
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖q.1-a‖ + B*‖q.1-a‖ := add_le_add le_rfl ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    _ = (1+B)*‖q.1-a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (spatial_offset_bound hq a) (by positivity)

theorem continuous_fitEnergy (hμ : ADR par s C μ) (x : Point d) (r : ℝ) (a : Space d) :
    Continuous (fitEnergy μ x r a) := by
  have hm : MeasurableSet (ball par x r) := measurableSet_annulus measurableSet_Iio _
  have : IsFiniteMeasure (μ.restrict (ball par x r)) :=
    isFiniteMeasure_restrict.mpr (hμ.measure_ball_lt_top x r).ne
  rw [continuous_iff_continuousAt]
  intro P
  let B := ‖P‖+1
  have hn : ∀ᶠ Q in 𝓝 P, ‖Q‖ < B :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by unfold B; linarith))
  unfold fitEnergy
  refine continuousAt_of_dominated (bound := fun _ => ((1+B)*(r+‖x.1-a‖))^2)
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun Q => (show Continuous
      (fun q : Point d => ‖(q.1-a) - Q (q.1-a)‖^2) by fun_prop).aestronglyMeasurable
  · filter_upwards [hn] with Q hQ
    filter_upwards [ae_restrict_mem hm] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact fitEnergy_bound a Q hQ.le hq
  · exact Eventually.of_forall fun q => (show Continuous
      (fun Q : Space d →L[ℝ] Space d => ‖(q.1-a) - Q (q.1-a)‖^2) by fun_prop).continuousAt

theorem fitEnergy_starProjection (hμ : ADR par s C μ) (x : Point d) (r : ℝ)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    ENNReal.ofReal (fitEnergy μ x r a V.starProjection) =
      ∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance a V q ^ 2) ∂μ := by
  have hm : MeasurableSet (ball par x r) := measurableSet_annulus measurableSet_Iio _
  have : IsFiniteMeasure (μ.restrict (ball par x r)) :=
    isFiniteMeasure_restrict.mpr (hμ.measure_ball_lt_top x r).ne
  let P := V.starProjection
  have hi : Integrable (fun q : Point d => ‖(q.1-a)-P (q.1-a)‖^2) (μ.restrict (ball par x r)) := by
    refine (integrable_const (((1+‖P‖)*(r+‖x.1-a‖))^2)).mono'
      (show Continuous (fun q : Point d => ‖(q.1-a)-P (q.1-a)‖^2) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact fitEnergy_bound a P le_rfl hq
  unfold fitEnergy
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [spatialDistance,← Submodule.dist_starProjection_eq_infDist,dist_eq_norm,P]

end Parabolic
