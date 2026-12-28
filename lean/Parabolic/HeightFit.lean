-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightLower
public import Parabolic.BetaControl

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {C r R s : ℝ} {x : Point d}

/-- Spatial center of mass of the ball. -/
def spatialMean (μ : Measure (Point d)) (x : Point d) (r : ℝ) : Space d :=
  ⨍ q in ball par x r, q.1 ∂μ

/-- Squared distance integrated without dividing by a power of the radius. -/
def heightMoment (μ : Measure (Point d)) (x : Point d) (r : ℝ)
    (a : Space d) (V : Submodule ℝ (Space d)) : ℝ :=
  ∫ q in ball par x r, spatialDistance a V q ^ 2 ∂μ

theorem heightMoment_nonneg (a : Space d) (V : Submodule ℝ (Space d)) :
    0 ≤ heightMoment μ x r a V :=
  integral_nonneg fun _ => sq_nonneg _

theorem heightMoment_integrable (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    IntegrableOn (fun q => spatialDistance a V q ^ 2) (ball par x r) μ := by
  have : μ.Regular := hμ.regular
  have hc : Continuous (spatialDistance a V) :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)
  exact ((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (ball_subset_metric_closedBall x hr.le)

theorem heightMoment_mono (hμ : ADR par s C μ) (x : Point d) (hR : 0 < R)
    (hrR : r ≤ R) (a : Space d) (V : Submodule ℝ (Space d)) :
    heightMoment μ x r a V ≤ heightMoment μ x R a V := by
  exact setIntegral_mono_set (heightMoment_integrable hμ x hR a V)
    (Eventually.of_forall fun q => sq_nonneg _)
    (Eventually.of_forall fun q hq => (show gauge (par x q) < r from hq).trans_le hrR)

theorem heightMoment_centered (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    μ.real (ball par x r) * ‖Vᗮ.starProjection (spatialMean μ x r - a)‖ ^ 2 +
      heightMoment μ x r (spatialMean μ x r) V = heightMoment μ x r a V :=
  (hμ.spatialDistance_pythagoras x hr V a).symm

theorem heightMoment_mean_le (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    heightMoment μ x r (spatialMean μ x r) V ≤ heightMoment μ x r a V := by
  rw [← heightMoment_centered hμ x hr a V]
  exact le_add_of_nonneg_left (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- Each minimizing direction through the spatial mean realizes a real
second moment, including in dimension zero. -/
theorem exists_height_fit (hμ : ADR par s C μ) (hk : k ≤ d)
    (x : Point d) (hr : 0 < r) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧
      heightMoment μ x r (spatialMean μ x r) V =
        (betaSq par μ s k x r).toReal * r^(s+2) ∧
      ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = k →
        fitEnergy μ x r (spatialMean μ x r) V.starProjection ≤
          fitEnergy μ x r (spatialMean μ x r) U.starProjection := by
  let a := spatialMean μ x r
  obtain ⟨V,hV,hmin⟩ := min_fit_direction hμ hk x r a
  refine ⟨V,hV,?_,hmin⟩
  obtain ⟨U,hU,he⟩ := betaSq_attained hμ hk x hr
  have hm : fitEnergy μ x r a U.starProjection = fitEnergy μ x r a V.starProjection := by
    refine le_antisymm ?_ (hmin U hU)
    have hv :
      betaSq par μ s k x r ≤ ENNReal.ofReal (r ^ (-s-2)) *
        ∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance a V q ^ 2) ∂μ :=
      iInf_le_of_le a (iInf_le_of_le V (iInf_le _ hV))
    rw [he] at hv
    have hd := (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr (-s-2))).ne'
      ENNReal.ofReal_ne_top).mp hv
    rw [← fitEnergy_starProjection hμ, ← fitEnergy_starProjection hμ] at hd
    exact (ENNReal.ofReal_le_ofReal_iff (by
      rw [fitEnergy_spatialDistance]; exact heightMoment_nonneg _ _)).mp hd
  change heightMoment μ x r a V = _
  rw [he,← fitEnergy_starProjection hμ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  change _ = r^(-s-2) * (ENNReal.ofReal (fitEnergy μ x r a U.starProjection)).toReal * _
  rw [hm,fitEnergy_spatialDistance,ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    mul_right_comm,← Real.rpow_add hr,show -s-2+(s+2) = 0 by ring,Real.rpow_zero,one_mul]
  rfl

end Parabolic
