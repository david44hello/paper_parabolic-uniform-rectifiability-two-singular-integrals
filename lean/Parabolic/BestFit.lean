-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitMean
public import Parabolic.FitEnergy
public import Parabolic.FitCompact

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {s C r : ℝ}

/-- Least-squares error at a fixed spatial offset has a minimizing
direction, including the zero-dimensional direction. -/
theorem min_fit_direction (hμ : ADR par s C μ) (hk : k ≤ d)
    (x : Point d) (r : ℝ) (a : Space d) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧
      ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = k →
      fitEnergy μ x r a V.starProjection ≤ fitEnergy μ x r a U.starProjection := by
  obtain ⟨U,_,hU⟩ := exists_le_submodule_finrank_eq hk ⊥ (by simp)
  obtain ⟨_,⟨V,hV,rfl⟩,hmin⟩ := (isCompact_starProjections d k).exists_isMinOn
    ⟨U.starProjection,U,hU,rfl⟩ (continuous_fitEnergy hμ x r a).continuousOn
  exact ⟨V,hV,fun W hw => hmin (show ∃ Z : Submodule ℝ (Space d),
    Module.finrank ℝ Z = k ∧ W.starProjection = Z.starProjection from ⟨W,hw,rfl⟩)⟩

theorem fitEnergy_spatialDistance (μ : Measure (Point d)) (x : Point d) (r : ℝ) (a : Space d)
    (V : Submodule ℝ (Space d)) :
    fitEnergy μ x r a V.starProjection = ∫ q in ball par x r, spatialDistance a V q ^ 2 ∂μ := by
  simp only [fitEnergy,spatialDistance,← Submodule.dist_starProjection_eq_infDist,dist_eq_norm]

/-- A least-squares k-plane may be taken through the spatial mean.
Its minimum exactly realizes the two infima in the definition of beta squared. -/
theorem betaSq_attained (hμ : ADR par s C μ) (hk : k ≤ d)
    (x : Point d) (hr : 0 < r) :
    let m := ⨍ y in ball par x r, y.1 ∂μ
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧
      betaSq par μ s k x r = ENNReal.ofReal (r ^ (-s-2)) *
        ∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance m V q ^ 2) ∂μ := by
  intro m
  obtain ⟨V,hV,hmin⟩ := min_fit_direction hμ hk x r m
  refine ⟨V,hV,le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le m (iInf_le_of_le V (iInf_le _ hV))
  refine le_iInf fun a => le_iInf fun U => le_iInf fun hU => ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← fitEnergy_starProjection hμ,← fitEnergy_starProjection hμ]
  apply ENNReal.ofReal_le_ofReal
  refine (hmin U hU).trans ?_
  rw [fitEnergy_spatialDistance,fitEnergy_spatialDistance,hμ.spatialDistance_pythagoras x hr U a]
  exact le_add_of_nonneg_left (mul_nonneg measureReal_nonneg (sq_nonneg _))

end Parabolic
