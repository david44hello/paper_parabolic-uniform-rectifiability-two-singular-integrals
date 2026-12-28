-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Subgroup
public import Parabolic.EmbedBeta
public import Parabolic.Inputs.Published

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ ν : Measure (Point d)} {s C c : ℝ}

theorem par_subgroup_distance (p q : Point d) :
    gauge (par (subgroup d p) (subgroup d q)) = gauge (par p q) :=
  (par_linearChart (firstBlock d)).distance p q

theorem subgroup_ball_par (p : Point d) (r : ℝ) :
    subgroup d ⁻¹' ball par (subgroup d p) r = ball par p r :=
  (par_linearChart (firstBlock d)).local_ball p r

theorem below_par_lifted (μ : Measure (Point d)) (r : ℝ) :
    Below par (lifted μ) r ↔ Below par μ r :=
  (par_linearChart (firstBlock d)).below_map_linearChart_iff μ r

theorem zero_mem_support_lifted (μ : Measure (Point d)) :
    0 ∈ (lifted μ).support ↔ 0 ∈ μ.support := by
  have hz : subgroup d 0 = 0 := by simp [subgroup, linearChart]
  rw [support_lifted, ← hz]
  exact (subgroup_isometry d).injective.mem_set_image

/-- The first-block lift preserves ADR for ambient parabolic subtraction. -/
theorem ADR.lifted_par (hμ : ADR par s C μ) : ADR par s C (Parabolic.lifted μ) := by
  refine ⟨hμ.lifted.regular, (below_par_lifted μ 0).mpr hμ.diameter, hμ.positive, ?_⟩
  intro y hy r hr hd
  rw [support_lifted] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [Parabolic.lifted, (subgroup_isometry d).isClosedEmbedding.measurableEmbedding.map_apply,
    subgroup_ball_par]
  exact hμ.bounds p hp r hr ((below_par_lifted μ r).mp hd)

/-- Pulling a test back along the closed embedding preserves compact support. -/
theorem Inputs.WeakOn.lifted {ρ : ℕ → Measure (Point d)} (hw : Inputs.WeakOn ρ ν univ) :
    Inputs.WeakOn (fun j => Parabolic.lifted (ρ j)) (Parabolic.lifted ν) univ := by
  intro f hf hc _
  have he := (subgroup_isometry d).isClosedEmbedding
  simp_rw [Parabolic.lifted, he.measurableEmbedding.integral_map]
  exact hw (f ∘ subgroup d) (hf.comp he.continuous) (hc.comp_isClosedEmbedding he)
    (subset_univ _)

/-- An isometry with image in the first block factors through its adjoint
retraction, which preserves the norm on precisely that image. -/
theorem exists_firstBlock_factor (U : Space k →ₗᵢ[ℝ] Space (d+d))
    (hU : ∀ v, U v ∈ Set.range (firstBlock d)) :
    ∃ L : Space k →ₗᵢ[ℝ] Space d, ∀ v, firstBlock d (L v) = U v := by
  let P := (LinearMap.adjoint (firstBlock d).toLinearMap).comp U.toLinearMap
  have he (v : Space k) : firstBlock d (P v) = U v := by
    change firstBlock d (LinearMap.adjoint (firstBlock d).toLinearMap (U v)) = U v
    obtain ⟨w, hw⟩ := hU v
    rw [← hw, linearIsometry_adjoint_apply]
  have hn (v : Space k) : ‖P v‖ = ‖v‖ := by
    rw [← (firstBlock d).norm_map (P v), he, U.norm_map]
  exact ⟨{ P with norm_map' := hn }, he⟩

/-- Positive plane density puts every chart point in the lifted support.
Taking the time-zero slice places U in the first spatial block. -/
theorem lifted_plane_range {U : Space k →ₗᵢ[ℝ] Space (d+d)} (hc : 0 < c)
    (hν : lifted ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart U)) :
    ∀ v, U v ∈ Set.range (firstBlock d) := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hs (z : Point k) : linearChart U z ∈ (lifted ν).support := by
    rw [hν]
    apply (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hc).ne').support_mono
    rw [support_map_linearChart, Measure.support_eq_univ]
    exact mem_image_of_mem _ (mem_univ z)
  intro v
  have hv := hs (v, 0)
  rw [support_lifted] at hv
  obtain ⟨p, _, hp⟩ := hv
  exact ⟨p.1, congrArg Prod.fst hp⟩

/-- A flat lifted measure descends with exactly the same density and
the same parameter dimension. -/
theorem plane_of_lifted_plane {U : Space k →ₗᵢ[ℝ] Space (d+d)} (hc : 0 < c)
    (hν : lifted ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart U)) :
    ∃ L : Space k →ₗᵢ[ℝ] Space d,
      ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L) := by
  obtain ⟨L, hL⟩ := exists_firstBlock_factor U (lifted_plane_range hc hν)
  have he := (subgroup_isometry d).isClosedEmbedding.measurableEmbedding
  have hcomp : subgroup d ∘ linearChart L = linearChart U := by
    funext z
    simp [subgroup, linearChart, hL]
  refine ⟨L, he.map_injective ?_⟩
  rw [Measure.map_smul _ he.measurable.aemeasurable, Measure.map_map he.measurable
    (isometry_linearChart L).continuous.measurable, hcomp]
  exact hν

end Parabolic
