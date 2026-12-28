-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EmbedBeta

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Each time section of a centered gauge sphere is empty or contained in
a pair of opposite points, so the sphere has zero space-time volume. -/
theorem volume_par_sphere_zero (k : ℕ) (R : ℝ) :
    (volume : Measure (Point k)) {p | gauge (par 0 p) = R} = 0 := by
  let S := {p : Point k | gauge (par 0 p) = R}
  have hm : MeasurableSet S :=
    (isClosed_eq (continuous_gauge.comp (continuous_const.sub continuous_id))
      continuous_const).measurableSet
  have hsec (x : Space k) : volume (Prod.mk x ⁻¹' S) = 0 := by
    have hfourth (t : ℝ) (ht : t ∈ Prod.mk x ⁻¹' S) :
        R ^ 4 = ‖x‖ ^ 4 + 16 * t ^ 2 := by
      change gauge (par 0 (x, t)) = R at ht
      rw [par, zero_sub, gauge_neg] at ht
      rw [← ht, gauge_fourth]
    rcases (Prod.mk x ⁻¹' S).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h, measure_empty]
    refine measure_mono_null ?_ (((Set.finite_singleton (-u)).insert u).measure_zero volume)
    intro t ht
    have he : t ^ 2 = u ^ 2 := by linarith only [hfourth t ht, hfourth u hu]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp_rw [hsec, lintegral_zero]

variable {k d : ℕ}

/-- The isometric spatial chart preserves the gauge and fixes the origin. -/
theorem plane_boundary_zero (L : Space k →ₗᵢ[ℝ] Space d) (c R : ℝ) :
    (ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
      {p | gauge (par 0 p) = R} = 0 := by
  have he : linearChart L 0 = 0 := by simp [linearChart]
  have hpre : linearChart L ⁻¹' {p | gauge (par 0 p) = R} =
      {p | gauge (par 0 p) = R} := by
    ext p
    change gauge (par 0 (linearChart L p)) = R ↔ gauge (par 0 p) = R
    have h := (par_linearChart L).distance 0 p
    rw [he] at h
    rw [h]
  rw [smul_apply, (par_linearChart L).embed.map_apply, hpre, volume_par_sphere_zero, smul_zero]

/-- Compact sets have compact preimages under the plane embedding. -/
theorem plane_measure_regular (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ) :
    (ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L)).Regular := by
  have he := (isometry_linearChart L).isClosedEmbedding
  have : IsFiniteMeasureOnCompacts ((volume : Measure (Point k)).map (linearChart L)) := by
    constructor
    intro K hK
    rw [he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

theorem plane_boundary {ν : Measure (Point d)} {L : Space k →ₗᵢ[ℝ] Space d} {c : ℝ}
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L)) :
    ν.Regular ∧ ∀ R : ℝ, ν {p | gauge (par 0 p) = R} = 0 := by
  subst ν
  exact ⟨plane_measure_regular L c, plane_boundary_zero L c⟩

end Parabolic
