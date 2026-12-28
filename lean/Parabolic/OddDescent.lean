-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddFit
public import Parabolic.GridAmbient
public import Parabolic.EmbedBeta
public import Parabolic.PlaneZero

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd

variable {d k : ℕ} {μ : Measure (Point d)} {s C r B e c : ℝ}

/-- A plane in the first block has the same quadratic error as its intrinsic plane. -/
theorem lifted_distance_integral (μ : Measure (Point d)) (p : Point d) (r : ℝ)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
    (∫⁻ q in ball (groupDiff d) (subgroup d p) r,
      ENNReal.ofReal (spatialDistance (firstBlock d a)
        (LinearMap.range ((firstBlock d).comp L).toLinearMap) q ^ 2) ∂lifted μ) =
    ∫⁻ q in ball par p r,
      ENNReal.ofReal (spatialDistance a (LinearMap.range L.toLinearMap) q ^ 2) ∂μ := by
  have hrange : LinearMap.range ((firstBlock d).comp L).toLinearMap =
      (LinearMap.range L.toLinearMap).map (firstBlock d).toLinearMap := by
    change LinearMap.range ((firstBlock d).toLinearMap.comp L.toLinearMap) = _
    rw [LinearMap.range_comp]
  rw [subgroup_lintegral, hrange]
  exact lintegral_congr fun q => by rw [subgroup, spatialDistance_linearChart]

/-- The affine volume of a first-block plane is its intrinsic volume pushed forward. -/
theorem verticalVolume_firstBlock (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
    verticalVolume (firstBlock d a) ((firstBlock d).comp L) =
      (verticalVolume a L).map (subgroup d) := by
  unfold verticalVolume
  rw [Measure.map_map (subgroup_isometry d).continuous.measurable
    (affineChart_isometry a L).continuous.measurable]
  congr 1
  funext z
  simp [subgroup, linearChart, affineChart]

/-- Choose an ambient minimizer whose entire plane lies in the subgroup. -/
theorem exists_lifted_minimizer (hμ : ADR par s C μ) (hk : k ≤ d)
    (p : Point d) (hr : 0 < r) :
    ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d),
      Minimizes (groupDiff d) (lifted μ) s (subgroup d p) r
        (firstBlock d a) ((firstBlock d).comp L) := by
  obtain ⟨V, hV, hmin⟩ := betaSq_attained hμ hk p hr
  obtain ⟨L, hL⟩ : ∃ L : Space k →ₗᵢ[ℝ] Space d, LinearMap.range L.toLinearMap = V := by
    rw [← hV]
    exact FlatProduct.spatial_isometry V
  refine ⟨⨍ q in ball par p r, q.1 ∂μ, L, ?_⟩
  rw [Minimizes, betaSq_lifted_eq hk, lifted_distance_integral, hL]
  exact hmin

/-- Restrict the error integral to the smaller ball and extend each intrinsic
test to twice its radius with at most ten times its Lipschitz constant. -/
theorem fits_of_lifted {p : Point d} {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d}
    (h : Fits (groupDiff d) (lifted μ) s (subgroup d p) r 200 B e
      (firstBlock d a) ((firstBlock d).comp L) c)
    (he : 0 ≤ e) (hr : 0 < r) :
    Fits par μ s p r 100 B (10 * e) a L c := by
  obtain ⟨hc, hcB, hdist, htest⟩ := h
  refine ⟨hc, hcB, ?_, ?_⟩
  · rw [lifted_distance_integral] at hdist
    have hsub : ball par p (100 * r) ⊆ ball par p (200 * r) :=
      fun q hq => (show gauge (par p q) < 100 * r from hq).trans (by linarith)
    refine (lintegral_mono_set hsub).trans (hdist.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith) 2)
      (Real.rpow_nonneg hr.le _)
  · intro f hf hs M hM hl
    obtain ⟨F, hF, hsF, hlF, heq⟩ := extend_test (by positivity : 0 < 100 * r) hM hf hs hl
    rw [show 2 * (100 * r) = 200 * r by ring] at hsF
    have hbound := htest F hF hsF (10 * M) (by positivity) hlF
    have hemb := (subgroup_isometry d).isClosedEmbedding.measurableEmbedding
    rw [lifted, hemb.integral_map, verticalVolume_firstBlock, hemb.integral_map] at hbound
    simp only [heq] at hbound
    exact hbound.trans_eq (by ring)

end Parabolic.Odd
