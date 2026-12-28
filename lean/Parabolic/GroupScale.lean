-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupAlpha
public import Parabolic.FlatScale
public import Parabolic.PlaneZero

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

variable {d k : ℕ} {r : ℝ}

/-- On the first block the group shear vanishes, and dilation commutes
with the spatial inclusion. -/
theorem normalizeMeasure_lifted (μ : Measure (Point d)) (s : ℝ) (x : Point d) (r : ℝ) :
    normalizeMeasure (groupDiff d) s (lifted μ) (subgroup d x) r =
      lifted (normalizeMeasure par s μ x r) := by
  have he : normalizeMap (groupDiff d) (subgroup d x) r ∘ subgroup d =
      subgroup d ∘ normalizeMap par x r := by
    funext q
    simp only [Function.comp_apply, normalizeMap, subgroup_diff]
    simp only [subgroup, linearChart, scale, map_smul]
  have hm := (subgroup_isometry d).continuous.measurable
  unfold normalizeMeasure lifted
  rw [Measure.map_map ((group_homogeneous d).continuous_normalizeMap _ _).measurable hm,
    Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm (par_homogeneous.continuous_normalizeMap _ _).measurable, he]

private theorem integral_affine_fibers (a : Space d) (U : Space k →ₗᵢ[ℝ] Space d)
    {g : Point d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    (∫ z : Point k, g (a + U z.1, z.2)) = ∫ y : Space k, ∫ t : ℝ, g (a + U y, t) := by
  have he := (affineChart_isometry a U).isClosedEmbedding
  rw [Measure.volume_eq_prod]
  exact integral_prod _ ((hg.comp he.continuous).integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding he))

/-- On an affine vertical plane the group correction is a translation of
each time fiber. Its size can depend on the spatial integration variable. -/
private theorem integral_affine_remove_shear (x : Point (d+d)) (hr : 0 < r)
    (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
    {f : Point (d+d) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ z : Point k, (f ∘ normalizeMap (groupDiff d) x r) (a + U z.1, z.2)) =
      ∫ z : Point k, (f ∘ normalizeMap par x r) (a + U z.1, z.2) := by
  have hg := group_homogeneous d
  rw [integral_affine_fibers a U (hf.comp (hg.continuous_normalizeMap x r))
      (hc.comp_homeomorph (hg.normalizeHomeomorph (group_invertibleTranslations d) x hr)),
    integral_affine_fibers a U (hf.comp (par_homogeneous.continuous_normalizeMap x r))
      (hc.comp_homeomorph (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let Δ := inner ℝ (rotate x.1) (a + U y) / 2
  have he (t : ℝ) : groupDiff d (a + U y, t) x = par (a + U y, t - Δ) x := by
    apply Prod.ext
    · rfl
    · exact sub_right_comm t x.2 Δ
  simp only [Function.comp_apply, normalizeMap, he]
  exact integral_sub_right_eq_self (fun t : ℝ => f (scale r⁻¹ (par (a + U y, t) x))) Δ

/-- The plane density stays fixed under normalization at exponent k+2. -/
theorem integral_affine_plane_normalizeMap_group (x : Point (d+d)) (hr : 0 < r)
    (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
    {f : Point (d+d) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ z : Point k, f (r⁻¹ • (a - x.1) + U z.1, z.2)) =
      r ^ (-((k : ℝ) + 2)) *
        ∫ z : Point k, (f ∘ normalizeMap (groupDiff d) x r) (a + U z.1, z.2) := by
  rw [integral_affine_remove_shear x hr a U hf hc]
  exact integral_affine_plane_normalizeMap x hr a U f

/-- A group comparison for the lift transfers to the normalized ambient
comparison with the same aperture, density, direction and error. -/
theorem GroupComparison.normalize {μ : Measure (Point d)} {x : Point d} {s L ε : ℝ}
    (h : GroupComparison (lifted μ) k s (subgroup d x) r L ε)
    (hr : 0 < r) (hs : s = (k : ℝ) + 2) :
    AmbientComparison μ k s x r L ε := by
  obtain ⟨a, U, c, hc, htest⟩ := h
  let y := subgroup d x
  have hg := group_homogeneous d
  refine ⟨r⁻¹ • (a - y.1), U, c, hc, ?_⟩
  rw [← normalizeMeasure_lifted]
  intro f hf hfc hfs B hB hlip
  let g := f ∘ normalizeMap (groupDiff d) y r
  have hgcont : Continuous g := hf.comp (hg.continuous_normalizeMap y r)
  have hgcomp : HasCompactSupport g :=
    hfc.comp_homeomorph (hg.normalizeHomeomorph (group_invertibleTranslations d) y hr)
  have hgs : tsupport g ⊆ ball (groupDiff d) y (r * L) := by
    have hpre := hg.preimage_ball_normalizeMap hr y y L
    rw [hg.normalizeMap_center, group_ball_at_zero] at hpre
    rw [← hpre]
    exact (tsupport_comp_subset_preimage f (hg.continuous_normalizeMap y r)).trans
      (preimage_mono hfs)
  have hglip (p q : Point (d+d)) : |g p - g q| ≤ B / r * gauge (groupDiff d p q) := by
    refine (hlip _ _).trans_eq ?_
    rw [hg.gauge_normalizeMap hr, div_eq_mul_inv, mul_assoc]
  have hcomp := htest g hgcont hgcomp hgs (B / r) (div_nonneg hB hr.le) hglip
  have hplane := integral_affine_plane_normalizeMap_group y hr a U hf hfc
  rw [← hs] at hplane
  rw [hg.integral_normalizeMeasure hr s (lifted μ) y hf, hplane,
    mul_left_comm c (r ^ (-s)), ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hr.le (-s))).trans_eq ?_
  rw [Real.rpow_add_one hr.ne', Real.rpow_neg hr.le]
  have hpow := Real.rpow_pos_of_pos hr s
  field_simp

/-- Taking infima preserves the comparison without requiring a minimizing plane. -/
theorem ambientAlpha_le_groupAlpha (μ : Measure (Point d)) (k : ℕ) {s : ℝ}
    (x : Point d) (hr : 0 < r) (L : ℝ) (hs : s = (k : ℝ) + 2) :
    ambientAlpha μ k s x r L ≤ groupAlpha (lifted μ) k s (subgroup d x) r L := by
  unfold ambientAlpha groupAlpha
  refine le_iInf fun ε => le_iInf fun hε => le_iInf fun h => ?_
  exact iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _ (h.normalize hr hs)))

end Parabolic
