-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {r s M : ℝ}
  {g h : Point d → ℝ → ℝ≥0∞}

/-- Invariance of logarithmic scale integration under a positive dilation.
The measurable embedding change of variables works for every integrand. -/
theorem lintegral_dilate_radius (hr : 0 < r) (R : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (0 : ℝ) R, f (r * t) / ENNReal.ofReal t) =
      ∫⁻ u in Ioo (0 : ℝ) (r * R), f u / ENNReal.ofReal u := by
  have hT : MeasurableEmbedding (r * ·) := measurableEmbedding_mulLeft₀ hr.ne'
  have hpre : (r * ·) ⁻¹' Ioo (0 : ℝ) (r * R) = Ioo 0 R := by
    ext t
    simp only [mem_preimage, mem_Ioo, mul_lt_mul_iff_right₀ hr, mul_pos_iff_of_pos_left hr]
  have hvol : ENNReal.ofReal r • Measure.map (r * ·) volume = volume := by
    simpa only [abs_of_pos hr] using Real.smul_map_volume_mul_left hr.ne'
  conv_rhs =>
    rw [← hvol, setLIntegral_smul_measure, smul_eq_mul, hT.restrict_map, hpre,
      hT.lintegral_map, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [ENNReal.ofReal_mul hr.le, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]

/-- Spatial change of variables on a normalized ball, with no measurability
condition on the function integrated against the normalized measure. -/
theorem Homogeneous.lintegral_normalizeMeasure_ball (hδ : Homogeneous δ)
    (hi : InvertibleTranslations δ) (hr : 0 < r) (s : ℝ) (μ : Measure (Point d))
    (p x : Point d) (R : ℝ) (F : Point d → ℝ≥0∞) :
    (∫⁻ y in ball δ (normalizeMap δ p r x) R, F y ∂normalizeMeasure δ s μ p r) =
      ENNReal.ofReal (r ^ (-s)) *
        ∫⁻ y in ball δ x (r * R), F (normalizeMap δ p r y) ∂μ := by
  have hT : MeasurableEmbedding (normalizeMap δ p r) :=
    (hδ.normalizeHomeomorph hi p hr).toMeasurableEquiv.measurableEmbedding
  rw [normalizeMeasure, setLIntegral_smul_measure, smul_eq_mul, hT.restrict_map,
    hδ.preimage_ball_normalizeMap hr, hT.lintegral_map]

/-- The normalized packing integral is dominated by the original integral on
the corresponding ball, times the normalization of the measure. -/
theorem Homogeneous.packing_integral_normalize_le (hδ : Homogeneous δ)
    (hi : InvertibleTranslations δ) (hr : 0 < r) (s : ℝ) (μ : Measure (Point d))
    (p x : Point d) (R : ℝ)
    (hscale : ∀ y, ∀ t : ℝ, 0 < t → h (normalizeMap δ p r y) t ≤ g y (r * t)) :
    (∫⁻ y in ball δ (normalizeMap δ p r x) R,
        (∫⁻ t in Ioo (0 : ℝ) R, h y t / ENNReal.ofReal t) ∂normalizeMeasure δ s μ p r) ≤
      ENNReal.ofReal (r ^ (-s)) * ∫⁻ y in ball δ x (r * R),
        (∫⁻ u in Ioo (0 : ℝ) (r * R), g y u / ENNReal.ofReal u) ∂μ := by
  rw [hδ.lintegral_normalizeMeasure_ball hi hr]
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine lintegral_mono fun y => ?_
  rw [← lintegral_dilate_radius hr R (g y)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hscale y t ht.1) zero_le

theorem Packing.normalize_of_homogeneous (hpack : Packing δ μ s g M)
    (hδ : Homogeneous δ) (hi : InvertibleTranslations δ) (p : Point d) (hr : 0 < r)
    (hscale : ∀ y, ∀ t : ℝ, 0 < t → h (normalizeMap δ p r y) t ≤ g y (r * t)) :
    Packing δ (normalizeMeasure δ s μ p r) s h M := by
  intro z hz R hR
  rw [hδ.support_normalizeMeasure hi hr] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  refine (hδ.packing_integral_normalize_le hi hr s μ p x R hscale).trans ?_
  refine (mul_le_mul_of_nonneg_left (hpack x hx (r * R) (mul_pos hr hR)) zero_le).trans_eq ?_
  have hmul : r ^ (-s) * (r * R) ^ s = R ^ s := by
    rw [Real.mul_rpow hr.le hR.le, ← mul_assoc, ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_left_comm, hmul]

/-- Parabolic normalization preserves the packing constant under pointwise
domination in normalized coordinates. -/
theorem Packing.normalize (hpack : Packing par μ s g M) (p : Point d) (hr : 0 < r)
    (hscale : ∀ x, ∀ t : ℝ, 0 < t → h (normalizeMap par p r x) t ≤ g x (r * t)) :
    Packing par (normalizeMeasure par s μ p r) s h M :=
  hpack.normalize_of_homogeneous par_homogeneous par_invertibleTranslations p hr hscale

end Parabolic
