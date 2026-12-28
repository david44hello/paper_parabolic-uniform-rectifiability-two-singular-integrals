-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DiscScale
public import Parabolic.ProductScale
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d m : ℕ} {δ : Diff d} {r t s C : ℝ} {μ σ : Measure (Point d)} {p x : Point d}

/-- Move a fit even when the fitting center differs from the normalization center. -/
theorem LocalProduct.normalize_at (hδ : Homogeneous δ)
    (hzero : ∀ x, δ x 0 = x) (hneg : ∀ x, δ 0 x = -x)
    (hr : 0 < r) (p : Point d) (s : ℝ)
    (h : LocalProduct δ m (ball δ x (r*t)) σ) :
    LocalProduct δ m (ball δ (normalizeMap δ p r x) t) (normalizeMeasure δ s σ p r) := by
  obtain ⟨g,L,γ,hL,hreg,hne,he⟩ := h
  refine ⟨scale r⁻¹ (δ g p), L, productTimeScale m s r γ, hL,
    productTimeScale_regular m s hr, productTimeScale_ne_zero m s hr hne, ?_⟩
  have hB : MeasurableSet (ball δ (normalizeMap δ p r x) t) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  have ht : Measurable (normalizeMap δ p r) := (hδ.continuous_normalizeMap p r).measurable
  rw [← productModel_rescale hδ hzero hneg s hr p g L γ]
  change (normalizeMeasure δ s σ p r).restrict _ =
    (normalizeMeasure δ s (productModel δ g L γ) p r).restrict _
  unfold normalizeMeasure
  rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_map ht hB,
    Measure.restrict_map ht hB,hδ.preimage_ball_normalizeMap hr,he]

theorem productError_normalize_at_le (hδ : Homogeneous δ)
    (hzero : ∀ x, δ x 0 = x) (hneg : ∀ x, δ 0 x = -x)
    (hr : 0 < r) (ht : 0 < t) (p x : Point d) (μ : Measure (Point d)) (s C : ℝ) (m : ℕ) :
    productError δ (normalizeMeasure δ s μ p r) s C m (normalizeMap δ p r x) t ≤
      productError δ μ s C m x (r*t) := by
  unfold productError
  rw [show 3*(r*t) = r*(3*t) by ring]
  refine le_iInf fun σ => le_iInf fun hσ => le_iInf fun h => ?_
  refine iInf_le_of_le (normalizeMeasure δ s σ p r) <|
    iInf_le_of_le (hσ.normalize hδ p hr) <|
    iInf_le_of_le (h.normalize_at hδ hzero hneg hr p s) ?_
  refine (mul_le_mul_of_nonneg_left (discrepancy_scale_at hδ hr s p x (3*t) μ σ)
    zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hr.le ht.le,
    mul_comm (t^(-s-1))]

theorem normalizeMap_inverse (hδ : Homogeneous δ) (hi : InvertibleTranslations δ)
    (hr : 0 < r) (p x : Point d) :
    normalizeMap δ (scale r⁻¹ (-p)) r⁻¹ (normalizeMap δ p r x) = x := by
  rw [normalizeMap,normalizeMap,inv_inv,hδ.dilate,scale_scale_inv hr,hi]

theorem normalizeMeasure_inverse (hδ : Homogeneous δ) (hi : InvertibleTranslations δ)
    (hr : 0 < r) (p : Point d) (s : ℝ) (μ : Measure (Point d)) :
    normalizeMeasure δ s (normalizeMeasure δ s μ p r) (scale r⁻¹ (-p)) r⁻¹ = μ := by
  let T := normalizeMap δ (scale r⁻¹ (-p)) r⁻¹
  have ht : Measurable T := (hδ.continuous_normalizeMap _ _).measurable
  have he : T ∘ normalizeMap δ p r = id := funext (normalizeMap_inverse hδ hi hr p)
  unfold normalizeMeasure
  rw [Measure.map_smul _ ht.aemeasurable,Measure.map_map ht (hδ.continuous_normalizeMap p r).measurable,
    he,Measure.map_id,smul_smul,← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hr.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne',ENNReal.ofReal_one,one_smul]

theorem productError_normalize_at (hδ : Homogeneous δ)
    (hzero : ∀ x, δ x 0 = x) (hneg : ∀ x, δ 0 x = -x)
    (hr : 0 < r) (ht : 0 < t) (p x : Point d) (μ : Measure (Point d)) (s C : ℝ) (m : ℕ) :
    productError δ (normalizeMeasure δ s μ p r) s C m (normalizeMap δ p r x) t =
      productError δ μ s C m x (r*t) := by
  apply le_antisymm (productError_normalize_at_le hδ hzero hneg hr ht p x μ s C m)
  have hi := hδ.invertibleTranslations hzero hneg
  have h := productError_normalize_at_le hδ hzero hneg (inv_pos.mpr hr) (mul_pos hr ht)
    (scale r⁻¹ (-p)) (normalizeMap δ p r x) (normalizeMeasure δ s μ p r) s C m
  rwa [normalizeMeasure_inverse hδ hi hr,normalizeMap_inverse hδ hi hr,inv_mul_cancel_left₀ hr.ne'] at h

end Parabolic
