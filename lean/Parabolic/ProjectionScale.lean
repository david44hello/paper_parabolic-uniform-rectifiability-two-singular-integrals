-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {r c b : ℝ}

/-- The time component of normalization scales Lebesgue outer measure exactly,
including for projections whose measurability has not been established. -/
theorem volume_normalize_time (hr : 0 < r) (a : ℝ) (S : Set ℝ) :
    volume ((fun t => (r⁻¹)^2 * (t - a)) '' S) =
      ENNReal.ofReal ((r⁻¹)^2) * volume S := by
  have hne := pow_ne_zero 2 hr.ne'
  have he : (fun t => (r⁻¹)^2 * (t - a)) '' S = (r^2 * ·) ⁻¹' ((· + a) ⁻¹' S) := by
    ext u
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨t,ht,rfl⟩
      rwa [inv_pow, mul_inv_cancel_left₀ hne, sub_add_cancel]
    · intro hu
      exact ⟨_,hu,by rw [add_sub_cancel_right, inv_pow, inv_mul_cancel_left₀ hne]⟩
  rw [he, Real.volume_preimage_mul_left hne, measure_preimage_add_right,
    ← inv_pow, abs_of_nonneg (sq_nonneg _)]

/-- Exact scaling of the time projection of a normalized closed support ball. -/
theorem volume_projection_normalizeMeasure (hr : 0 < r) (s : ℝ)
    (μ : Measure (Point d)) (p x : Point d) (t : ℝ) :
    volume (Prod.snd '' ((normalizeMeasure par s μ p r).support ∩
        closedBall par (normalizeMap par p r x) t)) =
      ENNReal.ofReal ((r⁻¹)^2) *
        volume (Prod.snd '' (μ.support ∩ closedBall par x (r * t))) := by
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr,
    ← image_inter_preimage, par_homogeneous.preimage_closedBall_normalizeMap hr,
    ← volume_normalize_time hr p.2, image_image, image_image]
  rfl

private theorem cancel_time_scale (hr : 0 < r) (c t : ℝ) :
    (r⁻¹)^2 * (c * (r * t)^2) = c * t^2 := by
  rw [mul_pow, mul_left_comm, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]

/-- Parabolic normalization preserves the projection constant at all admissible radii. -/
theorem Projection.normalize (h : Projection μ c) (s : ℝ) (p : Point d) (hr : 0 < r) :
    Projection (normalizeMeasure par s μ p r) c := by
  intro y hy t ht hd
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [par_homogeneous.below_normalizeMeasure_iff hr] at hd
  rw [volume_projection_normalizeMeasure hr]
  refine le_trans ?_ (mul_le_mul_right (h x hx _ (mul_pos hr ht) hd) _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), cancel_time_scale hr]

theorem abs_time_sub_normalizeMap (p u v : Point d) (r : ℝ) :
    |(normalizeMap par p r u).2 - (normalizeMap par p r v).2| =
      (r⁻¹)^2 * |u.2 - v.2| := by
  change |(r⁻¹)^2 * (u.2 - p.2) - (r⁻¹)^2 * (v.2 - p.2)| = _
  rw [← mul_sub, show u.2 - p.2 - (v.2 - p.2) = u.2 - v.2 by abel,
    abs_mul, abs_of_nonneg (sq_nonneg _)]

/-- The same pair of witnesses, translated and dilated, retains the spread constant. -/
theorem Spread.normalize (h : Spread μ b) (s : ℝ) (p : Point d) (hr : 0 < r) :
    Spread (normalizeMeasure par s μ p r) b := by
  intro y hy t ht hd
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [par_homogeneous.below_normalizeMeasure_iff hr] at hd
  obtain ⟨u,hu,v,hv,huv⟩ := h x hx _ (mul_pos hr ht) hd
  have hmem (z : Point d) (hz : z ∈ μ.support ∩ ball par x (r * t)) :
      normalizeMap par p r z ∈ (normalizeMeasure par s μ p r).support ∩
        ball par (normalizeMap par p r x) t := by
    refine ⟨par_homogeneous.normalizeMap_mem_support hr s p hz.1,?_⟩
    change z ∈ normalizeMap par p r ⁻¹' ball par (normalizeMap par p r x) t
    rw [par_homogeneous.preimage_ball_normalizeMap hr]
    exact hz.2
  refine ⟨_,hmem u hu,_,hmem v hv,?_⟩
  rw [abs_time_sub_normalizeMap, ← cancel_time_scale hr b t]
  exact mul_le_mul_of_nonneg_left huv (sq_nonneg _)

end Parabolic
