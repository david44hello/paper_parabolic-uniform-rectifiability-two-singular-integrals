-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PullFlat
public import Parabolic.PackScale

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s : ℝ}

/-- The squared distance contributes r², cancelling the extra two powers
in the normalization of the moment for a fixed affine plane. -/
theorem plane_moment_normalizeMeasure (μ : Measure (Point d)) {r t : ℝ} (hr : 0 < r)
    (p x : Point d) (ht : 0 < t) (a : Space d) (V : Submodule ℝ (Space d)) :
    ENNReal.ofReal (t ^ (-s - 2)) *
      (∫⁻ q in ball par (normalizeMap par p r x) t,
        ENNReal.ofReal (spatialDistance a V q ^ 2) ∂normalizeMeasure par s μ p r) =
    ENNReal.ofReal ((r * t) ^ (-s - 2)) *
      ∫⁻ q in ball par x (r * t), ENNReal.ofReal (spatialDistance (p.1 + r • a) V q ^ 2) ∂μ := by
  have hd (q : Point d) :
      ENNReal.ofReal (spatialDistance (p.1 + r • a) V q ^ 2) =
        ENNReal.ofReal (r ^ 2) *
          ENNReal.ofReal (spatialDistance a V (normalizeMap par p r q) ^ 2) := by
    have h := spatialDistance_denormalizeMap hr p a V (normalizeMap par p r q)
    rw [par_invertibleTranslations.denormalize_normalize hr] at h
    rw [h, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  have hc : ENNReal.ofReal ((r * t) ^ (-s - 2)) * ENNReal.ofReal (r ^ 2) =
      ENNReal.ofReal (t ^ (-s - 2)) * ENNReal.ofReal (r ^ (-s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hr.le ht.le, mul_right_comm, ← Real.rpow_two, ← Real.rpow_add hr,
      sub_add_cancel, mul_comm]
  rw [par_homogeneous.lintegral_normalizeMeasure_ball par_invertibleTranslations hr]
  simp_rw [hd]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc, hc]

/-- Normalization preserves the beta number exactly. Dilation and
translation reindex the base points and leave the direction unchanged. -/
theorem betaSq_normalizeMeasure (μ : Measure (Point d)) (k : ℕ) {r t : ℝ}
    (hr : 0 < r) (p x : Point d) (ht : 0 < t) :
    betaSq par (normalizeMeasure par s μ p r) s k (normalizeMap par p r x) t =
      betaSq par μ s k x (r * t) := by
  have hsurj : Function.Surjective (fun a : Space d => p.1 + r • a) := by
    intro b
    refine ⟨r⁻¹ • (b - p.1), ?_⟩
    change p.1 + r • r⁻¹ • (b - p.1) = b
    rw [smul_inv_smul₀ hr.ne', add_comm, sub_add_cancel]
  unfold betaSq
  refine Function.Surjective.iInf_congr _ hsurj fun a =>
    iInf_congr fun V => iInf_congr fun _ => ?_
  exact (plane_moment_normalizeMeasure μ hr p x ht a V).symm

/-- The square estimate survives every parabolic normalization with the
same packing constant. -/
theorem Square.normalize {μ : Measure (Point d)} {k : ℕ} {M r : ℝ}
    (h : Square par μ s k M) (p : Point d) (hr : 0 < r) :
    Square par (normalizeMeasure par s μ p r) s k M := by
  unfold Square at h ⊢
  exact h.normalize p hr fun x t ht => (betaSq_normalizeMeasure μ k hr p x ht).le

end Parabolic
