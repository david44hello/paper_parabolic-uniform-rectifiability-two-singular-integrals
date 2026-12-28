-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatApprox
public import Parabolic.HeatTestScale
public import Parabolic.PacketScale

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d k : ℕ} {r : ℝ}

/-- Dilation in the plane parameters cancels the normalization of the
measure. The time component of the center contributes only a translation. -/
theorem integral_affine_plane_normalizeMap (x : Point d) (hr : 0 < r)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (f : Point d → ℝ) :
    (∫ z : Point k, f (r⁻¹ • (a - x.1) + L z.1, z.2)) =
      r ^ (-((k : ℝ) + 2)) *
        ∫ z : Point k, (f ∘ normalizeMap par x r) (a + L z.1, z.2) := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F := fun z : Point k => (f ∘ normalizeMap par x r) (a + L z.1, z.2)
  let G := fun z : Point k => f (r⁻¹ • (a - x.1) + L z.1, z.2)
  have he (z : Point k) : F (scale r z) = G (z - (0, (r⁻¹) ^ 2 * x.2)) := by
    have hx : r⁻¹ • (a + L (r • z.1) - x.1) = r⁻¹ • (a - x.1) + L z.1 := by
      rw [map_smul, show a + r • L z.1 - x.1 = (a - x.1) + r • L z.1 by abel,
        smul_add, inv_smul_smul₀ hr.ne']
    have ht : (r⁻¹) ^ 2 * (r ^ 2 * z.2 - x.2) = z.2 - (r⁻¹) ^ 2 * x.2 := by
      rw [mul_sub, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
    simp only [F, G, Function.comp_apply, normalizeMap, scale, par, Prod.fst_sub, Prod.snd_sub,
      sub_zero, hx, ht]
  have h := integral_comp_scale F hr
  simp_rw [he] at h
  rw [integral_sub_right_eq_self G (0, (r⁻¹) ^ 2 * x.2), smul_eq_mul,
    show -(k : ℝ) - 2 = -((k : ℝ) + 2) by ring] at h
  exact h

/-- A plane comparison on the ball centered at x of radius rR becomes
a comparison at the origin with the same density and normalized error ε. -/
theorem flatApprox_normalize {μ : Measure (Point d)} {x : Point d} {a : Space d}
    {L : Space k →ₗᵢ[ℝ] Space d} {c R ε : ℝ} (hr : 0 < r) :
    let s := (k : ℝ) + 2
    (∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ ball par x (r * R) → ∀ B : ℝ, 0 ≤ B →
      (∀ p q, |f p - f q| ≤ B * gauge (par p q)) →
      |(∫ p, f p ∂μ) - c * ∫ z : Point k, f (a + L z.1, z.2)| ≤ B * (r ^ (s + 1) * ε)) →
    FlatApprox (normalizeMeasure par s μ x r) (r⁻¹ • (a - x.1)) L c R ε := by
  intro s h f hf hc hs B hB hl
  let g := f ∘ normalizeMap par x r
  have hgc : Continuous g := hf.comp (par_homogeneous.continuous_normalizeMap x r)
  have hgk : HasCompactSupport g :=
    hc.comp_homeomorph (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr)
  have hgs : tsupport g ⊆ ball par x (r * R) := by
    rw [mul_comm r R]
    exact tsupport_comp_normalizeMap x hr hs
  have hcomp := h g hgc hgk hgs (B / r) (div_nonneg hB hr.le) (lip_comp_normalizeMap x hr hl)
  have hp : (∫ z : Point k, f (r⁻¹ • (a - x.1) + L z.1, z.2)) =
      r ^ (-s) * ∫ z : Point k, g (a + L z.1, z.2) :=
    integral_affine_plane_normalizeMap x hr a L f
  rw [integral_normalizeMeasure_par μ s x hr hf, hp, mul_left_comm c (r ^ (-s)),
    ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hr.le (-s))).trans_eq ?_
  rw [Real.rpow_add_one hr.ne', Real.rpow_neg hr.le]
  have hpow := Real.rpow_pos_of_pos hr s
  field_simp

end Parabolic
