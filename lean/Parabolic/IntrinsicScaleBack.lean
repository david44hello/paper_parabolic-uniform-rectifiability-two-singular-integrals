-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DetectionBase
public import Parabolic.FlatScale

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {x : Point d} {r L ε : ℝ}

/-- Return a unit-scale plane comparison to its original ball. The plane
and measure have the same scaling exponent, so the density is unchanged. -/
theorem PlaneComparison.scale_back (hr : 0 < r)
    (h : PlaneComparison (normalizeMeasure par ((k : ℝ) + 2) μ x r)
      k ((k : ℝ) + 2) 0 1 L ε) :
    PlaneComparison μ k ((k : ℝ) + 2) x r L ε := by
  let s := (k : ℝ) + 2
  obtain ⟨a, U, c, hc, htest⟩ := h
  let a' := r • a + x.1
  have ha : r⁻¹ • (a' - x.1) = a := by
    rw [show a' - x.1 = r • a from add_sub_cancel_right _ _, inv_smul_smul₀ hr.ne']
  refine ⟨a', U, c, hc, ?_⟩
  intro f hf hfc hfs B hB hl
  let g := f ∘ denormalizeMap par x r
  have hgc : Continuous g := hf.comp (par_homogeneous.continuous_denormalizeMap x r)
  have hgk : HasCompactSupport g :=
    hfc.comp_homeomorph (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr).symm
  have hgs : tsupport g ⊆ ball par 0 (1 * L) := by
    have hs := (tsupport_comp_subset_preimage f
      (par_homogeneous.continuous_denormalizeMap x r)).trans (preimage_mono hfs)
    rw [par_homogeneous.preimage_ball_denormalizeMap par_invertibleTranslations hr,
      par_homogeneous.normalizeMap_center, inv_mul_cancel_left₀ hr.ne'] at hs
    rw [one_mul]
    exact hs
  have hgl (p q : Point d) : |g p - g q| ≤ B * r * gauge (par p q) := by
    refine (hl (denormalizeMap par x r p) (denormalizeMap par x r q)).trans_eq ?_
    rw [denormalizeMap, denormalizeMap, par_homogeneous.translate,
      par_homogeneous.dilate, gauge_scale hr, mul_assoc]
  have he := htest g hgc hgk hgs (B * r) (mul_nonneg hB hr.le) hgl
  have hgN (p : Point d) : g (normalizeMap par x r p) = f p := by
    rw [show g (normalizeMap par x r p) =
      f (denormalizeMap par x r (normalizeMap par x r p)) from rfl,
      par_invertibleTranslations.denormalize_normalize hr]
  have hp : (∫ z : Point k, g (a + U z.1, z.2)) =
      r ^ (-s) * ∫ z : Point k, f (a' + U z.1, z.2) := by
    have hplane := integral_affine_plane_normalizeMap x hr a' U g
    rw [ha] at hplane
    simp_rw [Function.comp_apply, hgN] at hplane
    exact hplane
  rw [integral_normalizeMeasure_par μ s x hr hgc, hp] at he
  simp_rw [hgN] at he
  rw [mul_left_comm c (r ^ (-s)), ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    Real.rpow_neg hr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr s),
    Real.one_rpow, one_mul] at he
  refine he.trans_eq ?_
  rw [Real.rpow_add_one hr.ne']
  ring

end Parabolic
