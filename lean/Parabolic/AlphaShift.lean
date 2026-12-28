-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Subgroup
public import Parabolic.GroupTriangle

@[expose] public section
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d k : ℕ}

/-- The time correction cancels the central coordinate of the group
difference from the projected point to the original point. -/
def alphaShift (F : Space (d+d) →L[ℝ] Space d) (q : Point (d+d)) : Point d :=
  (F q.1, q.2 + inner ℝ (rotate q.1) (firstBlock d (F q.1)) / 2)

theorem alphaShift_dist (F : Space (d+d) →L[ℝ] Space d) (q : Point (d+d)) :
    gauge (groupDiff d (subgroup d (alphaShift F q)) q) =
      ‖q.1 - firstBlock d (F q.1)‖ := by
  have he : groupDiff d (subgroup d (alphaShift F q)) q =
      (firstBlock d (F q.1) - q.1, 0) := by
    apply Prod.ext
    · rfl
    · dsimp only [groupDiff, subgroup, linearChart, alphaShift]
      ring
  rw [he, gauge_time_zero, norm_sub_rev]

/-- Applying the contraction to a displacement along the first block
gives a quantitative Pythagorean inequality. -/
private theorem alphaShift_residual_sq {F : Space (d+d) →L[ℝ] Space d}
    (hleft : ∀ x : Space d, F (firstBlock d x) = x) (hF : ‖F‖ ≤ 1)
    (x : Space (d+d)) :
    7 * ‖x - firstBlock d (F x)‖ ^ 2 ≤ 8 * (‖x‖ ^ 2 - ‖F x‖ ^ 2) := by
  have h := F.le_of_opNorm_le hF (x + (7 : ℝ) • firstBlock d (F x))
  rw [one_mul, map_add, map_smul, hleft] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [norm_add_sq_real, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, (firstBlock d).norm_map] at hsq
  rw [norm_sub_sq_real, (firstBlock d).norm_map]
  linarith only [hsq]

private theorem alphaShift_residual_bound {F : Space (d+d) →L[ℝ] Space d}
    (hleft : ∀ x : Space d, F (firstBlock d x) = x) (hF : ‖F‖ ≤ 1)
    {L : ℝ} {b u : Space (d+d)} (hb : ‖b‖ ≤ L)
    (hu : ‖u‖ ≤ 2 * ‖F u‖) (hbu : ‖F (b + u)‖ ≤ L) :
    ‖b + u - firstBlock d (F (b + u))‖ ≤ 4 * L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hb
  have hFu : ‖F u‖ ≤ L + ‖F b‖ := by
    calc
      ‖F u‖ = ‖F (b + u) - F b‖ := by rw [map_add, add_sub_cancel_left]
      _ ≤ ‖F (b + u)‖ + ‖F b‖ := norm_sub_le _ _
      _ ≤ L + ‖F b‖ := add_le_add hbu le_rfl
  have hr : 7 * ‖b - firstBlock d (F b)‖ ^ 2 ≤
      8 * (L ^ 2 - ‖F b‖ ^ 2) := by
    linarith only [alphaShift_residual_sq hleft hF b,
      pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have hs : 7 * ‖u - firstBlock d (F u)‖ ^ 2 ≤
      24 * (L + ‖F b‖) ^ 2 := by
    have hu₂ := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [mul_pow] at hu₂
    linarith only [alphaShift_residual_sq hleft hF u, hu₂,
      pow_le_pow_left₀ (norm_nonneg _) hFu 2]
  rw [map_add, map_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hr, hs, sq_nonneg (L - ‖F b‖),
    sq_nonneg (6 * ‖b - firstBlock d (F b)‖ - ‖u - firstBlock d (F u)‖)]

/-- A plane meeting the spatial unit ball and satisfying the lower
projection bound stays within gauge radius five times the shifted radius. -/
theorem alphaShift_bound {F : Space (d+d) →L[ℝ] Space d}
    (hleft : ∀ x : Space d, F (firstBlock d x) = x)
    {L : ℝ} (hL : 1 ≤ L) {a : Space (d+d)}
    {U : Space k →ₗᵢ[ℝ] Space (d+d)} {v : Space k}
    (hv : ‖a + U v‖ < 1) (hF : ‖F‖ ≤ 1)
    (hU : ∀ x : Space k, ‖x‖ ≤ 2 * ‖F (U x)‖)
    (z : Point k) (hz : gauge (alphaShift F (a + U z.1, z.2)) < L) :
    gauge (a + U z.1, z.2) ≤ 5 * L := by
  let q : Point (d+d) := (a + U z.1, z.2)
  have hx : ‖F q.1‖ ≤ L :=
    (spatial_le_gauge (alphaShift F q)).trans hz.le
  have he : q.1 = (a + U v) + U (z.1 - v) := by
    dsimp only [q]
    rw [map_sub]
    abel
  have hr : ‖q.1 - firstBlock d (F q.1)‖ ≤ 4 * L := by
    rw [he] at hx ⊢
    refine alphaShift_residual_bound hleft hF (hv.le.trans hL) ?_ hx
    rw [U.norm_map]
    exact hU _
  have hzero (p : Point (d+d)) : groupDiff d 0 p = -p := by
    apply Prod.ext <;> simp [groupDiff]
  have ht := group_triangle d 0 (subgroup d (alphaShift F q)) q
  rw [hzero, hzero, gauge_neg, gauge_neg, gauge_subgroup, alphaShift_dist] at ht
  exact ht.trans ((add_le_add hz.le hr).trans_eq (by ring))

end Parabolic
