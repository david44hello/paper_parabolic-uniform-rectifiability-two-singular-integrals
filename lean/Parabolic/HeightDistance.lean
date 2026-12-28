-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitMean

@[expose] public section
noncomputable section
namespace Parabolic

/-- Compare heights above two affine planes using the tilt bound on unit
vectors of V. The reference point m need not lie on either plane. -/
theorem height_distance_le {d : ℕ} (U V : Submodule ℝ (Space d)) (a b m : Space d)
    (q : Point d) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ y ∈ V, ‖y‖ = 1 → ‖Uᗮ.starProjection y‖ ≤ D) :
    spatialDistance a U q ≤ spatialDistance b V q + ‖Vᗮ.starProjection (m - b)‖ +
      D * ‖q.1 - m‖ + ‖Uᗮ.starProjection (m - a)‖ := by
  have hV (v : Space d) (hv : v ∈ V) : ‖Uᗮ.starProjection v‖ ≤ D * ‖v‖ := by
    by_cases hz : v = 0
    · simp [hz]
    have hvp := norm_pos_iff.mpr hz
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
    have ht := h _ (V.smul_mem _ hv) hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
      inv_mul_le_iff₀ hvp, mul_comm] at ht
    exact ht
  let z := q.1 - m
  have htan : ‖Uᗮ.starProjection (V.starProjection z)‖ ≤ D * ‖z‖ :=
    (hV _ (V.starProjection_apply_mem z)).trans
      (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le z) hD)
  have hnormal : ‖Vᗮ.starProjection z‖ ≤
      spatialDistance b V q + ‖Vᗮ.starProjection (m - b)‖ := by
    have hz : z = (q.1 - b) - (m - b) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [hz, map_sub, spatialDistance_eq_norm_starProjection]
    exact norm_sub_le _ _
  have he : q.1 - a = Vᗮ.starProjection z + V.starProjection z + (m - a) := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [spatialDistance_eq_norm_starProjection, he, map_add, map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le _ _).trans
    (add_le_add ((Uᗮ.norm_starProjection_apply_le _).trans hnormal) htan)

end Parabolic
