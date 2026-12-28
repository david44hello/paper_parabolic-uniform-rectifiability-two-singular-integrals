-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

@[simp] theorem gauge_time_zero (x : Space d) : gauge (x,0) = ‖x‖ := by
  simp only [gauge, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

theorem spatial_le_gauge (p : Point d) : ‖p.1‖ ≤ gauge p := by
  rw [← gauge_time_zero p.1]
  unfold gauge
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

theorem gauge_fourth (p : Point d) : gauge p ^ 4 = ‖p.1‖ ^ 4 + 16 * p.2 ^ 2 := by
  unfold gauge
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem gauge_neg (p : Point d) : gauge (-p) = gauge p := by
  simp [gauge]

/-- The time coordinate is free. A shear of the time fiber does not change the infimum. -/
theorem vertical_distance (p : Point d) (a : Space d) (V : Submodule ℝ (Space d))
    (twist : Space d → ℝ) :
    IsGLB (Set.range fun z : V × ℝ =>
      gauge (p.1 - (a + z.1.val), p.2 - z.2 - twist (a + z.1.val)))
      (spatialDistance a V p) := by
  constructor
  · rintro _ ⟨⟨v,t⟩, rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x := p.1 - a) (s := (V : Set (Space d))) v.property
    rw [dist_eq_norm, sub_sub] at h
    exact h.trans (spatial_le_gauge (p.1 - (a + v.val), p.2 - t - twist (a + v.val)))
  · intro r hr
    apply (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr
    intro v hv
    have h := hr (Set.mem_range_self (f := fun z : V × ℝ =>
      gauge (p.1 - (a + z.1.val), p.2 - z.2 - twist (a + z.1.val)))
      (⟨v,hv⟩, p.2 - twist (a + v)))
    simpa [dist_eq_norm, sub_sub] using h

theorem heat_zero_on_slice (s : ℝ) {p q : Point d} (h : p.2 = q.2) :
    forwardHeat s (par p q) = 0 ∧ evenHeat s (par p q) = 0 := by
  simp [par, forwardHeat, evenHeat, heat, h]

theorem scalar_on_slice (s : ℝ) {p q : Point d} (h : p.2 = q.2) :
    scalar s (par p q) = gauge (par p q) ^ (-s) := by
  simp [par, scalar, h]

theorem scalar_on_axis (t : ℝ) : scalar 2 ((0 : Space d),t) = 0 := by
  by_cases ht : t = 0
  · subst t
    simp [scalar]
  unfold scalar
  rw [gauge_fourth]
  simp only [norm_zero, zero_pow (by decide : 4 ≠ 0), zero_add]
  rw [show (8 : ℝ) * 2 = 16 by norm_num, div_self (by positivity), sub_self, mul_zero]

end Parabolic
