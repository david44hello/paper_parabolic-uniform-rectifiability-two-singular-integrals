-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatApprox
public import Parabolic.Subgroup
public import Parabolic.GroupTriangle
public import Parabolic.Gap

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ}

/-- The normalized approximation in the Heisenberg ambient space.
Test distances use group subtraction. The vertical plane is measured in
space-time coordinates since its time fibers carry Lebesgue measure. -/
def AmbientFlat (μ : Measure (Point (d+d))) (a : Space (d+d))
    (L : Space k →ₗᵢ[ℝ] Space (d+d)) (c R ε : ℝ) : Prop :=
  MetricFlat (groupDiff d) μ a L c R ε

theorem group_ball_at_zero (d : ℕ) (R : ℝ) :
    ball (groupDiff d) 0 R = ball par 0 R := by
  ext p
  change gauge (groupDiff d 0 p) < R ↔ gauge (par 0 p) < R
  rw [gauge_groupDiff_comm,groupDiff_zero_right,gauge_par_comm,par,sub_zero]

theorem group_vertexTent_lipschitz (d : ℕ) (r : ℝ) (p q : Point (d+d)) :
    |vertexTent 0 r p - vertexTent 0 r q| ≤ gauge (groupDiff d p q) := by
  have ht := group_triangle d p q 0
  have hu := group_triangle d q p 0
  rw [groupDiff_zero_right,groupDiff_zero_right] at ht hu
  rw [gauge_groupDiff_comm q p] at hu
  have he (z : Point (d+d)) : vertexTent 0 r z = max (r - gauge z) 0 := by
    simp [vertexTent,par,gauge_neg]
  rw [he,he]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_left,abs_le]
    constructor <;> linarith
  · rw [sub_self,abs_zero]; exact gauge_nonneg _

end Parabolic
