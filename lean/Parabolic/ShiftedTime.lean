-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ParScalar
public import Parabolic.FiberBound

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
variable {d : ℕ} {r : ℝ} {U x y : Point (d+d)}

/-- The shear term in a time coordinate based at U vanishes on the
lifted parabolic space when U is in that space. -/
def localTime (U x : Point (d+d)) := (groupDiff d x U).2 + U.2

theorem localTime_subgroup (U x : Point d) :
    localTime (subgroup d U) (subgroup d x) = x.2 := by
  rw [localTime, subgroup_diff]
  exact sub_add_cancel _ _

theorem localTime_deriv (U : Point (d+d)) (x : Space (d+d)) (t : ℝ) :
    HasDerivAt (fun u => localTime U (x,u)) 1 t :=
  (((hasDerivAt_id' t).sub_const U.2).sub_const (inner ℝ (rotate U.1) x / 2)).add_const U.2

theorem localTime_near (hx : x ∈ closedBall (groupDiff d) U (2*r)) :
    |localTime U x - U.2| ≤ r^2 := by
  have h : gauge (groupDiff d x U) ≤ 2*r := by rw [gauge_groupDiff_comm]; exact hx
  rw [localTime,add_sub_cancel_right]
  linarith [four_mul_abs_snd_le_gauge_sq (groupDiff d x U),
    pow_le_pow_left₀ (gauge_nonneg _) h 2]

private theorem norm_rotate (x : Space (d+d)) : ‖rotate x‖ = ‖x‖ := by
  have h : rotate (rotate x) = -x := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

theorem localTime_lip (hr : 0 < r) (hx : x ∈ closedBall (groupDiff d) U (3*r))
    (hy : y ∈ closedBall (groupDiff d) U (3*r)) :
    |localTime U x - localTime U y| ≤ 3*r * gauge (groupDiff d x y) := by
  let p := groupDiff d x U
  let q := groupDiff d y U
  have hp : gauge p ≤ 3*r := by unfold p; rw [gauge_groupDiff_comm]; exact hx
  have hq : gauge q ≤ 3*r := by unfold q; rw [gauge_groupDiff_comm]; exact hy
  have him : groupDiff d p q = groupDiff d x y := (group_homogeneous d).translate x y U
  have hdist : gauge (groupDiff d p q) ≤ 6*r := by
    have ht := group_triangle d p 0 q
    rw [groupDiff_zero_right, gauge_groupDiff_comm 0 q, groupDiff_zero_right] at ht
    linarith
  have h0 := gauge_nonneg (groupDiff d p q)
  have hi := abs_real_inner_le_norm (rotate q.1) (p.1 - q.1)
  rw [inner_sub_right, rotate_orthogonal, sub_zero, norm_rotate] at hi
  have hi' := hi.trans (mul_le_mul ((spatial_le_gauge q).trans hq)
    (spatial_le_gauge (groupDiff d p q)) (norm_nonneg _) (by positivity))
  have ht := four_mul_abs_snd_le_gauge_sq (groupDiff d p q)
  change 4 * |p.2 - q.2 - inner ℝ (rotate q.1) p.1 / 2| ≤ _ at ht
  rw [localTime,localTime,add_sub_add_right_eq_sub,← him]
  change |p.2 - q.2| ≤ _
  have hh := ht.trans (show gauge (groupDiff d p q)^2 ≤ 6*r * gauge (groupDiff d p q)
    by rw [sq]; exact mul_le_mul_of_nonneg_right hdist h0)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (p.2 - q.2 - inner ℝ (rotate q.1) p.1 / 2),
    neg_le_abs (p.2 - q.2 - inner ℝ (rotate q.1) p.1 / 2),
    le_abs_self (inner ℝ (rotate q.1) p.1),neg_le_abs (inner ℝ (rotate q.1) p.1)]

end TimeTent

end Parabolic
