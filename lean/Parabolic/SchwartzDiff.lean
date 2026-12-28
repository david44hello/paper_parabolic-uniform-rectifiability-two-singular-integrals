-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open scoped SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ}

/-- On an ordinary unit ball, the parabolic weight at the center is
controlled by the ordinary Schwartz weight at each point of the ball. -/
theorem schwartz_gauge_weight_le {x y : Point k} (hxy : dist x y ≤ 1) :
    1 + gauge x ≤ 4 * (1 + ‖y‖) := by
  let u := 1 + ‖y‖
  have hu : 1 ≤ u := le_add_of_nonneg_right (norm_nonneg _)
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hx : ‖x‖ ≤ u := by
    calc
      _ = ‖x - y + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ u := add_le_add (by rwa [← dist_eq_norm]) le_rfl
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
  have hg : gauge x ≤ 3 * u := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [gauge_fourth]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hx.1 4
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    rw [sq_abs] at h2
    have h24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (by decide)
    linarith only [h1, h2, h24, sq_nonneg u]
  change 1 + gauge x ≤ 4 * u
  linarith only [hu, hg]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The same bound holds uniformly for the derivative throughout the unit
ball, with the weight always evaluated at the center. -/
theorem schwartz_weighted_fderiv (g : 𝓢(Point k, F)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : Point k, dist x y ≤ 1 →
      (1 + gauge x) ^ N * ‖fderiv ℝ g y‖ ≤ A := by
  let B : ℝ := (2 : ℝ) ^ N *
    (Finset.Iic ((N, 1) : ℕ × ℕ)).sup (schwartzSeminormFamily ℝ (Point k) F) g
  have hb (y : Point k) : (1 + ‖y‖) ^ N * ‖fderiv ℝ g y‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one]
    exact SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 1)) le_rfl le_rfl g y
  refine ⟨4 ^ N * (1 + |B|), by positivity, ?_⟩
  intro x y hxy
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  calc
    _ ≤ (4 * (1 + ‖y‖)) ^ N * ‖fderiv ℝ g y‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (schwartz_gauge_weight_le hxy) _) (norm_nonneg _)
    _ = 4 ^ N * ((1 + ‖y‖) ^ N * ‖fderiv ℝ g y‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hb y).trans (le_add_of_nonneg_of_le zero_le_one (le_abs_self _))) (by positivity)

/-- Weighted first difference for any real normed target. This will also
be applied to the continuous-linear-map-valued derivative. -/
theorem schwartz_first_difference (g : 𝓢(Point k, F)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N * ‖g (x + h) - g x‖ ≤ A * ‖h‖ := by
  obtain ⟨A, hA, hbound⟩ := schwartz_weighted_fderiv g N
  refine ⟨A, hA, ?_⟩
  intro x h hh
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hw : 0 < (1 + gauge x) ^ N := by positivity
  have hd (y) (hy : y ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ g y‖ ≤ A / (1 + gauge x) ^ N := by
    rw [le_div_iff₀ hw, mul_comm]
    exact hbound x y ((dist_comm x y).trans_le (Metric.mem_closedBall.mp hy))
  have hx : x ∈ Metric.closedBall x (1 : ℝ) := Metric.mem_closedBall_self zero_le_one
  have hy : x + h ∈ Metric.closedBall x (1 : ℝ) := by
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => g.differentiableAt) hd hx hy
  rw [add_sub_cancel_left] at hmv
  exact (mul_le_mul_of_nonneg_left hmv hw.le).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ hw.ne'])

/-- On a ball of radius ‖h‖, the derivative differs from its value at the
center by O(‖h‖) in the weighted norm. Subtract this fixed linear map in
the mean value estimate to gain a second factor of ‖h‖. -/
theorem schwartz_taylor_remainder (g : 𝓢(Point k, F)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N * ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ A * ‖h‖ ^ 2 := by
  obtain ⟨A, hA, hbound⟩ :=
    schwartz_first_difference (SchwartzMap.fderivCLM ℝ (Point k) F g) N
  refine ⟨A, hA, ?_⟩
  intro x h hh
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hw : 0 < (1 + gauge x) ^ N := by positivity
  have hd (y) (hy : y ∈ Metric.closedBall x ‖h‖) :
      ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ A * ‖h‖ / (1 + gauge x) ^ N := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hloc := hbound x (y - x) (hy.trans hh)
    rw [add_sub_cancel, SchwartzMap.fderivCLM_apply, SchwartzMap.fderivCLM_apply] at hloc
    rw [le_div_iff₀ hw, mul_comm]
    exact hloc.trans (mul_le_mul_of_nonneg_left hy hA.le)
  have hx : x ∈ Metric.closedBall x ‖h‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hy : x + h ∈ Metric.closedBall x ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => g.differentiableAt) hd hx hy
  rw [add_sub_cancel_left] at hmv
  refine (mul_le_mul_of_nonneg_left hmv hw.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hw.ne', mul_assoc, sq]

/-- The two linear terms cancel in the centered second difference. -/
theorem schwartz_second_difference (g : 𝓢(Point k, ℂ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N * ‖g (x + h) - 2 * g x + g (x - h)‖ ≤ A * ‖h‖ ^ 2 := by
  obtain ⟨A, hA, hrem⟩ := schwartz_taylor_remainder g N
  refine ⟨2 * A, by positivity, ?_⟩
  intro x h hh
  have hp := hrem x h hh
  have hm := hrem x (-h) (by rwa [norm_neg])
  rw [norm_neg] at hm
  have he : g (x + h) - 2 * g x + g (x - h) =
      (g (x + h) - g x - fderiv ℝ g x h) + (g (x + -h) - g x - fderiv ℝ g x (-h)) := by
    rw [map_neg, ← sub_eq_add_neg x h]
    ring
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add, mul_assoc, two_mul]
  exact add_le_add hp hm

end Parabolic
