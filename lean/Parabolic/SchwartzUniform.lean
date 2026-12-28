-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit

@[expose] public section
open Filter
open scoped Topology SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ}

section NormedTarget

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : 𝓢(Point k, F)} {u : ℕ → 𝓢(Point k, F)}

/-- A finite supremum of continuous Schwartz seminorms is bounded along
the entire sequence. The center of the weight may move by one unit. -/
theorem schwartz_derivative_uniform (hu : Tendsto u atTop (𝓝 ψ)) (N m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x y : Point k, dist x y ≤ 1 →
      (1 + gauge x) ^ N * ‖iteratedFDeriv ℝ m (u i) y‖ ≤ A := by
  let S := Finset.Iic (N, m)
  let P := S.sup (schwartzSeminormFamily ℝ (Point k) F)
  have hP : Continuous (P : 𝓢(Point k, F) → ℝ) :=
    (schwartz_withSeminorms ℝ (Point k) F).continuous_finsetSup_seminorm S
  obtain ⟨B, hB⟩ := ((hP.tendsto ψ).comp hu).bddAbove_range
  have hb (i : ℕ) : P (u i) ≤ B := hB (Set.mem_range_self i)
  refine ⟨4 ^ N * (2 ^ N * (1 + |B|)), by positivity, ?_⟩
  intro i x y hxy
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hlocal : (1 + ‖y‖) ^ N * ‖iteratedFDeriv ℝ m (u i) y‖ ≤ 2 ^ N * P (u i) :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, m)) le_rfl le_rfl (u i) y
  calc
    _ ≤ (4 * (1 + ‖y‖)) ^ N * ‖iteratedFDeriv ℝ m (u i) y‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (schwartz_gauge_weight_le hxy) N) (norm_nonneg _)
    _ = 4 ^ N * ((1 + ‖y‖) ^ N * ‖iteratedFDeriv ℝ m (u i) y‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hlocal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (hb i).trans (le_add_of_nonneg_of_le zero_le_one (le_abs_self _))

/-- The value estimate has the same weight as schwartz_decay. -/
theorem schwartz_decay_uniform (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x : Point k, ‖u i x‖ ≤ A * (1 + gauge x) ^ (-(N : ℝ)) := by
  obtain ⟨A, hA, hd⟩ := schwartz_derivative_uniform hu N 0
  refine ⟨A, hA, ?_⟩
  intro i x
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have h := hd i x x (by simp)
  rw [norm_iteratedFDeriv_zero] at h
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- Uniform first differences, also applicable to a sequence of derivatives. -/
theorem schwartz_first_uniform (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N * ‖u i (x + h) - u i x‖ ≤ A * ‖h‖ := by
  obtain ⟨A, hA, hd⟩ := schwartz_derivative_uniform hu N 1
  refine ⟨A, hA, ?_⟩
  intro i x h hh
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hw : 0 < (1 + gauge x) ^ N := by positivity
  have hb (y) (hy : y ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ (u i) y‖ ≤ A / (1 + gauge x) ^ N := by
    rw [le_div_iff₀ hw, mul_comm, ← norm_iteratedFDeriv_one]
    exact hd i x y ((dist_comm x y).trans_le (Metric.mem_closedBall.mp hy))
  have hx : x ∈ Metric.closedBall x (1 : ℝ) := Metric.mem_closedBall_self zero_le_one
  have hy : x + h ∈ Metric.closedBall x (1 : ℝ) := by
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (u i).differentiableAt) hb hx hy
  rw [add_sub_cancel_left] at hmv
  exact (mul_le_mul_of_nonneg_left hmv hw.le).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ hw.ne'])

end NormedTarget

variable {ψ : 𝓢(Point k, ℂ)} {u : ℕ → 𝓢(Point k, ℂ)}

/-- Continuity of differentiation in Schwartz space gives one first-difference
bound for the derivatives. Subtracting the derivative at x in the mean value
inequality then gives a uniform quadratic remainder. -/
theorem schwartz_taylor_uniform (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N *
        ‖u i (x + h) - u i x - fderiv ℝ (u i) x h‖ ≤ A * ‖h‖ ^ 2 := by
  let D := SchwartzMap.fderivCLM ℝ (Point k) ℂ
  have hD : Tendsto (fun i => D (u i)) atTop (𝓝 (D ψ)) :=
    (D.continuous.tendsto ψ).comp hu
  obtain ⟨A, hA, hbound⟩ := schwartz_first_uniform hD N
  refine ⟨A, hA, ?_⟩
  intro i x h hh
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hw : 0 < (1 + gauge x) ^ N := by positivity
  have hd (y) (hy : y ∈ Metric.closedBall x ‖h‖) :
      ‖fderiv ℝ (u i) y - fderiv ℝ (u i) x‖ ≤ A * ‖h‖ / (1 + gauge x) ^ N := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hloc := hbound i x (y - x) (hy.trans hh)
    simp only [D, add_sub_cancel, SchwartzMap.fderivCLM_apply] at hloc
    rw [le_div_iff₀ hw, mul_comm]
    exact hloc.trans (mul_le_mul_of_nonneg_left hy hA.le)
  have hx : x ∈ Metric.closedBall x ‖h‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hy : x + h ∈ Metric.closedBall x ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ _ => (u i).differentiableAt) hd hx hy
  rw [add_sub_cancel_left] at hmv
  refine (mul_le_mul_of_nonneg_left hmv hw.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hw.ne', mul_assoc, sq]

/-- Uniform rapid decay of centered second differences at increments of
ordinary norm at most one. -/
theorem schwartz_second_uniform (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N * ‖u i (x + h) - 2 * u i x + u i (x - h)‖ ≤ A * ‖h‖ ^ 2 := by
  obtain ⟨A, hA, hrem⟩ := schwartz_taylor_uniform hu N
  refine ⟨2 * A, by positivity, ?_⟩
  intro i x h hh
  have hp := hrem i x h hh
  have hm := hrem i x (-h) (by rwa [norm_neg])
  rw [norm_neg] at hm
  have he : u i (x + h) - 2 * u i x + u i (x - h) =
      (u i (x + h) - u i x - fderiv ℝ (u i) x h) +
      (u i (x + -h) - u i x - fderiv ℝ (u i) x (-h)) := by
    rw [map_neg, ← sub_eq_add_neg x h]
    ring
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add, mul_assoc, two_mul]
  exact add_le_add hp hm

theorem schwartz_second_uniform_sub (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x h : Point k, ‖h‖ ≤ 1 →
      (1 + gauge x) ^ N *
        ‖(u i - ψ) (x + h) - 2 * (u i - ψ) x + (u i - ψ) (x - h)‖ ≤ A * ‖h‖ ^ 2 :=
  schwartz_second_uniform (u := fun i => u i - ψ) (ψ := ψ - ψ)
    (hu.sub tendsto_const_nhds) N

theorem schwartz_decay_uniform_sub (hu : Tendsto u atTop (𝓝 ψ)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x : Point k,
      ‖(u i - ψ) x‖ ≤ A * (1 + gauge x) ^ (-(N : ℝ)) :=
  schwartz_decay_uniform (u := fun i => u i - ψ) (ψ := ψ - ψ)
    (hu.sub tendsto_const_nhds) N

end Parabolic
