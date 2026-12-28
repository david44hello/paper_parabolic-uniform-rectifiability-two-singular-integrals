-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Filter
open scoped SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ}

/-- Control the gauge by the ordinary product norm, allowing for small times. -/
private theorem schwartz_gauge_le (x : Point k) :
    1 + gauge x ≤ 4 * max 1 ‖x‖ := by
  let M := max 1 ‖x‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hnorm : ‖x‖ ≤ M := le_max_right _ _
  rw [Prod.norm_def, max_le_iff] at hnorm
  have hx := pow_le_pow_left₀ (norm_nonneg _) hnorm.1 4
  have ht := pow_le_pow_left₀ (norm_nonneg _) hnorm.2 2
  rw [Real.norm_eq_abs, sq_abs] at ht
  have hg : gauge x ≤ 3 * M := by
    apply (pow_le_pow_iff_left₀ (show 0 ≤ gauge x from Real.sqrt_nonneg _)
      (show 0 ≤ 3 * M by positivity) (by decide : 4 ≠ 0)).mp
    rw [gauge_fourth]
    have h24 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
    linarith [sq_nonneg M]
  change 1 + gauge x ≤ 4 * M
  linarith

/-- The same majorant gives both pointwise decay and integrable moments. -/
private theorem schwartz_weight_le (g : 𝓢(Point k, ℂ)) (N : ℕ) (x : Point k) :
    ‖g x‖ * (1 + gauge x)^N ≤ 4^N * (‖g x‖ + ‖x‖^N * ‖g x‖) := by
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  have hm : (max 1 ‖x‖)^N ≤ 1 + ‖x‖^N := by
    rcases le_total 1 ‖x‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ‖g x‖ * (4 * max 1 ‖x‖)^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (schwartz_gauge_le x) N)
        (norm_nonneg _)
    _ ≤ ‖g x‖ * (4^N * (1 + ‖x‖^N)) := by rw [mul_pow]; gcongr
    _ = _ := by ring

theorem schwartz_decay (g : 𝓢(Point k, ℂ)) (N : ℕ) :
    ∃ A > (0 : ℝ), ∀ x : Point k, ‖g x‖ ≤ A * (1 + gauge x)^(-(N : ℝ)) := by
  let C := (4 : ℝ)^N * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ N 0 g)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (schwartz_weight_le g N x).trans (le_trans ?_ (le_max_right _ _))
  exact mul_le_mul_of_nonneg_left (add_le_add (g.norm_le_seminorm ℝ x)
    (g.norm_pow_mul_le_seminorm ℝ N x)) (by positivity)

theorem schwartz_bound (g : 𝓢(Point k, ℂ)) :
    ∃ A > (0 : ℝ), ∀ x : Point k, ‖g x‖ ≤ A := by
  simpa using schwartz_decay g 0

theorem schwartz_integrable_weight (g : 𝓢(Point k, ℂ)) (N : ℕ) :
    Integrable (fun x => ‖g x‖ * (1 + gauge x)^N) volume := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hi : Integrable (fun x => ‖g x‖ + ‖x‖^N * ‖g x‖) volume :=
    g.integrable.norm.add (g.integrable_pow_mul volume N)
  have hc : Continuous (fun x => ‖g x‖ * (1 + gauge x)^N) :=
    g.continuous.norm.mul ((continuous_const.add continuous_gauge).pow N)
  refine (hi.const_mul ((4:ℝ)^N)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have hg : 0 ≤ gauge x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  exact schwartz_weight_le g N x

end Parabolic
