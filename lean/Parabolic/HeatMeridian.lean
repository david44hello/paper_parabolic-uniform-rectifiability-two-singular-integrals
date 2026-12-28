-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSmooth
public import Parabolic.CaoComponents
public import Parabolic.AnnularScale

@[expose] public section
open scoped ContDiff
noncomputable section
namespace Parabolic.Meridian

def H (s t : ℝ) : ℝ :=
  if t = 0 then 0 else |t| ^ (-(s + 1) / 2) * Real.exp (-1 / (4 * |t|))

def A (s t : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (1 + 16 * t ^ 2)) ^ (s + 3))⁻¹

def h (y : ℝ) : ℝ := Real.exp (-y / 4)

def a (s y : ℝ) : ℝ := y / Real.sqrt (Real.sqrt (y ^ 2 + 16)) ^ (s + 3)

variable {d : ℕ}

private theorem heat_unit (s : ℝ) {x : Space d} (hx : ‖x‖ = 1) (t : ℝ) :
    heat s (x, t) = H s t := by
  simp [heat, H, hx]

/-- The unit spatial slice avoids the singularity, including at time zero. -/
theorem contDiff_H (s : ℝ) : ContDiff ℝ ∞ (H s) := by
  let e : Space 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have heq : H s = fun t => heat s (e, t) := funext fun t => (heat_unit s he t).symm
  rw [heq]
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hn : (e, t) ≠ (0 : Point 1) := by
    intro hz
    have h0 : e = 0 := congrArg Prod.fst hz
    simp [h0] at he
  have hc : ContDiffAt ℝ ∞ (fun u : ℝ => (e, u)) t :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (contDiffAt_heat s hn).comp t hc

private theorem contDiff_inv_power (s : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, 0 < f t) :
    ContDiff ℝ ∞ (fun t => (Real.sqrt (Real.sqrt (f t)) ^ (s + 3))⁻¹) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h₁ := Real.sqrt_pos.mpr (hp t)
  have h₂ := Real.sqrt_pos.mpr h₁
  have hg := (hf.contDiffAt.sqrt (hp t).ne').sqrt h₁.ne'
  exact (hg.rpow_const_of_ne h₂.ne').inv (Real.rpow_pos_of_pos h₂ (s + 3)).ne'

theorem contDiff_A (s : ℝ) : ContDiff ℝ ∞ (A s) :=
  contDiff_inv_power s (f := fun t => 1 + 16 * t ^ 2) (by fun_prop) (by intro t; positivity)

theorem contDiff_h : ContDiff ℝ ∞ h := by
  unfold h
  fun_prop

theorem contDiff_a (s : ℝ) : ContDiff ℝ ∞ (a s) := by
  unfold a
  simp only [div_eq_mul_inv]
  exact contDiff_id.mul (contDiff_inv_power s (f := fun y => y ^ 2 + 16)
    (by fun_prop) (by intro y; positivity))

theorem even_H (s : ℝ) : Function.Even (H s) := by
  intro t
  simp [H]

theorem even_A (s : ℝ) : Function.Even (A s) := by
  intro t
  simp [A]

theorem H_eq_h (s : ℝ) {t : ℝ} (ht : 0 < t) :
    H s t = t ^ (-(s + 1) / 2) * h (1 / t) := by
  rw [H, ite_eq_right ht.ne', abs_of_pos ht, h, show -1 / (4 * t) = -(1 / t) / 4 by ring]

theorem A_eq_a (s : ℝ) {t : ℝ} (ht : 0 < t) :
    A s t = t ^ (-(s + 1) / 2) * a s (1 / t) := by
  have hs : Real.sqrt (Real.sqrt ((1 / t) ^ 2 + 16)) =
      Real.sqrt (Real.sqrt (1 + 16 * t ^ 2)) / Real.sqrt t := by
    rw [show (1 / t) ^ 2 + 16 = (1 + 16 * t ^ 2) / t ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, Real.sqrt_div (by positivity)]
  have hp : t ^ (-(s + 1) / 2) * Real.sqrt t ^ (s + 3) = t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
      show -(s + 1) / 2 + 1 / 2 * (s + 3) = 1 by ring, Real.rpow_one]
  rw [A, a, hs, Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div,
    one_div, ← mul_div_assoc, mul_left_comm, hp, inv_mul_cancel₀ ht.ne', one_div]

private theorem unit_scale {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    ∃ u : Space d, ‖u‖ = 1 ∧ scale ‖x‖ (u, t / ‖x‖ ^ 2) = (x, t) := by
  have hx' := (norm_pos_iff.mpr hx).ne'
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx']
  · simp only [scale, smul_inv_smul₀ hx', mul_div_cancel₀ t (pow_ne_zero 2 hx')]

theorem heat_eq_H (s : ℝ) {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    heat s (x, t) = ‖x‖ ^ (-(s + 1)) * H s (t / ‖x‖ ^ 2) := by
  obtain ⟨u, hu, hs⟩ := unit_scale hx t
  have hscale := heat_scale s (norm_pos_iff.mpr hx) (u, t / ‖x‖ ^ 2)
  rw [hs, heat_unit s hu] at hscale
  exact hscale

theorem evenHeat_eq_H (s : ℝ) (i : Fin d) {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    evenHeat s (x, t) i = (‖x‖ ^ (-(s + 1)) * H s (t / ‖x‖ ^ 2)) * x i := by
  rw [evenHeat, heat_eq_H s hx, PiLp.smul_apply, smul_eq_mul]

theorem caoA_eq_A (s : ℝ) (i : Fin d) {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    caoA s (x, t) i = (‖x‖ ^ (-(s + 1)) * A s (t / ‖x‖ ^ 2)) * x i := by
  obtain ⟨u, hu, hs⟩ := unit_scale hx t
  have hr := norm_pos_iff.mpr hx
  have hg := gauge_scale hr (u, t / ‖x‖ ^ 2)
  rw [hs] at hg
  have hgu : 0 ≤ gauge (u, t / ‖x‖ ^ 2) := Real.sqrt_nonneg _
  have hpow : ‖x‖ ^ 2 / ‖x‖ ^ (s + 3) = ‖x‖ ^ (-(s + 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hr, show 2 - (s + 3) = -(s + 1) by ring]
  rw [caoA, PiLp.smul_apply, smul_eq_mul, hg, Real.mul_rpow hr.le hgu,
    div_mul_eq_div_div, hpow, div_eq_mul_inv]
  simp only [gauge, hu, one_pow, A]

end Parabolic.Meridian
