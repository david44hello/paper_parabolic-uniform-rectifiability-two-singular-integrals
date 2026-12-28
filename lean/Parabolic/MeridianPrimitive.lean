-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Parabolic.Meridian

/-- Primitive vanishing at the origin. -/
def primitive (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, g u

theorem primitive_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (primitive g) (g t) t :=
  (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem primitive_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (primitive g) := by
  have hd := primitive_hasDerivAt hg.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
  rwa [show deriv (primitive g) = g from funext fun t => (hd t).deriv]

theorem primitive_odd {g : ℝ → ℝ} (hg : ∀ t, g (-t) = g t) (t : ℝ) :
    primitive g (-t) = -primitive g t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) g
  simp only [hg, neg_zero] at h
  unfold primitive
  rw [intervalIntegral.integral_symm, ← h]

private theorem tail_deriv {k : ℕ} {g f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ t : ℝ, 0 < t → g t = t ^ (-((k : ℝ) + 3) / 2) * f (1 / t))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ =>
      -2 * ∫ v in (0 : ℝ)..u ^ (-(1 : ℝ) / 2), v ^ k * f (v ^ 2)) (g t) t := by
  have hF : Continuous (fun v : ℝ => v ^ k * f (v ^ 2)) := by fun_prop
  have hd := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')
  have hi := (primitive_hasDerivAt hF (t ^ (-(1 : ℝ) / 2))).comp t hd
  refine (hi.const_mul (-2)).congr_deriv ?_
  have hs : (t ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / t := by
    rw [neg_div, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, inv_pow,
      Real.sq_sqrt ht.le, one_div]
  rw [hp t ht, hs, ← Real.rpow_mul_natCast ht.le]
  rw [show -((k : ℝ) + 3) / 2 = -(1 : ℝ) / 2 * k + (-(1 : ℝ) / 2 - 1) by ring,
    Real.rpow_add ht]
  ring

/-- Cancellation at one identifies the primitive with the positive-side tail. -/
theorem primitive_eq {k : ℕ} {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hp : ∀ t : ℝ, 0 < t → g t = t ^ (-((k : ℝ) + 3) / 2) * f (1 / t))
    (hc : (∫ u in (0 : ℝ)..1, g u) + 2 * (∫ v in (0 : ℝ)..1, v ^ k * f (v ^ 2)) = 0)
    (t : ℝ) (ht : 0 < t) :
    primitive g t = -2 * ∫ v in (0 : ℝ)..(Real.sqrt t)⁻¹, v ^ k * f (v ^ 2) := by
  let H (u : ℝ) := -2 * ∫ v in (0 : ℝ)..u ^ (-(1 : ℝ) / 2), v ^ k * f (v ^ 2)
  have h1 : (∫ u in (0 : ℝ)..1, g u) = H 1 := by
    simp only [H, Real.one_rpow]
    linarith
  have hder : ∀ u ∈ uIcc 1 t, HasDerivAt H (g u) u := by
    intro u hu
    exact tail_deriv hf hp (lt_of_lt_of_le (lt_min one_pos ht) hu.1)
  have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hg.intervalIntegrable 1 t)
  have he : primitive g t = H t := by
    unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 1)
      (hg.intervalIntegrable 1 t), h1, hdiff, add_sub_cancel]
  rw [he]
  unfold H
  rw [neg_div, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

theorem exists_primitive {k : ℕ} {g f : ℝ → ℝ}
    (hgs : ContDiff ℝ ∞ g) (hfs : ContDiff ℝ ∞ f) (hg : ∀ t, g (-t) = g t)
    (hp : ∀ t : ℝ, 0 < t → g t = t ^ (-((k : ℝ) + 3) / 2) * f (1 / t))
    (hc : (∫ u in (0 : ℝ)..1, g u) + 2 * (∫ v in (0 : ℝ)..1, v ^ k * f (v ^ 2)) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t, HasDerivAt P (g t) t) ∧
      (∀ t, P (-t) = -P t) ∧ ∀ t : ℝ, 0 < t →
        P t = -2 * ∫ v in (0 : ℝ)..(Real.sqrt t)⁻¹, v ^ k * f (v ^ 2) :=
  ⟨primitive g, primitive_contDiff hgs, primitive_hasDerivAt hgs.continuous,
    primitive_odd hg, primitive_eq hgs.continuous hfs.continuous hp hc⟩

/-- Linear substitution in the meridian integral, including a zero upper limit. -/
theorem integral_rescale (k : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    (∫ v in (0 : ℝ)..u, v ^ k * f (v ^ 2)) =
      u ^ (k + 1) * ∫ v in (0 : ℝ)..1, v ^ k * f (v ^ 2 * u ^ 2) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun v : ℝ => v ^ k * f (v ^ 2)) u
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  have hsub (v : ℝ) : (u * v) ^ k * f ((u * v) ^ 2) =
      u ^ k * (v ^ k * f (v ^ 2 * u ^ 2)) := by
    rw [mul_pow, mul_pow, mul_comm (u ^ 2), mul_assoc]
  simp_rw [← h, hsub]
  rw [intervalIntegral.integral_const_mul, pow_succ]
  ring

/-- Rescale the positive-side formula to a fixed interval. -/
theorem primitive_rescale {k : ℕ} {P f : ℝ → ℝ}
    (hP : ∀ t : ℝ, 0 < t →
      P t = -2 * ∫ v in (0 : ℝ)..(Real.sqrt t)⁻¹, v ^ k * f (v ^ 2))
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    r ^ (-((k : ℝ) + 1)) * P (x / r ^ 2) =
      -2 * (Real.sqrt x)⁻¹ ^ (k + 1) *
        ∫ v in (0 : ℝ)..1, v ^ k * f (v ^ 2 * (r ^ 2 / x)) := by
  have hu : (Real.sqrt (x / r ^ 2))⁻¹ = r * (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_div hx.le, Real.sqrt_sq hr.le, inv_div, div_eq_mul_inv]
  have hs : (r * (Real.sqrt x)⁻¹) ^ 2 = r ^ 2 / x := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hx.le, div_eq_mul_inv]
  have hrpow : r ^ (-((k : ℝ) + 1)) = (r ^ (k + 1))⁻¹ := by
    rw [Real.rpow_neg hr.le, ← Real.rpow_natCast r (k + 1), Nat.cast_add, Nat.cast_one]
  rw [hP _ (div_pos hx (pow_pos hr 2)), hu, integral_rescale, hs, hrpow, mul_pow]
  have hn : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [mul_left_comm (r ^ (k + 1))⁻¹ (-2 : ℝ), mul_assoc (r ^ (k + 1)),
    inv_mul_cancel_left₀ hn, ← mul_assoc]

end Parabolic.Meridian
