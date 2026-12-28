-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentMass

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic.TimeTent

def D (w : ℝ) (j : ℤ) (t : ℝ) : ℝ := hat w j t - hat w (j+1) t

def F (w : ℝ) (j : ℤ) (t : ℝ) : ℝ := ∫ u in (t-w)..t, hat w j u

variable {w : ℝ} {j : ℤ} {t : ℝ}

theorem hat_shift (hw : 0 < w) (j : ℤ) (t : ℝ) :
    hat w j (t-w) = hat w (j+1) t := by
  rw [hat, hat, sub_div, div_self hw.ne', Int.cast_add, Int.cast_one,
    show t/w - 1 - (j : ℝ) = t/w - ((j : ℝ) + 1) by ring]

/-- The two endpoints of the moving interval give consecutive hats. -/
theorem F_hasDerivAt (hw : 0 < w) (j : ℤ) (t : ℝ) :
    HasDerivAt (F w j) (D w j t) t := by
  let H := fun v : ℝ => ∫ u in (0:ℝ)..v, hat w j u
  have hc := hat_continuous hw j
  have hd (v : ℝ) : HasDerivAt H (hat w j v) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : F w j = H - (H ∘ fun v => v-w) := by
    funext v
    exact (intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 v) (hc.intervalIntegrable 0 (v-w))).symm
  have hl := (hd (t-w)).comp t ((hasDerivAt_id' t).sub_const w)
  rw [mul_one, hat_shift hw] at hl
  rw [he, D]
  exact (hd t).sub hl

theorem F_continuous (hw : 0 < w) (j : ℤ) : Continuous (F w j) :=
  continuous_iff_continuousAt.mpr fun t => (F_hasDerivAt hw j t).continuousAt

theorem D_continuous (hw : 0 < w) (j : ℤ) : Continuous (D w j) :=
  (hat_continuous hw j).sub (hat_continuous hw (j+1))

/-- At distance at least 2w the original hat vanishes throughout the
closed integration interval, including both endpoints. -/
theorem hat_zero_on_interval (hw : 0 < w) (hfar : 2*w ≤ |t - (j : ℝ)*w|)
    {u : ℝ} (hu : u ∈ Icc (t-w) t) : hat w j u = 0 := by
  by_contra hn
  have hpos := (hat_pos_iff hw).mp (lt_of_le_of_ne (hat_nonneg hw j u) (Ne.symm hn))
  have htu : |t-u| ≤ w := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith only [hu.1]
  have hlt : |t - (j : ℝ)*w| < 2*w := calc
    _ = |(t-u) + (u - (j : ℝ)*w)| := by rw [sub_add_sub_cancel]
    _ ≤ |t-u| + |u - (j : ℝ)*w| := abs_add_le _ _
    _ < _ := by linarith
  exact hlt.not_ge hfar

theorem F_zero (hw : 0 < w) (hfar : 2*w ≤ |t - (j : ℝ)*w|) : F w j t = 0 := by
  have he : EqOn (hat w j) (fun _ => 0) (uIcc (t-w) t) := by
    rw [uIcc_of_le (sub_le_self t hw.le)]
    exact fun _ hu => hat_zero_on_interval hw hfar hu
  rw [F, intervalIntegral.integral_congr he]
  simp

theorem D_zero (hw : 0 < w) (hfar : 2*w ≤ |t - (j : ℝ)*w|) : D w j t = 0 := by
  have h := sub_le_self t hw.le
  rw [D, ← hat_shift hw, hat_zero_on_interval hw hfar (right_mem_Icc.mpr h),
    hat_zero_on_interval hw hfar (left_mem_Icc.mpr h), sub_self]

theorem F_D_zero (hw : 0 < w) (hfar : 2*w ≤ |t - (j : ℝ)*w|) :
    F w j t = 0 ∧ D w j t = 0 :=
  ⟨F_zero hw hfar, D_zero hw hfar⟩

theorem F_bound (hw : 0 < w) (j : ℤ) (t : ℝ) : |F w j t| ≤ w := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t-w) (b := t) (f := hat w j) (C := 1) (fun u _ => by
      rw [Real.norm_of_nonneg (hat_nonneg hw j u)]
      exact hat_le_one hw j u)
  simpa only [F, Real.norm_eq_abs, sub_sub_cancel, one_mul, abs_of_pos hw] using h

theorem D_le_one (hw : 0 < w) (j : ℤ) (t : ℝ) : |D w j t| ≤ 1 := by
  rw [D, abs_le]
  constructor
  · linarith only [hat_nonneg hw j t, hat_le_one hw (j+1) t]
  · linarith only [hat_le_one hw j t, hat_nonneg hw (j+1) t]

theorem D_bound (hw : 0 < w) (j : ℤ) (t : ℝ) : |D w j t| ≤ 2 :=
  (D_le_one hw j t).trans one_le_two

theorem F_lip (hw : 0 < w) (j : ℤ) (t v : ℝ) :
    |F w j t - F w j v| ≤ 2 * |t-v| := by
  have hd (x : ℝ) : ‖D w j x‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact D_bound hw j x
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F w j) (f' := D w j) (fun x _ => (F_hasDerivAt hw j x).hasDerivWithinAt)
      (fun x _ => hd x) (mem_univ v) (mem_univ t)

theorem D_lip (hw : 0 < w) (j : ℤ) (t v : ℝ) :
    |D w j t - D w j v| ≤ 2 * |t-v| / w := by
  rw [D, D, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (hat_lip hw j t v) (hat_lip hw (j+1) t v)).trans_eq ?_)
  rw [← add_div, two_mul]

theorem integral_D (ν : Measure ℝ) [IsFiniteMeasure ν] (hw : 0 < w) (j : ℤ) :
    (∫ t, D w j t ∂ν) = mass ν w j - mass ν w (j+1) :=
  integral_sub (hat_integrable ν hw j) (hat_integrable ν hw (j+1))

end Parabolic.TimeTent
