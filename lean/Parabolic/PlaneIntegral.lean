-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

private lemma gauge_nonneg {n : ℕ} (p : Point n) : 0 ≤ gauge p := by
  unfold gauge
  exact Real.sqrt_nonneg _

private lemma gauge_smul_of_sq_eq_abs {n : ℕ} {r t : ℝ} (hr0 : 0 ≤ r) (hr2 : r ^ 2 = |t|)
    (y : Space n) :
    gauge (r • y, t) = r * gauge (y, (1 : ℝ)) := by
  have hr4 : r ^ 4 = t ^ 2 := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = |t| ^ 2 := by rw [hr2]
      _ = t ^ 2 := sq_abs t
  apply (pow_left_inj₀ (gauge_nonneg _) (mul_nonneg hr0 (gauge_nonneg _)) (by decide : 4 ≠ 0)).mp
  rw [gauge_fourth, mul_pow, gauge_fourth]
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, mul_pow, hr4]
  ring

private lemma rpow_scaling_factor (j : ℕ) (s t : ℝ) (ht : t ≠ 0) :
    Real.sqrt |t| ^ j * Real.sqrt |t| ^ (-s) = |t| ^ (((j : ℝ) - s) / 2) := by
  have habs : 0 < |t| := abs_pos.mpr ht
  have hr : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr habs
  calc
    Real.sqrt |t| ^ j * Real.sqrt |t| ^ (-s)
        = Real.sqrt |t| ^ (j : ℝ) * Real.sqrt |t| ^ (-s) := by rw [Real.rpow_natCast]
    _ = Real.sqrt |t| ^ ((j : ℝ) + -s) := by rw [← Real.rpow_add hr]
    _ = |t| ^ (((j : ℝ) - s) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg t)]
          congr 1
          ring

private lemma integral_comp_smul_space {j : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (f : Space j → ℝ) :
    (∫ y : Space j, f (r • y)) = (r ^ j)⁻¹ * ∫ x : Space j, f x := by
  rw [Measure.integral_comp_smul, smul_eq_mul]
  congr 1
  simp [abs_of_nonneg hr0]

/-- Change of variables in the spatial integral at nonzero time.
This identity alone does not assert integrability or positivity. -/
theorem primitive_plane_scaling {j : ℕ} (s t : ℝ) (ht : t ≠ 0) :
    (∫ x : Space j, t * gauge (x,t) ^ (-s)) =
    t * |t| ^ (((j : ℝ)-s)/2) * ∫ x : Space j, gauge (x,(1:ℝ)) ^ (-s) := by
  have habs : 0 < |t| := abs_pos.mpr ht
  have hr : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr habs
  have hr0 : 0 ≤ Real.sqrt |t| := le_of_lt hr
  have hr2 : Real.sqrt |t| ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
  have hrj_ne : Real.sqrt |t| ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hr)
  have hch : (∫ y : Space j, gauge (Real.sqrt |t| • y, t) ^ (-s)) =
      (Real.sqrt |t| ^ j)⁻¹ * ∫ x : Space j, gauge (x, t) ^ (-s) :=
    integral_comp_smul_space hr0 (fun x : Space j => gauge (x, t) ^ (-s))
  have hint_eq : (∫ x : Space j, gauge (x, t) ^ (-s)) =
      Real.sqrt |t| ^ j * ∫ y : Space j, gauge (Real.sqrt |t| • y, t) ^ (-s) := by
    rw [hch, ← mul_assoc, mul_inv_cancel₀ hrj_ne, one_mul]
  have hsub : (∫ y : Space j, gauge (Real.sqrt |t| • y, t) ^ (-s)) =
      Real.sqrt |t| ^ (-s) * ∫ y : Space j, gauge (y, (1 : ℝ)) ^ (-s) := by
    have hfun : (fun y : Space j => gauge (Real.sqrt |t| • y, t) ^ (-s)) =
        fun y : Space j => Real.sqrt |t| ^ (-s) * gauge (y, (1 : ℝ)) ^ (-s) := by
      funext y
      rw [gauge_smul_of_sq_eq_abs hr0 hr2 y, Real.mul_rpow hr0 (gauge_nonneg _)]
    rw [hfun, integral_const_mul]
  rw [integral_const_mul, hint_eq, hsub]
  calc
    t * (Real.sqrt |t| ^ j * (Real.sqrt |t| ^ (-s) * ∫ y : Space j, gauge (y, (1 : ℝ)) ^ (-s)))
        = t * (Real.sqrt |t| ^ j * Real.sqrt |t| ^ (-s)) *
            ∫ y : Space j, gauge (y, (1 : ℝ)) ^ (-s) := by ring
    _ = t * |t| ^ (((j : ℝ) - s) / 2) * ∫ x : Space j, gauge (x, (1 : ℝ)) ^ (-s) := by
          rw [rpow_scaling_factor j s t ht]
end Parabolic
