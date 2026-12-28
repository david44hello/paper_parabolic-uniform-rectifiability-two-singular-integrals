-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {k : ℕ} {r : ℝ}

/-- Absorb the scale factor into the translated weight. -/
theorem scaled_weight_eq (N : ℕ) (p q : Point k) (hr : 0 < r) :
    r ^ (-(N : ℝ)) * (1 + gauge (scale r⁻¹ (par p q))) ^ (-(N : ℝ)) =
      (r + gauge (par p q)) ^ (-(N : ℝ)) := by
  rw [← Real.mul_rpow hr.le (add_nonneg zero_le_one (gauge_nonneg _)),
    gauge_scale (inv_pos.mpr hr), mul_add, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

theorem scaled_weight_bound (N : ℕ) (p q : Point k) (hr : 1 ≤ r) :
    r ^ (-(N : ℝ)) * (1 + gauge (scale r⁻¹ (par p q))) ^ (-(N : ℝ)) ≤
      (1 + gauge p) ^ N * (1 + gauge q) ^ (-(N : ℝ)) := by
  have hp := gauge_nonneg p
  have hq := gauge_nonneg q
  have hd := gauge_nonneg (par p q)
  have hr' := zero_lt_one.trans_le hr
  have htri := par_triangle q p 0
  rw [gauge_par_comm q p, show par q 0 = q from sub_zero q,
    show par p 0 = p from sub_zero p] at htri
  have hbase : 1 + gauge q ≤ (r + gauge (par p q)) * (1 + gauge p) := by
    calc
      _ ≤ (1 + gauge (par p q)) * (1 + gauge p) := by
        linarith only [htri, mul_nonneg hd hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left hr _) (by positivity)
  rw [scaled_weight_eq N p q hr', Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase N

theorem tendsto_scaled_weight (N : ℕ) (hN : 0 < N) (p q : Point k) :
    Tendsto (fun r : ℝ => r ^ (-(N : ℝ)) *
      (1 + gauge (scale r⁻¹ (par p q))) ^ (-(N : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r + gauge (par p q)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (gauge_nonneg _)) tendsto_id
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ((tendsto_rpow_neg_atTop hn).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_weight_eq N p q hr).symm

/-- The translated weights are dominated for r ≥ 1 by a fixed multiple
of the original integrable weight, and tend pointwise to zero. -/
theorem weighted_error_limit {v : Point k → ℝ} (N : ℕ) (hN : 0 < N)
    (hv : Integrable (fun q => |v q| * (1 + gauge q) ^ (-(N : ℝ))) volume)
    (p : Point k) (D : ℝ) (hD : 0 < D) (F : ℝ → Point k → ℂ)
    (hm : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) volume)
    (hb : ∀ᶠ r in atTop, ∀ q, ‖F r q‖ ≤ |v q| * D *
      (r ^ (-(N : ℝ)) * (1 + gauge (scale r⁻¹ (par p q))) ^ (-(N : ℝ)))) :
    Tendsto (fun r => ∫ q, F r q) atTop (𝓝 0) := by
  let bound (q : Point k) :=
    (D * (1 + gauge p) ^ N) * (|v q| * (1 + gauge q) ^ (-(N : ℝ)))
  have hi : Integrable bound volume := hv.const_mul _
  have hdom : ∀ᶠ r in atTop, ∀ᵐ q ∂volume, ‖F r q‖ ≤ bound q := by
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with r hr hr₁
    refine Eventually.of_forall fun q => (hr q).trans ?_
    refine (mul_le_mul_of_nonneg_left (scaled_weight_bound N p q hr₁)
      (mul_nonneg (abs_nonneg _) hD.le)).trans_eq ?_
    unfold bound
    ring
  have hlim (q : Point k) : Tendsto (fun r => F r q) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hr => hr q) ?_
    simpa only [mul_zero] using (tendsto_scaled_weight N hN p q).const_mul (|v q| * D)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℂ)) bound hm hdom hi (Eventually.of_forall hlim)

end Parabolic
