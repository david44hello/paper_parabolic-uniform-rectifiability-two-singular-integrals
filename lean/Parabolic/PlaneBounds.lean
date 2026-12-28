-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PlaneIntegral
public import Parabolic.Maximal
public import Parabolic.ScalarDerivative

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic
variable {j : ℕ} {s t : ℝ}

theorem gauge_positive_time (x : Space j) (ht : t ≠ 0) : 0 < gauge (x,t) := by
  unfold gauge
  dsimp
  positivity

theorem time_lower_gauge {b : ℝ} (hb : 0 < b) (ht : b ≤ |t|) (x : Space j) :
    2 * Real.sqrt b ≤ gauge (x,t) := by
  apply le_of_sq_le_sq _ (show 0 ≤ gauge (x,t) from Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt hb.le]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, show (2:ℕ)*2 = 4 by decide, gauge_fourth]
  have h := pow_le_pow_left₀ hb.le ht 2
  rw [sq_abs] at h
  dsimp
  nlinarith [show 0 ≤ ‖x‖ ^ 4 by positivity]

/-- Uniform integrable majorant for the primitive's spatial factor away from time zero. -/
theorem gauge_envelope (hs : 0 < s) {b : ℝ} (hb : 0 < b) (ht : b ≤ |t|) (x : Space j) :
    gauge (x,t) ^ (-s) ≤ (1 + (2 * Real.sqrt b)⁻¹) ^ s * (1 + ‖x‖) ^ (-s) := by
  let A := 1 + (2 * Real.sqrt b)⁻¹
  have ha : 0 < A := by unfold A; positivity
  have h : 1 + ‖x‖ ≤ A * gauge (x,t) := by
    have h₁ : 1 ≤ (2 * Real.sqrt b)⁻¹ * gauge (x,t) :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using time_lower_gauge hb ht x)
    have h₂ : ‖x‖ ≤ gauge (x,t) := spatial_le_gauge (x,t)
    unfold A
    linarith
  have h' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖) h (neg_nonpos.mpr hs.le)
  rw [Real.mul_rpow ha.le (show 0 ≤ gauge (x,t) from Real.sqrt_nonneg _), Real.rpow_neg ha.le] at h'
  exact (inv_mul_le_iff₀ (by positivity : 0 < A^s)).mp h'

theorem plane_integrable (hs : (j : ℝ) < s) (ht : t ≠ 0) :
    Integrable (fun x : Space j => gauge (x,t) ^ (-s)) volume := by
  have hp : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg j) hs
  have hi := integrable_one_add_norm (E := Space j) (μ := volume) (r := s) (by simpa [Space] using hs)
  apply (hi.const_mul ((1 + (2 * Real.sqrt |t|)⁻¹) ^ s)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (measurable_gauge.comp (measurable_id.prodMk measurable_const)).pow_const _
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (gauge_positive_time x ht).le (-s))]
    exact gauge_envelope hp (abs_pos.mpr ht) le_rfl x

theorem plane_constant_pos (hs : (j : ℝ) < s) :
    0 < ∫ x : Space j, gauge (x,(1:ℝ)) ^ (-s) := by
  have hpos (x : Space j) : 0 < gauge (x, (1:ℝ)) ^ (-s) :=
    Real.rpow_pos_of_pos (gauge_positive_time x one_ne_zero) _
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) (plane_integrable hs one_ne_zero)]
  have h : Function.support (fun x : Space j => gauge (x,(1:ℝ)) ^ (-s)) = univ :=
    eq_univ_of_forall fun x => (hpos x).ne'
  rw [h]
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem scalar_size (hs : 0 < s) (x : Space j) (ht : t ≠ 0) :
    ‖scalar s (x,t)‖ ≤ (1+s/2) * gauge (x,t) ^ (-s) := by
  have hg := gauge_positive_time x ht
  have hfrac : 8*s*t^2 / gauge (x,t)^4 ≤ s/2 := by
    rw [div_le_iff₀ (by positivity), gauge_fourth]
    dsimp
    linarith [show 0 ≤ s*‖x‖^4 by positivity]
  have hpos : 0 ≤ 8*s*t^2 / gauge (x,t)^4 := by positivity
  have hb : |1 - 8*s*t^2 / gauge (x,t)^4| ≤ 1 + s/2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [scalar, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hg.le (-s)), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hg.le _)

/-- Differentiation in time under the entire plane integral. The neighborhood
of t excludes zero. The majorant is integrable precisely in the range j < s. -/
theorem plane_hasDerivAt (hs : (j : ℝ) < s) (ht : t ≠ 0) :
    Integrable (fun x : Space j => scalar s (x,t)) volume ∧
    HasDerivAt (fun u : ℝ => ∫ x : Space j, u * gauge (x,u) ^ (-s))
      (∫ x : Space j, scalar s (x,t)) t := by
  have hp : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg j) hs
  let b := |t| / 2
  have hb : 0 < b := half_pos (abs_pos.mpr ht)
  let V := {u : ℝ | b < |u|}
  have hV : V ∈ 𝓝 t :=
    (isOpen_lt continuous_const continuous_id.abs).mem_nhds (half_lt_self (abs_pos.mpr ht))
  have hn (u : ℝ) (hu : u ∈ V) : u ≠ 0 := abs_pos.mp (lt_trans hb hu)
  let B := (1 + s/2) * (1 + (2 * Real.sqrt b)⁻¹) ^ s
  have hi := integrable_one_add_norm (E := Space j) (μ := volume) (r := s) (by simpa [Space] using hs)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u (x : Space j) => u * gauge (x,u) ^ (-s))
    (F' := fun u (x : Space j) => scalar s (x,u))
    hV ?_ ((plane_integrable hs ht).const_mul t) ?_ ?_ (hi.const_mul B) ?_
  · filter_upwards [hV] with u hu
    exact ((plane_integrable hs (hn u hu)).const_mul u).aestronglyMeasurable
  · exact ((measurable_scalar s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun x u hu => ?_
    unfold B
    rw [mul_assoc]
    exact (scalar_size hp x (hn u hu)).trans
      (mul_le_mul_of_nonneg_left (gauge_envelope hp hb (le_of_lt hu) x) (by positivity))
  · refine Eventually.of_forall fun x u hu => scalar_hasDerivAt _ _ _ ?_
    intro hz
    exact hn u hu (congrArg Prod.snd hz)

end Parabolic
