-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowHeat

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

variable {k : ℕ} {a b : ℝ} {ψ : Point k → ℝ}

/-- The plane heat operator with the radial window at a and b. -/
def windowOp (a b : ℝ) (ψ : Point k → ℝ) (p : Point k) : ℝ :=
  ∫ q, (ψ p - ψ q) * (window a b (par p q) * heat ((k:ℝ)+2) (par p q))

theorem windowOp_integrand_continuous (ha : 0 < a) (b : ℝ)
    (hψ : Continuous ψ) (p : Point k) :
    Continuous (fun q => (ψ p - ψ q) *
      (window a b (par p q) * heat ((k:ℝ)+2) (par p q))) :=
  (continuous_window_heat_test ((k:ℝ)+2) ha b hψ).comp (continuous_const.prodMk continuous_id)

theorem windowOp_integrand_tsupport (a : ℝ) (hb : 0 < b) (ψ : Point k → ℝ) (p : Point k) :
    tsupport (fun q => (ψ p - ψ q) *
      (window a b (par p q) * heat ((k:ℝ)+2) (par p q))) ⊆ closedBall par p b := by
  refine closure_minimal ?_ (isCompact_closedBall_par p b).isClosed
  intro q hq
  change gauge (par p q) ≤ b
  exact le_of_not_gt fun h => hq (by simp [window_large a hb h.le])

theorem windowOp_integrand_compact (a : ℝ) (hb : 0 < b) (ψ : Point k → ℝ) (p : Point k) :
    HasCompactSupport (fun q => (ψ p - ψ q) *
      (window a b (par p q) * heat ((k:ℝ)+2) (par p q))) :=
  (isCompact_closedBall_par p b).of_isClosed_subset (isClosed_tsupport _)
    (windowOp_integrand_tsupport a hb ψ p)

theorem windowOp_integrable (ha : 0 < a) (hb : 0 < b) (hψ : Continuous ψ) (p : Point k) :
    Integrable (fun q => (ψ p - ψ q) *
      (window a b (par p q) * heat ((k:ℝ)+2) (par p q))) volume :=
  (windowOp_integrand_continuous ha b hψ p).integrable_of_hasCompactSupport
    (windowOp_integrand_compact a hb ψ p)

theorem windowOp_measurable (ha : 0 < a) (b : ℝ) (hψ : Continuous ψ) :
    Measurable (windowOp a b ψ) :=
  (continuous_window_heat_test ((k:ℝ)+2) ha b hψ).stronglyMeasurable.integral_prod_right'.measurable

/-- Reflection turns the first difference at p into the symmetric second
difference. The two translates are integrated against the same even kernel. -/
theorem windowOp_eq_second_difference (ha : 0 < a) (hb : 0 < b)
    (hψ : Continuous ψ) (p : Point k) :
    windowOp a b ψ p = ∫ w : Point k, window a b w *
      ((2 * ψ p - ψ (p+w) - ψ (p-w)) / 2 * heat ((k:ℝ)+2) w) := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F := fun w => (ψ p - ψ (p-w)) * (window a b w * heat ((k:ℝ)+2) w)
  have hi : Integrable F volume := by
    simpa only [F, par, sub_sub_cancel] using (windowOp_integrable ha hb hψ p).comp_sub_left p
  have ht : (∫ w, F w) = windowOp a b ψ p := by
    simpa only [F, windowOp, par, sub_sub_cancel] using
      (integral_sub_left_eq_self F volume p).symm
  calc
    _ = ((∫ w, F (-w)) + ∫ w, F w) / 2 := by
      rw [integral_neg_eq_self F volume, ht]
      ring
    _ = ∫ w, (F (-w) + F w) / 2 := by
      rw [integral_div, integral_add hi.comp_neg hi]
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      simp only [F, sub_neg_eq_add, window_heat_neg]
      ring

end Parabolic
