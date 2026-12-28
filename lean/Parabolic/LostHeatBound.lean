-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatFarCut
public import Parabolic.Radial
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Summing the size estimate from b/2 outwards costs one inverse power of b.
The upper growth bound is needed at every row center. -/
theorem lostHeat_row_bound (d : ℕ) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d),
      (∀ x : Point d, ∀ r : ℝ, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r ^ s)) →
      ∀ b : ℝ, 0 < b → ∀ p : Point d,
        (∫⁻ q, ENNReal.ofReal |lostHeat s b (par p q)| ∂μ) ≤ ENNReal.ofReal (K / b) := by
  obtain ⟨D, hD, hbound⟩ := lostHeat_size_difference d s
  refine ⟨4 * D * G * 2 ^ s, by positivity, ?_⟩
  intro μ hg b hb p
  have hr := half_pos hb
  have he : D / (b / 2) * G * 2 ^ s * (1 - 1 / 2)⁻¹ = 4 * D * G * 2 ^ s / b := by
    rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num]
    ring
  simp_rw [← Real.eNorm_eq_ofReal_abs, ← he]
  apply far_integral hs hr hG (div_pos hD hr) (measurable_radius p) (hg p)
  · intro q hq
    exact le_of_not_gt fun h => hq (lostHeat_zero s hb h.le)
  · intro q hq
    rw [div_mul_cancel₀ _ hr.ne']
    exact (hbound b hb).1 _ (hr.trans_le hq)

theorem lostHeat_par_comm {d : ℕ} (s b : ℝ) (p q : Point d) :
    lostHeat s b (par p q) = lostHeat s b (par q p) := by
  rw [← par_neg q p]
  simp only [lostHeat, gauge_neg, heat_neg]

/-- For centers in the h-ball the difference vanishes on the b/4-ball.
Outside that ball, evenness permits a first difference with base point q.
Only the ball indicator needs to be measurable. -/
theorem lostHeat_tail_bound (d : ℕ) (s : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ∀ h b : ℝ, 0 < h → 8 * h ≤ b →
      ∀ p ∈ ball par (0 : Point d) h, ∀ v : Point d → ℝ,
        (∫⁻ q, ENNReal.ofReal (|v q| * |lostHeat s b (par p q) - lostHeat s b q|) ∂μ) ≤
          ENNReal.ofReal (D * h) *
            ∫⁻ q in (ball par 0 (b / 4))ᶜ, ENNReal.ofReal (|v q| * gauge q ^ (-s - 2)) ∂μ := by
  obtain ⟨D, hD, hbound⟩ := lostHeat_size_difference d s
  refine ⟨D, hD, ?_⟩
  intro μ h b hh hbh p hp v
  have hb : 0 < b := by linarith only [hh, hbh]
  have hp' : gauge p < h := by
    simpa only [ball, mem_ofPred_eq, par, zero_sub, gauge_neg] using hp
  rw [← lintegral_indicator (measurable_ball (0 : Point d) (b / 4)).compl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ ball par 0 (b / 4)
  · have hq' : gauge q < b / 4 := by
      simpa only [ball, mem_ofPred_eq, par, zero_sub, gauge_neg] using hq
    have htri : gauge (par p q) ≤ gauge p + gauge q := by
      simpa only [par, sub_eq_add_neg, gauge_neg] using gauge_add_le p (-q)
    have hpq : gauge (par p q) ≤ b / 2 := by linarith only [htri, hp', hq', hh, hbh]
    rw [lostHeat_zero s hb hpq, lostHeat_zero s hb (by linarith : gauge q ≤ b / 2),
      sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hq' : b / 4 ≤ gauge q := by
    simpa only [ball, mem_ofPred_eq, par, zero_sub, gauge_neg, not_lt] using hq
  have hpos : 0 < gauge q := by linarith only [hb, hq']
  have hdist : 2 * gauge p ≤ gauge q := by linarith only [hp', hbh, hq']
  have hd := (hbound b hb).2 q p hpos hdist
  rw [indicator_of_mem (mem_compl hq), ← ENNReal.ofReal_mul (mul_pos hD hh).le,
    lostHeat_par_comm s b p q]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm (D * h)]
  refine mul_le_mul_of_nonneg_left (hd.trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp'.le hD.le)
    (Real.rpow_nonneg hpos.le _)

end Parabolic
