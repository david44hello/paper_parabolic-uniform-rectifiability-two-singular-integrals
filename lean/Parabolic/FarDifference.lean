-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Parabolic.Smoothing

@[expose] public section
open MeasureTheory Filter
open scoped SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ} {g : 𝓢(Point k, ℂ)} {D : ℝ}

namespace FarDifference

private theorem haar (k : ℕ) : (volume : Measure (Point k)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem far_neg (w : Point k) : farHeat (-w) = farHeat w := by
  simp only [farHeat, gauge_neg, heat_neg]

private theorem shifts_integrable (g : 𝓢(Point k, ℂ))
    (hi : Integrable (farHeat (k := k)) volume) (p : Point k) :
    Integrable (fun w => g (p + w) * (farHeat w : ℂ)) volume ∧
    Integrable (fun w => g (p - w) * (farHeat w : ℂ)) volume := by
  obtain ⟨A, _, hA⟩ := schwartz_bound g
  constructor
  · exact hi.ofReal.bdd_mul
      (g.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => hA (p + w))
  · exact hi.ofReal.bdd_mul
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => hA (p - w))

private theorem split (g : 𝓢(Point k, ℂ)) (p : Point k) :
    farDifference g p = fun w =>
      (2 * g p * (farHeat w : ℂ) - g (p+w) * (farHeat w : ℂ) -
        g (p-w) * (farHeat w : ℂ)) / 2 := by
  funext w
  unfold farDifference
  ring

end FarDifference

theorem farDifference_integrable (g : 𝓢(Point k, ℂ))
    (hi : Integrable (farHeat (k := k)) volume) (p : Point k) :
    Integrable (farDifference g p) volume := by
  obtain ⟨hp, hm⟩ := FarDifference.shifts_integrable g hi p
  rw [FarDifference.split]
  exact (((hi.ofReal.const_mul (2 * g p)).sub hp).sub hm).div_const 2

/-- Evenness identifies the two translates in the second difference. -/
theorem integral_farDifference (g : 𝓢(Point k, ℂ))
    (hi : Integrable (farHeat (k := k)) volume) (p : Point k) :
    (∫ w, farDifference g p w) = g p * (↑(∫ w : Point k, farHeat w) : ℂ) -
      ∫ q, g q * (farHeat (par p q) : ℂ) := by
  have := FarDifference.haar k
  obtain ⟨hp, hm⟩ := FarDifference.shifts_integrable g hi p
  have hneg : (∫ w, g (p + w) * (farHeat w : ℂ)) =
      ∫ w, g (p - w) * (farHeat w : ℂ) := by
    simpa only [FarDifference.far_neg, sub_neg_eq_add] using
      integral_neg_eq_self (fun w => g (p - w) * (farHeat w : ℂ)) volume
  have hsub : (∫ w, g (p - w) * (farHeat w : ℂ)) =
      ∫ q, g q * (farHeat (par p q) : ℂ) := by
    simpa only [par, sub_sub_cancel] using
      (integral_sub_left_eq_self (fun w => g (p - w) * (farHeat w : ℂ)) volume p).symm
  have h0 : Integrable (fun w : Point k => 2 * g p * (farHeat w : ℂ)) volume :=
    hi.ofReal.const_mul (2 * g p)
  have hparts := (integral_sub (h0.sub' hp) hm).trans
    (congrArg (fun z => z - ∫ w, g (p - w) * (farHeat w : ℂ)) (integral_sub h0 hp))
  rw [FarDifference.split, integral_div]
  refine (congrArg (fun z : ℂ => z / 2) hparts).trans ?_
  have hcast : (∫ w : Point k, (farHeat w : ℂ)) = (↑(∫ w : Point k, farHeat w) : ℂ) :=
    integral_complex_ofReal
  rw [integral_const_mul, hcast, hneg, hsub]
  ring

/-- The zero mean permits subtraction of a constant depending only on the
center. Both pieces of the resulting difference are integrable. -/
theorem farDifference_identity (hzero : (∫ q, g q) = 0)
    (hi : Integrable (farHeat (k := k)) volume) (p : Point k) :
    (∫ w, farDifference g p w) = g p * (↑(∫ w : Point k, farHeat w) : ℂ) -
      ∫ q, g q * (↑(farHeat (par p q) - centerHeat p) : ℂ) := by
  have := FarDifference.haar k
  have hg : Integrable g volume := g.integrable
  have hq : Integrable (fun q => g q * (farHeat (par p q) : ℂ)) volume := by
    have hm := (FarDifference.shifts_integrable g hi p).2
    simpa only [par, sub_sub_cancel] using hm.comp_sub_left p
  rw [integral_farDifference g hi p]
  simp_rw [Complex.ofReal_sub, mul_sub]
  rw [integral_sub hq (hg.mul_const _), integral_mul_const, hzero, zero_mul, sub_zero]

/-- The centered kernel difference is controlled by one Schwartz moment. -/
theorem farDifference_centered_bound (g : 𝓢(Point k, ℂ)) (hD : 0 < D)
    (hd : ∀ p q : Point k, |farHeat (par p q) - centerHeat p| ≤
      D * (1 + gauge p)^(-((k+4 : ℕ) : ℝ)) * (1 + gauge q)^(k+4)) (p : Point k) :
    ‖∫ q, g q * (↑(farHeat (par p q) - centerHeat p) : ℂ)‖ ≤
      D * smoothMoment g * heightWeight k p := by
  have hi := (schwartz_integrable_weight g (k+4)).const_mul (D * heightWeight k p)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine Eventually.of_forall fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖g q‖]
    have hb : |farHeat (par p q) - centerHeat p| ≤
        D * heightWeight k p * (1 + gauge q)^(k+4) := hd p q
    have hp := heightWeight_pos k p
    have hq := gauge_nonneg q
    exact (mul_le_mul hb le_rfl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [integral_const_mul, smoothMoment]
    ring

theorem farDifference_bound (hzero : (∫ q, g q) = 0)
    (hi : Integrable (farHeat (k := k)) volume) (hD : 0 < D)
    (hd : ∀ p q : Point k, |farHeat (par p q) - centerHeat p| ≤
      D * (1 + gauge p)^(-((k+4 : ℕ) : ℝ)) * (1 + gauge q)^(k+4))
    {A : ℝ} (hA : 0 < A) (hg : ∀ p : Point k, ‖g p‖ ≤ A * heightWeight k p)
    (p : Point k) :
    ‖∫ w, farDifference g p w‖ ≤
      (A * |∫ w : Point k, farHeat w| + D * smoothMoment g) * heightWeight k p := by
  rw [farDifference_identity hzero hi p, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (farDifference_centered_bound g hD hd p))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_right_comm A]
  exact mul_le_mul (hg p) le_rfl (abs_nonneg _) (mul_nonneg hA.le (heightWeight_pos k p).le)

end Parabolic
