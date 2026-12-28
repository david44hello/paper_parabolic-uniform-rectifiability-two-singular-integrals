-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Parabolic.Smoothing

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap
variable {k : ℕ} {A : ℝ} {g : Point k → ℂ}

theorem norm_le_one_of_gauge_lt_one {w : Point k} (hw : gauge w < 1) : ‖w‖ ≤ 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨(spatial_le_gauge w).trans hw.le,?_⟩
  nlinarith only [four_mul_abs_snd_le_gauge_sq w,hw,gauge_nonneg w]

theorem nearHeat_measurable (k : ℕ) : Measurable (nearHeat (k := k)) :=
  Measurable.ite (measurableSet_lt measurable_gauge measurable_const)
    (measurable_heat _) measurable_const

theorem farHeat_measurable (k : ℕ) : Measurable (farHeat (k := k)) :=
  Measurable.ite (measurableSet_lt measurable_gauge measurable_const)
    measurable_const (measurable_heat _)

theorem heatOperator_measurable (hg : Continuous g) : Measurable (heatOperator g) := by
  have hcont : Continuous (fun z : Point k × Point k =>
      ((2:ℂ)*g z.1 - g (z.1+z.2) - g (z.1-z.2))/2) := by fun_prop
  have hm : Measurable (Function.uncurry (heatDifference g)) :=
    hcont.measurable.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_heat _).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem nearDifference_measurable (hg : Continuous g) (p : Point k) :
    Measurable (nearDifference g p) := by
  have hc : Continuous (fun w : Point k => ((2:ℂ)*g p - g (p+w) - g (p-w))/2) := by fun_prop
  exact hc.measurable.mul (Complex.continuous_ofReal.measurable.comp (nearHeat_measurable k))

theorem farDifference_measurable (hg : Continuous g) (p : Point k) :
    Measurable (farDifference g p) := by
  have hc : Continuous (fun w : Point k => ((2:ℂ)*g p - g (p+w) - g (p-w))/2) := by fun_prop
  exact hc.measurable.mul (Complex.continuous_ofReal.measurable.comp (farHeat_measurable k))

theorem nearDifference_bound (_hA : 0 < A)
    (hg : ∀ p h : Point k, ‖h‖ ≤ 1 →
      (1+gauge p)^(k+4) * ‖g (p+h) - 2*g p + g (p-h)‖ ≤ A * ‖h‖^2)
    (p w : Point k) :
    ‖nearDifference g p w‖ ≤ A * heightWeight k p * (‖w‖^2 * |nearHeat w|) := by
  by_cases hw : gauge w < 1
  · have he : ((2:ℂ)*g p - g (p+w) - g (p-w)) = -(g (p+w) - 2*g p + g (p-w)) := by ring
    have h := hg p w (norm_le_one_of_gauge_lt_one hw)
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (gauge_nonneg p)
    have hpow := pow_pos hp (k+4)
    rw [nearDifference,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      norm_div,norm_neg,Complex.norm_ofNat,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [heightWeight,Real.rpow_neg hp.le,Real.rpow_natCast,mul_right_comm A,
      ← div_eq_mul_inv]
    exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      ((le_div_iff₀ hpow).mpr (by rwa [mul_comm]))
  · simp [nearDifference,nearHeat,hw]

def nearHeatMass (k : ℕ) : ℝ := ∫ w : Point k, ‖w‖^2 * |nearHeat w|

theorem nearDifference_estimate (hi : Integrable (fun w : Point k => ‖w‖^2 * |nearHeat w|) volume)
    (hA : 0 < A) (hc : Continuous g)
    (hg : ∀ p h : Point k, ‖h‖ ≤ 1 →
      (1+gauge p)^(k+4) * ‖g (p+h) - 2*g p + g (p-h)‖ ≤ A * ‖h‖^2)
    (p : Point k) :
    Integrable (nearDifference g p) volume ∧
    ‖∫ w, nearDifference g p w‖ ≤ A * nearHeatMass k * heightWeight k p := by
  have hm := hi.const_mul (A*heightWeight k p)
  have h := Eventually.of_forall (nearDifference_bound hA hg p) (f := ae volume)
  refine ⟨hm.mono' (nearDifference_measurable hc p).aestronglyMeasurable h,?_⟩
  have hle := norm_integral_le_of_norm_le hm h
  rwa [integral_const_mul,mul_right_comm A] at hle

end Parabolic
