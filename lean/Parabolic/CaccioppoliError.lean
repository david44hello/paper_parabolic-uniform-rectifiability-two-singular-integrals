-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CutoffTest
public import Parabolic.PairIntegrable
public import Parabolic.Poincare
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s K : ℝ} {w χ : Point d → ℝ}

/-- Split twice the absolute error between the two endpoints, reversing
the order of the kernel in the second term. -/
private theorem caccioppoli_error_pointwise (s : ℝ) (w χ : Point d → ℝ) (p q : Point d) :
    2 * ‖w p * w q * (χ p - χ q) ^ 2 * heat s (par p q)‖ₑ ≤
      ENNReal.ofReal (w p ^ 2) * ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) +
      ENNReal.ofReal (w q ^ 2) * ENNReal.ofReal ((χ q - χ p) ^ 2 * heat s (par q p)) := by
  have hn : 0 ≤ heat s (par p q) := by unfold heat; split <;> positivity
  have hj : 0 ≤ (χ p - χ q) ^ 2 * heat s (par p q) := mul_nonneg (sq_nonneg _) hn
  rw [sub_sq_comm (χ q), ← par_neg p q, heat_neg, ← add_mul,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (w p * w q), abs_mul, abs_of_nonneg hj, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hj
  rw [abs_mul]
  nlinarith only [sq_nonneg (|w p| - |w q|), sq_abs (w p), sq_abs (w q)]

/-- Tonelli and the row bound control the integral of the norm before
any finiteness assumption on the second moment. -/
theorem caccioppoli_error_lintegral [SFinite μ] (U : Set (Point d))
    (hw : Measurable w) (hχ : Measurable χ)
    (hcost : ∀ p, (∫⁻ q, ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) ∂μ) ≤
      ENNReal.ofReal K) :
    let ρ := μ.restrict U
    (∫⁻ z : Point d × Point d,
      ‖w z.1 * w z.2 * (χ z.1 - χ z.2) ^ 2 * heat s (par z.1 z.2)‖ₑ ∂ρ.prod ρ) ≤
      ENNReal.ofReal K * ∫⁻ p in U, ENNReal.ofReal (w p ^ 2) ∂μ := by
  let ρ := μ.restrict U
  let J := fun p q => ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q))
  let G := fun z : Point d × Point d => ENNReal.ofReal (w z.1 ^ 2) * J z.1 z.2
  have hJ : Measurable (Function.uncurry J) :=
    ((((hχ.comp measurable_fst).sub (hχ.comp measurable_snd)).pow_const (2 : ℕ)).mul
      ((measurable_heat s).comp measurable_uncurry_par)).ennreal_ofReal
  have hG : Measurable G :=
    ((hw.comp measurable_fst).pow_const (2 : ℕ)).ennreal_ofReal.mul hJ
  have hrow (p) : (∫⁻ q, J p q ∂ρ) ≤ ENNReal.ofReal K :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hcost p)
  have hg : (∫⁻ z, G z ∂ρ.prod ρ) ≤
      ENNReal.ofReal K * ∫⁻ p, ENNReal.ofReal (w p ^ 2) ∂ρ := by
    rw [lintegral_prod _ hG.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    change (∫⁻ q, ENNReal.ofReal (w p ^ 2) * J p q ∂ρ) ≤
      ENNReal.ofReal K * ENNReal.ofReal (w p ^ 2)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal K)]
    exact mul_le_mul_of_nonneg_left (hrow p) zero_le
  have hswap : (∫⁻ z, G (Prod.swap z) ∂ρ.prod ρ) = ∫⁻ z, G z ∂ρ.prod ρ := by
    rw [← lintegral_map hG measurable_swap, Measure.prod_swap]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  calc
    _ ≤ ∫⁻ z, G z + G (Prod.swap z) ∂ρ.prod ρ :=
      lintegral_mono fun z => caccioppoli_error_pointwise s w χ z.1 z.2
    _ ≤ _ := by
      rw [lintegral_add_left hG, hswap, ← two_mul]
      exact mul_le_mul_of_nonneg_left hg zero_le

/-- Section 5.3. The signed cutoff error is absolutely integrable on the
product of the two ball restrictions, and costs at most K times the local
second moment of w. -/
theorem caccioppoli_error {d : ℕ} {μ : Measure (Point d)} {s K : ℝ}
    {w χ : Point d → ℝ} (hμ : μ.Regular) (R : ℝ) (hw : Continuous w)
    (hχ : Continuous χ) (hK : 0 < K)
    (hcost : ∀ p, (∫⁻ q, ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) ∂μ) ≤
      ENNReal.ofReal K) :
    let U := ball par (0 : Point d) R
    let ρ := μ.restrict U
    let E := fun z : Point d × Point d =>
      w z.1 * w z.2 * (χ z.1 - χ z.2) ^ 2 * heat s (par z.1 z.2)
    Integrable E (ρ.prod ρ) ∧ |∫ z, E z ∂ρ.prod ρ| ≤ K * ∫ p in U, (w p) ^ 2 ∂μ := by
  intro U ρ E
  have hm : Measurable E :=
    (((hw.measurable.comp measurable_fst).mul (hw.measurable.comp measurable_snd)).mul
      (((hχ.measurable.comp measurable_fst).sub (hχ.measurable.comp measurable_snd)).pow_const
        (2 : ℕ))).mul ((measurable_heat s).comp measurable_uncurry_par)
  have hi : Integrable (fun p => w p ^ 2) ρ :=
    ((hw.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall_par 0 R)).mono_set
      (fun p hp => (show gauge (par 0 p) < R from hp).le)
  have hle : (∫⁻ z, ‖E z‖ₑ ∂ρ.prod ρ) ≤ ENNReal.ofReal (K * ∫ p, w p ^ 2 ∂ρ) := by
    rw [ENNReal.ofReal_mul hK.le, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact caccioppoli_error_lintegral U hw.measurable hχ.measurable hcost
  constructor
  · exact ⟨hm.aestronglyMeasurable, hle.trans_lt ENNReal.ofReal_lt_top⟩
  · have hnn : 0 ≤ K * ∫ p, w p ^ 2 ∂ρ :=
      mul_nonneg hK.le (integral_nonneg fun _ => sq_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff hnn).mp
    rw [← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm E).trans hle

end Parabolic
