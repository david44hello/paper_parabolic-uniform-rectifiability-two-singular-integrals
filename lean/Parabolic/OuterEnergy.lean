-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CaccioppoliError
public import Parabolic.BulkPair

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {r b s K : ℝ}

theorem outerFactor_range (b : ℝ) (z : Point d) : outerFactor b z ∈ Icc (0 : ℝ) 1 :=
  ⟨χ_nonneg _, χ_le_one _⟩

theorem continuous_outerFactor (b : ℝ) : Continuous (outerFactor b : Point d → ℝ) :=
  contDiff_χ.continuous.comp
    (continuous_const.sub ((continuous_const.mul continuous_gauge).div_const b))

/-- Differences of two points of the small ball are in the region where
the outer factor is one. -/
theorem outerFactor_eq_one_on_pairs (hr : 0 < r) (hb : 4 * r ≤ b) {p q : Point d}
    (hp : p ∈ ball par 0 r) (hq : q ∈ ball par 0 r) :
    outerFactor b (par p q) = 1 := by
  have hb' : 0 < b := by linarith
  have hp' : gauge (par p 0) < r := by rw [gauge_par_comm]; exact hp
  have hq' : gauge (par 0 q) < r := hq
  have hle : 2 * gauge (par p q) / b ≤ 1 := by
    rw [div_le_one hb']
    linarith only [par_triangle p 0 q, hp', hq', hb]
  exact χ_eq_one (by linarith)

private theorem outerFactor_integrable_mul {ρ : Measure (Point d × Point d)}
    {F : Point d × Point d → ℝ} (hi : Integrable F ρ) (b : ℝ) :
    Integrable (fun z => F z * outerFactor b (par z.1 z.2)) ρ := by
  have hm : Continuous (fun z : Point d × Point d => outerFactor b (par z.1 z.2)) :=
    (continuous_outerFactor b).comp continuous_uncurry_par
  refine hi.mul_bdd (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (outerFactor_range b _).1]
  exact (outerFactor_range b _).2

/-- Compare the inner energy with the weighted integral on the larger
product domain. Positivity permits the enlargement even for signed f. -/
private theorem heatEnergy_le_outer_integral [SFinite μ] (hr : 0 < r) (hb : 4 * r ≤ b)
    (s : ℝ) (f : Point d → ℝ) :
    let ρ := μ.restrict (ball par 0 (2 * b))
    let H := fun z : Point d × Point d =>
      (f z.1 - f z.2) ^ 2 * heat s (par z.1 z.2) * outerFactor b (par z.1 z.2)
    Integrable H (ρ.prod ρ) →
      heatEnergy μ s (ball par 0 r) f ≤ ENNReal.ofReal ((∫ z, H z ∂ρ.prod ρ) / 2) := by
  intro ρ H hi
  have hn : 0 ≤ᵐ[ρ.prod ρ] H := by
    refine Eventually.of_forall fun z => ?_
    have hj : 0 ≤ heat s (par z.1 z.2) := by unfold heat; split <;> positivity
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hj) (outerFactor_range b _).1
  have hsub : ball par (0 : Point d) r ⊆ ball par 0 (2 * b) :=
    fun p hp => (show gauge (par 0 p) < r from hp).trans (by linarith)
  have hm : MeasurableSet (ball par (0 : Point d) r) := measurable_ball _ _
  rw [heatEnergy, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hi hn,
    lintegral_prod _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ zero_le
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine setLIntegral_mono' hm fun p hp => ?_
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine setLIntegral_mono' hm fun q hq => ?_
  simp only [H, outerFactor_eq_one_on_pairs hr hb hp hq, mul_one, le_refl]

/-- The absolute error bound remains valid after insertion of the outer
factor. We use the integral of the norm, since the unweighted signed
integral could have cancellation. -/
theorem outer_caccioppoli_error {w χ : Point d → ℝ}
    (hμ : μ.Regular) (b : ℝ) (hw : Continuous w) (hχ : Continuous χ)
    (hK : 0 < K)
    (hcost : ∀ p, (∫⁻ q, ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) ∂μ) ≤
      ENNReal.ofReal K) :
    let U := ball par (0 : Point d) (2 * b)
    let ρ := μ.restrict U
    let E := fun z : Point d × Point d =>
      w z.1 * w z.2 * (χ z.1 - χ z.2) ^ 2 * heat s (par z.1 z.2)
    Integrable (fun z => E z * outerFactor b (par z.1 z.2)) (ρ.prod ρ) ∧
      |∫ z, E z * outerFactor b (par z.1 z.2) ∂ρ.prod ρ| ≤ K * ∫ p in U, w p ^ 2 ∂μ := by
  intro U ρ E
  have hE : Integrable E (ρ.prod ρ) := (caccioppoli_error hμ (2 * b) hw hχ hK hcost).1
  refine ⟨outerFactor_integrable_mul hE b, ?_⟩
  have hi : Integrable (fun p => w p ^ 2) ρ :=
    ((hw.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall_par 0 (2 * b))).mono_set
      (fun p hp => (show gauge (par 0 p) < 2 * b from hp).le)
  have hn : 0 ≤ K * ∫ p, w p ^ 2 ∂ρ :=
    mul_nonneg hK.le (integral_nonneg fun _ => sq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul hK.le,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_
    (caccioppoli_error_lintegral U hw.measurable hχ.measurable hcost))
  refine lintegral_mono fun z => ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (outerFactor_range b _).1]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (abs_nonneg _) (outerFactor_range b _).2)

/-- The local Caccioppoli estimate for the outer pairing. -/
theorem outer_energy {d : ℕ} {μ : Measure (Point d)} {s K r b : ℝ}
    {w χ : Point d → ℝ} (hμ : μ.Regular) (hw : Continuous w) (hχ : Continuous χ)
    (hK : 0 < K)
    (hcost : ∀ p, (∫⁻ q, ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) ∂μ) ≤
      ENNReal.ofReal K)
    (hr : 0 < r) (hb : 4 * r ≤ b) :
    let ρ := μ.restrict (ball par 0 (2 * b))
    let g := fun p => χ p ^ 2 * w p
    Integrable (fun z : Point d × Point d =>
      (w z.1 - w z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)) (ρ.prod ρ) →
    heatEnergy μ s (ball par 0 r) (fun p => χ p * w p) ≤
      ENNReal.ofReal (|outerPair μ s g w b| + K * ∫ p in ball par 0 (2 * b), w p ^ 2 ∂μ) := by
  intro ρ g hi
  let f := fun p => χ p * w p
  let T := fun z : Point d × Point d =>
    (w z.1 - w z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2) * outerFactor b (par z.1 z.2)
  let Q := fun z : Point d × Point d =>
    w z.1 * w z.2 * (χ z.1 - χ z.2) ^ 2 * heat s (par z.1 z.2) * outerFactor b (par z.1 z.2)
  let H := fun z : Point d × Point d =>
    (f z.1 - f z.2) ^ 2 * heat s (par z.1 z.2) * outerFactor b (par z.1 z.2)
  have he : H = fun z => T z + Q z := by
    funext z
    unfold H T Q f g
    ring
  have hT : Integrable T (ρ.prod ρ) := outerFactor_integrable_mul hi b
  have herr : Integrable Q (ρ.prod ρ) ∧
      |∫ z, Q z ∂ρ.prod ρ| ≤ K * ∫ p in ball par 0 (2 * b), w p ^ 2 ∂μ :=
    outer_caccioppoli_error hμ b hw hχ hK hcost
  have hH : Integrable H (ρ.prod ρ) := by rw [he]; exact hT.add herr.1
  refine (heatEnergy_le_outer_integral hr hb s f hH).trans (ENNReal.ofReal_le_ofReal ?_)
  change (∫ z, H z ∂ρ.prod ρ) / 2 ≤
    |(∫ z, T z ∂ρ.prod ρ) / 2| + K * ∫ p in ball par 0 (2 * b), w p ^ 2 ∂μ
  rw [he, integral_add hT herr.1, add_div]
  refine add_le_add (le_abs_self _) (le_trans ?_ herr.2)
  exact (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two).trans
    (div_le_self (abs_nonneg _) one_le_two)

end Parabolic
