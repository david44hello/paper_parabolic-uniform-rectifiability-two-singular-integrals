-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeWeight
public import Parabolic.TentDifference
public import Parabolic.TentWindow

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic.TimeTent

variable {d : ℕ}

theorem weight_sq_compact : HasCompactSupport (fun q : Point d => weight q ^ 2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point d) (2 + 2 ^ 2))
  refine Subset.trans ?_ (ball_subset_metric_closedBall 0 zero_le_two)
  intro q hq
  change gauge (par 0 q) < 2
  rw [gauge_par_comm, par, sub_zero]
  by_contra! h
  exact hq (by simp [weight_vanish h])

theorem integrable_weight_sq (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ] :
    Integrable (fun q => weight q ^ 2) μ :=
  (weight_cont.pow 2).integrable_of_hasCompactSupport weight_sq_compact

theorem integrable_weight_sq_mul (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun q => weight q ^ 2 * f q.2) μ :=
  ((weight_cont.pow 2).mul (hf.comp continuous_snd)).integrable_of_hasCompactSupport
    weight_sq_compact.mul_right

/-- Integration against the weighted time marginal. -/
theorem integral_lineMeasure (μ : Measure (Point d)) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t, f t ∂lineMeasure μ) = ∫ q, weight q ^ 2 * f q.2 ∂μ := by
  have hm : Measurable (fun q : Point d => ENNReal.ofReal (weight q ^ 2)) :=
    (weight_cont.pow 2).measurable.ennreal_ofReal
  rw [lineMeasure, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem lineMeasure_ae (μ : Measure (Point d)) : ∀ᵐ t ∂lineMeasure μ, |t| ≤ 4 := by
  have hm : Measurable (fun q : Point d => ENNReal.ofReal (weight q ^ 2)) :=
    (weight_cont.pow 2).measurable.ennreal_ofReal
  unfold lineMeasure
  apply (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_le measurable_id.abs measurable_const)).mpr
  rw [ae_withDensity_iff hm]
  refine Eventually.of_forall fun q hq => ?_
  have hg : gauge q < 2 := by
    by_contra! h
    exact hq (by simp [weight_vanish h])
  change |q.2| ≤ 4
  nlinarith [gauge_nonneg q, four_mul_abs_snd_le_gauge_sq q]

variable {μ : Measure (Point (d + d))} {s C G w : ℝ}

theorem lineMeasure_finite (hμ : ADR (groupDiff d) s C μ) :
    IsFiniteMeasure (lineMeasure μ) := by
  have : μ.Regular := hμ.regular
  have : IsFiniteMeasure (μ.withDensity (fun q => ENNReal.ofReal (weight q ^ 2))) :=
    isFiniteMeasure_withDensity_ofReal (integrable_weight_sq μ).hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

theorem lineMeasure_real_le (hμ : ADR (groupDiff d) s C μ) (hG : 0 < G)
    (hg : μ (ball (groupDiff d) 0 3) ≤ ENNReal.ofReal (G * 3 ^ s)) :
    (lineMeasure μ).real univ ≤ 4 * G * 3 ^ s := by
  have : μ.Regular := hμ.regular
  let B := ball (groupDiff d) 0 3
  have hfin : μ B ≠ ∞ := (lt_of_le_of_lt hg ENNReal.ofReal_lt_top).ne
  have hvol : μ.real B ≤ G * 3 ^ s := by
    simpa only [measureReal_def, B, ENNReal.toReal_ofReal (by positivity : 0 ≤ G * 3 ^ s)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  have hout (q : Point (d + d)) (hq : q ∉ B) : weight q ^ 2 = 0 := by
    change ¬ gauge (groupDiff d 0 q) < 3 at hq
    rw [gauge_groupDiff_comm, groupDiff_zero_right] at hq
    rw [weight_vanish (by linarith : 2 ≤ gauge q)]
    norm_num
  calc
    _ = ∫ q, weight q ^ 2 ∂μ := by
      simpa only [integral_const, smul_eq_mul, mul_one] using
        integral_lineMeasure μ (f := fun _ => 1) continuous_const
    _ = ∫ q in B, weight q ^ 2 ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ ≤ ∫ _q in B, (4 : ℝ) ∂μ := by
      refine integral_mono (integrable_weight_sq μ).integrableOn (integrableOn_const hfin) ?_
      intro q
      change weight q ^ 2 ≤ 4
      nlinarith [weight_nonneg q, weight_le q]
    _ ≤ _ := by rw [setIntegral_const, smul_eq_mul]; linarith

theorem integrable_weight_sq_D (hμ : ADR (groupDiff d) s C μ) (hw : 0 < w) (j : ℤ) :
    Integrable (fun q => weight q ^ 2 * D w j q.2) μ := by
  have : μ.Regular := hμ.regular
  exact integrable_weight_sq_mul μ (D_continuous hw j)

theorem mass_sub_mass_eq (hμ : ADR (groupDiff d) s C μ) (hw : 0 < w) (j : ℤ) :
    mass (lineMeasure μ) w j - mass (lineMeasure μ) w (j + 1) =
      ∫ q, weight q ^ 2 * D w j q.2 ∂μ := by
  have : IsFiniteMeasure (lineMeasure μ) := lineMeasure_finite hμ
  rw [← integral_D (lineMeasure μ) hw j, integral_lineMeasure μ (D_continuous hw j)]

/-- Both hats in the partition at time `t` belong to the given window. -/
theorem one_le_window_hat (hw : 0 < w) (j : ℤ) {t : ℝ}
    (ht : |t - (j : ℝ) * w| ≤ 8 * w) :
    1 ≤ ∑ l ∈ Finset.Icc (j - 10) (j + 10), hat w l t := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hl' : (j : ℝ) - 8 ≤ t / w := (le_div_iff₀ hw).mpr (by linarith)
  have hu' : t / w ≤ (j : ℝ) + 8 := (div_le_iff₀ hw).mpr (by linarith)
  let i := ⌊t / w⌋
  have hlo : j - 8 ≤ i := Int.le_floor.mpr (by push_cast; exact hl')
  have hhi : i ≤ j + 8 := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hsub : ({i, i + 1} : Finset ℤ) ⊆ Finset.Icc (j - 10) (j + 10) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rw [Finset.mem_Icc]
    omega
  calc
    1 = ∑ l ∈ ({i, i + 1} : Finset ℤ), hat w l t := by
      rw [Finset.sum_pair (by omega : i ≠ i + 1)]
      exact (hat_floor_add_succ hw t).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hat_nonneg hw l t)

/-- The window of line masses controls the weighted mass in a time strip. -/
theorem integral_weight_sq_le_W (hμ : ADR (groupDiff d) s C μ) (hw : 0 < w) (j : ℤ) :
    (∫ q in {q : Point (d + d) | |q.2 - (j : ℝ) * w| ≤ 8 * w}, weight q ^ 2 ∂μ) ≤
      W (mass (lineMeasure μ) w) j := by
  have : μ.Regular := hμ.regular
  let S := {q : Point (d + d) | |q.2 - (j : ℝ) * w| ≤ 8 * w}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_snd.sub measurable_const).abs measurable_const
  let J := Finset.Icc (j - 10) (j + 10)
  let H (l : ℤ) (q : Point (d + d)) := weight q ^ 2 * hat w l q.2
  have hi (l : ℤ) (_ : l ∈ J) : Integrable (H l) μ :=
    integrable_weight_sq_mul μ (hat_continuous hw l)
  have he : W (mass (lineMeasure μ) w) j = ∫ q, ∑ l ∈ J, H l q ∂μ := by
    rw [integral_finsetSum J hi]
    exact Finset.sum_congr rfl fun l _ => integral_lineMeasure μ (hat_continuous hw l)
  rw [he, ← integral_indicator hS]
  refine integral_mono ((integrable_weight_sq μ).indicator hS) (integrable_finsetSum J hi) ?_
  intro q
  by_cases hq : q ∈ S
  · rw [indicator_of_mem hq]
    simp only [H, ← Finset.mul_sum]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_window_hat hw j hq)
  · rw [indicator_of_notMem hq]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hat_nonneg hw l _)

end Parabolic.TimeTent
