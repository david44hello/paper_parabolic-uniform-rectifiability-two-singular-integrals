-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Fractional

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

/-- On the closed right half-plane the exponential term is bounded by two
and has a linear bound at zero, uniformly on bounded parameter sets. -/
theorem fractional_exp_bound {a : ℂ} (ha : 0 ≤ a.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖1 - Complex.exp (-a * (u : ℂ))‖ ≤ min 2 (2 * ‖a‖ * u) := by
  have hre : (-a * (u : ℂ)).re ≤ 0 := by
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hu
  have hnorm : ‖Complex.exp (-a * (u : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hre
  have htwo : ‖1 - Complex.exp (-a * (u : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  refine le_min htwo ?_
  have he : ‖-a * (u : ℂ)‖ = ‖a‖ * u := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu]
  rw [mul_assoc, ← he]
  rcases le_or_gt ‖-a * (u : ℂ)‖ 1 with h | h
  · rw [norm_sub_rev]
    exact Complex.norm_exp_sub_one_le h
  · exact htwo.trans (le_mul_of_one_le_right zero_le_two h.le)

private def fractionalMajorant (M u : ℝ) : ℝ :=
  if u < 1 then 2 * M * u ^ (-(1:ℝ)/2) else 2 * u ^ (-(3:ℝ)/2)

private theorem fractionalMajorant_integrable (M : ℝ) :
    IntegrableOn (fractionalMajorant M) (Ioi 0) volume := by
  have hsmall : IntegrableOn (fun u : ℝ => u ^ (-(1:ℝ)/2)) (Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hlarge : IntegrableOn (fun u : ℝ => u ^ (-(3:ℝ)/2)) (Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0:ℝ) < 1)]
  apply IntegrableOn.union
  · refine IntegrableOn.congr_fun (hsmall.const_mul (2 * M)) ?_ measurableSet_Ioo
    intro u hu
    simp only [fractionalMajorant, ite_eq_left hu.2]
  · refine IntegrableOn.congr_fun (hlarge.const_mul 2) ?_ measurableSet_Ici
    intro u hu
    simp only [fractionalMajorant, ite_eq_right (not_lt.mpr hu)]

private theorem fractionalIntegrand_bound {a : ℂ} (ha : 0 ≤ a.re)
    {M : ℝ} (hM : ‖a‖ ≤ M) {u : ℝ} (hu : 0 < u) :
    ‖fractionalIntegrand a u‖ ≤ fractionalMajorant M u := by
  have h := fractional_exp_bound ha hu.le
  have hp := Real.rpow_nonneg hu.le (-(3:ℝ)/2)
  rw [fractionalIntegrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  unfold fractionalMajorant
  split
  · have hlin := h.trans (min_le_right _ _)
    calc
      _ ≤ (2 * M * u) * u ^ (-(3:ℝ)/2) := by
        apply mul_le_mul_of_nonneg_right _ hp
        exact hlin.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM zero_le_two) hu.le)
      _ = _ := by
        rw [mul_assoc, show -(1:ℝ)/2 = 1 + -(3:ℝ)/2 by norm_num,
          Real.rpow_add hu, Real.rpow_one]
  · exact mul_le_mul_of_nonneg_right (h.trans (min_le_left _ _)) hp

theorem fractional_integrable {a : ℂ} (ha : 0 ≤ a.re) :
    IntegrableOn (fractionalIntegrand a) (Set.Ioi 0) volume := by
  have hm : Measurable (fractionalIntegrand a) := by
    unfold fractionalIntegrand
    fun_prop
  refine Integrable.mono' (fractionalMajorant_integrable ‖a‖) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact fractionalIntegrand_bound ha le_rfl hu

/-- Continuity up to the imaginary axis, including the origin. -/
theorem fractional_continuous :
    ContinuousOn (fun a : ℂ => ∫ u in Set.Ioi (0:ℝ), fractionalIntegrand a u)
      {a | 0 ≤ a.re} := by
  intro a _
  have hnear : ∀ᶠ z in 𝓝 a, ‖z‖ < ‖a‖ + 1 :=
    (continuous_norm.tendsto a).eventually_lt_const (lt_add_one _)
  refine continuousWithinAt_of_dominated (F := fractionalIntegrand)
    ?_ ?_ (fractionalMajorant_integrable (‖a‖ + 1)) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (fractional_integrable hz).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with z hz hnorm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact fractionalIntegrand_bound hz hnorm.le hu
  · refine Eventually.of_forall fun u => ?_
    have hc : Continuous (fun z : ℂ => fractionalIntegrand z u) := by
      unfold fractionalIntegrand
      fun_prop
    exact hc.continuousWithinAt

end Parabolic
