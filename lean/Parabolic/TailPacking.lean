-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- A bounded integrand vanishing below D packs on every ball, provided the
total mass is at most G D^s and s ≥ 1. No information about the boundary at D is needed. -/
theorem large_scale_packing {δ : Diff d} {μ : Measure (Point d)}
    {s D G : ℝ} (hs : 1 ≤ s) (hD : 0 < D) (hG : 0 < G)
    (hm : μ univ ≤ ENNReal.ofReal (G * D ^ s))
    {g : Point d → ℝ → ℝ≥0∞}
    (hg : ∀ q ∈ μ.support, ∀ r : ℝ, 0 < r → g q r ≤ 1)
    (hsmall : ∀ q ∈ μ.support, ∀ r : ℝ, 0 < r → r < D → g q r = 0) :
    Packing δ μ s g G := by
  intro p _hp R hR
  have hsupp : ∀ᵐ q ∂μ, q ∈ μ.support := Measure.support_mem_ae (μ := μ)
  have hsupp_ball : ∀ᵐ q ∂(μ.restrict (ball δ p R)), q ∈ μ.support :=
    ae_restrict_of_ae hsupp
  by_cases hRD : R ≤ D
  · have hinner : ∀ q ∈ μ.support,
        (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r) = 0 := by
      intro q hq
      have hzero : (fun r => g q r / ENNReal.ofReal r)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun _ => 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        simp [hsmall q hq r hr.1 (lt_of_lt_of_le hr.2 hRD)]
      rw [lintegral_congr_ae hzero, lintegral_zero]
    have houter : (fun q => ∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r)
        =ᵐ[μ.restrict (ball δ p R)] fun _ => 0 := by
      filter_upwards [hsupp_ball] with q hq
      exact hinner q hq
    rw [lintegral_congr_ae houter, lintegral_zero]
    exact zero_le
  · have hDR : D < R := not_le.mp hRD
    have hinner : ∀ q ∈ μ.support,
        (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r) ≤ ENNReal.ofReal (R / D) := by
      intro q hq
      calc (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r)
          ≤ ∫⁻ _ in Ioo (0 : ℝ) R, (ENNReal.ofReal D)⁻¹ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            by_cases hlt : r < D
            · simp [hsmall q hq r hr.1 hlt]
            · have hle : D ≤ r := not_lt.mp hlt
              calc g q r / ENNReal.ofReal r
                  = g q r * (ENNReal.ofReal r)⁻¹ := div_eq_mul_inv _ _
                _ ≤ 1 * (ENNReal.ofReal r)⁻¹ :=
                    mul_le_mul_of_nonneg_right (hg q hq r hr.1) zero_le
                _ = (ENNReal.ofReal r)⁻¹ := one_mul _
                _ ≤ (ENNReal.ofReal D)⁻¹ :=
                    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)
        _ = (ENNReal.ofReal D)⁻¹ * ENNReal.ofReal R := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
        _ = ENNReal.ofReal D⁻¹ * ENNReal.ofReal R := by
            rw [← ENNReal.ofReal_inv_of_pos hD]
        _ = ENNReal.ofReal (D⁻¹ * R) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le)]
        _ = ENNReal.ofReal (R / D) := by
            rw [div_eq_mul_inv, mul_comm]
    have h1 : 1 ≤ R / D := (one_le_div hD).mpr hDR.le
    have hpow : R / D ≤ (R / D) ^ s := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hs
    have hmul_pow : (R / D) ^ s * D ^ s = R ^ s := by
      rw [← Real.mul_rpow (div_nonneg hR.le hD.le) hD.le, div_mul_cancel₀ R hD.ne']
    have hreal : (R / D) * (G * D ^ s) ≤ G * R ^ s := by
      calc (R / D) * (G * D ^ s)
          ≤ (R / D) ^ s * (G * D ^ s) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg hG.le (Real.rpow_nonneg hD.le s))
        _ = G * ((R / D) ^ s * D ^ s) := by ring
        _ = G * R ^ s := by rw [hmul_pow]
    calc (∫⁻ q in ball δ p R, (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r) ∂μ)
        ≤ ∫⁻ _ in ball δ p R, ENNReal.ofReal (R / D) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsupp_ball] with q hq
          exact hinner q hq
      _ = ENNReal.ofReal (R / D) * μ (ball δ p R) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (R / D) * ENNReal.ofReal (G * D ^ s) :=
          mul_le_mul_of_nonneg_left ((measure_mono (subset_univ _)).trans hm) zero_le
      _ = ENNReal.ofReal ((R / D) * (G * D ^ s)) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hR.le hD.le)]
      _ ≤ ENNReal.ofReal (G * R ^ s) := ENNReal.ofReal_le_ofReal hreal
end Parabolic
