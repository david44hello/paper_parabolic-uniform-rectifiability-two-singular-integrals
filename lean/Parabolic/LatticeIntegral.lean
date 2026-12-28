-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LevelToIntegral
public import Parabolic.GridCoefficients
public import Parabolic.GridDominance
public import Parabolic.StoppedEstimate
public import Parabolic.GridCenters

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {Q R c J h s C P : ℝ}

/-- A uniform bound for the finite sums of real level integrals bounds
the nonnegative integral of the full series on the top cube. -/
theorem Lattice.lintegral_beta_tsum_le (G : Lattice μ S Q R c J)
    (hμ : ADR par s C μ) (hP : 0 < P)
    (hbound : ∀ n : ℕ, (∑ i ∈ Finset.range n, ∫ p in S, (G.beta k s h i p)^2 ∂μ) ≤
      P * μ.real S) :
    (∫⁻ p in S, ∑' i : ℕ, ENNReal.ofReal ((G.beta k s h i p)^2) ∂μ) ≤
      ENNReal.ofReal P * μ S := by
  have hfin := G.top_lt_top hμ
  have hm (i : ℕ) : AEMeasurable (fun p => ENNReal.ofReal ((G.beta k s h i p)^2))
      (μ.restrict S) :=
    ((G.measurable_beta k s h i).pow_const (2 : ℕ)).ennreal_ofReal.aemeasurable
  have he (i : ℕ) :
      (∫⁻ p in S, ENNReal.ofReal ((G.beta k s h i p)^2) ∂μ) =
        ENNReal.ofReal (∫ p in S, (G.beta k s h i p)^2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal ((G.beta_adapted k s h).integrable_sq hfin i)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [lintegral_tsum hm, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (hbound n)).trans_eq ?_
  rw [ENNReal.ofReal_mul hP.le, measureReal_def, ENNReal.ofReal_toReal hfin.ne]

/-- Integrate the pointwise level comparison over the top cube. Only the
discrete coefficients need to be measurable. -/
theorem lattice_integral (hQ : 2 ≤ Q) (hR : 0 < R) (hJ : 1 ≤ J) (hh : J + 1 ≤ h)
    (hs : 0 < s) (hk : k ≤ d) (hμ : ADR par s C μ) (G : Lattice μ S Q R c J)
    (hP : 0 < P)
    (hbound : ∀ n : ℕ, (∑ i ∈ Finset.range n, ∫ p in S, (G.beta k s h i p)^2 ∂μ) ≤
      P * μ.real S) :
    (∫⁻ p in S, (∫⁻ r in Ioo (0:ℝ) R, betaSq par μ s k p r / ENNReal.ofReal r) ∂μ) ≤
      ENNReal.ofReal (((h*Q)^(s+2)*Q)*P) * μ S := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  calc
    _ ≤ ∫⁻ p in S, ENNReal.ofReal ((h*Q)^(s+2)*Q) *
        (∑' i : ℕ, ENNReal.ofReal ((G.beta k s h i p)^2)) ∂μ :=
      setLIntegral_mono' G.meas_top fun _ hp => level_to_integral hQ hR hJ hh hs hk hμ G hp
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (h*Q)^(s+2)*Q), mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.lintegral_beta_tsum_le hμ hP hbound) zero_le

end Parabolic
