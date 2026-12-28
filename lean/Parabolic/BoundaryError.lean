-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LimitKernel
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {ν : Measure (Point d)} {v g χ : Point d → ℝ} {A G ε : ℝ}

namespace BoundaryError

/-- Cauchy–Schwarz for the difference of two tests against one L² function. -/
theorem pairing {u w : Point d → ℝ} (hu : MemLp u 2 ν) (hχ : MemLp χ 2 ν)
    (hw : MemLp w 2 ν) (hε : 0 < ε)
    (happ : (∫ p, (u p - χ p)^2 ∂ν) ≤ ε^2) :
    |(∫ p, u p * w p ∂ν) - ∫ p, χ p * w p ∂ν| ≤
      ε * (eLpNorm w 2 ν).toReal := by
  have hd := hu.sub hχ
  have hnorm : LimitKernel.N ν (u - χ) ≤ ε := by
    rw [LimitKernel.norm_eq hd]
    exact (Real.sqrt_le_sqrt happ).trans_eq (Real.sqrt_sq hε.le)
  have he : (∫ p, u p * w p ∂ν) - (∫ p, χ p * w p ∂ν) =
      inner ℝ (hw.toLp w) (hd.toLp (u - χ)) := by
    rw [LimitKernel.inner_eq]
    simpa only [Pi.sub_apply, Pi.mul_apply, sub_mul] using
      (integral_sub (hu.integrable_mul hw) (hχ.integrable_mul hw)).symm
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm ENNReal.toReal_nonneg

end BoundaryError

/-- Replacing the unit-ball indicator by a continuous cutoff supported in
the double ball costs at most its local L² error times the two given bounds. -/
theorem boundary_error (hν : ν.Regular) (hm : Measurable v)
    (hv : MemLp v 2 (ν.restrict (ball par 0 2))) (hA : 0 < A)
    (hn : eLpNorm v 2 (ν.restrict (ball par 0 2)) ≤ ENNReal.ofReal A)
    (hgc : Continuous g) (hχc : Continuous χ) (hG : 0 < G)
    (hg : ∀ p ∈ ball par 0 2, |g p| ≤ G) (hχ : Function.support χ ⊆ ball par 0 2)
    (hε : 0 < ε) (happ : (∫ p in ball par 0 2,
      ((ball par 0 1).indicator (fun _ => (1 : ℝ)) p - χ p)^2 ∂ν) ≤ ε^2) :
    |(∫ p in ball par 0 1, g p * v p ∂ν) - ∫ p, (χ p * g p) * v p ∂ν| ≤ ε * G * A := by
  let B := ball par (0 : Point d) 2
  let S := ball par (0 : Point d) 1
  let w := fun p => g p * v p
  let u := S.indicator (fun _ => (1 : ℝ))
  have hB : MeasurableSet B := measurableSet_annulus measurableSet_Iio _
  have hS : MeasurableSet S := measurableSet_annulus measurableSet_Iio _
  have hSB : S ⊆ B := fun p hp => (show gauge (par 0 p) < 1 from hp).trans one_lt_two
  have hK := isCompact_closedBall_par (0 : Point d) 2
  have hsub : B ⊆ closedBall par 0 2 := fun p hp => (show gauge (par 0 p) < 2 from hp).le
  have hfin : ν B < ∞ := (measure_mono hsub).trans_lt hK.measure_lt_top
  have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hfin.ne
  have hu : MemLp u 2 (ν.restrict B) :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  have hc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact hK (hχ.trans hsub)
  have hχm : MemLp χ 2 (ν.restrict B) :=
    (hχc.memLp_of_hasCompactSupport (μ := ν) hc).restrict B
  have hwm : AEStronglyMeasurable w (ν.restrict B) := (hgc.measurable.mul hm).aestronglyMeasurable
  have hle : ∀ᵐ p ∂ν.restrict B, ‖w p‖ ≤ G * ‖v p‖ := by
    filter_upwards [ae_restrict_mem hB] with p hp
    rw [show w p = g p * v p from rfl, norm_mul, Real.norm_eq_abs (g p)]
    exact mul_le_mul_of_nonneg_right (hg p hp) (norm_nonneg _)
  have hw : MemLp w 2 (ν.restrict B) := hv.of_le_mul hwm hle
  have hnorm : (eLpNorm w 2 (ν.restrict B)).toReal ≤ G * A := by
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hG.le hA.le)
    rw [ENNReal.ofReal_mul hG.le]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwm hle 2).trans
      (mul_le_mul_of_nonneg_left hn zero_le)
  have hunit : (∫ p in B, u p * w p ∂ν) = ∫ p in S, g p * v p ∂ν := by
    have he (p) : u p * w p = S.indicator w p := by
      by_cases hp : p ∈ S <;> simp [u, hp]
    simp_rw [he]
    rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSB]
  have hcut : (∫ p in B, χ p * w p ∂ν) = ∫ p, (χ p * g p) * v p ∂ν := by
    simp only [w, mul_assoc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : χ p = 0 := by_contra fun h => hp (hχ h)
    rw [hz, zero_mul]
  have h := BoundaryError.pairing hu hχm hw hε happ
  rw [hunit, hcut] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hnorm hε.le).trans_eq (mul_assoc ε G A).symm)

end Parabolic
