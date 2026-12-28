-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LimitKernel

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {B : Set (Point d)} {f g : Point d → ℝ}

/-- Disjoint pointwise supports imply orthogonality in L². -/
theorem inner_eq_zero_of_disjoint_support (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hdisj : Disjoint (Function.support f) (Function.support g)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = 0 := by
  rw [LimitKernel.inner_eq]
  have he (x : Point d) : g x * f x = 0 := by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hgx : g x = 0 := by_contra fun h => Set.disjoint_left.mp hdisj hx h
      rw [hgx, zero_mul]
  simp_rw [he, integral_zero]

/-- A mean-zero L² test supported on B pairs only with the deviation of f
from a constant on B. The centering constant is arbitrary. -/
theorem local_pair_bound_const (hB : MeasurableSet B) (hfin : μ B < ∞)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hnorm : ‖hg.toLp g‖ ≤ 1)
    (hgB : Function.support g ⊆ B) (hzero : (∫ x, g x ∂μ) = 0) (c : ℝ) :
    ENNReal.ofReal ((inner ℝ (hf.toLp f) (hg.toLp g)) ^ 2) ≤
      ∫⁻ p in B, ENNReal.ofReal ((f p - c)^2) ∂μ := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hfin.ne
  have hgi : Integrable g μ :=
    (integrableOn_iff_integrable_of_support_subset hgB).mp
      ((hg.restrict B).integrable (by norm_num))
  let u := fun p => f p - c
  have hu : MemLp u 2 (μ.restrict B) := (hf.restrict B).sub (memLp_const c)
  have hv : MemLp (B.indicator u) 2 μ :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr hu
  have he (p : Point d) : g p * B.indicator u p = g p * f p - g p * c := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, ← mul_sub]
    · have hgp : g p = 0 := by_contra fun h => hp (hgB h)
      simp [hgp]
  have hpair : inner ℝ (hf.toLp f) (hg.toLp g) =
      inner ℝ (hv.toLp (B.indicator u)) (hg.toLp g) := by
    have hgf : Integrable (fun x => g x * f x) μ := hg.integrable_mul hf
    rw [LimitKernel.inner_eq, LimitKernel.inner_eq]
    simp_rw [he]
    rw [integral_sub hgf (hgi.mul_const c), integral_mul_const,
      hzero, zero_mul, sub_zero]
  have hcs : |inner ℝ (hf.toLp f) (hg.toLp g)| ≤ ‖hv.toLp (B.indicator u)‖ := by
    rw [hpair]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs] at hsq
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne,
    eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet,
    eLpNorm_two_sq_eq_ofReal_integral hu,
    ofReal_integral_eq_lintegral_ofReal hu.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]

/-- The squared pairing is bounded by the local variance of f on B. -/
theorem local_pair_bound (hB : MeasurableSet B) (_hp : 0 < μ B) (hfin : μ B < ∞)
    (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hnorm : ‖hg.toLp g‖ ≤ 1) (hgB : Function.support g ⊆ B)
    (hzero : (∫ x, g x ∂μ) = 0) :
    ENNReal.ofReal ((inner ℝ (hf.toLp f) (hg.toLp g)) ^ 2) ≤
      ∫⁻ p in B, ENNReal.ofReal ((f p - (⨍ q in B, f q ∂μ))^2) ∂μ :=
  local_pair_bound_const hB hfin hf hg hnorm hgB hzero _

end Parabolic
