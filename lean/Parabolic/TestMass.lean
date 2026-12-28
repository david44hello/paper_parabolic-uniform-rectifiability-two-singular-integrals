-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {B : Set (Point d)} {g : Point d → ℝ}

/-- Cauchy–Schwarz against the indicator of the test set. -/
theorem test_mass_bound (hB : MeasurableSet B) (hfin : μ B ≠ ∞)
    (hg : MemLp g 2 μ) (hs : Function.support g ⊆ B) (hn : ‖hg.toLp g‖ ≤ 1) :
    (∫ p, |g p| ∂μ) ^ 2 ≤ μ.real B := by
  let f := B.indicator (fun _ => (1 : ℝ))
  have hf : MemLp f 2 μ := memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr hfin)
  have hpair : (∫ p, |g p| ∂μ) = ⟪hg.norm.toLp (fun p => ‖g p‖), hf.toLp f⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.norm.coeFn_toLp, hf.coeFn_toLp] with p hp hfp
    rw [hp, hfp, Real.inner_apply, Real.norm_eq_abs]
    by_cases h : p ∈ B
    · simp [f, h]
    · have hz : g p = 0 := by
        by_contra hne
        exact h (hs hne)
      simp [hz]
  have hgn : ‖hg.norm.toLp (fun p => ‖g p‖)‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_norm g hg.aestronglyMeasurable, ← Lp.norm_toLp g hg]
    exact hn
  have hfn : ‖hf.toLp f‖ = Real.sqrt (μ.real B) := by
    rw [Lp.norm_toLp]
    unfold f
    rw [eLpNorm_indicator_const hB.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top,
      eNorm_one, one_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow, measureReal_def]
  have hle : (∫ p, |g p| ∂μ) ≤ Real.sqrt (μ.real B) := by
    rw [hpair, ← hfn]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hgn)
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hle 2).trans_eq
    (Real.sq_sqrt measureReal_nonneg)

/-- A finite power bound on the test set supplies both the finiteness
needed for the indicator and the final estimate. -/
theorem test_mass_bound_of_growth {A r s : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hB : MeasurableSet B) (hupper : μ B ≤ ENNReal.ofReal (A * r ^ s))
    (hg : MemLp g 2 μ) (hs : Function.support g ⊆ B) (hn : ‖hg.toLp g‖ ≤ 1) :
    (∫ p, |g p| ∂μ) ^ 2 ≤ A * r ^ s :=
  (test_mass_bound hB (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper) hg hs hn).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hupper)

/-- For support-centered balls the growth constant can be chosen uniformly
over all ADR measures and all positive radii, including large radii. -/
theorem Homogeneous.test_mass_bound_ball {δ : Diff d} {s C : ℝ} (hδ : Homogeneous δ)
    (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ (g : Point d → ℝ) (hg : MemLp g 2 μ),
        Function.support g ⊆ ball δ x r → ‖hg.toLp g‖ ≤ 1 →
        (∫ p, |g p| ∂μ) ^ 2 ≤ A * r ^ s := by
  obtain ⟨A, hA, hu⟩ := hδ.upper_growth hs hC
  refine ⟨A, hA, ?_⟩
  intro μ hμ x hx r hr g hg hsub hn
  exact test_mass_bound_of_growth hA.le hr
    (measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio x)
    (hu μ hμ x hx r hr) hg hsub hn

end Parabolic
