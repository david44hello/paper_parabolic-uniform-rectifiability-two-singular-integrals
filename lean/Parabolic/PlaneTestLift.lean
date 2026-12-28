-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EmbedOps
public import Parabolic.HeatRadial

@[expose] public section
open Set
open scoped ContDiff
noncomputable section
namespace Parabolic

variable {k d : ℕ}

/-- The chart retraction applies the spatial adjoint and preserves time. -/
theorem contDiff_linearChartInv (L : Space k →ₗᵢ[ℝ] Space d) :
    ContDiff ℝ ∞ (linearChartInv L) :=
  ((ContinuousLinearMap.adjoint L.toContinuousLinearMap).contDiff.comp
    contDiff_fst).prodMk contDiff_snd

/-- At small gauge the ambient Lipschitz bound suffices. At larger gauge
the global bound on the function controls its oscillation. -/
theorem smooth_compact_par_lipschitz {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q, |g p - g q| ≤ B * gauge (par p q) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hg.continuous
  let B := max (L : ℝ) (2 * |A| + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro p q
  by_cases h : gauge (par p q) ≤ 1
  · have hd : dist p q ≤ gauge (par p q) := by
      rw [dist_eq_norm]
      exact HeatRadial.norm_le_gauge (par p q) h
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul_of_le hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (gauge_nonneg _))
  · have hb (z : Point d) : |g z| ≤ |A| := (hA z).trans (le_abs_self _)
    refine (abs_sub _ _).trans (le_trans ?_ (le_mul_of_one_le_right hB.le (not_le.mp h).le))
    exact le_trans (by linarith only [hb p, hb q] : |g p| + |g q| ≤ 2 * |A| + 1)
      (le_max_right _ _)

/-- Extend a smooth compactly supported plane test to the ambient space.
The cutoff equals one on the chart image of the original support. -/
theorem plane_test_lift (L : Space k →ₗᵢ[ℝ] Space d) {ψ : Point k → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ p, g (linearChart L p) = ψ p) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ p q, |g p - g q| ≤ B * gauge (par p q) := by
  have hL : Continuous (linearChart L) :=
    (L.continuous.comp continuous_fst).prodMk continuous_snd
  have hK : IsCompact (linearChart L '' tsupport ψ) :=
    (show IsCompact (tsupport ψ) from hc).image hL
  obtain ⟨R, hR, hsub⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Point d)
  let χ : ContDiffBump (0 : Point d) := ⟨R, R + 1, hR, lt_add_one _⟩
  let g := fun q : Point d => χ q * ψ (linearChartInv L q)
  have hg : ContDiff ℝ ∞ g := χ.contDiff.mul (hψ.comp (contDiff_linearChartInv L))
  have hgc : HasCompactSupport g :=
    χ.hasCompactSupport.mul_right (f' := ψ ∘ linearChartInv L)
  refine ⟨g, hg, hgc, ?_, smooth_compact_par_lipschitz hg hgc⟩
  intro p
  unfold g
  rw [linearChartInv_linearChart]
  by_cases hp : ψ p = 0
  · rw [hp, mul_zero]
  · have hχ : χ (linearChart L p) = 1 :=
      χ.one_of_mem_closedBall (hsub (mem_image_of_mem _ (subset_tsupport ψ hp)))
    rw [hχ, one_mul]

end Parabolic
