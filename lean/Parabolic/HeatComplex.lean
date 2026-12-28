-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit

@[expose] public section
open MeasureTheory Set
open scoped SchwartzMap ContDiff
noncomputable section
namespace Parabolic

variable {k : ℕ}

/-- The symmetric heat difference commutes with real-linear projections
because both the kernel and the coefficients are real. -/
theorem heatDifference_projection (L : ℂ →L[ℝ] ℝ) (g : Point k → ℂ) (p w : Point k) :
    L (heatDifference g p w) =
      (2 * L (g p) - L (g (p+w)) - L (g (p-w))) / 2 * heat ((k:ℝ)+2) w := by
  have htwo (z : ℂ) : L (2 * z) = 2 * L z := by simp only [two_mul, map_add]
  have hhalf (z : ℂ) : L (z / 2) = L z / 2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm, ← htwo,
      mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  rw [heatDifference, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul,
    hhalf, map_sub, map_sub, htwo, mul_comm]

/-- Extension of the compact heat equation to complex mean-zero tests. -/
theorem compact_complex {v : Point k → ℝ} (he : compactHeatEquation v)
    (g : 𝓢(Point k, ℂ)) (hc : HasCompactSupport g) (h0 : (∫ p, g p) = 0)
    (hi : ∀ p, Integrable (heatDifference g p) volume)
    (hg : Integrable (fun p => (v p : ℂ) * heatOperator g p) volume) :
    (∫ p, (v p : ℂ) * heatOperator g p) = 0 := by
  have htest (L : ℂ →L[ℝ] ℝ) : L (∫ p, (v p : ℂ) * heatOperator g p) = 0 := by
    have hs : ContDiff ℝ ∞ (fun p => L (g p)) := L.contDiff.comp (g.smooth ⊤)
    have hcomp : HasCompactSupport (fun p => L (g p)) := hc.comp_left (map_zero L)
    have hmean : (∫ p, L (g p)) = 0 := by
      rw [L.integral_comp_comm (g.continuous.integrable_of_hasCompactSupport hc), h0, map_zero]
    rw [← L.integral_comp_comm hg]
    refine Eq.trans ?_ (he (fun p => L (g p)) hs hcomp hmean)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [← Complex.real_smul, map_smul, smul_eq_mul, heatOperator]
    rw [← L.integral_comp_comm (hi p)]
    simp only [heatDifference_projection]
  exact Complex.ext (htest Complex.reCLM) (htest Complex.imCLM)

end Parabolic
