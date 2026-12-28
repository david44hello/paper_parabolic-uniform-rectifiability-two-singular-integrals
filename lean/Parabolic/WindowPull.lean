-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowPair
public import Parabolic.EmbedOps

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {ν : Measure (Point d)} {c : ℝ}

/-- The plane chart is a measurable embedding, so this pullback holds
for arbitrary real functions, even without an integrability hypothesis. -/
theorem integral_pull_linearChart (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (g : Point d → ℝ) :
    (∫ p, g p ∂ν) = c * ∫ p : Point k, g (linearChart L p) := by
  rw [hν, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    (measurableEmbedding_linearChart L).integral_map]

/-- The annular heat kernel agrees exactly on the plane, including at
both cutoff boundaries and on the time-zero slice. -/
theorem window_heat_linearChart (L : Space k →ₗᵢ[ℝ] Space d) (s a b : ℝ) (p q : Point k) :
    window a b (par (linearChart L p) (linearChart L q)) *
      heat s (par (linearChart L p) (linearChart L q)) =
    window a b (par p q) * heat s (par p q) := by
  have hh : heat s (par (linearChart L p) (linearChart L q)) = heat s (par p q) := by
    rw [par_linearChart_diff]
    exact congrFun (heat_comp_linearChart L s) (par p q)
  rw [hh]
  simp only [window, (par_linearChart L).distance]

/-- Each integration contributes one copy of the constant density. -/
theorem windowPair_pull (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (s : ℝ) (g v : Point d → ℝ) (a b : ℝ) :
    windowPair ν s g v a b =
      c^2 * windowPair volume s (g ∘ linearChart L) (v ∘ linearChart L) a b := by
  unfold windowPair
  rw [integral_pull_linearChart L hc hν]
  simp_rw [integral_pull_linearChart L hc hν, window_heat_linearChart L,
    Function.comp_apply, mul_assoc c]
  rw [integral_const_mul, ← mul_assoc, ← sq]

end Parabolic
