-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowHeat
public import Parabolic.ProductHeight

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- A symmetric annular cutoff, with a first moment on the outer variable.
For compactly supported g the difference keeps both points bounded. -/
def windowPair (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ) (a b : ℝ) : ℝ :=
  ∫ p, (∫ q, (g p-g q) * (window a b (par p q) * heat s (par p q)) ∂μ) * v p ∂μ

end Parabolic
