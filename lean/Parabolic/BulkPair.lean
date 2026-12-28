-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PairIntegrable
public import Parabolic.WindowSymmetry
public import Parabolic.LostHeatBound

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- The symmetrized height pairing on a bounded region, evaluated with an
optional scalar factor m on the difference. -/
def weightedPair (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (R : ℝ) (m : Point d → ℝ) : ℝ :=
  let ρ := μ.restrict (ball par 0 R)
  (∫ z : Point d × Point d, (v z.1-v z.2) * (g z.1-g z.2) *
    heat s (par z.1 z.2) * m (par z.1 z.2) ∂ρ.prod ρ) / 2

def bulkPair (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ) (R : ℝ) : ℝ :=
  weightedPair μ s g v R (fun _ => 1)

def outerFactor (b : ℝ) (z : Point d) : ℝ := χ (3 - 2 * gauge z / b)

def outerPair (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ) (b : ℝ) : ℝ :=
  weightedPair μ s g v (2*b) (outerFactor b)

end Parabolic
