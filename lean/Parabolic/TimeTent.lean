-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent

def hat (w : ℝ) (j : ℤ) (t : ℝ) := max (1 - |t / w - (j:ℝ)|) 0

def mass (ν : Measure ℝ) (w : ℝ) (j : ℤ) := ∫ t, hat w j t ∂ν

def cost (x y : ℝ) := (x - y)^2 / (x + y)

def entropy (w x : ℝ) := x * Real.log (x / w)

def total (ν : Measure ℝ) (w : ℝ) := ∑' j : ℤ, entropy w (mass ν w j)

def energy (ν : Measure ℝ) (w : ℝ) := ∑' j : ℤ, cost (mass ν w j) (mass ν w (j+1))

end TimeTent

end Parabolic
