-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Multiplier

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace
variable {k : ℕ}

def spatialTimeDot (p y : Point k) : ℝ := inner ℝ p.1 y.1 + p.2 * y.2

/-- The inverse Fourier convention of Mathlib has the factor 2π in the phase. -/
def packetWave (p y : Point k) : ℂ :=
  Complex.exp (↑(2 * Real.pi * spatialTimeDot p y) * Complex.I)

def packet (f : Point k → ℂ) (p : Point k) : ℂ :=
  ∫ y : Point k, packetWave p y * f y

def packetSymbol (y : Point k) : ℝ :=
  heatSymbol ((2*Real.pi) • y.1) (2*Real.pi * y.2)

def heatDifference (f : Point k → ℂ) (p w : Point k) : ℂ :=
  ((2:ℂ)*f p - f (p+w) - f (p-w)) / 2 * (heat ((k:ℝ)+2) w : ℂ)

def heatOperator (f : Point k → ℂ) (p : Point k) : ℂ :=
  ∫ w : Point k, heatDifference f p w

end Parabolic
