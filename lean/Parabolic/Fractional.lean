-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- The time integral after taking the Fourier transform in space. -/
def fractionalIntegrand (a : ℂ) (u : ℝ) : ℂ :=
  (1 - Complex.exp (-a * (u : ℂ))) * ((u ^ (-(3:ℝ)/2) : ℝ) : ℂ)

/-- Frequency parameter with the Fourier phase in Section 5. -/
def frequencyParam {k : ℕ} (ξ : Space k) (τ : ℝ) : ℂ :=
  (↑(‖ξ‖ ^ 2) : ℂ) + τ * Complex.I

def heatSymbol {k : ℕ} (ξ : Space k) (τ : ℝ) : ℝ :=
  4 * Real.sqrt Real.pi * (4 * Real.pi)^((k:ℝ)/2) *
    (frequencyParam ξ τ ^ ((1:ℂ)/2)).re

end Parabolic
