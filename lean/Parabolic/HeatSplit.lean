-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet
public import Parabolic.Inputs.Published
public import Parabolic.WeightedGrowth
public import Parabolic.Radial
public import Parabolic.SchwartzDiff
public import Parabolic.SchwartzBound

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap ContDiff
variable {k : ℕ}

def nearHeat (w : Point k) : ℝ :=
  if gauge w < 1 then heat ((k:ℝ)+2) w else 0

def farHeat (w : Point k) : ℝ :=
  if gauge w < 1 then 0 else heat ((k:ℝ)+2) w

def nearDifference (ψ : Point k → ℂ) (p w : Point k) : ℂ :=
  ((2:ℂ)*ψ p - ψ (p+w) - ψ (p-w)) / 2 * (nearHeat w : ℂ)

def farDifference (ψ : Point k → ℂ) (p w : Point k) : ℂ :=
  ((2:ℂ)*ψ p - ψ (p+w) - ψ (p-w)) / 2 * (farHeat w : ℂ)

def centerHeat (p : Point k) : ℝ :=
  if gauge p < 2 then 0 else heat ((k:ℝ)+2) p

def smoothMoment (ψ : Point k → ℂ) : ℝ :=
  ∫ q, ‖ψ q‖ * (1+gauge q)^(k+4)

end Parabolic
