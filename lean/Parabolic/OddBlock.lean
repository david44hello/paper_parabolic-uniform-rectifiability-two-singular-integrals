-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddHeat
public import Parabolic.ScalarPiece
public import Parabolic.Profiles

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Odd

/-- An unscaled test and its first two ordinary derivatives. -/
structure SmoothBlock {d : ℕ} (B : ℝ) (H : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  bound : ∀ z, |H z| ≤ B
  first : ∀ z, ‖fderiv ℝ H z‖ ≤ B
  second : ∀ z, ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ B

def spatialOdd {d : ℕ} (H : Point d → ℝ) := ∀ x t, H (-x,t) = -H (x,t)

def shellCut (u : ℝ) := χ (2*u) - χ u

def raw {d : ℕ} (s r : ℝ) (K : Point d → ℝ) (z : Point d) : ℝ :=
  shellCut (gauge z) * (r^s * K (scale r z))

def anti {d : ℕ} (H : Point d → ℝ) (z : Point d) : ℝ := (H z - H (-z))/2
def symm {d : ℕ} (H : Point d → ℝ) (z : Point d) : ℝ := (H z + H (-z))/2

/-- Subtract a rescaled copy. On a vertical k-plane at s=k+2
the resulting convolution has vanishing first variation. -/
def cancel {d : ℕ} (s a : ℝ) (H : Point d → ℝ) (z : Point d) : ℝ :=
  H z - a^(s-1) * H (scale a z)

end Odd

end Parabolic
