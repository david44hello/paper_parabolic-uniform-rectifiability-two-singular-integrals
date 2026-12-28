-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddPacket
public import Parabolic.OddSymmetric
public import Parabolic.OddMainAssembly

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace Odd.Heis
variable {n : ℕ}

/-- Subtract a displacement by right multiplication. -/
def shift (x z : Point (n+n)) := groupDiff n (-z) (-x)

/-- A test and its increments in the left-invariant metric. The last
estimate controls a moving right displacement in local coordinates. -/
structure Test (r B : ℝ) (g : Point (n+n) → ℝ) : Prop where
  size : ∀ x, |g x| ≤ B
  lip : ∀ x y, |g x - g y| ≤ B / r * gauge (groupDiff n x y)
  mixed : ∀ x y z, gauge z ≤ 4*r →
    |(g x - g (shift x z)) - (g y - g (shift y z))| ≤
      B / r^2 * gauge (groupDiff n x y) * gauge z
  move : ∀ x z w, gauge z ≤ 4*r → gauge w ≤ 4*r →
    |g (shift x z) - g (shift x w)| ≤
      B / r * ‖z.1 - w.1‖ + B / r^2 * |z.2 - w.2|

def conv (μ : Measure (Point (n+n))) (H : Point (n+n) → ℝ) (p : Point (n+n)) :=
  ∫ q, H (groupDiff n p q) ∂μ

def transport (s r t : ℝ) (g H : Point (n+n) → ℝ) (p q : Point (n+n)) : ℝ :=
  dilated s r H (groupDiff n p q) * (g p - g (shift p (scale (t/r) (groupDiff n p q))))

end Odd.Heis

end Parabolic
