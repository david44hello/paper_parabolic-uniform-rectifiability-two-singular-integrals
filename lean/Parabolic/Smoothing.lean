-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PacketScale
public import Parabolic.PacketOperator
public import Parabolic.SchwartzDiff
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap ContDiff
variable {k : ℕ}

/-- The dilation has homogeneous dimension k+2. -/
def scaledProfile (g : Point k → ℂ) (r : ℝ) (p : Point k) : ℂ :=
  (↑(r ^ (-(k:ℝ)-2)) : ℂ) * g (scale r⁻¹ p)

/-- Smooth a real height against a complex Schwartz function. -/
def smoothHeight (v : Point k → ℝ) (g : Point k → ℂ) (r : ℝ) (p : Point k) : ℂ :=
  ∫ q, (v q : ℂ) * scaledProfile g r (par p q)

def heightWeight (k : ℕ) (p : Point k) : ℝ := (1+gauge p)^(-((k+4:ℕ):ℝ))

theorem heightWeight_pos (k : ℕ) (p : Point k) : 0 < heightWeight k p :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (gauge_nonneg p)) _

theorem scale_translate_sub (p q h : Point k) (r : ℝ) :
    scale r (par (p-h) q) = scale r (par p q) - scale r h := by
  rw [par,par,sub_right_comm]
  ext <;> simp [scale,smul_sub,mul_sub]

theorem scale_translate_add (p q h : Point k) (r : ℝ) :
    scale r (par (p+h) q) = scale r (par p q) + scale r h := by
  have he : par (p+h) q = par p q + h := by unfold par; abel
  rw [he]
  ext <;> simp [scale,smul_add,mul_add]

end Parabolic
