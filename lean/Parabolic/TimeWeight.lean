-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentMass
public import Parabolic.ParScalar

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
variable {d : ℕ}

def weight (p : Point d) : ℝ := max (2 - gauge p) 0

def lineMeasure (μ : Measure (Point d)) : Measure ℝ :=
  (μ.withDensity (fun p => ENNReal.ofReal ((weight p)^2))).map Prod.snd

theorem weight_nonneg (p : Point d) : 0 ≤ weight p := le_max_right _ _
theorem weight_le (p : Point d) : weight p ≤ 2 :=
  max_le (sub_le_self _ (gauge_nonneg _)) zero_le_two

theorem weight_cont : Continuous (weight : Point d → ℝ) :=
  (continuous_const.sub continuous_gauge).max continuous_const

theorem weight_vanish {p : Point d} (h : 2 ≤ gauge p) : weight p = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem weight_lip {n : ℕ} (p q : Point (n+n)) :
    |weight p - weight q| ≤ gauge (groupDiff n p q) := by
  have h₁ := group_triangle n p q 0
  have h₂ := group_triangle n q p 0
  rw [groupDiff_zero_right,groupDiff_zero_right] at h₁
  rw [groupDiff_zero_right,groupDiff_zero_right,gauge_groupDiff_comm q p] at h₂
  have hn := gauge_nonneg (groupDiff n p q)
  unfold weight
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

end TimeTent

end Parabolic
