-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeWeight
public import Parabolic.TentWindow
public import Parabolic.ShiftedTime

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
variable {α : Type} {A : ℝ}

/-- A finite local comparison, summed with its actual masses. -/
theorem pair_sum (J : Finset α) (g e m : α → ℝ)
    (ha : 0 ≤ A) (he : ∀ u ∈ J, 0 ≤ e u) (hm : ∀ u ∈ J, 0 ≤ m u)
    (hb : ∀ u ∈ J, (g u)^2 ≤ A * e u * m u) :
    (∑ u ∈ J, g u)^2 ≤ A * (∑ u ∈ J, e u) * (∑ u ∈ J, m u) := by
  let f := fun u => Real.sqrt (A * e u)
  let h := fun u => Real.sqrt (m u)
  have hf (u) (hu : u ∈ J) : (f u)^2 = A * e u := Real.sq_sqrt (mul_nonneg ha (he u hu))
  have hh (u) (hu : u ∈ J) : (h u)^2 = m u := Real.sq_sqrt (hm u hu)
  have hs : |∑ u ∈ J, g u| ≤ ∑ u ∈ J, f u * h u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    apply le_of_sq_le_sq _ (by unfold f h; positivity)
    rw [sq_abs,mul_pow,hf u hu,hh u hu]
    exact hb u hu
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J f h
  rw [Finset.sum_congr rfl hf,Finset.sum_congr rfl hh,← Finset.mul_sum] at hcs
  exact (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) hs 2).trans hcs)

end TimeTent

end Parabolic
