-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCountProduct
public import Parabolic.TimeCountSquare
public import Parabolic.TimeCardProjection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- Section 7. A positive time counting constant at any exponent greater
than one half and the even heat bound imply the square estimate. -/
theorem timeCount_square {d k : ℕ} {C M α c : ℝ} (hh : Inputs.HLYY11i (groupDiff d))
    (hCao : Inputs.Cao31 d k) (hk : k < d)
    (hC : 0 < C) (hM : 0 < M) (hα : 1/2 < α) (hc : 0 < c) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → TimeCount μ α c →
      Square par μ s k K := by
  intro s
  exact timeCount_square_of_dimension hh hCao hk rfl hC hM hα hc
    (fun _ hσ h0 hd _ _ hsup ht => time_count_product_dimension_le hσ h0 hd hsup rfl hα hc ht)

end Parabolic
