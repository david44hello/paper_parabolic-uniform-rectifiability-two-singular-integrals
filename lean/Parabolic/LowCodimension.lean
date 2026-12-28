-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SquareHeat
public import Parabolic.SquareMax
public import Parabolic.HighCodimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

theorem HSDC.increase {d k : ℕ} {μ : Measure (Point d)} {s C ε M N : ℝ}
    (h : HSDC par μ s C k ε M) (hle : M ≤ N) : HSDC par μ s C k ε N := by
  intro p hp R hR
  exact (h p hp R hR).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hR.le _)))

/-- Theorem 1.2 for k < d ≤ k + 2. The same positive bound controls
the HSDC packing and both annular tests in the forward direction.
Each positive HSDC threshold is allowed in the reverse direction. -/
theorem low_codimension (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → d ≤ k + 2 → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d)))) :
    LowCodimTarget := by
  intro d k hk hd s C M hC hM
  have hp : 0 < d := by omega
  constructor
  · obtain ⟨ε,G,hε,hG,h⟩ := square_to_hsdc (hc d k hk hd) (ha d hp) (hj d hp) hk hC hM
    obtain ⟨P,hP,ht⟩ := square_to_heat (hr d k hk hd) (hc d k hk hd) (ha d hp) (hb d hp) hk hC hM
    refine ⟨max G P,ε,lt_max_of_lt_left hG,hε,?_⟩
    intro μ hμ hS
    obtain ⟨hf,he⟩ := ht μ hμ hS
    exact ⟨(h μ hμ hS).increase (le_max_left _ _),hf.increase (le_max_right _ _),
      he.increase (le_max_right _ _)⟩
  · intro ε hε
    exact low_codimension_square (hh d hp) (hj d hp) (hg d k hk hd) hk hd hC hM hε

/-- Both codimension ranges, with the same list of external hypotheses.
The high-codimension examples are also available without hypotheses. -/
theorem codimension_threshold (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → d ≤ k + 2 → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d)))) :
    LowCodimTarget ∧ HighCodimTarget :=
  ⟨low_codimension hh hj hg hr hc ha hb,high_codimension⟩

end Parabolic
