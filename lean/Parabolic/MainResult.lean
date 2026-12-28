-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddAntiSum
public import Parabolic.OddSymmetricSum
public import Parabolic.OddInterval
public import Parabolic.OddMainAssembly

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- Uniform interval testing, using the same selected plane for each pair
of local errors and allowing arbitrary finite ranges of scales. -/
theorem Odd.interval_bounds {d k : ℕ} {s C M : ℝ} (ha : Inputs.AHPar d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    Odd.IntervalBounds d k s C M := by
  exact Odd.interval_of_local ha hc hk hs hC hM
    (fun N _ _ _ hA hB hP => Odd.anti_l1 d k N hs hA hB hC hP)
    (fun N _ _ _ hA hB hP => Odd.symmetric_l1 d k N hs hA hB hC hP)

/-- The general spatially odd estimate in the parabolic part of Theorem 3.1. -/
theorem square_to_odd {d k : ℕ} {C M : ℝ} (ha : Inputs.AHPar d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d)))) (hu : Inputs.HLYYUniform d)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      Square par μ ((k:ℝ)+2) k M → ∀ K : Point d → ℝ, OddClass ((k:ℝ)+2) B K →
        MaxBound par μ K L := by
  have hs : 0 < (k:ℝ)+2 := by positivity
  obtain ⟨N,hN,hann⟩ := (Odd.interval_bounds ha hc hk rfl hC hM).annular hs hC B
  obtain ⟨L,hL,hmax⟩ := Odd.odd_max_of_annular hu hC hs B hN
  exact ⟨L,hL,fun μ hμ hsq K hK => hmax μ hμ K hK (hann μ hμ hsq K hK)⟩

/-- Theorem 1.1. Under the displayed literature hypotheses, ADR and Criterion with
positive bounds, the maximal estimates include every real kernel satisfying OddClass s B K. -/
theorem main_result (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : MainTarget := by
  exact Odd.main_of_interval_bounds
    (fun d k hk _ _ hC hM => Odd.interval_bounds (ht d (by omega)) (hf d k hk) hk rfl hC hM)
    hh hj hg hr hc ha hb hu

end Parabolic
