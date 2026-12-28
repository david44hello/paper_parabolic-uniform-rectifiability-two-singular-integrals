-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatApprox
public import Parabolic.Exhaustion
public import Parabolic.GlobalSupport
public import Parabolic.BetaControl

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C : ℝ} {μ : ℕ → Measure (Point d)}

/-- Uniform power growth controls each compact set, independently of
the support diameters. -/
private theorem flat_compact_mass (hs : 0 < s) (hC : 0 < C)
    (hμ : ∀ j, ADR par s C (μ j)) (K : Set (Point d)) (hK : IsCompact K) :
    ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A := by
  obtain ⟨G,_,hg⟩ := par_upper_growth_all_centers d hs hC
  have hc : Continuous (fun q : Point d => gauge (par 0 q)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨b,hb⟩ := hK.bddAbove_image hc.continuousOn
  have hsub : K ⊆ ball par 0 (|b|+1) := by
    intro q hq
    have h : gauge (par 0 q) ≤ b := hb (mem_image_of_mem _ hq)
    exact (h.trans (le_abs_self b)).trans_lt (lt_add_one _)
  exact ⟨G * (|b|+1)^s, fun j =>
    (measure_mono hsub).trans (hg (μ j) (hμ j) 0 _ (by positivity))⟩

/-- A centered sequence with uniform ADR data and diverging diameters
has a global weakly convergent subsequence retaining the origin. -/
theorem flat_compactness (hs : 0 < s) (hC : 0 < C)
    (hμ : ∀ j, ADR par s C (μ j)) (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, Below par (μ j) r) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Point d)), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν univ := by
  obtain ⟨ν,φ,_,hφ,hν,hw,_⟩ :=
    weak_global_subsequence (fun j => (hμ j).regular) hz (flat_compact_mass hs hC hμ)
  have hdiam (r : ℝ) : ∀ᶠ j in atTop, Below par ((μ ∘ φ) j) r := by
    filter_upwards [hφ.tendsto_atTop.eventually (hd (max r 1) (lt_max_of_lt_right zero_lt_one))]
      with j hj
    exact hj.mono (le_max_left _ _)
  refine ⟨φ,ν,hφ,hν,?_,hw⟩
  exact weakOn_zero_mem_support_global (fun j => hμ (φ j)) hdiam hν hw (fun j => hz (φ j))

end Parabolic
