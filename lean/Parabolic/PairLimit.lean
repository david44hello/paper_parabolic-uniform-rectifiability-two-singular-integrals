-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open Filter Topology
namespace Parabolic

/-- A real tail controlled by A/R converges with the same error bound at
every admissible radius. -/
theorem exists_limit_of_tail {u : ℝ → ℝ} {A R0 : ℝ} (hA : 0 ≤ A) (hR : 0 < R0)
    (hu : ∀ R : ℝ, R0 ≤ R → ∀ S : ℝ, R ≤ S → |u S - u R| ≤ A / R) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ R : ℝ, R0 ≤ R → |L - u R| ≤ A / R := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hr : R0 ≤ R0 + A / ε := le_add_of_nonneg_right (div_nonneg hA hε.le)
    refine ⟨R0 + A / ε, fun S hS => ?_⟩
    rw [Real.dist_eq]
    refine (hu _ hr S hS).trans_lt ?_
    rw [div_lt_iff₀ (hR.trans_le hr), mul_comm, ← div_lt_iff₀ hε]
    exact lt_add_of_pos_left _ hR
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,hL,?_⟩
  intro R hr
  exact le_of_tendsto (hL.sub_const (u R)).abs
    ((eventually_ge_atTop R).mono (hu R hr))

/-- Use the canonical limit directly in the quantitative tail estimate. -/
theorem limUnder_of_tail {u : ℝ → ℝ} {A R0 : ℝ} (hA : 0 ≤ A) (hR : 0 < R0)
    (hu : ∀ R : ℝ, R0 ≤ R → ∀ S : ℝ, R ≤ S → |u S - u R| ≤ A / R) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      ∀ R : ℝ, R0 ≤ R → |limUnder atTop u - u R| ≤ A / R := by
  obtain ⟨L,hL,hbound⟩ := exists_limit_of_tail hA hR hu
  rw [hL.limUnder_eq]
  exact ⟨hL,hbound⟩

end Parabolic
