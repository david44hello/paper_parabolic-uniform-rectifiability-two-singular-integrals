-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HalfHeat
public import Parabolic.HalfEndpoint

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- The second time test of Section 7 fails at exponent one half, even
with bounded maximal truncations of all the spatially odd kernels. -/
theorem sharp_time (hh : Inputs.HoffmanJaye71A) {d k : ℕ} (hk : k < d) :
    let s := (k:ℝ)+2
    ∃ (μ : Measure (Point d)) (C c P : ℝ),
      0 < C ∧ 0 < c ∧ 0 < P ∧ ADR par s C μ ∧ (∀ R, Below par μ R) ∧
      TimeCount μ (1/2) c ∧ Annular par μ (evenHeat s) P ∧
      (∀ (B : ℕ → ℝ) (K : Point d → ℝ), OddClass s B K →
        ∃ M : ℝ, 0 < M ∧ MaxBound par μ K M) ∧
      ∀ M : ℝ, ¬ Square par μ s k M := by
  intro s
  obtain ⟨μ,C,c,hC,hc,hμ,hD,ht,hkerns,hn⟩ := half_endpoint hh hk
  obtain ⟨P,hP,hheat⟩ := even_of_odd μ s (by unfold s; positivity) hμ hkerns
  exact ⟨μ,C,c,P,hC,hc,hP,hμ,hD,ht,hheat,hkerns,hn⟩

end Parabolic
