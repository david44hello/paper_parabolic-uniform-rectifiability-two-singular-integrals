-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ}

/-- The trace records the dimension of the projected subspace. -/
theorem trace_starProjection (V : Submodule ℝ (Space d)) :
    LinearMap.trace ℝ (Space d) V.starProjection.toLinearMap = (Module.finrank ℝ V : ℝ) := by
  have hp : LinearMap.IsProj V V.starProjection.toLinearMap :=
    ⟨V.starProjection_apply_mem, fun _ hx => V.starProjection_eq_self_iff.mpr hx⟩
  exact hp.trace

/-- The three operator equations characterizing orthogonal projections
onto k-planes in the spatial factor. -/
theorem starProjection_finrank_iff (P : Space d →L[ℝ] Space d) (k : ℕ) :
    (∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧ P = V.starProjection) ↔
      (P * P = P ∧ star P = P) ∧ LinearMap.trace ℝ (Space d) P.toLinearMap = (k : ℝ) := by
  rw [← isStarProjection_iff']
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨isStarProjection_starProjection, by rw [trace_starProjection, hV]⟩
  · rintro ⟨hp, ht⟩
    obtain ⟨V, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hp
    rw [trace_starProjection] at ht
    exact ⟨V, by exact_mod_cast ht, rfl⟩

/-- Orthogonal projections onto k-planes form a compact set for the operator norm. -/
theorem isCompact_starProjections (d k : ℕ) :
    IsCompact {P : Space d →L[ℝ] Space d | ∃ V : Submodule ℝ (Space d),
      Module.finrank ℝ V = k ∧ P = V.starProjection} := by
  refine (isCompact_closedBall (0 : Space d →L[ℝ] Space d) 1).of_isClosed_subset ?_ ?_
  · have ht : Continuous (fun P : Space d →L[ℝ] Space d =>
        LinearMap.trace ℝ (Space d) P.toLinearMap) :=
      ((LinearMap.trace ℝ (Space d)).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    have hi : IsClosed {P : Space d →L[ℝ] Space d | P * P = P} :=
      isClosed_eq (continuous_id.mul continuous_id) continuous_id
    have hadj : Continuous (fun P : Space d →L[ℝ] Space d => ContinuousLinearMap.adjoint P) :=
      ContinuousLinearMap.adjoint.continuous
    have ha : IsClosed {P : Space d →L[ℝ] Space d | star P = P} :=
      isClosed_eq hadj continuous_id
    simp_rw [starProjection_finrank_iff]
    exact (hi.inter ha).inter (isClosed_eq ht continuous_const)
  · rintro _ ⟨V, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact V.starProjection_norm_le

/-- The limiting k-plane and an operator-norm convergent subsequence. -/
theorem starProjection_subsequence (V : ℕ → Submodule ℝ (Space d))
    (hV : ∀ i, Module.finrank ℝ (V i) = k) :
    ∃ (W : Submodule ℝ (Space d)) (φ : ℕ → ℕ), Module.finrank ℝ W = k ∧ StrictMono φ ∧
      Tendsto (fun i => (V (φ i)).starProjection) atTop (𝓝 W.starProjection) := by
  obtain ⟨P, ⟨W, hW, rfl⟩, φ, hφ, ht⟩ := (isCompact_starProjections d k).isSeqCompact
    (x := fun i => (V i).starProjection) (fun i => ⟨V i, hV i, rfl⟩)
  exact ⟨W, φ, hW, hφ, ht⟩

/-- The same conclusion with the operator-norm error written explicitly. -/
theorem starProjection_subsequence_norm (V : ℕ → Submodule ℝ (Space d))
    (hV : ∀ i, Module.finrank ℝ (V i) = k) :
    ∃ (W : Submodule ℝ (Space d)) (φ : ℕ → ℕ), Module.finrank ℝ W = k ∧ StrictMono φ ∧
      Tendsto (fun i => ‖(V (φ i)).starProjection - W.starProjection‖) atTop (𝓝 0) := by
  obtain ⟨W, φ, hW, hφ, ht⟩ := starProjection_subsequence V hV
  exact ⟨W, φ, hW, hφ, tendsto_iff_norm_sub_tendsto_zero.mp ht⟩

end Parabolic
