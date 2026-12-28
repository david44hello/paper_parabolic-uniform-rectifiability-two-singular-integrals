-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HalfTime
public import Parabolic.HalfProduct
public import Parabolic.HalfCount
public import Parabolic.HalfVertices
public import Parabolic.OddHeat
public import Parabolic.TimeCountResult
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- The threshold exponent cannot be lowered to one half. This example
has time counts at the endpoint and fails the square estimate at every
bound. The maximal estimates use Hoffman–Jaye Theorem 7.1(A). -/
theorem half_endpoint (hh : Inputs.HoffmanJaye71A) {d k : ℕ} (hk : k < d) :
    let s := (k:ℝ)+2
    ∃ (μ : Measure (Point d)) (C c : ℝ), 0 < C ∧ 0 < c ∧ ADR par s C μ ∧
      (∀ R, Below par μ R) ∧ TimeCount μ (1/2) c ∧
      (∀ (B : ℕ → ℝ) (K : Point d → ℝ), OddClass s B K →
        ∃ M : ℝ, 0 < M ∧ MaxBound par μ K M) ∧
      ∀ M : ℝ, ¬ Square par μ s k M := by
  intro s
  obtain ⟨γ,D,hγ,hne,hD,hg⟩ := half_time_exists
  obtain ⟨V,_,hV⟩ := exists_le_submodule_finrank_eq
    (show k + 1 ≤ d by omega) (⊥ : Submodule ℝ (Space d)) (by simp)
  obtain ⟨L⟩ : Nonempty (Space (k+1) →ₗᵢ[ℝ] Space d) := by
    rw [← hV]
    exact ⟨V.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ V).repr.symm.toLinearIsometry⟩
  let μ := productModel par 0 L γ
  obtain ⟨hE,hdiam,C,hC,hμ⟩ := half_product hk L γ hγ hne hD hg
  obtain ⟨c,hc,hcount⟩ := half_count d k L γ hγ hne D hD hg μ hE
  exact ⟨μ,C,c,hC,hc,hμ,hdiam,hcount,hh d k hk L γ hγ hne ⟨D,hD,hg⟩,
    non_square_half L γ.support μ hμ hdiam hE⟩

end Parabolic
