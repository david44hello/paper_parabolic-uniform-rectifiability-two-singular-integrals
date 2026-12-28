-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.PlaneBoundary
public import Parabolic.VertexGap

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ}

/-- Comparison with a specified affine plane in normalized coordinates.
The test radius is parabolic, while δ determines the Lipschitz condition. -/
def MetricFlat (δ : Diff d) (μ : Measure (Point d)) (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d)
    (c R ε : ℝ) : Prop :=
  ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball par 0 R →
    ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (δ p q)) →
      |(∫ p, f p ∂μ) - c * ∫ z : Point k, f (a + L z.1,z.2)| ≤ B*ε

/-- Plane approximation using the parabolic Lipschitz tests. -/
def FlatApprox (μ : Measure (Point d)) (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d)
    (c R ε : ℝ) : Prop :=
  MetricFlat par μ a L c R ε

end Parabolic
