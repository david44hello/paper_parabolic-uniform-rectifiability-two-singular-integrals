-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X]

namespace StopGrid
variable {S : Set X} (G : StopGrid S)

/-- The value at each level is constant on its cells. -/
def Adapted (f : ℕ → X → ℝ) : Prop :=
  ∀ i x, x ∈ S → ∀ y ∈ G.cell i x, f i y = f i x

/-- A descendant is active up to but excluding the first large value. -/
def before (β : ℕ → X → ℝ) (τ : ℝ) (x : X) (i j : ℕ) : Set X :=
  {y ∈ G.cell i x | ∀ t ≤ j, β (i+t) y ≤ τ}

theorem before_tree {β : ℕ → X → ℝ} (ha : G.Adapted β)
    (hm : ∀ i, Measurable (β i)) (τ : ℝ) {x : X} (hx : x ∈ S) (i n : ℕ) :
    G.Tree x i n (G.before β τ x i) := by
  refine ⟨?_,fun j _ t ht _ hy => ⟨hy.1,fun r hr => hy.2 r (hr.trans ht)⟩⟩
  intro j _
  refine ⟨?_,fun _ hy => hy.1,?_⟩
  · have he : G.before β τ x i j =
        G.cell i x ∩ ⋂ t : ℕ, ⋂ (_ : t ≤ j), {y | β (i+t) y ≤ τ} := by
      ext y; simp [before]
    rw [he]
    exact (G.meas i x hx).inter (MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => measurableSet_le (hm _) measurable_const)
  intro y hy z hz
  have hys := G.sub i x hx hy.1
  refine ⟨?_,?_⟩
  · rw [← G.same i x hx y hy.1]
    exact G.nest i (i+j) (by omega) y hys hz
  intro t ht
  rw [ha (i+t) y hys z (G.nest (i+t) (i+j) (by omega) y hys hz)]
  exact hy.2 t ht

end StopGrid

end Parabolic
