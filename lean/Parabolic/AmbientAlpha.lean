-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AmbientFlat
public import Parabolic.DetectionBase
public import Parabolic.ProjectionScale

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {s C x₀ : ℝ}

/-- The normalized ambient plane test for a lifted measure. This compares
all Heisenberg Lipschitz tests on the ball at zero. -/
def AmbientComparison (μ : Measure (Point d)) (k : ℕ) (s : ℝ) (x : Point d)
    (r L ε : ℝ) : Prop :=
  ∃ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ), 0 ≤ c ∧
    AmbientFlat (lifted (normalizeMeasure par s μ x r)) a U c L ε

/-- The ambient discrepancy, in normalized coordinates of the ball.
The scale used in the normalization is the original cube length. -/
def ambientAlpha (μ : Measure (Point d)) (k : ℕ) (s : ℝ) (x : Point d) (r L : ℝ) : ℝ≥0∞ :=
  ⨅ ε : ℝ, ⨅ (_ : 0 ≤ ε), ⨅ (_ : AmbientComparison μ k s x r L ε), ENNReal.ofReal ε

theorem ambientAlpha_small {x : Point d} {r L ε : ℝ} (hε : 0 < ε)
    (h : ambientAlpha μ k s x r L < ENNReal.ofReal ε) :
    AmbientComparison μ k s x r L ε := by
  obtain ⟨t,h⟩ := iInf_lt_iff.mp h
  obtain ⟨ht,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hcomp,h⟩ := iInf_lt_iff.mp h
  have hle := ((ENNReal.ofReal_lt_ofReal_iff hε).mp h).le
  obtain ⟨a,U,c,hc,hf⟩ := hcomp
  refine ⟨a,U,c,hc,?_⟩
  intro f hm hk hs B hB hl
  exact (hf f hm hk hs B hB hl).trans (mul_le_mul_of_nonneg_left hle hB)

end Parabolic
