-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupSmoothTests
public import Parabolic.LiftedPlane
public import Parabolic.FlatLimit
public import Parabolic.GlobalSupport
public import Parabolic.AmbientAlpha

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {s C : ℝ} {R ε : ℕ → ℝ}

/-- The ambient limit plane must lie in the subgroup. This identifies the
intrinsic weak limit without estimating the change of coordinates on each
individual approximating plane. -/
theorem lifted_limit (hs : 0 < s) (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, ∀ᶠ j in atTop, Below par (μ j) r)
    (hν : ν.Regular) (hz' : 0 ∈ ν.support) (hw : Inputs.WeakOn μ ν univ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ j, ∃ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ),
      AmbientFlat (lifted (μ j)) a U c (R j) (ε j)) :
    ∃ (U : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), 0 < c ∧
      ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart U) := by
  have hν' := weakOn_par_global_adr hs hμ hd hν hw hz'
  obtain ⟨U,c,hc,he⟩ := metric_flat_limit (δ := groupDiff d) (k := k)
    (group_vertexTent_lipschitz d) (fun h₁ h₂ => group_lip_measure_ext h₁ h₂) hC
    (fun j => (hμ j).lifted_par) (fun j => (zero_mem_support_lifted _).mpr (hz j))
    (fun r _ => (hd r).mono fun j hj => (below_par_lifted _ r).mpr hj)
    hν'.lifted.regular ((zero_mem_support_lifted _).mpr hz') hw.lifted hR hε hf
  obtain ⟨L,hL⟩ := plane_of_lifted_plane hc he
  exact ⟨L,c,hc,hL⟩

end Parabolic
