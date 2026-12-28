-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatCenter
public import Parabolic.PlaneDensityLimit
public import Parabolic.PlaneSubsequence
public import Parabolic.TestMeasureExt
public import Parabolic.WindowPull

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C : ℝ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {R ε : ℕ → ℝ}

/-- Identify an existing weak limit from approximation on expanding balls.
The comparison uses δ only in the Lipschitz test condition. The support
balls, ADR hypotheses and weak convergence retain their original meanings. -/
theorem metric_flat_limit {δ : Diff d}
    (htent : ∀ (r : ℝ) (p q : Point d),
      |vertexTent 0 r p - vertexTent 0 r q| ≤ gauge (δ p q))
    (hext : ∀ {ρ σ : Measure (Point d)}, ρ.Regular → σ.Regular →
      (∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
        ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (δ p q)) →
          (∫ p, f p ∂ρ) = ∫ p, f p ∂σ) → ρ = σ)
    (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, Below par (μ j) r)
    (hν : ν.Regular) (hz' : 0 ∈ ν.support) (hw : Inputs.WeakOn μ ν univ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ j, ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
      MetricFlat δ (μ j) a L c (R j) (ε j)) :
    ∃ (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), 0 < c ∧
      ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L) := by
  choose a L c ha using hf
  obtain ⟨b,hb,hb'⟩ := metric_flat_center htent hC hμ hz hd hR hε ha
  obtain ⟨φ,U,hφ,hU⟩ := linearIsometry_subsequence L
  have ht := hφ.tendsto_atTop
  have hw' : Inputs.WeakOn (μ ∘ φ) ν univ := fun f h₁ h₂ h₃ => (hw f h₁ h₂ h₃).comp ht
  obtain ⟨m,hm,_,hi⟩ := metric_plane_density_limit (a := b ∘ φ) (L := L ∘ φ) (c := c ∘ φ)
    htent hν hz' hw' (fun j => hb' (φ j)) (hR.comp ht) (hε.comp ht) U
    (tendsto_plane_integral (L := L ∘ φ) hU (hb.comp ht))
  refine ⟨U,m,hm,hext hν (plane_measure_regular U m) ?_⟩
  intro f hc hf B hB hl
  rw [integral_pull_linearChart U hm rfl]
  exact hi f hc hf B hB hl

/-- Parabolic tests give the original plane limit directly. -/
theorem flat_limit (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, Below par (μ j) r)
    (hν : ν.Regular) (hz' : 0 ∈ ν.support) (hw : Inputs.WeakOn μ ν univ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ j, ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
      FlatApprox (μ j) a L c (R j) (ε j)) :
    ∃ (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), 0 < c ∧
      ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L) :=
  metric_flat_limit (δ := par) (vertexTent_lipschitz 0) (fun hρ hσ => test_measure_ext hρ hσ)
    hC hμ hz hd hν hz' hw hR hε hf

end Parabolic
