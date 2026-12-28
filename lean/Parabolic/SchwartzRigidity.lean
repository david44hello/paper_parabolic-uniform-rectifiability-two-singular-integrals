-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SmoothAffine
public import Parabolic.SmoothTest
public import Parabolic.SmoothLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap
variable {k : ℕ} {v : Point k → ℝ} {s C γ : ℝ}

/-- The weighted form of spatial affine rigidity. It is enough that the
height times the parabolic weight of order k+4 is integrable. The equation
here is the extension to mean-zero Schwartz tests. -/
theorem affine_of_schwartz_weighted (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (heq : SchwartzHeatEquation v) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), v =ᵐ[volume] fun p => L p.1 + a := by
  obtain ⟨g,hg,_,hc,he,L,a,hLa⟩ := smooth_affine hm hv heq
  have hlim (φ : Point k → ℂ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
      Tendsto (fun r : ℝ => ∫ p, smoothHeight v g r p * φ p) (𝓝[>] 0)
        (𝓝 (∫ q, (v q : ℂ) * φ q)) := by
    refine (smooth_limit hm hv g hg hφ hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (smooth_test g hm hv hφ hs hr).symm
  have hu := height_representative hm hv hc he hlim
  refine ⟨Complex.reCLM.comp L,a.re,?_⟩
  filter_upwards [hu] with p hp
  rw [hLa] at hp
  exact congrArg Complex.re hp

/-- Lemma 5.2 after extension to mean-zero Schwartz tests. The exponent
in the hypothesis controls the square of the L² norm at all radii R ≥ 1. -/
theorem affine_of_schwartz_growth (hs : s = (k:ℝ)+2) (hc : 0 < C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂volume) ≤
      ENNReal.ofReal (C*R^(s+2+2*γ))) (heq : SchwartzHeatEquation v) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), v =ᵐ[volume] fun p => L p.1 + a :=
  affine_of_schwartz_weighted hm (weighted_height hs hc hγ hγ' hm hg) heq

end Parabolic
