-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScaleRigidity
public import Parabolic.SmoothKernel
public import Parabolic.WeightSecond
public import Parabolic.WeightTime
public import Parabolic.SchwartzBound

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap ContDiff
variable {k : ℕ} {v : Point k → ℝ}

/-- The large-scale part of the rigidity argument. Pick an inverse Fourier
kernel of integral one. The smoothed height is continuous, independent of
the positive scale, and spatially affine at that scale. -/
theorem smooth_affine (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (heq : SchwartzHeatEquation v) :
    ∃ g : 𝓢(Point k, ℂ), (∫ y, g y) = 1 ∧
      (∀ r : ℝ, 0 < r → ∀ p : Point k,
        Integrable (fun q => (v q : ℂ) * scaledProfile g r (par p q)) volume) ∧
      Continuous (smoothHeight v g 1) ∧
      (∀ r : ℝ, 0 < r → ∀ p, smoothHeight v g r p = smoothHeight v g 1 p) ∧
      ∃ (L : Space k →L[ℝ] ℂ) (a : ℂ), ∀ p, smoothHeight v g 1 p = L p.1 + a := by
  obtain ⟨f,hf,hc,hone⟩ := exists_band_cutoff k
  obtain ⟨g,hg⟩ := packet_schwartz f hf hc
  have he : (g : Point k → ℂ) = packet f := funext hg
  have hbound : ∃ A : ℝ, 0 < A ∧ ∀ q, ‖g q‖ ≤ A * heightWeight k q :=
    schwartz_decay g (k+4)
  have hi (r : ℝ) (hr : 0 < r) (p : Point k) :
      Integrable (fun q => (v q : ℂ) * scaledProfile g r (par p q)) volume :=
    smoothHeight_integrable hbound hr hm hv p
  have hcont := continuous_smoothHeight hbound zero_lt_one hm hv
  have hinv (r : ℝ) (hr : 0 < r) (p : Point k) :
      smoothHeight v g r p = smoothHeight v g 1 p := by
    rw [he] at hi ⊢
    exact smoothHeight_independent heq hf hc hone hi hr zero_lt_one p
  refine ⟨g,?_,hi,hcont,hinv,affine_smoothing hcont hinv
    (smoothHeight_time_limit hm hv g hi) (smoothHeight_spatial_limit hm hv g hi)⟩
  rw [he,integral_packet f hf hc]
  exact hone.self_of_nhds

end Parabolic
