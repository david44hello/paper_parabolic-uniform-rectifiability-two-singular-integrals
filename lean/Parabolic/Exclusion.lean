-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.ProductLimit
public import Parabolic.TailPacking

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k : ℕ} {δ : Diff d} {s C : ℝ}

/-- The normalized errors stay uniformly away from zero for both dimensions
at all support centers and all radii below the diameter. -/
def ProductGap (δ : Diff d) (μ : Measure (Point d)) (s C : ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below δ μ r →
    ENNReal.ofReal ε ≤ min (productError δ μ s C (k+1) p r) (productError δ μ s C (k+2) p r)

private theorem packing_of_zero_ae {μ : Measure (Point d)} {M : ℝ}
    {g : Point d → ℝ → ℝ≥0∞}
    (h : ∀ q ∈ μ.support, ∀ r : ℝ, 0 < r → g q r = 0) :
    Packing δ μ s g M := by
  intro p _ R _
  have he : (fun q => ∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r)
      =ᵐ[μ.restrict (ball δ p R)] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with q hq
    have hi : (fun r => g q r / ENNReal.ofReal r) =ᵐ[volume.restrict (Ioo (0 : ℝ) R)]
        (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp [h q hq r hr.1]
    rw [lintegral_congr_ae hi, lintegral_zero]
  rw [lintegral_congr_ae he, lintegral_zero]
  exact zero_le

/-- This covers the finite-diameter correction as well as unbounded support.
The constant is chosen before the measure, the threshold and the spatial dimension k. -/
theorem Homogeneous.hsdc_of_gap (hδ : Homogeneous δ) (hs : 1 ≤ s) (hC : 0 < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ (k : ℕ) (ε : ℝ), ProductGap δ μ s C k ε → HSDC δ μ s C k ε G := by
  obtain ⟨G,hG,hbound⟩ := hδ.total_bound (zero_le_one.trans hs) hC
  refine ⟨G,hG,?_⟩
  intro μ hμ k ε hgap
  unfold HSDC
  rcases diameter_cases hμ.diameter with hall|⟨D,hD,hbelow,hupper⟩
  · apply packing_of_zero_ae
    intro q hq r hr
    exact ite_eq_right (not_lt.mpr (hgap q hq r hr (hall r)))
  · refine large_scale_packing hs hD hG
      (hbound μ hμ D hD (hbelow _ (by linarith)) hupper) ?_ ?_
    · intro q _ r _
      split <;> simp
    · intro q hq r hr hrD
      exact ite_eq_right (not_lt.mpr (hgap q hq r hr (hbelow r hrD)))
end Parabolic
