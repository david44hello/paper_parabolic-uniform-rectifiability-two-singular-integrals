-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Compactness

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d}

theorem par_origin (p : Point d) : gauge (par 0 p) = gauge p := by
  rw [par, zero_sub, gauge_neg]

theorem group_origin {n : ℕ} (p : Point (n+n)) :
    gauge (groupDiff n 0 p) = gauge p := by
  have h : groupDiff n 0 p = -p := by apply Prod.ext <;> simp [groupDiff]
  rw [h,gauge_neg]

/-- Section 7, local product extraction. From normalized measures alone, extract
a weak limit on the triple ball which is an actual product on the unit ball.
The only outside input is the higher-dimensional case of Hoffman–Jaye Lemma 2.5. -/
theorem normalized_product_limit (hδ : Homogeneous δ)
    (h0 : ∀ p : Point d, gauge (δ 0 p) = gauge p)
    (hj : Inputs.ProductLimit δ) {k m : ℕ} (hkm : k < m)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {μ : ℕ → Measure (Point d)} (hμ : ∀ j, ADR δ s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hdiam : ∀ j, Below δ (μ j) 1)
    (he : Tendsto (fun j => productError δ (μ j) s C m 0 1) atTop (𝓝 0)) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν (ball δ 0 3) ∧
      ∃ (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ), Isotropic δ L ∧ γ.Regular ∧ γ ≠ 0 ∧
        ν.restrict (ball δ 0 1) = (productModel δ 0 L γ).restrict (ball δ 0 1) := by
  obtain ⟨ν,φ,hφ,hr,hn,hw⟩ := normalized_subsequence hδ h0 hs hC hμ hz hdiam
  exact ⟨ν,φ,hφ,hr,hn,hw,unit_product_limit hj hkm hδ.unit_nhds
    (fun j => (hμ (φ j)).regular) hr hn hw (he.comp hφ.tendsto_atTop)⟩

end Parabolic
