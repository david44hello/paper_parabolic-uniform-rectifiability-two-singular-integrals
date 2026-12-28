-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowPair

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {a b : ℝ} {f g v : Point d → ℝ}

/-- Both projections of a compactly supported kernel lie in one compact set. -/
private theorem windowPair_compact_box {F : Point d × Point d → ℝ}
    (hc : HasCompactSupport F) :
    ∃ K : Set (Point d), IsCompact K ∧ tsupport F ⊆ K ×ˢ K := by
  have h : IsCompact (tsupport F) := hc
  refine ⟨Prod.fst '' tsupport F ∪ Prod.snd '' tsupport F,
    (h.image continuous_fst).union (h.image continuous_snd),?_⟩
  intro z hz
  exact ⟨Or.inl (mem_image_of_mem _ hz),Or.inr (mem_image_of_mem _ hz)⟩

theorem windowPair_inner_integrable (hμ : μ.Regular) (s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : Continuous g) (hgc : HasCompactSupport g) (p : Point d) :
    Integrable (fun q => (g p - g q) * (window a b (par p q) * heat s (par p q))) μ := by
  obtain ⟨K,hK,hs⟩ := windowPair_compact_box (hasCompactSupport_window_heat_test s a hb hgc)
  have hc := (continuous_window_heat_test s ha b hg).comp
    ((continuous_const (y := p)).prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport (KernelUniform.section_compact hK hs p)

/-- The inner integral has compact support even before multiplication by v.
Continuity of v therefore suffices for integrability of the outer integrand. -/
theorem windowPair_integrable (hμ : μ.Regular) (s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hv : Continuous v) :
    Integrable (fun p => (∫ q, (g p - g q) *
      (window a b (par p q) * heat s (par p q)) ∂μ) * v p) μ := by
  obtain ⟨K,hK,hs⟩ := windowPair_compact_box (hasCompactSupport_window_heat_test s a hb hgc)
  obtain ⟨hc,hcomp,_⟩ := kernel_integral_properties hμ (continuous_window_heat_test s ha b hg) hK hs
  exact (hc.mul hv).integrable_of_hasCompactSupport hcomp.mul_right

/-- Subtracting a multiple of a test commutes with both integrations. -/
theorem windowPair_sub_mul (hμ : μ.Regular) (s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hv : Continuous v) (t : ℝ) :
    windowPair μ s (fun p => g p - t * f p) v a b =
      windowPair μ s g v a b - t * windowPair μ s f v a b := by
  let K := fun p q : Point d => window a b (par p q) * heat s (par p q)
  let F := fun (u : Point d → ℝ) p => (∫ q, (u p - u q) * K p q ∂μ) * v p
  have he (p) : F (fun z => g z - t * f z) p = F g p - t * F f p := by
    have hdiff (q) : (g p - t * f p - (g q - t * f q)) * K p q =
        (g p - g q) * K p q - t * ((f p - f q) * K p q) := by ring
    have hgi : Integrable (fun q => (g p - g q) * K p q) μ :=
      windowPair_inner_integrable hμ s ha hb hg hgc p
    have hfi : Integrable (fun q => (f p - f q) * K p q) μ :=
      windowPair_inner_integrable hμ s ha hb hf hfc p
    unfold F
    simp_rw [hdiff, integral_sub hgi (hfi.const_mul t), integral_const_mul]
    ring
  have hG : Integrable (F g) μ := windowPair_integrable hμ s ha hb hg hgc hv
  have hF : Integrable (F f) μ := windowPair_integrable hμ s ha hb hf hfc hv
  change (∫ p, F (fun z => g z - t * f z) p ∂μ) =
    (∫ p, F g p ∂μ) - t * (∫ p, F f p ∂μ)
  simp_rw [he]
  rw [integral_sub hG (hF.const_mul t), integral_const_mul]

end Parabolic
