-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ThetaTests
public import Parabolic.DetectionScale
public import Parabolic.PlaneAlpha

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C M Q b G h : ℝ}

/-- Lemma 5.3, in squared, mass-weighted form. Here h is the enlargement,
Q is the reciprocal scale ratio, and S is the tested cube. Both alternatives
use the same aperture in units of the original length r. The paired
operators use common sharp truncations and the limit over expanding balls. -/
theorem height_detection (hkd : k < d) (hC : 0 < C) (hb : 0 < b)
    (hM : 1 < M) (hQ : 2 ≤ Q) (hh : 1 ≤ h) (hG : 0 < G) :
    let s := (k:ℝ)+2
    ∃ L a t τ : ℝ, 1 < L ∧ 0 < a ∧ 0 < t ∧ 0 < τ ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s),
      ∀ N : ℝ, Annular par μ (evenHeat s) N →
      ∀ T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ i, Canonical μ (fun z => evenHeat s z i) (T i)) →
      ∀ x ∈ μ.support, ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ τ →
      DominantBall μ k s M Q x (h*r) δ →
      ∀ S ⊆ ball par x (h*r),
        ENNReal.ofReal ((t*δ)^2) * μ S ≤ thetaMass hu T L r x ∨
        ENNReal.ofReal a ≤ alphaError μ k s x r L := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨L,ε,hL,he,_,hdet⟩ := dominant_detection hkd hC hb hM hQ
  have hL' := one_pos.trans hL
  have hh' := zero_lt_one.trans_le hh
  have hlarge : 1 < 2*L*h := by nlinarith
  refine ⟨2*L*h,ε,ε/(2*Real.sqrt G),ε,hlarge,he,by positivity,he,?_⟩
  intro μ hμ hsp hu N hop T hT x hx r δ hr hδ hδε hdom S hS
  rcases hdet μ hμ hsp G hG hu N hop T hT x hx _ δ (mul_pos hh' hr) hδ hδε hdom with ht|ht
  · have hcmp := lipOscillation_le_thetaMass hs hG hu T (fun i => (hT i).associated)
      hL' hh hr x
    exact Or.inl (detection_scale hG he hr hh hu hS (ht.le.trans hcmp))
  · exact Or.inr (alphaError_reparametrize hh hL' hr he hs ht)

end Parabolic
