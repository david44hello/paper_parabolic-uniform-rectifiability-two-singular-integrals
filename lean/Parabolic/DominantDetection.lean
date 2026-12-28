-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DetectionBase
public import Parabolic.NormalizedTesting

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C M Q b : ℝ}

/-- Detection for an enlarged ball on a geometric chain. The oscillation
uses Lipschitz representatives, with separate bounds for norm and energy.
No prescribed size of the individual Lipschitz constants is required. -/
theorem dominant_detection (hkd : k < d) (hC : 0 < C) (hb : 0 < b)
    (hM : 1 < M) (hQ : 2 ≤ Q) :
    let s := (k:ℝ)+2
    ∃ L ε : ℝ, 1 < L ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ G : ℝ, 0 < G → ∀ hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s),
      ∀ N : ℝ, Annular par μ (evenHeat s) N →
      ∀ T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ i, Canonical μ (fun z => evenHeat s z i) (T i)) →
      ∀ x ∈ μ.support, ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ ε →
      DominantBall μ k s M Q x r δ →
      ENNReal.ofReal ((ε*δ)^2 * r^s) < lipOscillation hu T L r x ∨
        ¬ PlaneComparison μ k s x r L ε := by
  intro s
  obtain ⟨L,ε,hL,he,he1,hdet⟩ := dominant_exclusion hkd hC hb hM hQ
  refine ⟨L,ε,hL,he,he1,?_⟩
  intro μ hμ hsp G hG hu N hop T hT x hx r δ hr hδ hδε hball
  rcases lt_or_ge (ENNReal.ofReal ((ε*δ)^2 * r^s)) (lipOscillation hu T L r x) with ht|ht
  · exact Or.inl ht
  refine Or.inr (hdet μ hμ hsp x hx r δ hr hδ hδε hball ?_)
  intro a V e hunit
  exact normalized_testing (by unfold s; positivity) hG hμ.regular hu hop hT
    x hr (one_pos.trans hL) hδ he ht a V hunit

end Parabolic
