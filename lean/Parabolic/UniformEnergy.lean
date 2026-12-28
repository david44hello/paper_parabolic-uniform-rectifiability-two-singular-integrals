-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LocalEnergyTest
public import Parabolic.OuterEstimate

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C A B h : ℝ}

/-- Absorption of the local energy. In the test cost, X denotes the
absolute value of the outer pairing. Its square root can be bounded
above by X/2 plus a constant, leaving one half on the left. -/
theorem uniform_local_energy (d : ℕ) (hs : 0 < s) (hC : 0 < C)
    (hA : 0 < A) (hB : 0 < B) (hh : 1 ≤ h) :
    ∃ E : ℝ, 0 < E ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ h → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 32*h ≤ (δ⁻¹)^2 →
      ∀ v : Point d → ℝ, HeightBounds μ s δ A B v →
      ∀ H η : ℝ, 2*h ≤ H → η ≤ 1 → PairControl μ s v H η →
        heatEnergy μ s (ball par 0 h) v ≤ ENNReal.ofReal E := by
  obtain ⟨D,hD,hg⟩ := local_energy_test d hs hC hh hA
  obtain ⟨K,hK,houter⟩ := outer_estimate d hs hC hA hB (by linarith : 1 ≤ 2*h)
  have hh' := zero_lt_one.trans_le hh
  let W := K * (D / (16*h) + (2*h) * (B * (((16*h)/4)^(-(3:ℝ)/4) + 1)) * D)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨2*(D+2+W)+D,by positivity,?_⟩
  intro μ hμ hz hd δ hδ hδ' hr v hv H η hH hη ht
  obtain ⟨g,L,hL,hgc,hsub,hzero,hl,hn,he,hv'⟩ := hg μ hμ hz hd δ hδ hr B v hv
  let X := |outerPair μ s g v (16*h)|
  let Q := X/2+D+2
  have hX : 0 ≤ X := abs_nonneg _
  have hQ : D ≤ Q := by unfold Q; linarith
  have hsq : 2*X+D ≤ Q^2 := by
    unfold Q
    nlinarith [sq_nonneg (X/2+D)]
  have hle : X ≤ η*Q + W := by
    refine (houter μ hμ δ hδ (by linarith) v hv H η hH ht g hgc hsub hzero
      L hL hl D Q hD hQ hn (he.trans (ENNReal.ofReal_le_ofReal hsq)) (16*h)
      (by linarith)).trans ?_
    apply add_le_add le_rfl
    unfold W
    gcongr
  have hstep := mul_le_of_le_one_left (hD.le.trans hQ) hη
  have hbound : X ≤ 2*(D+2+W) := by unfold Q at *; linarith
  exact hv'.trans (ENNReal.ofReal_le_ofReal (add_le_add hbound le_rfl))

end Parabolic
