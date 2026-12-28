-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PacketDivision
public import Parabolic.PacketWave
public import Parabolic.PacketFubini
public import Parabolic.PacketFourier

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff SchwartzMap
variable {k : ℕ}

theorem packet_heat_phase (y : Point k) :
    (∫ w : Point k, (heatPhase ((2*Real.pi) • y.1) (2*Real.pi*y.2) w : ℂ)) =
    (packetSymbol y : ℂ) := by
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (heat_multiplier _ _)

/-- On an inverse Fourier transform of a continuous compactly supported
function the second-difference integral is absolutely convergent.
Its value is the inverse transform of the heat multiplier times the function. -/
theorem heatOperator_packet {f : Point k → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (p : Point k) :
    Integrable (heatDifference (packet f) p) volume ∧
    heatOperator (packet f) p = packet (fun y => (packetSymbol y : ℂ) * f y) p := by
  let F := fun z : Point k × Point k => packetWave p z.1 * f z.1 *
    (heatPhase ((2*Real.pi) • z.1.1) (2*Real.pi*z.1.2) z.2 : ℂ)
  have hF : Integrable F (volume.prod volume) := packet_fubini hf hc p
  have he : heatDifference (packet f) p = fun w => ∫ y : Point k, F (y,w) :=
    funext (packet_difference f (hf.integrable_of_hasCompactSupport hc) p)
  refine ⟨he.symm ▸ hF.integral_prod_right,?_⟩
  unfold heatOperator
  rw [he,← integral_prod_symm F hF,integral_prod F hF]
  unfold packet
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [F,integral_const_mul,packet_heat_phase]
  ring

/-- In the range calculation for Lemma 5.2 a smooth frequency test
supported away from zero has a smooth preimage with the same exclusion. -/
theorem packet_preimage {f : Point k → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    ∃ g : Point k → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 ∉ tsupport g ∧
      (∀ p, Integrable (heatDifference (packet g) p) volume) ∧
      heatOperator (packet g) = packet f := by
  obtain ⟨g,hg,hs,hn,he⟩ := packet_division hf hc h0
  refine ⟨g,hg,hs,hn,fun p => (heatOperator_packet hg.continuous hs p).1,?_⟩
  rw [← he]
  exact funext fun p => (heatOperator_packet hg.continuous hs p).2


/-- Each smooth frequency test of compact support disjoint from the
origin gives an inverse transform in the range of the heat operator
on mean-zero Schwartz functions. -/
theorem packet_schwartz_preimage {f : Point k → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    ∃ ψ : 𝓢(Point k, ℂ), (∫ p, ψ p) = 0 ∧
      (∀ p, Integrable (heatDifference ψ p) volume) ∧ heatOperator ψ = packet f := by
  obtain ⟨g,hg,hs,hn,hi,he⟩ := packet_preimage hf hc h0
  obtain ⟨ψ,hψ⟩ := packet_schwartz g hg hs
  have hψ' : (ψ : Point k → ℂ) = packet g := funext hψ
  refine ⟨ψ,?_,?_,?_⟩
  · simp_rw [hψ]
    rw [integral_packet g hg hs]
    exact by_contra fun h => hn (subset_tsupport g h)
  · rwa [hψ']
  · rwa [hψ']

/-- Fourier support conclusion from the Schwartz test equation.
The passage from compact tests to Schwartz tests is separate. -/
theorem annihilate_packet {v : Point k → ℂ}
    (heq : ∀ ψ : 𝓢(Point k, ℂ), (∫ p, ψ p) = 0 →
      Integrable (fun p => v p * heatOperator ψ p) volume ∧
        (∫ p, v p * heatOperator ψ p) = 0)
    {f : Point k → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h0 : 0 ∉ tsupport f) :
    Integrable (fun p => v p * packet f p) volume ∧ (∫ p, v p * packet f p) = 0 := by
  obtain ⟨ψ,hψ,_,he⟩ := packet_schwartz_preimage hf hc h0
  rw [← he]
  exact heq ψ hψ

end Parabolic
