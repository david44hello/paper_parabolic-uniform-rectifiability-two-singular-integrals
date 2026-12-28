-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet

@[expose] public section
open MeasureTheory Filter
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ}

private theorem integral_ofLp_packet (F : Point k → ℂ) :
    (∫ y : WithLp 2 (Point k), F (WithLp.ofLp y)) = ∫ p : Point k, F p :=
  (WithLp.volume_preserving_ofLp (Space k) ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (Point k)).symm.measurableEmbedding F

/-- On the Hilbert space product the packet phase is the inverse Fourier phase. -/
theorem packet_eq_fourierInv (f : Point k → ℂ) (p : Point k) :
    packet f p = 𝓕⁻ (fun y : WithLp 2 (Point k) => f (WithLp.ofLp y)) (WithLp.toLp 2 p) := by
  rw [packet, ← integral_ofLp_packet (fun y => packetWave p y * f y), Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hdot : inner ℝ y (WithLp.toLp 2 p) = spatialTimeDot p (WithLp.ofLp y) := by
    rw [real_inner_comm, WithLp.prod_inner_apply, WithLp.ofLp_toLp, Real.inner_apply]
    rfl
  dsimp only
  rw [hdot, smul_eq_mul]
  rfl

/-- Transport a Schwartz function on the ordinary product to the Hilbert product. -/
def packetLift (f : 𝓢(Point k, ℂ)) : 𝓢(WithLp 2 (Point k), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space k) ℝ) f

theorem packet_ofLp (f : 𝓢(Point k, ℂ)) (x : WithLp 2 (Point k)) :
    packet f (WithLp.ofLp x) = (𝓕⁻ (packetLift f)) x := by
  rw [packet_eq_fourierInv, WithLp.toLp_ofLp, SchwartzMap.fourierInv_coe]
  rfl

theorem packet_schwartz (f : Point k → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : 𝓢(Point k, ℂ), ∀ x, g x = packet f x := by
  let F := hc.toSchwartzMap hf
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space k) ℝ).symm (𝓕⁻ (packetLift F)),?_⟩
  intro x
  exact (packet_ofLp F (WithLp.toLp 2 x)).symm

theorem packet_integrable (f : Point k → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (packet f) volume := by
  let F := hc.toSchwartzMap hf
  have hi := (WithLp.volume_preserving_toLp (Space k) ℝ).integrable_comp_of_integrable
    (𝓕⁻ (packetLift F)).integrable
  exact hi.congr (Eventually.of_forall fun x => (packet_ofLp F (WithLp.toLp 2 x)).symm)

/-- The packet has integral equal to its frequency input at zero. -/
theorem integral_packet (f : Point k → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ p : Point k, packet f p) = f 0 := by
  let F := hc.toSchwartzMap hf
  calc
    _ = ∫ x : WithLp 2 (Point k), packet F (WithLp.ofLp x) :=
      (integral_ofLp_packet (packet F)).symm
    _ = ∫ x, (𝓕⁻ (packetLift F)) x := by simp_rw [packet_ofLp]
    _ = (𝓕 (𝓕⁻ (packetLift F))) 0 := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp
    _ = (packetLift F) 0 := by rw [FourierTransform.fourier_fourierInv_eq]
    _ = f 0 := rfl

end Parabolic
