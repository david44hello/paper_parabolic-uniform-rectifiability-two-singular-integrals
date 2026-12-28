-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet

@[expose] public section
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ}

@[simp] theorem packetWave_norm (p y : Point k) : ‖packetWave p y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem packetWave_joint_continuous :
    Continuous (Function.uncurry (packetWave (k := k))) := by
  unfold Function.uncurry packetWave spatialTimeDot
  fun_prop

theorem packetWave_continuous (p : Point k) : Continuous (packetWave p) :=
  packetWave_joint_continuous.comp (continuous_const.prodMk continuous_id)

theorem packet_integrable_section (f : Point k → ℂ) (hf : Integrable f volume) (p : Point k) :
    Integrable (fun y => packetWave p y * f y) volume :=
  hf.bdd_mul (c := 1) (packetWave_continuous p).aestronglyMeasurable
    (Eventually.of_forall fun y => (packetWave_norm p y).le)

theorem packetWave_add (p w y : Point k) :
    packetWave (p+w) y = packetWave p y * packetWave w y := by
  have hd : spatialTimeDot (p+w) y = spatialTimeDot p y + spatialTimeDot w y := by
    simp only [spatialTimeDot,Prod.fst_add,Prod.snd_add,inner_add_left]
    ring
  unfold packetWave
  rw [hd, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The spatial and temporal frequencies both acquire the inverse Fourier
factor 2π. The even part of the translated wave is the cosine in the heat phase. -/
theorem packetWave_cos (w y : Point k) :
    (Real.cos (inner ℝ w.1 ((2*Real.pi) • y.1) + w.2 * (2*Real.pi*y.2)) : ℂ) =
      (packetWave w y + packetWave (-w) y) / 2 := by
  have he : inner ℝ w.1 ((2*Real.pi) • y.1) + w.2 * (2*Real.pi*y.2) =
      2 * Real.pi * spatialTimeDot w y := by
    rw [real_inner_smul_right, spatialTimeDot]
    ring
  have hn : spatialTimeDot (-w) y = -spatialTimeDot w y := by
    simp only [spatialTimeDot,Prod.fst_neg,Prod.snd_neg,inner_neg_left]
    ring
  unfold packetWave
  rw [he, hn, mul_neg, Complex.ofReal_neg, Complex.ofReal_cos, Complex.cos]

/-- The difference identity before integration in frequency. -/
theorem packetWave_difference (p w y : Point k) (c : ℂ) :
    (2 * (packetWave p y * c) - packetWave (p+w) y * c - packetWave (p-w) y * c) / 2 *
      (heat ((k:ℝ)+2) w : ℂ) =
      packetWave p y * c * (heatPhase ((2*Real.pi) • y.1) (2*Real.pi*y.2) w : ℂ) := by
  rw [sub_eq_add_neg p w, packetWave_add, packetWave_add, heatPhase, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, packetWave_cos]
  ring

/-- Take the symmetric heat difference under the inverse Fourier integral. -/
theorem packet_difference (f : Point k → ℂ) (hf : Integrable f volume) (p w : Point k) :
    heatDifference (packet f) p w =
      ∫ y : Point k, packetWave p y * f y *
        (heatPhase ((2*Real.pi) • y.1) (2*Real.pi*y.2) w : ℂ) := by
  have hi := packet_integrable_section f hf
  have hd : Integrable (fun y => 2 * (packetWave p y * f y) - packetWave (p+w) y * f y)
      volume := ((hi p).const_mul 2).sub (hi (p+w))
  unfold heatDifference packet
  rw [← integral_const_mul, ← integral_sub ((hi p).const_mul 2) (hi (p+w)),
    ← integral_sub hd (hi (p-w)), ← integral_div, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => packetWave_difference p w y (f y))

end Parabolic
