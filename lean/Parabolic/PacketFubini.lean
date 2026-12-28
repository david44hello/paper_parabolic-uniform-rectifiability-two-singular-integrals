-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet
public import Parabolic.SymbolPositive

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ}

theorem pf_continuous_packetSymbol (k : ℕ) : Continuous (packetSymbol : Point k → ℝ) := by
  unfold packetSymbol
  simp_rw [heatSymbol_real]
  fun_prop

theorem pf_measurable_heatPhase (k : ℕ) :
    Measurable (fun z : Point k × Point k =>
      heatPhase ((2 * Real.pi) • z.1.1) (2 * Real.pi * z.1.2) z.2) := by
  have hc : Continuous (fun z : Point k × Point k =>
      1 - Real.cos (inner ℝ z.2.1 ((2 * Real.pi) • z.1.1) + z.2.2 * (2 * Real.pi * z.1.2))) := by
    fun_prop
  exact hc.measurable.mul ((measurable_heat _).comp measurable_snd)

/-- The absolute integral in the displacement variable is exactly the
packet amplitude times the symbol, including at zero frequency. -/
theorem pf_integral_norm (p y : Point k) (f : Point k → ℂ) :
    (∫ w : Point k, ‖packetWave p y * f y *
      (heatPhase ((2 * Real.pi) • y.1) (2 * Real.pi * y.2) w : ℂ)‖) =
      ‖f y‖ * packetSymbol y := by
  have hw : ‖packetWave p y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp_rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg (heatPhase_nonneg _ _ _)]
  rw [integral_const_mul]
  exact congrArg (fun a => ‖f y‖ * a) (heat_multiplier ((2 * Real.pi) • y.1) (2 * Real.pi * y.2))

/-- Absolute integrability for the packet calculation, with frequency first
and displacement second. -/
theorem packet_fubini {k : ℕ} {f : Point k → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (p : Point k) :
    Integrable (fun z : Point k × Point k => packetWave p z.1 * f z.1 *
      (heatPhase ((2 * Real.pi) • z.1.1) (2 * Real.pi * z.1.2) z.2 : ℂ))
      (volume.prod volume) := by
  have hw : Continuous (packetWave p) := by
    unfold packetWave spatialTimeDot
    fun_prop
  have hm : Measurable (fun z : Point k × Point k => packetWave p z.1 * f z.1 *
      (heatPhase ((2 * Real.pi) • z.1.1) (2 * Real.pi * z.1.2) z.2 : ℂ)) :=
    ((hw.mul hf).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (pf_measurable_heatPhase k))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (heatPhase_integrable ((2 * Real.pi) • y.1) (2 * Real.pi * y.2)).ofReal.const_mul
      (packetWave p y * f y)
  · have hnorm : HasCompactSupport (fun y => ‖f y‖) :=
      hc.comp_left (g := fun a : ℂ => ‖a‖) norm_zero
    have hi : Integrable (fun y => ‖f y‖ * packetSymbol y) :=
      (hf.norm.mul (pf_continuous_packetSymbol k)).integrable_of_hasCompactSupport hnorm.mul_right
    exact hi.congr (Filter.Eventually.of_forall fun y => (pf_integral_norm p y f).symm)

end Parabolic
