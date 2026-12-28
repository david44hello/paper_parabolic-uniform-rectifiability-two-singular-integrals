-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FractionalParts
public import Parabolic.FractionalLimit
public import Parabolic.FractionalGamma
public import Parabolic.SymbolPositive

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- The Laplace identity on the closed right half-plane. Approaching along
positive real translates includes purely imaginary frequencies and zero. -/
theorem fractional_integral {a : ℂ} (ha : 0 ≤ a.re) :
    (∫ u in Ioi (0:ℝ), fractionalIntegrand a u) =
      2 * (Real.sqrt Real.pi : ℂ) * a ^ ((1:ℂ)/2) := by
  let f := fun t : ℝ => a + t
  have hf : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (f t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [f, Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos ha ht
  have hf' : Tendsto f (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.re}] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf,hp.mono fun _ h => h.le⟩
  have hlim := (fractional_continuous a ha).tendsto.comp hf'
  have hpow : ContinuousAt (fun z : ℂ => z ^ ((1:ℂ)/2)) a :=
    Complex.continuousAt_cpow_const_of_re_pos (.inl ha) (by norm_num)
  refine tendsto_nhds_unique hlim (((hpow.tendsto.comp hf).const_mul
    (2 * (Real.sqrt Real.pi : ℂ))).congr' ?_)
  filter_upwards [hp] with t ht
  exact ((fractional_parts ht).trans (fractional_gamma ht)).symm

theorem frequencyParam_nonneg {k : ℕ} (ξ : Space k) (τ : ℝ) :
    0 ≤ (frequencyParam ξ τ).re := by
  simp only [frequencyParam,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero]
  exact sq_nonneg _

/-- The real part gives the last equality in the heat multiplier formula. -/
theorem fractional_symbol {k : ℕ} (ξ : Space k) (τ : ℝ) :
    2 * (4 * Real.pi)^((k:ℝ)/2) *
      (∫ u in Ioi (0:ℝ), (fractionalIntegrand (frequencyParam ξ τ) u).re) =
      heatSymbol ξ τ := by
  have hi := fractional_integrable (frequencyParam_nonneg ξ τ)
  have hre := integral_re hi
  simp only [RCLike.re_eq_complex_re] at hre
  rw [hre, fractional_integral (frequencyParam_nonneg ξ τ)]
  simp only [heatSymbol,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

end Parabolic
