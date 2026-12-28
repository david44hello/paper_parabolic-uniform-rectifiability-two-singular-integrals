-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SpatialSymbol
public import Parabolic.FractionalIdentity
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace
variable {k : ℕ}

def heatPhase (ξ : Space k) (τ : ℝ) (z : Point k) :=
  (1 - Real.cos (inner ℝ z.1 ξ + z.2 * τ)) * heat ((k:ℝ)+2) z

theorem heatPhase_nonneg (ξ : Space k) (τ : ℝ) (z : Point k) : 0 ≤ heatPhase ξ τ z := by
  refine mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) ?_
  unfold heat
  split <;> positivity

theorem heatPhase_iterated (ξ : Space k) (τ : ℝ) :
    (∫ t : ℝ, ∫ x : Space k, heatPhase ξ τ (x,t)) = heatSymbol ξ τ := by
  let H := fun t : ℝ => (fractionalIntegrand (frequencyParam ξ τ) t).re
  have he : (fun t : ℝ => ∫ x : Space k, heatPhase ξ τ (x,t)) =ᵐ[volume]
      fun t : ℝ => (4 * Real.pi)^((k:ℝ)/2) * H |t| := by
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with t ht
    exact spatial_symbol_abs ξ τ t ht
  rw [integral_congr_ae he,integral_const_mul,integral_comp_abs (f := H),
    ← mul_assoc,mul_comm _ (2:ℝ)]
  exact fractional_symbol ξ τ

/-- The Fourier multiplier integral is absolutely convergent, including
the endpoints ξ = 0 and τ = 0. -/
theorem heatPhase_integrable (ξ : Space k) (τ : ℝ) : Integrable (heatPhase ξ τ) volume := by
  by_cases h : (ξ,τ) = (0 : Point k)
  · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    unfold heatPhase
    simp [h.1,h.2]
  have hc : Continuous (fun z : Point k => 1 - Real.cos (inner ℝ z.1 ξ + z.2 * τ)) := by
    fun_prop
  have hm : Measurable (heatPhase ξ τ) := hc.measurable.mul (measurable_heat _)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (integrable_spatial_symbol ξ τ),?_⟩
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (heatPhase_nonneg ξ τ _)]
  by_contra hn
  have hz := integral_undef hn
  rw [heatPhase_iterated] at hz
  exact (heatSymbol_pos h).ne' hz

/-- Fourier phase x·ξ + tτ, with no factor of two pi. The multiplier
of the symmetric second difference operator equals the principal
square-root expression, in every spatial plane dimension. -/
theorem heat_multiplier (ξ : Space k) (τ : ℝ) :
    (∫ z : Point k, (1 - Real.cos (inner ℝ z.1 ξ + z.2 * τ)) *
      heat ((k:ℝ)+2) z) = heatSymbol ξ τ := by
  exact (integral_prod_symm (heatPhase ξ τ) (heatPhase_integrable ξ τ)).trans
    (heatPhase_iterated ξ τ)

end Parabolic
