-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PowerDensity
public import Parabolic.PowerProjection

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {s C M θ r : ℝ}

/-- The time normalization cancels the volume factor in the power estimate,
including when the set has infinite Lebesgue measure. -/
private theorem scaled_time_volume (hr : 0 < r) (a : ℝ) (U : Set ℝ) :
    volume ((fun t : ℝ => (t - a) / r ^ 2) ⁻¹' U) / ENNReal.ofReal (r ^ 2) = volume U := by
  have he : (fun t : ℝ => (t - a) / r ^ 2) ⁻¹' U =
      (· + -a) ⁻¹' (((r ^ 2)⁻¹ * ·) ⁻¹' U) := by
    ext t
    simp only [mem_preimage, sub_eq_add_neg, div_eq_inv_mul]
  have hpos : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [he, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hpos.ne'),
    inv_inv, abs_of_pos hpos, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The normalized time marginals of all admissible support balls have
uniformly bounded densities in one common L^(1+ε) space. -/
theorem scaled_density (d : ℕ) (_hs : 0 < s) (hC : 0 < C) (hM : 0 < M) (hθ : 0 < θ) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Power μ s M θ →
      ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
        let σ := ENNReal.ofReal (r ^ (-s)) •
          (μ.restrict (ball par p r)).map (fun q => (q.2 - p.2) / r ^ 2)
        σ ≪ (volume : Measure ℝ) ∧
          eLpNorm (fun t => (σ.rnDeriv volume t).toReal)
            (ENNReal.ofReal (1 + ε)) volume ≤ ENNReal.ofReal D := by
  obtain ⟨ε, D, hε, hD, hd⟩ := power_density hM hθ hC
  refine ⟨ε, D, hε, hD, ?_⟩
  intro μ hμ hpow p hp r hr hbelow σ
  let τ := fun t : ℝ => (t - p.2) / r ^ 2
  have hτ : Measurable τ := by unfold τ; fun_prop
  have hm : Measurable (fun q : Point d => (q.2 - p.2) / r ^ 2) := hτ.comp measurable_snd
  have hcancel (A : ℝ) :
      ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (A * r ^ s) = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, mul_left_comm,
      ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  apply hd σ
  · unfold σ
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact (mul_le_mul_of_nonneg_left (hμ.bounds p hp r hr hbelow).2 zero_le).trans_eq
      (hcancel C)
  · intro U hU
    unfold σ
    rw [smul_apply, smul_eq_mul, Measure.map_apply hm hU,
      Measure.restrict_apply (hU.preimage hm), inter_comm]
    have hb := hpow p hp r hr hbelow (τ ⁻¹' U) (hU.preimage hτ)
    refine (mul_le_mul_of_nonneg_left hb zero_le).trans_eq ?_
    rw [← mul_assoc, hcancel, scaled_time_volume hr p.2 U]

end Parabolic
