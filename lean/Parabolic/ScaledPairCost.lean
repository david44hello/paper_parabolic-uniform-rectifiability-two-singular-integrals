-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BallPairCost

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s A C D L η B W r : ℝ}
  {g : Point d → ℝ} {x : Point d}

/-- A norm budget D and energy budget D²/r make the rescaled test
admissible at the original center and radius. -/
theorem mem_ballTests_of_scaled_bounds (hg : MemLp g 2 μ)
    (hsub : Function.support g ⊆ ball par x (L*r)) (hz : (∫ p, g p ∂μ) = 0)
    (hD : 0 < D) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal D)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (D^2/r)) :
    (⟨D⁻¹ • g, hg.const_smul D⁻¹⟩ : TestInput μ) ∈ ballTests μ s L r x := by
  refine ⟨(Function.support_const_smul_subset D⁻¹ g).trans hsub, ?_, ?_, ?_⟩
  · change (∫ p, D⁻¹ • g p ∂μ) = 0
    rw [integral_smul, hz, smul_zero]
  · change ‖(hg.const_smul D⁻¹).toLp (D⁻¹ • g)‖ ≤ 1
    rw [MemLp.toLp_const_smul D⁻¹ hg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le,
      Lp.norm_toLp, inv_mul_le_iff₀ hD, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal hD.le hn
  · change heatEnergy μ s univ (D⁻¹ • g) ≤ ENNReal.ofReal (r⁻¹)
    rw [heatEnergy_smul]
    refine (mul_le_mul_of_nonneg_left he zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_div_assoc, ← mul_pow,
      inv_mul_cancel₀ hD.ne', one_pow, one_div]

/-- The oscillation is defined using expanding balls centered at zero.
Switch centers for the normalized input, then restore its amplitude at x. -/
theorem scaled_pair_cost (hs : 0 < s) (hA : 0 < A) (hC : 0 < C)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (K : Fin d → Point d → ℝ) (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ i, Inputs.StandardKernel par s C (K i))
    (hT : ∀ i, Inputs.Associated par μ (K i) (T i))
    (hL : 0 < L) (x : Point d) (r : ℝ) (hr : 0 < r) (hW : 0 ≤ W)
    (hosc : ballOscillation hμ T L r x ≤ ENNReal.ofReal W)
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x (L*r))
    (hz : (∫ p, g p ∂μ) = 0) (hD : 0 < D) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal D)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (D^2/r)) :
    (∑ i : Fin d, (largeBallPair hμ (T i) x (hg.toLp g))^2) ≤ W * D^2 := by
  let u : TestInput μ := ⟨D⁻¹ • g, hg.const_smul D⁻¹⟩
  have hu : u ∈ ballTests μ s L r x := mem_ballTests_of_scaled_bounds hg hsub hz hD hn he
  have hunit : (∑ i : Fin d, (largeBallPair hμ (T i) 0 (u.property.toLp u.val))^2) ≤ W := by
    apply (ENNReal.ofReal_le_ofReal_iff hW).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact le_trans (le_iSup₂_of_le u hu le_rfl) hosc
  have hu' : u.property.toLp u.val = D⁻¹ • hg.toLp g := MemLp.toLp_const_smul D⁻¹ hg
  have hscale (i : Fin d) : largeBallPair hμ (T i) x (hg.toLp g) =
      largeBallPair hμ (T i) 0 (u.property.toLp u.val) * D := by
    have hc := largeBallPair_center hs hA hC hμ (hK i) (hT i) (mul_pos hL hr)
      u.property hu.1 hu.2.1
    have ht := tendsto_largeBallPair hs hA hC hμ (hK i) (hT i) (mul_pos hL hr) hg hsub hz
    rw [← hc, hu', largeBallPair_smul_of_tendsto hμ (T i) x _ ht,
      mul_comm _ D, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  simp_rw [hscale, mul_pow]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hunit (sq_nonneg _)

/-- The original-scale estimate for the coordinate operators of even heat.
The two half-powers of the volume scale combine to give r^s in the pairing. -/
theorem scaled_pair_cost_evenHeat (hs : 0 < s) (hA : 0 < A)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ i, Inputs.Associated par μ (fun z => evenHeat s z i) (T i))
    (hL : 0 < L) (hη : 0 < η) (x : Point d) (r : ℝ) (hr : 0 < r)
    (hosc : ballOscillation hμ T L r x ≤ ENNReal.ofReal (η^2 * r^s))
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x (L*r))
    (hz : (∫ p, g p ∂μ) = 0) (hB : 0 < B)
    (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal (B * r^(s/2)))
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2 * r^(s-1))) :
    (∑ i : Fin d, (largeBallPair hμ (T i) x (hg.toLp g))^2) ≤ (η * B * r^s)^2 := by
  obtain ⟨C, hC, hK⟩ := evenHeat_par_standard d s
  have hpow : (r^(s/2))^2 = r^s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le, div_mul_cancel₀ s (by norm_num)]
  have he' : heatEnergy μ s univ g ≤ ENNReal.ofReal ((B * r^(s/2))^2 / r) := by
    rw [mul_pow, hpow, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
    exact he
  refine (scaled_pair_cost hs hA hC hμ (fun i z => evenHeat s z i) T hK hT hL x r hr
    (mul_nonneg (pow_nonneg hη.le 2) (Real.rpow_nonneg hr.le s)) hosc hg hsub hz
    (mul_pos hB (Real.rpow_pos_of_pos hr _)) hn he').trans_eq ?_
  rw [mul_pow B, hpow]
  ring

end Parabolic
