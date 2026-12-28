-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LatticeBessel

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s A D L η B : ℝ} {g : Point d → ℝ}

/-- The energy is quadratic in the test, also for infinite energy. -/
theorem heatEnergy_smul (μ : Measure (Point d)) (s : ℝ) (U : Set (Point d))
    (c : ℝ) (g : Point d → ℝ) :
    heatEnergy μ s U (c • g) = ENNReal.ofReal (c^2) * heatEnergy μ s U g := by
  have he (p q : Point d) :
      ENNReal.ofReal (((c • g) p - (c • g) q)^2 * heat s (par p q)) =
        ENNReal.ofReal (c^2) * ENNReal.ofReal ((g p - g q)^2 * heat s (par p q)) := by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, mul_pow,
      mul_assoc, ENNReal.ofReal_mul (sq_nonneg c)]
  unfold heatEnergy
  simp_rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_div_assoc]

/-- A common upper bound for the norm and the square root of the energy
converts a mean-zero test into a unit-radius ball test. -/
theorem mem_ballTests_of_bounds (hg : MemLp g 2 μ)
    (hsub : Function.support g ⊆ ball par 0 L) (hz : (∫ p, g p ∂μ) = 0)
    (hB : 0 < B) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal B)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2)) :
    (⟨B⁻¹ • g, hg.const_smul B⁻¹⟩ : TestInput μ) ∈ ballTests μ s L 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_one]
    exact (Function.support_const_smul_subset B⁻¹ g).trans hsub
  · change (∫ p, B⁻¹ • g p ∂μ) = 0
    rw [integral_smul, hz, smul_zero]
  · change ‖(hg.const_smul B⁻¹).toLp (B⁻¹ • g)‖ ≤ 1
    rw [MemLp.toLp_const_smul B⁻¹ hg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB).le,
      Lp.norm_toLp, inv_mul_le_iff₀ hB, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal hB.le hn
  · change heatEnergy μ s univ (B⁻¹ • g) ≤ ENNReal.ofReal (1 : ℝ)⁻¹
    rw [heatEnergy_smul]
    refine (mul_le_mul_of_nonneg_left he zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, inv_mul_cancel₀ hB.ne',
      one_pow, inv_one]

/-- The canonical pairing scales with the L² input whenever the defining
pairings converge. This avoids imposing any linearity on limUnder itself. -/
theorem largeBallPair_smul_of_tendsto
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (x : Point d) (f : Lp ℝ 2 μ)
    (ht : Tendsto (fun R : ℝ => ⟪T (PairTail.ballIndicator hμ x R), f⟫) atTop
      (𝓝 (largeBallPair hμ T x f))) (c : ℝ) :
    largeBallPair hμ T x (c • f) = c * largeBallPair hμ T x f := by
  have h : Tendsto (fun R : ℝ => ⟪T (PairTail.ballIndicator hμ x R), c • f⟫) atTop
      (𝓝 (c * largeBallPair hμ T x f)) := by
    simpa only [real_inner_smul_right] using ht.const_mul c
  exact h.limUnder_eq

/-- The unit-radius oscillation controls the squared vector pairing against
any admissible test after restoring its common norm and energy scale. -/
theorem ball_pair_cost_of_tendsto
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hη : 0 < η) (hosc : ballOscillation hμ T L 1 0 ≤ ENNReal.ofReal (η^2))
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par 0 L)
    (hz : (∫ p, g p ∂μ) = 0) (hB : 0 < B) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal B)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2))
    (ht : ∀ i, Tendsto (fun R : ℝ => ⟪T i (PairTail.ballIndicator hμ 0 R), hg.toLp g⟫)
      atTop (𝓝 (largeBallPair hμ (T i) 0 (hg.toLp g)))) :
    (∑ i : Fin d, (largeBallPair hμ (T i) 0 (hg.toLp g))^2) ≤ (η*B)^2 := by
  let u : TestInput μ := ⟨B⁻¹ • g, hg.const_smul B⁻¹⟩
  have hu : u ∈ ballTests μ s L 1 0 := mem_ballTests_of_bounds hg hsub hz hB hn he
  have hunit : (∑ i : Fin d, (largeBallPair hμ (T i) 0 (u.property.toLp u.val))^2) ≤ η^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hη.le 2)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact le_trans (le_iSup₂_of_le u hu le_rfl) hosc
  have hscale (i : Fin d) : largeBallPair hμ (T i) 0 (hg.toLp g) =
      largeBallPair hμ (T i) 0 (u.property.toLp u.val) * B := by
    have hu' : u.property.toLp u.val = B⁻¹ • hg.toLp g := MemLp.toLp_const_smul B⁻¹ hg
    rw [hu', largeBallPair_smul_of_tendsto hμ (T i) 0 _ (ht i), mul_comm _ B,
      ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  simp_rw [hscale, mul_pow]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hunit (sq_nonneg _)

/-- Standard associated kernels supply convergence of the expanding-ball
pairings for the original mean-zero test. -/
theorem ball_pair_cost (hs : 0 < s) (hA : 0 < A) (hD : 0 < D)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (K : Fin d → Point d → ℝ) (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ i, Inputs.StandardKernel par s D (K i))
    (hT : ∀ i, Inputs.Associated par μ (K i) (T i))
    (hL : 0 < L) (hη : 0 < η) (hosc : ballOscillation hμ T L 1 0 ≤ ENNReal.ofReal (η^2))
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par 0 L)
    (hz : (∫ p, g p ∂μ) = 0) (hB : 0 < B) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal B)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2)) :
    (∑ i : Fin d, (largeBallPair hμ (T i) 0 (hg.toLp g))^2) ≤ (η*B)^2 :=
  ball_pair_cost_of_tendsto hμ T hη hosc hg hsub hz hB hn he fun i =>
    tendsto_largeBallPair hs hA hD hμ (hK i) (hT i) hL hg hsub hz

/-- Specialization to the coordinate operators used by lattice_heat_bessel. -/
theorem ball_pair_cost_evenHeat (hs : 0 < s) (hA : 0 < A)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ i, Inputs.Associated par μ (fun z => evenHeat s z i) (T i))
    (hL : 0 < L) (hη : 0 < η) (hosc : ballOscillation hμ T L 1 0 ≤ ENNReal.ofReal (η^2))
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par 0 L)
    (hz : (∫ p, g p ∂μ) = 0) (hB : 0 < B) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal B)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2)) :
    (∑ i : Fin d, (largeBallPair hμ (T i) 0 (hg.toLp g))^2) ≤ (η*B)^2 := by
  obtain ⟨D, hD, hK⟩ := evenHeat_par_standard d s
  exact ball_pair_cost hs hA hD hμ (fun i z => evenHeat s z i) T hK hT hL hη hosc
    hg hsub hz hB hn he

end Parabolic
