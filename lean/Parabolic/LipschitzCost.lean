-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScaledPairCost

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s A C D L η B W : ℝ} {g : Point d → ℝ}

/-- Restrict the ball oscillation to Lipschitz representatives. Each
test may have its own positive Lipschitz constant. -/
def lipOscillation (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L r : ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ g ∈ ballTests μ s L r x,
    ⨆ (_ : ∃ P : ℝ, 0 < P ∧ ∀ p q, |g.val p - g.val q| ≤ P * gauge (par p q)),
      ∑ i : Fin d, ENNReal.ofReal ((largeBallPair hμ (T i) 0 (g.property.toLp g.val))^2)

theorem lipOscillation_le
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L r : ℝ) (x : Point d) :
    lipOscillation hμ T L r x ≤ ballOscillation hμ T L r x := by
  refine iSup₂_le fun u hu => iSup_le fun _ => ?_
  exact le_iSup₂_of_le u hu le_rfl

/-- Normalizing the amplitude preserves admissibility for the restricted
supremum, with Lipschitz constant P/D. -/
theorem scaled_lip_cost (hs : 0 < s) (hA : 0 < A) (hC : 0 < C)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (K : Fin d → Point d → ℝ) (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ i, Inputs.StandardKernel par s C (K i))
    (hT : ∀ i, Inputs.Associated par μ (K i) (T i))
    (hL : 0 < L) (x : Point d) (r : ℝ) (hr : 0 < r) (hW : 0 ≤ W)
    (hosc : lipOscillation hμ T L r x ≤ ENNReal.ofReal W)
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x (L*r))
    (hz : (∫ p, g p ∂μ) = 0) (hD : 0 < D) (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal D)
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (D^2/r))
    (hlip : ∃ P : ℝ, 0 < P ∧ ∀ p q, |g p - g q| ≤ P * gauge (par p q)) :
    (∑ i : Fin d, (largeBallPair hμ (T i) x (hg.toLp g))^2) ≤ W * D^2 := by
  let u : TestInput μ := ⟨D⁻¹ • g, hg.const_smul D⁻¹⟩
  have hu : u ∈ ballTests μ s L r x := mem_ballTests_of_scaled_bounds hg hsub hz hD hn he
  have hulip : ∃ P : ℝ, 0 < P ∧ ∀ p q, |u.val p - u.val q| ≤ P * gauge (par p q) := by
    obtain ⟨P, hP, hbound⟩ := hlip
    refine ⟨D⁻¹ * P, by positivity, ?_⟩
    intro p q
    change |D⁻¹ * g p - D⁻¹ * g q| ≤ D⁻¹ * P * gauge (par p q)
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hD), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound p q) (inv_pos.mpr hD).le
  have hunit : (∑ i : Fin d, (largeBallPair hμ (T i) 0 (u.property.toLp u.val))^2) ≤ W := by
    apply (ENNReal.ofReal_le_ofReal_iff hW).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine le_trans (le_iSup₂_of_le u hu ?_) hosc
    exact le_iSup (fun _ => ∑ i : Fin d,
      ENNReal.ofReal ((largeBallPair hμ (T i) 0 (u.property.toLp u.val))^2)) hulip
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

/-- At the original center and scale only Lipschitz tests are needed
to bound the vector pairing with a Lipschitz height test. -/
theorem scaled_lip_cost_evenHeat (hs : 0 < s) (hA : 0 < A)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ i, Inputs.Associated par μ (fun z => evenHeat s z i) (T i))
    (hL : 0 < L) (hη : 0 < η) (x : Point d) (r : ℝ) (hr : 0 < r)
    (hosc : lipOscillation hμ T L r x ≤ ENNReal.ofReal (η^2 * r^s))
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x (L*r))
    (hz : (∫ p, g p ∂μ) = 0) (hB : 0 < B)
    (hn : eLpNorm g 2 μ ≤ ENNReal.ofReal (B * r^(s/2)))
    (he : heatEnergy μ s univ g ≤ ENNReal.ofReal (B^2 * r^(s-1)))
    (hlip : ∃ P : ℝ, 0 < P ∧ ∀ p q, |g p - g q| ≤ P * gauge (par p q)) :
    (∑ i : Fin d, (largeBallPair hμ (T i) x (hg.toLp g))^2) ≤ (η * B * r^s)^2 := by
  obtain ⟨C, hC, hK⟩ := evenHeat_par_standard d s
  have hpow : (r^(s/2))^2 = r^s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le, div_mul_cancel₀ s (by norm_num)]
  have he' : heatEnergy μ s univ g ≤ ENNReal.ofReal ((B * r^(s/2))^2 / r) := by
    rw [mul_pow, hpow, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
    exact he
  refine (scaled_lip_cost hs hA hC hμ (fun i z => evenHeat s z i) T hK hT hL x r hr
    (mul_nonneg (pow_nonneg hη.le 2) (Real.rpow_nonneg hr.le s)) hosc hg hsub hz
    (mul_pos hB (Real.rpow_pos_of_pos hr _)) hn he' hlip).trans_eq ?_
  rw [mul_pow B, hpow]
  ring

end Parabolic
