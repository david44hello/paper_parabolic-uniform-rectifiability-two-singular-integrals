-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LipschitzCost

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s A L r h : ℝ} {x : Point d}

/-- The squared vector pairing tested with a single combined norm and energy budget. -/
def thetaMass (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L r : ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ g : TestInput μ, ⨆ (_ : tsupport g.val ⊆ ball par x (L*r) ∧
    (∫ p, g.val p ∂μ) = 0 ∧
    (∃ D : ℝ, 0 < D ∧ ∀ p q, |g.val p - g.val q| ≤ D * gauge (par p q)) ∧
    (eLpNorm g.val 2 μ)^2 + ENNReal.ofReal r * heatEnergy μ s univ g.val ≤ 1),
    ∑ i : Fin d, ENNReal.ofReal ((largeBallPair hμ (T i) 0 (g.property.toLp g.val))^2)

/-- The combined budget bounds each nonnegative summand separately. -/
theorem thetaMass_le_lipOscillation
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ) (hr : 0 < r) (x : Point d) :
    thetaMass hμ T L r x ≤ lipOscillation hμ T L r x := by
  unfold thetaMass lipOscillation
  refine iSup_le fun g => iSup_le fun hg => ?_
  obtain ⟨hsub,hz,hlip,hcost⟩ := hg
  have htest : g ∈ ballTests μ s L r x := by
    refine ⟨(subset_tsupport g.val).trans hsub,hz,?_,?_⟩
    · have hn : eLpNorm g.val 2 μ ≤ 1 := by
        apply ennreal_le_of_sq_le_sq
        rw [one_pow]
        exact le_trans le_self_add hcost
      rw [Lp.norm_toLp]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hn
    · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top).mp
      rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      exact le_trans le_add_self hcost
  refine le_iSup₂_of_le g htest ?_
  exact le_iSup_of_le hlip le_rfl

theorem thetaMass_le_ballOscillation
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ) (hr : 0 < r) (x : Point d) :
    thetaMass hμ T L r x ≤ ballOscillation hμ T L r x :=
  (thetaMass_le_lipOscillation hμ T L hr x).trans (lipOscillation_le hμ T L r x)

namespace ThetaTests

/-- After halving the amplitude, the two costs together fit the unit
budget at every scale r no larger than the original scale h*r. -/
theorem half_budget (hh : 1 ≤ h) (hr : 0 < r) {g : TestInput μ}
    (hg : g ∈ ballTests μ s L (h*r) x) :
    (eLpNorm ((1/2 : ℝ) • g.val) 2 μ)^2 +
      ENNReal.ofReal r * heatEnergy μ s univ ((1/2 : ℝ) • g.val) ≤ 1 := by
  have hhr := mul_pos (zero_lt_one.trans_le hh) hr
  have hn : eLpNorm g.val 2 μ ≤ 1 := by
    have hnorm := hg.2.2.1
    rw [Lp.norm_toLp] at hnorm
    have hle := ENNReal.ofReal_le_ofReal hnorm
    rwa [ENNReal.ofReal_toReal g.property.eLpNorm_lt_top.ne, ENNReal.ofReal_one] at hle
  have he : ENNReal.ofReal r * heatEnergy μ s univ g.val ≤ 1 := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hr.le hh))
      hg.2.2.2).trans_eq ?_
    rw [← ENNReal.ofReal_mul hhr.le, mul_inv_cancel₀ hhr.ne', ENNReal.ofReal_one]
  have hc : 0 ≤ (1/2:ℝ) := by norm_num
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, mul_pow, heatEnergy_smul,
    mul_left_comm (ENNReal.ofReal r)]
  refine (add_le_add
    (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hn))
    (mul_le_of_le_one_right zero_le he)).trans ?_
  rw [sq, ← ENNReal.ofReal_mul hc, ← sq,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem half_support (hL : 0 < L) (hh : 1 ≤ h) (hr : 0 < r) {g : Point d → ℝ}
    (hsub : Function.support g ⊆ ball par x (L*(h*r))) :
    tsupport ((1/2 : ℝ) • g) ⊆ ball par x (2*L*h*r) := by
  have hc : IsClosed (closedBall par x (L*(h*r))) :=
    isClosed_le (continuous_gauge.comp (continuous_const.sub continuous_id)) continuous_const
  have hs : Function.support ((1/2 : ℝ) • g) ⊆ closedBall par x (L*(h*r)) := by
    intro p hp
    exact (show gauge (par x p) < L*(h*r) from
      hsub (Function.support_const_smul_subset (1/2 : ℝ) g hp)).le
  refine (closure_minimal hs hc).trans ?_
  intro p hp
  have hpos := mul_pos hL (mul_pos (zero_lt_one.trans_le hh) hr)
  exact (show gauge (par x p) ≤ L*(h*r) from hp).trans_lt
    (by linarith only [hpos] : L*(h*r) < 2*L*h*r)

end ThetaTests

/-- A Lipschitz test at scale h*r gives a test for thetaMass at scale r
by doubling the support radius and halving the amplitude. -/
theorem lipOscillation_le_thetaMass (hs : 0 < s) (hA : 0 < A)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ i, Inputs.Associated par μ (fun z => evenHeat s z i) (T i))
    (hL : 0 < L) (hh : 1 ≤ h) (hr : 0 < r) (x : Point d) :
    lipOscillation hμ T L (h*r) x ≤ 4 * thetaMass hμ T (2*L*h) r x := by
  obtain ⟨C,hC,hK⟩ := evenHeat_par_standard d s
  unfold lipOscillation
  refine iSup₂_le fun g hg => iSup_le fun hlip => ?_
  let u : TestInput μ := ⟨(1/2 : ℝ) • g.val,g.property.const_smul (1/2 : ℝ)⟩
  have hunit : (∑ i : Fin d, ENNReal.ofReal
      ((largeBallPair hμ (T i) 0 (u.property.toLp u.val))^2)) ≤
      thetaMass hμ T (2*L*h) r x := by
    unfold thetaMass
    refine le_iSup_of_le u (le_iSup_of_le ?_ le_rfl)
    refine ⟨ThetaTests.half_support hL hh hr hg.1, ?_, ?_, ThetaTests.half_budget hh hr hg⟩
    · change (∫ p, (1/2:ℝ) • g.val p ∂μ) = 0
      rw [integral_smul, hg.2.1, smul_zero]
    · obtain ⟨D,hD,hbound⟩ := hlip
      refine ⟨(1/2)*D, by positivity, ?_⟩
      intro p q
      change |(1/2) * g.val p - (1/2) * g.val q| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound p q) (by norm_num)
  have hu : u.property.toLp u.val = (1/2:ℝ) • g.property.toLp g.val :=
    MemLp.toLp_const_smul (1/2:ℝ) g.property
  obtain ⟨R,hR,hsub⟩ := PairTail.exists_ball
    ((PairTail.ball_bounded x (L*(h*r))).subset hg.1) 0
  have hscale (i : Fin d) :
      largeBallPair hμ (T i) 0 (u.property.toLp u.val) =
        (1/2:ℝ) * largeBallPair hμ (T i) 0 (g.property.toLp g.val) := by
    have ht := tendsto_largeBallPair hs hA hC hμ (hK i) (hT i) hR
      g.property hsub hg.2.1
    rw [hu, largeBallPair_smul_of_tendsto hμ (T i) 0 _ ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hunit zero_le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hscale, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))
end Parabolic
