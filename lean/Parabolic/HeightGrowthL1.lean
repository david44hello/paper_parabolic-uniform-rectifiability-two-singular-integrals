-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightTail

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Cauchy–Schwarz on each ball gives the L¹ growth constant √(A G)
throughout the range of the L² bound. -/
theorem height_growth_l1 {d : ℕ} {s G A δ : ℝ} {μ : Measure (Point d)} {v : Point d → ℝ}
    (hG : 0 < G) (hA : 0 < A)
    (hμ : ∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s))
    (hm : Measurable v)
    (hg : ∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
      (∫⁻ p in ball par 0 r, ENNReal.ofReal ((v p)^2) ∂μ) ≤
        ENNReal.ofReal (A * r^(s+2+1/2))) :
    ∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
      (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
        ENNReal.ofReal (Real.sqrt (A * G) * r^(s+1+1/4)) := by
  intro r hr hrδ
  have hr' := zero_lt_one.trans_le hr
  have hi := WeightedGrowth.lintegral_abs_sq (μ.restrict (ball par 0 r)) hm
  rw [Measure.restrict_apply_univ] at hi
  apply ennreal_le_of_sq_le_sq
  refine hi.trans ((mul_le_mul' (hg r hr hrδ) (hμ r hr')).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), sq, ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [mul_mul_mul_comm A, ← Real.rpow_add hr', ← sq, mul_pow, Real.sq_sqrt (by positivity),
    sq, ← Real.rpow_add hr']
  congr 2
  ring

/-- Sharp normalized tail with independent measure and L¹ growth constants. -/
theorem height_tail_l1 (d : ℕ) {s G A : ℝ} (hs : 0 < s) (hG : 0 < G) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure (Point d),
      (∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ v : Point d → ℝ,
      (∀ p, |v p| ≤ (1 + gauge p)/δ) →
      (∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
        (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
          ENNReal.ofReal (A * r^(s+1+1/4))) →
      ∀ T : ℝ, 2 ≤ T →
        (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
          ENNReal.ofReal (B * (T^(-(3:ℝ)/4) + δ)) := by
  obtain ⟨B,hB,ht⟩ := height_tail_sharp (d := d) hs (add_pos hG hA)
  refine ⟨B,hB,?_⟩
  intro μ hμ δ hδ hδ' v hv hg
  refine ht μ ?_ δ hδ hδ' v hv ?_
  · intro r hr
    exact (hμ r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA.le) (by positivity)))
  · intro r hr hrδ
    have hr' := zero_lt_one.trans_le hr
    exact (hg r hr hrδ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG.le) (by positivity)))

/-- The two-term height tail estimate from normalized L² growth.
The same B works for all measures, heights and normalization parameters. -/
theorem height_tail_l2 (d : ℕ) {s G A : ℝ} (hs : 0 < s) (hG : 0 < G) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure (Point d),
      (∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ v : Point d → ℝ, Measurable v →
      (∀ p, |v p| ≤ (1 + gauge p)/δ) →
      (∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
        (∫⁻ p in ball par 0 r, ENNReal.ofReal ((v p)^2) ∂μ) ≤
          ENNReal.ofReal (A * r^(s+2+1/2))) →
      ∀ T : ℝ, 2 ≤ T →
        (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
          ENNReal.ofReal (B * (T^(-(3:ℝ)/4) + δ)) := by
  obtain ⟨B,hB,ht⟩ := height_tail_l1 d hs hG (Real.sqrt_pos.mpr (mul_pos hA hG))
  refine ⟨B,hB,?_⟩
  intro μ hμ δ hδ hδ' v hm hv hg
  exact ht μ hμ δ hδ hδ' v hv (height_growth_l1 hG hA hμ hm hg)

end Parabolic
