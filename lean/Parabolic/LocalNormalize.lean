-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {p : Point d} {R s C : ℝ}

/-- Local growth on a ball of radius R transports to its full normalized unit
ball, without a global ADR or diameter assumption. -/
theorem Homogeneous.local_growth_normalize_unit (hδ : Homogeneous δ)
    (hi : InvertibleTranslations δ) (hC : 0 < C) (hR : 0 < R)
    (hg : ∀ x ∈ μ.support ∩ ball δ p R, ∀ t : ℝ, 0 < t → t < R →
      ENNReal.ofReal (t ^ s / C) ≤ μ (ball δ x t) ∧
      μ (ball δ x t) ≤ ENNReal.ofReal (C * t ^ s)) :
    let ν := normalizeMeasure δ s μ p R
    ∀ x ∈ ν.support ∩ ball δ 0 1, ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (r ^ s / C) ≤ ν (ball δ x r) ∧
      ν (ball δ x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  dsimp only
  rintro x ⟨hx,hball⟩ r hr hr1
  rw [hδ.support_normalizeMeasure hi hR] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hyball : y ∈ ball δ p R := by
    rw [← hδ.preimage_unit_ball hR]
    exact hball
  obtain ⟨hl,hu⟩ := hg y ⟨hy,hyball⟩ (R*r) (mul_pos hR hr) (mul_lt_of_lt_one_right hR hr1)
  have hscale : R ^ (-s) * (R * r) ^ s = r ^ s := by
    rw [Real.mul_rpow hR.le hr.le, ← mul_assoc, ← Real.rpow_add hR, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hpos := (Real.rpow_pos_of_pos hR (-s)).le
  rw [hδ.normalizeMeasure_ball hR]
  constructor
  · refine le_trans ?_ (mul_le_mul_right hl (ENNReal.ofReal (R ^ (-s))))
    rw [← ENNReal.ofReal_mul hpos, ← mul_div_assoc, hscale]
  · refine le_trans (mul_le_mul_right hu (ENNReal.ofReal (R ^ (-s)))) ?_
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le, mul_left_comm,
      ← ENNReal.ofReal_mul hpos, hscale]

/-- Lemma 4.2 local normalization on the half ball, with unchanged constant. -/
theorem Homogeneous.local_growth_normalize (hδ : Homogeneous δ)
    (hi : InvertibleTranslations δ) (hC : 0 < C) (hR : 0 < R)
    (hg : ∀ x ∈ μ.support ∩ ball δ p R, ∀ t : ℝ, 0 < t → t < R →
      ENNReal.ofReal (t ^ s / C) ≤ μ (ball δ x t) ∧
      μ (ball δ x t) ≤ ENNReal.ofReal (C * t ^ s)) :
    let ν := normalizeMeasure δ s μ p R
    ∀ x ∈ ν.support ∩ ball δ 0 (1/2), ∀ r : ℝ, 0 < r → r < 1/2 →
      ENNReal.ofReal (r ^ s / C) ≤ ν (ball δ x r) ∧
      ν (ball δ x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  intro ν x hx r hr hrhalf
  have hhalf : (1 : ℝ)/2 < 1 := by norm_num
  exact hδ.local_growth_normalize_unit hi hC hR hg x
    ⟨hx.1,lt_trans (show gauge (δ 0 x) < 1/2 from hx.2) hhalf⟩ r hr (hrhalf.trans hhalf)

end Parabolic
