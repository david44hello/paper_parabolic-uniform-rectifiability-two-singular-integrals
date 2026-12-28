-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LostHeatBound

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s b R : ℝ} {μ : Measure (Point d)} {v : Point d → ℝ}

/-- The removed part vanishes in a neighborhood of the singularity. -/
theorem continuous_lostHeat (s : ℝ) (hb : 0 < b) :
    Continuous (lostHeat s b : Point d → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst p
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have hz : gauge (0 : Point d) < b / 2 := by rw [gauge_zero]; exact half_pos hb
    filter_upwards [(continuous_gauge.tendsto 0).eventually_lt_const hz] with q hq
    exact (lostHeat_zero s hb hq.le).symm
  · have hc : Continuous (fun q : Point d => 1 - χ (3 - 2 * gauge q / b)) :=
      continuous_const.sub (contDiff_χ.continuous.comp
        (continuous_const.sub ((continuous_const.mul continuous_gauge).div_const _)))
    exact hc.continuousAt.mul (contDiffAt_heat s hp).continuousAt

private theorem abs_setIntegral_of_row_bound {f : Point d → ℝ} {A : ℝ}
    (U : Set (Point d)) (hA : 0 ≤ A)
    (hle : (∫⁻ q, ENNReal.ofReal |f q| ∂μ) ≤ ENNReal.ofReal A) :
    |∫ q in U, f q ∂μ| ≤ A := by
  apply (ENNReal.ofReal_le_ofReal_iff hA).mp
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm f).trans ?_
  simp_rw [Real.eNorm_eq_ofReal_abs]
  exact (setLIntegral_le_lintegral _ _).trans hle

/-- On the same bounded ball, the correction at zero leaves the row mass
times v p and an integral of the kernel difference. -/
private theorem lostHeat_row_identity (hμ : μ.Regular) (s : ℝ) (hb : 0 < b)
    (R : ℝ) (p : Point d) (hv : Continuous v) :
    (∫ q in ball par 0 R, (v p - v q) * lostHeat s b (par p q) ∂μ) +
      (∫ q in ball par 0 R, v q * lostHeat s b q ∂μ) =
      v p * (∫ q in ball par 0 R, lostHeat s b (par p q) ∂μ) -
        ∫ q in ball par 0 R, v q * (lostHeat s b (par p q) - lostHeat s b q) ∂μ := by
  have : μ.Regular := hμ
  let U := ball par (0 : Point d) R
  have hi {f : Point d → ℝ} (hf : Continuous f) : IntegrableOn f U μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall_par 0 R)).mono_set
      (fun q hq => (show gauge (par 0 q) < R from hq).le)
  have hc : Continuous (lostHeat s b : Point d → ℝ) := continuous_lostHeat s hb
  have hk : Continuous (fun q => lostHeat s b (par p q)) :=
    hc.comp (continuous_const.sub continuous_id)
  have h₁ : IntegrableOn (fun q => (v p - v q) * lostHeat s b (par p q)) U μ :=
    hi ((continuous_const.sub hv).mul hk)
  have h₂ : IntegrableOn (fun q => v q * lostHeat s b q) U μ := hi (hv.mul hc)
  have h₃ : IntegrableOn (fun q => v p * lostHeat s b (par p q)) U μ :=
    hi (continuous_const.mul hk)
  have h₄ : IntegrableOn (fun q => v q * (lostHeat s b (par p q) - lostHeat s b q)) U μ :=
    hi (hv.mul (hk.sub hc))
  rw [← integral_add h₁ h₂, ← integral_const_mul, ← integral_sub h₃ h₄]
  exact integral_congr_ae (Eventually.of_forall fun q => by ring)

/-- The centered row bound is uniform in the truncation radius R.
The test function needs only local integrability on bounded sets and
the stated weighted tail control, supplied here with continuity. -/
theorem lostHeat_row_estimate (d : ℕ) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x : Point d, ∀ r : ℝ, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r ^ s)) →
      ∀ h b : ℝ, 0 < h → 8 * h ≤ b → ∀ R : ℝ, 0 < R →
      ∀ p ∈ ball par (0 : Point d) h, ∀ v : Point d → ℝ, Continuous v →
      ∀ E : ℝ, 0 ≤ E →
      (∫⁻ q in (ball par 0 (b / 4))ᶜ, ENNReal.ofReal (|v q| * gauge q ^ (-s - 2)) ∂μ) ≤
        ENNReal.ofReal E →
      |(∫ q in ball par 0 R, (v p - v q) * lostHeat s b (par p q) ∂μ) +
        (∫ q in ball par 0 R, v q * lostHeat s b q ∂μ)| ≤ D * (|v p| / b + h * E) := by
  obtain ⟨A, hA, hrow⟩ := lostHeat_row_bound d hs hG
  obtain ⟨B, hB, htail⟩ := lostHeat_tail_bound d s
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro μ hμ hg h b hh hbh R _ p hp v hv E hE he
  have hb : 0 < b := by linarith only [hh, hbh]
  have h₁ : |∫ q in ball par 0 R, lostHeat s b (par p q) ∂μ| ≤ A / b :=
    abs_setIntegral_of_row_bound _ (div_pos hA hb).le (hrow μ hg b hb p)
  have h₂ : |∫ q in ball par 0 R, v q * (lostHeat s b (par p q) - lostHeat s b q) ∂μ| ≤
      B * h * E := by
    apply abs_setIntegral_of_row_bound _ (by positivity)
    simp_rw [abs_mul]
    rw [ENNReal.ofReal_mul (mul_pos hB hh).le]
    exact (htail μ h b hh hbh p hp v).trans (mul_le_mul_of_nonneg_left he zero_le)
  rw [lostHeat_row_identity hμ s hb R p hv, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc
      _ ≤ |v p| * (A / b) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ = A * (|v p| / b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Parabolic
