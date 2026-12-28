-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatDecay
public import Parabolic.Radial
public import Parabolic.Testing

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s A B h : ℝ}

/-- Restrict the scalar heat estimate to the spatial first block. -/
theorem heat_par_size (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Point d, 0 < gauge z →
      |heat s z| ≤ B * gauge z ^ (-s - 1) := by
  obtain ⟨B, hB, hK⟩ := heat_group_bounds d s
  refine ⟨B, hB, ?_⟩
  intro z hz
  have hn : subgroup d z ≠ 0 := by
    intro he
    have hg := gauge_subgroup z
    rw [he, gauge_zero] at hg
    exact hz.ne hg
  have he : heat s (subgroup d z) = heat s z :=
    congrFun (heat_comp_linearChart (firstBlock d) s) z
  simpa only [he, gauge_subgroup, show -(s + 1) = -s - 1 by ring] using
    group_size hK (subgroup d z) hn

/-- A quadratic gain inside h and the size bound outside h give the same
inverse power of h after summation. The diagonal is excluded from the
inner shells by the explicit vanishing hypothesis. -/
private theorem cutoff_shell_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ρ f : X → ℝ} (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hh : 0 < h)
    (hm : Measurable ρ) (hn : ∀ y, 0 ≤ ρ y)
    (hg : ∀ r, 0 < r → μ {y | ρ y < r} ≤ ENNReal.ofReal (A * r ^ s))
    (hz : ∀ y, ρ y = 0 → f y = 0)
    (hnear : ∀ y, 0 < ρ y → |f y| ≤ (ρ y / h) ^ 2 * (B * ρ y ^ (-s - 1)))
    (hfar : ∀ y, 0 < ρ y → |f y| ≤ B * ρ y ^ (-s - 1)) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤
      ENNReal.ofReal ((2 * B * 2 ^ s * A * 2 ^ s + 2 * B * A * 2 ^ s) / h) := by
  let S := {y | ρ y < h}
  have hS : MeasurableSet S := measurableSet_lt hm measurable_const
  have hsmall : (∫⁻ y, ‖S.indicator f y‖ₑ ∂μ) ≤
      ENNReal.ofReal (B / h * 2 ^ s * A * 2 ^ s * (1 - (1/2 : ℝ) ^ (1 : ℝ))⁻¹) := by
    apply near_integral hs hh hA (div_pos hB hh) zero_lt_one hm hg
    · intro y hy
      have hyS : y ∈ S := by_contra fun h' => hy (indicator_of_notMem h' _)
      refine ⟨lt_of_le_of_ne (hn y) ?_, (show ρ y < h from hyS).le⟩
      intro he
      exact hy ((indicator_of_mem hyS f).trans (hz y he.symm))
    · intro y hy _
      rw [Real.rpow_one]
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        refine (hnear y hy).trans_eq ?_
        rw [Real.rpow_sub_one hy.ne']
        field_simp
      · rw [indicator_of_notMem hyS, abs_zero]
        positivity
  have hlarge : (∫⁻ y, ‖Sᶜ.indicator f y‖ₑ ∂μ) ≤
      ENNReal.ofReal (B / h * A * 2 ^ s * (1 - 1/2)⁻¹) := by
    apply far_integral hs hh hA (div_pos hB hh) hm hg
    · intro y hy
      exact le_of_not_gt fun hlt => hy (indicator_of_notMem (notMem_compl_iff.mpr hlt) _)
    · intro y hy
      have hyS : y ∈ Sᶜ := not_lt.mpr hy
      rw [indicator_of_mem hyS, div_mul_cancel₀ _ hh.ne']
      exact hfar y (hh.trans_le hy)
  have hsplit : (∫⁻ y, ‖f y‖ₑ ∂μ) =
      (∫⁻ y, ‖S.indicator f y‖ₑ ∂μ) + (∫⁻ y, ‖Sᶜ.indicator f y‖ₑ ∂μ) := by
    simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator hS,
      lintegral_indicator hS.compl, lintegral_add_compl _ hS]
  calc
    _ ≤ ∫⁻ y, ‖f y‖ₑ ∂μ := by
      refine lintegral_mono fun y => ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := by
      rw [hsplit]
      refine (add_le_add hsmall hlarge).trans_eq ?_
      rw [Real.rpow_one, ← ENNReal.ofReal_add (by norm_num; positivity) (by norm_num; positivity)]
      congr 1
      ring

/-- Section 5.3. The energy cost of a cutoff is uniform in its center.
Only upper ball growth, the range bound and the Lipschitz bound are used. -/
theorem height_cutoff_energy (d : ℕ) {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Point d),
      (∀ p : Point d, ∀ r : ℝ, 0 < r → μ (ball par p r) ≤ ENNReal.ofReal (A * r ^ s)) →
      ∀ h : ℝ, 0 < h → ∀ χ : Point d → ℝ, (∀ p, χ p ∈ Icc (0 : ℝ) 1) →
      (∀ p q, |χ p - χ q| ≤ gauge (par p q) / h) →
      ∀ x : Point d, (∫⁻ y, ENNReal.ofReal ((χ x - χ y) ^ 2 * heat s (par x y)) ∂μ) ≤
        ENNReal.ofReal (C / h) := by
  obtain ⟨B, hB, hsize⟩ := heat_par_size d s
  refine ⟨2 * B * 2 ^ s * A * 2 ^ s + 2 * B * A * 2 ^ s, by positivity, ?_⟩
  intro μ hg h hh χ hχ hlip x
  have hm : Measurable (fun y => gauge (par x y)) :=
    (continuous_gauge.comp (continuous_const.sub continuous_id)).measurable
  refine cutoff_shell_bound hs hA hB hh hm (fun _ => gauge_nonneg _) (hg x) ?_ ?_ ?_
  · intro y hy
    have hxy : x = y := sub_eq_zero.mp ((gauge_eq_zero_iff (par x y)).mp hy)
    simp [hxy]
  · intro y hy
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hlip x y) 2)
      (hsize _ hy) (abs_nonneg _) (sq_nonneg _)
  · intro y hy
    have hd : |χ x - χ y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [(hχ x).1, (hχ x).2, (hχ y).1, (hχ y).2]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hd)).trans (hsize _ hy)

end Parabolic
