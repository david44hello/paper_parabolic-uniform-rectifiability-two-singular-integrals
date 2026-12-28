-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Zeta
public import Parabolic.HeightSelection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C h A M : ℝ} {μ : Measure (Point d)} {v : Point d → ℝ}

private theorem cutoff_integrable (hμ : ADR par s C μ) (h : ℝ) {f : Point d → ℝ}
    (hf : Continuous f) : IntegrableOn f (ball par 0 (32 * h)) μ := by
  have : μ.Regular := hμ.regular
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall_par 0 (32 * h))).mono_set
    (fun p hp => (show gauge (par 0 p) < 32 * h from hp).le)

/-- The unit plateau on the inner ball gives a lower bound for the
denominator of the squared-cutoff mean. -/
private theorem zeta_sq_integral_lower (hμ : ADR par s C μ) (h0 : 0 ∈ μ.support)
    (hh : 0 < h) (hd : Below par μ h) :
    h ^ s / C ≤ ∫ p in ball par 0 (32 * h), zetaTent par 0 h p ^ 2 ∂μ := by
  let w (p : Point d) := zetaTent par 0 h p ^ 2
  have hi : IntegrableOn w (ball par 0 (32 * h)) μ :=
    cutoff_integrable hμ h ((continuous_zetaTent par_homogeneous 0 h).pow 2)
  have hsub : ball par (0 : Point d) h ⊆ ball par 0 (32 * h) := by
    intro p hp
    exact (show gauge (par 0 p) < h from hp).trans (by linarith)
  obtain ⟨hf, hl, _⟩ := hμ.real_bounds h0 hh hd
  calc
    _ ≤ μ.real (ball par 0 h) := hl
    _ = ∫ _ in ball par 0 h, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ p in ball par 0 h, w p ∂μ := by
      refine setIntegral_mono_on (integrableOn_const hf) (hi.mono_set hsub)
        (measurable_ball _ _) fun p hp => ?_
      simp only [w, zetaTent_eq_one hh hp, one_pow, le_refl]
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)

/-- Uniform control of the weighted mean uses only the large-ball mass
and second moment, and lower growth on the inner ball. -/
private theorem bounded_cutoff_mean (hμ : ADR par s C μ) (h0 : 0 ∈ μ.support)
    (hh : 0 < h) (hd : Below par μ h) (hv : Continuous v)
    (hmass : μ.real (ball par 0 (32 * h)) ≤ M)
    (h₂ : (∫ p in ball par 0 (32 * h), v p ^ 2 ∂μ) ≤ A) :
    ∃ m : ℝ, (∫ p, zetaTent par 0 h p ^ 2 * (v p - m) ∂μ) = 0 ∧
      |m| ≤ (M + A) / (h ^ s / C) := by
  let B := ball par (0 : Point d) (32 * h)
  let w (p : Point d) := zetaTent par 0 h p ^ 2
  have hc : Continuous w := (continuous_zetaTent par_homogeneous 0 h).pow 2
  have hw : IntegrableOn w B μ := cutoff_integrable hμ h hc
  have hwv : IntegrableOn (fun p => w p * v p) B μ := cutoff_integrable hμ h (hc.mul hv)
  have hv₂ : IntegrableOn (fun p => v p ^ 2) B μ := cutoff_integrable hμ h (hv.pow 2)
  have hf : μ B ≠ ∞ := (hμ.measure_ball_lt_top _ _).ne
  have hnum : |∫ p in B, w p * v p ∂μ| ≤ M + A := by
    calc
      _ ≤ ∫ p in B, 1 + v p ^ 2 ∂μ := by
        rw [← Real.norm_eq_abs]
        have hi : IntegrableOn (fun p => 1 + v p ^ 2) B μ :=
          (integrableOn_const hf).add hv₂
        refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun p => ?_)
        have hw₁ : w p ≤ 1 := pow_le_one₀ (zetaTent_bounds par 0 h p).1
          (zetaTent_bounds par 0 h p).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w p from sq_nonneg _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) hw₁).trans ?_
        nlinarith only [sq_nonneg (|v p| - 1 / 2), sq_abs (v p)]
      _ ≤ _ := by
        rw [integral_add (integrableOn_const hf) hv₂, setIntegral_const, smul_eq_mul, mul_one]
        exact add_le_add hmass h₂
  have hC := hμ.positive
  have hpos : 0 < h ^ s / C := by positivity
  have hl : h ^ s / C ≤ ∫ p in B, w p ∂μ := zeta_sq_integral_lower hμ h0 hh hd
  have hwpos := hpos.trans_le hl
  let m := (∫ p in B, w p * v p ∂μ) / (∫ p in B, w p ∂μ)
  refine ⟨m, ?_, ?_⟩
  · have hz : ∀ p ∉ B, w p * (v p - m) = 0 := by
      intro p hp
      have hzero : zetaTent par 0 h p = 0 := by
        by_contra hne
        have hdist : gauge (par 0 p) ≤ 2 * h := zetaTent_support par 0 hh hne
        exact hp (hdist.trans_lt (by linarith : 2 * h < 32 * h))
      simp [w, hzero]
    change (∫ p, w p * (v p - m) ∂μ) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simp_rw [mul_sub]
    rw [integral_sub hwv (Integrable.mul_const hw m), integral_mul_const]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hwpos.ne').symm
  · unfold m
    rw [abs_div, abs_of_pos hwpos]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hpos hl).trans
      (div_le_div_of_nonneg_right hnum hpos.le)

/-- Center a continuous height for the squared cutoff in the Caccioppoli
test. Only h must be below the diameter, even though the second moments
are taken on the ball of radius 32h. -/
theorem cutoff_mean (d : ℕ) {s C h A : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hh : 0 < h) (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ h → ∀ v : Point d → ℝ, Continuous v →
      (∫⁻ p in ball par 0 (32 * h), ENNReal.ofReal (v p ^ 2) ∂μ) ≤ ENNReal.ofReal A →
      let χ := zetaTent par (0 : Point d) h
      ∃ m : ℝ, (∫ p, χ p ^ 2 * (v p - m) ∂μ) = 0 ∧
        (∫⁻ p in ball par 0 (32 * h), ENNReal.ofReal ((v p - m) ^ 2) ∂μ) ≤
          ENNReal.ofReal D := by
  obtain ⟨G, hG, hu⟩ := par_upper_growth_all_centers d hs hC
  let M := G * (32 * h) ^ s
  let L := (M + A) / (h ^ s / C)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨2 * A + 2 * L ^ 2 * M, by positivity, ?_⟩
  intro μ hμ h0 hd v hv h₂
  let B := ball par (0 : Point d) (32 * h)
  have hmass : μ B ≤ ENNReal.ofReal M := hu μ hμ 0 _ (by positivity)
  have hi : IntegrableOn (fun p => v p ^ 2) B μ := cutoff_integrable hμ h (hv.pow 2)
  have hreal : (∫ p in B, v p ^ 2 ∂μ) ≤ A := by
    apply (ENNReal.ofReal_le_ofReal_iff hA.le).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    exact h₂
  obtain ⟨m, hz, hm⟩ := bounded_cutoff_mean hμ h0 hh hd hv
    (ENNReal.toReal_le_of_le_ofReal hM.le hmass) hreal
  have hm₂ : m ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg m) hm 2
  refine ⟨m, hz, ?_⟩
  calc
    _ ≤ ∫⁻ p in B, ENNReal.ofReal 2 * ENNReal.ofReal (v p ^ 2) +
        ENNReal.ofReal (2 * L ^ 2) ∂μ := by
      refine lintegral_mono fun p => ?_
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [sq_nonneg (v p + m), hm₂]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal A + ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal M := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_const]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le)
        (mul_le_mul_of_nonneg_left hmass zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

end Parabolic
