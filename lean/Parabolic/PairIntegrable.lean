-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightNear

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G R F G' : ℝ} {μ : Measure (Point d)} {f g : Point d → ℝ}

private theorem heat_pair_majorant (s : ℝ) (hF : 0 < F) (hG' : 0 < G')
    (hf : ∀ p q, |f p - f q| ≤ F * gauge (par p q))
    (hg : ∀ p q, |g p - g q| ≤ G' * gauge (par p q)) (p q : Point d) :
    ‖(f p - f q) * (g p - g q) * heat s (par p q)‖ₑ ≤
      ENNReal.ofReal ((Real.sqrt (F * G') * gauge (par p q))^2 * heat s (par p q)) := by
  have hn : 0 ≤ heat s (par p q) := by unfold heat; split <;> positivity
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hn, abs_mul,
    mul_pow, Real.sq_sqrt (mul_pos hF hG').le]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ hn
  exact (mul_le_mul (hf p q) (hg p q) (abs_nonneg _) ((abs_nonneg _).trans (hf p q))).trans_eq
    (by ring)

/-- Absolute bilinear bound before the factor of one half in heatEnergy.
Both increments contribute a power of distance on every row. -/
theorem heat_pair_lintegral_bound (d : ℕ) (hs : 0 < s) (hG : 0 < G) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Point d),
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ R : ℝ, 0 < R → ∀ (f g : Point d → ℝ) (F G' : ℝ), 0 < F → 0 < G' →
      (∀ p q, |f p - f q| ≤ F * gauge (par p q)) →
      (∀ p q, |g p - g q| ≤ G' * gauge (par p q)) →
      (∫⁻ p in ball par 0 R, ∫⁻ q in ball par 0 R,
        ‖(f p - f q) * (g p - g q) * heat s (par p q)‖ₑ ∂μ ∂μ) ≤
        ENNReal.ofReal (C * (F * G') * R^(s+1)) * 2 := by
  obtain ⟨B, hB, hsize⟩ := heat_par_size d s
  let K := B * 2^s * G * 2^s * 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * G, mul_pos hK hG, ?_⟩
  intro μ hgrowth R hR f g F G' hF hG' hf hg
  let U := ball par (0 : Point d) R
  let L := Real.sqrt (F * G')
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos hF hG')
  have hU : MeasurableSet U := measurableSet_annulus measurableSet_Iio _
  have hsub (p) (hp : p ∈ U) : U ⊆ ball par p (2 * R) := by
    intro q hq
    have hp' : gauge (par p 0) < R := by rw [gauge_par_comm]; exact hp
    exact (par_triangle p 0 q).trans_lt
      (by linarith only [hp', show gauge (par 0 q) < R from hq])
  calc
    _ ≤ ∫⁻ _p in U, ENNReal.ofReal (K * L^2 * (2*R)) ∂μ := by
      refine setLIntegral_mono' hU fun p hp => ?_
      refine (lintegral_mono (heat_pair_majorant s hF hG' hf hg p)).trans ?_
      exact (lintegral_mono_set (hsub p hp)).trans
        (HeightNear.row_bound hs hG hB hsize hgrowth hL (by positivity) p)
    _ ≤ ENNReal.ofReal (K * L^2 * (2*R)) * ENNReal.ofReal (G * R^s) := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (hgrowth 0 R hR) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_add_one hR.ne',
        show L^2 = F * G' from Real.sq_sqrt (mul_pos hF hG').le]
      exact congrArg ENNReal.ofReal (by ring)

/-- On the product of the two ball restrictions the signed heat pairing is
Bochner integrable, with no exclusion at the diagonal. -/
theorem heat_pair_integrable (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hgrowth : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s))
    (hR : 0 < R) (hf : Continuous f) (hg : Continuous g) (hF : 0 < F) (hG' : 0 < G')
    (hlf : ∀ p q, |f p - f q| ≤ F * gauge (par p q))
    (hlg : ∀ p q, |g p - g q| ≤ G' * gauge (par p q)) :
    let ρ := μ.restrict (ball par 0 R)
    Integrable (fun z : Point d × Point d =>
      (f z.1 - f z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)) (ρ.prod ρ) := by
  let ρ := μ.restrict (ball par 0 R)
  let H := fun z : Point d × Point d =>
    (f z.1 - f z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)
  have hm : Measurable H :=
    (((hf.measurable.comp measurable_fst).sub (hf.measurable.comp measurable_snd)).mul
      ((hg.measurable.comp measurable_fst).sub (hg.measurable.comp measurable_snd))).mul
        ((measurable_heat s).comp measurable_uncurry_par)
  obtain ⟨C, _, hC⟩ := heat_pair_lintegral_bound d hs hG
  change Integrable H (ρ.prod ρ)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖H z‖ₑ ∂ρ.prod ρ) < ∞
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  exact (hC μ hgrowth R hR f g F G' hF hG' hlf hlg).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))

/-- Uniform energy estimate for Lipschitz functions on centered balls.
The upper growth hypothesis alone suffices for the nonnegative integrals. -/
theorem heatEnergy_bound (d : ℕ) (hs : 0 < s) (hG : 0 < G) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Point d),
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ R : ℝ, 0 < R → ∀ (f : Point d → ℝ) (F : ℝ), 0 < F →
      (∀ p q, |f p - f q| ≤ F * gauge (par p q)) →
      heatEnergy μ s (ball par 0 R) f ≤ ENNReal.ofReal (C * F^2 * R^(s+1)) := by
  obtain ⟨C, hC, hb⟩ := heat_pair_lintegral_bound d hs hG
  refine ⟨C, hC, ?_⟩
  intro μ hgrowth R hR f F hF hlf
  rw [heatEnergy, ENNReal.div_le_iff (by norm_num) (by norm_num), sq F]
  refine le_trans ?_ (hb μ hgrowth R hR f f F F hF hF hlf hlf)
  refine lintegral_mono fun p => lintegral_mono fun q => ?_
  rw [sq]
  exact ofReal_le_eNorm_real _

theorem heatEnergy_lt_top (hs : 0 < s) (hG : 0 < G)
    (hgrowth : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s))
    (hR : 0 < R) (hF : 0 < F)
    (hlf : ∀ p q, |f p - f q| ≤ F * gauge (par p q)) :
    heatEnergy μ s (ball par 0 R) f < ∞ := by
  obtain ⟨_, _, hb⟩ := heatEnergy_bound d hs hG
  exact (hb μ hgrowth R hR f F hF hlf).trans_lt ENNReal.ofReal_lt_top

end Parabolic
