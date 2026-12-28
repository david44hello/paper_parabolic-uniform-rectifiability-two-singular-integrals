-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddFit
public import Parabolic.OddResponse
public import Parabolic.Net
public import Parabolic.WeightedGrowth
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd

variable {k d : ℕ} {s C A B r e c : ℝ} {U : Point d}
  {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d}
  {Q : Point d → Point d → ℝ} {μ ρ : Measure (Point d)}

/-- Center a nonempty preimage at one of its points and double the radius.
This bound is independent of the position of the affine plane. -/
theorem verticalVolume_ball_le (hs : s = (k : ℝ) + 2)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (U : Point d) {R : ℝ} (hR : 0 < R) :
    verticalVolume a L (ball par U R) ≤ ENNReal.ofReal (WeightedGrowth.boxMass k * (2 * R) ^ s) := by
  rw [verticalVolume, (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.map_apply]
  let E := affineChart a L ⁻¹' ball par U R
  rcases E.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [show affineChart a L ⁻¹' ball par U R = ∅ from h, measure_empty]
    exact zero_le
  have he (w : Point k) : gauge (par (affineChart a L z) (affineChart a L w)) =
      gauge (par z w) := by
    simp [gauge, par, affineChart, ← map_sub]
  have hsub : E ⊆ (-z + ·) ⁻¹' ball par 0 (2 * R) := by
    intro w hw
    change gauge (par 0 (-z + w)) < 2 * R
    rw [show par 0 (-z + w) = par z w by unfold par; abel, ← he]
    refine (par_triangle _ U _).trans_lt ?_
    rw [gauge_par_comm _ U]
    exact (add_lt_add (show gauge (par U (affineChart a L z)) < R from hz)
      (show gauge (par U (affineChart a L w)) < R from hw)).trans_eq (two_mul R).symm
  refine (measure_mono hsub).trans ?_
  rw [measure_preimage_add, ← Measure.volume_eq_prod]
  exact WeightedGrowth.volume_ball_le hs (by positivity)

private theorem integrable_pair [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (par U p) ∨ 15 * r ≤ gauge (par U q) → Q p q = 0) :
    Integrable (Function.uncurry Q) (ρ.prod μ) := by
  apply hc.integrable_of_hasCompactSupport
  have hK := isCompact_closedBall_par U (15 * r)
  apply HasCompactSupport.of_support_subset_isCompact (hK.prod hK)
  intro z hn
  exact ⟨(lt_of_not_ge fun h => hn (hz z.1 z.2 (.inl h))).le,
    (lt_of_not_ge fun h => hn (hz z.1 z.2 (.inr h))).le⟩

private theorem slice_support (hr : 0 < r)
    (hz : ∀ p q, 15 * r ≤ gauge (par U p) ∨ 15 * r ≤ gauge (par U q) → Q p q = 0)
    (p : Point d) : tsupport (Q p) ⊆ ball par U (90 * r) := by
  have hsub : tsupport (Q p) ⊆ closedBall par U (15 * r) := by
    refine closure_minimal ?_ (isCompact_closedBall_par _ _).isClosed
    exact fun q hq => (lt_of_not_ge fun h => hq (hz p q (.inr h))).le
  intro q hq
  exact (show gauge (par U q) ≤ 15 * r from hsub hq).trans_lt (by linarith)

/-- Apply the discrepancy estimate to each inner slice. The outer
integral only charges the ball containing the first-variable support. -/
private theorem replace_inner [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hr : 0 < r) (hf : Fits par μ s U r 90 A e a L c) (hB : 0 ≤ B)
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (par U p) ∨ 15 * r ≤ gauge (par U q) → Q p q = 0)
    (hl : ∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (par q q')) :
    |(∫ p, ∫ q, Q p q ∂μ ∂ρ) - c * (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂ρ)| ≤
      B * e * ρ.real (ball par U (15 * r)) := by
  let F := fun p => (∫ q, Q p q ∂μ) - c * ∫ q, Q p q ∂verticalVolume a L
  have h₁ : Integrable (fun p => ∫ q, Q p q ∂μ) ρ :=
    (integrable_pair hc hz).integral_prod_left
  have h₂ : Integrable (fun p => ∫ q, Q p q ∂verticalVolume a L) ρ :=
    (integrable_pair hc hz).integral_prod_left
  have hzero (p) (hp : p ∉ ball par U (15 * r)) : F p = 0 := by
    have he (q) : Q p q = 0 := hz p q (.inl (le_of_not_gt hp))
    simp [F, he]
  have hfin : ρ (ball par U (15 * r)) < ∞ :=
    (measure_mono (show ball par U (15 * r) ⊆ closedBall par U (15 * r) from
      fun x h => (show gauge (par U x) < 15 * r from h).le)).trans_lt
        (isCompact_closedBall_par _ _).measure_lt_top
  rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul c)]
  change |∫ p, F p ∂ρ| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hfin
  intro p _
  rw [Real.norm_eq_abs]
  have hcp : Continuous (Q p) := hc.comp (continuous_const.prodMk continuous_id)
  refine (hf.2.2.2 (Q p) hcp (slice_support hr hz p)
    (B * r ^ (-s - 1)) (by positivity) (hl p)).trans_eq ?_
  rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hr.le]
  have hpow := Real.rpow_pos_of_pos hr (s + 1)
  field_simp

/-- Compare against both model factors before imposing model cancellation. -/
theorem double_comparison [IsFiniteMeasureOnCompacts μ]
    (hr : 0 < r) (hf : Fits par μ s U r 90 A e a L c) (hB : 0 ≤ B)
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (par U p) ∨ 15 * r ≤ gauge (par U q) → Q p q = 0)
    (hp : ∀ p p' q, |Q p q - Q p' q| ≤ B * r ^ (-s - 1) * gauge (par p p'))
    (hq : ∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (par q q')) :
    |(∫ p, ∫ q, Q p q ∂μ ∂μ) -
      c ^ 2 * (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂verticalVolume a L)| ≤
      B * e * μ.real (ball par U (15 * r)) +
        c * (B * e * (verticalVolume a L).real (ball par U (15 * r))) := by
  let ν := verticalVolume a L
  have h₁ := replace_inner (ρ := μ) hr hf hB hc hz hq
  have h₂ := replace_inner (ρ := ν) (Q := fun q p => Q p q) hr hf hB
    (hc.comp continuous_swap) (fun q p h => hz p q h.symm) (fun q p p' => hp p p' q)
  rw [← integral_integral_swap (μ := μ) (ν := ν) (f := Q) (integrable_pair hc hz),
    ← integral_integral_swap (μ := ν) (ν := ν) (f := Q) (integrable_pair hc hz)] at h₂
  have htri (x y z : ℝ) : |x - c ^ 2 * z| ≤ |x - c * y| + c * |y - c * z| := by
    rw [show x - c ^ 2 * z = x - c * y + c * (y - c * z) by ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hf.1]
  exact (htri _ (∫ p, ∫ q, Q p q ∂ν ∂μ) _).trans
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hf.1))

/-- A localized two-variable kernel whose plane integral vanishes costs
one factor of the fitting error in the double integral. -/
theorem double_fit_bound (k d : ℕ) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hA : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 ≤ e →
      ∀ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), Fits par μ s U r 90 A e a L c →
      ∀ B : ℝ, 0 ≤ B → ∀ Q : Point d → Point d → ℝ, Continuous (Function.uncurry Q) →
      (∀ p q, 15 * r ≤ gauge (par U p) ∨ 15 * r ≤ gauge (par U q) → Q p q = 0) →
      (∀ p p' q, |Q p q - Q p' q| ≤ B * r ^ (-s - 1) * gauge (par p p')) →
      (∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (par q q')) →
      (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂verticalVolume a L) = 0 →
      |∫ p, ∫ q, Q p q ∂μ ∂μ| ≤ P * B * r ^ s * e := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨G, hG, hg⟩ := (par_homogeneous (d := d)).upper_growth hs0 hC
  have hk := WeightedGrowth.boxMass_pos k
  refine ⟨G * 15 ^ s + A * (WeightedGrowth.boxMass k * 30 ^ s), by positivity, ?_⟩
  intro μ hμ U hU r hr e he a L c hf B hB Q hc hz hp hq hzero
  have : μ.Regular := hμ.regular
  have h := double_comparison hr hf hB hc hz hp hq
  rw [hzero, mul_zero, sub_zero] at h
  have hm : μ.real (ball par U (15 * r)) ≤ G * (15 ^ s * r ^ s) := by
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg μ hμ U hU (15 * r) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15) hr.le] at hm'
    exact hm'
  have hv : (verticalVolume a L).real (ball par U (15 * r)) ≤
      WeightedGrowth.boxMass k * (30 ^ s * r ^ s) := by
    have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (verticalVolume_ball_le hs a L U (R := 15 * r) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity), show 2 * (15 * r) = 30 * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 30) hr.le] at hv'
    exact hv'
  have hBe := mul_nonneg hB he
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hm hBe)
    (mul_le_mul hf.2.1 (mul_le_mul_of_nonneg_left hv hBe)
      (mul_nonneg hBe measureReal_nonneg) hA.le)).trans_eq ?_)
  ring

end Parabolic.Odd
