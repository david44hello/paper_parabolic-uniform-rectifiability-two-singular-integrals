-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.OddDouble
public import Parabolic.PlaneZero
public import Parabolic.LocalScalar

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {k n : ℕ} {s C A B r e c : ℝ} {U : Point (n+n)}
  {a : Space (n+n)} {L : Space k →ₗᵢ[ℝ] Space (n+n)}
  {Q : Point (n+n) → Point (n+n) → ℝ} {μ ρ : Measure (Point (n+n))}

/-- The group correction translates each time fiber of the affine chart,
preserving its volume and hence the parabolic ball estimate. -/
theorem verticalVolume_ball_le (hs : s = (k : ℝ) + 2)
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (U : Point (n+n))
    {R : ℝ} (hR : 0 < R) :
    verticalVolume a L (ball (groupDiff n) U R) ≤
      ENNReal.ofReal (WeightedGrowth.boxMass k * (2 * R) ^ s) := by
  refine le_trans (le_of_eq ?_) (Parabolic.Odd.verticalVolume_ball_le hs a L U hR)
  have hg : MeasurableSet (ball (groupDiff n) U R) :=
    measurableSet_gauge_mem (measurable_uncurry_groupDiff n) measurableSet_Iio U
  have hp : MeasurableSet (ball par U R) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio U
  have hm := (affineChart_isometry a L).continuous.measurable
  unfold verticalVolume
  rw [Measure.map_apply hm hg, Measure.map_apply hm hp,
    Measure.prod_apply (hm hg), Measure.prod_apply (hm hp)]
  refine lintegral_congr fun v => ?_
  let Δ := inner ℝ (rotate (a + L v)) U.1 / 2
  have hsec : Prod.mk v ⁻¹' (affineChart a L ⁻¹' ball (groupDiff n) U R) =
      (· + Δ) ⁻¹' (Prod.mk v ⁻¹' (affineChart a L ⁻¹' ball par U R)) := by
    ext t
    change gauge (groupDiff n U (a + L v, t)) < R ↔
      gauge (par U (a + L v, t + Δ)) < R
    have he : groupDiff n U (a + L v, t) = par U (a + L v, t + Δ) := by
      apply Prod.ext
      · rfl
      · change U.2 - t - Δ = U.2 - (t + Δ)
        ring
    rw [he]
  rw [hsec, measure_preimage_add_right]

private theorem integrable_pair [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (groupDiff n U p) ∨
      15 * r ≤ gauge (groupDiff n U q) → Q p q = 0) :
    Integrable (Function.uncurry Q) (ρ.prod μ) := by
  apply hc.integrable_of_hasCompactSupport
  have hR : 0 < max (15 * r) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hK := compact_group_ball U hR
  apply HasCompactSupport.of_support_subset_isCompact (hK.prod hK)
  intro z hn
  exact ⟨(lt_of_not_ge fun h => hn (hz z.1 z.2 (.inl h))).le.trans (le_max_left _ _),
    (lt_of_not_ge fun h => hn (hz z.1 z.2 (.inr h))).le.trans (le_max_left _ _)⟩

private theorem slice_support (hr : 0 < r)
    (hz : ∀ p q, 15 * r ≤ gauge (groupDiff n U p) ∨
      15 * r ≤ gauge (groupDiff n U q) → Q p q = 0)
    (p : Point (n+n)) : tsupport (Q p) ⊆ ball (groupDiff n) U (90 * r) := by
  have hclosed : IsClosed (closedBall (groupDiff n) U (15 * r)) :=
    isClosed_Iic.preimage (continuous_gauge.comp (group_right_closed U).continuous)
  have hsub : tsupport (Q p) ⊆ closedBall (groupDiff n) U (15 * r) := by
    refine closure_minimal ?_ hclosed
    exact fun q hq => (lt_of_not_ge fun h => hq (hz p q (.inr h))).le
  intro q hq
  exact (show gauge (groupDiff n U q) ≤ 15 * r from hsub hq).trans_lt (by linarith)

/-- Apply the discrepancy estimate to each inner slice. The outer
integral only charges the ball containing the first-variable support. -/
private theorem replace_inner [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hr : 0 < r) (hf : Fits (groupDiff n) μ s U r 90 A e a L c) (hB : 0 ≤ B)
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (groupDiff n U p) ∨
      15 * r ≤ gauge (groupDiff n U q) → Q p q = 0)
    (hl : ∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (groupDiff n q q')) :
    |(∫ p, ∫ q, Q p q ∂μ ∂ρ) - c * (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂ρ)| ≤
      B * e * ρ.real (ball (groupDiff n) U (15 * r)) := by
  let F := fun p => (∫ q, Q p q ∂μ) - c * ∫ q, Q p q ∂verticalVolume a L
  have h₁ : Integrable (fun p => ∫ q, Q p q ∂μ) ρ :=
    (integrable_pair hc hz).integral_prod_left
  have h₂ : Integrable (fun p => ∫ q, Q p q ∂verticalVolume a L) ρ :=
    (integrable_pair hc hz).integral_prod_left
  have hzero (p) (hp : p ∉ ball (groupDiff n) U (15 * r)) : F p = 0 := by
    have he (q) : Q p q = 0 := hz p q (.inl (le_of_not_gt hp))
    simp [F, he]
  have hfin : ρ (ball (groupDiff n) U (15 * r)) < ∞ :=
    (measure_mono (show ball (groupDiff n) U (15 * r) ⊆
        closedBall (groupDiff n) U (15 * r) from
      fun x h => (show gauge (groupDiff n U x) < 15 * r from h).le)).trans_lt
        (compact_group_ball U (by positivity : 0 < 15 * r)).measure_lt_top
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
    (hr : 0 < r) (hf : Fits (groupDiff n) μ s U r 90 A e a L c) (hB : 0 ≤ B)
    (hc : Continuous (Function.uncurry Q))
    (hz : ∀ p q, 15 * r ≤ gauge (groupDiff n U p) ∨
      15 * r ≤ gauge (groupDiff n U q) → Q p q = 0)
    (hp : ∀ p p' q, |Q p q - Q p' q| ≤ B * r ^ (-s - 1) * gauge (groupDiff n p p'))
    (hq : ∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (groupDiff n q q')) :
    |(∫ p, ∫ q, Q p q ∂μ ∂μ) -
      c ^ 2 * (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂verticalVolume a L)| ≤
      B * e * μ.real (ball (groupDiff n) U (15 * r)) +
        c * (B * e * (verticalVolume a L).real (ball (groupDiff n) U (15 * r))) := by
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
theorem double_fit_bound (k n : ℕ) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hA : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 ≤ e →
      ∀ (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
      Fits (groupDiff n) μ s U r 90 A e a L c →
      ∀ B : ℝ, 0 ≤ B → ∀ Q : Point (n+n) → Point (n+n) → ℝ,
      Continuous (Function.uncurry Q) →
      (∀ p q, 15 * r ≤ gauge (groupDiff n U p) ∨
        15 * r ≤ gauge (groupDiff n U q) → Q p q = 0) →
      (∀ p p' q, |Q p q - Q p' q| ≤ B * r ^ (-s - 1) * gauge (groupDiff n p p')) →
      (∀ p q q', |Q p q - Q p q'| ≤ B * r ^ (-s - 1) * gauge (groupDiff n q q')) →
      (∫ p, ∫ q, Q p q ∂verticalVolume a L ∂verticalVolume a L) = 0 →
      |∫ p, ∫ q, Q p q ∂μ ∂μ| ≤ P * B * r ^ s * e := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨G, hG, hg⟩ := (group_homogeneous n).upper_growth hs0 hC
  have hk := WeightedGrowth.boxMass_pos k
  refine ⟨G * 15 ^ s + A * (WeightedGrowth.boxMass k * 30 ^ s), by positivity, ?_⟩
  intro μ hμ U hU r hr e he a L c hf B hB Q hc hz hp hq hzero
  have : μ.Regular := hμ.regular
  have h := Parabolic.Odd.Heis.double_comparison hr hf hB hc hz hp hq
  rw [hzero, mul_zero, sub_zero] at h
  have hm : μ.real (ball (groupDiff n) U (15 * r)) ≤ G * (15 ^ s * r ^ s) := by
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg μ hμ U hU (15 * r) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15) hr.le] at hm'
    exact hm'
  have hv : (verticalVolume a L).real (ball (groupDiff n) U (15 * r)) ≤
      WeightedGrowth.boxMass k * (30 ^ s * r ^ s) := by
    have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (Parabolic.Odd.Heis.verticalVolume_ball_le hs a L U (R := 15 * r) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity), show 2 * (15 * r) = 30 * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 30) hr.le] at hv'
    exact hv'
  have hBe := mul_nonneg hB he
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hm hBe)
    (mul_le_mul hf.2.1 (mul_le_mul_of_nonneg_left hv hBe)
      (mul_nonneg hBe measureReal_nonneg) hA.le)).trans_eq ?_)
  ring

end Parabolic.Odd.Heis
