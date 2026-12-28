-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EmbedBeta
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {x y : Point d}
  {s C A ε r R : ℝ}

/-- Nested balls cost only the ratio of the two moment normalizations.
Neither the centers nor the measure need satisfy any regularity hypothesis. -/
theorem betaSq_le_of_ball_subset {δ : Diff d} (μ : Measure (Point d)) (s : ℝ) (k : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hsub : ball δ x r ⊆ ball δ y R) :
    betaSq δ μ s k x r ≤ ENNReal.ofReal ((R / r) ^ (s + 2)) * betaSq δ μ s k y R := by
  have hp : 0 < (R / r) ^ (s + 2) := by positivity
  have hscale : (R / r) ^ (s + 2) * R ^ (-s - 2) = r ^ (-s - 2) := by
    rw [show -s - 2 = -(s + 2) by ring, Real.div_rpow hR.le hr.le,
      Real.rpow_neg hR.le, Real.rpow_neg hr.le, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', one_mul]
  unfold betaSq
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
  refine iInf_le_of_le a <| iInf_le_of_le V <| iInf_le_of_le hV ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, hscale]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le

/-- At a single scale only upper growth on the given ball is needed.
The distance assumption is imposed just on the support inside the ball. -/
theorem betaSq_le_of_flat (hr : 0 < r)
    (hmass : μ (ball par x r) ≤ ENNReal.ofReal (A * r ^ s))
    {a : Space d} {V : Submodule ℝ (Space d)} (hV : Module.finrank ℝ V = k)
    (hflat : ∀ q ∈ μ.support ∩ ball par x r, spatialDistance a V q ≤ ε * r) :
    betaSq par μ s k x r ≤ ENNReal.ofReal (A * ε ^ 2) := by
  have hm : MeasurableSet (ball par x r) :=
    measurableSet_gauge_mem continuous_uncurry_par.measurable measurableSet_Iio x
  have hmoment : (∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance a V q ^ 2) ∂μ) ≤
      ENNReal.ofReal ((ε * r) ^ 2) * μ (ball par x r) := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ)),
      ae_restrict_mem hm] with q hq hball
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ Metric.infDist_nonneg (hflat q ⟨hq, hball⟩) 2)
  unfold betaSq
  refine iInf_le_of_le a <| iInf_le_of_le V <| iInf_le_of_le hV ?_
  refine (mul_le_mul_of_nonneg_left
    (hmoment.trans (mul_le_mul_of_nonneg_left hmass zero_le)) zero_le).trans_eq ?_
  have hpow : r ^ (-s - 2) * (r ^ s * r ^ 2) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show -s - 2 + (s + 2) = 0 by ring, Real.rpow_zero]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  calc
    _ = A * ε ^ 2 * (r ^ (-s - 2) * (r ^ s * r ^ 2)) := by ring
    _ = _ := by rw [hpow, mul_one]

/-- The plane through the spatial center bounds the distance by the radius. -/
theorem betaSq_le_of_mass (hk : k ≤ d) (hr : 0 < r)
    (hmass : μ (ball par x r) ≤ ENNReal.ofReal (A * r ^ s)) :
    betaSq par μ s k x r ≤ ENNReal.ofReal A := by
  obtain ⟨V, _, hV⟩ := exists_le_submodule_finrank_eq hk ⊥ (by simp)
  have hflat : ∀ q ∈ μ.support ∩ ball par x r, spatialDistance x.1 V q ≤ 1 * r := by
    intro q hq
    have hdist : gauge (par x q) < r := hq.2
    rw [gauge_par_comm] at hdist
    rw [one_mul, spatialDistance]
    refine (Metric.infDist_le_dist_of_mem (show (0 : Space d) ∈ (V : Set (Space d))
      from V.zero_mem)).trans ?_
    rw [dist_zero_right]
    exact (spatial_le_gauge (par q x)).trans hdist.le
  simpa only [one_pow, mul_one] using betaSq_le_of_flat hr hmass hV hflat

/-- A ball of positive mass lies in a ball of twice its radius centered
on the support. This also covers radii beyond the support diameter. -/
theorem par_upper_growth_all_centers (d : ℕ) (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x : Point d, ∀ r : ℝ, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A * r ^ s) := by
  obtain ⟨G, hG, hg⟩ := (par_homogeneous (d := d)).upper_growth hs.le hC
  refine ⟨G * 2 ^ s, by positivity, ?_⟩
  intro μ hμ x r hr
  by_cases hzero : μ (ball par x r) = 0
  · rw [hzero]
    exact zero_le
  obtain ⟨y, hy, hys⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hzero)
  have hsub : ball par x r ⊆ ball par y (2 * r) := by
    intro q hq
    refine (par_triangle y x q).trans_lt ?_
    rw [gauge_par_comm y x]
    linarith only [show gauge (par x y) < r from hy, show gauge (par x q) < r from hq]
  refine (measure_mono hsub).trans ((hg μ hμ y hys _ (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, mul_assoc]

/-- One constant for the uniform bound and the quadratic improvement on
balls whose support lies in a spatial tube about a k-plane. -/
theorem betaSq_control (hk : k ≤ d) (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x : Point d, ∀ r : ℝ, 0 < r →
        betaSq par μ s k x r ≤ ENNReal.ofReal A ∧
        ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k →
          ∀ ε : ℝ, 0 < ε → (∀ q ∈ μ.support ∩ ball par x r, spatialDistance a V q ≤ ε * r) →
            betaSq par μ s k x r ≤ ENNReal.ofReal (A * ε ^ 2) := by
  obtain ⟨A, hA, hg⟩ := par_upper_growth_all_centers d hs hC
  refine ⟨A, hA, ?_⟩
  intro μ hμ x r hr
  have hmass := hg μ hμ x r hr
  exact ⟨betaSq_le_of_mass hk hr hmass, fun _ _ hV _ _ hflat =>
    betaSq_le_of_flat hr hmass hV hflat⟩

theorem betaSq_uniform (hk : k ≤ d) (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → betaSq par μ s k x r ≤ ENNReal.ofReal A := by
  obtain ⟨A, hA, hg⟩ := (par_homogeneous (d := d)).upper_growth hs.le hC
  exact ⟨A, hA, fun μ hμ x hx r hr => betaSq_le_of_mass hk hr (hg μ hμ x hx r hr)⟩

theorem betaSq_flat_uniform (d : ℕ) (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x : Point d, ∀ r : ℝ, 0 < r → ∀ (k : ℕ) (a : Space d) (V : Submodule ℝ (Space d)),
        Module.finrank ℝ V = k → ∀ ε : ℝ, 0 < ε →
        (∀ q ∈ μ.support ∩ ball par x r, spatialDistance a V q ≤ ε * r) →
          betaSq par μ s k x r ≤ ENNReal.ofReal (A * ε ^ 2) := by
  obtain ⟨A, hA, hg⟩ := par_upper_growth_all_centers d hs hC
  exact ⟨A, hA, fun μ hμ x r hr _ _ _ hV _ _ hflat =>
    betaSq_le_of_flat hr (hg μ hμ x r hr) hV hflat⟩

end Parabolic
