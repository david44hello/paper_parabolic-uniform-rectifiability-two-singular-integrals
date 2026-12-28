-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SmallCover
public import Parabolic.TimeDecay
public import Parabolic.TimeWeight
public import Parabolic.GroupScale
public import Parabolic.BetaScale

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.TimeTent

/-- On the first block the weight is at least one throughout the unit ball. -/
theorem unit_ball_le_lineMeasure_lifted {d : ℕ} {ν : Measure (Point d)}
    (_hν : ν.Regular) (U : Set ℝ) (hU : IsOpen U) :
    ν (ball par 0 1 ∩ Prod.snd ⁻¹' U) ≤ lineMeasure (lifted ν) U := by
  have he := (subgroup_isometry d).isClosedEmbedding.measurableEmbedding
  have hm : MeasurableSet (Prod.snd ⁻¹' U : Set (Point (d+d))) :=
    hU.measurableSet.preimage measurable_snd
  rw [lineMeasure, Measure.map_apply measurable_snd hU.measurableSet, withDensity_apply _ hm,
    lifted, Measure.restrict_map he.measurable hm, he.lintegral_map]
  let E : Set (Point d) := ball par 0 1 ∩ Prod.snd ⁻¹' U
  have hE : MeasurableSet E :=
    (measurable_ball 0 1).inter (hU.measurableSet.preimage measurable_snd)
  calc
    ν E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂ν := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ p in E, ENNReal.ofReal (weight (subgroup d p) ^ 2) ∂ν := by
      refine setLIntegral_mono' hE fun p hp => ?_
      have hg : gauge p < 1 := by
        simpa only [par, sub_zero] using (gauge_par_comm p 0).trans_lt hp.1
      have hw : 1 ≤ weight (subgroup d p) := by
        rw [weight, gauge_subgroup]
        exact le_max_of_le_left (by linarith)
      exact ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (one_le_pow₀ hw))
    _ ≤ _ := lintegral_mono_set (show E ⊆ subgroup d ⁻¹' (Prod.snd ⁻¹' U) from inter_subset_right)

/-- Transfer the normalized estimate to a support ball by pulling back its
time set along the inverse of the time normalization. -/
private theorem small_on_ball {d : ℕ} {s δ η r : ℝ}
    {μ : Measure (Point d)} {p : Point d} (hr : 0 < r)
    (hsmall : ∀ V : Set ℝ, IsOpen V → volume V ≤ ENNReal.ofReal δ →
      normalizeMeasure par s μ p r (ball par 0 1 ∩ Prod.snd ⁻¹' V) ≤ ENNReal.ofReal η)
    (U : Set ℝ) (hU : IsOpen U) (hvol : volume U ≤ ENNReal.ofReal (δ * r ^ 2)) :
    μ (ball par p r ∩ Prod.snd ⁻¹' U) ≤ ENNReal.ofReal (η * r ^ s) := by
  let V := (r ^ 2 * ·) ⁻¹' ((· + p.2) ⁻¹' U)
  have hV : IsOpen V :=
    (hU.preimage (continuous_id.add continuous_const)).preimage
      (continuous_const.mul continuous_id)
  have hne := pow_ne_zero 2 hr.ne'
  have hv : volume V ≤ ENNReal.ofReal δ := by
    unfold V
    rw [Real.volume_preimage_mul_left hne, measure_preimage_add_right, ← inv_pow,
      abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hvol zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm, inv_pow, inv_mul_cancel₀ hne,
      mul_one]
  have he : normalizeMap par p r ⁻¹' (Prod.snd ⁻¹' V) = Prod.snd ⁻¹' U := by
    ext q
    change r ^ 2 * ((r⁻¹) ^ 2 * (q.2 - p.2)) + p.2 ∈ U ↔ q.2 ∈ U
    rw [inv_pow, mul_inv_cancel_left₀ hne, sub_add_cancel]
  have hm : MeasurableSet (ball par (0 : Point d) 1 ∩ Prod.snd ⁻¹' V) :=
    (measurable_ball _ _).inter (hV.measurableSet.preimage measurable_snd)
  have h := hsmall V hV hv
  rw [normalizeMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (par_homogeneous.continuous_normalizeMap p r).measurable hm,
    preimage_inter, par_homogeneous.preimage_unit_ball hr, he] at h
  have hp := Real.rpow_pos_of_pos hr (-s)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hp.le, mul_left_comm, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, mul_one]
  exact h

/-- Uniform small-set control on normalized lifted line measures implies
the time projection power estimate on all admissible balls. -/
theorem power_of_line_small {d k : ℕ} {s C M : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M)
    (h : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ν : Measure (Point d),
      ADR par s C ν → Square par ν s k M → 0 ∈ ν.support → Below par ν 1 →
        ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal δ →
          lineMeasure (lifted ν) U ≤ ENNReal.ofReal η) :
    ∃ W θ : ℝ, 0 < W ∧ 0 < θ ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → Square par μ s k M → Power μ s W θ := by
  -- Square.normalize preserves M exactly, so the reduction works for any sign.
  have _ := hM
  obtain ⟨η, hη, hcover⟩ := small_cover d hs hC
  obtain ⟨δ, hδ, hline⟩ := h η hη
  obtain ⟨A, hA, hdecay⟩ := hcover δ hδ
  refine ⟨4 * C, Real.log 2 / Real.log A, by positivity,
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hA), ?_⟩
  intro μ hμ hsq
  refine power_of_time_decay hA hC (fun p hp R hR hD => (hμ.bounds p hp R hR hD).2)
    (hdecay μ hμ ?_)
  intro p hp r hr hD
  obtain ⟨hν, hz, hb⟩ := hμ.normalize_at par_homogeneous hp hr hD
  refine small_on_ball hr ?_
  intro V hV hv
  exact (unit_ball_le_lineMeasure_lifted hν.regular V hV).trans
    (hline _ hν (hsq.normalize p hr) hz hb V hV hv)

end Parabolic.TimeTent
