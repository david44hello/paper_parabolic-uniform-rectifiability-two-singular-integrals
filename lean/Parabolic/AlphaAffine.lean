-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

private abbrev AffineBallCoeffs (k d : ℕ) :=
  Space d × (Space k →L[ℝ] Space d)

private def affineBallL1 {k d : ℕ} (p : AffineBallCoeffs k d) : ℝ :=
  ∫ v in Metric.ball (0 : Space k) 1, ‖p.1 + p.2 v‖

private theorem continuous_affineBallL1 (k d : ℕ) :
    Continuous (affineBallL1 (k := k) (d := d)) := by
  have hm : MeasurableSet (Metric.ball (0 : Space k) 1) :=
    Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space k) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hc : Continuous (fun p : AffineBallCoeffs k d => ‖p.1‖ + ‖p.2‖) :=
    continuous_fst.norm.add continuous_snd.norm
  rw [continuous_iff_continuousAt]
  intro p
  have hn : ∀ᶠ q in 𝓝 p, ‖q.1‖ + ‖q.2‖ < ‖p.1‖ + ‖p.2‖ + 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  unfold affineBallL1
  refine continuousAt_of_dominated
    (F := fun (q : AffineBallCoeffs k d) (v : Space k) => ‖q.1 + q.2 v‖)
    (bound := fun _ => ‖p.1‖ + ‖p.2‖ + 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun q => (show Continuous
      (fun v : Space k => ‖q.1 + q.2 v‖) by fun_prop).aestronglyMeasurable
  · filter_upwards [hn] with q hq
    filter_upwards [ae_restrict_mem hm] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ‖q.1‖ + ‖q.2 v‖ := norm_add_le _ _
      _ ≤ ‖q.1‖ + ‖q.2‖ := add_le_add le_rfl
        ((q.2.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv.le))
      _ ≤ _ := hq.le
  · exact Eventually.of_forall fun v => (show Continuous
      (fun q : AffineBallCoeffs k d => ‖q.1 + q.2 v‖) by fun_prop).continuousAt

private theorem affineBallL1_pos {k d : ℕ} (p : AffineBallCoeffs k d)
    (hp : ‖p‖ = 1) : 0 < affineBallL1 p := by
  have hc : Continuous (fun v : Space k => ‖p.1 + p.2 v‖) :=
    (continuous_const.add p.2.continuous).norm
  have hi : IntegrableOn (fun v : Space k => ‖p.1 + p.2 v‖)
      (Metric.ball (0 : Space k) 1) volume :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space k) 1)).mono_set
        (fun _ hv => Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le)
  unfold affineBallL1
  refine lt_of_le_of_ne (integral_nonneg fun v => norm_nonneg (p.1 + p.2 v)) ?_
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun v => norm_nonneg (p.1 + p.2 v)) hi).mp hz.symm
  have he := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
    hc.continuousOn continuousOn_const
  have hsmall (v : Space k) (hv : ‖v‖ < 1) : p.1 + p.2 v = 0 := by
    have hmem : v ∈ Metric.ball (0 : Space k) 1 := by
      rwa [Metric.mem_ball, dist_zero_right]
    have h : ‖p.1 + p.2 v‖ = 0 := he hmem
    exact norm_eq_zero.mp h
  have hb : p.1 = 0 := by simpa using hsmall 0 (by simp)
  have hT : p.2 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    change p.2 v = 0
    let t := (‖v‖ + 1)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have htv : ‖t • v‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      unfold t
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]
      exact lt_add_one _
    have h := hsmall (t • v) htv
    rw [hb, zero_add, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left ht.ne'
  have hzero : p = 0 := Prod.ext hb hT
  rw [hzero, norm_zero] at hp
  exact zero_ne_one hp

private theorem affineBallL1_smul {k d : ℕ} (p : AffineBallCoeffs k d)
    {a : ℝ} (ha : 0 ≤ a) :
    affineBallL1 (a • p) = a * affineBallL1 p := by
  unfold affineBallL1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change ‖a • p.1 + a • (p.2 v)‖ = a * ‖p.1 + p.2 v‖
  rw [← smul_add, norm_smul, Real.norm_of_nonneg ha]

/-- The spatial L¹ norm on the unit ball controls both coefficients of
an affine map, uniformly in the coefficients and including dimension zero. -/
theorem affine_l1 (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : Space d) (T : Space k →L[ℝ] Space d),
        ‖b‖ + ‖T‖ ≤ C * ∫ v in Metric.ball (0 : Space k) 1, ‖b + T v‖ := by
  let S := {p : AffineBallCoeffs k d | ‖p‖ = 1}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : AffineBallCoeffs k d) 1).of_isClosed_subset ?_ ?_
    · exact isClosed_eq continuous_norm continuous_const
    · intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (show ‖p‖ = 1 from hp).le
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ S, m ≤ affineBallL1 p := by
    by_cases h : S.Nonempty
    · obtain ⟨p, hp, hleast⟩ := hS.exists_isMinOn h
        (continuous_affineBallL1 k d).continuousOn
      exact ⟨affineBallL1 p, affineBallL1_pos p hp, fun _ hq => hleast hq⟩
    · exact ⟨1, zero_lt_one, fun q hq => (h ⟨q, hq⟩).elim⟩
  obtain ⟨m, hm, hl⟩ := hmin
  have hbound (p : AffineBallCoeffs k d) : ‖p‖ ≤ m⁻¹ * affineBallL1 p := by
    rw [le_inv_mul_iff₀ hm]
    by_cases hz : p = 0
    · rw [hz, norm_zero, mul_zero]
      unfold affineBallL1
      exact integral_nonneg fun _ => norm_nonneg _
    have hp := norm_pos_iff.mpr hz
    have hu : ‖p‖⁻¹ • p ∈ S := by
      change ‖‖p‖⁻¹ • p‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have h := hl _ hu
    rw [affineBallL1_smul p (inv_nonneg.mpr hp.le), le_inv_mul_iff₀ hp] at h
    rw [mul_comm m]
    exact h
  refine ⟨2 * m⁻¹, by positivity, ?_⟩
  intro b T
  have h := hbound (b, T)
  rw [Prod.norm_def] at h
  change ‖b‖ + ‖T‖ ≤ 2 * m⁻¹ * affineBallL1 (b, T)
  rw [mul_assoc, two_mul]
  exact add_le_add ((le_max_left ‖b‖ ‖T‖).trans h)
    ((le_max_right ‖b‖ ‖T‖).trans h)

end Parabolic
