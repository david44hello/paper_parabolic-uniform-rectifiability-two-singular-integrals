-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Transfer
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

/-- A spatial affine function with zero squared integral on the unit ball
vanishes globally. The restriction to time zero contains every sufficiently
small spatial vector. -/
theorem spatial_affine_zero_of_unit_integral {k : ℕ} (T : Space k →L[ℝ] ℝ) (a : ℝ)
    (hsq : (∫ p in ball par (0 : Point k) 1, (T p.1 + a)^2) = 0) :
    ∀ y : Space k, T y + a = 0 := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hc : Continuous (fun p : Point k => (T p.1 + a)^2) :=
    ((T.continuous.comp continuous_fst).add continuous_const).pow 2
  have hi : IntegrableOn (fun p : Point k => (T p.1 + a)^2) (ball par 0 1) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (ball_subset_metric_closedBall 0 zero_le_one)
  have ho : IsOpen (ball par (0 : Point k) 1) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hsq
  have he := Measure.eqOn_open_of_ae_eq hae ho hc.continuousOn continuousOn_const
  have hsmall (y : Space k) (hy : ‖y‖ < 1) : T y + a = 0 := by
    have hmem : (y, (0 : ℝ)) ∈ ball par (0 : Point k) 1 := by
      change gauge (par 0 (y,0)) < 1
      rwa [par, zero_sub, gauge_neg, gauge_time_zero]
    have hz : (T y + a)^2 = 0 := he hmem
    simpa using hz
  have ha : a = 0 := by simpa using hsmall 0 (by simp)
  intro y
  let t := (‖y‖ + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hty : ‖t • y‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    unfold t
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_add_one _
  have h := hsmall (t • y) hty
  rw [map_smul, smul_eq_mul, ha, add_zero] at h
  rw [ha, add_zero]
  exact (mul_eq_zero.mp h).resolve_left ht.ne'

/-- The chart transports the Riesz vector of the spatial functional to an
ambient affine test. Its pairing is the squared integral in plane coordinates. -/
theorem affine_chart_pairing {d k : ℕ} (L : Space k →ₗᵢ[ℝ] Space d)
    {c : ℝ} (hc : 0 < c) {ν : Measure (Point d)}
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    {v : Point d → ℝ} {T : Space k →L[ℝ] ℝ} {a : ℝ}
    (haff : v ∘ linearChart L =ᵐ[volume] (fun p => T p.1 + a)) :
    ∃ w : Space d, (∫ p in ball par 0 1, (a + inner ℝ w p.1) * v p ∂ν) =
      c * ∫ p in ball par (0 : Point k) 1, (T p.1 + a)^2 := by
  let w := L ((InnerProductSpace.toDual ℝ (Space k)).symm T)
  have hw (p : Point k) : inner ℝ w (linearChart L p).1 = T p.1 := by
    unfold w linearChart
    rw [L.inner_map_map, InnerProductSpace.toDual_symm_apply]
  have hpre : linearChart L ⁻¹' ball par 0 1 = ball par 0 1 := by
    simpa only [show linearChart L 0 = 0 by simp [linearChart]] using
      (par_linearChart L).local_ball 0 1
  refine ⟨w,?_⟩
  rw [hν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    smul_eq_mul, (par_linearChart L).embed.setIntegral_map, hpre]
  apply congrArg (fun b : ℝ => c * b)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae haff] with p hp
  change v (linearChart L p) = T p.1 + a at hp
  rw [hw, hp, add_comm a, sq]

/-- An affine height on a plane that is orthogonal on the unit ball to
every ambient spatial affine test vanishes almost everywhere on the plane. -/
theorem affine_vanish {d k : ℕ} (L : Space k →ₗᵢ[ℝ] Space d)
    {c : ℝ} (hc : 0 < c) {ν : Measure (Point d)}
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    {v : Point d → ℝ} (hv : Measurable v) {T : Space k →L[ℝ] ℝ} {a : ℝ}
    (haff : v ∘ linearChart L =ᵐ[volume] (fun p => T p.1 + a))
    (hortho : ∀ w : Space d, ∀ t : ℝ,
      (∫ p in ball par 0 1, (t + inner ℝ w p.1) * v p ∂ν) = 0) :
    v =ᵐ[ν] 0 := by
  obtain ⟨w,hpair⟩ := affine_chart_pairing L hc hν haff
  rw [hortho w a] at hpair
  have hsq := (mul_eq_zero.mp hpair.symm).resolve_left hc.ne'
  have hzero := spatial_affine_zero_of_unit_integral T a hsq
  change ∀ᵐ p ∂ν, v p = 0
  rw [hν, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne']
  apply (ae_map_iff (par_linearChart L).embed.measurable.aemeasurable
    (measurableSet_eq_fun hv measurable_const)).mpr
  filter_upwards [haff] with p hp
  exact hp.trans (hzero p.1)

end Parabolic
