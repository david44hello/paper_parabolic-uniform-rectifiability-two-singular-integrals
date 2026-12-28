-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AveragePlane
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d j : ℕ} {μ : Measure (Point d)} {γ : Measure ℝ} {x : Point d}
  {L : Space j →ₗᵢ[ℝ] Space d}

/-- Time marginal used to average a measure along the spatial plane. -/
abbrev averageTime (μ : Measure (Point d)) : Measure ℝ :=
  (μ.restrict (ball par 0 2)).map Prod.snd

private theorem average_ball_open (d : ℕ) (r : ℝ) : IsOpen (ball par (0 : Point d) r) :=
  isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))

private theorem average_zero_mem {r : ℝ} (hr : 0 < r) :
    (0 : Point d) ∈ ball par 0 r := by
  change gauge (par 0 (0 : Point d)) < r
  simpa [par, gauge] using hr

theorem averageTime_finite (hμ : μ.Regular) : IsFiniteMeasure (averageTime μ) := by
  have hs : ball par (0 : Point d) 2 ⊆ closedBall par 0 2 :=
    fun p hp => (show gauge (par 0 p) < 2 from hp).le
  have : IsFiniteMeasure (μ.restrict (ball par 0 2)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono hs).trans_lt (isCompact_closedBall_par _ _).measure_lt_top).ne
  unfold averageTime
  infer_instance

theorem averageTime_regular (hμ : μ.Regular) : (averageTime μ).Regular := by
  have := averageTime_finite hμ
  infer_instance

theorem mem_support_averageTime (hx : x ∈ μ.support) (hb : x ∈ ball par 0 2) :
    x.2 ∈ (averageTime μ).support := by
  have hx' : x ∈ (μ.restrict (ball par 0 2)).support :=
    Measure.interior_inter_support ⟨(average_ball_open d 2).interior_eq.symm ▸ hb, hx⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  refine lt_of_lt_of_le ?_ (Measure.le_map_apply measurable_snd.aemeasurable U)
  exact (Measure.mem_support_iff_forall _).mp hx' _
    (continuous_snd.continuousAt.preimage_mem_nhds hU)

theorem zero_mem_support_averageTime (hz : 0 ∈ μ.support) :
    0 ∈ (averageTime μ).support :=
  mem_support_averageTime hz (average_zero_mem zero_lt_two)

theorem averageTime_ne_zero (hz : 0 ∈ μ.support) : averageTime μ ≠ 0 :=
  Measure.nonempty_support_iff.mp ⟨0, zero_mem_support_averageTime hz⟩

private theorem productModel_zero_map (L : Space j →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) :
    productModel par 0 L γ =
      ((volume : Measure (Space j)).prod γ).map (fun z : Point j => (L z.1, z.2)) := by
  simp [productModel, par]

/-- Every spatial parameter is a support point of plane volume. Pair it
with any support time and apply the continuous plane chart. -/
theorem mem_support_productModel_zero (L : Space j →ₗᵢ[ℝ] Space d) [SFinite γ]
    (v : Space j) {t : ℝ} (ht : t ∈ γ.support) :
    (L v, t) ∈ (productModel par 0 L γ).support := by
  let P := fun z : Point j => (L z.1, z.2)
  have hc : Continuous P := (L.continuous.comp continuous_fst).prodMk continuous_snd
  rw [productModel_zero_map, Measure.mem_support_iff_forall]
  intro U hU
  refine lt_of_lt_of_le ?_ (Measure.le_map_apply hc.aemeasurable U)
  have hpre : P ⁻¹' U ∈ 𝓝 (v, t) := hc.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, T, hT, hsub⟩ := mem_nhds_prod_iff.mp hpre
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos_iff.mpr ⟨volume.measure_pos_of_mem_nhds hV,
    (Measure.mem_support_iff_forall _).mp ht _ hT⟩

theorem mem_support_averagePlane (hμ : μ.Regular) (hx : x ∈ μ.support)
    (hxL : x.1 ∈ Set.range L) (hb : x ∈ ball par 0 1) :
    x ∈ (productModel par 0 L (averageTime μ)).support := by
  have := averageTime_finite hμ
  have ht := mem_support_averageTime hx
    ((show gauge (par 0 x) < 1 from hb).trans one_lt_two)
  obtain ⟨v, hv⟩ := hxL
  simpa only [hv, Prod.mk.eta] using mem_support_productModel_zero L v ht

theorem zero_mem_support_averagePlane (L : Space j →ₗᵢ[ℝ] Space d)
    (hμ : μ.Regular) (hz : 0 ∈ μ.support) :
    0 ∈ (productModel par 0 L (averageTime μ)).support :=
  mem_support_averagePlane hμ hz ⟨0, L.map_zero⟩ (average_zero_mem zero_lt_one)

/-- The chart preimage of a centered ball is bounded in the plane parameter.
A finite time marginal therefore suffices for finite mass on every such ball. -/
theorem productModel_zero_ball_lt_top (L : Space j →ₗᵢ[ℝ] Space d)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (r : ℝ) :
    productModel par 0 L γ (ball par 0 r) < ∞ := by
  let P := fun z : Point j => (L z.1, z.2)
  have hc : Continuous P := (L.continuous.comp continuous_fst).prodMk continuous_snd
  have hsub : P ⁻¹' ball par 0 r ⊆ Metric.ball (0 : Space j) r ×ˢ (univ : Set ℝ) := by
    intro z hz
    have hg : gauge (par 0 (P z)) < r := hz
    rw [par, zero_sub, gauge_neg] at hg
    have hnorm : ‖L z.1‖ < r := (spatial_le_gauge (P z)).trans_lt hg
    refine ⟨?_, mem_univ _⟩
    rw [Metric.mem_ball, dist_zero_right, ← L.norm_map]
    exact hnorm
  rw [productModel_zero_map, Measure.map_apply hc.measurable (average_ball_open d r).measurableSet]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top (measure_lt_top γ univ)

theorem productModel_zero_locallyFinite (L : Space j →ₗᵢ[ℝ] Space d)
    (γ : Measure ℝ) [IsFiniteMeasure γ] :
    IsLocallyFiniteMeasure (productModel par 0 L γ) := by
  constructor
  intro x
  let r := gauge (par 0 x) + 1
  refine ⟨ball par 0 r, (average_ball_open d r).mem_nhds ?_,
    productModel_zero_ball_lt_top L γ r⟩
  exact lt_add_one (gauge (par 0 x))

theorem averagePlane_ball_pos_lt_top (L : Space j →ₗᵢ[ℝ] Space d)
    (hμ : μ.Regular) (hz : 0 ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < productModel par 0 L (averageTime μ) (ball par 0 r) ∧
      productModel par 0 L (averageTime μ) (ball par 0 r) < ∞ := by
  have := averageTime_finite hμ
  exact ⟨(Measure.mem_support_iff_forall _).mp (zero_mem_support_averagePlane L hμ hz) _
      ((average_ball_open d r).mem_nhds (average_zero_mem hr)),
    productModel_zero_ball_lt_top L _ r⟩

theorem averagePlane_half_ball (L : Space j →ₗᵢ[ℝ] Space d)
    (hμ : μ.Regular) (hz : 0 ∈ μ.support) :
    0 < productModel par 0 L (averageTime μ) (ball par 0 (1 / 2)) ∧
      productModel par 0 L (averageTime μ) (ball par 0 (1 / 2)) < ∞ :=
  averagePlane_ball_pos_lt_top L hμ hz (by norm_num)

/-- Restriction to the unit ball preserves all the stated interior support points. -/
theorem mem_support_averagePlane_restrict (hμ : μ.Regular) (hx : x ∈ μ.support)
    (hxL : x.1 ∈ Set.range L) (hb : x ∈ ball par 0 1) :
    x ∈ ((productModel par 0 L (averageTime μ)).restrict (ball par 0 1)).support :=
  Measure.interior_inter_support ⟨(average_ball_open d 1).interior_eq.symm ▸ hb,
    mem_support_averagePlane hμ hx hxL hb⟩

theorem averagePlane_restrict_finite_ne_zero (L : Space j →ₗᵢ[ℝ] Space d)
    (hμ : μ.Regular) (hz : 0 ∈ μ.support) :
    IsFiniteMeasure ((productModel par 0 L (averageTime μ)).restrict (ball par 0 1)) ∧
      (productModel par 0 L (averageTime μ)).restrict (ball par 0 1) ≠ 0 := by
  obtain ⟨hpos, hfin⟩ := averagePlane_ball_pos_lt_top L hμ hz zero_lt_one
  exact ⟨isFiniteMeasure_restrict.mpr hfin.ne, fun he => hpos.ne' (Measure.restrict_eq_zero.mp he)⟩

theorem averagePlane_restrict_locallyFinite (L : Space j →ₗᵢ[ℝ] Space d)
    (hμ : μ.Regular) :
    IsLocallyFiniteMeasure ((productModel par 0 L (averageTime μ)).restrict (ball par 0 1)) := by
  have := averageTime_finite hμ
  have := productModel_zero_locallyFinite L (averageTime μ)
  infer_instance

end Parabolic
