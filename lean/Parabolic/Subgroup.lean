-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupScalar

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d k : ℕ} {s C M : ℝ} {μ : Measure (Point d)}

theorem firstBlock_skew_zero (x y : Space d) :
    inner ℝ (rotate (firstBlock d x)) (firstBlock d y) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [rotate_left,rotate_right]
  simp only [firstBlock, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Fin.addCases_left, Fin.addCases_right, inner_zero_right, neg_zero,
    inner_zero_left, Finset.sum_const_zero, add_zero]

theorem subgroup_isometry (d : ℕ) : Isometry (subgroup d) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [subgroup, linearChart, Prod.dist_eq, (firstBlock d).isometry.dist_eq]

theorem subgroup_diff (x y : Point d) :
    groupDiff d (subgroup d x) (subgroup d y) = subgroup d (par x y) := by
  apply Prod.ext
  · simp [subgroup,linearChart,groupDiff,par,map_sub]
  · simp [subgroup,linearChart,groupDiff,par,firstBlock_skew_zero]

@[simp] theorem gauge_subgroup (p : Point d) : gauge (subgroup d p) = gauge p := by
  simp [subgroup,linearChart,gauge]

theorem subgroup_ball (p : Point d) (r : ℝ) :
    subgroup d ⁻¹' ball (groupDiff d) (subgroup d p) r = ball par p r := by
  ext q
  simp only [mem_preimage, ball, mem_ofPred_eq, subgroup_diff, gauge_subgroup]

theorem support_lifted (μ : Measure (Point d)) :
    (lifted μ).support = subgroup d '' μ.support := by
  have he := (subgroup_isometry d).isClosedEmbedding
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (he.isClosedMap _ Measure.isClosed_support)
    rw [mem_ae_iff,lifted,he.measurableEmbedding.map_apply]
    have hsub : subgroup d ⁻¹' (subgroup d '' μ.support)ᶜ ⊆ μ.supportᶜ :=
      fun _ hx h => hx (mem_image_of_mem _ h)
    exact measure_mono_null hsub Measure.measure_compl_support
  · rintro _ ⟨x,hx,rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hu
    rw [lifted,he.measurableEmbedding.map_apply]
    exact (Measure.mem_support_iff_forall _).mp hx _
      (he.continuous.continuousAt.preimage_mem_nhds hu)

theorem below_lifted (μ : Measure (Point d)) (r : ℝ) :
    Below (groupDiff d) (lifted μ) r ↔ Below par μ r := by
  simp only [Below, support_lifted, exists_mem_image, subgroup_diff, gauge_subgroup]

theorem ADR.lifted (hμ : ADR par s C μ) : ADR (groupDiff d) s C (Parabolic.lifted μ) := by
  have he := (subgroup_isometry d).isClosedEmbedding
  have := hμ.regular
  have : IsFiniteMeasureOnCompacts (Parabolic.lifted μ) := by
    constructor
    intro K hK
    rw [Parabolic.lifted,he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top
  refine ⟨by infer_instance,(below_lifted μ 0).mpr hμ.diameter,hμ.positive,?_⟩
  intro q hq r hr hD
  rw [support_lifted] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  rw [Parabolic.lifted,he.measurableEmbedding.map_apply,subgroup_ball]
  exact hμ.bounds p hp r hr ((below_lifted μ r).mp hD)

theorem subgroup_lintegral (p : Point d) (r : ℝ) (f : Point (d+d) → ℝ≥0∞) :
    (∫⁻ q in ball (groupDiff d) (subgroup d p) r, f q ∂lifted μ) =
      ∫⁻ q in ball par p r, f (subgroup d q) ∂μ := by
  have he := (subgroup_isometry d).isClosedEmbedding.measurableEmbedding
  have hball : MeasurableSet (ball (groupDiff d) (subgroup d p) r) :=
    measurableSet_gauge_mem (measurable_uncurry_groupDiff d) measurableSet_Iio _
  rw [lifted,Measure.restrict_map he.measurable hball, subgroup_ball,he.lintegral_map]

theorem betaSq_lifted_le (μ : Measure (Point d)) (s : ℝ) (k : ℕ) (p : Point d) (r : ℝ) :
    betaSq (groupDiff d) (lifted μ) s k (subgroup d p) r ≤ betaSq par μ s k p r := by
  let L := firstBlock d
  unfold betaSq
  refine le_iInf fun a => le_iInf fun V => le_iInf fun hv => ?_
  have hdim : Module.finrank ℝ (V.map L.toLinearMap) = k :=
    (Submodule.equivMapOfInjective L.toLinearMap L.injective V).finrank_eq.symm.trans hv
  refine iInf_le_of_le (L a) (iInf_le_of_le (V.map L.toLinearMap) (iInf_le_of_le hdim ?_))
  rw [subgroup_lintegral]
  apply le_of_eq
  congr 1
  apply lintegral_congr
  intro q
  have he : spatialDistance (L a) (V.map L.toLinearMap) (subgroup d q) = spatialDistance a V q := by
    change Metric.infDist (L q.1 - L a) (L '' (V : Set (Space d))) = _
    rw [← map_sub,Metric.infDist_image L.isometry]
    rfl
  rw [he]

theorem Square.lifted (h : Square par μ s k M) :
    Square (groupDiff d) (Parabolic.lifted μ) s k M := by
  intro q hq R hR
  rw [support_lifted] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  rw [subgroup_lintegral]
  refine le_trans (lintegral_mono fun x => lintegral_mono fun r => ?_) (h p hp R hR)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (betaSq_lifted_le μ s k x r) zero_le

end Parabolic
