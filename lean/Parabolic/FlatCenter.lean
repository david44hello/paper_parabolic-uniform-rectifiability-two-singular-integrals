-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatApprox
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C : ℝ} {δ : Diff d}

section SinglePlane

variable {μ : Measure (Point d)} {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d} {c R ε : ℝ}

/-- Translating the plane coordinates leaves every comparison integral unchanged. -/
theorem MetricFlat.translate (hf : MetricFlat δ μ a L c R ε) (u : Space k) :
    MetricFlat δ μ (a - L u) L c R ε := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  intro f hcont hc hs B hB hl
  let F (z : Point k) := f (a + L z.1, z.2)
  have he (z : Point k) : f (a - L u + L z.1, z.2) = F (z - (u, 0)) := by
    simp only [F, Prod.fst_sub, Prod.snd_sub, sub_zero, map_sub]
    rw [show a - L u + L z.1 = a + (L z.1 - L u) by abel]
  simp_rw [he]
  rw [integral_sub_right_eq_self F (u, 0)]
  exact hf f hcont hc hs B hB hl

/-- Use the closest point to zero as the offset of the same affine plane. -/
theorem MetricFlat.recenter (hf : MetricFlat δ μ a L c R ε) :
    ∃ b : Space d, MetricFlat δ μ b L c R ε ∧ ∀ u : Space k, ‖b‖ ≤ ‖a + L u‖ := by
  let V := LinearMap.range L.toLinearMap
  refine ⟨a - V.starProjection a, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := V.starProjection_apply_mem a
    have he : L u = V.starProjection a := hu
    rw [← he]
    exact hf.translate u
  · intro u
    have hu : -L u ∈ V := V.neg_mem (show L u ∈ V from ⟨u, rfl⟩)
    rw [← dist_eq_norm, V.dist_starProjection_eq_infDist, ← sub_neg_eq_add, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hu

/-- A plane missing the spatial r-ball has zero integral against the
origin tent. Its discrepancy would then exceed the allowed error. -/
theorem MetricFlat.exists_norm_lt (hf : MetricFlat δ μ a L c R ε)
    (htent : ∀ (r : ℝ) (p q : Point d),
      |vertexTent 0 r p - vertexTent 0 r q| ≤ gauge (δ p q))
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hd : Below par μ r) (hR : r < R) (he : ε < (r / 2) ^ (s + 1) / C) :
    ∃ u : Space k, ‖a + L u‖ < r := by
  by_contra! hfar
  let f := vertexTent (0 : Point d) r
  have hK := isCompact_closedBall_par (0 : Point d) r
  have hsub : tsupport f ⊆ closedBall par 0 r := by
    refine closure_minimal ?_ hK.isClosed
    intro p hp
    change gauge (par 0 p) ≤ r
    exact le_of_not_gt fun h => hp (max_eq_right (sub_nonpos.mpr h.le))
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hsub
  have hs : tsupport f ⊆ ball par 0 R :=
    fun p hp => (show gauge (par 0 p) ≤ r from hsub hp).trans_lt hR
  have htest := hf f (continuous_vertexTent _ _) hc hs 1 zero_le_one
    (fun p q => by rw [one_mul]; exact htent r p q)
  have hzero (z : Point k) : f (a + L z.1, z.2) = 0 := by
    have h := (hfar z.1).trans (spatial_le_gauge (a + L z.1, z.2))
    rw [show f = vertexTent (0 : Point d) r from rfl, vertexTent, par, zero_sub, gauge_neg]
    exact max_eq_right (sub_nonpos.mpr h)
  simp_rw [hzero, integral_zero, mul_zero, sub_zero, one_mul] at htest
  exact he.not_ge ((integral_vertexTent_lower hμ hz hr hd).trans ((le_abs_self _).trans htest))

theorem FlatApprox.translate (hf : FlatApprox μ a L c R ε) (u : Space k) :
    FlatApprox μ (a - L u) L c R ε :=
  MetricFlat.translate (δ := par) hf u

theorem FlatApprox.recenter (hf : FlatApprox μ a L c R ε) :
    ∃ b : Space d, FlatApprox μ b L c R ε ∧ ∀ u : Space k, ‖b‖ ≤ ‖a + L u‖ :=
  MetricFlat.recenter (δ := par) hf

theorem FlatApprox.exists_norm_lt (hf : FlatApprox μ a L c R ε)
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hd : Below par μ r) (hR : r < R) (he : ε < (r / 2) ^ (s + 1) / C) :
    ∃ u : Space k, ‖a + L u‖ < r :=
  MetricFlat.exists_norm_lt (δ := par) hf (vertexTent_lipschitz 0) hμ hz hr hd hR he

end SinglePlane

/-- The comparison planes have offsets tending to zero, with the same
isometries, coefficients, test radii and errors at every index. -/
theorem metric_flat_center {μ : ℕ → Measure (Point d)} {a : ℕ → Space d}
    {L : ℕ → (Space k →ₗᵢ[ℝ] Space d)} {c R ε : ℕ → ℝ}
    (htent : ∀ (r : ℝ) (p q : Point d),
      |vertexTent 0 r p - vertexTent 0 r q| ≤ gauge (δ p q))
    (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j)) (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, Below par (μ j) r)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ j, MetricFlat δ (μ j) (a j) (L j) (c j) (R j) (ε j)) :
    ∃ b : ℕ → Space d, Tendsto b atTop (𝓝 0) ∧
      ∀ j, MetricFlat δ (μ j) (b j) (L j) (c j) (R j) (ε j) := by
  choose b hb hmin using fun j => (hf j).recenter
  refine ⟨b, Metric.tendsto_nhds.mpr ?_, hb⟩
  intro r hr
  have hpos : 0 < (r / 2) ^ (s + 1) / C := by positivity
  filter_upwards [hd r hr, hR.eventually (eventually_gt_atTop r),
    hε.eventually_lt_const hpos] with j hj hjR hjε
  obtain ⟨u, hu⟩ := (hf j).exists_norm_lt htent (hμ j) (hz j) hr hj hjR hjε
  rw [dist_zero_right]
  exact (hmin j u).trans_lt hu

theorem flat_center {μ : ℕ → Measure (Point d)} {a : ℕ → Space d}
    {L : ℕ → (Space k →ₗᵢ[ℝ] Space d)} {c R ε : ℕ → ℝ}
    (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j)) (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, Below par (μ j) r)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ j, FlatApprox (μ j) (a j) (L j) (c j) (R j) (ε j)) :
    ∃ b : ℕ → Space d, Tendsto b atTop (𝓝 0) ∧
      ∀ j, FlatApprox (μ j) (b j) (L j) (c j) (R j) (ε j) :=
  metric_flat_center (δ := par) (vertexTent_lipschitz 0) hC hμ hz hd hR hε hf

end Parabolic
