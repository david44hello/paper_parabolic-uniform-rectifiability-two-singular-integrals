-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatApprox
public import Parabolic.TentUniform

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {δ : Diff d} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {a : ℕ → Space d} {L : ℕ → (Space k →ₗᵢ[ℝ] Space d)} {c R ε : ℕ → ℝ}

private theorem density_tent_compact (d : ℕ) :
    HasCompactSupport (vertexTent (0 : Point d) 1) := by
  apply vertexTent_compact_two _ le_rfl
  change gauge (par 0 (0 : Point d)) ≤ 1
  simp [par, gauge]

/-- A fixed unit tent has strictly positive integral at any support origin. -/
theorem density_tent_integral_pos [IsLocallyFiniteMeasure ν] (hz : 0 ∈ ν.support) :
    0 < ∫ p, vertexTent 0 1 p ∂ν := by
  have hc := continuous_vertexTent (0 : Point d) 1
  have hi : Integrable (vertexTent 0 1) ν :=
    hc.integrable_of_hasCompactSupport (density_tent_compact d)
  have hn : vertexTent (0 : Point d) 1 0 ≠ 0 := by simp [vertexTent, par, gauge]
  have hnn : 0 ≤ vertexTent (0 : Point d) 1 := fun _ => le_max_right _ _
  rw [integral_pos_iff_support_of_nonneg hnn hi]
  exact (Measure.mem_support_iff_forall _).mp hz _
    ((hc.tendsto 0).eventually (eventually_ne_nhds hn))

theorem density_tent_plane_pos (U : Space k →ₗᵢ[ℝ] Space d) :
    0 < ∫ z : Point k, vertexTent 0 1 (linearChart U z) := by
  have he (z : Point k) : vertexTent 0 1 (linearChart U z) = vertexTent 0 1 z := by
    have hg := (par_linearChart U).distance 0 z
    rw [show linearChart U 0 = 0 by simp [linearChart]] at hg
    rw [vertexTent, vertexTent, hg]
  simp_rw [he]
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  apply density_tent_integral_pos
  rw [Measure.support_eq_univ]
  exact mem_univ _

/-- Each fixed compact test eventually fits in every comparison ball.
Its weighted plane integral therefore converges before we identify c. -/
theorem metric_flat_pairing_limit (hw : Inputs.WeakOn μ ν univ)
    (hflat : ∀ j, MetricFlat δ (μ j) (a j) (L j) (c j) (R j) (ε j))
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (f : Point d → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (B : ℝ) (hB : 0 ≤ B) (hlip : ∀ p q, |f p - f q| ≤ B * gauge (δ p q)) :
    Tendsto (fun j => c j * ∫ z : Point k, f (a j + L j z.1, z.2))
      atTop (𝓝 (∫ p, f p ∂ν)) := by
  have hg : Continuous (fun p : Point d => gauge (par 0 p)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨T, hT⟩ := hc.isCompact.bddAbove_image hg.continuousOn
  have hsmall : Tendsto (fun j => (∫ p, f p ∂μ j) -
      c j * ∫ z : Point k, f (a j + L j z.1, z.2)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun j => B * ε j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul B
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hR.eventually (eventually_gt_atTop T)] with j hj
    have hsub : tsupport f ⊆ ball par 0 (R j) := fun p hp =>
      (hT (mem_image_of_mem _ hp)).trans_lt hj
    rw [Real.norm_eq_abs]
    exact hflat j f hf hc hsub B hB hlip
  simpa only [sub_sub_cancel, sub_zero] using (hw f hf hc (subset_univ _)).sub hsmall

/-- A tent at the origin determines the density of the limiting plane.
Only the limiting tent integral has to be nonzero before taking the limit. -/
theorem metric_plane_density_limit
    (htent : ∀ (r : ℝ) (p q : Point d),
      |vertexTent 0 r p - vertexTent 0 r q| ≤ gauge (δ p q))
    (hν : ν.Regular) (hz : 0 ∈ ν.support)
    (hw : Inputs.WeakOn μ ν univ)
    (hflat : ∀ j, MetricFlat δ (μ j) (a j) (L j) (c j) (R j) (ε j))
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (U : Space k →ₗᵢ[ℝ] Space d)
    (hplane : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z : Point k, f (a j + L j z.1, z.2))
        atTop (𝓝 (∫ z : Point k, f (linearChart U z)))) :
    ∃ m : ℝ, 0 < m ∧ Tendsto c atTop (𝓝 m) ∧
      ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (δ p q)) →
        (∫ p, f p ∂ν) = m * ∫ z : Point k, f (linearChart U z) := by
  let η := vertexTent (0 : Point d) 1
  have hη : Continuous η := continuous_vertexTent _ _
  have hc : HasCompactSupport η := density_tent_compact _
  have hlip : ∀ p q, |η p - η q| ≤ 1 * gauge (δ p q) := by
    intro p q
    rw [one_mul]
    exact htent 1 p q
  have hnum : 0 < ∫ p, η p ∂ν := density_tent_integral_pos hz
  have hden : 0 < ∫ z : Point k, η (linearChart U z) := density_tent_plane_pos U
  let m := (∫ p, η p ∂ν) / (∫ z : Point k, η (linearChart U z))
  have hcoeff : Tendsto c atTop (𝓝 m) := by
    have hweighted := metric_flat_pairing_limit hw hflat hR hε η hη hc 1 zero_le_one hlip
    have htest := hplane η hη hc
    refine (hweighted.div htest hden.ne').congr' ?_
    filter_upwards [htest.eventually_const_lt hden] with j hj
    exact mul_div_cancel_right₀ _ hj.ne'
  refine ⟨m, div_pos hnum hden, hcoeff, ?_⟩
  intro f hf hfc B hB hl
  exact tendsto_nhds_unique (metric_flat_pairing_limit hw hflat hR hε f hf hfc B hB hl)
    (hcoeff.mul (hplane f hf hfc))

theorem flatApprox_pairing_limit (hw : Inputs.WeakOn μ ν univ)
    (hflat : ∀ j, FlatApprox (μ j) (a j) (L j) (c j) (R j) (ε j))
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (f : Point d → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (B : ℝ) (hB : 0 ≤ B) (hlip : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) :
    Tendsto (fun j => c j * ∫ z : Point k, f (a j + L j z.1, z.2))
      atTop (𝓝 (∫ p, f p ∂ν)) :=
  metric_flat_pairing_limit (δ := par) hw hflat hR hε f hf hc B hB hlip

theorem plane_density_limit (hν : ν.Regular) (hz : 0 ∈ ν.support)
    (hw : Inputs.WeakOn μ ν univ)
    (hflat : ∀ j, FlatApprox (μ j) (a j) (L j) (c j) (R j) (ε j))
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (U : Space k →ₗᵢ[ℝ] Space d)
    (hplane : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z : Point k, f (a j + L j z.1, z.2))
        atTop (𝓝 (∫ z : Point k, f (linearChart U z)))) :
    ∃ m : ℝ, 0 < m ∧ Tendsto c atTop (𝓝 m) ∧
      ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (par p q)) →
        (∫ p, f p ∂ν) = m * ∫ z : Point k, f (linearChart U z) :=
  metric_plane_density_limit (δ := par) (vertexTent_lipschitz 0)
    hν hz hw hflat hR hε U hplane

end Parabolic
