-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {x : ℕ → Point d} {p : Point d} {r : ℝ} {U V K : Set (Point d)} {f : Point d → ℝ}

theorem Homogeneous.integral_normalizeMeasure (hδ : Homogeneous δ) (hr : 0 < r)
    (s : ℝ) (ρ : Measure (Point d)) (p : Point d) (hf : Continuous f) :
    (∫ y, f y ∂normalizeMeasure δ s ρ p r) =
      r ^ (-s) * ∫ y, f (normalizeMap δ p r y) ∂ρ := by
  rw [normalizeMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    integral_map (hδ.continuous_normalizeMap p r).measurable.aemeasurable
      hf.aestronglyMeasurable]

/-- The pullbacks at all centers in a compact set have a common compact
support bound, obtained by applying the inverse charts. -/
theorem Homogeneous.compact_normalize_pullbacks (hδ : Homogeneous δ)
    (hi : InvertibleTranslations δ) (hr : 0 < r) (hK : IsCompact K) (hc : HasCompactSupport f) :
    ∃ L : Set (Point d), IsCompact L ∧
      ∀ z ∈ K, tsupport (f ∘ normalizeMap δ z r) ⊆ L := by
  let F := fun w : Point d × Point d => denormalizeMap δ w.1 r w.2
  have hscale : Continuous (scale r : Point d → Point d) := by unfold scale; fun_prop
  have hF : Continuous F :=
    hδ.continuous.comp ((hscale.comp continuous_snd).prodMk continuous_fst.neg)
  have hcf : IsCompact (tsupport f) := hc
  refine ⟨F '' (K ×ˢ tsupport f), (hK.prod hcf).image hF, ?_⟩
  intro z hz y hy
  have hfy : normalizeMap δ z r y ∈ tsupport f :=
    tsupport_comp_subset_preimage f (hδ.continuous_normalizeMap z r) hy
  exact ⟨(z, normalizeMap δ z r y), ⟨hz, hfy⟩, hi.denormalize_normalize hr z y⟩

/-- Joint continuity gives uniform convergence on each compact set when
only the center moves. -/
theorem Homogeneous.uniform_normalize_pullbacks (hδ : Homogeneous δ)
    (hx : Tendsto x atTop (𝓝 p)) (r : ℝ) (hf : Continuous f) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ K, |f (normalizeMap δ (x j) r y) - f (normalizeMap δ p r y)| < ε := by
  let F := fun w : Point d × Point d => f (normalizeMap δ w.1 r w.2)
  have hscale : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
  have hF : Continuous F :=
    hf.comp (hscale.comp (hδ.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hu := (hx.isCompact_insert_range.prod hK).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx η hη] with j hj
  intro y hy
  have hdist : dist (x j, y) (p, y) < η := by simpa using hj
  have h := hmod (x j, y) ⟨Or.inr (mem_range_self j), hy⟩ (p, y) ⟨Or.inl rfl, hy⟩ hdist
  rwa [Real.dist_eq] at h

/-- Weak convergence for the test pulled back at the limiting center. -/
theorem Inputs.WeakOn.tendsto_normalize_test (hw : Inputs.WeakOn μ ν U)
    (hδ : Homogeneous δ) (hi : InvertibleTranslations δ) (hr : 0 < r)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : normalizeMap δ p r ⁻¹' tsupport f ⊆ U) :
    Tendsto (fun j => ∫ y, f (normalizeMap δ p r y) ∂μ j) atTop
      (𝓝 (∫ y, f (normalizeMap δ p r y) ∂ν)) := by
  have hcont := hδ.continuous_normalizeMap p r
  exact hw (f ∘ normalizeMap δ p r) (hf.comp hcont)
    (hc.comp_homeomorph (hδ.normalizeHomeomorph hi p hr))
    ((tsupport_comp_subset_preimage f hcont).trans hs)

/-- The moving and fixed charts differ by a uniformly small error on one
compact set. Only the integral in the fixed chart uses weak convergence. -/
theorem Inputs.WeakOn.tendsto_moving_test (hw : Inputs.WeakOn μ ν U)
    (hδ : Homogeneous δ) (hi : InvertibleTranslations δ) (hr : 0 < r)
    (hx : Tendsto x atTop (𝓝 p)) (hμ : ∀ j, (μ j).Regular)
    (hmass : ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : normalizeMap δ p r ⁻¹' tsupport f ⊆ U) :
    Tendsto (fun j => ∫ y, f (normalizeMap δ (x j) r y) ∂μ j) atTop
      (𝓝 (∫ y, f (normalizeMap δ p r y) ∂ν)) := by
  have ht := hw.tendsto_normalize_test hδ hi hr hf hc hs
  obtain ⟨L, hL, hsub⟩ :=
    hδ.compact_normalize_pullbacks hi hr hx.isCompact_insert_range hc
  obtain ⟨A, hA⟩ := hmass L hL
  have hint (j : ℕ) (z : Point d) : Integrable (fun y => f (normalizeMap δ z r y)) (μ j) := by
    have := hμ j
    exact (hf.comp (hδ.continuous_normalizeMap z r)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (hδ.normalizeHomeomorph hi z hr))
  have hzero (z) (hz : z ∈ insert p (range x)) (y) (hy : y ∉ L) :
      f (normalizeMap δ z r y) = 0 := by
    by_contra hne
    exact hy (hsub z hz (subset_tsupport (f ∘ normalizeMap δ z r) hne))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / 2 / (|A| + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hδ.uniform_normalize_pullbacks hx r hf hL hη,
    Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with j hj hfixed
  have hm : (μ j).real L ≤ |A| + 1 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((hA j).trans (ENNReal.ofReal_le_ofReal ((le_abs_self A).trans
      (le_add_of_nonneg_right zero_le_one))))
  have hz : ∀ y ∉ L, f (normalizeMap δ (x j) r y) - f (normalizeMap δ p r y) = 0 := by
    intro y hy
    rw [hzero _ (Or.inr (mem_range_self j)) y hy, hzero _ (Or.inl rfl) y hy, sub_zero]
  have herr : dist (∫ y, f (normalizeMap δ (x j) r y) ∂μ j)
      (∫ y, f (normalizeMap δ p r y) ∂μ j) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hint j (x j)) (hint j p),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ η * (μ j).real L := norm_setIntegral_le_of_norm_le_const
        ((hA j).trans_lt ENNReal.ofReal_lt_top) (fun y hy => by
          rw [Real.norm_eq_abs]
          exact (hj y hy).le)
      _ ≤ η * (|A| + 1) := mul_le_mul_of_nonneg_left hm hη.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt herr hfixed).trans_eq
    (add_halves ε))

/-- Fixed-center normalization transports weak convergence on any test region
whose preimage lies in the original region. No mass bound is needed here. -/
theorem Inputs.WeakOn.normalize_fixed (hw : Inputs.WeakOn μ ν U)
    (s : ℝ) (p : Point d) (hr : 0 < r) (hsub : normalizeMap par p r ⁻¹' V ⊆ U) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) p r)
      (normalizeMeasure par s ν p r) V := by
  intro f hf hc hs
  have ht := hw.tendsto_normalize_test par_homogeneous par_invertibleTranslations hr hf hc
    ((preimage_mono hs).trans hsub)
  simp only [par_homogeneous.integral_normalizeMeasure hr _ _ _ hf]
  exact ht.const_mul _

/-- The domain condition concerns only the limiting chart. The moving charts
may send parts of the test support outside the original test region. -/
theorem Inputs.WeakOn.normalize_moving (hw : Inputs.WeakOn μ ν U)
    (s : ℝ) (hr : 0 < r) (hx : Tendsto x atTop (𝓝 p)) (hμ : ∀ j, (μ j).Regular)
    (hmass : ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A)
    (hsub : normalizeMap par p r ⁻¹' V ⊆ U) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) (x j) r)
      (normalizeMeasure par s ν p r) V := by
  intro f hf hc hs
  have ht := hw.tendsto_moving_test par_homogeneous par_invertibleTranslations hr hx hμ hmass hf hc
    ((preimage_mono hs).trans hsub)
  simp only [par_homogeneous.integral_normalizeMeasure hr _ _ _ hf]
  exact ht.const_mul _

theorem Inputs.WeakOn.normalize_moving_global (hw : Inputs.WeakOn μ ν univ)
    (s : ℝ) (hr : 0 < r) (hx : Tendsto x atTop (𝓝 p)) (hμ : ∀ j, (μ j).Regular)
    (hmass : ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) (x j) r)
      (normalizeMeasure par s ν p r) univ :=
  hw.normalize_moving s hr hx hμ hmass (subset_univ _)

theorem Inputs.WeakOn.normalize_fixed_global (hw : Inputs.WeakOn μ ν univ)
    (s : ℝ) (p : Point d) (hr : 0 < r) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) p r)
      (normalizeMeasure par s ν p r) univ :=
  hw.normalize_fixed s p hr (subset_univ _)

private theorem moving_test_preimage (hr : 0 < r)
    (hsub : closedBall par p (6 * r) ⊆ ball par 0 3) :
    normalizeMap par p r ⁻¹' ball par 0 5 ⊆ ball par 0 3 := by
  have he := par_homogeneous.preimage_ball_normalizeMap hr p p 5
  rw [par_homogeneous.normalizeMap_center] at he
  rw [he]
  intro q hq
  apply hsub
  exact (show gauge (par p q) < r * 5 from hq).le.trans (by linarith)

theorem Inputs.WeakOn.normalize_moving_local (hw : Inputs.WeakOn μ ν (ball par 0 3))
    (s : ℝ) (hr : 0 < r) (hx : Tendsto x atTop (𝓝 p)) (hμ : ∀ j, (μ j).Regular)
    (hmass : ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A)
    (hsub : closedBall par p (6 * r) ⊆ ball par 0 3) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) (x j) r)
      (normalizeMeasure par s ν p r) (ball par 0 5) :=
  hw.normalize_moving s hr hx hμ hmass (moving_test_preimage hr hsub)

theorem Inputs.WeakOn.normalize_fixed_local (hw : Inputs.WeakOn μ ν (ball par 0 3))
    (s : ℝ) (hr : 0 < r) (hsub : closedBall par p (6 * r) ⊆ ball par 0 3) :
    Inputs.WeakOn (fun j => normalizeMeasure par s (μ j) p r)
      (normalizeMeasure par s ν p r) (ball par 0 5) :=
  hw.normalize_fixed s p hr (moving_test_preimage hr hsub)

end Parabolic
