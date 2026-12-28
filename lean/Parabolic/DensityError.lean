-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DensityBalls
public import Parabolic.Triangle

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {K : Set (Point d)}
  {s C A c r ε : ℝ} {g f : Point d → ℝ} {p : Point d}

namespace DensityError

theorem test_continuous (hl : ∀ x y, |f x - f y| ≤ gauge (par x y)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hd : Continuous (fun y => gauge (par y x)) :=
    continuous_gauge.comp (continuous_id.sub continuous_const)
  have hx : gauge (par x x) < ε := by simpa [par,gauge] using hε
  filter_upwards [(hd.tendsto x).eventually_lt_const hx] with y hy
  rw [Real.dist_eq]
  exact (hl y x).trans_lt hy

theorem ball_meas : MeasurableSet (ball (par : Diff d) 0 6) :=
  measurableSet_Iio.preimage (measurable_gauge.comp
    (continuous_uncurry_par.measurable.comp measurable_prodMk_left))

theorem test_bound (hf : tsupport f ⊆ ball par 0 6)
    (hl : ∀ x y, |f x - f y| ≤ gauge (par x y)) (x : Point d) : |f x| ≤ 20 := by
  let z : Point d := (0,16)
  have hz : gauge (par 0 z) = 8 := by
    apply (pow_left_inj₀ (show 0 ≤ gauge (par 0 z) from Real.sqrt_nonneg _)
      (by norm_num : (0:ℝ) ≤ 8) (by decide : 4 ≠ 0)).mp
    rw [gauge_fourth]
    norm_num [z,par]
  have hfz : f z = 0 := by
    by_contra hn
    have h : gauge (par 0 z) < 6 := hf (subset_tsupport f hn)
    linarith
  by_cases hx : f x = 0
  · simp [hx]
  have hx' : gauge (par 0 x) < 6 := hf (subset_tsupport f hx)
  have hsym : gauge (par x 0) = gauge (par 0 x) := by simp [par,gauge_neg]
  have h := hl x z
  rw [hfz,sub_zero] at h
  linarith [par_triangle x 0 z]

/-- Transport the density through normalization, including the reciprocal
of its value at the center. This identity needs no global integrability. -/
theorem normalized_integral (μ : Measure (Point d)) (s : ℝ)
    (hr : 0 < r) (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (p : Point d)
    (hf : Continuous f) :
    (∫ z, f z ∂(ENNReal.ofReal ((g p)⁻¹) • normalizeMeasure par s
      (μ.withDensity fun x => ENNReal.ofReal (g x)) p r)) =
    ∫ z, ((g p)⁻¹ * g (denormalizeMap par p r z)) * f z ∂normalizeMeasure par s μ p r := by
  have hm := (par_homogeneous.continuous_normalizeMap p r).measurable
  have hD := (par_homogeneous.continuous_denormalizeMap p r).measurable
  have hF : Measurable (fun z => ((g p)⁻¹ * g (denormalizeMap par p r z)) * f z) :=
    (measurable_const.mul (hg.comp hD)).mul hf.measurable
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (hn p))]
  unfold normalizeMeasure
  rw [integral_smul_measure, integral_smul_measure,
    integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _),
    par_invertibleTranslations.denormalize_normalize hr]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp; ring

theorem error_bound {u v t D : ℝ} (hc : 0 < c) (hu : c ≤ u)
    (ht : |t| ≤ 20) (hd : |u-v| ≤ D) :
    |t - (u⁻¹ * v)*t| ≤ 20 * D / c := by
  have hp := hc.trans_le hu
  have he : t - (u⁻¹ * v)*t = t * (u-v) / u := by field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hp]
  exact div_le_div₀ (mul_nonneg (by norm_num) ((abs_nonneg _).trans hd))
    (mul_le_mul ht hd (abs_nonneg _) (by norm_num)) hc hu

/-- A test sees at most the small oscillation on K and the full range
of the density times the missing mass off K. -/
theorem integral_error {u : ℝ} (hc : 0 < c) (hu : u ∈ Icc c A)
    (hK : MeasurableSet K) (hg : Measurable g) (hb : ∀ z, g z ∈ Icc (0:ℝ) A)
    (ho : ∀ z ∈ ball par 0 6 ∩ K, |u - g z| ≤ ε)
    (hm : μ (ball par 0 6) < ⊤)
    (hf : tsupport f ⊆ ball par 0 6) (hl : ∀ x y, |f x - f y| ≤ gauge (par x y)) :
    ENNReal.ofReal |(∫ z, f z ∂μ) - ∫ z, (u⁻¹ * g z)*f z ∂μ| ≤
      ENNReal.ofReal (20*ε/c) * μ (ball par 0 6) +
      ENNReal.ofReal (20*A/c) * μ (ball par 0 6 \ K) := by
  let D := ball (par : Diff d) 0 6
  have hD : MeasurableSet D := ball_meas
  have hpos := hc.trans_le hu.1
  have hfi : Integrable f μ := by
    refine (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport f).trans hf)).mp ?_
    exact IntegrableOn.of_bound hm (test_continuous hl).aestronglyMeasurable 20
      (Eventually.of_forall fun z => test_bound hf hl z)
  have hgi : Integrable (fun z => (u⁻¹ * g z)*f z) μ := by
    refine hfi.bdd_mul (c := u⁻¹ * A) (measurable_const.mul hg).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hb z).1)]
    exact mul_le_mul_of_nonneg_left (hb z).2 (by positivity)
  rw [← integral_sub hfi hgi, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator_const hD, ← lintegral_indicator_const (hD.diff hK),
    ← lintegral_add_left (measurable_const.indicator hD)]
  refine lintegral_mono fun z => ?_
  simp only [Real.eNorm_eq_ofReal_abs]
  by_cases hz : z ∈ D
  · by_cases hk : z ∈ K
    · rw [indicator_of_mem hz]
      exact le_add_right (ENNReal.ofReal_le_ofReal (error_bound hc hu.1
        (test_bound hf hl z) (ho z ⟨hz,hk⟩)))
    · have he : |u - g z| ≤ A := by
        rw [abs_le]
        constructor <;> linarith [(hb z).1,(hb z).2,hu.2]
      rw [indicator_of_mem (show z ∈ D \ K from ⟨hz,hk⟩)]
      exact le_add_left (ENNReal.ofReal_le_ofReal (error_bound hc hu.1 (test_bound hf hl z) he))
  · have he : f z = 0 := by
      by_contra hn
      exact hz (hf (subset_tsupport f hn))
    simp [he]

end DensityError

open DensityError

/-- Quantitative comparison at a single center. The estimate on the
oscillation is needed only inside the original ball of radius 6r. -/
theorem density_discrepancy_le (s : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hK : IsCompact K) (hg : Measurable g) (hb : ∀ z, g z ∈ Icc (0:ℝ) A)
    (hp : c ≤ g p)
    (ho : ∀ z ∈ ball par p (r*6) ∩ K, |g p - g z| ≤ ε)
    (hm : normalizeMeasure par s μ p r (ball par 0 6) < ⊤) :
    discrepancy par (normalizeMeasure par s μ p r)
      (ENNReal.ofReal ((g p)⁻¹) • normalizeMeasure par s
        (μ.withDensity fun z => ENNReal.ofReal (g z)) p r) (ball par 0 6) ≤
      ENNReal.ofReal (20*ε/c) * normalizeMeasure par s μ p r (ball par 0 6) +
      ENNReal.ofReal (20*A/c) * normalizeMeasure par s μ p r
        (ball par 0 6 \ normalizeMap par p r '' K) := by
  unfold discrepancy
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hl => ?_
  rw [normalized_integral μ s hr hg (fun z => (hb z).1) p (test_continuous hl)]
  have hD := par_homogeneous.continuous_denormalizeMap p r
  have hF := par_homogeneous.continuous_normalizeMap p r
  refine integral_error hc ⟨hp,(hb p).2⟩ (hK.image hF).measurableSet
    (hg.comp hD.measurable) (fun z => hb _) ?_ hm hf hl
  rintro _ ⟨hx,z,hz,rfl⟩
  rw [par_invertibleTranslations.denormalize_normalize hr]
  apply ho z
  have he := par_homogeneous.preimage_ball_normalizeMap hr p p 6
  rw [par_homogeneous.normalizeMap_center] at he
  exact ⟨by rw [← he]; exact hx,hz⟩
/-- Compactness gives a single oscillation scale for every possible center. -/
theorem density_oscillation (hK : IsCompact K) (hg : ContinuousOn g K)
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ t : ℝ, 0 < t → t < δ →
      ∀ z ∈ ball par p t ∩ K, |g p - g z| ≤ ε := by
  obtain ⟨δ,hδ,hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  rintro p hp t ht hl z ⟨hz,hzK⟩
  have hdist : dist p z ≤ t := by
    have h1 := hl.le.trans (min_le_right _ _)
    have h : gauge (p-z) ≤ t := (show gauge (p-z) < t from hz).le
    rw [dist_eq_norm, Prod.norm_def, max_le_iff]
    refine ⟨(spatial_le_gauge _).trans h,?_⟩
    have h4 := pow_le_pow_left₀ (show 0 ≤ gauge (p-z) from Real.sqrt_nonneg _) h 4
    rw [gauge_fourth] at h4
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ ht.le
    rw [sq_abs]
    have hpow : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.le h1 (by norm_num)
    nlinarith only [h4,hpow,show 0 ≤ ‖(p-z).1‖^4 by positivity,sq_nonneg (p-z).2]
  rw [← Real.dist_eq]
  exact (hclose _ hp _ hzK (hdist.trans_lt (hl.trans_le (min_le_left _ _)))).le

variable {x : ℕ → Point d} {t : ℕ → ℝ}

/-- The fixed normalized ball eventually lies below the support diameter. -/
theorem ADR.eventually_normalized_six (hμ : ADR par s C μ)
    (hx : ∀ j, x j ∈ μ.support) (ht : ∀ j, 0 < t j) (hlim : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ j in atTop, normalizeMeasure par s μ (x j) (t j) (ball par 0 6) ≤
      ENNReal.ofReal (C * (6:ℝ)^s) := by
  obtain ⟨a,ha,b,hb,hpos⟩ := hμ.diameter
  have h6 : Tendsto (fun j => t j * 6) atTop (𝓝 0) := by simpa using hlim.mul_const 6
  filter_upwards [h6.eventually_lt_const hpos] with j hj
  have hD := (par_homogeneous.below_normalizeMeasure_iff (ht j) s μ (x j) 6).mpr
    ⟨a,ha,b,hb,hj⟩
  exact ((hμ.normalize par_homogeneous (x j) (ht j)).bounds 0
    (par_homogeneous.zero_mem_support_normalizeMeasure (ht j) s (hx j)) 6 (by norm_num) hD).2

/-- Only the missing mass in the ball of radius six enters this limit. -/
theorem ADR.tendsto_density_discrepancy_six (hμ : ADR par s C μ)
    (hK : IsCompact K) (hsub : K ⊆ μ.support)
    (hg : Measurable g) (hcont : ContinuousOn g K)
    (hb : ∀ z, g z ∈ Icc (0:ℝ) A) (hc : 0 < c) (hl : ∀ z ∈ K, c ≤ g z)
    (hx : ∀ j, x j ∈ K) (ht : ∀ j, 0 < t j) (hlim : Tendsto t atTop (𝓝 0))
    (hmiss : Tendsto (fun j => normalizeMeasure par s μ (x j) (t j)
      (ball par 0 6 \ normalizeMap par (x j) (t j) '' K)) atTop (𝓝 0)) :
    Tendsto (fun j => discrepancy par (normalizeMeasure par s μ (x j) (t j))
      (ENNReal.ofReal ((g (x j))⁻¹) • normalizeMeasure par s
        (μ.withDensity fun z => ENNReal.ofReal (g z)) (x j) (t j)) (ball par 0 6))
      atTop (𝓝 0) := by
  let M := ENNReal.ofReal (C * (6:ℝ)^s)
  let u := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => ENNReal.ofReal (20*u n/c)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal ((hu.const_mul 20).div_const c))
  have hs := ENNReal.Tendsto.const_mul (a := M) hv (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hs
  have hbad := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (20*A/c)) hmiss
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hbad
  have hm := hμ.eventually_normalized_six (fun j => hsub (hx j)) ht hlim
  have h6 : Tendsto (fun j => t j * 6) atTop (𝓝 0) := by simpa using hlim.mul_const 6
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hs.eventually_lt_const hε).exists
  have hv' := (tendsto_const_nhds (x := M * ENNReal.ofReal (20*u n/c))).add hbad
  rw [add_zero] at hv'
  obtain ⟨δ,hδ,hclose⟩ := density_oscillation hK hcont (show 0 < u n by unfold u; positivity)
  filter_upwards [hm,h6.eventually_lt_const hδ,hv'.eventually_lt_const hn] with j hj hδj he
  refine (density_discrepancy_le s (ht j) hc hK hg hb (hl _ (hx j))
    (hclose _ (hx j) _ (mul_pos (ht j) (by norm_num)) hδj)
    (hj.trans_lt ENNReal.ofReal_lt_top)).trans ?_
  refine le_trans (add_le_add ?_ le_rfl) he.le
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left hj zero_le

/-- Density approximation at moving good centers. The positive lower
bound is needed only on K. The density may be discontinuous off K. -/
theorem ADR.tendsto_density_discrepancy (hμ : ADR par s C μ)
    (hK : IsCompact K) (hsub : K ⊆ μ.support)
    (hg : Measurable g) (hcont : ContinuousOn g K)
    (h0 : ∀ z, 0 ≤ g z) (hA : ∀ z, g z ≤ A) (hc : 0 < c) (hl : ∀ z ∈ K, c ≤ g z)
    (hx : ∀ j, x j ∈ K) (ht : ∀ j, 0 < t j) (hlim : Tendsto t atTop (𝓝 0))
    (hmiss : ∀ R : ℝ, 0 < R → Tendsto (fun j => normalizeMeasure par s μ (x j) (t j)
      (ball par 0 R \ normalizeMap par (x j) (t j) '' K)) atTop (𝓝 0)) :
    Tendsto (fun j => discrepancy par (normalizeMeasure par s μ (x j) (t j))
      (ENNReal.ofReal ((g (x j))⁻¹) • normalizeMeasure par s
        (μ.withDensity fun z => ENNReal.ofReal (g z)) (x j) (t j)) (ball par 0 6))
      atTop (𝓝 0) :=
  hμ.tendsto_density_discrepancy_six hK hsub hg hcont (fun z => ⟨h0 z,hA z⟩)
    hc hl hx ht hlim (hmiss 6 (by norm_num))

/-- Positive mass of the compact set supplies the good sequence as well. -/
theorem ADR.exists_density_discrepancy (hμ : ADR par s C μ) (hs : 0 < s)
    (hK : IsCompact K) (hsub : K ⊆ μ.support) (hpos : 0 < μ K)
    (hg : Measurable g) (hcont : ContinuousOn g K)
    (h0 : ∀ z, 0 ≤ g z) (hA : ∀ z, g z ≤ A) (hc : 0 < c) (hl : ∀ z ∈ K, c ≤ g z) :
    ∃ (x : ℕ → Point d) (t : ℕ → ℝ), (∀ j, x j ∈ K) ∧ (∀ j, 0 < t j) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun j => discrepancy par (normalizeMeasure par s μ (x j) (t j))
        (ENNReal.ofReal ((g (x j))⁻¹) • normalizeMeasure par s
          (μ.withDensity fun z => ENNReal.ofReal (g z)) (x j) (t j)) (ball par 0 6))
        atTop (𝓝 0) := by
  obtain ⟨x,t,hx,ht,hlim,hmiss⟩ := hμ.density_balls hs hK hpos
  exact ⟨x,t,hx,ht,hlim,hμ.tendsto_density_discrepancy hK hsub hg hcont h0 hA hc hl
    hx ht hlim hmiss⟩

end Parabolic
