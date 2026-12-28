-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {K U : Set (Point d)}
  {s C A t r R ε : ℝ}

/-- All sufficiently small parabolic balls about a compact set lie in
any prescribed open neighborhood of that set. -/
theorem compact_par_ball_neighborhood (hK : IsCompact K) (ho : IsOpen U) (hsub : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ball par p δ ⊆ U := by
  obtain ⟨a, ha, hau⟩ := hK.exists_cthickening_subset_open ho hsub
  let δ := min a 1
  have hδ : 0 < δ := lt_min ha zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq
  apply hau
  apply Metric.closedBall_subset_cthickening hp
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, Prod.norm_def, max_le_iff]
  have hg : gauge (p - q) ≤ δ := (show gauge (p - q) < δ from hq).le
  have hδa : δ ≤ a := min_le_left _ _
  refine ⟨((spatial_le_gauge _).trans hg).trans hδa, le_trans ?_ hδa⟩
  have h4 := pow_le_pow_left₀ (show 0 ≤ gauge (p - q) from Real.sqrt_nonneg _) hg 4
  rw [gauge_fourth] at h4
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ hδ.le
  rw [sq_abs]
  have hpow : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  nlinarith only [h4, hpow, show 0 ≤ ‖(p - q).1‖ ^ 4 by positivity, sq_nonneg (p - q).2]

private def densityPairs (K : Set (Point d)) (t : ℝ) : Set (Point d × Point d) :=
  {z | gauge (par z.1 z.2) < t ∧ z.2 ∉ K}

private theorem measurableSet_densityPairs (hK : MeasurableSet K) (t : ℝ) :
    MeasurableSet (densityPairs K t) :=
  (measurableSet_lt (measurable_gauge.comp continuous_uncurry_par.measurable)
    measurable_const).inter (measurable_snd hK.compl)

theorem measurable_density_ball [SFinite μ] (hK : MeasurableSet K) (t : ℝ) :
    Measurable (fun p => μ (ball par p t \ K)) :=
  measurable_measure_prodMk_left (measurableSet_densityPairs hK t)

/-- Count pairs (p,q) with p in K and q outside K in the t-ball about p.
After reversing the integration, q lies in U outside K and the p-section is
contained in the t-ball about q. -/
theorem density_ball_integral_le [SFinite μ] (hK : MeasurableSet K) (ho : MeasurableSet U)
    (hsub : ∀ p ∈ K, ball par p t ⊆ U)
    (hg : ∀ q ∈ μ.support, μ (ball par q t) ≤ ENNReal.ofReal (A * t ^ s)) :
    (∫⁻ p in K, μ (ball par p t \ K) ∂μ) ≤ ENNReal.ofReal (A * t ^ s) * μ (U \ K) := by
  have hE := measurableSet_densityPairs hK t
  calc
    _ = ((μ.restrict K).prod μ) (densityPairs K t) := (Measure.prod_apply hE).symm
    _ = ∫⁻ q, (μ.restrict K) ((fun p => (p, q)) ⁻¹' densityPairs K t) ∂μ :=
      Measure.prod_apply_symm hE
    _ ≤ ∫⁻ q, (U \ K).indicator (fun _ => ENNReal.ofReal (A * t ^ s)) q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
      rw [Measure.restrict_apply' hK]
      by_cases hu : q ∈ U \ K
      · rw [indicator_of_mem hu]
        refine le_trans (measure_mono ?_) (hg q hq)
        rintro p ⟨h, _⟩
        change gauge (q - p) < t
        rw [← neg_sub p q, gauge_neg]
        exact h.1
      · rw [indicator_of_notMem hu]
        apply le_of_eq
        refine measure_mono_null (t := ∅) ?_ (measure_empty (μ := μ))
        rintro p ⟨h, hp⟩
        exact (hu ⟨hsub p hp h.1, h.2⟩).elim
    _ = _ := lintegral_indicator_const (show MeasurableSet (U \ K) from ho.inter hK.compl) _

/-- Select a center with at most the average missing mass. -/
theorem exists_density_ball_center [SFinite μ] (hK : MeasurableSet K)
    (hpos : 0 < μ K) (hfin : μ K ≠ ∞) (ho : MeasurableSet U)
    (hsub : ∀ p ∈ K, ball par p t ⊆ U)
    (hg : ∀ q ∈ μ.support, μ (ball par q t) ≤ ENNReal.ofReal (A * t ^ s)) :
    ∃ p ∈ K, μ K * μ (ball par p t \ K) ≤ ENNReal.ofReal (A * t ^ s) * μ (U \ K) := by
  obtain ⟨p, hp, hle⟩ := exists_le_setLAverage hpos.ne' hfin
    (measurable_density_ball (μ := μ) hK t).aemeasurable
  refine ⟨p, hp, (mul_le_mul_of_nonneg_left hle zero_le).trans ?_⟩
  rw [measure_mul_setLAverage _ hfin]
  exact density_ball_integral_le hK ho hsub hg

/-- Exact transformation of the missing mass under the normalizing chart. -/
theorem normalizeMeasure_ball_sdiff_image (μ : Measure (Point d)) (K : Set (Point d))
    (p : Point d) (hr : 0 < r) (s R : ℝ) :
    normalizeMeasure par s μ p r (ball par 0 R \ normalizeMap par p r '' K) =
      ENNReal.ofReal (r ^ (-s)) * μ (ball par p (r * R) \ K) := by
  have hT : MeasurableEmbedding (normalizeMap par p r) :=
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).toMeasurableEquiv.measurableEmbedding
  have he := par_homogeneous.preimage_ball_normalizeMap hr p p R
  rw [par_homogeneous.normalizeMap_center] at he
  rw [normalizeMeasure, smul_apply, smul_eq_mul, hT.map_apply, preimage_sdiff,
    he, preimage_image_eq _ hT.injective]

/-- The loss from selecting a center after normalization depends on the
test radius R but is independent of the dilating radius r. -/
theorem exists_normalized_density_center [SFinite μ] (hK : MeasurableSet K)
    (hpos : 0 < μ K) (hfin : μ K ≠ ∞) (ho : MeasurableSet U)
    (hr : 0 < r) (hR : 0 < R) (hsub : ∀ p ∈ K, ball par p (r * R) ⊆ U)
    (hg : ∀ q ∈ μ.support, μ (ball par q (r * R)) ≤ ENNReal.ofReal (A * (r * R) ^ s)) :
    ∃ p ∈ K, μ K * normalizeMeasure par s μ p r (ball par 0 R \ normalizeMap par p r '' K)
      ≤ ENNReal.ofReal (A * R ^ s) * μ (U \ K) := by
  obtain ⟨p, hp, hle⟩ := exists_density_ball_center hK hpos hfin ho hsub hg
  refine ⟨p, hp, ?_⟩
  rw [normalizeMeasure_ball_sdiff_image μ K p hr, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hle zero_le).trans_eq ?_
  have heq : r ^ (-s) * (A * (r * R) ^ s) = A * R ^ s := by
    rw [mul_left_comm, Real.mul_rpow hr.le hR.le, ← mul_assoc (r ^ (-s)),
      ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), heq]

/-- On any prescribed test ball the normalized complement can be made
arbitrarily small at an arbitrarily small scale. -/
theorem ADR.exists_density_ball (hμ : ADR par s C μ) (hs : 0 < s)
    (hK : IsCompact K) (hpos : 0 < μ K) (hR : 0 < R) (hε : 0 < ε) :
    ∃ p ∈ K, ∃ r : ℝ, 0 < r ∧ r < ε ∧
      normalizeMeasure par s μ p r (ball par 0 R \ normalizeMap par p r '' K) ≤
        ENNReal.ofReal ε := by
  have := hμ.regular
  have hfin : μ K ≠ ∞ := hK.measure_lt_top.ne
  obtain ⟨A, hA, hg⟩ := par_homogeneous.upper_growth hs.le hμ.positive
  let η := μ K * ENNReal.ofReal ε / ENNReal.ofReal (A * R ^ s)
  have hη : 0 < η := ENNReal.div_pos
    (mul_ne_zero hpos.ne' (ENNReal.ofReal_pos.mpr hε).ne') ENNReal.ofReal_ne_top
  obtain ⟨U, hKU, ho, _, herr⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt hfin hη.ne'
  obtain ⟨δ, hδ, hsub⟩ := compact_par_ball_neighborhood hK ho hKU
  let r := min (ε / 2) (δ / R)
  have hr : 0 < r := lt_min (half_pos hε) (div_pos hδ hR)
  have hre : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrt : r * R ≤ δ := (le_div_iff₀ hR).mp (min_le_right _ _)
  have hball (p) (hp : p ∈ K) : ball par p (r * R) ⊆ U := by
    intro q hq
    exact hsub p hp ((show gauge (par p q) < r * R from hq).trans_le hrt)
  obtain ⟨p, hp, hle⟩ := exists_normalized_density_center hK.measurableSet hpos hfin
    ho.measurableSet hr hR hball (fun q hq => hg μ hμ q hq _ (mul_pos hr hR))
  refine ⟨p, hp, r, hr, hre, (ENNReal.mul_le_mul_iff_right hpos.ne' hfin).mp ?_⟩
  refine hle.trans ((mul_le_mul_of_nonneg_left herr.le zero_le).trans_eq ?_)
  exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- A single sequence of centers in K and scales tending to zero works for
every fixed test radius. The diagonal choice controls radius j + 1 at step j. -/
theorem ADR.density_balls (hμ : ADR par s C μ) (hs : 0 < s)
    (hK : IsCompact K) (hpos : 0 < μ K) :
    ∃ (p : ℕ → Point d) (r : ℕ → ℝ), (∀ j, p j ∈ K) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ ∀ R : ℝ, 0 < R →
        Tendsto (fun j => normalizeMeasure par s μ (p j) (r j)
          (ball par 0 R \ normalizeMap par (p j) (r j) '' K)) atTop (𝓝 0) := by
  let ε := fun j : ℕ => 1 / (j + 1 : ℝ)
  have hε (j) : 0 < ε j := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp r hr hre hcost using fun j : ℕ =>
    hμ.exists_density_ball hs hK hpos (by positivity : 0 < (j + 1 : ℝ)) (hε j)
  refine ⟨p, r, hp, hr, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (hr j).le) (fun j => (hre j).le)
  intro R _hR
  have ht' : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => zero_le) ?_
  have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop R)] with j hj
  refine le_trans (measure_mono ?_) (hcost j)
  intro y hy
  have hRj : R ≤ (j + 1 : ℝ) := hj.trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨(show gauge (par 0 y) < R from hy.1).trans_le hRj, hy.2⟩

end Parabolic
