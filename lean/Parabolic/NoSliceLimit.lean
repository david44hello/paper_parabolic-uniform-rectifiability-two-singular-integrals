-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Contact
public import Parabolic.TranslateMass

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ σ : Measure (Point d)} {s C : ℝ}

/-- On a single time slice, the upper bound in spatial dimension d
implies domination of the spatial marginal by Lebesgue measure. -/
theorem ADR.slice_fst_le_volume (hμ : ADR par (d : ℝ) C μ)
    (hd : ∀ R, Below par μ R) (hslice : ∀ p ∈ μ.support, p.2 = 0) :
    ∃ A : ℝ, 0 < A ∧ μ.map Prod.fst ≤ ENNReal.ofReal A • volume := by
  let ι : Space d → Point d := fun x => (x, 0)
  let ν := (volume : Measure (Space d)).map ι
  have hi : Isometry ι := by
    apply Isometry.of_dist_eq
    intro x y
    simp [ι, Prod.dist_eq, dist_nonneg]
  have he := hi.isClosedEmbedding
  have : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    rw [show ν = volume.map ι from rfl, he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top
  let ω := ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_ne_top
  have hC := hμ.positive
  have hdom : μ ≤ ENNReal.ofReal (C * 2 ^ d * ω⁻¹) • ν := by
    refine measure_le_of_par_ball_bounds (s := (d : ℝ)) hμ.regular (by infer_instance)
      (inv_pos.mpr hω) (by positivity : 0 < C * 2 ^ d) ?_ ?_
    · intro p hp r hr
      have hpre : ι ⁻¹' ball par p r = Metric.ball p.1 r := by
        ext x
        change gauge (p.1 - x, p.2 - 0) < r ↔ x ∈ Metric.ball p.1 r
        rw [hslice p hp, sub_zero, gauge_time_zero, Metric.mem_ball', dist_eq_norm]
      rw [show ν = volume.map ι from rfl, he.measurableEmbedding.map_apply, hpre,
        (volume : Measure (Space d)).addHaar_ball_of_pos p.1 hr, finrank_euclideanSpace_fin,
        div_inv_eq_mul, Real.rpow_natCast, ENNReal.ofReal_mul (pow_nonneg hr.le _),
        show ENNReal.ofReal ω = volume (Metric.ball (0 : Space d) 1) from
          ENNReal.ofReal_toReal measure_ball_ne_top]
    · intro y _ r hr
      by_cases h : μ (ball par y r) = 0
      · exact h.trans_le zero_le
      obtain ⟨x, hx, hxs⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr h)
      have hsub : ball par y r ⊆ ball par x (2 * r) := by
        intro q hq
        have hxy : gauge (par x y) < r := (gauge_par_comm x y).trans_lt hx
        have hyq : gauge (par y q) < r := hq
        exact (par_triangle x y q).trans_lt (by linarith)
      refine (measure_mono hsub).trans ((hμ.bounds x hxs _ (by positivity) (hd _)).2.trans_eq ?_)
      rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_assoc]
  refine ⟨C * 2 ^ d * ω⁻¹, by positivity, ?_⟩
  have h := Measure.map_mono hdom measurable_fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable, show ν = volume.map ι from rfl,
    Measure.map_map measurable_fst hi.continuous.measurable,
    show Prod.fst ∘ ι = id from rfl, Measure.map_id] at h
  exact h

theorem ADR.slice_support_volume_pos (hμ : ADR par (d : ℝ) C μ)
    (hd : ∀ R, Below par μ R) (h0 : 0 ∈ μ.support) (hslice : ∀ p ∈ μ.support, p.2 = 0) :
    0 < volume {x : Space d | (x, (0 : ℝ)) ∈ μ.support} := by
  let S := {x : Space d | (x, (0 : ℝ)) ∈ μ.support}
  have hm : MeasurableSet S :=
    Measure.isClosed_support.measurableSet.preimage (measurable_id.prodMk measurable_const)
  obtain ⟨A, _, hA⟩ := hμ.slice_fst_le_volume hd hslice
  have hpos : 0 < μ univ := (Measure.mem_support_iff_forall _).mp h0 _ univ_mem
  have hle : μ univ ≤ μ.map Prod.fst S := by
    rw [Measure.map_apply measurable_fst hm]
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
    intro _
    change (p.1, (0 : ℝ)) ∈ μ.support
    rw [← hslice p hp]
    exact hp
  have h := (hpos.trans_le hle).trans_le (hA S)
  change 0 < volume S
  apply pos_iff_ne_zero.mpr
  intro hz
  simp [hz] at h

/-- A single density point works at every displacement and relative error.
Use the moving-center density theorem simultaneously for all integer bounds
on the ratio of displacement to radius. -/
theorem exists_spatial_density_center {S : Set (Space d)} (hS : 0 < volume S) :
    ∃ x ∈ S, ∀ (r : ℕ → ℝ), (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      ∀ v : Space d, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ y ∈ S, dist y (x + r i • v) ≤ ε * r i := by
  have hall : ∀ᵐ x ∂volume.restrict S, ∀ k : ℕ, ∀ (w : ℕ → Space d) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ i in atTop, x ∈ Metric.closedBall (w i) (k * δ i)) →
      Tendsto (fun i => volume (S ∩ Metric.closedBall (w i) (δ i)) /
        volume (Metric.closedBall (w i) (δ i))) atTop (𝓝 1) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (Space d)) S (k : ℝ)] with x hx
    exact fun w δ hδ hw => hx w δ hδ hw
  obtain ⟨x, hx, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS.ne' hall
  refine ⟨x, hx, ?_⟩
  intro r hr ht v ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (‖v‖ / ε)
  let w (i : ℕ) := x + r i • v
  let δ (i : ℕ) := ε * r i
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => mul_pos hε (hr i)⟩
    simpa [δ] using ht.const_mul ε
  have hw : ∀ᶠ i in atTop, x ∈ Metric.closedBall (w i) (k * δ i) := by
    refine Eventually.of_forall fun i => ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, show w i = x + r i • v from rfl,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr i).le]
    exact (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hε).mp hk).le (hr i).le).trans_eq
      (by unfold δ; ring)
  filter_upwards [(hd k w δ hδ hw).eventually_const_lt (by norm_num : (0 : ℝ≥0∞) < 1)]
    with i hi
  have hn : volume (S ∩ Metric.closedBall (w i) (δ i)) ≠ 0 := by
    intro hz
    simp [hz] at hi
  obtain ⟨y, hy, hdist⟩ := nonempty_of_measure_ne_zero hn
  exact ⟨y, hy, Metric.mem_closedBall.mp hdist⟩

private theorem dist_slice_rescale (x y v : Space d) {r : ℝ} (hr : 0 < r) :
    dist (normalizeMap par (x, 0) r (y, 0)) (v, 0) =
      r⁻¹ * dist y (x + r • v) := by
  have h : r⁻¹ • (y - (x + r • v)) = r⁻¹ • (y - x) - v := by
    rw [← sub_sub, smul_sub, inv_smul_smul₀ hr.ne']
  simp only [normalizeMap, par, scale, Prod.fst_sub, Prod.snd_sub, sub_zero,
    mul_zero, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [dist_eq_norm, ← h, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, dist_eq_norm]

/-- Approximation at each fixed tolerance suffices for membership in the
limit support. Choose a nearest support point at each index. -/
private theorem mem_support_of_eventually_near {ρ : ℕ → Measure (Point d)}
    (ha : ∀ i, ADR par s C (ρ i)) (hd : ∀ R, ∀ᶠ i in atTop, Below par (ρ i) R)
    (hσ : σ.Regular) (hw : Inputs.WeakOn ρ σ univ) (p : Point d)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ q ∈ (ρ i).support, dist q p ≤ ε) :
    p ∈ σ.support := by
  have hn (i) : (ρ i).support.Nonempty := by
    obtain ⟨q, hq, _⟩ := (ha i).diameter
    exact ⟨q, hq⟩
  choose q hq he using fun i => (ρ i).isClosed_support.exists_infDist_eq_dist (hn i) p
  refine weakOn_support_limit_global ha hd hσ hw id strictMono_id q p hq
    (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [hnear (ε / 2) (half_pos hε)] with i hi
  obtain ⟨z, hz, hzp⟩ := hi
  rw [dist_comm, ← he i]
  exact (Metric.infDist_le_dist_of_mem hz).trans_lt
    ((dist_comm p z).trans_lt (hzp.trans_lt (half_lt_self hε)))

/-- At a spatial density point, every tangent has support equal to the
whole time-zero slice. The same center works for all sequences of scales. -/
theorem ADR.exists_full_slice_tangent_center (hμ : ADR par (d : ℝ) C μ)
    (hd : ∀ R, Below par μ R) (h0 : 0 ∈ μ.support) (hslice : ∀ p ∈ μ.support, p.2 = 0) :
    ∃ x : Space d, (x, (0 : ℝ)) ∈ μ.support ∧ ∀ σ : Measure (Point d),
      TangentAt (d : ℝ) μ (x, 0) σ → σ.support = {p | p.2 = 0} := by
  obtain ⟨x, hx, hdens⟩ :=
    exists_spatial_density_center (hμ.slice_support_volume_pos hd h0 hslice)
  refine ⟨x, hx, ?_⟩
  intro σ htan
  obtain ⟨_, hσ, r, hr, ht, hw⟩ := htan
  let ρ (i : ℕ) := normalizeMeasure par (d : ℝ) μ (x, 0) (r i)
  have ha : ∀ i, ADR par (d : ℝ) C (ρ i) :=
    fun i => hμ.normalize par_homogeneous (x, 0) (hr i)
  have hdiam : ∀ R, ∀ᶠ i in atTop, Below par (ρ i) R :=
    hμ.diameters_grow (fun _ => (x, 0)) hr ht
  apply Subset.antisymm
  · intro p hp
    obtain ⟨q, hq, hlim⟩ := weakOn_support_approx_global ha hσ hw p hp
    have hz (i : ℕ) : (q i).2 = 0 := by
      have hi : q i ∈ (normalizeMeasure par (d : ℝ) μ (x, 0) (r i)).support := hq i
      rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations (hr i)] at hi
      obtain ⟨y, hy, he⟩ := hi
      rw [← he]
      simp [normalizeMap, scale, par, hslice y hy]
    exact isClosed_eq continuous_snd continuous_const |>.mem_of_tendsto hlim
      (Eventually.of_forall hz)
  · rintro ⟨v, t⟩ (ht0 : t = 0)
    subst t
    refine mem_support_of_eventually_near ha hdiam hσ hw (v, 0) ?_
    intro ε hε
    filter_upwards [hdens r hr ht v ε hε] with i hi
    obtain ⟨y, hy, hdist⟩ := hi
    refine ⟨normalizeMap par (x, 0) (r i) (y, 0),
      par_homogeneous.normalizeMap_mem_support (hr i) (d : ℝ) (x, 0) hy, ?_⟩
    rw [dist_slice_rescale x y v (hr i), inv_mul_le_iff₀ (hr i), mul_comm]
    exact hdist

/-- The full-dimensional slice case admits a single further rescaling
limit with the original ADR constant and unbounded support. -/
theorem ADR.exists_full_slice_limit (hμ : ADR par (d : ℝ) C μ) (hdim : 0 < d)
    (hd : ∀ R, Below par μ R) (h0 : 0 ∈ μ.support) (hslice : ∀ p ∈ μ.support, p.2 = 0) :
    ∃ σ : Measure (Point d), RescalingClosure μ (d : ℝ) C σ ∧ ADR par (d : ℝ) C σ ∧
      (∀ R, Below par σ R) ∧ σ.support = {p | p.2 = 0} := by
  have hs : 0 < (d : ℝ) := by exact_mod_cast hdim
  obtain ⟨x, hx, hfull⟩ := hμ.exists_full_slice_tangent_center hd h0 hslice
  obtain ⟨σ, htan⟩ := hμ.exists_tangent hs hx
  obtain ⟨hσ, _, hdiam⟩ := htan.growth hμ hs
  refine ⟨σ, ?_, hσ, hdiam, hfull σ htan⟩
  obtain ⟨_, _, r, hr, _, hw⟩ := htan
  exact .limit (fun _ => (x, 0)) r hr (.base hμ) hw hσ

end Parabolic
