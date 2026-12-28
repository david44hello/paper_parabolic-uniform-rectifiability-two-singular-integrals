-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatTest
public import Parabolic.WallSpread
public import Parabolic.ProjectionScale

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ} {s C M b : ℝ} {μ ν : Measure (Point d)} {e : Space d}

theorem wall_heat_nonneg (s : ℝ) (h : ∀ q ∈ μ.support, 0 ≤ inner ℝ e q.1) :
    ∀ᵐ q ∂μ, 0 ≤ inner ℝ e (evenHeat s q) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
  rw [evenHeat,real_inner_smul_right]
  by_cases ht : q.2 = 0
  · simp [heat, ht]
  exact mul_nonneg (heat_pos_of_time_ne_zero s ht).le (h q hq)

private def lo (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
private def hi (j : ℕ) : ℝ := (j:ℝ)+2

private theorem lo_pos (j : ℕ) : 0 < lo j := by unfold lo; positivity
private theorem lo_lt_hi (j : ℕ) : lo j < hi j := by
  unfold lo hi
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem test_eventually (s : ℝ) (e : Space d) (q : Point d) :
    ∀ᶠ j in atTop, heatTest s (lo j) (hi j) e q = inner ℝ e (evenHeat s q) := by
  rcases eq_or_lt_of_le (gauge_nonneg q) with h | h
  · have : q = 0 := (gauge_eq_zero_iff q).mp h.symm
    exact Eventually.of_forall fun j => by simp [this, heatTest, evenHeat]
  have hl : Tendsto lo atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hl.eventually_lt_const (half_pos h),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*gauge q))] with j hj hj'
  rw [heatTest,window_middle (lo_pos j) ((lo_pos j).trans (lo_lt_hi j))
    (by linarith) (by unfold hi; linarith),one_mul]

/-- At a supporting half-space there is no cancellation in its normal
component. Uniform annular bounds imply integrability by Fatou's lemma. -/
theorem normal_integrable [IsLocallyFiniteMeasure μ] (hs : 0 < s)
    (hw : ∀ q ∈ μ.support, 0 ≤ inner ℝ e q.1) (h : HeatControlAt μ s M 0) :
    Integrable (fun q => inner ℝ e (evenHeat s q)) μ := by
  let F := fun j => heatTest s (lo j) (hi j) e
  have hc (j) : Continuous (F j) := heatTest_continuous hs (lo_pos j) _ e
  have ht (j) : Integrable (F j) μ := (hc j).integrable_of_hasCompactSupport
    (heatTest_compact s _ ((lo_pos j).trans (lo_lt_hi j)) e)
  have hb (j : ℕ) : (∫⁻ q, ‖F j q‖ₑ ∂μ) ≤ ENNReal.ofReal (M * ‖e‖) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (ht j)]
    have he : (fun q => ‖F j q‖) =ᵐ[μ] F j := by
      filter_upwards [wall_heat_nonneg s hw] with q hq
      exact Real.norm_of_nonneg (mul_nonneg (window_range _ _ q).1 hq)
    rw [integral_congr_ae he]
    have hh := h _ _ (lo_pos j) (lo_lt_hi j) e
    simp only [par,sub_zero] at hh
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hh)
  refine ⟨(continuous_const.aestronglyMeasurable.inner (measurable_evenHeat s).aestronglyMeasurable),
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have he (q : Point d) : Tendsto (fun j => ‖F j q‖ₑ) atTop
      (𝓝 ‖inner ℝ e (evenHeat s q)‖ₑ) :=
    tendsto_nhds_of_eventually_eq ((test_eventually s e q).mono fun _ hq => congrArg _ hq)
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M * ‖e‖))
  refine le_trans ?_ ((lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun j q => ‖F j q‖ₑ) (fun j => (ht j).1.eNorm)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
  exact lintegral_mono fun q => (he q).liminf_eq.ge

theorem tangent_normal_test_zero (hs : 0 < s) (h : TangentAt s μ 0 ν)
    (hi : Integrable (fun q => inner ℝ e (evenHeat s q)) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ q, heatTest s a b e q ∂ν) = 0 := by
  obtain ⟨_,_,r,hr,hr0,hw⟩ := h
  have ht := hw _ (heatTest_continuous hs ha b e) (heatTest_compact s a hb e) (subset_univ _)
  have he (j : ℕ) : (∫ q, heatTest s a b e q ∂normalizeMeasure par s μ 0 (r j)) =
      ∫ q, heatTest s (r j*a) (r j*b) e q ∂μ := by
    simpa only [par_homogeneous.normalizeMap_center,par,sub_zero] using
      heatTest_normalize hs ha b e μ (hr j) 0 0
  have hd : Tendsto (fun j => ∫ q, heatTest s (r j*a) (r j*b) e q ∂μ)
      atTop (𝓝 (∫ _ : Point d, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖inner ℝ e (evenHeat s q)‖)
      (fun j => (heatTest_continuous hs (mul_pos (hr j) ha) _ e).aestronglyMeasurable)
      hi.norm ?_ ?_
    · intro j
      refine Eventually.of_forall fun q => ?_
      rw [heatTest,norm_mul,Real.norm_of_nonneg (window_range _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (window_range _ _ _).2
    · refine Eventually.of_forall fun q => tendsto_nhds_of_eventually_eq ?_
      rcases eq_or_lt_of_le (gauge_nonneg q) with hq | hq
      · exact Eventually.of_forall fun j => by
          simp [heatTest,(gauge_eq_zero_iff q).mp hq.symm,evenHeat]
      have hrb : Tendsto (fun j => r j*b) atTop (𝓝 0) := by simpa using hr0.mul_const b
      filter_upwards [hrb.eventually_lt_const hq] with j hj
      rw [heatTest,window_large _ (mul_pos (hr j) hb) hj.le,zero_mul]
  rw [integral_zero] at hd
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) hd


theorem TangentAt.halfspace (h : TangentAt s μ 0 ν) (hμ : ADR par s C μ)
    (hw : ∀ q ∈ μ.support, 0 ≤ inner ℝ e q.1) :
    ∀ q ∈ ν.support, 0 ≤ inner ℝ e q.1 := by
  obtain ⟨_,hν,r,hr,_,hlim⟩ := h
  intro q hq
  obtain ⟨p,hp,ht⟩ := weakOn_support_approx_global
    (fun j => hμ.normalize par_homogeneous 0 (hr j)) hν hlim q hq
  have hc : Continuous (fun z : Point d => inner ℝ e z.1) :=
    continuous_const.inner continuous_fst
  refine ge_of_tendsto ((hc.tendsto q).comp ht) (Eventually.of_forall fun i => ?_)
  have hpi := hp i
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations (hr i)] at hpi
  obtain ⟨x,hx,he⟩ := hpi
  change 0 ≤ inner ℝ e (p i).1
  rw [← he,normalizeMap,par,sub_zero,scale,real_inner_smul_right]
  exact mul_nonneg (inv_pos.mpr (hr i)).le (hw x hx)

theorem TangentAt.spread (h : TangentAt s μ y ν) (hμ : ADR par s C μ)
    (hb : Spread μ b) {b' : ℝ} (hlt : b' < b) : Spread ν b' := by
  obtain ⟨_,hν,r,hr,ht,hw⟩ := h
  exact weakOn_spread_global (fun i => hμ.normalize par_homogeneous y (hr i))
    (hμ.diameters_grow (fun _ => y) hr ht) hν hw
    (fun i => hb.normalize s y (hr i)) hlt

/-- In a supporting half-space the next tangent lies in the wall.
The time-zero alternative is excluded by the spread condition. -/
theorem tangent_in_wall (hs : 0 < s) (hμ : ADR par s C μ)
    (h : TangentAt s μ 0 ν) (hsp : Spread μ b) (hb : 0 < b)
    (hw : ∀ q ∈ μ.support, 0 ≤ inner ℝ e q.1) (ht : HeatControl μ s M) :
    ν.support ⊆ {p | inner ℝ e p.1 = 0} := by
  have := hμ.regular
  have := h.2.1
  have hsp' := h.spread hμ hsp (half_lt_self hb)
  have hintnormal := normal_integrable hs hw (ht _ h.1)
  have hn := wall_heat_nonneg s (h.halfspace hμ hw)
  have hzero (j : ℕ) : ∀ᵐ q ∂ν, heatTest s (lo j) (hi j) e q = 0 := by
    have hp : 0 < hi j := (lo_pos j).trans (lo_lt_hi j)
    have hint := (heatTest_continuous hs (lo_pos j) (hi j) e).integrable_of_hasCompactSupport
      (μ := ν) (heatTest_compact s (lo j) hp e)
    have hnn : 0 ≤ᵐ[ν] heatTest s (lo j) (hi j) e := by
      filter_upwards [hn] with q hq
      exact mul_nonneg (window_range _ _ q).1 hq
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (tangent_normal_test_zero hs h hintnormal (lo_pos j) hp)
  apply hsp'.support_wall_of_ae (half_pos hb) (h.growth hμ hs).1.diameter
  filter_upwards [ae_all_iff.mpr hzero] with q hq
  obtain ⟨j,hj⟩ := (test_eventually s e q).exists
  exact hj.symm.trans (hq j)

end Parabolic
