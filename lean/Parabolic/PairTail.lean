-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.Radial
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {K g : Point d → ℝ}
  {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {s A B r R S : ℝ}
  {x p : Point d} {D U V : Set (Point d)}

namespace PairTail

theorem ball_meas (x : Point d) (r : ℝ) : MeasurableSet (ball par x r) :=
  measurableSet_annulus (I := Iio r) measurableSet_Iio x

theorem ball_bounded (x : Point d) (r : ℝ) : Bornology.IsBounded (ball par x r) := by
  have hs : ball par x r ⊆ ball par x (max r 0) :=
    fun q h => (show gauge (par x q) < r from h).trans_le (le_max_left _ _)
  exact Metric.isBounded_closedBall.subset
    (hs.trans (ball_subset_metric_closedBall x (le_max_right _ _)))

theorem exists_ball (hD : Bornology.IsBounded D) (x : Point d) :
    ∃ b : ℝ, 0 < b ∧ D ⊆ ball par x b := by
  have hc : Continuous (fun q => gauge (par x q)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨b,hb⟩ := hD.isCompact_closure.bddAbove_image hc.continuousOn
  refine ⟨max b 0 + 1,by positivity,?_⟩
  intro q hq
  have h : gauge (par x q) ≤ b := hb (mem_image_of_mem _ (subset_closure hq))
  exact lt_of_le_of_lt (h.trans (le_max_left _ _)) (lt_add_one _)

theorem finite (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hD : Bornology.IsBounded D) : μ D ≠ ∞ := by
  obtain ⟨b,hb,hsub⟩ := exists_ball hD 0
  exact ((measure_mono hsub).trans_lt ((hμ 0 b hb).trans_lt ENNReal.ofReal_lt_top)).ne

theorem integrable_test
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r) : Integrable g μ := by
  have : IsFiniteMeasure (μ.restrict (ball par x r)) :=
    isFiniteMeasure_restrict.mpr (finite hμ (ball_bounded x r))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    ((hg.restrict _).integrable (by norm_num))

/-- The strict inner endpoint remains valid when R = 2r. -/
theorem separated (hrR : 2*r ≤ R) (hp : p ∈ ball par x r)
    {q : Point d} (hq : R ≤ gauge (par x q)) :
    R/2 < gauge (par p q) := by
  change gauge (par x p) < r at hp
  linarith [par_triangle x p q]

theorem kernel_integrable (hs : 0 < s) (hB : 0 < B)
    (hK : Inputs.StandardKernel par s B K) (hr : 0 < r) (hrR : 2*r ≤ R)
    (hD : MeasurableSet D) (hfin : μ D ≠ ∞)
    (hfar : D ⊆ {q | R ≤ gauge (par x q)}) (hp : p ∈ ball par x r) :
    IntegrableOn (fun q => K (par p q)) D μ := by
  have hR : 0 < R/2 := by linarith
  have hm : Measurable (fun q => K (par p q)) :=
    hK.1.comp (continuous_const.sub continuous_id).measurable
  refine IntegrableOn.of_bound hfin.lt_top hm.aestronglyMeasurable (B * (R/2)^(-s)) ?_
  filter_upwards [ae_restrict_mem hD] with q hq
  have hd := separated hrR hp (hfar hq)
  have hpos := hR.trans hd
  have hzero : gauge (par p p) ≤ gauge (par p q) / 2 := by
    rw [show gauge (par p p) = 0 by simp [par,gauge]]
    exact (half_pos hpos).le
  exact (hK.2 p q p hpos hzero).1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR hd.le (neg_nonpos.mpr hs.le)) hB.le)

/-- Subtract the kernel at the center and sum the far annuli starting at R.
Only the two sections over D have to be integrable. -/
theorem far_part (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hr : 0 < r) (hrR : 2*r ≤ R)
    (hD : MeasurableSet D) (hfin : μ D ≠ ∞)
    (hfar : D ⊆ {q | R ≤ gauge (par x q)}) (hp : p ∈ ball par x r) :
    |(∫ q in D, K (par p q) ∂μ) - ∫ q in D, K (par x q) ∂μ| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) := by
  have hR : 0 < R := by linarith
  have hx : x ∈ ball par x r := by simpa [ball,par,gauge] using hr
  let ρ := fun q => gauge (par x q)
  let F := D.indicator (fun q => K (par x q) - K (par p q))
  have hm : Measurable ρ := (continuous_gauge.comp (continuous_const.sub continuous_id)).measurable
  have hu : (∫⁻ q, ‖F q‖ₑ ∂μ) ≤ ENNReal.ofReal (B * (r/R) * A * 2^s * (1-1/2)⁻¹) := by
    apply far_integral hs hR hA (by positivity : 0 < B * (r/R)) hm (hμ x)
    · intro q hq
      exact hfar (by_contra fun hn => hq (indicator_of_notMem hn _))
    · intro q hq
      by_cases h : q ∈ D
      · have hp' : gauge (par x p) < r := hp
        have hhalf : gauge (par x p) ≤ gauge (par x q)/2 := by
          change R ≤ gauge (par x q) at hq
          linarith
        rw [show F q = _ from indicator_of_mem h (fun y => K (par x y) - K (par p y)),
          ← Real.norm_eq_abs, mul_assoc B (r/R) R, div_mul_cancel₀ _ hR.ne']
        exact (hK.2 x q p (hR.trans_le hq) hhalf).2.1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp'.le hB.le)
            (Real.rpow_nonneg (hR.trans_le hq).le _))
      · rw [show F q = 0 from indicator_of_notMem h _, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hR.trans_le hq).le _)
  have hi {z : Point d} (hz : z ∈ ball par x r) := kernel_integrable hs hB hK hr hrR hD hfin hfar hz
  rw [abs_sub_comm, ← integral_sub (hi hx) (hi hp), ← integral_indicator hD]
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num; positivity)).mp
  rw [← Real.eNorm_eq_ofReal_abs, show B * A * 2^s * (1-1/2)⁻¹ * (r/R) =
    B * (r/R) * A * 2^s * (1-1/2)⁻¹ by ring]
  exact (eNorm_integral_le_lintegral_eNorm F).trans hu

/-- One common annulus contains all pairs of contributing points.
Thus the associated operator acts by the ordinary kernel integral on D
when paired against g. -/
theorem pairing_eq (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R)
    (hD : MeasurableSet D) (hbd : Bornology.IsBounded D) (hfin : μ D ≠ ∞)
    (hfar : D ⊆ {q | R ≤ gauge (par x q)})
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r) :
    ⟪T (indicatorConstLp 2 hD hfin (1 : ℝ)), hg.toLp g⟫ =
      ∫ p, g p * (∫ q in D, K (par p q) ∂μ) ∂μ := by
  obtain ⟨b,hb,hsub⟩ := exists_ball hbd x
  let f := D.indicator (fun _ => (1 : ℝ))
  have hf : MemLp f 2 μ := memLp_indicator_const 2 hD.nullMeasurableSet 1 (Or.inr hfin)
  have hsep (p q) (hp : g p ≠ 0) (hq : f q ≠ 0) :
      gauge (par p q) ∈ Ioo (R/2) (R+r+b) := by
    have hqD : q ∈ D := by_contra fun hn => hq (indicator_of_notMem hn _)
    have hp' : p ∈ ball par x r := hsupp hp
    refine ⟨separated hrR hp' (hfar hqD),?_⟩
    have hq' : gauge (par x q) < b := hsub hqD
    change gauge (par x p) < r at hp'
    linarith [par_triangle p x q, gauge_par_comm p x]
  change ⟪T (hf.toLp f), hg.toLp g⟫ = _
  rw [hT f g hf hg (R/2) (R+r+b) (by linarith) (by linarith) hsep]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : g p = 0
  · simp [hp]
  change g p * integralOn par μ K f (Ioo (R/2) (R+r+b)) p = _
  congr 1
  have he : (fun q => f q • K (par p q)) = D.indicator (fun q => K (par p q)) := by
    funext q
    by_cases hq : q ∈ D <;> simp [f,hq]
  unfold integralOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, he, integral_indicator hD]
  intro q hq
  have hz : f q = 0 := by_contra fun h => hq (hsep p q hp h)
  rw [hz,zero_smul]

/-- A mean-zero input allows subtraction of a fixed value of F.
Only the oscillation on the nonzero set of g is needed. -/
theorem cancel {F : Point d → ℝ} {c M : ℝ} (hg : Integrable g μ)
    (hzero : (∫ p, g p ∂μ) = 0) (hF : StronglyMeasurable F)
    (hosc : ∀ p, g p ≠ 0 → |F p - c| ≤ M) :
    |∫ p, g p * F p ∂μ| ≤ M * ∫ p, |g p| ∂μ := by
  have hb : ∀ᵐ p ∂μ, ‖g p * (F p - c)‖ ≤ M * |g p| := by
    refine Eventually.of_forall fun p => ?_
    by_cases hp : g p = 0
    · simp [hp]
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hosc p hp) (abs_nonneg _)
  have hi : Integrable (fun p => g p * (F p - c)) μ :=
    (hg.abs.const_mul M).mono'
      (hg.aestronglyMeasurable.mul (hF.aestronglyMeasurable.sub aestronglyMeasurable_const)) hb
  have he : (∫ p, g p * F p ∂μ) = ∫ p, g p * (F p - c) ∂μ := by
    have ha := integral_add hi (hg.mul_const c)
    simp only [integral_mul_const, hzero, zero_mul, add_zero, mul_sub, sub_add_cancel] at ha
    simpa only [mul_sub] using ha
  rw [he, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.abs.const_mul M) hb

end PairTail

open PairTail

/-- Tail estimate in (pair) for a bounded measurable region outside the
radius R about the center of the test. -/
theorem pair_tail (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R)
    (hD : MeasurableSet D) (hbd : Bornology.IsBounded D)
    (hfar : D ⊆ {q | R ≤ gauge (par x q)})
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r)
    (hzero : (∫ p, g p ∂μ) = 0) :
    |⟪T (indicatorConstLp 2 hD (PairTail.finite hμ hbd) (1 : ℝ)), hg.toLp g⟫| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  have hfin := PairTail.finite hμ hbd
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hfin
  have hm : StronglyMeasurable (fun p => ∫ q in D, K (par p q) ∂μ) :=
    (hK.1.comp continuous_uncurry_par.measurable).stronglyMeasurable.integral_prod_right'
  rw [pairing_eq hT hr hrR hD hbd hfin hfar hg hsupp]
  exact PairTail.cancel (c := ∫ q in D, K (par x q) ∂μ) (integrable_test hμ hg hsupp) hzero hm
    (fun p hp => far_part hs hA hB hμ hK hr hrR hD hfin hfar (hsupp hp))

theorem PairTail.indicator_sub (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUV : U ⊆ V) (hu : μ U ≠ ∞) (hv : μ V ≠ ∞) (hd : μ (V \ U) ≠ ∞) :
    indicatorConstLp 2 hV hv (1 : ℝ) - indicatorConstLp 2 hU hu (1 : ℝ) =
      indicatorConstLp 2 (hV.diff hU) hd (1 : ℝ) := by
  unfold indicatorConstLp
  rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff, Set.indicator_sdiff hUV]

/-- The difference of two cutoffs can be estimated on the intervening set,
even when neither cutoff is a ball. -/
theorem pair_tail_nested (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hb : Bornology.IsBounded V)
    (hsub : ball par x R ⊆ U) (hUV : U ⊆ V)
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r)
    (hzero : (∫ p, g p ∂μ) = 0) :
    |⟪T (indicatorConstLp 2 hV (PairTail.finite hμ hb) (1 : ℝ)), hg.toLp g⟫ -
      ⟪T (indicatorConstLp 2 hU (PairTail.finite hμ (hb.subset hUV)) (1 : ℝ)), hg.toLp g⟫| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  have hd : Bornology.IsBounded (V \ U) := hb.subset sdiff_subset
  have hfar : V \ U ⊆ {q | R ≤ gauge (par x q)} :=
    fun q hq => show R ≤ gauge (par x q) from le_of_not_gt fun h => hq.2 (hsub h)
  rw [← inner_sub_left, ← map_sub,
    PairTail.indicator_sub hU hV hUV _ _ (PairTail.finite hμ hd)]
  exact pair_tail hs hA hB hμ hK hT hr hrR (hV.diff hU) hd hfar hg hsupp hzero

/-- The L² indicator of a parabolic ball under the upper growth hypothesis. -/
def PairTail.ballIndicator
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (x : Point d) (R : ℝ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (ball_meas x R) (PairTail.finite hμ (ball_bounded x R)) (1 : ℝ)

/-- Nested balls of radii S ≥ R ≥ 2r centered at the test center. -/
theorem pair_tail_balls (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R) (hRS : R ≤ S)
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r)
    (hzero : (∫ p, g p ∂μ) = 0) :
    |⟪T (ballIndicator hμ x S), hg.toLp g⟫ - ⟪T (ballIndicator hμ x R), hg.toLp g⟫| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  have hsub : ball par x R ⊆ ball par x S :=
    fun q hq => (show gauge (par x q) < R from hq).trans_le hRS
  exact pair_tail_nested hs hA hB hμ hK hT hr hrR (ball_meas x R) (ball_meas x S)
    (ball_bounded x S) Subset.rfl hsub hg hsupp hzero

/-- The indicator difference form also allows different centers. -/
theorem pair_tail_ball_sub (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R) {y : Point d} (hsub : ball par x R ⊆ ball par y S)
    (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r)
    (hzero : (∫ p, g p ∂μ) = 0) :
    |⟪T (ballIndicator hμ y S - ballIndicator hμ x R), hg.toLp g⟫| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  rw [map_sub, inner_sub_left]
  exact pair_tail_nested hs hA hB hμ hK hT hr hrR (ball_meas x R) (ball_meas y S)
    (ball_bounded y S) Subset.rfl hsub hg hsupp hzero

/-- The limit in (pair) exists along all real radii tending to infinity.
Its distance from the pairing with any bounded measurable cutoff containing
the radius-R ball is controlled by the same tail estimate. -/
theorem pair_limit (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hg : MemLp g 2 μ) (hsupp : Function.support g ⊆ ball par x r)
    (hzero : (∫ p, g p ∂μ) = 0) :
    ∃ Λ : ℝ, Tendsto (fun S => ⟪T (ballIndicator hμ 0 S), hg.toLp g⟫) atTop (𝓝 Λ) ∧
      ∀ R : ℝ, 2*r ≤ R → ∀ U : Set (Point d), ∀ hU : MeasurableSet U,
        ∀ hb : Bornology.IsBounded U, ball par x R ⊆ U →
        |Λ - ⟪T (indicatorConstLp 2 hU (PairTail.finite hμ hb) (1 : ℝ)), hg.toLp g⟫| ≤
          (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  let F := fun S : ℝ => ⟪T (ballIndicator hμ 0 S), hg.toLp g⟫
  let C := B * A * 2^s * (1-1/2)⁻¹
  let M := fun R : ℝ => C * (r/R) * (∫ p, |g p| ∂μ)
  have happrox (R : ℝ) (hR : 2*r ≤ R) (U : Set (Point d)) (hU : MeasurableSet U)
      (hb : Bornology.IsBounded U) (hin : ball par x R ⊆ U) :
      ∀ᶠ S in atTop,
        |F S - ⟪T (indicatorConstLp 2 hU (PairTail.finite hμ hb) (1 : ℝ)), hg.toLp g⟫| ≤ M R := by
    obtain ⟨b,_,hsub⟩ := exists_ball hb 0
    filter_upwards [eventually_ge_atTop b] with S hS
    have hUV : U ⊆ ball par 0 S :=
      fun q hq => (show gauge (par 0 q) < b from hsub hq).trans_le hS
    exact pair_tail_nested hs hA hB hμ hK hT hr hR hU (ball_meas 0 S)
      (ball_bounded 0 S) hin hUV hg hsupp hzero
  have hM : Tendsto M atTop (𝓝 0) := by
    have hd : Tendsto (fun R : ℝ => r/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero, zero_mul] using
      (hd.const_mul C).mul_const (∫ p, |g p| ∂μ)
  have hc : Cauchy (Filter.map F atTop) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
    obtain ⟨R,hR,hsmall⟩ :=
      ((eventually_ge_atTop (2*r)).and (hM.eventually_lt_const (half_pos hε))).exists
    let v := ⟪T (ballIndicator hμ x R), hg.toLp g⟫
    refine ⟨{a | |a - v| ≤ M R}, ?_, ?_⟩
    · exact happrox R hR _ (ball_meas x R) (ball_bounded x R) Subset.rfl
    · intro a ha b hb
      change |a-v| ≤ M R at ha
      change |b-v| ≤ M R at hb
      rw [Real.dist_eq]
      exact (abs_sub_le a v b).trans_lt (by rw [abs_sub_comm v b]; linarith)
  obtain ⟨Λ,hΛ⟩ := CompleteSpace.complete hc
  have ht : Tendsto F atTop (𝓝 Λ) := hΛ
  refine ⟨Λ,ht,?_⟩
  intro R hR U hU hb hin
  exact le_of_tendsto (ht.sub_const _).abs (happrox R hR U hU hb hin)

end Parabolic
