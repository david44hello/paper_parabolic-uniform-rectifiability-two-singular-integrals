-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {s A N a b r : ℝ} {μ : Measure (Point d)} {x : Point d}


theorem heatTest_par_reverse (s a b : ℝ) (e : Space d) (x q : Point d) :
    heatTest s a b e (par q x) =
      window a b (par q x) * inner ℝ (-e) (evenHeat s (par x q)) := by
  rw [heatTest, ← par_neg x q, evenHeat_neg, inner_neg_right, inner_neg_left]

theorem heatTest_eq_zero_outside_Ioc (ha : 0 < a) (hb : 0 < b) (s : ℝ)
    (e : Space d) (x q : Point d) (hq : gauge (par x q) ∉ Ioc a b) :
    heatTest s a b e (par q x) = 0 := by
  rw [gauge_par_comm] at hq
  rcases le_or_gt (gauge (par q x)) a with hl | hl
  · rw [heatTest, window_small ha b hl, zero_mul]
  · have hu := (lt_of_not_ge (fun h => hq ⟨hl,h⟩)).le
    rw [heatTest, window_large a hb hu, zero_mul]

/-- A single endpoint band has bounded cost, including its outer sphere. -/
private def bandCost (s r : ℝ) (e : Space d) (x : Point d) : Point d → ℝ :=
  {q | gauge (par x q) ∈ Icc r (2*r)}.indicator
    (fun _ => ‖e‖ * (heatSizeConst s * r ^ (-s)))

private theorem bandCost_nonneg (s : ℝ) (hr : 0 < r) (e : Space d) (x q : Point d) :
    0 ≤ bandCost s r e x q := by
  have := heatSizeConst_nonneg s
  exact indicator_nonneg (fun _ _ => by positivity) _

private theorem bandCost_integral (hA : 0 < A)
    (hg : ∀ R : ℝ, 0 < R → μ (ball par x R) ≤ ENNReal.ofReal (A * R ^ s))
    (hr : 0 < r) (e : Space d) :
    Integrable (bandCost s r e x) μ ∧
    (∫ q, bandCost s r e x q ∂μ) ≤ heatSizeConst s * A * 3 ^ s * ‖e‖ := by
  let U := {q | gauge (par x q) ∈ Icc r (2*r)}
  have hm : MeasurableSet U :=
    measurableSet_gauge_mem par_homogeneous.continuous.measurable measurableSet_Icc x
  have hsub : U ⊆ ball par x (3*r) := by
    intro q hq
    exact lt_of_le_of_lt hq.2 (by linarith : 2*r < 3*r)
  have hu := (measure_mono hsub).trans (hg _ (by positivity))
  have hreal : μ.real U ≤ A * (3*r)^s :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hc := heatSizeConst_nonneg s
  unfold bandCost
  constructor
  · exact (integrable_indicator_iff hm).mpr
      (integrableOn_const (hu.trans_lt ENNReal.ofReal_lt_top).ne)
  · rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ ‖e‖ *
      (heatSizeConst s * r ^ (-s)))).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr.le, Real.rpow_neg hr.le]
    have hpos := Real.rpow_pos_of_pos hr s
    exact le_of_eq (by field_simp)

private theorem heatTest_error_pointwise (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (e : Space d) (x q : Point d) (hq : gauge (par x q) ∈ Ioc a b) :
    |heatTest s a b e (par q x) - inner ℝ (-e) (evenHeat s (par x q))| ≤
      bandCost s a e x q + bandCost s (b/2) e x q := by
  rw [heatTest_par_reverse]
  have hw := window_range a b (par q x)
  have hdiff (t : ℝ) : |window a b (par q x) * t - t| ≤ |t| := by
    rw [← sub_one_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hw.2), neg_sub]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hw.1)
  have hband {r : ℝ} (hr : 0 < r) (h : gauge (par x q) ∈ Icc r (2*r)) :
      |inner ℝ (-e) (evenHeat s (par x q))| ≤ bandCost s r e x q := by
    have hm : q ∈ {z | gauge (par x z) ∈ Icc r (2*r)} := h
    rw [bandCost, indicator_of_mem hm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_evenHeat_le_of_le_gauge hs hr h.1) (norm_nonneg _)
  rcases le_or_gt (gauge (par x q)) (2*a) with hl | hl
  · exact (hdiff _).trans ((hband ha ⟨hq.1.le,hl⟩).trans
      (le_add_of_nonneg_right (bandCost_nonneg s (half_pos hb) e x q)))
  rcases le_or_gt (b/2) (gauge (par x q)) with hu | hu
  · exact (hdiff _).trans ((hband (half_pos hb) ⟨hu,by linarith [hq.2]⟩).trans
      (le_add_of_nonneg_left (bandCost_nonneg s ha e x q)))
  have hw1 : window a b (par q x) = 1 := by
    apply window_middle ha hb <;> rw [gauge_par_comm q x] <;> linarith
  rw [hw1, one_mul, sub_self, abs_zero]
  exact add_nonneg (bandCost_nonneg s ha e x q) (bandCost_nonneg s (half_pos hb) e x q)

/-- Smooth and raw annular tests differ only by the two endpoint bands.
The upper endpoint b is retained in the raw integral. -/
theorem heatTest_sub_Ioc (hs : 0 < s) (hA : 0 < A)
    (hg : ∀ R : ℝ, 0 < R → μ (ball par x R) ≤ ENNReal.ofReal (A * R ^ s))
    (ha : 0 < a) (hab : a < b)
    (hi : IntegrableOn (fun q => evenHeat s (par x q))
      {q | gauge (par x q) ∈ Ioc a b} μ) (e : Space d) :
    |(∫ q, heatTest s a b e (par q x) ∂μ) -
      inner ℝ (-e) (∫ q in {q | gauge (par x q) ∈ Ioc a b}, evenHeat s (par x q) ∂μ)| ≤
        (2 * heatSizeConst s * A * 3 ^ s) * ‖e‖ := by
  let S := {q | gauge (par x q) ∈ Ioc a b}
  let ν := μ.restrict S
  let T := fun q => heatTest s a b e (par q x)
  let F := fun q => inner ℝ (-e) (evenHeat s (par x q))
  have hb := ha.trans hab
  have hm : MeasurableSet S :=
    measurableSet_gauge_mem par_homogeneous.continuous.measurable measurableSet_Ioc x
  have hF : Integrable F ν := Integrable.const_inner (-e) hi
  have hT : Integrable T ν := by
    have hc : Continuous (fun q => window a b (par q x)) := by
      have hq : Continuous (fun q => gauge (par q x)) :=
        continuous_gauge.comp (continuous_id.sub continuous_const)
      have hχ := contDiff_χ.continuous
      exact (hχ.comp (hq.div_const _)).mul (hχ.comp
        (continuous_const.sub ((continuous_const.mul hq).div_const _)))
    have ht : T = fun q => window a b (par q x) * F q := funext (heatTest_par_reverse s a b e x)
    refine hF.mono (by rw [ht]; exact hc.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
    have hw := window_range a b (par q x)
    unfold T F
    rw [heatTest_par_reverse, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hw.2
  have he : (∫ q, T q ∂μ) = ∫ q, T q ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := μ) (s := S) (f := T) (heatTest_eq_zero_outside_Ioc ha hb s e x)).symm
  have hi' : Integrable (fun q => evenHeat s (par x q)) ν := hi
  have hg' (R : ℝ) (hR : 0 < R) : ν (ball par x R) ≤ ENNReal.ofReal (A * R ^ s) :=
    (Measure.restrict_le_self _).trans (hg R hR)
  obtain ⟨hi₁,hb₁⟩ := bandCost_integral hA hg' ha e
  obtain ⟨hi₂,hb₂⟩ := bandCost_integral hA hg' (half_pos hb) e
  change |(∫ q, T q ∂μ) - inner ℝ (-e) (∫ q, evenHeat s (par x q) ∂ν)| ≤ _
  rw [he, ← integral_inner hi' (-e)]
  change |(∫ q, T q ∂ν) - ∫ q, F q ∂ν| ≤ _
  rw [← integral_sub hT hF, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi₁.add hi₂) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hm] with q hq
    exact heatTest_error_pointwise hs ha hb e x q hq
  · simp only [Pi.add_apply]
    rw [integral_add hi₁ hi₂]
    exact (add_le_add hb₁ hb₂).trans (le_of_eq (by ring))

/-- Truncated window control at every center with a uniform raw Ioc bound.
The constant depends only on the growth data and N. -/
theorem heatTest_bound_of_Ioc (hs : 0 < s) (hA : 0 < A)
    (hg : ∀ x R, 0 < R → μ (ball par x R) ≤ ENNReal.ofReal (A * R ^ s)) (N : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Point d,
      (∀ a b : ℝ, 0 < a → a < b → b ≤ 1/2 →
        IntegrableOn (fun q => evenHeat s (par x q)) {q | gauge (par x q) ∈ Ioc a b} μ ∧
        ‖∫ q in {q | gauge (par x q) ∈ Ioc a b}, evenHeat s (par x q) ∂μ‖ ≤ N) →
      ∀ a b : ℝ, 0 < a → a < b → b ≤ 1/2 → ∀ e : Space d,
        |∫ q, heatTest s a b e (par q x) ∂μ| ≤ D * ‖e‖ := by
  have hc := heatSizeConst_nonneg s
  refine ⟨2 * heatSizeConst s * A * 3 ^ s + max N 1,by positivity,?_⟩
  intro x hx a b ha hab hb e
  obtain ⟨hi,hn⟩ := hx a b ha hab hb
  have he := heatTest_sub_Ioc hs hA (hg x) ha hab hi e
  let v := ∫ q in {q | gauge (par x q) ∈ Ioc a b}, evenHeat s (par x q) ∂μ
  have hv : |inner ℝ (-e) v| ≤ max N 1 * ‖e‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hn.trans (le_max_left _ _)) (norm_nonneg _)
  rw [add_mul]
  refine le_trans ?_ (add_le_add he hv)
  simpa only [sub_zero] using
    abs_sub_le (∫ q, heatTest s a b e (par q x) ∂μ) (inner ℝ (-e) v) 0

end Parabolic
