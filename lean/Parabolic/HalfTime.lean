-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CornerProduct
public import Parabolic.Contact
public import Parabolic.AxisModel

@[expose] public section
open MeasureTheory Set GeometricMeasureTheory
open scoped ENNReal
noncomputable section
namespace Parabolic

namespace HalfTime

private def timePoint (t : ℝ) : Point 0 := (0, t)

private theorem continuous_timePoint : Continuous timePoint :=
  continuous_const.prodMk continuous_id

private theorem timePoint_snd (p : Point 0) : timePoint p.2 = p := by
  exact Prod.ext (Subsingleton.elim _ _) rfl

private theorem time_gauge (t u : ℝ) :
    gauge (par (timePoint t) (timePoint u)) = 2 * Real.sqrt |t - u| := by
  have he : par (timePoint t) (timePoint u) = ((0 : Space 0), t - u) :=
    Prod.ext (sub_self (0 : Space 0)) rfl
  rw [he]
  simp only [gauge, norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_add]
  have hsq : (16 : ℝ) * (t - u) ^ 2 = (4 * |t - u|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num]

private theorem time_ball (γ : Measure ℝ) (t r : ℝ) :
    (γ.map timePoint) (ball par (timePoint t) r) =
      γ {u | 2 * Real.sqrt |t - u| < r} := by
  have hm : MeasurableSet (ball par (timePoint t) r) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _
  rw [Measure.map_apply continuous_timePoint.measurable hm]
  apply congrArg γ
  ext u
  change gauge (par (timePoint t) (timePoint u)) < r ↔ _
  rw [time_gauge]
  rfl

private theorem time_ball_eq_metric (t : ℝ) {r : ℝ} (hr : 0 < r) :
    {u | 2 * Real.sqrt |t - u| < r} = Metric.ball t ((r / 2) ^ 2) := by
  ext u
  rw [Metric.mem_ball', Real.dist_eq, ← Real.sqrt_lt' (half_pos hr)]
  change 2 * Real.sqrt |t - u| < r ↔ Real.sqrt |t - u| < r / 2
  constructor <;> intro h <;> linarith

private theorem timePoint_support {γ : Measure ℝ} {t : ℝ} (ht : t ∈ γ.support) :
    timePoint t ∈ (γ.map timePoint).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  exact ((Measure.mem_support_iff_forall _).mp ht _
    (continuous_timePoint.continuousAt.preimage_mem_nhds hS)).trans_le
      (Measure.le_map_apply continuous_timePoint.measurable.aemeasurable S)

private theorem quarter_support {t : ℝ} (ht : t ∈ symmetricCantorSet (1 / 4)) :
    t ∈ (cantorMeasure (1 / 4)).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hS
  have hr' : 0 < min r 1 := lt_min hr zero_lt_one
  have h := rpow_le_two_mul_cantorMeasure_ball (by norm_num) (by norm_num) ht hr'
    (min_le_right _ _)
  have hp : 0 < 2 * cantorMeasure (1 / 4) (Metric.ball t (min r 1)) :=
    lt_of_lt_of_le (by positivity) h
  refine lt_of_lt_of_le ?_ (measure_mono ((Metric.ball_subset_ball (min_le_left r 1)).trans hsub))
  apply pos_iff_ne_zero.mpr
  intro he
  rw [he, mul_zero] at hp
  exact lt_irrefl _ hp

private theorem quarter_member {p : Point 0}
    (hp : p ∈ ((cantorMeasure (1 / 4)).map timePoint).support) :
    p.2 ∈ symmetricCantorSet (1 / 4) := by
  have hc : IsClosed (Prod.snd ⁻¹' symmetricCantorSet (1 / 4) : Set (Point 0)) :=
    (isClosed_symmetricCantorSet (by norm_num)).preimage continuous_snd
  refine Measure.support_subset_of_isClosed hc ?_ hp
  apply (ae_map_iff continuous_timePoint.measurable.aemeasurable hc.measurableSet).mpr
  exact cantorMeasure_compl_symmetricCantorSet (by norm_num) (by norm_num)

private theorem quarter_diameter {r : ℝ}
    (hr : Below par ((cantorMeasure (1 / 4)).map timePoint) r) : r ≤ 2 := by
  obtain ⟨p, hp, q, hq, h⟩ := hr
  obtain ⟨hp₀, hp₁⟩ := symmetricCantorSet_subset_Icc _ (quarter_member hp)
  obtain ⟨hq₀, hq₁⟩ := symmetricCantorSet_subset_Icc _ (quarter_member hq)
  have hd : |p.2 - q.2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_one] at hs
  have hg := time_gauge p.2 q.2
  rw [timePoint_snd, timePoint_snd] at hg
  linarith

/-- At parabolic radius r the Euclidean time radius is (r/2)², so its
half power is exactly r/2. -/
private theorem quarter_bounds {t r : ℝ} (ht : t ∈ symmetricCantorSet (1 / 4))
    (hr : 0 < r) (hr₂ : r ≤ 2) :
    ENNReal.ofReal (r / 4) ≤ cantorMeasure (1 / 4) (Metric.ball t ((r / 2) ^ 2)) ∧
    cantorMeasure (1 / 4) (Metric.ball t ((r / 2) ^ 2)) ≤ ENNReal.ofReal (4 * r) := by
  have hr' := sq_pos_of_pos (half_pos hr)
  have hr₁ : (r / 2) ^ 2 ≤ 1 :=
    pow_le_one₀ (half_pos hr).le (by linarith)
  have he : ENNReal.ofReal ((r / 2) ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (r / 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hr'.le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (half_pos hr).le]
  have hl := rpow_le_two_mul_cantorMeasure_ball (by norm_num) (by norm_num) ht hr' hr₁
  have hu := cantorMeasure_ball_le (a := 1 / 4) (by norm_num) (by norm_num) t hr'
  rw [log_two_div_log_inv_one_fourth, he] at hl hu
  constructor
  · apply (ENNReal.mul_le_mul_iff_right
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * (r / 4) = r / 2 by ring, ENNReal.ofReal_ofNat]
    exact hl
  · have hc : (2 / (1 - 2 * (1 / 4 : ℝ))) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [hc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hu
    exact hu.trans (ENNReal.ofReal_le_ofReal (by linarith))

private theorem quarter_adr :
    ADR par 1 4 ((cantorMeasure (1 / 4)).map timePoint) := by
  refine ⟨inferInstance, ?_, by norm_num, ?_⟩
  · refine ⟨timePoint 0, timePoint_support (quarter_support (zero_mem_symmetricCantorSet _)),
      timePoint 1, timePoint_support (quarter_support (one_mem_symmetricCantorSet _)), ?_⟩
    rw [time_gauge]
    norm_num
  · intro p hp r hr hD
    rw [Real.rpow_one, ← timePoint_snd p, time_ball, time_ball_eq_metric _ hr]
    exact quarter_bounds (quarter_member hp) hr (quarter_diameter hD)

end HalfTime

open HalfTime in
/-- A tangent of the middle-half Cantor measure supplies a nonzero regular
time measure with linear growth in the parabolic metric at every scale. -/
theorem half_time_exists :
    ∃ (γ : Measure ℝ) (C : ℝ), γ.Regular ∧ γ ≠ 0 ∧ 0 < C ∧
      ∀ t ∈ γ.support, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (r / C) ≤ γ {u | 2 * Real.sqrt |t - u| < r} ∧
        γ {u | 2 * Real.sqrt |t - u| < r} ≤ ENNReal.ofReal (C * r) := by
  have hzero := timePoint_support (quarter_support (zero_mem_symmetricCantorSet (1 / 4)))
  obtain ⟨ν, htangent⟩ := quarter_adr.exists_tangent zero_lt_one hzero
  obtain ⟨hν, hz, hglobal⟩ := htangent.growth quarter_adr zero_lt_one
  let γ := ν.map Prod.snd
  have hmap : γ.map timePoint = ν := by
    unfold γ
    rw [Measure.map_map continuous_timePoint.measurable measurable_snd,
      show timePoint ∘ Prod.snd = (id : Point 0 → Point 0) from funext timePoint_snd,
      Measure.map_id]
  refine ⟨γ, 4, axis_time_regular hν.regular (fun _ _ => Subsingleton.elim _ _),
    (Measure.map_ne_zero_iff measurable_snd.aemeasurable).mpr
      (Measure.nonempty_support_iff.mp ⟨0, hz⟩), by norm_num, ?_⟩
  intro t ht r hr
  have hm := timePoint_support ht
  rw [hmap] at hm
  rw [← time_ball γ t r, hmap]
  simpa only [Real.rpow_one] using hν.bounds (timePoint t) hm r hr (hglobal r)

end Parabolic
