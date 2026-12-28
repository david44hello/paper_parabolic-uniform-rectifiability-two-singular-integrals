-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Starting inside the open set, enlarge by nine until the mass bound first holds. -/
private theorem time_good_scale {a A R : ℝ} (ha₁ : a ≤ 1)
    (hA : 0 < A) (hAa : A * a = 10) (hR : 0 < R)
    {U : Set ℝ} (hU : IsOpen U) (hsmall : volume U ≤ ENNReal.ofReal (R ^ 2 / A))
    (t : ℝ) (ht : t ∈ U) :
    ∃ h : ℝ, 0 < h ∧ 9 * h < R ^ 2 ∧
      ENNReal.ofReal (a * h) ≤ volume (U ∩ Metric.ball t h) ∧
      volume (U ∩ Metric.ball t (9 * h)) ≤ ENNReal.ofReal (a * (9 * h)) := by
  let good (h : ℝ) := ENNReal.ofReal (a * h) < volume (U ∩ Metric.ball t h)
  have bound (h : ℝ) (hh : good h) : 10 * h < R ^ 2 := by
    have hl : ENNReal.ofReal (a * h) < ENNReal.ofReal (R ^ 2 / A) :=
      lt_of_lt_of_le hh ((measure_mono inter_subset_left).trans hsmall)
    have hb := (lt_div_iff₀ hA).mp ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hl)
    rwa [mul_comm _ A, ← mul_assoc, hAa] at hb
  obtain ⟨b, hb, hsub⟩ := Metric.isOpen_iff.mp hU t ht
  have hstart : good b := by
    unfold good
    rw [inter_eq_self_of_subset_right hsub, Real.volume_ball]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (mul_lt_mul_of_pos_right (ha₁.trans_lt one_lt_two) hb)
  have hex : ∃ h : ℝ, 0 < h ∧ good h ∧ ¬ good (9 * h) := by
    by_contra hnone
    have hall (n : ℕ) : good (9 ^ n * b) := by
      induction n with
      | zero => simpa using hstart
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact of_not_not fun hn => hnone ⟨9 ^ n * b, by positivity, ih, hn⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R ^ 2 / b) (by norm_num : (1 : ℝ) < 9)
    have hgt := (div_lt_iff₀ hb).mp hn
    nlinarith [bound _ (hall n)]
  obtain ⟨h, hh, hgood, hstop⟩ := hex
  exact ⟨h, hh, by linarith [bound h hgood], le_of_lt hgood, le_of_not_gt hstop⟩

/-- Bound the volume of a fivefold Vitali cover by summing over disjoint intervals. -/
private theorem time_vitali_cover {a A B : ℝ} (hA : 0 < A) (hAa : A * a = 10)
    {U : Set ℝ} (hU : IsOpen U) (h : ℝ → ℝ) (hh : ∀ t ∈ U, 0 < h t)
    (hb : ∀ t ∈ U, h t ≤ B)
    (hm : ∀ t ∈ U, ENNReal.ofReal (a * h t) ≤ volume (U ∩ Metric.ball t (h t))) :
    ∃ O : Set ℝ, IsOpen O ∧ volume O ≤ ENNReal.ofReal A * volume U ∧
      ∀ t ∈ U, Metric.ball t (h t) ⊆ O := by
  obtain ⟨S, hS, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    U (fun t => t) h B hb 5 (by norm_num)
  have hcount : S.Countable := hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun t ht => ⟨t, Metric.mem_ball_self (hh t (hS ht))⟩)
  let D (t : ℝ) := U ∩ Metric.ball t (h t)
  let E (t : ℝ) := Metric.ball t (5 * h t)
  have hdis : S.PairwiseDisjoint D := hd.mono fun _ => inter_subset_right
  have hsum : (∑' t : S, volume (D t)) ≤ volume U := by
    rw [← measure_biUnion hcount hdis
      (fun _ _ => hU.measurableSet.inter Metric.isOpen_ball.measurableSet)]
    exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  have hcost (t : S) : volume (E t) ≤ ENNReal.ofReal A * volume (D t) := by
    calc
      volume (E t) = ENNReal.ofReal A * ENNReal.ofReal (a * h t) := by
        unfold E
        rw [Real.volume_ball, ← ENNReal.ofReal_mul hA.le, ← mul_assoc A, hAa]
        ring_nf
      _ ≤ _ := mul_le_mul_right (hm t (hS t.property)) _
  refine ⟨⋃ t ∈ S, E t, isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball,
    ?_, ?_⟩
  · refine (measure_biUnion_le volume hcount E).trans ?_
    refine (tsum_le_tsum hcost).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _
  · intro t ht
    obtain ⟨u, hu, htu⟩ := hc t ht
    exact htu.trans (subset_iUnion₂ (s := fun u (_ : u ∈ S) => E u) u hu)

/-- A small open set of times admits an open enlargement of controlled volume
and a parabolic scale at every one of its points. The constant is `10 / min δ 1`
since an interval of radius `5 * h` has length `10 * h`. -/
theorem enlarge_time {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 1 < A ∧ ∀ R : ℝ, 0 < R → ∀ U : Set ℝ, IsOpen U →
      volume U ≤ ENNReal.ofReal (R ^ 2 / A) →
      ∃ O : Set ℝ, IsOpen O ∧ volume O ≤ ENNReal.ofReal A * volume U ∧
        ∀ t ∈ U, ∃ r : ℝ, 0 < r ∧ 3 * r < R ∧ Metric.ball t (r ^ 2) ⊆ O ∧
          volume (U ∩ Metric.ball t (9 * r ^ 2)) ≤ ENNReal.ofReal (δ * (3 * r) ^ 2) := by
  let a := min δ 1
  have ha : 0 < a := lt_min hδ one_pos
  have ha₁ : a ≤ 1 := min_le_right _ _
  let A := 10 / a
  have hA : 1 < A := (lt_div_iff₀ ha).mpr (by linarith)
  have hAa : A * a = 10 := div_mul_cancel₀ _ ha.ne'
  refine ⟨A, hA, ?_⟩
  intro R hR U hU hsmall
  have hA₀ := zero_lt_one.trans hA
  choose! h hh hsize hm hstop using time_good_scale ha₁ hA₀ hAa hR hU hsmall
  have hb : ∀ t ∈ U, h t ≤ R ^ 2 := by
    intro t ht
    linarith [hsize t ht, hh t ht]
  obtain ⟨O, hO, hvol, hcov⟩ := time_vitali_cover hA₀ hAa hU h hh hb hm
  refine ⟨O, hO, hvol, ?_⟩
  intro t ht
  have hp := hh t ht
  have hs := Real.sq_sqrt hp.le
  refine ⟨Real.sqrt (h t), Real.sqrt_pos.mpr hp, ?_, ?_, ?_⟩
  · nlinarith [hsize t ht]
  · rw [hs]
    exact hcov t ht
  · rw [mul_pow 3, hs, show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact (hstop t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left δ 1) (by positivity)))

end Parabolic
