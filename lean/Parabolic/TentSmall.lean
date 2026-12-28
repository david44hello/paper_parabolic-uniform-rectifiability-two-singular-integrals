-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeTent

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.TimeTent

variable {w : ℝ} {ν : Measure ℝ}

private def centers (w : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-(5 / w)⌉ ⌊5 / w⌋

private theorem mem_centers (hw : 0 < w) (j : ℤ) :
    j ∈ centers w ↔ |(j : ℝ) * w| ≤ 5 := by
  rw [centers, Finset.mem_Icc, Int.ceil_le, Int.le_floor, ← abs_le, le_div_iff₀ hw,
    abs_mul, abs_of_pos hw]

private theorem center_dist (hw : 0 < w) (j : ℤ) (t : ℝ) :
    dist t ((j : ℝ) * w) = |t / w - (j : ℝ)| * w := by
  rw [Real.dist_eq, show t - (j : ℝ) * w = (t / w - (j : ℝ)) * w by
    rw [sub_mul, div_mul_cancel₀ _ hw.ne'], abs_mul, abs_of_pos hw]

private theorem near_mem_centers (hw : 0 < w) (hw1 : w ≤ 1) {j : ℤ} {t : ℝ}
    (ht : |t| ≤ 4) (hj : |t / w - (j : ℝ)| ≤ 1) : j ∈ centers w := by
  have hd : dist t ((j : ℝ) * w) ≤ w := by
    rw [center_dist hw]
    exact mul_le_of_le_one_left hw.le hj
  rw [Real.dist_eq, abs_le] at hd
  rw [abs_le] at ht
  rw [mem_centers hw, abs_le]
  constructor <;> linarith

private theorem mass_nonnegative (ν : Measure ℝ) (w : ℝ) (j : ℤ) : 0 ≤ mass ν w j :=
  integral_nonneg fun _ => le_max_right _ _

private theorem total_finite_sum (hs : ∀ᵐ t ∂ν, |t| ≤ 4) (hw : 0 < w) (hw1 : w ≤ 1) :
    total ν w = ∑ j ∈ centers w, entropy w (mass ν w j) := by
  apply tsum_eq_sum
  intro j hj
  have he : hat w j =ᵐ[ν] fun _ => 0 := by
    filter_upwards [hs] with t ht
    have hfar : 1 < |t / w - (j : ℝ)| :=
      lt_of_not_ge fun h => hj (near_mem_centers hw hw1 ht h)
    exact max_eq_right (sub_nonpos.mpr hfar.le)
  rw [mass, integral_congr_ae he, integral_zero, entropy, zero_mul]

private def cell (w : ℝ) (j : ℤ) : Set ℝ := Metric.ball ((j : ℝ) * w) (w / 2)

private theorem disjoint_cells (hw : 0 < w) (J : Finset ℤ) :
    (J : Set ℤ).PairwiseDisjoint (cell w) := by
  intro i _ j _ hij
  have hsep : w ≤ dist ((i : ℝ) * w) ((j : ℝ) * w) := by
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have hpos : 0 < |i - j| := abs_pos.mpr (sub_ne_zero.mpr hij)
      exact_mod_cast (show (1 : ℤ) ≤ |i - j| by omega)
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hw]
    exact le_mul_of_one_le_left hw.le h1
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  have hi' : dist ((i : ℝ) * w) t < w / 2 := (dist_comm _ _).trans_lt (Metric.mem_ball.mp hi)
  have hj' : dist t ((j : ℝ) * w) < w / 2 := Metric.mem_ball.mp hj
  exact hsep.not_gt ((dist_triangle _ t _).trans_lt
    ((add_lt_add hi' hj').trans_eq (add_halves w)))

private theorem widths_le (hw : 0 < w) (J : Finset ℤ) {U : Set ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hu : volume U ≤ ENNReal.ofReal δ)
    (hsub : ∀ j ∈ J, cell w j ⊆ U) : (∑ _j ∈ J, w) ≤ δ := by
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw.le)]
  calc
    _ = ∑ j ∈ J, volume (cell w j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [cell, Real.volume_ball, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = volume (⋃ j ∈ J, cell w j) :=
      (measure_biUnion_finset (disjoint_cells hw J) (fun _ _ => measurableSet_ball)).symm
    _ ≤ _ := (measure_mono (iUnion₂_subset hsub)).trans hu

private theorem centers_width (hw : 0 < w) (hw1 : w ≤ 1) :
    (∑ _j ∈ centers w, w) ≤ 12 := by
  refine widths_le hw _ (U := Icc (-6) 6) (by norm_num) (by norm_num [Real.volume_Icc]) ?_
  intro j hj t ht
  have hj' := (mem_centers hw j).mp hj
  have hd : |t - (j : ℝ) * w| < w / 2 := by
    rw [← Real.dist_eq]
    exact Metric.mem_ball.mp ht
  rw [abs_le] at hj'
  rw [abs_lt] at hd
  constructor <;> linarith

/-- The logarithm inequality at x/(w exp L) bounds the mass of any
selected indices. At L = 0 it also controls negative entropy. -/
private theorem entropy_tilt (L : ℝ) (hw : 0 < w) {x : ℝ} (hx : 0 ≤ x) :
    L * x ≤ entropy w x + Real.exp L * w := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [entropy, mul_zero, zero_mul, zero_add]
    positivity
  have h := mul_le_mul_of_nonneg_left
    (Real.neg_inv_le_log (show 0 ≤ x / (w * Real.exp L) by positivity)) hx.le
  rw [inv_div, mul_neg, mul_div_cancel₀ _ hx.ne', div_mul_eq_div_div,
    Real.log_div (by positivity) (by positivity), Real.log_exp] at h
  unfold entropy
  linarith

/-- The full entropy controls the mass on a subfamily in terms of its
total width. The loss of 12 bounds all discarded negative terms. -/
private theorem selected_mass (hs : ∀ᵐ t ∂ν, |t| ≤ 4) (hw : 0 < w) (hw1 : w ≤ 1)
    {B : ℝ} (hb : total ν w ≤ B) (L : ℝ) {J : Finset ℤ} (hJ : J ⊆ centers w) :
    L * (∑ j ∈ J, mass ν w j) ≤ B + 12 + Real.exp L * ∑ _j ∈ J, w := by
  have hn (j : ℤ) : 0 ≤ entropy w (mass ν w j) + w := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      entropy_tilt 0 hw (mass_nonnegative ν w j)
  have he : (∑ j ∈ J, entropy w (mass ν w j)) ≤ B + 12 := by
    calc
      _ ≤ ∑ j ∈ J, (entropy w (mass ν w j) + w) :=
        Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right hw.le
      _ ≤ ∑ j ∈ centers w, (entropy w (mass ν w j) + w) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => hn j)
      _ ≤ B + 12 := by
        rw [Finset.sum_add_distrib, ← total_finite_sum hs hw hw1]
        exact add_le_add hb (centers_width hw hw1)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j (_ : j ∈ J) =>
    entropy_tilt L hw (mass_nonnegative ν w j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  exact add_le_add_left he _

private theorem hat_integrable [IsFiniteMeasure ν] (w : ℝ) (j : ℤ) :
    Integrable (hat w j) ν := by
  have hc : Continuous (hat w j) := by unfold hat; fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hn : 0 ≤ hat w j t := le_max_right _ _
  rw [Real.norm_of_nonneg hn]
  exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

/-- Rounding includes midpoint ties. The open half-width cell of the
rounded center lies inside the prescribed neighborhood. -/
private theorem compact_mass [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4)
    {K U : Set ℝ} (hK : IsCompact K) {r : ℝ} (hr : Metric.cthickening r K ⊆ U)
    (hw : 0 < w) (hw1 : w ≤ 1) (hwr : w ≤ r) :
    ∃ J : Finset ℤ, J ⊆ centers w ∧ (∀ j ∈ J, cell w j ⊆ U) ∧
      ν.real K ≤ 2 * ∑ j ∈ J, mass ν w j := by
  classical
  let J := (centers w).filter fun j => cell w j ⊆ U
  refine ⟨J, Finset.filter_subset _ _, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
  have hi (j : ℤ) (_ : j ∈ J) : Integrable (hat w j) ν := hat_integrable _ _
  have hn (j : ℤ) (t : ℝ) : 0 ≤ hat w j t := le_max_right _ _
  calc
    _ = ∫ t, K.indicator (1 : ℝ → ℝ) t ∂ν := (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ t, 2 * (∑ j ∈ J, hat w j t) ∂ν := by
      apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
        ((integrable_finsetSum J hi).const_mul 2)
      filter_upwards [hs] with t ht
      by_cases htk : t ∈ K
      · rw [indicator_of_mem htk]
        let j := round (t / w)
        have hj : |t / w - (j : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hjJ : j ∈ J := by
          refine Finset.mem_filter.mpr
            ⟨near_mem_centers hw hw1 ht (hj.trans (by norm_num)), ?_⟩
          intro y hy
          apply hr
          apply Metric.closedBall_subset_cthickening htk
          rw [Metric.mem_closedBall]
          have hy' : dist y ((j : ℝ) * w) < w / 2 := Metric.mem_ball.mp hy
          have hd : dist ((j : ℝ) * w) t ≤ w / 2 := by
            rw [dist_comm, center_dist hw]
            linarith only [mul_le_mul_of_nonneg_right hj hw.le]
          exact (dist_triangle y ((j : ℝ) * w) t).trans (by linarith)
        have hh : 1 / 2 ≤ hat w j t := le_max_of_le_left (by linarith)
        have hsum := hh.trans (Finset.single_le_sum (f := fun i => hat w i t)
          (fun i _ => hn i t) hjJ)
        linarith
      · rw [indicator_of_notMem htk]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hn j t)
    _ = 2 * ∑ j ∈ J, mass ν w j := by
      rw [integral_const_mul, integral_finsetSum J hi]
      rfl

/-- A dyadic entropy bound gives one small-set threshold for all finite
measures concentrated on the time interval [-4,4]. -/
theorem entropy_small_set (B : ℝ) (hB : 0 < B) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∀ᵐ t ∂ν, |t| ≤ 4) → (∀ n : ℕ, total ν ((1 / 2 : ℝ) ^ n) ≤ B) →
      ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal δ → ν U ≤ ENNReal.ofReal η := by
  let L := 4 * (B + 12) / η
  let δ := (B + 12) / Real.exp L
  have hL : 0 < L := by unfold L; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro ν _ hs hb U ho hu
  rw [ho.measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open ho hKU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  let w := (1 / 2 : ℝ) ^ n
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨J, hJ, hJU, hm⟩ := compact_mass hs hK hsub hw hw1 hn.le
  have hwidth := widths_le hw J hδ.le hu hJU
  have hmass := (selected_mass hs hw hw1 (hb n) L hJ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwidth (Real.exp_pos L).le))
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν K)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L * (2 * ∑ j ∈ J, mass ν w j) := mul_le_mul_of_nonneg_left hm hL.le
    _ = 2 * (L * ∑ j ∈ J, mass ν w j) := mul_left_comm _ _ _
    _ ≤ 2 * (B + 12 + Real.exp L * δ) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = L * η := by
      unfold δ
      rw [mul_div_cancel₀ _ (Real.exp_pos L).ne']
      unfold L
      rw [div_mul_cancel₀ _ hη.ne']
      ring

end Parabolic.TimeTent
