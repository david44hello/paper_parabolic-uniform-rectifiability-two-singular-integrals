-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

private theorem gauge_nonneg (z : Point d) : 0 ≤ gauge z :=
  (norm_nonneg z.1).trans (spatial_le_gauge z)

private theorem ball_sqrt_subset_box (x : Space d) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ball par (x, t) (Real.sqrt h) ⊆ Metric.ball x (Real.sqrt h) ×ˢ Ioo (t - h) (t + h) := by
  intro q hq
  have hq' : gauge (par (x, t) q) < Real.sqrt h := hq
  have hfst : (par (x, t) q).1 = x - q.1 := rfl
  have hsnd : (par (x, t) q).2 = t - q.2 := rfl
  refine Set.mem_prod.mpr ⟨?_, ?_⟩
  · rw [Metric.mem_ball', dist_eq_norm, ← hfst]
    exact (spatial_le_gauge (par (x, t) q)).trans_lt hq'
  · have h4 : gauge (par (x, t) q) ^ 4 < Real.sqrt h ^ 4 :=
      pow_lt_pow_left₀ hq' (gauge_nonneg _) (by norm_num)
    have hsqrt4 : Real.sqrt h ^ 4 = h ^ 2 := by
      calc Real.sqrt h ^ 4 = (Real.sqrt h ^ 2) ^ 2 := by ring
        _ = h ^ 2 := by rw [Real.sq_sqrt hh.le]
    rw [gauge_fourth, hfst, hsnd, hsqrt4] at h4
    have hnorm4 : 0 ≤ ‖x - q.1‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have hsq : (t - q.2) ^ 2 < h ^ 2 := by
      linarith [sq_nonneg (t - q.2)]
    obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' hsq hh.le
    exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩

private theorem box_subset_ball_four_sqrt (x : Space d) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    Metric.ball x (Real.sqrt h) ×ˢ Ioo (t - h) (t + h) ⊆ ball par (x, t) (4 * Real.sqrt h) := by
  intro q hq
  rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
  rw [Metric.mem_ball', dist_eq_norm] at hq1
  rcases Set.mem_Ioo.mp hq2 with ⟨ht1, ht2⟩
  have hfst : (par (x, t) q).1 = x - q.1 := rfl
  have hsnd : (par (x, t) q).2 = t - q.2 := rfl
  have hx4 : ‖x - q.1‖ ^ 4 < h ^ 2 := by
    calc ‖x - q.1‖ ^ 4 < Real.sqrt h ^ 4 :=
          pow_lt_pow_left₀ hq1 (norm_nonneg _) (by norm_num)
      _ = (Real.sqrt h ^ 2) ^ 2 := by ring
      _ = h ^ 2 := by rw [Real.sq_sqrt hh.le]
  have ht_sq : (t - q.2) ^ 2 < h ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  have h4sqrt : (4 * Real.sqrt h) ^ 4 = 256 * h ^ 2 := by
    calc (4 * Real.sqrt h) ^ 4 = 256 * (Real.sqrt h ^ 2) ^ 2 := by ring
      _ = 256 * h ^ 2 := by rw [Real.sq_sqrt hh.le]
  have hg4 : gauge (par (x, t) q) ^ 4 < (4 * Real.sqrt h) ^ 4 := by
    rw [gauge_fourth, hfst, hsnd, h4sqrt]
    linarith [sq_nonneg h]
  change gauge (par (x, t) q) < 4 * Real.sqrt h
  exact (pow_lt_pow_iff_left₀ (gauge_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg h)) (by norm_num : (4 : ℕ) ≠ 0)).mp hg4

private theorem four_mul_sqrt_lt {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (hhR : h < R ^ 2 / 16) :
    4 * Real.sqrt h < R := by
  have hsq : (4 * Real.sqrt h) ^ 2 < R ^ 2 := by
    calc (4 * Real.sqrt h) ^ 2 = 16 * Real.sqrt h ^ 2 := by ring
      _ = 16 * h := by rw [Real.sq_sqrt hh.le]
      _ < R ^ 2 := by linarith
  exact (pow_lt_pow_iff_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
    hR.le (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

private theorem sqrt_rpow_eq {h : ℝ} (hh : 0 < h) (p : ℝ) :
    Real.sqrt h ^ p = h ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
  exact congrArg (fun x : ℝ => h ^ x) (by ring)

private theorem sqrt_pow_nat_eq {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Real.sqrt h ^ j = h ^ ((j : ℝ) / 2) := by
  rw [← Real.rpow_natCast (Real.sqrt h) j, sqrt_rpow_eq hh]

private theorem rpow_half_split {h : ℝ} (hh : 0 < h) (j : ℕ) (s : ℝ) :
    h ^ (s / 2) = h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2) := by
  rw [← Real.rpow_add hh]
  exact congrArg (fun x : ℝ => h ^ x) (by ring)

private def unitBallVol (j : ℕ) : ℝ :=
  ((volume : Measure (Space j)) (Metric.ball (0 : Space j) 1)).toReal

private theorem unitBallVol_pos (j : ℕ) : 0 < unitBallVol j :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos (volume : Measure (Space j)) (0 : Space j) zero_lt_one).ne'
    (measure_ball_ne_top (μ := (volume : Measure (Space j))) (x := (0 : Space j)) (r := 1))

private def spatialBallVol (j : ℕ) (h : ℝ) : ℝ :=
  unitBallVol j * h ^ ((j : ℝ) / 2)

private theorem spatialBallVol_pos (j : ℕ) {h : ℝ} (hh : 0 < h) : 0 < spatialBallVol j h :=
  mul_pos (unitBallVol_pos j) (Real.rpow_pos_of_pos hh _)

private theorem volume_ball_sqrt {j : ℕ} (x : Space j) {h : ℝ} (hh : 0 < h) :
    (volume : Measure (Space j)) (Metric.ball x (Real.sqrt h)) =
      ENNReal.ofReal (spatialBallVol j h) := by
  have hpos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  rw [(volume : Measure (Space j)).addHaar_ball_of_pos x hpos, finrank_euclideanSpace_fin,
    sqrt_pow_nat_eq hh j]
  have hω : ENNReal.ofReal (unitBallVol j) =
      (volume : Measure (Space j)) (Metric.ball (0 : Space j) 1) :=
    ENNReal.ofReal_toReal
      (measure_ball_ne_top (μ := (volume : Measure (Space j))) (x := (0 : Space j)) (r := 1))
  rw [← hω, ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _), spatialBallVol]
  exact congrArg ENNReal.ofReal (mul_comm _ _)

private theorem lower_factor_eq (j : ℕ) (s C : ℝ) {h : ℝ} (hh : 0 < h) :
    Real.sqrt h ^ s / C =
      spatialBallVol j h * (h ^ ((s - (j : ℝ)) / 2) / (C * unitBallVol j)) := by
  have hω : unitBallVol j ≠ 0 := (unitBallVol_pos j).ne'
  rw [spatialBallVol, sqrt_rpow_eq hh s, rpow_half_split hh j s]
  calc (h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)) / C
      = ((h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)) * unitBallVol j) /
          (C * unitBallVol j) :=
        (mul_div_mul_right _ C hω).symm
    _ = ((unitBallVol j * h ^ ((j : ℝ) / 2)) * h ^ ((s - (j : ℝ)) / 2)) /
          (C * unitBallVol j) :=
        congrArg (fun x : ℝ => x / (C * unitBallVol j)) (by ring)
    _ = (unitBallVol j * h ^ ((j : ℝ) / 2)) *
          (h ^ ((s - (j : ℝ)) / 2) / (C * unitBallVol j)) :=
        mul_div_assoc _ _ _

private theorem upper_factor_eq (j : ℕ) (s C : ℝ) {h : ℝ} (hh : 0 < h) :
    C * (4 * Real.sqrt h) ^ s =
      spatialBallVol j h * ((C * (4 : ℝ) ^ s / unitBallVol j) * h ^ ((s - (j : ℝ)) / 2)) := by
  have hω : unitBallVol j ≠ 0 := (unitBallVol_pos j).ne'
  rw [spatialBallVol, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg h),
    sqrt_rpow_eq hh s, rpow_half_split hh j s]
  calc C * ((4 : ℝ) ^ s * (h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)))
      = (C * (4 : ℝ) ^ s) * (h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)) := by ring
    _ = ((C * (4 : ℝ) ^ s / unitBallVol j) * unitBallVol j) *
          (h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)) :=
        congrArg (fun x : ℝ => x * (h ^ ((j : ℝ) / 2) * h ^ ((s - (j : ℝ)) / 2)))
          (div_mul_cancel₀ (C * (4 : ℝ) ^ s) hω).symm
    _ = (unitBallVol j * h ^ ((j : ℝ) / 2)) *
          ((C * (4 : ℝ) ^ s / unitBallVol j) * h ^ ((s - (j : ℝ)) / 2)) := by ring

private theorem time_lower_bound {j : ℕ} {s C : ℝ}
    (γ : Measure ℝ) [IsLocallyFiniteMeasure γ] (x : Space j) (t : ℝ) {h : ℝ} (hh : 0 < h)
    (hball : ENNReal.ofReal (Real.sqrt h ^ s / C) ≤
      ((volume : Measure (Space j)).prod γ) (ball par (x, t) (Real.sqrt h))) :
    ENNReal.ofReal (h ^ ((s - (j : ℝ)) / 2) / (C * unitBallVol j)) ≤
      γ (Ioo (t - h) (t + h)) := by
  have hv_pos : 0 < spatialBallVol j h := spatialBallVol_pos j hh
  have hv0 : ENNReal.ofReal (spatialBallVol j h) ≠ 0 := (ENNReal.ofReal_pos.mpr hv_pos).ne'
  have hv_top : ENNReal.ofReal (spatialBallVol j h) ≠ ∞ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_right hv0 hv_top).mp ?_
  calc ENNReal.ofReal (spatialBallVol j h) *
        ENNReal.ofReal (h ^ ((s - (j : ℝ)) / 2) / (C * unitBallVol j))
      = ENNReal.ofReal (Real.sqrt h ^ s / C) := by
        rw [lower_factor_eq j s C hh, ENNReal.ofReal_mul hv_pos.le]
    _ ≤ ((volume : Measure (Space j)).prod γ) (ball par (x, t) (Real.sqrt h)) := hball
    _ ≤ ((volume : Measure (Space j)).prod γ)
          (Metric.ball x (Real.sqrt h) ×ˢ Ioo (t - h) (t + h)) :=
        measure_mono (ball_sqrt_subset_box x t hh)
    _ = (volume : Measure (Space j)) (Metric.ball x (Real.sqrt h)) * γ (Ioo (t - h) (t + h)) :=
        Measure.prod_prod _ _
    _ = ENNReal.ofReal (spatialBallVol j h) * γ (Ioo (t - h) (t + h)) := by
        rw [volume_ball_sqrt x hh]

private theorem time_upper_bound {j : ℕ} {s C : ℝ}
    (γ : Measure ℝ) [IsLocallyFiniteMeasure γ] (x : Space j) (t : ℝ) {h : ℝ} (hh : 0 < h)
    (hball : ((volume : Measure (Space j)).prod γ) (ball par (x, t) (4 * Real.sqrt h)) ≤
      ENNReal.ofReal (C * (4 * Real.sqrt h) ^ s)) :
    γ (Ioo (t - h) (t + h)) ≤
      ENNReal.ofReal ((C * (4 : ℝ) ^ s / unitBallVol j) * h ^ ((s - (j : ℝ)) / 2)) := by
  have hv_pos : 0 < spatialBallVol j h := spatialBallVol_pos j hh
  have hv0 : ENNReal.ofReal (spatialBallVol j h) ≠ 0 := (ENNReal.ofReal_pos.mpr hv_pos).ne'
  have hv_top : ENNReal.ofReal (spatialBallVol j h) ≠ ∞ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_right hv0 hv_top).mp ?_
  calc ENNReal.ofReal (spatialBallVol j h) * γ (Ioo (t - h) (t + h))
      = (volume : Measure (Space j)) (Metric.ball x (Real.sqrt h)) * γ (Ioo (t - h) (t + h)) := by
        rw [volume_ball_sqrt x hh]
    _ = ((volume : Measure (Space j)).prod γ)
          (Metric.ball x (Real.sqrt h) ×ˢ Ioo (t - h) (t + h)) :=
        (Measure.prod_prod _ _).symm
    _ ≤ ((volume : Measure (Space j)).prod γ) (ball par (x, t) (4 * Real.sqrt h)) :=
        measure_mono (box_subset_ball_four_sqrt x t hh)
    _ ≤ ENNReal.ofReal (C * (4 * Real.sqrt h) ^ s) := hball
    _ = ENNReal.ofReal (spatialBallVol j h) *
          ENNReal.ofReal ((C * (4 : ℝ) ^ s / unitBallVol j) * h ^ ((s - (j : ℝ)) / 2)) := by
        rw [upper_factor_eq j s C hh, ENNReal.ofReal_mul hv_pos.le]

/-- Two product boxes transfer the spatial ball bounds to the time line,
with a constant independent of the center and of the time measure. -/
theorem product_time_growth {j : ℕ} {s C : ℝ} (hs : (j:ℝ) ≤ s) (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (γ : Measure ℝ) [IsLocallyFiniteMeasure γ]
      (x : Space j) (t R : ℝ), 0 < R →
      (∀ r : ℝ, 0 < r → r < R →
        ENNReal.ofReal (r^s / C) ≤ (volume.prod γ) (ball par (x,t) r) ∧
        (volume.prod γ) (ball par (x,t) r) ≤ ENNReal.ofReal (C * r^s)) →
      ∀ h : ℝ, 0 < h → h < R^2 / 16 →
        ENNReal.ofReal (h^((s-(j:ℝ))/2) / A) ≤ γ (Ioo (t-h) (t+h)) ∧
        γ (Ioo (t-h) (t+h)) ≤ ENNReal.ofReal (A * h^((s-(j:ℝ))/2)) := by
  have hω : 0 < unitBallVol j := unitBallVol_pos j
  have h4s : 0 < (4 : ℝ) ^ s :=
    zero_lt_one.trans_le
      (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) ((Nat.cast_nonneg (α := ℝ) j).trans hs))
  refine ⟨max (C * unitBallVol j) (C * (4 : ℝ) ^ s / unitBallVol j),
    lt_of_lt_of_le (div_pos (mul_pos hc h4s) hω) (le_max_right _ _), ?_⟩
  intro γ _ x t R hR hgrowth h hh hhR
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h4_pos : 0 < 4 * Real.sqrt h := mul_pos (by norm_num) hsqrt_pos
  have h4_lt : 4 * Real.sqrt h < R := four_mul_sqrt_lt hh hR hhR
  have h1_lt : Real.sqrt h < R := by linarith
  have hpow_nn : 0 ≤ h ^ ((s - (j : ℝ)) / 2) := Real.rpow_nonneg hh.le _
  constructor
  · have hlow := time_lower_bound γ x t hh (hgrowth (Real.sqrt h) hsqrt_pos h1_lt).1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
    exact div_le_div_of_nonneg_left hpow_nn (mul_pos hc hω) (le_max_left _ _)
  · have hupp := time_upper_bound γ x t hh (hgrowth (4 * Real.sqrt h) h4_pos h4_lt).2
    refine le_trans hupp (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn

end Parabolic
