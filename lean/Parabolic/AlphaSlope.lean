-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaAffine
public import Parabolic.OddDouble

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

variable {k d : ℕ}

private theorem normal_rectangle {L : ℝ} (hL : 1 ≤ L) (a : Space d)
    (U : Space k →ₗᵢ[ℝ] Space d) {v : Space k} (hv : ‖a + U v‖ < 1) :
    Metric.ball v 1 ×ˢ Icc (0 : ℝ) 1 ⊆
      {z : Point k | gauge (a + U z.1, z.2) ≤ 5 * L} := by
  rintro ⟨w, t⟩ ⟨hw, ht⟩
  change gauge (a + U w, t) ≤ 5 * L
  have hdist : ‖w - v‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hx : ‖a + U w‖ ≤ 2 := by
    have h := norm_add_le (a + U v) (U (w - v))
    rw [U.norm_map, map_sub, add_assoc, add_sub_cancel] at h
    linarith
  have ht' : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  refine le_trans ?_ (show (5 : ℝ) ≤ 5 * L by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [gauge_fourth]
  change ‖a + U w‖ ^ 4 + 16 * t ^ 2 ≤ (5 : ℝ) ^ 4
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 4, ht']

/-- The preimage of a closed gauge ball in an affine chart is compact. -/
theorem isCompact_gauge_chart (a : Space d) (U : Space k →ₗᵢ[ℝ] Space d) (R : ℝ) :
    IsCompact {z : Point k | gauge (a + U z.1, z.2) ≤ R} := by
  have he : {z : Point k | gauge (a + U z.1, z.2) ≤ R} =
      affineChart a U ⁻¹' closedBall par 0 R := by
    ext z
    change gauge (affineChart a U z) ≤ R ↔ gauge (par 0 (affineChart a U z)) ≤ R
    rw [gauge_par_comm, par, sub_zero]
  rw [he]
  exact (affineChart_isometry a U).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall_par _ _)

/-- Translation of the spatial unit ball and extension by a unit time interval. -/
private theorem normal_rectangle_integral (a : Space d) (U : Space k →ₗᵢ[ℝ] Space d)
    (normal : Space d →L[ℝ] Space d) (v : Space k) :
    (∫ w in Metric.ball (0 : Space k) 1,
      ‖normal (a + U v) + (normal.comp U.toContinuousLinearMap) w‖) =
    ∫ z : Point k in Metric.ball v 1 ×ˢ Icc (0 : ℝ) 1, ‖normal (a + U z.1)‖ := by
  have htr := (measurePreserving_add_left (volume : Measure (Space k)) v).setIntegral_preimage_emb
    (Homeomorph.addLeft v).isClosedEmbedding.measurableEmbedding
    (fun w => ‖normal (a + U w)‖) (Metric.ball v 1)
  have hp : (v + ·) ⁻¹' Metric.ball v 1 = Metric.ball (0 : Space k) 1 := by
    ext w
    simp [Metric.mem_ball, dist_eq_norm]
  rw [hp] at htr
  calc
    _ = ∫ w in Metric.ball v 1, ‖normal (a + U w)‖ := by
      refine Eq.trans ?_ htr
      apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      change ‖normal (a + U v) + normal (U w)‖ = ‖normal (a + U (v + w))‖
      rw [map_add U, ← add_assoc, ← map_add normal]
    _ = _ := by
      have h := setIntegral_prod_mul (μ := (volume : Measure (Space k)))
        (ν := (volume : Measure ℝ)) (fun w => ‖normal (a + U w)‖)
        (fun _ => (1 : ℝ)) (Metric.ball v 1) (Icc (0 : ℝ) 1)
      simpa only [Measure.volume_eq_prod, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le zero_le_one, sub_zero] using h.symm

/-- The normal displacement at a point of the spatial unit ball and the slope
of the chart are both controlled by its integrated normal displacement. -/
theorem normal_slope (k d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
        (normal : Space (d+d) →L[ℝ] Space (d+d)) (v : Space k), ‖a + U v‖ < 1 →
        ‖normal (a + U v)‖ + ‖normal.comp U.toContinuousLinearMap‖ ≤
          D * ∫ z : Point k in {z | gauge (a + U z.1, z.2) ≤ 5 * L},
            ‖normal (a + U z.1)‖ := by
  obtain ⟨D, hD, h⟩ := affine_l1 k (d+d)
  refine ⟨D, hD, ?_⟩
  intro L hL a U normal v hv
  have hb := h (normal (a + U v)) (normal.comp U.toContinuousLinearMap)
  rw [normal_rectangle_integral a U normal v] at hb
  have hc : Continuous (fun z : Point k => ‖normal (a + U z.1)‖) :=
    (normal.continuous.comp (continuous_const.add (U.continuous.comp continuous_fst))).norm
  have hi := hc.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_gauge_chart a U (5 * L))
  exact hb.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (normal_rectangle hL a U hv))) hD.le)

/-- On the entire chart ball the pointwise bound costs at most a linear
factor in the aperture, uniformly in the affine chart and the normal map. -/
theorem normal_slope_pointwise (k d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
        (normal : Space (d+d) →L[ℝ] Space (d+d)) (v : Space k), ‖a + U v‖ < 1 →
        ∀ z : Point k, gauge (a + U z.1, z.2) ≤ 5 * L →
          ‖normal (a + U z.1)‖ ≤ D * L *
            ∫ w : Point k in {w | gauge (a + U w.1, w.2) ≤ 5 * L},
              ‖normal (a + U w.1)‖ := by
  obtain ⟨D, hD, h⟩ := normal_slope k d
  refine ⟨6 * D, by positivity, ?_⟩
  intro L hL a U normal v hv z hz
  let T := normal.comp U.toContinuousLinearMap
  have hdist : ‖z.1 - v‖ ≤ 6 * L := by
    have hw : ‖a + U z.1‖ ≤ 5 * L := (spatial_le_gauge (a + U z.1, z.2)).trans hz
    rw [← U.norm_map, map_sub, show U z.1 - U v = (a + U z.1) - (a + U v) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have he : normal (a + U z.1) = normal (a + U v) + T (z.1 - v) := by
    change normal (a + U z.1) = normal (a + U v) + normal (U (z.1 - v))
    rw [← map_add normal, map_sub, add_assoc, add_sub_cancel]
  have hb := h L hL a U normal v hv
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (by linarith : 0 ≤ 6 * L)).trans_eq (by ring))
  calc
    _ = ‖normal (a + U v) + T (z.1 - v)‖ := congrArg norm he
    _ ≤ ‖normal (a + U v)‖ + ‖T‖ * (6 * L) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))))
    _ ≤ 6 * L * (‖normal (a + U v)‖ + ‖T‖) := by
      rw [mul_add, mul_comm ‖T‖]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) le_rfl

end Parabolic
