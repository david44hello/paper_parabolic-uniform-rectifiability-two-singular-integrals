-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AmbientFlat
public import Parabolic.PlaneZero
public import Parabolic.OddDescent

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

theorem normal_distance_test (d k : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
        (normal : Space (d+d) →L[ℝ] Space (d+d)),
        ‖normal‖ ≤ 1 → (∀ x, normal (firstBlock d x) = 0) →
        ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c ε : ℝ),
          0 ≤ c → 0 ≤ ε → AmbientFlat (lifted μ) a U c (10 * L) ε →
          c * (∫ z : Point k in {z | gauge (a + U z.1, z.2) ≤ 5 * L},
            ‖normal (a + U z.1)‖) ≤ C * ε := by
  refine ⟨12 * L, by linarith, ?_⟩
  intro μ _ normal hn hz a U c ε hc _hε hflat
  have h6 : 0 ≤ 6 * L := by linarith
  have hR : 6 * L < 10 * L := by linarith
  have hcontract (x : Space (d+d)) : ‖normal x‖ ≤ ‖x‖ :=
    (normal.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  let D (p : Point (d+d)) := min (6 * L) ‖normal p.1‖
  let T := vertexTent (0 : Point (d+d)) (6 * L)
  let f (p : Point (d+d)) := D p * T p
  have hD : Continuous D :=
    continuous_const.min (normal.continuous.comp continuous_fst).norm
  have hT : Continuous T := continuous_vertexTent _ _
  have hf : Continuous f := hD.mul hT
  have hD0 (p : Point (d+d)) : 0 ≤ D p :=
    le_min h6 (norm_nonneg _)
  have hD6 (p : Point (d+d)) : D p ≤ 6 * L := min_le_left _ _
  have hT0 (p : Point (d+d)) : 0 ≤ T p := le_max_right _ _
  have hT6 (p : Point (d+d)) : T p ≤ 6 * L :=
    max_le (sub_le_self _ (gauge_nonneg (par 0 p))) h6
  have hf0 (p : Point (d+d)) : 0 ≤ f p := mul_nonneg (hD0 p) (hT0 p)
  have hdiff (p q : Point (d+d)) :
      ‖normal p.1‖ - ‖normal q.1‖ ≤ gauge (groupDiff d p q) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (hcontract (p.1 - q.1)).trans (spatial_le_gauge (groupDiff d p q))
  have hDlip (p q : Point (d+d)) :
      |D p - D q| ≤ gauge (groupDiff d p q) := by
    unfold D
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      exact gauge_nonneg _
    · exact abs_sub_le_iff.mpr
        ⟨hdiff p q, (hdiff q p).trans_eq (gauge_groupDiff_comm q p)⟩
  have hflip (p q : Point (d+d)) :
      |f p - f q| ≤ 12 * L * gauge (groupDiff d p q) := by
    calc
      |f p - f q| ≤ |D p * T p - D p * T q| + |D p * T q - D q * T q| :=
        abs_sub_le _ _ _
      _ = D p * |T p - T q| + |D p - D q| * T q := by
        rw [← mul_sub, ← sub_mul, abs_mul, abs_mul,
          abs_of_nonneg (hD0 p), abs_of_nonneg (hT0 q)]
      _ ≤ 6 * L * gauge (groupDiff d p q) +
          gauge (groupDiff d p q) * (6 * L) :=
        add_le_add
          (mul_le_mul (hD6 p) (group_vertexTent_lipschitz d (6 * L) p q)
            (abs_nonneg _) h6)
          (mul_le_mul (hDlip p q) (hT6 q) (hT0 q) (gauge_nonneg _))
      _ = _ := by ring
  have hK := isCompact_closedBall_par (0 : Point (d+d)) (6 * L)
  have hsub : tsupport f ⊆ closedBall par 0 (6 * L) := by
    refine closure_minimal ?_ hK.isClosed
    intro p hp
    change gauge (par 0 p) ≤ 6 * L
    apply le_of_not_gt
    intro h
    have ht : T p = 0 := max_eq_right (sub_nonpos.mpr h.le)
    apply hp
    change D p * T p = 0
    rw [ht, mul_zero]
  have hk : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport f) hsub
  have hs : tsupport f ⊆ ball par 0 (10 * L) :=
    fun p hp => (show gauge (par 0 p) ≤ 6 * L from hsub hp).trans_lt hR
  have hzero (p : Point d) : f (subgroup d p) = 0 := by
    change min (6 * L) ‖normal (firstBlock d p.1)‖ * T (subgroup d p) = 0
    rw [hz p.1, norm_zero, min_eq_right h6, zero_mul]
  have hlift : (∫ p, f p ∂lifted μ) = 0 := by
    have he := (subgroup_isometry d).isClosedEmbedding.measurableEmbedding
    rw [lifted, he.integral_map]
    simp only [hzero, integral_zero]
  change MetricFlat (groupDiff d) (lifted μ) a U c (10 * L) ε at hflat
  have htest := hflat f hf hk hs (12 * L) (by linarith only [hL]) hflip
  rw [hlift, zero_sub, abs_neg] at htest
  have hlower (p : Point (d+d)) (hp : gauge p ≤ 5 * L) :
      ‖normal p.1‖ ≤ f p := by
    have hn6 : ‖normal p.1‖ ≤ 6 * L :=
      (hcontract p.1).trans ((spatial_le_gauge p).trans
        (hp.trans (by linarith only [hL])))
    have ht : 1 ≤ T p := by
      unfold T vertexTent
      rw [par, zero_sub, gauge_neg]
      exact le_max_of_le_left (by linarith only [hp, hL])
    unfold f D
    rw [min_eq_right hn6]
    exact le_mul_of_one_le_right (norm_nonneg _) ht
  let S := {z : Point k | gauge (a + U z.1, z.2) ≤ 5 * L}
  have he := (affineChart_isometry a U).isClosedEmbedding
  have hm : MeasurableSet S :=
    (isClosed_le (continuous_gauge.comp he.continuous) continuous_const).measurableSet
  have hi : Integrable (fun z : Point k => f (a + U z.1, z.2)) volume :=
    (hf.comp he.continuous).integrable_of_hasCompactSupport
      (hk.comp_isClosedEmbedding he)
  have hplane : (∫ z in S, ‖normal (a + U z.1)‖) ≤
      ∫ z : Point k, f (a + U z.1, z.2) := by
    calc
      _ ≤ ∫ z in S, f (a + U z.1, z.2) := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _) hi.integrableOn ?_
        filter_upwards [ae_restrict_mem hm] with z hmem
        exact hlower (a + U z.1, z.2) hmem
      _ ≤ _ := setIntegral_le_integral hi
        (Eventually.of_forall fun z => hf0 (a + U z.1, z.2))
  exact (mul_le_mul_of_nonneg_left hplane hc).trans ((le_abs_self _).trans htest)

end Parabolic
