-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AmbientFlat
public import Parabolic.PlaneZero
public import Parabolic.OddDescent
public import Parabolic.OddDouble
public import Parabolic.LiftedPlane
public import Parabolic.VertexGap

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

private theorem alpha_unit_tent_le {n : ℕ} {ν : Measure (Point n)} {V : ℝ}
    (hV : 0 ≤ V) (hmass : ν (ball par 0 1) ≤ ENNReal.ofReal V) :
    (∫ p, vertexTent 0 1 p ∂ν) ≤ V := by
  have hz : ∀ p ∉ ball par (0 : Point n) 1, vertexTent 0 1 p = 0 := by
    intro p hp
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hp))
  refine (le_abs_self _).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← Real.norm_eq_abs]
  calc
    _ ≤ 1 * ν.real (ball par 0 1) :=
      norm_setIntegral_le_of_norm_le_const (hmass.trans_lt ENNReal.ofReal_lt_top)
        (fun p _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (show 0 ≤ vertexTent 0 1 p from le_max_right _ _)]
          exact max_le (sub_le_self _ (gauge_nonneg _)) zero_le_one)
    _ ≤ V := by
      rw [one_mul]
      exact ENNReal.toReal_le_of_le_ofReal hV hmass

private theorem alpha_plane_tent_le {n k : ℕ} (a : Space n)
    (U : Space k →ₗᵢ[ℝ] Space n) :
    (∫ z : Point k, vertexTent 0 1 (a + U z.1, z.2)) ≤
      WeightedGrowth.boxMass k * (2 : ℝ) ^ ((k : ℝ) + 2) := by
  have hmass := Odd.verticalVolume_ball_le (s := (k : ℝ) + 2) rfl a U 0
    (R := 1) zero_lt_one
  rw [mul_one] at hmass
  have hV : 0 ≤ WeightedGrowth.boxMass k * (2 : ℝ) ^ ((k : ℝ) + 2) :=
    mul_nonneg (WeightedGrowth.boxMass_pos k).le (by positivity)
  have h := alpha_unit_tent_le hV hmass
  rw [verticalVolume, (affineChart_isometry a U).isClosedEmbedding.measurableEmbedding.integral_map,
    ← Measure.volume_eq_prod] at h
  exact h

theorem alpha_contact (k d : ℕ) {s C : ℝ} (_hs : 0 < s) (hC : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ 1 →
      ∀ L : ℝ, 1 ≤ L →
      ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ), 0 ≤ c →
      ∀ ε : ℝ, 0 ≤ ε → ε < b →
      AmbientFlat (lifted μ) a U c (10 * L) ε →
      b ≤ c ∧ ∃ v : Space k, ‖a + U v‖ < 1 := by
  let m := (1 / 2 : ℝ) ^ (s + 1) / C
  let V := WeightedGrowth.boxMass k * (2 : ℝ) ^ ((k : ℝ) + 2)
  have hm : 0 < m := by unfold m; positivity
  have hV : 0 < V := mul_pos (WeightedGrowth.boxMass_pos k) (by positivity)
  refine ⟨min (m / 2) (m / 2 / V), by positivity, ?_⟩
  intro μ hμ hz hd L hL a U c hc ε _hε he hf
  let f := vertexTent (0 : Point (d+d)) 1
  have hK := isCompact_closedBall_par (0 : Point (d+d)) 1
  have hsub : tsupport f ⊆ closedBall par 0 1 := by
    refine closure_minimal ?_ hK.isClosed
    intro p hp
    change gauge (par 0 p) ≤ 1
    exact le_of_not_gt fun h => hp (max_eq_right (sub_nonpos.mpr h.le))
  have hcompact : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport f) hsub
  have hsupp : tsupport f ⊆ ball par 0 (10 * L) := by
    intro p hp
    exact (show gauge (par 0 p) ≤ 1 from hsub hp).trans_lt (by linarith only [hL])
  have htest := hf f (continuous_vertexTent _ _) hcompact hsupp 1 zero_le_one
    (fun p q => by
      rw [one_mul]
      exact group_vertexTent_lipschitz d 1 p q)
  rw [one_mul] at htest
  have hlower : m ≤ ∫ p, f p ∂lifted μ :=
    integral_vertexTent_lower hμ.lifted_par ((zero_mem_support_lifted μ).mpr hz)
      zero_lt_one ((below_par_lifted μ 1).mpr hd)
  have he' : ε < m / 2 := he.trans_le (min_le_left _ _)
  have hplane : m / 2 ≤ c * ∫ z : Point k, f (a + U z.1, z.2) := by
    linarith only [hlower, (abs_le.mp htest).2, he']
  constructor
  · refine (min_le_right _ _).trans ((div_le_iff₀ hV).mpr ?_)
    exact hplane.trans (mul_le_mul_of_nonneg_left (alpha_plane_tent_le a U) hc)
  · by_contra! hfar
    have hzero (z : Point k) : f (a + U z.1, z.2) = 0 := by
      have h := (hfar z.1).trans (spatial_le_gauge (a + U z.1, z.2))
      simp only [f, vertexTent, par, zero_sub, gauge_neg]
      exact max_eq_right (sub_nonpos.mpr h)
    simp_rw [hzero, integral_zero, mul_zero] at hplane
    exact (half_pos hm).not_ge hplane

end Parabolic
