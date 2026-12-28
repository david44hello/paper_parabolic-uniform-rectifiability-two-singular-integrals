-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SlicePlane
public import Parabolic.HeightFit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {C r s ε : ℝ} {x : Point d}

theorem slice_plane_moment (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (a : Space d) (V U : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V = k)
    (y : Space d) (hy : y ∈ V) (hy1 : ‖y‖ = 1) (hD : 0 < ‖Uᗮ.starProjection y‖) :
    ∃ W : Submodule ℝ (Space d), Module.finrank ℝ W = k - 1 ∧
      ‖Uᗮ.starProjection y‖ ^ 2 * heightMoment μ x r a W ≤
        8 * (heightMoment μ x r a V + heightMoment μ x r a U) := by
  obtain ⟨W,hW,hw⟩ := slice_plane V U hV y hy hy1 hD
  have hi := heightMoment_integrable hμ x hr a
  refine ⟨W,hW,?_⟩
  unfold heightMoment
  rw [← integral_add (hi V) (hi U),← integral_const_mul,← integral_const_mul]
  exact integral_mono ((hi W).const_mul _) (((hi V).add (hi U)).const_mul _) (hw a)

/-- The normal part of every unit vector in V is controlled by the two
fit errors on the same ball. The directions need not be optimal fits. -/
theorem height_angle (hkd : k ≤ d) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ (a b : Space d) (U V : Submodule ℝ (Space d)), Module.finrank ℝ V = k →
      ∀ ε : ℝ, 0 ≤ ε →
      heightMoment μ x r a U ≤ ε^2 * r^((k:ℝ)+2+2) →
      heightMoment μ x r b V ≤ ε^2 * r^((k:ℝ)+2+2) →
      ∀ y ∈ V, ‖y‖ = 1 → ‖Uᗮ.starProjection y‖ ≤ D * ε := by
  by_cases hk : 0 < k
  · obtain ⟨c,hc,hl⟩ := lower_slice_moment (show k-1 < k by omega) hkd hC
    refine ⟨Real.sqrt (16/c),by positivity,?_⟩
    intro μ hμ x hx r hr hd a b U V hV ε he hU hv y hy hy1
    rcases (norm_nonneg (Uᗮ.starProjection y)).eq_or_lt with hz|hz
    · rw [← hz]; positivity
    let m := spatialMean μ x r
    obtain ⟨W,hW,hw⟩ := slice_plane_moment hμ x hr m V U hV y hy hy1 hz
    have hlow : c * r^((k:ℝ)+2+2) ≤ heightMoment μ x r m W := hl μ hμ x hx r hr hd m W hW
    have h₁ := (heightMoment_mean_le hμ x hr b V).trans hv
    have h₂ := (heightMoment_mean_le hμ x hr a U).trans hU
    have h := (mul_le_mul_of_nonneg_left hlow (sq_nonneg _)).trans
      (hw.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)))
    have hs : ‖Uᗮ.starProjection y‖ ^ 2 ≤ (Real.sqrt (16/c)*ε)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      apply (mul_le_mul_iff_left₀ (show 0 < c*r^((k:ℝ)+2+2) by positivity)).mp
      refine h.trans_eq ?_
      field_simp
      ring
    exact le_of_sq_le_sq hs (by positivity)
  refine ⟨1,one_pos,?_⟩
  intro μ _ x _ r _ _ a b U V hV ε _ _ _ y hy hy1
  have hbot := Submodule.finrank_eq_zero.mp (show Module.finrank ℝ V = 0 by omega)
  rw [hbot,Submodule.mem_bot] at hy
  simp [hy] at hy1

/-- A small error forces the normal offset of the ball mean to be small. -/
theorem height_offset (hμ : ADR par s C μ) (hx : x ∈ μ.support) (hr : 0 < r)
    (hd : Below par μ r) (a : Space d) (V : Submodule ℝ (Space d)) (he : 0 ≤ ε)
    (h : heightMoment μ x r a V ≤ ε^2 * r^(s+2)) :
    ‖Vᗮ.starProjection (spatialMean μ x r - a)‖ ≤ Real.sqrt C * ε * r := by
  have hC := hμ.positive
  have hl : r^s/C ≤ μ.real (ball par x r) :=
    (ENNReal.ofReal_le_iff_le_toReal (hμ.measure_ball_lt_top x r).ne).mp
      (hμ.bounds x hx r hr hd).1
  have hle := (mul_le_mul_of_nonneg_right hl
    (sq_nonneg ‖Vᗮ.starProjection (spatialMean μ x r - a)‖)).trans
    ((le_add_of_nonneg_right (heightMoment_nonneg (μ := μ) (x := x) (r := r)
      (spatialMean μ x r) V)).trans ((heightMoment_centered hμ x hr a V).le.trans h))
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < r^s/C by positivity)).mp
  refine hle.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hC.le,Real.rpow_add hr,Real.rpow_two]
  field_simp

end Parabolic
