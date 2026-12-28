-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarSpread

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

theorem spread_of_projection {μ : Measure (Point d)} {c : ℝ} (hc : 0 < c)
    (h : Projection μ c) : Spread μ (c / 16) := by
  intro p hp r hr hbelow
  have hp_ball : p ∈ μ.support ∩ ball par p r := by
    refine ⟨hp, ?_⟩
    simp [ball, par, gauge, hr]
  have hbelow_half := hbelow.mono (show r / 2 ≤ r by linarith)
  have hproj : ENNReal.ofReal (c * (r / 2) ^ 2) ≤
      volume (Prod.snd '' (μ.support ∩ closedBall par p (r / 2))) :=
    h p hp (r / 2) (by linarith) hbelow_half
  have hq : ∃ q ∈ μ.support ∩ ball par p r, c / 16 * r ^ 2 ≤ |p.2 - q.2| := by
    by_contra! hlt_all
    have hsub : Prod.snd '' (μ.support ∩ closedBall par p (r / 2)) ⊆
        Icc (p.2 - c / 16 * r ^ 2) (p.2 + c / 16 * r ^ 2) := by
      rintro _ ⟨q, ⟨hq_supp, hq_cb⟩, rfl⟩
      have hq_ball : q ∈ μ.support ∩ ball par p r := by
        refine ⟨hq_supp, ?_⟩
        change gauge (par p q) < r
        change gauge (par p q) ≤ r / 2 at hq_cb
        linarith
      rcases abs_lt.mp (hlt_all q hq_ball) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hcr2 : 0 < c * r ^ 2 := mul_pos hc (pow_pos hr 2)
    have hle : ENNReal.ofReal (c * r ^ 2 / 4) ≤ ENNReal.ofReal (c * r ^ 2 / 8) := by
      calc
        ENNReal.ofReal (c * r ^ 2 / 4)
          = ENNReal.ofReal (c * (r / 2) ^ 2) := congrArg ENNReal.ofReal (by ring)
        _ ≤ volume (Prod.snd '' (μ.support ∩ closedBall par p (r / 2))) := hproj
        _ ≤ volume (Icc (p.2 - c / 16 * r ^ 2) (p.2 + c / 16 * r ^ 2)) := measure_mono hsub
        _ = ENNReal.ofReal ((p.2 + c / 16 * r ^ 2) - (p.2 - c / 16 * r ^ 2)) := Real.volume_Icc
        _ = ENNReal.ofReal (c * r ^ 2 / 8) := congrArg ENNReal.ofReal (by ring)
    have hreal : c * r ^ 2 / 4 ≤ c * r ^ 2 / 8 :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
    linarith
  rcases hq with ⟨q, hq_ball, hq_dist⟩
  exact ⟨p, hp_ball, q, hq_ball, hq_dist⟩

/-- Both second tests in Theorem 1.1 force time spread with one uniform constant. -/
theorem spread_of_either {s C M c : ℝ} (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (scalar s) M ∨ Projection μ c → Spread μ b := by
  obtain ⟨b,hb,h⟩ := spread_of_scalar (d := d) hs hC hM
  refine ⟨min b (c/16), lt_min hb (by positivity), ?_⟩
  intro μ hμ htest p hp r hr hd
  rcases htest with hQ|hP
  · obtain ⟨u,hu,v,hv,hsep⟩ := h μ hμ hQ p hp r hr hd
    exact ⟨u,hu,v,hv,(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)).trans hsep⟩
  · obtain ⟨u,hu,v,hv,hsep⟩ := spread_of_projection hc hP p hp r hr hd
    exact ⟨u,hu,v,hv,(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r)).trans hsep⟩

end Parabolic
