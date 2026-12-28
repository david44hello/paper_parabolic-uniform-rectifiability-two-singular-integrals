-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarSpread
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C b a r : ℝ} {μ : Measure (Point d)} {p q z : Point d}

/-- Time separation on the scale of the ball bounds both the inverse
power and the exponential in the heat kernel from below. -/
theorem heat_lower_of_time_gap (hs : 0 < s) (ha : 0 < a) (hr : 0 < r)
    (hp : p ∈ ball par z r) (hq : q ∈ ball par z r)
    (ht : a * r ^ 2 ≤ |p.2 - q.2|) :
    Real.exp (-(1 / a)) * r ^ (-s - 1) ≤ heat s (par p q) := by
  have hdist : gauge (par p q) ≤ 2 * r := by
    refine (par_triangle p z q).trans ?_
    rw [gauge_par_comm p z]
    linarith only [show gauge (par z p) < r from hp, show gauge (par z q) < r from hq]
  change a * r ^ 2 ≤ |(par p q).2| at ht
  have hpos : 0 < |(par p q).2| := lt_of_lt_of_le (by positivity) ht
  have htime : |(par p q).2| ≤ r ^ 2 := by
    have h := (four_mul_abs_snd_le_gauge_sq (par p q)).trans
      (pow_le_pow_left₀ (gauge_nonneg _) hdist 2)
    linarith only [h]
  have hspace := pow_le_pow_left₀ (norm_nonneg _) ((spatial_le_gauge _).trans hdist) 2
  have hgauss : -(1 / a) ≤ -(‖(par p q).1‖ ^ 2) / (4 * |(par p q).2|) := by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) ha]
    linarith only [mul_le_mul_of_nonneg_right hspace ha.le, ht]
  have hpow : r ^ (-s - 1) ≤ |(par p q).2| ^ (-(s + 1) / 2) := by
    calc
      _ = (r ^ 2) ^ (-(s + 1) / 2) := by
        rw [← Real.rpow_natCast_mul hr.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hpos htime (by linarith)
  rw [heat, ite_eq_right (abs_pos.mp hpos), mul_comm (Real.exp _)]
  exact mul_le_mul hpow (Real.exp_le_exp.mpr hgauss) (Real.exp_pos _).le
    (Real.rpow_nonneg hpos.le _)

/-- If the two times are close, a point of the inner half ball is separated
from both. Neither of the two original points needs to be on the support. -/
private theorem bridge_center (hsp : Spread μ b) (hz : z ∈ μ.support) (hr : 0 < r)
    (hd : Below par μ r) (ha : 0 < a) (hab : 32 * a ≤ b)
    (hclose : |p.2 - q.2| < a * r ^ 2) :
    ∃ u ∈ μ.support ∩ ball par z (r / 2),
      2 * a * r ^ 2 ≤ |p.2 - u.2| ∧ 2 * a * r ^ 2 ≤ |q.2 - u.2| := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    hsp z hz (r / 2) (half_pos hr) (hd.mono (half_le_self hr.le))
  have hsep : 8 * a * r ^ 2 ≤ |u.2 - v.2| := by
    linarith only [huv, mul_le_mul_of_nonneg_right hab (sq_nonneg r)]
  have hfar : ∃ w ∈ μ.support ∩ ball par z (r / 2), 4 * a * r ^ 2 ≤ |p.2 - w.2| := by
    by_cases h : 4 * a * r ^ 2 ≤ |p.2 - u.2|
    · exact ⟨u, hu, h⟩
    · refine ⟨v, hv, ?_⟩
      have ht := abs_sub_le u.2 p.2 v.2
      rw [abs_sub_comm u.2 p.2] at ht
      linarith only [hsep, h, ht]
  obtain ⟨w, hw, hwp⟩ := hfar
  have hnn : 0 ≤ a * r ^ 2 := by positivity
  refine ⟨w, hw, ?_, ?_⟩
  · linarith only [hwp, hnn]
  · linarith only [abs_sub_le p.2 q.2 w.2, hwp, hclose, hnn]

/-- Moving the selected center by at most δr costs at most a r² in time
when δ² ≤ a. -/
private theorem bridge_time_gap {δ : ℝ} {u w : Point d} (hδ : δ ^ 2 ≤ a)
    (hgap : 2 * a * r ^ 2 ≤ |p.2 - u.2|) (hw : w ∈ ball par u (δ * r)) :
    a * r ^ 2 ≤ |p.2 - w.2| := by
  have hmove : 4 * |u.2 - w.2| ≤ a * r ^ 2 := by
    refine (four_mul_abs_snd_le_gauge_sq (par u w)).trans ?_
    have hdist : gauge (par u w) < δ * r := hw
    refine (pow_le_pow_left₀ (gauge_nonneg _) hdist.le 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have ht := abs_sub_le p.2 w.2 u.2
  rw [abs_sub_comm w.2 u.2] at ht
  linarith only [hgap, hmove, ht, abs_nonneg (u.2 - w.2)]

/-- Section 5. If the direct heat lower bound fails, there is a subball
of comparable mass on which both heat kernels have the same lower bound. -/
theorem heat_bridge_ball (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ z ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ p ∈ ball par z r, ∀ q ∈ ball par z r,
        A * r ^ (-s - 1) ≤ heat s (par p q) ∨
        ∃ H : Set (Point d), MeasurableSet H ∧ H ⊆ ball par z r ∧
          ENNReal.ofReal (A * r ^ s) ≤ μ H ∧ ∀ w ∈ H,
          A * r ^ (-s - 1) ≤ heat s (par p w) ∧
          A * r ^ (-s - 1) ≤ heat s (par q w) := by
  let a := b / 32
  let δ := min (1 / 2) (Real.sqrt a)
  let A := min (Real.exp (-(1 / a))) (δ ^ s / C)
  have ha : 0 < a := by unfold a; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδsq : δ ^ 2 ≤ a :=
    (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt ha.le)
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro μ hμ hsp z hz r hr hd p hp q hq
  have hheat {x y : Point d} (hx : x ∈ ball par z r) (hy : y ∈ ball par z r)
      (hgap : a * r ^ 2 ≤ |x.2 - y.2|) : A * r ^ (-s - 1) ≤ heat s (par x y) :=
    (mul_le_mul_of_nonneg_right (show A ≤ Real.exp (-(1 / a)) from min_le_left _ _)
      (Real.rpow_nonneg hr.le _)).trans (heat_lower_of_time_gap hs ha hr hx hy hgap)
  rcases le_or_gt (a * r ^ 2) |p.2 - q.2| with hgap | hclose
  · exact Or.inl (hheat hp hq hgap)
  obtain ⟨u, hu, hup, huq⟩ :=
    bridge_center hsp hz hr hd ha (by unfold a; linarith) hclose
  have hrad : δ * r ≤ r / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hδhalf hr.le]
  have hsub : ball par u (δ * r) ⊆ ball par z r := by
    intro w hw
    exact half_ball_subset hu.2 ((show gauge (par u w) < δ * r from hw).trans_le hrad)
  refine Or.inr ⟨ball par u (δ * r), measurable_ball _ _, hsub, ?_, ?_⟩
  · have hsmall := hd.mono (hrad.trans (half_le_self hr.le))
    refine le_trans ?_ (hμ.bounds u hu.1 _ (mul_pos hδ hr) hsmall).1
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hδ.le hr.le, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr.le _)
  · intro w hw
    exact ⟨hheat hp (hsub hw) (bridge_time_gap hδsq hup hw),
      hheat hq (hsub hw) (bridge_time_gap hδsq huq hw)⟩

end Parabolic
