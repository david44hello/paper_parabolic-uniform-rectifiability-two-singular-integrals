-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BoxGrowth
public import Parabolic.PlaneBounds
public import Parabolic.Triangle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {j : ℕ} {R : ℝ}

def times (R : ℝ) := Ioo (-(R^2)) (R^2)
def cylinder (j : ℕ) (R : ℝ) : Set (Point j) :=
  Metric.ball 0 R ×ˢ times R

theorem measurable_cylinder : MeasurableSet (cylinder j R) :=
  measurableSet_ball.prod measurableSet_Ioo

theorem cylinder_ball (hR : 0 < R) : cylinder j R ⊆ ball par 0 (3*R) := by
  intro p hp
  have hx : ‖p.1‖ < R := by simpa [Metric.mem_ball] using hp.1
  have ht : |p.2| < R^2 := abs_lt.mpr hp.2
  change gauge (par 0 p) < 3*R
  rw [par, zero_sub, gauge_neg]
  by_contra! h
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 3*R) h 4
  rw [gauge_fourth] at hh
  have htime := pow_le_pow_left₀ (abs_nonneg _) ht.le 2
  rw [sq_abs] at htime
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx.le 4, pow_pos hR 4]

theorem cylinder_upper {R : ℝ} (hR : 0 < R) {p q : Point j}
    (hp : p ∈ cylinder j R) (hq : q ∈ cylinder j (2*R)) :
    gauge (par p q) < 10*R := by
  have h₁ : gauge (par 0 p) < 3*R := cylinder_ball hR hp
  have h₂ : gauge (par 0 q) < 3*(2*R) := cylinder_ball (by positivity) hq
  have he : gauge (par p 0) = gauge (par 0 p) := by simp [par, gauge_neg]
  have h := par_triangle p 0 q
  linarith

theorem inner_time_interval {t r : ℝ} (ht : t ∈ times R) (hr : r ≤ R^2) :
    Ioo (t-r) (t+r) ⊆ times (2*R) := by
  intro u hu
  rcases ht with ⟨ht₁,ht₂⟩
  rcases hu with ⟨hu₁,hu₂⟩
  constructor <;> linarith [sq_nonneg R]

theorem cylinder_pos (γ : Measure ℝ) [IsLocallyFiniteMeasure γ]
    (hz : 0 ∈ γ.support) (hR : 0 < R) :
    0 < (volume.prod γ) (cylinder j R) := by
  have ht : (0:ℝ) ∈ times R := ⟨by linarith [sq_pos_of_pos hR],by positivity⟩
  rw [cylinder, Measure.prod_prod]
  exact ENNReal.mul_pos (Metric.measure_ball_pos volume _ hR).ne'
    ((Measure.mem_support_iff_forall _).mp hz _ (isOpen_Ioo.mem_nhds ht)).ne'

theorem cylinder_finite (γ : Measure ℝ) [IsLocallyFiniteMeasure γ] :
    (volume.prod γ) (cylinder j R) ≠ ∞ := by
  rw [cylinder, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne
    (measure_mono Ioo_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne

/-- Time growth inside the smaller box is unchanged by restricting to the
larger box. The constant is chosen before the radius of the test box. -/
theorem time_box_estimate {s C : ℝ} (hs : (j : ℝ) ≤ s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (γ : Measure ℝ) [IsLocallyFiniteMeasure γ],
    ∀ (R : ℝ), 0 < R → ∀ (x : Space j), ∀ t ∈ times R,
      (∀ r : ℝ, 0 < r → r < 5*R →
        ENNReal.ofReal (r ^ s / C) ≤ (volume.prod γ) (ball par (x,t) r) ∧
        (volume.prod γ) (ball par (x,t) r) ≤ ENNReal.ofReal (C * r ^ s)) →
      ∀ r : ℝ, 0 < r → r ≤ R^2 →
        r ^ ((s-(j:ℝ))/2) / A ≤ (γ.restrict (times (2*R))).real (Ioo (t-r) (t+r)) ∧
        (γ.restrict (times (2*R))).real (Ioo (t-r) (t+r)) ≤ A * r ^ ((s-(j:ℝ))/2) := by
  obtain ⟨A,hA,h⟩ := product_time_growth hs hC
  refine ⟨A,hA,?_⟩
  intro γ _ R hR x t ht hg r hr hrR
  obtain ⟨hl,hu⟩ := h γ x t (5*R) (by positivity) hg r hr (by nlinarith [sq_pos_of_pos hR])
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (inner_time_interval ht hrR)]
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  constructor
  · simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ ((s-(j:ℝ))/2) / A)]
      using ENNReal.toReal_mono hf hl
  · simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ A * r ^ ((s-(j:ℝ))/2))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
end Parabolic
