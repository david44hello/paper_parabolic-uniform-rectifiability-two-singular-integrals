-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing
public import Parabolic.WeightEnvelope

@[expose] public section
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ} {r R : ℝ} {v : Point k → ℝ} {g : 𝓢(Point k, ℂ)}

/-- At a fixed positive scale the translated weight admits one envelope
for all centers in a bounded gauge ball, including scales below one. -/
theorem heightWeight_scale_par_le (hr : 0 < r) (hR : 0 < R)
    {p : Point k} (hp : gauge p ≤ R) (q : Point k) :
    heightWeight k (scale r⁻¹ (par p q)) ≤
      ((1 + R) * (1 + r)) ^ (k + 4) * heightWeight k q := by
  let z := scale r⁻¹ (par p q)
  have hz := gauge_nonneg z
  have hq := gauge_nonneg q
  have he : r * gauge z = gauge (par p q) := by
    rw [show z = scale r⁻¹ (par p q) from rfl, gauge_scale (inv_pos.mpr hr),
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have ht := par_triangle q p 0
  rw [gauge_par_comm q p, show par q 0 = q from sub_zero q,
    show par p 0 = p from sub_zero p] at ht
  have hbase : 1 + gauge q ≤ (1 + gauge z) * ((1 + R) * (1 + r)) := by
    calc
      _ ≤ 1 + R + r * gauge z := by rw [he]; linarith only [ht, hp]
      _ ≤ (1 + R) * (1 + r * gauge z) := by
        linarith only [mul_nonneg hR.le (mul_nonneg hr.le hz)]
      _ ≤ (1 + R) * ((1 + r) * (1 + gauge z)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hr, hz]) (by positivity)
      _ = _ := by ring
  change heightWeight k z ≤ _
  rw [heightWeight, heightWeight, Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase _

theorem scaledProfile_bound
    (hbound : ∃ A : ℝ, 0 < A ∧ ∀ q, ‖g q‖ ≤ A * heightWeight k q)
    (hr : 0 < r) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : Point k, gauge p ≤ R → ∀ q,
      ‖scaledProfile g r (par p q)‖ ≤ D * heightWeight k q := by
  obtain ⟨A, hA, hg⟩ := hbound
  refine ⟨r ^ (-(k : ℝ) - 2) * A * ((1 + R) * (1 + r)) ^ (k + 4), by positivity, ?_⟩
  intro p hp q
  have hc := Real.rpow_nonneg hr.le (-(k : ℝ) - 2)
  rw [scaledProfile, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
    mul_assoc (_ * A), mul_assoc _ A]
  exact mul_le_mul_of_nonneg_left ((hg _).trans
    (mul_le_mul_of_nonneg_left (heightWeight_scale_par_le hr hR hp q) hA.le)) hc

theorem continuous_scaledProfile (g : 𝓢(Point k, ℂ)) (r : ℝ) :
    Continuous (scaledProfile g r) := by
  have hs : Continuous (scale (d := k) r⁻¹) := by unfold scale; fun_prop
  exact continuous_const.mul (g.continuous.comp hs)

/-- A single integrable bound works throughout a neighborhood of the center. -/
theorem smoothHeight_domination
    (hbound : ∃ A : ℝ, 0 < A ∧ ∀ q, ‖g q‖ ≤ A * heightWeight k q)
    (hr : 0 < r) (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (p : Point k) :
    ∃ bound : Point k → ℝ, Integrable bound volume ∧ ∀ᶠ x in 𝓝 p, ∀ q,
      ‖(v q : ℂ) * scaledProfile g r (par x q)‖ ≤ bound q := by
  have hR : 0 < gauge p + 1 := add_pos_of_nonneg_of_pos (gauge_nonneg p) zero_lt_one
  obtain ⟨D, _, hD⟩ := scaledProfile_bound hbound hr hR
  refine ⟨fun q => D * (|v q| * heightWeight k q), hv.const_mul D, ?_⟩
  filter_upwards [(continuous_gauge.tendsto p).eventually_lt_const (lt_add_one (gauge p))]
    with x hx
  intro q
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hD x hx.le q) (abs_nonneg _)

theorem smoothHeight_integrable
    (hbound : ∃ A : ℝ, 0 < A ∧ ∀ q, ‖g q‖ ≤ A * heightWeight k q)
    (hr : 0 < r) (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume) (p : Point k) :
    Integrable (fun q => (v q : ℂ) * scaledProfile g r (par p q)) volume := by
  obtain ⟨bound, hi, hb⟩ := smoothHeight_domination hbound hr hv p
  have hc : Continuous (fun q => scaledProfile g r (par p q)) :=
    (continuous_scaledProfile g r).comp (continuous_const.sub continuous_id)
  have hm' : Measurable (fun q => (v q : ℂ)) := Complex.continuous_ofReal.measurable.comp hm
  exact hi.mono' (hm'.mul hc.measurable).aestronglyMeasurable
    (Eventually.of_forall hb.self_of_nhds)

/-- The height itself need only be measurable and integrable with the
prescribed weight. Continuity comes from the translated profile. -/
theorem continuous_smoothHeight
    (hbound : ∃ A : ℝ, 0 < A ∧ ∀ q, ‖g q‖ ≤ A * heightWeight k q)
    (hr : 0 < r) (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume) :
    Continuous (smoothHeight v g r) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨bound, hi, hb⟩ := smoothHeight_domination hbound hr hv p
  refine continuousAt_of_dominated
    (F := fun x q => (v q : ℂ) * scaledProfile g r (par x q))
    (Eventually.of_forall fun x => (smoothHeight_integrable hbound hr hm hv x).aestronglyMeasurable)
    (hb.mono fun _ hx => Eventually.of_forall hx) hi ?_
  refine Eventually.of_forall fun q => Continuous.continuousAt ?_
  exact continuous_const.mul ((continuous_scaledProfile g r).comp (continuous_id.sub continuous_const))

end Parabolic
