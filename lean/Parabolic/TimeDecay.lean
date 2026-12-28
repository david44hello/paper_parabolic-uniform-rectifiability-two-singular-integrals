-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Parabolic

/-- A strict volume threshold suffices for geometric decay to imply a power bound.
If the power bound fails, the mass must satisfy every successive decay estimate. -/
private theorem time_decay_bound {A B D : ℝ} (hA : 1 < A) (hB : 0 < B) (hD : 0 < D)
    {u m : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal B)
    (hd : ∀ n : ℕ, u < ENNReal.ofReal (D * (A⁻¹) ^ n) →
      m ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * B)) :
    m ≤ ENNReal.ofReal (2 * B) * (u / ENNReal.ofReal D) ^ (Real.log 2 / Real.log A) := by
  have hA₀ := zero_lt_one.trans hA
  have hθ : 0 < Real.log 2 / Real.log A :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hA)
  have hp (n : ℕ) :
      ((A⁻¹) ^ n) ^ (Real.log 2 / Real.log A) = (1 / 2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast_mul (inv_pos.mpr hA₀).le, mul_comm (n : ℝ),
      Real.rpow_mul_natCast (inv_pos.mpr hA₀).le, Real.inv_rpow hA₀.le,
      Real.log_div_log, Real.rpow_logb hA₀ hA.ne' zero_lt_two, one_div]
  by_contra! hbad
  have hall (n : ℕ) : m ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * B) := by
    induction n with
    | zero => simpa using hm
    | succ n ih =>
      apply hd
      by_contra! hlarge
      have hr : ENNReal.ofReal ((A⁻¹) ^ (n + 1)) ≤ u / ENNReal.ofReal D := by
        rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hD).ne')
          (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity), mul_comm]
        exact hlarge
      apply hbad.not_ge
      refine ih.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hr hθ.le) zero_le))
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), hp,
        ← ENNReal.ofReal_mul (by positivity), pow_succ]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have ht := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const B)
  have hz := ge_of_tendsto' ht hall
  rw [zero_mul, ENNReal.ofReal_zero] at hz
  exact hbad.not_ge (hz.trans zero_le)

/-- Geometric decay on open time sets implies the power estimate for the time
projection of each ball below the diameter. -/
theorem power_of_time_decay {d : ℕ} {A C s : ℝ} {μ : Measure (Point d)}
    (hA : 1 < A) (hC : 0 < C)
    (hg : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
      μ (ball par p R) ≤ ENNReal.ofReal (C * R ^ s))
    (hd : ∀ n : ℕ, ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
      ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal (R ^ 2 * (A⁻¹) ^ n) →
        μ (ball par p R ∩ Prod.snd ⁻¹' U) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (C * R ^ s))) :
    Power μ s (4 * C) (Real.log 2 / Real.log A) := by
  intro p hp R hR hbelow U _
  have hB : 0 < C * R ^ s := mul_pos hC (Real.rpow_pos_of_pos hR s)
  have hm : μ (ball par p R ∩ Prod.snd ⁻¹' U) ≤ ENNReal.ofReal (C * R ^ s) :=
    (measure_mono inter_subset_left).trans (hg p hp R hR hbelow)
  have hstrict (n : ℕ) (hU : volume U < ENNReal.ofReal (R ^ 2 * (A⁻¹) ^ n)) :
      μ (ball par p R ∩ Prod.snd ⁻¹' U) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (C * R ^ s)) := by
    obtain ⟨O, hsub, ho, hO⟩ := Set.exists_isOpen_lt_of_lt _ _ hU
    refine le_trans (measure_mono ?_) (hd n p hp R hR hbelow O ho hO.le)
    exact fun _ hq => ⟨hq.1, hsub hq.2⟩
  refine (time_decay_bound hA hB (pow_pos hR 2) hm hstrict).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le

end Parabolic
