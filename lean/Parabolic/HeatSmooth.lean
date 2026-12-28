-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Parabolic

/-- A one-sided exponential cutoff times an arbitrary real power. -/
def heatProfile (a t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ a * Real.exp (-t⁻¹)

theorem heatProfile_nonpos (a : ℝ) {t : ℝ} (ht : t ≤ 0) : heatProfile a t = 0 :=
  ite_eq_left ht

theorem tendsto_heatProfile_zero (a : ℝ) :
    Tendsto (heatProfile a) (𝓝 0) (𝓝 0) := by
  unfold heatProfile
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-a) 1 zero_lt_one).comp
    tendsto_inv_nhdsGT_zero
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv,
    neg_one_mul]

/-- The derivative stays in the span of the same family, with two shifted
exponents. At zero its difference quotient is itself a shifted profile. -/
theorem hasDerivAt_heatProfile (a t : ℝ) :
    HasDerivAt (heatProfile a)
      (a * heatProfile (a - 1) t + heatProfile (a - 2) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [heatProfile_nonpos _ ht.le, heatProfile_nonpos _ ht.le, mul_zero, add_zero]
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy
    exact heatProfile_nonpos _ hy.le
  · rw [heatProfile_nonpos _ le_rfl, heatProfile_nonpos _ le_rfl, mul_zero, add_zero,
      hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_heatProfile_zero (a - 1)).mono_left inf_le_left).congr fun y => ?_
    rw [slope_def_field, heatProfile_nonpos _ le_rfl, sub_zero, sub_zero]
    rcases le_or_gt y 0 with hy | hy
    · rw [heatProfile_nonpos _ hy, heatProfile_nonpos _ hy, zero_div]
    · simp only [heatProfile, ite_eq_right hy.not_ge, Real.rpow_sub hy, Real.rpow_one]
      ring
  · have hp : HasDerivAt (fun y : ℝ => y ^ a) (a * t ^ (a - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hd := hp.mul (hasDerivAt_inv ht.ne').neg.exp
    convert hd.congr_of_eventuallyEq _ using 1
    · simp only [heatProfile, ite_eq_right ht.not_ge, Real.rpow_sub ht, Real.rpow_two,
        Pi.neg_apply]
      ring
    · filter_upwards [lt_mem_nhds ht] with y hy
      exact ite_eq_right hy.not_ge

theorem differentiable_heatProfile (a : ℝ) : Differentiable ℝ (heatProfile a) :=
  fun t => (hasDerivAt_heatProfile a t).differentiableAt

theorem contDiff_heatProfile (a : ℝ) : ContDiff ℝ ∞ (heatProfile a) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) ⊤
  induction m generalizing a with
  | zero => exact contDiff_zero.2 (differentiable_heatProfile a).continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨differentiable_heatProfile a, by simp, ?_⟩
    have he : deriv (heatProfile a) =
        fun t => a * heatProfile (a - 1) t + heatProfile (a - 2) t :=
      funext fun t => (hasDerivAt_heatProfile a t).deriv
    rw [he]
    exact (contDiff_const.mul (ih (a - 1))).add (ih (a - 2))

variable {d : ℕ} {z : Point d}

/-- Scalar forward-time part of the heat kernel. -/
def heatSide (s : ℝ) (z : Point d) : ℝ :=
  if 0 < z.2 then
    z.2 ^ (-(s + 1) / 2) * Real.exp (-(‖z.1‖ ^ 2) / (4 * z.2))
  else 0

theorem heatSide_eq_profile (s : ℝ) (hx : z.1 ≠ 0) :
    heatSide s z = (‖z.1‖ ^ 2 / 4) ^ (-(s + 1) / 2) *
      heatProfile (-(s + 1) / 2) (z.2 / (‖z.1‖ ^ 2 / 4)) := by
  have hq : 0 < ‖z.1‖ ^ 2 / 4 := by positivity
  rcases le_or_gt z.2 0 with ht | ht
  · rw [heatSide, ite_eq_right (not_lt.mpr ht),
      heatProfile_nonpos _ (div_nonpos_of_nonpos_of_nonneg ht hq.le), mul_zero]
  · have hw := div_pos ht hq
    rw [heatSide, ite_eq_left ht, heatProfile, ite_eq_right hw.not_ge, ← mul_assoc,
      ← Real.mul_rpow hq.le hw.le, mul_div_cancel₀ _ hq.ne', inv_div]
    congr 2
    ring

theorem heat_eq_sides (s : ℝ) (z : Point d) :
    heat s z = heatSide s z + heatSide s (z.1, -z.2) := by
  rcases lt_trichotomy z.2 0 with ht | ht | ht
  · simp [heat, heatSide, ht.ne, ht.not_gt, ht, abs_of_neg ht]
  · simp [heat, heatSide, ht]
  · simp [heat, heatSide, ht.ne', ht, ht.not_gt, abs_of_pos ht]

theorem forwardHeat_eq_side (s : ℝ) (z : Point d) :
    forwardHeat s z = heatSide s z • z.1 := by
  by_cases ht : 0 < z.2
  · simp [forwardHeat, evenHeat, heat, heatSide, ht, ht.ne', abs_of_pos ht]
  · simp [forwardHeat, heatSide, ht]

/-- Near a nonzero spatial point, factor out a smooth spatial power and
compose the flat profile with signed time divided by the spatial scale. -/
theorem contDiffAt_heatSide (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (heatSide s) z := by
  have ht : ContDiffAt ℝ ∞ (fun y : Point d => y.2) z := contDiffAt_snd
  have hx : ContDiffAt ℝ ∞ (fun y : Point d => ‖y.1‖ ^ 2) z := contDiffAt_fst.norm_sq ℝ
  by_cases h0 : z.1 = 0
  · have ht0 : z.2 ≠ 0 := fun h => hz (Prod.ext h0 h)
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto z).eventually_lt_const hneg] with y hy
      exact ite_eq_right hy.not_gt
    · have he : ContDiffAt ℝ ∞ (fun y : Point d =>
          -(‖y.1‖ ^ 2) / (4 * y.2)) z :=
        hx.neg.div (contDiffAt_const.mul ht) (by change (4 : ℝ) * z.2 ≠ 0; positivity)
      have hp : ContDiffAt ℝ ∞ (fun y : Point d => y.2 ^ (-(s + 1) / 2)) z :=
        ht.rpow_const_of_ne ht0
      refine (hp.mul he.exp).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto z).eventually_const_lt hpos] with y hy
      exact ite_eq_left hy
  · let Q := fun y : Point d => ‖y.1‖ ^ 2 / 4
    have hQ : ContDiffAt ℝ ∞ Q z := hx.div_const 4
    have hn : Q z ≠ 0 := by unfold Q; positivity
    have hpow : ContDiffAt ℝ ∞ (fun y => Q y ^ (-(s + 1) / 2)) z :=
      hQ.rpow_const_of_ne hn
    have hw : ContDiffAt ℝ ∞ (fun y : Point d => y.2 / Q y) z := ht.div hQ hn
    have hg := (contDiff_heatProfile (-(s + 1) / 2)).contDiffAt.comp z hw
    refine (hpow.mul hg).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.tendsto z).eventually (eventually_ne_nhds h0)] with y hy
    exact heatSide_eq_profile s hy

theorem contDiffAt_heat (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (heat s) z := by
  let flipTime := fun y : Point d => (y.1, -y.2)
  have hflip : ContDiffAt ℝ ∞ flipTime z := contDiffAt_fst.prodMk contDiffAt_snd.neg
  have hne : flipTime z ≠ 0 := by
    intro he
    apply hz
    have h := congrArg flipTime he
    change z = ((0 : Space d), (0 : ℝ))
    simpa [flipTime] using h
  have hback := (contDiffAt_heatSide s hne).comp z hflip
  exact ((contDiffAt_heatSide s hz).add hback).congr_of_eventuallyEq
    (Eventually.of_forall (heat_eq_sides s))

theorem contDiffAt_evenHeat (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (evenHeat s) z :=
  (contDiffAt_heat s hz).smul contDiffAt_fst

theorem contDiffAt_forwardHeat (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (forwardHeat s) z :=
  ((contDiffAt_heatSide s hz).smul contDiffAt_fst).congr_of_eventuallyEq
    (Eventually.of_forall (forwardHeat_eq_side s))

theorem contDiffAt_one_evenHeat (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (evenHeat s) z :=
  (contDiffAt_evenHeat s hz).of_le (by simp)

theorem contDiffAt_one_forwardHeat (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (forwardHeat s) z :=
  (contDiffAt_forwardHeat s hz).of_le (by simp)

theorem contDiffOn_evenHeat (s : ℝ) :
    ContDiffOn ℝ ∞ (evenHeat s) ({0}ᶜ : Set (Point d)) :=
  fun _ hz => (contDiffAt_evenHeat s hz).contDiffWithinAt

theorem contDiffOn_forwardHeat (s : ℝ) :
    ContDiffOn ℝ ∞ (forwardHeat s) ({0}ᶜ : Set (Point d)) :=
  fun _ hz => (contDiffAt_forwardHeat s hz).contDiffWithinAt

end Parabolic
