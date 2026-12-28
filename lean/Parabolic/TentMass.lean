-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeTent

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.TimeTent

variable {w : ℝ} {j : ℤ} {t : ℝ}

theorem hat_continuous (_hw : 0 < w) (j : ℤ) : Continuous (hat w j) := by
  unfold hat
  fun_prop

theorem hat_nonneg (_hw : 0 < w) (j : ℤ) (t : ℝ) : 0 ≤ hat w j t := le_max_right _ _

theorem hat_le_one (_hw : 0 < w) (j : ℤ) (t : ℝ) : hat w j t ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem hat_pos_iff (hw : 0 < w) : 0 < hat w j t ↔ |t - (j : ℝ) * w| < w := by
  have he : t / w - (j : ℝ) = (t - (j : ℝ) * w) / w := by
    rw [sub_div, mul_div_cancel_right₀ _ hw.ne']
  simp only [hat, he, lt_max_iff, lt_self_iff_false, or_false, sub_pos,
    abs_div, abs_of_pos hw, div_lt_one hw]

theorem hat_lip (hw : 0 < w) (j : ℤ) (t u : ℝ) :
    |hat w j t - hat w j u| ≤ |t-u| / w := by
  unfold hat
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hw]
  · rw [sub_self, abs_zero]
    positivity

/-- The only possible nonzero indices are the left endpoint of the
current interval and its successor, also for negative times. -/
theorem hat_index (hw : 0 < w) (hne : hat w j t ≠ 0) :
    j = ⌊t / w⌋ ∨ j = ⌊t / w⌋ + 1 := by
  have hp := lt_of_le_of_ne (hat_nonneg hw j t) hne.symm
  have h : |t / w - (j : ℝ)| < 1 := sub_pos.mp
    ((lt_max_iff.mp hp).resolve_right (lt_irrefl _))
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hlo : ⌊t / w⌋ ≤ j := Int.floor_le_iff.mpr (by linarith)
  have hhi : j - 1 ≤ ⌊t / w⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

theorem hat_floor_add_succ (_hw : 0 < w) (t : ℝ) :
    hat w ⌊t / w⌋ t + hat w (⌊t / w⌋ + 1) t = 1 := by
  have hl := Int.floor_le (t / w)
  have hu := Int.lt_floor_add_one (t / w)
  unfold hat
  rw [Int.cast_add, Int.cast_one, abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonpos (sub_nonpos.mpr hu.le), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem hasSum_hat (hw : 0 < w) (t : ℝ) : HasSum (fun j : ℤ => hat w j t) 1 := by
  let i := ⌊t / w⌋
  have hsum : HasSum (fun j : ℤ => hat w j t) (∑ j ∈ ({i, i+1} : Finset ℤ), hat w j t) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    by_contra hne
    exact hj (by simpa only [Finset.mem_insert, Finset.mem_singleton, i] using hat_index hw hne)
  rw [Finset.sum_pair (by omega : i ≠ i + 1)] at hsum
  rwa [← hat_floor_add_succ hw t]

theorem tsum_hat (hw : 0 < w) (t : ℝ) : (∑' j : ℤ, hat w j t) = 1 :=
  (hasSum_hat hw t).tsum_eq

private def tent (x : ℝ) : ℝ := max (1 - |x|) 0

private theorem tent_neg (x : ℝ) : tent (-x) = tent x := by simp [tent]

private theorem tent_refine_nonneg {x : ℝ} (hx : 0 ≤ x) :
    tent x = tent (2*x) + (tent (2*x+1) + tent (2*x-1))/2 := by
  have hzero : tent (2*x+1) = 0 := by
    rw [tent, abs_of_nonneg (by positivity), max_eq_right (by linarith)]
  rw [hzero, zero_add]
  unfold tent
  rw [abs_of_nonneg hx, abs_of_nonneg (by positivity : 0 ≤ 2*x)]
  rcases le_total (2*x) 1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    rcases le_total x 1 with hu | hu
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      norm_num

private theorem tent_refine (x : ℝ) :
    tent x = tent (2*x) + (tent (2*x+1) + tent (2*x-1))/2 := by
  rcases le_total 0 x with hx | hx
  · exact tent_refine_nonneg hx
  have h := tent_refine_nonneg (neg_nonneg.mpr hx)
  rw [tent_neg, show 2 * -x + 1 = -(2*x-1) by ring,
    show 2 * -x - 1 = -(2*x+1) by ring, mul_neg, tent_neg, tent_neg, tent_neg,
    add_comm (tent (2*x-1))] at h
  exact h

/-- Halving the width gives the central hat and half of each neighboring hat. -/
theorem hat_refine (hw : 0 < w) (j : ℤ) (t : ℝ) :
    hat w j t = hat (w/2) (2*j) t +
      (hat (w/2) (2*j-1) t + hat (w/2) (2*j+1) t)/2 := by
  have he : t / (w/2) = 2 * (t / w) := by field_simp
  change tent (t / w - (j : ℝ)) = tent (t / (w/2) - ((2*j : ℤ) : ℝ)) +
    (tent (t / (w/2) - ((2*j-1 : ℤ) : ℝ)) + tent (t / (w/2) - ((2*j+1 : ℤ) : ℝ)))/2
  push_cast
  rw [he, tent_refine (t / w - (j : ℝ))]
  ring_nf

variable (ν : Measure ℝ)

theorem mass_nonneg (hw : 0 < w) (j : ℤ) : 0 ≤ mass ν w j :=
  integral_nonneg (hat_nonneg hw j)

/-- A bounded time support gives one explicit finite interval of indices. -/
theorem mass_support_subset (hw : 0 < w) (hν : ∀ᵐ t ∂ν, |t| ≤ 4) :
    Function.support (mass ν w) ⊆ Icc ⌊-4 / w⌋ (⌊4 / w⌋ + 1) := by
  intro j hj
  by_contra hn
  apply hj
  unfold mass
  apply integral_eq_zero_of_ae
  filter_upwards [hν] with t ht
  change hat w j t = 0
  by_contra hne
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hlo := Int.floor_mono (div_le_div_of_nonneg_right hl hw.le)
  have hhi := Int.floor_mono (div_le_div_of_nonneg_right hu hw.le)
  apply hn
  rw [mem_Icc]
  rcases hat_index hw hne with he | he <;> omega

theorem mass_support_finite (hw : 0 < w) (hν : ∀ᵐ t ∂ν, |t| ≤ 4) :
    (Function.support (mass ν w)).Finite :=
  (Set.finite_Icc _ _).subset (mass_support_subset ν hw hν)

variable [IsFiniteMeasure ν]

theorem hat_integrable (hw : 0 < w) (j : ℤ) : Integrable (hat w j) ν := by
  refine (integrable_const (1 : ℝ)).mono' (hat_continuous hw j).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (hat_nonneg hw j t)]
  exact hat_le_one hw j t

theorem mass_refine (hw : 0 < w) (j : ℤ) :
    mass ν w j = mass ν (w/2) (2*j) +
      (mass ν (w/2) (2*j-1) + mass ν (w/2) (2*j+1))/2 := by
  have hi := hat_integrable ν (half_pos hw)
  have ha : Integrable (fun t => hat (w/2) (2*j-1) t + hat (w/2) (2*j+1) t) ν :=
    (hi (2*j-1)).add (hi (2*j+1))
  unfold mass
  simp_rw [hat_refine hw j]
  rw [integral_add (hi (2*j)) (ha.div_const 2), integral_div,
    integral_add (hi (2*j-1)) (hi (2*j+1))]

/-- The total mass is preserved at every positive width, without any
bounded-support assumption on the finite measure. -/
theorem hasSum_mass (hw : 0 < w) : HasSum (mass ν w) (ν.real univ) := by
  have hi : Integrable (fun t => ∑' j : ℤ, hat w j t) ν := by
    simp only [tsum_hat hw]
    exact integrable_const _
  have he := hasSum_integral_of_dominated_convergence (μ := ν) (F := hat w)
    (f := fun _ => 1) (hat w)
    (fun j => (hat_continuous hw j).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun t => (Real.norm_of_nonneg (hat_nonneg hw j t)).le)
    (Eventually.of_forall fun t => (hasSum_hat hw t).summable) hi
    (Eventually.of_forall (hasSum_hat hw))
  rw [integral_const, smul_eq_mul, mul_one] at he
  exact he

theorem tsum_mass (hw : 0 < w) : (∑' j : ℤ, mass ν w j) = ν.real univ :=
  (hasSum_mass ν hw).tsum_eq

end Parabolic.TimeTent
