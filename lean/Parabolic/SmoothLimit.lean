-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing
public import Parabolic.SchwartzBound

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ} {v : Point k → ℝ} {φ : Point k → ℂ}

namespace SmLim

/-- Bound the translated test by the height weight in q and a fixed
polynomial in y, uniformly for the small dilations. -/
theorem translated_bound (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ A : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y q : Point k,
      ‖φ (q + scale r y)‖ ≤ A * (1 + gauge y)^(k+4) * heightWeight k q := by
  have hc' : HasCompactSupport (fun z => ‖φ z‖) :=
    hc.comp_left (g := fun a : ℂ => ‖a‖) norm_zero
  let w := fun z => ‖φ z‖ * (1 + gauge z)^(k+4)
  have hw : HasCompactSupport w := hc'.mul_right
  have hcont : Continuous w := hφ.norm.mul ((continuous_const.add continuous_gauge).pow _)
  obtain ⟨A,hA⟩ := hw.exists_bound_of_continuous hcont
  refine ⟨A,?_⟩
  intro r hr hle y q
  let z := q + scale r y
  have hq := gauge_nonneg q
  have hy := gauge_nonneg y
  have hz := gauge_nonneg z
  have htri : gauge q ≤ gauge z + gauge y := by
    have h := gauge_add_le (q + scale r y) (-(scale r y))
    rw [← sub_eq_add_neg, add_sub_cancel_right, gauge_neg, gauge_scale hr] at h
    exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left hy hle))
  have hbase : 1 + gauge q ≤ (1 + gauge z) * (1 + gauge y) := by
    linarith only [htri, mul_nonneg hz hy]
  have hb : ‖φ z‖ * (1 + gauge z)^(k+4) ≤ A :=
    (le_abs_self (w z)).trans (by rw [← Real.norm_eq_abs]; exact hA z)
  rw [heightWeight, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖φ z‖ * ((1 + gauge z) * (1 + gauge y))^(k+4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem measurable_pair (hm : Measurable v) (hφ : Continuous φ) (r : ℝ) :
    Measurable (fun z : Point k × Point k => (v z.2 : ℂ) * φ (z.2 + scale r z.1)) := by
  have hs : Continuous (scale r : Point k → Point k) := by unfold scale; fun_prop
  exact (Complex.continuous_ofReal.measurable.comp (hm.comp measurable_snd)).mul
    (hφ.comp (continuous_snd.add (hs.comp continuous_fst))).measurable

theorem pointwise_limit (v : Point k → ℝ) (hφ : Continuous φ) (y q : Point k) :
    Tendsto (fun r : ℝ => (v q : ℂ) * φ (q + scale r y)) (𝓝[>] 0)
      (𝓝 ((v q : ℂ) * φ q)) := by
  have hc : Continuous (fun r : ℝ => (v q : ℂ) * φ (q + scale r y)) := by
    unfold scale
    fun_prop
  have h0 : scale 0 y = 0 := by simp [scale]
  simpa only [h0, add_zero] using hc.continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi 0)

/-- The first dominated convergence step, together with a single polynomial
bound for the resulting inner integral as a function of y. -/
theorem inner_estimates (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∀ y : Point k, Tendsto (fun r : ℝ => ∫ q, (v q : ℂ) * φ (q + scale r y))
      (𝓝[>] 0) (𝓝 (∫ q, (v q : ℂ) * φ q))) ∧
    ∃ D : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : Point k,
      ‖∫ q, (v q : ℂ) * φ (q + scale r y)‖ ≤ D * (1 + gauge y)^(k+4) := by
  obtain ⟨A,hA⟩ := translated_bound hφ hc
  let W := fun q => |v q| * heightWeight k q
  let F := fun (r : ℝ) (y q : Point k) => (v q : ℂ) * φ (q + scale r y)
  let M := fun y : Point k => A * (1 + gauge y)^(k+4)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using ⟨hr.1,hr.2.le⟩
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y q, ‖F r y q‖ ≤ M y * W q := by
    filter_upwards [hsmall] with r hr
    intro y q
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hA r hr.1 hr.2 y q) (abs_nonneg _)).trans_eq ?_
    unfold M W
    ring
  constructor
  · intro y
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun r => F r y) (f := fun q => (v q : ℂ) * φ q)
      (fun q => M y * W q) ?_ ?_ (hv.const_mul (M y)) ?_
    · exact Eventually.of_forall fun r =>
        ((measurable_pair hm hφ r).comp measurable_prodMk_left).aestronglyMeasurable
    · exact hb.mono fun _ hr => Eventually.of_forall (hr y)
    · exact Eventually.of_forall (pointwise_limit v hφ y)
  · refine ⟨A * (∫ q, W q),?_⟩
    filter_upwards [hb] with r hr
    intro y
    have h : Integrable (fun q => M y * W q) volume := hv.const_mul _
    refine (norm_integral_le_of_norm_le h (Eventually.of_forall (hr y))).trans_eq ?_
    rw [integral_const_mul]
    exact mul_right_comm _ _ _

end SmLim

/-- A Schwartz profile of mass one recovers the height pairing as the
dilation tends to zero, for every continuous compactly supported test. -/
theorem smooth_limit (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (g : 𝓢(Point k, ℂ)) (hg : (∫ y, g y) = 1)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => ∫ y, g y * (∫ q, (v q : ℂ) * φ (q + scale r y)))
      (𝓝[>] 0) (𝓝 (∫ q, (v q : ℂ) * φ q)) := by
  obtain ⟨hinner,D,hbound⟩ := SmLim.inner_estimates hm hv hφ hc
  let I := ∫ q, (v q : ℂ) * φ q
  let F := fun (r : ℝ) (y : Point k) => g y * (∫ q, (v q : ℂ) * φ (q + scale r y))
  have hlim : Tendsto (fun r => ∫ y, F r y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, g y * I)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun y => g y * I)
      (fun y => D * (‖g y‖ * (1 + gauge y)^(k+4))) ?_ ?_
      ((schwartz_integrable_weight g (k+4)).const_mul D) ?_
    · refine Eventually.of_forall fun r => ?_
      have hm' : StronglyMeasurable
          (fun y => ∫ q, (v q : ℂ) * φ (q + scale r y)) :=
        (SmLim.measurable_pair hm hφ r).stronglyMeasurable.integral_prod_right'
      exact (g.continuous.stronglyMeasurable.mul hm').aestronglyMeasurable
    · filter_upwards [hbound] with r hr
      refine Eventually.of_forall fun y => ?_
      unfold F
      rw [norm_mul, mul_left_comm D]
      exact mul_le_mul_of_nonneg_left (hr y) (norm_nonneg _)
    · exact Eventually.of_forall fun y => (hinner y).const_mul (g y)
  rw [integral_mul_const, hg, one_mul] at hlim
  exact hlim

end Parabolic
