-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarDerivative
public import Parabolic.Normalize
public import Parabolic.Symmetrize

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {r u : ℝ}

/-- The lower radial cutoff, with transition on the interval from one to two. -/
def χ (u : ℝ) : ℝ := Real.smoothTransition (u - 1)

theorem χ_eq_zero (hu : u ≤ 1) : χ u = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu)

theorem χ_eq_one (hu : 2 ≤ u) : χ u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u - 1)

theorem χ_nonneg (u : ℝ) : 0 ≤ χ u := Real.smoothTransition.nonneg _

theorem χ_le_one (u : ℝ) : χ u ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_χ : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem χ_hasDerivAt_zero (hu : χ u = 0 ∨ χ u = 1) : HasDerivAt χ 0 u := by
  have hd : deriv χ u = 0 := by
    rcases hu with h | h
    · have hm : IsLocalMin χ u := Eventually.of_forall fun v => h.trans_le (χ_nonneg v)
      exact hm.deriv_eq_zero
    · have hm : IsLocalMax χ u := Eventually.of_forall fun v => (χ_le_one v).trans_eq h.symm
      exact hm.deriv_eq_zero
  exact hd ▸ (contDiff_χ.differentiable (by simp) u).hasDerivAt

def scalarLowerPrimitive (s r : ℝ) (z : Point d) : ℝ :=
  z.2 * gauge z ^ (-s) * χ (gauge z / r)

/-- Differentiate the entire cutoff primitive in the time coordinate. -/
def scalarLower (s r : ℝ) (z : Point d) : ℝ :=
  deriv (fun t => scalarLowerPrimitive s r (z.1, t)) z.2

private theorem smooth_gauge_at {z : Point d} (hz : 0 < gauge z) :
    ContDiffAt ℝ ∞ gauge z := by
  have h : ContDiff ℝ ∞ (fun x : Point d => ‖x.1‖ ^ 4 + 16 * x.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hp : 0 < ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := by rw [← gauge_fourth]; positivity
  exact (h.contDiffAt.sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne'

private theorem scalarLowerPrimitive_eventually_zero (s : ℝ) (hr : 0 < r) {z : Point d}
    (hz : gauge z < r) : scalarLowerPrimitive s r =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_gauge.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  rw [scalarLowerPrimitive, χ_eq_zero ((div_le_one hr).mpr (le_of_lt hw)), mul_zero]

theorem contDiff_scalarLowerPrimitive (s : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (scalarLowerPrimitive s r : Point d → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : gauge z < r
  · exact contDiffAt_const.congr_of_eventuallyEq (scalarLowerPrimitive_eventually_zero s hr hz)
  have hp := hr.trans_le (le_of_not_gt hz)
  have hg := smooth_gauge_at hp
  exact (contDiffAt_snd.mul (hg.rpow_const_of_ne hp.ne')).mul
    (contDiff_χ.contDiffAt.comp z (hg.div_const r))

private theorem scalarLower_fderiv (s : ℝ) (hr : 0 < r) (z : Point d) :
    HasDerivAt (fun t => scalarLowerPrimitive s r (z.1, t))
      (fderiv ℝ (scalarLowerPrimitive s r) z (0, 1)) z.2 := by
  have hd := (contDiff_scalarLowerPrimitive (d := d) s hr).differentiable (by simp) z
  exact hd.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))

theorem scalarLowerPrimitive_hasDerivAt (s : ℝ) (hr : 0 < r) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => scalarLowerPrimitive s r (x, u)) (scalarLower s r (x, t)) t := by
  rw [scalarLower, (scalarLower_fderiv s hr (x, t)).deriv]
  exact scalarLower_fderiv s hr (x, t)

theorem contDiff_scalarLower (s : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (scalarLower s r : Point d → ℝ) := by
  have he : (scalarLower s r : Point d → ℝ) =
      fun z => fderiv ℝ (scalarLowerPrimitive s r) z (0, 1) :=
    funext fun z => (scalarLower_fderiv s hr z).deriv
  rw [he]
  exact ((contDiff_scalarLowerPrimitive s hr).fderiv_right (by simp)).clm_apply contDiff_const

private theorem scalarLower_at_endpoint (s r : ℝ) {z : Point d} (hz : 0 < gauge z)
    (he : χ (gauge z / r) = 0 ∨ χ (gauge z / r) = 1) :
    scalarLower s r z = scalar s z * χ (gauge z / r) := by
  have hcurve := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have hd : HasFDerivAt gauge (fderiv ℝ gauge z) z :=
    ((smooth_gauge_at hz).differentiableAt (by simp)).hasFDerivAt
  have htime : HasDerivAt (fun t => gauge (z.1, t))
      (fderiv ℝ gauge z (0, 1)) z.2 :=
    hd.comp_hasDerivAt_of_eq z.2 hcurve rfl
  have hg : DifferentiableAt ℝ (fun t => gauge (z.1, t) / r) z.2 :=
    (htime.div_const r).differentiableAt
  have hχ : HasDerivAt (fun t => χ (gauge (z.1, t) / r)) 0 z.2 := by
    have h := (χ_hasDerivAt_zero he).comp z.2 hg.hasDerivAt
    rw [zero_mul] at h
    exact h
  have hn : (z.1, z.2) ≠ (0 : Point d) := by
    change z ≠ 0
    rintro rfl
    simp at hz
  have h := (scalar_hasDerivAt s z.1 z.2 hn).mul hχ
  rw [mul_zero, add_zero] at h
  exact h.deriv

theorem scalarLower_eq_zero (s : ℝ) (hr : 0 < r) {z : Point d} (hz : gauge z ≤ r) :
    scalarLower s r z = 0 := by
  rcases hz.lt_or_eq with h | h
  · have ht : Tendsto (fun t : ℝ => (z.1, t)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have he := (scalarLowerPrimitive_eventually_zero s hr h).comp_tendsto ht
    exact ((hasDerivAt_const z.2 (0 : ℝ)).congr_of_eventuallyEq he).deriv
  · have hχ := χ_eq_zero ((div_le_one hr).mpr h.le)
    rw [scalarLower_at_endpoint s r (hr.trans_eq h.symm) (Or.inl hχ), hχ, mul_zero]

theorem scalarLower_eq_scalar (s : ℝ) (hr : 0 < r) {z : Point d} (hz : 2 * r ≤ gauge z) :
    scalarLower s r z = scalar s z := by
  have hχ := χ_eq_one ((le_div_iff₀ hr).mpr hz)
  have hp : 0 < gauge z := lt_of_lt_of_le (by positivity) hz
  rw [scalarLower_at_endpoint s r hp (Or.inr hχ), hχ, mul_one]

theorem scalarLowerPrimitive_neg (s r : ℝ) (z : Point d) :
    scalarLowerPrimitive s r (-z) = -scalarLowerPrimitive s r z := by
  simp only [scalarLowerPrimitive, Prod.snd_neg, gauge_neg, neg_mul]

theorem scalarLower_neg (s : ℝ) (hr : 0 < r) (z : Point d) :
    scalarLower s r (-z) = scalarLower s r z := by
  have h := (scalarLowerPrimitive_hasDerivAt s hr (-z.1) (-z.2)).comp z.2
    (hasDerivAt_id' z.2).neg
  change HasDerivAt (fun t => scalarLowerPrimitive s r (-(z.1, t)))
    (scalarLower s r (-z) * -1) z.2 at h
  simp only [scalarLowerPrimitive_neg, mul_neg_one] at h
  exact neg_injective (h.unique (scalarLowerPrimitive_hasDerivAt s hr z.1 z.2).neg)

theorem scalarLowerPrimitive_scale (s r : ℝ) {a : ℝ} (ha : 0 < a) (z : Point d) :
    scalarLowerPrimitive s (a * r) (scale a z) =
      (a ^ 2 * a ^ (-s)) * scalarLowerPrimitive s r z := by
  rw [scalarLowerPrimitive, scalarLowerPrimitive, gauge_scale ha,
    Real.mul_rpow ha.le (gauge_nonneg z), mul_div_mul_left _ _ ha.ne']
  simp only [scale]
  ring

/-- Differentiating the dilation identity cancels the time factor a². -/
theorem scalarLower_scale (s : ℝ) (hr : 0 < r) {a : ℝ} (ha : 0 < a) (z : Point d) :
    scalarLower s (a * r) (scale a z) = a ^ (-s) * scalarLower s r z := by
  have h₁ := (scalarLowerPrimitive_hasDerivAt s (mul_pos ha hr) (a • z.1) (a ^ 2 * z.2)).comp
    z.2 ((hasDerivAt_id' z.2).const_mul (a ^ 2))
  change HasDerivAt (fun t => scalarLowerPrimitive s (a * r) (scale a (z.1, t)))
    (scalarLower s (a * r) (scale a z) * (a ^ 2 * 1)) z.2 at h₁
  simp only [scalarLowerPrimitive_scale s r ha, mul_one] at h₁
  have h₂ := (scalarLowerPrimitive_hasDerivAt s hr z.1 z.2).const_mul (a ^ 2 * a ^ (-s))
  have he : scalarLower s (a * r) (scale a z) * a ^ 2 =
      a ^ 2 * a ^ (-s) * scalarLower s r z := h₁.unique h₂
  apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
  rw [he]
  ring

theorem scalarLower_rescale (s : ℝ) (hr : 0 < r) (z : Point d) :
    scalarLower s r z = r ^ (-s) * scalarLower s 1 (scale r⁻¹ z) := by
  simpa only [mul_one, scale_scale_inv hr] using
    scalarLower_scale s zero_lt_one hr (scale r⁻¹ z)

/-- The unit annular primitive for the symmetric scalar piece. -/
def scalarPrimitive (s : ℝ) (z : Point d) : ℝ :=
  z.2 * gauge z ^ (-s) * (χ (2 * gauge z) - χ (gauge z))

theorem scalarPrimitive_eq_sub (s : ℝ) (z : Point d) :
    scalarPrimitive s z =
      scalarLowerPrimitive s (1 / 2) z - scalarLowerPrimitive s 1 z := by
  rw [scalarPrimitive, scalarLowerPrimitive, scalarLowerPrimitive, div_one,
    show gauge z / (1 / 2) = 2 * gauge z by ring, mul_sub]

theorem contDiff_scalarPrimitive (s : ℝ) :
    ContDiff ℝ ∞ (scalarPrimitive s : Point d → ℝ) := by
  rw [show (scalarPrimitive s : Point d → ℝ) =
    scalarLowerPrimitive s (1 / 2) - scalarLowerPrimitive s 1 from
      funext (scalarPrimitive_eq_sub s)]
  exact (contDiff_scalarLowerPrimitive s (by norm_num : (0 : ℝ) < 1 / 2)).sub
    (contDiff_scalarLowerPrimitive s zero_lt_one)

theorem scalarPrimitive_time_odd (s : ℝ) (x : Space d) (t : ℝ) :
    scalarPrimitive s (x, -t) = -scalarPrimitive s (x, t) := by
  simp [scalarPrimitive, gauge]

theorem scalarPrimitive_neg (s : ℝ) (z : Point d) :
    scalarPrimitive s (-z) = -scalarPrimitive s z := by
  simp only [scalarPrimitive, Prod.snd_neg, gauge_neg, neg_mul]

theorem scalarPrimitive_tsupport_subset (s : ℝ) :
    tsupport (scalarPrimitive s : Point d → ℝ) ⊆ {z | gauge z ∈ Icc (1 / 2) 2} := by
  refine closure_minimal ?_ (isClosed_Icc.preimage continuous_gauge)
  intro z hz
  change scalarPrimitive s z ≠ 0 at hz
  constructor
  · by_contra! h
    apply hz
    rw [scalarPrimitive, χ_eq_zero (by linarith : 2 * gauge z ≤ 1),
      χ_eq_zero (by linarith : gauge z ≤ 1), sub_self, mul_zero]
  · by_contra! h
    apply hz
    rw [scalarPrimitive, χ_eq_one (by linarith : 2 ≤ 2 * gauge z),
      χ_eq_one (by linarith : 2 ≤ gauge z), sub_self, mul_zero]

theorem hasCompactSupport_scalarPrimitive (s : ℝ) :
    HasCompactSupport (scalarPrimitive s : Point d → ℝ) := by
  refine (isCompact_closedBall (0 : Point d) 2).of_isClosed_subset (isClosed_tsupport _) ?_
  intro z hz
  have hu : gauge z ≤ 2 := (scalarPrimitive_tsupport_subset s hz).2
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ((spatial_le_gauge z).trans hu) ?_
  have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) hu 2)
  linarith only [ht]

theorem scalarPrimitive_hasDerivAt (s : ℝ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => scalarPrimitive s (x, u))
      (scalarLower s (1 / 2) (x, t) - scalarLower s 1 (x, t)) t := by
  simp_rw [scalarPrimitive_eq_sub]
  exact (scalarLowerPrimitive_hasDerivAt s (by norm_num : (0 : ℝ) < 1 / 2) x t).sub
    (scalarLowerPrimitive_hasDerivAt s zero_lt_one x t)

theorem deriv_scalarPrimitive (s : ℝ) (z : Point d) :
    deriv (fun t => scalarPrimitive s (z.1, t)) z.2 =
      scalarLower s (1 / 2) z - scalarLower s 1 z :=
  (scalarPrimitive_hasDerivAt s z.1 z.2).deriv

end Parabolic
