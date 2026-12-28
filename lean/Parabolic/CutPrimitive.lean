-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Profiles
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic
namespace CutPrimitive

variable {d : ℕ} {s r : ℝ} {F K H : Point d → ℝ}

/-- The time derivative as a function on space-time, so it can be iterated. -/
def timeDeriv (F : Point d → ℝ) (z : Point d) : ℝ :=
  fderiv ℝ F z (0, 1)

/-- Cut off the primitive before taking any time derivatives. -/
def lower (F : Point d → ℝ) (z : Point d) : ℝ :=
  χ (gauge z) * F z

/-- The annular primitive at unit scale. -/
def piece (F : Point d → ℝ) (z : Point d) : ℝ :=
  (χ (2 * gauge z) - χ (gauge z)) * F z

theorem smooth_timeDeriv (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (timeDeriv F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_timeDeriv (hF : ContDiff ℝ ∞ F) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => F (x,u)) (timeDeriv F (x,t)) t :=
  ((hF.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem smooth_dilated (hF : ContDiff ℝ ∞ F) (s r : ℝ) :
    ContDiff ℝ ∞ (dilated s r F) := by
  have hc : ContDiff ℝ ∞ (scale (d := d) r⁻¹) := by unfold scale; fun_prop
  exact contDiff_const.mul (hF.comp hc)

/-- Differentiating the dilation raises the degree parameter by two. -/
theorem dilated_hasDerivAt (s : ℝ) (hr : 0 < r)
    (hd : ∀ x t, HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => dilated (s-2) r F (x,u)) (dilated s r K (x,t)) t := by
  have h := ((hd (r⁻¹ • x) (r⁻¹ ^ 2 * t)).comp t
    ((hasDerivAt_id' t).const_mul (r⁻¹ ^ 2))).const_mul (r ^ (-(s-2)))
  have hc : r ^ (-(s-2)) * (r⁻¹)^2 = r ^ (-s) := by
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
      show -(s-2) + -2 = -s by ring]
  change HasDerivAt (fun u => dilated (s-2) r F (x,u))
    (r ^ (-(s-2)) * (K (scale r⁻¹ (x,t)) * (r⁻¹ ^ 2 * 1))) t at h
  rw [mul_one, mul_comm (K _), ← mul_assoc, hc] at h
  exact h

theorem timeDeriv_dilated (hF : ContDiff ℝ ∞ F) (s : ℝ) (hr : 0 < r) :
    timeDeriv (dilated (s-2) r F) = dilated s r (timeDeriv F) := by
  funext z
  exact (hasDerivAt_timeDeriv (smooth_dilated hF (s-2) r) z.1 z.2).unique
    (dilated_hasDerivAt s hr (hasDerivAt_timeDeriv hF) z.1 z.2)

theorem timeDeriv_sub (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) :
    timeDeriv (F - H) = timeDeriv F - timeDeriv H := by
  funext z
  exact (hasDerivAt_timeDeriv (hF.sub hH) z.1 z.2).unique
    ((hasDerivAt_timeDeriv hF z.1 z.2).sub (hasDerivAt_timeDeriv hH z.1 z.2))

/-- Time differentiation reverses the sign of the inversion parity. -/
theorem timeDeriv_parity (hF : ContDiff ℝ ∞ F) {c : ℝ}
    (hpar : ∀ z, F (-z) = c * F z) (z : Point d) :
    timeDeriv F (-z) = -c * timeDeriv F z := by
  have h := (hasDerivAt_timeDeriv hF (-z.1) (-z.2)).comp z.2 (hasDerivAt_id' z.2).neg
  change HasDerivAt (fun t => F (-(z.1,t))) (timeDeriv F (-z) * -1) z.2 at h
  simp only [hpar, mul_neg_one] at h
  have he : -timeDeriv F (-z) = c * timeDeriv F z :=
    h.unique ((hasDerivAt_timeDeriv hF z.1 z.2).const_mul c)
  rw [neg_mul, ← he, neg_neg]

theorem smooth_gauge {z : Point d} (hz : 0 < gauge z) : ContDiffAt ℝ ∞ gauge z := by
  have h : ContDiff ℝ ∞ (fun w : Point d => ‖w.1‖ ^ 4 + 16 * w.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hp : 0 < ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := by rw [← gauge_fourth]; positivity
  exact (h.contDiffAt.sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne'

theorem lower_zero (F : Point d → ℝ) (z : Point d) (hz : gauge z ≤ 1) : lower F z = 0 := by
  rw [lower, χ_eq_zero hz, zero_mul]

theorem lower_eq (F : Point d → ℝ) (z : Point d) (hz : 2 ≤ gauge z) : lower F z = F z := by
  rw [lower, χ_eq_one hz, one_mul]

theorem smooth_lower (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z) :
    ContDiff ℝ ∞ (lower F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : gauge z < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_gauge.tendsto z).eventually_lt_const hz] with w hw
    exact lower_zero F w hw.le
  have hp := zero_lt_one.trans_le (le_of_not_gt hz)
  have hn : z ≠ 0 := by intro h; simp [h] at hp
  exact (contDiff_χ.contDiffAt.comp z (smooth_gauge hp)).mul (hF z hn)

private theorem scale_tendsto_one (z : Point d) :
    Tendsto (fun a : ℝ => scale a z) (𝓝 1) (𝓝 z) := by
  have hc : Continuous (fun a : ℝ => scale a z) := by unfold scale; fun_prop
  simpa only [show scale 1 z = z by simp [scale]] using hc.tendsto 1

/-- A smooth function zero on the open inner ball has zero time derivative
on the closed ball. This can be applied again to the derivative. -/
theorem timeDeriv_zero_inside (hH : ContDiff ℝ ∞ H) (hr : 0 < r)
    (hin : ∀ z, gauge z < r → H z = 0) (z : Point d) (hz : gauge z ≤ r) :
    timeDeriv H z = 0 := by
  have ht : Tendsto (fun a => scale a z) (𝓝[<] 1) (𝓝 z) :=
    (scale_tendsto_one z).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (((smooth_timeDeriv hH).continuous.tendsto z).comp ht)
    (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with a ha
  have hlt : gauge (scale a z) < r := by
    rw [gauge_scale ha.1]
    exact (mul_le_mul_of_nonneg_left hz ha.1.le).trans_lt (mul_lt_of_lt_one_left hr ha.2)
  have he : H =ᶠ[𝓝 (scale a z)] fun _ => (0 : ℝ) := by
    filter_upwards [(continuous_gauge.tendsto _).eventually_lt_const hlt] with w hw
    exact hin w hw
  change timeDeriv H (scale a z) = 0
  rw [timeDeriv, he.fderiv_eq, fderiv_const_apply]
  rfl

/-- Agreement with a primitive in the open exterior suffices also at the
boundary. Approach along outward dilations to retain the closed inequality. -/
theorem timeDeriv_eq_outside (hH : ContDiff ℝ ∞ H) (hr : 0 < r)
    (hout : ∀ z, r < gauge z → H z = F z)
    (hK : ∀ z, z ≠ 0 → ContinuousAt K z)
    (hd : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (z : Point d) (hz : r ≤ gauge z) : timeDeriv H z = K z := by
  have hpos := hr.trans_le hz
  have hn : z ≠ 0 := by intro h; simp [h] at hpos
  have ht : Tendsto (fun a => scale a z) (𝓝[>] 1) (𝓝 z) :=
    (scale_tendsto_one z).mono_left nhdsWithin_le_nhds
  have hopen (w : Point d) (hw : r < gauge w) : timeDeriv H w = K w := by
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
    have hc : Tendsto (fun u : ℝ => (w.1,u)) (𝓝 w.2) (𝓝 w) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have he : (fun u => H (w.1,u)) =ᶠ[𝓝 w.2] (fun u => F (w.1,u)) := by
      filter_upwards [((continuous_gauge.tendsto w).comp hc).eventually_const_lt hw] with u hu
      exact hout _ hu
    exact (hasDerivAt_timeDeriv hH w.1 w.2).unique
      ((hd w.1 w.2 hw0).congr_of_eventuallyEq he)
  refine tendsto_nhds_unique (((smooth_timeDeriv hH).continuous.tendsto z).comp ht)
    (((hK z hn).tendsto.comp ht).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 1 < a at ha
  refine (hopen (scale a z) ?_).symm
  rw [gauge_scale (zero_lt_one.trans ha)]
  exact hz.trans_lt (lt_mul_of_one_lt_left hpos ha)

theorem lower_parity {c : ℝ} (hpar : ∀ z, F (-z) = c * F z) (z : Point d) :
    lower F (-z) = c * lower F z := by
  rw [lower, lower, gauge_neg, hpar, mul_left_comm]

/-- Homogeneity identifies the rescaled primitive with the same primitive
cut off at radius r. -/
theorem dilated_lower (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hr : 0 < r) (z : Point d) :
    dilated (s-2) r (lower F) z = χ (gauge z / r) * F z := by
  have he : gauge z / r = r⁻¹ * gauge z := by rw [div_eq_mul_inv, mul_comm]
  rw [dilated, lower, gauge_scale (inv_pos.mpr hr), hscale _ (inv_pos.mpr hr),
    Real.inv_rpow hr.le, show -(s-2) = 2-s by ring, he, mul_left_comm _ (χ _),
    ← mul_assoc (r^(2-s)), mul_inv_cancel₀ (Real.rpow_pos_of_pos hr (2-s)).ne', one_mul]

theorem piece_eq_sub (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z) :
    piece F = dilated (s-2) (1/2) (lower F) - lower F := by
  funext z
  rw [Pi.sub_apply, dilated_lower hscale (by norm_num), lower, piece,
    show gauge z / (1/2) = 2 * gauge z by ring, sub_mul]

theorem piece_inside (F : Point d → ℝ) (z : Point d) (hz : gauge z ≤ 1/2) :
    piece F z = 0 := by
  rw [piece, χ_eq_zero (by linarith : 2 * gauge z ≤ 1),
    χ_eq_zero (by linarith : gauge z ≤ 1), sub_self, zero_mul]

theorem piece_outside (F : Point d → ℝ) (z : Point d) (hz : 2 ≤ gauge z) :
    piece F z = 0 := by
  rw [piece, χ_eq_one (by linarith : 2 ≤ 2 * gauge z), χ_eq_one hz, sub_self, zero_mul]

theorem smooth_piece (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z) :
    ContDiff ℝ ∞ (piece F) := by
  rw [piece_eq_sub hscale]
  exact (smooth_dilated (smooth_lower hF) _ _).sub (smooth_lower hF)

theorem piece_time_odd (hodd : ∀ x t, F (x,-t) = -F (x,t)) (x : Space d) (t : ℝ) :
    piece F (x,-t) = -piece F (x,t) := by
  have he : gauge (x,-t) = gauge (x,t) := by simp [gauge]
  rw [piece, piece, he, hodd, mul_neg]

/-- Oddness in the time variable gives cancellation separately on each fiber. -/
theorem piece_profile (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hodd : ∀ x t, F (x,-t) = -F (x,t)) : FiberProfile (piece F) := by
  refine ⟨smooth_piece hF hscale, piece_outside F, ?_⟩
  intro x
  have he := integral_neg_eq_self (fun t : ℝ => piece F (x,t)) volume
  simp_rw [piece_time_odd hodd, integral_neg] at he
  linarith

/-- Both terms are differentiated after cutoff. -/
theorem timeDeriv_piece (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z) :
    timeDeriv (piece F) =
      dilated s (1/2) (timeDeriv (lower F)) - timeDeriv (lower F) := by
  have hc := smooth_lower hF
  rw [piece_eq_sub hscale, timeDeriv_sub (smooth_dilated hc _ _) hc,
    timeDeriv_dilated hc s (by norm_num)]

theorem piece_hasDerivAt (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => piece F (x,u))
      ((dilated s (1/2) (timeDeriv (lower F)) - timeDeriv (lower F)) (x,t)) t := by
  rw [← timeDeriv_piece hF hscale]
  exact hasDerivAt_timeDeriv (smooth_piece hF hscale) x t

theorem compact_of_outside (hout : ∀ z, 2 ≤ gauge z → H z = 0) : HasCompactSupport H := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_par 0 2)
  intro z hz
  change gauge (par 0 z) ≤ 2
  rw [par, zero_sub, gauge_neg]
  exact le_of_not_ge fun h => hz (hout z h)

/-- A compact annular primitive need not itself cancel for its derivative
to cancel. This also applies to successive derivatives. -/
theorem profile_of_hasDerivAt (hK : ContDiff ℝ ∞ K)
    (hout : ∀ z, 2 ≤ gauge z → K z = 0) (hprim : ∀ z, 2 ≤ gauge z → F z = 0)
    (hd : ∀ x t, HasDerivAt (fun u => F (x,u)) (K (x,t)) t) : FiberProfile K :=
  ⟨hK, hout, time_derivative_zero hK.continuous
    (compact_of_outside hout) (compact_of_outside hprim) hd⟩

/-- Outside the annulus the two dilates of the cutoff kernel both equal K. -/
theorem dilated_sub_outside (hscale : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a^(-s) * K z)
    (hext : ∀ z, 2 ≤ gauge z → H z = K z) (hr : 0 < r) (hr' : r ≤ 1)
    (z : Point d) (hz : 2 ≤ gauge z) : (dilated s r H - H) z = 0 := by
  have hz' : 2 ≤ gauge (scale r⁻¹ z) := by
    rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
    exact (mul_le_of_le_one_left zero_le_two hr').trans hz
  rw [Pi.sub_apply, dilated, hext _ hz', hext _ hz, hscale _ (inv_pos.mpr hr),
    Real.inv_rpow hr.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne',
    one_mul, sub_self]

theorem lower_deriv_zero (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z) :
    ∀ z, gauge z ≤ 1 → timeDeriv (lower F) z = 0 :=
  timeDeriv_zero_inside (smooth_lower hF) zero_lt_one fun z hz => lower_zero F z hz.le

theorem lower_deriv_eq (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hd : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t) :
    ∀ z, 2 ≤ gauge z → timeDeriv (lower F) z = K z :=
  timeDeriv_eq_outside (smooth_lower hF) zero_lt_two (fun z hz => lower_eq F z hz.le)
    (fun z hz => (hK z hz).continuousAt) hd

theorem lower_deriv_odd (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (heven : ∀ z, F (-z) = F z) (z : Point d) :
    timeDeriv (lower F) (-z) = -timeDeriv (lower F) z := by
  have hpar : ∀ y, lower F (-y) = 1 * lower F y :=
    lower_parity (fun y => by rw [heven, one_mul])
  simpa only [neg_one_mul] using timeDeriv_parity (smooth_lower hF) hpar z

/-- Fiber cancellation for the derivative uses compact support of the
primitive and does not require its parity. -/
theorem piece_deriv_profile (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hKs : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a^(-s) * K z)
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hd : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t) :
    FiberProfile (dilated s (1/2) (timeDeriv (lower F)) - timeDeriv (lower F)) := by
  have hj := smooth_timeDeriv (smooth_lower hF)
  exact profile_of_hasDerivAt ((smooth_dilated hj _ _).sub hj)
    (dilated_sub_outside hKs (lower_deriv_eq hK hF hd) (by norm_num) (by norm_num))
    (piece_outside F) (piece_hasDerivAt hF hFs)

end CutPrimitive

/-- A homogeneous primitive odd in time and even under inversion produces
an inversion-odd lower kernel and a pair of cancelling annular profiles. -/
theorem exists_cut_primitive {d : ℕ} {s : ℝ} {K F : Point d → ℝ}
    (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hKs : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a^(-s) * K z)
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hodd : ∀ x t, F (x,-t) = -F (x,t))
    (heven : ∀ z, F (-z) = F z)
    (hd : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t) :
    ∃ J G : Point d → ℝ, ContDiff ℝ ∞ J ∧
      (∀ z, gauge z ≤ 1 → J z = 0) ∧ (∀ z, 2 ≤ gauge z → J z = K z) ∧
      (∀ z, J (-z) = -J z) ∧ FiberProfile G ∧
      (∀ x t, HasDerivAt (fun u => G (x,u)) ((dilated s (1/2) J - J) (x,t)) t) ∧
      FiberProfile (dilated s (1/2) J - J) :=
  ⟨CutPrimitive.timeDeriv (CutPrimitive.lower F), CutPrimitive.piece F,
    CutPrimitive.smooth_timeDeriv (CutPrimitive.smooth_lower hF),
    CutPrimitive.lower_deriv_zero hF, CutPrimitive.lower_deriv_eq hK hF hd,
    CutPrimitive.lower_deriv_odd hF heven, CutPrimitive.piece_profile hF hFs hodd,
    CutPrimitive.piece_hasDerivAt hF hFs, CutPrimitive.piece_deriv_profile hK hF hKs hFs hd⟩

end Parabolic
