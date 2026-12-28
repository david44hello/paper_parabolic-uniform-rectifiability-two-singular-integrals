-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddBlock
public import Parabolic.DilationProfile
public import Parabolic.PlaneZero

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Parabolic.Odd

variable {k d : ℕ} {H : Point d → ℝ} {s B a R : ℝ}

/-- A nonempty plane slice fits inside a ball about any of its points.
The radius is independent of the offset and the isometry. -/
private theorem plane_support_ball (hz : ∀ z, R ≤ gauge z → H z = 0)
    (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d) :
    ∃ p : Point k, ∀ z : Point k, z ∉ Metric.closedBall p (2 * max R (R ^ 2 / 4)) →
      H (b + L z.1, z.2) = 0 := by
  have hb (z : Point k) (hn : H (b + L z.1, z.2) ≠ 0) :
      ‖affineChart b L z‖ ≤ max R (R ^ 2 / 4) := by
    have hg : gauge (affineChart b L z) ≤ R :=
      (lt_of_not_ge fun h => hn (hz _ h)).le
    rw [Prod.norm_def, Real.norm_eq_abs]
    refine max_le_max ((spatial_le_gauge _).trans hg) ?_
    have ht := (four_mul_abs_snd_le_gauge_sq _).trans
      (pow_le_pow_left₀ (gauge_nonneg _) hg 2)
    linarith
  by_cases he : ∃ p : Point k, H (b + L p.1, p.2) ≠ 0
  · obtain ⟨p, hp⟩ := he
    refine ⟨p, fun z h => ?_⟩
    by_contra hn
    apply h
    rw [Metric.mem_closedBall, ← (affineChart_isometry b L).dist_eq z p, dist_eq_norm,
      two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z hn) (hb p hp))
  · exact ⟨0, fun z _ => Classical.byContradiction fun hn => he ⟨z, hn⟩⟩

theorem integrable_on_plane (hc : Continuous H) (hz : ∀ z, R ≤ gauge z → H z = 0)
    (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d) :
    Integrable (fun z : Point k => H (b + L z.1, z.2)) (volume.prod volume) := by
  obtain ⟨p, hp⟩ := plane_support_ball hz L b
  apply (hc.comp (affineChart_isometry b L).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall p (2 * max R (R ^ 2 / 4)))
  exact fun z hn => Classical.byContradiction fun h => hn (hp z h)

/-- A uniform absolute integral bound for all translates of all vertical planes. -/
theorem uniform_plane_integrability (k d : ℕ) (R : ℝ) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ H : Point d → ℝ, Continuous H → (∀ z, |H z| ≤ B) →
      (∀ z, R ≤ gauge z → H z = 0) →
      ∀ (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d),
        Integrable (fun z : Point k => H (b + L z.1, z.2)) (volume.prod volume) ∧
        (∫ z : Point k, |H (b + L z.1, z.2)| ∂volume.prod volume) ≤ M := by
  let r := 2 * max R (R ^ 2 / 4)
  let μ : Measure (Point k) := volume.prod volume
  refine ⟨B * μ.real (Metric.closedBall 0 r) + 1, by positivity, ?_⟩
  intro H hc hsize hz L b
  refine ⟨integrable_on_plane hc hz L b, ?_⟩
  obtain ⟨p, hp⟩ := plane_support_ball hz L b
  have he (z : Point k) (h : z ∉ Metric.closedBall p r) : |H (b + L z.1, z.2)| = 0 := by
    rw [hp z h, abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall p r).measure_lt_top
    (C := B) (fun z _ => by rw [Real.norm_eq_abs, abs_abs]; exact hsize _)).trans ?_
  change B * μ.real (Metric.closedBall p r) ≤ _
  rw [Measure.addHaar_real_closedBall_center μ p]
  exact le_add_of_nonneg_right zero_le_one

theorem profile_zero (ho : spatialOdd H) (L : Space k →ₗᵢ[ℝ] Space d) :
    profile L H 0 = 0 := by
  have he := integral_neg_eq_self (fun v : Space k => ∫ t : ℝ, H (L v, t)) volume
  unfold spatialOdd at ho
  simp only [map_neg, ho, integral_neg] at he
  simp only [profile, zero_add]
  linarith

theorem integrable_scale_on_plane (ha : 0 < a) (hc : Continuous H)
    (hz : ∀ z, R ≤ gauge z → H z = 0)
    (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d) :
    Integrable (fun z : Point k => H (scale a (b + L z.1, z.2))) (volume.prod volume) := by
  have hs : Continuous (scale a : Point d → Point d) := by unfold scale; fun_prop
  refine integrable_on_plane (R := R / a) (hc.comp hs) ?_ L b
  intro z h
  apply hz
  rw [gauge_scale ha, mul_comm]
  exact (div_le_iff₀ ha).mp h

theorem integrable_cancel_on_plane (s : ℝ) (ha : 0 < a) (hc : Continuous H)
    (hz : ∀ z, R ≤ gauge z → H z = 0)
    (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d) :
    Integrable (fun z : Point k => cancel s a H (b + L z.1, z.2)) (volume.prod volume) :=
  (integrable_on_plane hc hz L b).sub
    ((integrable_scale_on_plane ha hc hz L b).const_mul (a ^ (s - 1)))

theorem profile_cancel_eq (hs : s = (k : ℝ) + 2) (ha : 0 < a)
    (hc : Continuous H) (hz : ∀ z, R ≤ gauge z → H z = 0)
    (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d) :
    profile L (cancel s a H) b = profile L H b - a⁻¹ * profile L H (a • b) := by
  have hp : a ^ (s - 1) = a ^ (k + 1) := by
    rw [← Real.rpow_natCast, hs, Nat.cast_add, Nat.cast_one,
      show (k : ℝ) + 2 - 1 = k + 1 by ring]
  unfold cancel
  rw [hp]
  exact profile_difference L H ha b (integrable_on_plane hc hz L b)
    (integrable_scale_on_plane ha hc hz L b)

/-- Apply the mean value inequality to the derivative and then to the
function after subtracting the linear approximation at the base point. -/
theorem SmoothBlock.taylor_bound (hH : SmoothBlock B H) (hB : 0 < B)
    (z u : Point d) :
    |H (z + u) - H z - fderiv ℝ H z u| ≤ B * ‖u‖ ^ 2 := by
  have hD : Differentiable ℝ (fderiv ℝ H) :=
    (hH.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hz : z ∈ Metric.closedBall z ‖u‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hu : z + u ∈ Metric.closedBall z ‖u‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hd (y) (hy : y ∈ Metric.closedBall z ‖u‖) :
      ‖fderiv ℝ H y - fderiv ℝ H z‖ ≤ B * ‖u‖ := by
    have hm := (convex_closedBall z ‖u‖).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD x) (fun x _ => hH.second x) hz hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact hm.trans (mul_le_mul_of_nonneg_left hy hB.le)
  have hm := (convex_closedBall z ‖u‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hH.smooth.differentiable (by simp) y) hd hz hu
  rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← sq] at hm
  exact hm

/-- The two Taylor linear terms agree after multiplying the second by a⁻¹. -/
theorem SmoothBlock.shift_bound (hH : SmoothBlock B H) (hB : 0 < B)
    (ha : 0 < a) (z u : Point d) :
    |H (z + u) - a⁻¹ * H (z + a • u) - (1 - a⁻¹) * H z| ≤
      B * (1 + a) * ‖u‖ ^ 2 := by
  have he : H (z + u) - a⁻¹ * H (z + a • u) - (1 - a⁻¹) * H z =
      (H (z + u) - H z - fderiv ℝ H z u) -
      a⁻¹ * (H (z + a • u) - H z - fderiv ℝ H z (a • u)) := by
    rw [map_smul, smul_eq_mul]
    field_simp
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
  refine (add_le_add (hH.taylor_bound hB z u)
    (mul_le_mul_of_nonneg_left (hH.taylor_bound hB z (a • u)) (inv_pos.mpr ha).le)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  field_simp

private theorem three_ball_bound {g : Point k → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ z, ‖g z‖ ≤ D) (p q r : Point k)
    (hz : ∀ z, z ∉ Metric.closedBall p 4 → z ∉ Metric.closedBall q 4 →
      z ∉ Metric.closedBall r 4 → g z = 0) :
    |∫ z, g z ∂volume.prod volume| ≤
      D * (3 * (volume.prod volume : Measure (Point k)).real (Metric.closedBall 0 4)) := by
  let μ : Measure (Point k) := volume.prod volume
  let S := Metric.closedBall p 4 ∪ Metric.closedBall q 4 ∪ Metric.closedBall r 4
  have hc : IsCompact S := ((isCompact_closedBall _ _).union
    (isCompact_closedBall _ _)).union (isCompact_closedBall _ _)
  have hm : μ.real S ≤ 3 * μ.real (Metric.closedBall 0 4) := by
    unfold S
    refine (measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) le_rfl).trans_eq ?_)
    rw [Measure.addHaar_real_closedBall_center μ p, Measure.addHaar_real_closedBall_center μ q,
      Measure.addHaar_real_closedBall_center μ r]
    ring
  have hzero (z) (h : z ∉ S) : g z = 0 :=
    hz z (fun hp => h (.inl (.inl hp))) (fun hq => h (.inl (.inr hq))) (fun hr => h (.inr hr))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top (fun z _ => hb z)).trans
    (mul_le_mul_of_nonneg_left hm hD)

/-- Subtract the zero profile before applying Taylor's estimate. Each of
the three translates has uniformly bounded support volume, even for large b. -/
theorem profile_cancel_bound (k d : ℕ) (hs : s = (k : ℝ) + 2) (hB : 0 < B) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : Point d → ℝ, SmoothBlock B H → spatialOdd H →
      (∀ z, 2 ≤ gauge z → H z = 0) →
      ∀ (L : Space k →ₗᵢ[ℝ] Space d) (b : Space d),
        |profile L (cancel s a H) b| ≤ A * ‖b‖ ^ 2 := by
  let μ : Measure (Point k) := volume.prod volume
  let V := μ.real (Metric.closedBall 0 4)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨B * (1 + a) * (3 * V + 1), by positivity, ?_⟩
  intro H hH ho hz L b
  let f := fun (c : Space d) (z : Point k) => H (c + L z.1, z.2)
  let g := fun z => f b z - a⁻¹ * f (a • b) z - (1 - a⁻¹) * f 0 z
  have hi (c) : Integrable (f c) μ := integrable_on_plane hH.smooth.continuous hz L c
  have hp (c) : (∫ z, f c z ∂μ) = profile L H c := integral_prod _ (hi c)
  have he : profile L (cancel s a H) b = ∫ z, g z ∂μ := by
    rw [profile_cancel_eq hs ha hH.smooth.continuous hz]
    have hsub : Integrable (fun z => f b z - a⁻¹ * f (a • b) z) μ :=
      (hi b).sub ((hi (a • b)).const_mul a⁻¹)
    unfold g
    rw [integral_sub hsub ((hi 0).const_mul (1 - a⁻¹)),
      integral_sub (hi b) ((hi (a • b)).const_mul a⁻¹), integral_const_mul, integral_const_mul,
      hp, hp, hp, profile_zero ho, mul_zero, sub_zero]
  have hb (z) : ‖g z‖ ≤ B * (1 + a) * ‖b‖ ^ 2 := by
    have ht := hH.shift_bound hB ha (L z.1, z.2) (b, 0)
    rw [show (L z.1, z.2) + (b, (0 : ℝ)) = (b + L z.1, z.2) by
          ext <;> simp [add_comm],
        show (L z.1, z.2) + a • (b, (0 : ℝ)) = (a • b + L z.1, z.2) by
          ext <;> simp [add_comm],
        show ‖((b, 0) : Point d)‖ = ‖b‖ by simp [Prod.norm_def]] at ht
    simpa only [g, f, Real.norm_eq_abs, zero_add] using ht
  have hsupp (c : Space d) : ∃ p : Point k, ∀ z, z ∉ Metric.closedBall p 4 → f c z = 0 := by
    simpa only [show 2 * max (2 : ℝ) (2 ^ 2 / 4) = 4 by norm_num, f]
      using plane_support_ball hz L c
  obtain ⟨p, h₁⟩ := hsupp b
  obtain ⟨q, h₂⟩ := hsupp (a • b)
  obtain ⟨r, h₃⟩ := hsupp 0
  have hzero (z) (hp : z ∉ Metric.closedBall p 4) (hq : z ∉ Metric.closedBall q 4)
      (hr : z ∉ Metric.closedBall r 4) : g z = 0 := by
    simp [g, h₁ z hp, h₂ z hq, h₃ z hr]
  rw [he]
  refine (three_ball_bound (by positivity) hb p q r hzero).trans ?_
  change B * (1 + a) * ‖b‖ ^ 2 * (3 * V) ≤ _
  nlinarith only [show 0 ≤ B * (1 + a) * ‖b‖ ^ 2 by positivity]

end Parabolic.Odd
