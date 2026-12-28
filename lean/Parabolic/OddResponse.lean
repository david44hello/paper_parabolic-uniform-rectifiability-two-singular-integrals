-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddProfile
public import Parabolic.OddAlgebra

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic.Odd

variable {k d : ℕ} {H G : Point d → ℝ} {s r B u : ℝ}

def conv (μ : Measure (Point d)) (H : Point d → ℝ) (p : Point d) : ℝ :=
  ∫ q, H (par p q) ∂μ

/-- Translating the profile argument in a direction of the plane leaves
the parameter integral unchanged. -/
theorem profile_sub_range (L : Space k →ₗᵢ[ℝ] Space d) (H : Point d → ℝ)
    (b : Space d) (v : Space k) :
    profile L H (b - L v) = profile L H b := by
  have he (w : Space k) : b - L v + L w = b + L (w - v) := by rw [map_sub]; abel
  unfold profile
  simp_rw [he]
  exact integral_sub_right_eq_self (fun w => ∫ t : ℝ, H (b + L w, t)) v

theorem profile_add_range (L : Space k →ₗᵢ[ℝ] Space d) (H : Point d → ℝ)
    (b : Space d) (v : Space k) :
    profile L H (b + L v) = profile L H b := by
  simpa only [map_neg, sub_neg_eq_add] using profile_sub_range L H b (-v)

/-- Time translation and reflection remove the time of the evaluation
point, and spatial reflection gives the positive chart orientation. -/
theorem conv_vertical_profile (hc : Continuous H) (hK : HasCompactSupport H)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d) :
    conv (verticalVolume a L) H p = profile L H (p.1 - a) := by
  have hi : Isometry (par p) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm, par, par,
      show p - x - (p - y) = y - x by abel]
  rw [conv, vertical_integral a L (f := fun q => H (par p q))
    (hc.comp hi.continuous) (hK.comp_isClosedEmbedding hi.isClosedEmbedding)]
  have he (v : Space k) : (∫ t : ℝ, H (par p (a + L v, t))) =
      ∫ t : ℝ, H (p.1 - a + L (-v), t) := by
    have heq (t : ℝ) : par p (a + L v, t) = (p.1 - a + L (-v), p.2 - t) := by
      apply Prod.ext
      · simp only [par, Prod.fst_sub, map_neg]
        abel
      · rfl
    simp_rw [heq]
    exact integral_sub_left_eq_self (fun t => H (p.1 - a + L (-v), t)) volume p.2
  simp_rw [he]
  exact integral_neg_eq_self (fun v => ∫ t : ℝ, H (p.1 - a + L v, t)) volume

theorem conv_vertical_time (hc : Continuous H) (hK : HasCompactSupport H)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (x : Space d) (t t' : ℝ) :
    conv (verticalVolume a L) H (x, t) = conv (verticalVolume a L) H (x, t') := by
  rw [conv_vertical_profile hc hK, conv_vertical_profile hc hK]

theorem conv_vertical_translate (hc : Continuous H) (hK : HasCompactSupport H)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d) (v : Space k) :
    conv (verticalVolume (a + L v) L) H p = conv (verticalVolume a L) H p := by
  rw [conv_vertical_profile hc hK, conv_vertical_profile hc hK, ← sub_sub, profile_sub_range]

theorem continuous_dilated (s r : ℝ) (hc : Continuous H) :
    Continuous (dilated s r H) := by
  have ht : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
  exact continuous_const.mul (hc.comp ht)

private theorem compact_scaled (hr : 0 < r) (hK : HasCompactSupport H) :
    HasCompactSupport (H ∘ scale r) := by
  have h := hK.comp_homeomorph
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations (0 : Point d) hr).symm
  change HasCompactSupport (H ∘ denormalizeMap par (0 : Point d) r) at h
  have he : denormalizeMap par (0 : Point d) r = scale r := by
    funext y
    simp [denormalizeMap, par]
  rwa [he] at h

theorem compact_dilated (s : ℝ) (hr : 0 < r) (hK : HasCompactSupport H) :
    HasCompactSupport (dilated s r H) :=
  (compact_scaled (inv_pos.mpr hr) hK).mul_left (f := fun _ => r ^ (-s))

theorem conv_vertical_dilated (s : ℝ) (hr : 0 < r) (hc : Continuous H)
    (hK : HasCompactSupport H) (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d) :
    conv (verticalVolume a L) (dilated s r H) p =
      r ^ (-s) * ((r⁻¹) ^ (k + 2))⁻¹ * profile L H (r⁻¹ • (p.1 - a)) := by
  rw [conv_vertical_profile (continuous_dilated s r hc) (compact_dilated s hr hK)]
  have he : profile L (dilated s r H) (p.1 - a) =
      r ^ (-s) * profile L (fun z => H (scale r⁻¹ z)) (p.1 - a) := by
    simp only [profile, dilated, integral_const_mul]
  rw [he, profile_scale L H (inv_pos.mpr hr), mul_assoc]

/-- At the plane dimension the dilation factors cancel exactly. -/
theorem conv_dilated_profile (hs : s = (k : ℝ) + 2) (hr : 0 < r) (hc : Continuous H)
    (hK : HasCompactSupport H) (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d) :
    conv (verticalVolume a L) (dilated s r H) p = profile L H (r⁻¹ • (p.1 - a)) := by
  have he : r ^ (-s) = (r⁻¹) ^ (k + 2) := by
    rw [Real.rpow_neg hr.le, inv_pow, ← Real.rpow_natCast, hs, Nat.cast_add, Nat.cast_ofNat]
  rw [conv_vertical_dilated s hr hc hK, he, mul_inv_cancel₀ (by positivity), one_mul]

theorem conv_dilated_time (s : ℝ) (hr : 0 < r) (hc : Continuous H)
    (hK : HasCompactSupport H) (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d)
    (x : Space d) (t t' : ℝ) :
    conv (verticalVolume a L) (dilated s r H) (x, t) =
      conv (verticalVolume a L) (dilated s r H) (x, t') :=
  conv_vertical_time (continuous_dilated s r hc) (compact_dilated s hr hK) a L x t t'

theorem compact_of_gauge_support {R : ℝ} (hz : ∀ z, R ≤ gauge z → H z = 0) :
    HasCompactSupport H := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point d) (max R (R ^ 2 / 4)))
  intro z hne
  have hg : gauge z ≤ R := (lt_of_not_ge fun h => hne (hz z h)).le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  refine max_le_max ((spatial_le_gauge z).trans hg) ?_
  have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) hg 2)
  linarith

theorem compact_cancel (s : ℝ) (hu : 0 < u) (hK : HasCompactSupport H) :
    HasCompactSupport (cancel s u H) :=
  hK.sub ((compact_scaled hu hK).mul_left (f := fun _ => u ^ (s - 1)))

/-- Move along the plane to its nearest point before applying the profile bound. -/
theorem conv_cancel_bound (k d : ℕ) (hs : s = (k : ℝ) + 2) (hB : 0 < B) (hu : 0 < u) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : Point d → ℝ, SmoothBlock B H → spatialOdd H →
      (∀ z, 2 ≤ gauge z → H z = 0) → ∀ r : ℝ, 0 < r →
      ∀ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d),
        |conv (verticalVolume a L) (dilated s r (cancel s u H)) p| ≤
          A * (spatialDistance a (LinearMap.range L.toLinearMap) p / r) ^ 2 := by
  obtain ⟨A, hA, hbound⟩ := profile_cancel_bound k d hs hB hu
  refine ⟨A, hA, ?_⟩
  intro H hH ho hz r hr a L p
  let V := LinearMap.range L.toLinearMap
  obtain ⟨v, hv⟩ := V.starProjection_apply_mem (p.1 - a)
  have he : L v = V.starProjection (p.1 - a) := hv
  have hd : spatialDistance a V p = ‖p.1 - a - L v‖ := by
    rw [he, spatialDistance, ← V.dist_starProjection_eq_infDist, dist_eq_norm]
  rw [conv_dilated_profile hs hr (hH.cancel s hu).smooth.continuous
      (compact_cancel s hu (compact_of_gauge_support hz)),
    ← profile_sub_range L _ _ (r⁻¹ • v), map_smul, ← smul_sub]
  refine (hbound H hH ho hz L _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← hd, inv_mul_eq_div]

/-- A time derivative is supported on the topological support of the primitive. -/
theorem compact_time_derivative (hG : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => G (x, v)) (H (x, t)) t) :
    HasCompactSupport H := by
  apply HasCompactSupport.of_support_subset_isCompact hG.isCompact
  rintro ⟨x, t⟩ hn
  by_contra h
  have he : G =ᶠ[𝓝 (x, t)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have ht : Tendsto (fun v : ℝ => (x, v)) (𝓝 t) (𝓝 (x, t)) :=
    (continuous_const.prodMk continuous_id).tendsto t
  have hz : HasDerivAt (fun v => G (x, v)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (he.comp_tendsto ht)
  exact hn ((hd x t).unique hz)

/-- Each time fiber integrates to zero, independently of the dilation exponent. -/
theorem conv_vertical_derivative_zero (s : ℝ) (hr : 0 < r) (hc : Continuous H)
    (hG : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => G (x, v)) (H (x, t)) t)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (p : Point d) :
    conv (verticalVolume a L) (dilated s r H) p = 0 := by
  have hK := compact_time_derivative hG hd
  rw [conv_vertical_dilated s hr hc hK, profile]
  simp_rw [time_derivative_zero hc hK hG hd, integral_zero, mul_zero]

end Parabolic.Odd
