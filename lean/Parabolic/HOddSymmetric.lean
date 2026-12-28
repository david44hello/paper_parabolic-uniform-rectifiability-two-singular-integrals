-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.HOddConvolution
public import Parabolic.HOddPlane
public import Parabolic.HOddDifference
public import Parabolic.HOddRecenter
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k N : ℕ} {s r C A B e c T : ℝ} {μ : Measure (Point (n+n))}
  {F G : Point (n+n) → ℝ} {U : Point (n+n)} {a : Space (n+n)}
  {L : Space k →ₗᵢ[ℝ] Space (n+n)} {J : Finset (Point (n+n))} {E : Set (Point (n+n))}
  {θ τ : Point (n+n) → Point (n+n) → ℝ}

section Convolution

variable [IsLocallyFiniteMeasure μ]

theorem discrepancyConv_deriv (s : ℝ) (hr : 0 < r)
    (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun v => discrepancyConv μ a L c (dilated s r F) (x, v))
      (discrepancyConv μ a L c (dilated s r G) (x, t) / r ^ 2) t := by
  have h := (dilated_conv_deriv (μ := μ) s hr hf hf' hg hg' hd x t).sub
    ((dilated_conv_deriv (μ := verticalVolume a L) s hr hf hf' hg hg' hd x t).const_mul c)
  refine h.congr_deriv ?_
  simp only [discrepancyConv, sub_div, mul_div_assoc]

end Convolution

/-- On a vertical plane the weighted pair is the time derivative of
r² times the product of the partition weight and the first convolution. -/
private theorem weighted_plane_zero (h : TimePartition (groupDiff n) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) {X Y : Point (n+n) → ℝ}
    (hd : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t)
    (hc : Continuous (fun p => θ U p * Y p + τ U p * X p))
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
    (∫ p, θ U p * Y p + τ U p * X p ∂verticalVolume a L) = 0 := by
  let f := fun p => θ U p * Y p + τ U p * X p
  let g := fun p => θ U p * X p * r ^ 2
  have hK := isCompact_closedBall_group U (2 * r)
  have hf : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport _) (h.multiply_support hu X Y)
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro p hp
    have ht : θ U p ≠ 0 := fun hz => hp (by simp [g, hz])
    exact (h.support U hu).1 (subset_tsupport _ ht)
  apply vertical_derivative_zero a L hc hf hg
  intro x t
  have hprod := ((h.time U hu (x, t)).mul (hd x t)).mul_const (r ^ 2)
  refine hprod.congr_deriv ?_
  dsimp only
  field_simp
  ring

/-- The Lipschitz constant already contains one fitting error. Testing
against the same plane supplies the other factor. -/
private theorem weighted_mean (h : TimePartition (groupDiff n) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (he : 0 ≤ e) (hT : 0 < T)
    (hfit : Fits (groupDiff n) μ s U r 90 A e a L c) {X Y : Point (n+n) → ℝ}
    (hd : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t)
    (hl : ∀ x y, |(θ U x * Y x + τ U x * X x) - (θ U y * Y y + τ U y * X y)| ≤
      T * e / r * gauge (groupDiff n x y)) :
    |∫ x, θ U x * Y x + τ U x * X x ∂μ| ≤ T * r ^ s * e ^ 2 := by
  let f := fun x => θ U x * Y x + τ U x * X x
  have hc : Continuous f := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hl
  have hs : tsupport f ⊆ ball (groupDiff n) U (90 * r) := by
    intro x hx
    have hx' : gauge (groupDiff n U x) ≤ 2 * r := h.multiply_support hu X Y hx
    exact hx'.trans_lt (by linarith)
  have ht := hfit.2.2.2 f hc hs (T * e / r) (by positivity) hl
  have hz : (∫ p, f p ∂verticalVolume a L) = 0 := weighted_plane_zero h hu hr hd hc a L
  rw [hz, mul_zero, sub_zero, Real.rpow_add_one hr.ne'] at ht
  refine ht.trans_eq ?_
  field_simp

private theorem discrepancy_pair [IsLocallyFiniteMeasure μ]
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J)
    (hr : 0 < r) (hB : 0 < B) (he : 0 ≤ e) (hfit : Fits (groupDiff n) μ s U r 90 A e a L c)
    (hF : SmoothBlock B F) (hG : SmoothBlock B G)
    (hf : ∀ z, 4 ≤ gauge z → F z = 0) (hg : ∀ z, 4 ≤ gauge z → G z = 0)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t) :
    let X := discrepancyConv μ a L c (dilated s r F)
    let Y := discrepancyConv μ a L c (dilated s r G)
    let f := fun x => θ U x * Y x + τ U x * X x
    let T := TimePartition.multiplyConstant (17 * B) B N
    Continuous f ∧ tsupport f ⊆ closedBall (groupDiff n) U (2 * r) ∧
    (∀ x, |f x| ≤ T * e) ∧ (∀ x y, |f x - f y| ≤ T * e / r * gauge (groupDiff n x y)) ∧
    |∫ x, f x ∂μ| ≤ T * r ^ s * e ^ 2 := by
  intro X Y f T
  have hsub : closedBall (groupDiff n) U (3 * r) ⊆ closedBall (groupDiff n) U (10 * r) :=
    fun x hx => (show gauge (groupDiff n U x) ≤ 3 * r from hx).trans (by linarith)
  obtain ⟨hX, hlX⟩ := discrepancyConv_le hfit hF hf hr
  obtain ⟨hY, hlY⟩ := discrepancyConv_le hfit hG hg hr
  have hprofile : 0 < 17 * B := by positivity
  obtain ⟨hs, hb, hl⟩ := h.local_multiply hu hr hprofile he (F := X) (G := Y)
    (fun x hx => hX x (hsub hx)) (fun x hx => hY x (hsub hx))
    (fun x hx y hy => hlX x (hsub hx) y (hsub hy))
    (fun x hx y hy => hlY x (hsub hx) y (hsub hy))
  have htime : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t :=
    discrepancyConv_deriv s hr hF.smooth.continuous (compact_of_gauge_support hf)
      hG.smooth.continuous (compact_of_gauge_support hg) hd
  exact ⟨NetPartition.continuous_of_gauge_lip (group_homogeneous n) hl, hs, hb, hl,
    weighted_mean h hu hr he (TimePartition.multiplyConstant_pos hprofile B N) hfit htime hl⟩

/-- Only the time weight times the primitive's plane response remains.
Its quadratic spatial bound is charged to the distance integral in Fits. -/
private theorem plane_residual [IsLocallyFiniteMeasure μ] {P : Point (n+n) → ℝ}
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J) (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hfit : Fits (groupDiff n) μ s U r 90 A e a L c)
    (hc : Continuous P)
    (hp : ∀ x, |P x| ≤ B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2) :
    let R := fun x => τ U x * (c * P x)
    Integrable R μ ∧ (∫ x, |R x| ∂μ) ≤ (N : ℝ) * B * A * B * r ^ s * e ^ 2 := by
  intro R
  let K := (N : ℝ) * B * A * B
  let V := LinearMap.range L.toLinearMap
  have hK : 0 ≤ K := by unfold K; positivity
  have hsub : Function.support R ⊆ closedBall (groupDiff n) U (2 * r) := by
    intro x hx
    have hn : τ U x ≠ 0 := fun hz => hx (by simp [R, hz])
    exact (h.support U hu).2 (subset_tsupport _ hn)
  have ht : Continuous (τ U) :=
    NetPartition.continuous_of_gauge_lip (group_homogeneous n) (h.lip_time U hu)
  have hR : Continuous R := ht.mul (continuous_const.mul hc)
  have hi : Integrable R μ := hR.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_group U (2 * r)) hsub)
  have hzero (x) (hx : x ∉ ball (groupDiff n) U (90 * r)) : |R x| = 0 := by
    apply abs_eq_zero.mpr
    by_contra hn
    exact hx ((show gauge (groupDiff n U x) ≤ 2 * r from hsub hn).trans_lt (by linarith))
  have hle (x) : |R x| ≤ K / r ^ 2 * spatialDistance a V x ^ 2 := by
    change |τ U x * (c * P x)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hfit.1]
    refine (mul_le_mul (h.size U hu x) (mul_le_mul hfit.2.1 (hp x)
      (abs_nonneg _) hA.le) (mul_nonneg hfit.1 (abs_nonneg _)) (by positivity)).trans_eq ?_
    unfold K V
    ring
  refine ⟨hi, ?_⟩
  change (∫ x, |R x| ∂μ) ≤ K * r ^ s * e ^ 2
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ofReal_integral_eq_lintegral_ofReal hi.abs.integrableOn
      (Eventually.of_forall fun x => abs_nonneg _)]
  calc
    _ ≤ ∫⁻ x in ball (groupDiff n) U (90 * r), ENNReal.ofReal (K / r ^ 2) *
        ENNReal.ofReal (spatialDistance a V x ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hle x)
    _ ≤ ENNReal.ofReal (K / r ^ 2) * ENNReal.ofReal (r ^ (s + 2) * e ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left hfit.2.2.1 zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr, Real.rpow_two]
      congr 1
      field_simp

private theorem add_mean_correction {R ζ : Point (n+n) → ℝ} (hR : Integrable R μ)
    (hz : ZetaBounds (groupDiff n) μ U r s C ζ) (m : ℝ) :
    Integrable (fun x => R x + m * ζ x) μ ∧
      (∫ x, |R x + m * ζ x| ∂μ) ≤ (∫ x, |R x| ∂μ) + |m| := by
  have hi := Integrable.of_integral_ne_zero (hz.integral.trans_ne one_ne_zero)
  have hsum : Integrable (fun x => R x + m * ζ x) μ := hR.add (hi.const_mul m)
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∫ x, |R x| + |m| * ζ x ∂μ := by
      apply integral_mono hsum.abs (hR.abs.add (hi.const_mul |m|))
      intro x
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (hz.nonneg x), Pi.add_apply]
    _ = _ := by
      rw [integral_add hR.abs (hi.const_mul |m|), integral_const_mul, hz.integral, mul_one]

private theorem enlarge_bump {f : Point (n+n) → ℝ} {b b' : ℝ}
    (h : CenteredBump (groupDiff n) μ U r b f) (hle : b ≤ b') :
    CenteredBump (groupDiff n) μ U r b' f :=
  ⟨h.radius_pos, h.nonneg.trans hle, h.measurable, h.finite, h.centered,
    fun x => (h.size x).trans hle,
    fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle h.radius_pos.le) (gauge_nonneg _)), h.radius⟩

/-- A localized symmetric term splits into a centered bump of linear
amplitude and an integrable error of quadratic cost. No upper bound on
the fitting error is needed. -/
theorem symmetric_local_estimate (n k : ℕ) (hs : s = (k : ℝ) + 2)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ r : ℝ, 0 < r → Below (groupDiff n) μ r →
      ∀ (J : Finset (Point (n+n))) (E : Set (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        TimePartition (groupDiff n) J E r B N θ τ → ∀ U ∈ J, U ∈ μ.support →
      ∀ e : ℝ, 0 ≤ e → ∀ (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
        Fits (groupDiff n) μ s U r 90 A e a L c →
      ∀ F G : Point (n+n) → ℝ, SmoothBlock B F → SmoothBlock B G →
        (∀ z, 4 ≤ gauge z → F z = 0) → (∀ z, 4 ≤ gauge z → G z = 0) →
        (∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t) →
        (∀ x, |Odd.conv (verticalVolume a L) (dilated s r F) x| ≤
          B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2) →
      ∃ g : Point (n+n) → ℝ, CenteredBump (groupDiff n) μ U r (D * e) g ∧
        μ.real (Function.support g) ≤ D * r ^ s ∧
        Integrable (fun x => θ U x * conv μ (dilated s r G) x +
          τ U x * conv μ (dilated s r F) x - g x) μ ∧
        (∫ x, |θ U x * conv μ (dilated s r G) x +
          τ U x * conv μ (dilated s r F) x - g x| ∂μ) ≤ D * r ^ s * e ^ 2 := by
  have hs' : 0 < s := by rw [hs]; positivity
  let T := TimePartition.multiplyConstant (17 * B) B N
  have hT : 0 < T := TimePartition.multiplyConstant_pos (by positivity) B N
  let K := (N : ℝ) * B * A * B
  obtain ⟨W, hW, hrec⟩ := uniform_recenter n hs' hC hT
  let D := max W (K + T)
  have hWD : W ≤ D := le_max_left _ _
  refine ⟨D, hW.trans_le hWD, ?_⟩
  intro μ hμ r hr hD J E θ τ h U hu hU e he a L c hfit F G hF hG hf hg hd hp
  have : μ.Regular := hμ.regular
  let X := discrepancyConv μ a L c (dilated s r F)
  let Y := discrepancyConv μ a L c (dilated s r G)
  let H := fun x => θ U x * Y x + τ U x * X x
  let m := ∫ x, H x ∂μ
  let ζ := normalizedZeta (groupDiff n) μ U r
  let g := recentered H m ζ
  obtain ⟨hc, hsub, hsize, hlip, hmean⟩ :=
    discrepancy_pair h hu hr hB he hfit hF hG hf hg hd
  obtain ⟨hb, hmass⟩ := hrec μ hμ U hU r hr hD e he H hc hsub hsize hlip
  refine ⟨g, enlarge_bump hb (mul_le_mul_of_nonneg_right hWD he),
    hmass.trans (mul_le_mul_of_nonneg_right hWD (Real.rpow_nonneg hr.le _)), ?_⟩
  let P := conv (verticalVolume a L) (dilated s r F)
  let R := fun x => τ U x * (c * P x)
  have hfK := compact_of_gauge_support hf
  have hP : Continuous P := continuous_conv (continuous_dilated s r hF.smooth.continuous)
    (compact_dilated s hr hfK)
  have hplane (x) : |P x| ≤ B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2 := by
    unfold P
    rw [conv_vertical_eq (continuous_dilated s r hF.smooth.continuous) (compact_dilated s hr hfK)]
    exact hp x
  obtain ⟨hiR, hR⟩ := plane_residual h hu hr hA hB hfit hP hplane
  obtain ⟨_, _, hupper⟩ := (group_homogeneous n).upper_growth hs'.le hC
  have hz : ZetaBounds (groupDiff n) μ U r s C ζ := hμ.normalizedZeta_bounds
    (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm (hupper μ hμ) hU hr hD
  have hzero (x) : conv (verticalVolume a L) (dilated s r G) x = 0 := by
    rw [conv_vertical_eq (continuous_dilated s r hG.smooth.continuous)
      (compact_dilated s hr (compact_of_gauge_support hg))]
    exact Odd.conv_vertical_derivative_zero s hr hG.smooth.continuous hfK hd a L x
  have herr (x : Point (n+n)) :
      θ U x * conv μ (dilated s r G) x + τ U x * conv μ (dilated s r F) x - g x =
        R x + m * ζ x := by
    have hY : Y x = conv μ (dilated s r G) x := by
      change conv μ (dilated s r G) x - c * conv (verticalVolume a L) (dilated s r G) x = _
      rw [hzero, mul_zero, sub_zero]
    have hX : X x = conv μ (dilated s r F) x - c * P x := rfl
    dsimp only [g, recentered, H, R]
    rw [hY, hX]
    ring
  simp_rw [herr]
  obtain ⟨hi, hle⟩ := add_mean_correction hiR hz m
  refine ⟨hi, hle.trans ((add_le_add hR hmean).trans ?_)⟩
  change K * r ^ s * e ^ 2 + T * r ^ s * e ^ 2 ≤ D * r ^ s * e ^ 2
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right W (K + T)) (Real.rpow_nonneg hr.le _))
    (sq_nonneg _)

end Parabolic.Odd.Heis
