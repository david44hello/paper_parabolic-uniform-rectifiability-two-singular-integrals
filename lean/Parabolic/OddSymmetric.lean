-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddRecenter
public import Parabolic.OddDifference
public import Parabolic.OddResponse
public import Parabolic.LocalMultiply
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd

variable {d k N : ℕ} {s r C A B e c T : ℝ} {μ : Measure (Point d)}
  {F G H : Point d → ℝ} {U : Point d} {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d}
  {J : Finset (Point d)} {E : Set (Point d)} {θ τ : Point d → Point d → ℝ}

section Convolution

variable [IsLocallyFiniteMeasure μ]

private theorem section_integrable (hf : Continuous F) (hk : HasCompactSupport F)
    (p : Point d) : Integrable (fun q => F (par p q)) μ := by
  have hi : Isometry (par p) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_comm x y, dist_eq_norm, par, par,
      show p - x - (p - y) = y - x by abel]
  exact (hf.comp hi.continuous).integrable_of_hasCompactSupport
    (hk.comp_isClosedEmbedding hi.isClosedEmbedding)

/-- The union of translates over a compact set of centers stays bounded. -/
private theorem local_domination (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (hf : Continuous F) (hk : HasCompactSupport F) (p : Point d) :
    ∃ b : Point d → ℝ, Integrable b μ ∧
      ∀ x ∈ Metric.closedBall p 1, ∀ y, ‖F (par x y)‖ ≤ b y := by
  let S := (fun z : Point d × Point d => z.1 - z.2) ''
    (Metric.closedBall p 1 ×ˢ tsupport F)
  have hs : IsCompact S :=
    ((isCompact_closedBall p 1).prod hk.isCompact).image (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hf
  refine ⟨S.indicator (fun _ => M), (integrable_indicator_iff hs.measurableSet).mpr
    (integrableOn_const hs.measure_lt_top.ne), ?_⟩
  intro x hx y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact hM _
  have he : F (par x y) = 0 := by
    by_contra hn
    exact hy ⟨(x, par x y), ⟨hx, subset_tsupport F hn⟩, sub_sub_cancel x y⟩
  rw [indicator_of_notMem hy, he, norm_zero]

theorem continuous_conv (hf : Continuous F) (hk : HasCompactSupport F) :
    Continuous (conv μ F) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨b, hi, hb⟩ := local_domination μ hf hk p
  refine continuousAt_of_dominated (F := fun x y => F (par x y))
    (Eventually.of_forall fun x => (section_integrable (μ := μ) hf hk x).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [Metric.closedBall_mem_nhds p zero_lt_one] with x hx
    exact Eventually.of_forall (hb x hx)
  · exact Eventually.of_forall fun _ =>
      (hf.comp (continuous_id.sub continuous_const)).continuousAt

/-- Differentiate in the time coordinate against a locally finite measure. -/
theorem conv_time_derivative (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space d) (t : ℝ) :
    HasDerivAt (fun v => conv μ F (x, v)) (conv μ G (x, t)) t := by
  obtain ⟨b, hi, hb⟩ := local_domination μ hg hg' (x, t)
  let V := (fun v : ℝ => (x, v)) ⁻¹' Metric.closedBall (x, t) 1
  have hV : V ∈ 𝓝 t := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v y => F (par (x, v) y)) (F' := fun v y => G (par (x, v) y)) hV
    (Eventually.of_forall fun v => (section_integrable hf hf' (x, v)).aestronglyMeasurable)
    (section_integrable hf hf' _) (section_integrable hg hg' _).aestronglyMeasurable
    (Eventually.of_forall fun y v hv => hb (x, v) hv y) hi ?_).2
  refine Eventually.of_forall fun y v _ => ?_
  have h := (hd (x - y.1) (v - y.2)).comp v ((hasDerivAt_id' v).sub_const y.2)
  rw [mul_one] at h
  exact h

theorem dilated_conv_deriv (s : ℝ) (hr : 0 < r)
    (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space d) (t : ℝ) :
    HasDerivAt (fun v => conv μ (dilated s r F) (x, v))
      (conv μ (dilated s r G) (x, t) / r ^ 2) t := by
  have hp (y : Space d) (u : ℝ) :
      HasDerivAt (fun v => dilated s r F (y, v)) (dilated s r G (y, u) / r ^ 2) u := by
    have h := ((hd (r⁻¹ • y) (r⁻¹ ^ 2 * u)).comp u
      ((hasDerivAt_id' u).const_mul (r⁻¹ ^ 2))).const_mul (r ^ (-s))
    simpa only [Function.comp_def, dilated, scale, div_eq_mul_inv, inv_pow, mul_one,
      mul_assoc] using h
  have h := conv_time_derivative (μ := μ) (G := fun z => dilated s r G z / r ^ 2)
    (continuous_dilated s r hf) (compact_dilated s hr hf')
    ((continuous_dilated s r hg).div_const _)
    ((compact_dilated s hr hg').comp_left (g := fun v : ℝ => v / r ^ 2) (zero_div _))
    hp x t
  simpa only [conv, integral_div] using h

theorem discrepancyConv_deriv (s : ℝ) (hr : 0 < r)
    (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space d) (t : ℝ) :
    HasDerivAt (fun v => discrepancyConv μ a L c (dilated s r F) (x, v))
      (discrepancyConv μ a L c (dilated s r G) (x, t) / r ^ 2) t := by
  have h := (dilated_conv_deriv (μ := μ) s hr hf hf' hg hg' hd x t).sub
    ((dilated_conv_deriv (μ := verticalVolume a L) s hr hf hf' hg hg' hd x t).const_mul c)
  refine h.congr_deriv ?_
  simp only [conv, discrepancyConv, sub_div, mul_div_assoc]

end Convolution

/-- On a vertical plane the weighted pair is the time derivative of
r² times the product of the partition weight and the first convolution. -/
private theorem weighted_plane_zero (h : TimePartition par J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) {X Y : Point d → ℝ}
    (hd : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t)
    (hc : Continuous (fun p => θ U p * Y p + τ U p * X p))
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
    (∫ p, θ U p * Y p + τ U p * X p ∂verticalVolume a L) = 0 := by
  let f := fun p => θ U p * Y p + τ U p * X p
  let g := fun p => θ U p * X p * r ^ 2
  have hK := isCompact_closedBall_par U (2 * r)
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
private theorem weighted_mean (h : TimePartition par J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (he : 0 ≤ e) (hT : 0 < T)
    (hfit : Fits par μ s U r 90 A e a L c) {X Y : Point d → ℝ}
    (hd : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t)
    (hl : ∀ x y, |(θ U x * Y x + τ U x * X x) - (θ U y * Y y + τ U y * X y)| ≤
      T * e / r * gauge (par x y)) :
    |∫ x, θ U x * Y x + τ U x * X x ∂μ| ≤ T * r ^ s * e ^ 2 := by
  let f := fun x => θ U x * Y x + τ U x * X x
  have hc : Continuous f := NetPartition.continuous_of_gauge_lip par_homogeneous hl
  have hs : tsupport f ⊆ ball par U (90 * r) := by
    intro x hx
    have hx' : gauge (par U x) ≤ 2 * r := h.multiply_support hu X Y hx
    exact hx'.trans_lt (by linarith)
  have ht := hfit.2.2.2 f hc hs (T * e / r) (by positivity) hl
  have hz : (∫ p, f p ∂verticalVolume a L) = 0 := weighted_plane_zero h hu hr hd hc a L
  rw [hz, mul_zero, sub_zero, Real.rpow_add_one hr.ne'] at ht
  refine ht.trans_eq ?_
  field_simp

private theorem discrepancy_pair [IsLocallyFiniteMeasure μ]
    (h : TimePartition par J E r B N θ τ) (hu : U ∈ J)
    (hr : 0 < r) (hB : 0 < B) (he : 0 ≤ e) (hfit : Fits par μ s U r 90 A e a L c)
    (hF : SmoothBlock B F) (hG : SmoothBlock B G)
    (hf : ∀ z, 4 ≤ gauge z → F z = 0) (hg : ∀ z, 4 ≤ gauge z → G z = 0)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t) :
    let X := discrepancyConv μ a L c (dilated s r F)
    let Y := discrepancyConv μ a L c (dilated s r G)
    let f := fun x => θ U x * Y x + τ U x * X x
    let T := TimePartition.multiplyConstant (4 * B) B N
    Continuous f ∧ tsupport f ⊆ closedBall par U (2 * r) ∧
    (∀ x, |f x| ≤ T * e) ∧ (∀ x y, |f x - f y| ≤ T * e / r * gauge (par x y)) ∧
    |∫ x, f x ∂μ| ≤ T * r ^ s * e ^ 2 := by
  intro X Y f T
  have hsub : closedBall par U (3 * r) ⊆ closedBall par U (10 * r) :=
    fun x hx => (show gauge (par U x) ≤ 3 * r from hx).trans (by linarith)
  obtain ⟨hX, hlX⟩ := hfit.discrepancyConv_le hF hf hr
  obtain ⟨hY, hlY⟩ := hfit.discrepancyConv_le hG hg hr
  have h₄ : 0 < 4 * B := by positivity
  obtain ⟨hs, hb, hl⟩ := h.local_multiply hu hr h₄ he (F := X) (G := Y)
    (fun x hx => hX x (hsub hx)) (fun x hx => hY x (hsub hx))
    (fun x hx y hy => hlX x (hsub hx) y (hsub hy))
    (fun x hx y hy => hlY x (hsub hx) y (hsub hy))
  have htime : ∀ x t, HasDerivAt (fun v => X (x, v)) (Y (x, t) / r ^ 2) t :=
    discrepancyConv_deriv s hr hF.smooth.continuous (compact_of_gauge_support hf)
      hG.smooth.continuous (compact_of_gauge_support hg) hd
  exact ⟨NetPartition.continuous_of_gauge_lip par_homogeneous hl, hs, hb, hl,
    weighted_mean h hu hr he (TimePartition.multiplyConstant_pos h₄ B N) hfit htime hl⟩

/-- Only the time weight times the primitive's plane response remains.
Its quadratic spatial bound is charged to the distance integral in Fits. -/
private theorem plane_residual [IsLocallyFiniteMeasure μ] {P : Point d → ℝ}
    (h : TimePartition par J E r B N θ τ) (hu : U ∈ J) (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hfit : Fits par μ s U r 90 A e a L c)
    (hc : Continuous P)
    (hp : ∀ x, |P x| ≤ B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2) :
    let R := fun x => τ U x * (c * P x)
    Integrable R μ ∧ (∫ x, |R x| ∂μ) ≤ (N : ℝ) * B * A * B * r ^ s * e ^ 2 := by
  intro R
  let K := (N : ℝ) * B * A * B
  let V := LinearMap.range L.toLinearMap
  have hK : 0 ≤ K := by unfold K; positivity
  have hsub : Function.support R ⊆ closedBall par U (2 * r) := by
    intro x hx
    have hn : τ U x ≠ 0 := fun hz => hx (by simp [R, hz])
    exact (h.support U hu).2 (subset_tsupport _ hn)
  have ht : Continuous (τ U) :=
    NetPartition.continuous_of_gauge_lip par_homogeneous (h.lip_time U hu)
  have hR : Continuous R := ht.mul (continuous_const.mul hc)
  have hi : Integrable R μ := hR.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_par U (2 * r)) hsub)
  have hzero (x) (hx : x ∉ ball par U (90 * r)) : |R x| = 0 := by
    apply abs_eq_zero.mpr
    by_contra hn
    exact hx ((show gauge (par U x) ≤ 2 * r from hsub hn).trans_lt (by linarith))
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
    _ ≤ ∫⁻ x in ball par U (90 * r), ENNReal.ofReal (K / r ^ 2) *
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

private theorem add_mean_correction {R ζ : Point d → ℝ} (hR : Integrable R μ)
    (hz : ZetaBounds par μ U r s C ζ) (m : ℝ) :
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

private theorem enlarge_bump {f : Point d → ℝ} {b b' : ℝ}
    (h : CenteredBump par μ U r b f) (hle : b ≤ b') :
    CenteredBump par μ U r b' f :=
  ⟨h.radius_pos, h.nonneg.trans hle, h.measurable, h.finite, h.centered,
    fun x => (h.size x).trans hle,
    fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle h.radius_pos.le) (gauge_nonneg _)), h.radius⟩

/-- A localized symmetric term splits into a centered bump of linear
amplitude and an integrable error of quadratic cost. No upper bound on
the fitting error is needed. -/
theorem symmetric_local_estimate (d k : ℕ) (hs : s = (k : ℝ) + 2)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ (J : Finset (Point d)) (E : Set (Point d)) (θ τ : Point d → Point d → ℝ),
        TimePartition par J E r B N θ τ → ∀ U ∈ J, U ∈ μ.support →
      ∀ e : ℝ, 0 ≤ e → ∀ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
        Fits par μ s U r 90 A e a L c →
      ∀ F G : Point d → ℝ, SmoothBlock B F → SmoothBlock B G →
        (∀ z, 4 ≤ gauge z → F z = 0) → (∀ z, 4 ≤ gauge z → G z = 0) →
        (∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t) →
        (∀ x, |conv (verticalVolume a L) (dilated s r F) x| ≤
          B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2) →
      ∃ g : Point d → ℝ, CenteredBump par μ U r (D * e) g ∧
        μ.real (Function.support g) ≤ D * r ^ s ∧
        Integrable (fun x => θ U x * conv μ (dilated s r G) x +
          τ U x * conv μ (dilated s r F) x - g x) μ ∧
        (∫ x, |θ U x * conv μ (dilated s r G) x +
          τ U x * conv μ (dilated s r F) x - g x| ∂μ) ≤ D * r ^ s * e ^ 2 := by
  have hs' : 0 < s := by rw [hs]; positivity
  let T := TimePartition.multiplyConstant (4 * B) B N
  have hT : 0 < T := TimePartition.multiplyConstant_pos (by positivity) B N
  let K := (N : ℝ) * B * A * B
  obtain ⟨W, hW, hrec⟩ := uniform_recenter d hs' hC hT
  let D := max W (K + T)
  have hWD : W ≤ D := le_max_left _ _
  refine ⟨D, hW.trans_le hWD, ?_⟩
  intro μ hμ r hr hD J E θ τ h U hu hU e he a L c hfit F G hF hG hf hg hd hp
  have : μ.Regular := hμ.regular
  let X := discrepancyConv μ a L c (dilated s r F)
  let Y := discrepancyConv μ a L c (dilated s r G)
  let H := fun x => θ U x * Y x + τ U x * X x
  let m := ∫ x, H x ∂μ
  let ζ := normalizedZeta par μ U r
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
  obtain ⟨hiR, hR⟩ := plane_residual h hu hr hA hB hfit hP hp
  obtain ⟨_, _, hupper⟩ := (par_homogeneous (d := d)).upper_growth hs'.le hC
  have hz : ZetaBounds par μ U r s C ζ := hμ.normalizedZeta_bounds
    par_homogeneous par_triangle gauge_par_comm (hupper μ hμ) hU hr hD
  have hzero := conv_vertical_derivative_zero s hr hG.smooth.continuous hfK hd a L
  have herr (x : Point d) :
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

end Parabolic.Odd
