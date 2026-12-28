-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.HOddPlane
public import Parabolic.HOddRecenter
public import Parabolic.HOddDifference
public import Parabolic.HOddDimension
public import Parabolic.LocalMultiply

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ} {s C A B r e c : ℝ}
  {μ : Measure (Point (n+n))} {U : Point (n+n)} {a : Space (n+n)} {L : Space k →ₗᵢ[ℝ] Space (n+n)}
  {H η : Point (n+n) → ℝ}

private theorem small_in_fit (hr : 0 < r) :
    closedBall (groupDiff n) U (2 * r) ⊆ ball (groupDiff n) U (90 * r) := by
  intro x hx
  exact lt_of_le_of_lt (show gauge (groupDiff n U x) ≤ 2 * r from hx) (by linarith)

/-- The cutoff converts the local discrepancy estimate into global bounds,
including pairs straddling the edge of its support. -/
private theorem cutoff_discrepancy [IsLocallyFiniteMeasure μ]
    (hB : 0 < B) (hr : 0 < r) (he : 0 ≤ e)
    (hf : Fits (groupDiff n) μ s U r 90 A e a L c)
    (hH : SmoothBlock B H) (hvan : ∀ z, 4 ≤ gauge z → H z = 0)
    (hη : Test r B η) (hsub : Function.support η ⊆ closedBall (groupDiff n) U (2 * r)) :
    let u := fun x => η x * discrepancyConv μ a L c (dilated s r H) x
    Continuous u ∧ Integrable u μ ∧ tsupport u ⊆ closedBall (groupDiff n) U (2 * r) ∧
      (∀ x, |u x| ≤ 34 * B ^ 2 * e) ∧
      ∀ x y, |u x - u y| ≤ 34 * B ^ 2 * e / r * gauge (groupDiff n x y) := by
  intro u
  have hηs : tsupport η ⊆ closedBall (groupDiff n) U (2 * r) :=
    closure_minimal hsub (isCompact_closedBall_group U _).isClosed
  have hs : tsupport u ⊆ closedBall (groupDiff n) U (2 * r) :=
    tsupport_mul_subset_left.trans hηs
  have hbig : tsupport η ⊆ closedBall (groupDiff n) U (10 * r) :=
    hηs.trans fun _ hx => le_trans hx (by linarith : 2 * r ≤ 10 * r)
  obtain ⟨hsize, hlip⟩ := discrepancyConv_le hf hH hvan hr
  obtain ⟨hb, hl⟩ := TimePartition.weighted_local_bounds hr hB.le
    (mul_nonneg (by positivity : 0 ≤ 17 * B) he) hbig hη.size hη.lip hsize hlip
  rw [show (B + B) * (17 * B * e) = 34 * B ^ 2 * e by ring] at hl
  have hc : Continuous u := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hl
  have hk : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_group U (2 * r))
      ((subset_tsupport u).trans hs)
  refine ⟨hc, hc.integrable_of_hasCompactSupport hk, hs, fun x => (hb x).trans ?_, hl⟩
  nlinarith only [mul_nonneg (sq_nonneg B) he]

/-- The plane response is controlled by the same squared distance appearing
in the fit, so its weighted integral is quadratic in the fit error. -/
private theorem plane_term (hμ : ADR (groupDiff n) s C μ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hf : Fits (groupDiff n) μ s U r 90 A e a L c)
    (hH : SmoothBlock B H)
    (hp : ∀ x, |conv (verticalVolume a L) (dilated s r H) x| ≤
      B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2)
    (hη : Test r B η) (hsub : Function.support η ⊆ closedBall (groupDiff n) U (2 * r)) :
    let w := fun x => η x * (c * conv (verticalVolume a L) (dilated s r H) x)
    Integrable w μ ∧ (∫ x, |w x| ∂μ) ≤ A * B ^ 2 * r ^ s * e ^ 2 := by
  intro w
  let V := LinearMap.range L.toLinearMap
  let S := ball (groupDiff n) U (90 * r)
  let K := A * B ^ 2 / r ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hconv : Measurable (conv (verticalVolume a L) (dilated s r H)) := by
    have hc := (continuous_dilated s r hH.smooth.continuous).comp
      (continuous_uncurry_groupDiff n)
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  have hcη := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hη.lip
  have hm : Measurable w := hcη.measurable.mul (measurable_const.mul hconv)
  have hs : Function.support w ⊆ S := by
    intro x hx
    refine small_in_fit hr (hsub ?_)
    intro hz
    exact hx (by simp [w, hz])
  have hb (x : Point (n+n)) : |w x| ≤ K * spatialDistance a V x ^ 2 := by
    unfold w
    rw [abs_mul, abs_mul, abs_of_nonneg hf.1]
    refine (mul_le_mul (hη.size x) (mul_le_mul hf.2.1 (hp x) (abs_nonneg _) hA.le)
      (mul_nonneg hf.1 (abs_nonneg _)) hB.le).trans_eq ?_
    unfold K V
    ring
  have hd : Integrable (fun x => spatialDistance a V x ^ 2) (μ.restrict S) :=
    heightMoment_integrable hμ U (by positivity : 0 < 90 * r) a V
  have hw : Integrable w (μ.restrict S) := by
    refine (hd.const_mul K).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hb x
  have hcost : (∫ x in S, spatialDistance a V x ^ 2 ∂μ) ≤ r ^ (s + 2) * e ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun x => sq_nonneg _)]
    exact hf.2.2.1
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hw, ?_⟩
  have hout (x) (hx : x ∉ S) : |w x| = 0 := by
    rw [Function.notMem_support.mp (fun hn => hx (hs hn)), abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine (integral_mono hw.abs (hd.const_mul K) hb).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hcost hK).trans_eq ?_
  unfold K
  rw [Real.rpow_add hr, Real.rpow_two]
  field_simp

/-- Recentring with a nonnegative function of mass one costs at most
twice the original L¹ error. -/
private theorem recenter_error {u w f ζ : Point (n+n) → ℝ}
    (hu : Integrable u μ) (hw : Integrable w μ)
    (hf : ∀ x, f x = u x + w x) (hz : ∀ x, 0 ≤ ζ x) (hz₁ : (∫ x, ζ x ∂μ) = 1) :
    let F := recentered f (∫ x, f x ∂μ) ζ
    let g := recentered u (∫ x, u x ∂μ) ζ
    Integrable (fun x => F x - g x) μ ∧
      (∫ x, |F x - g x| ∂μ) ≤ 2 * ∫ x, |w x| ∂μ := by
  intro F g
  have hiζ := Integrable.of_integral_ne_zero (hz₁.trans_ne one_ne_zero)
  have hi : (∫ x, f x ∂μ) = (∫ x, u x ∂μ) + ∫ x, w x ∂μ := by
    simp_rw [hf]
    exact integral_add hu hw
  let m := ∫ x, w x ∂μ
  have he (x) : F x - g x = w x - m * ζ x := by
    unfold F g recentered m
    rw [hi, hf]
    ring
  have heq : (fun x => F x - g x) = fun x => w x - m * ζ x := funext he
  have hin : Integrable (fun x => F x - g x) μ := by
    rw [heq]
    exact hw.sub (hiζ.const_mul m)
  refine ⟨hin, ?_⟩
  have hb (x) : |F x - g x| ≤ |w x| + |m| * ζ x := by
    rw [he]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (hz x)]
  refine (integral_mono hin.abs (hw.abs.add (hiζ.const_mul |m|)) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hw.abs (hiζ.const_mul |m|), integral_const_mul, hz₁, mul_one, two_mul]
  exact add_le_add le_rfl abs_integral_le_integral_abs

private theorem bump_mono {D E : ℝ} {g : Point (n+n) → ℝ}
    (h : CenteredBump (groupDiff n) μ U r D g) (hle : D ≤ E) :
    CenteredBump (groupDiff n) μ U r E g :=
  ⟨h.radius_pos, h.nonneg.trans hle, h.measurable, h.finite, h.centered,
   fun x => (h.size x).trans hle,
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
     (div_le_div_of_nonneg_right hle h.radius_pos.le) (gauge_nonneg _)), h.radius⟩

/-- Fine-scale local decomposition for the antisymmetric argument. The
plane term only enters through its quadratic response estimate. -/
theorem local_anti (n k : ℕ) (hs : s = (k : ℝ) + 2)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ r : ℝ, 0 < r → Below (groupDiff n) μ r → ∀ U ∈ μ.support, ∀ e : ℝ, 0 ≤ e →
      ∀ (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
        Fits (groupDiff n) μ s U r 90 A e a L c →
      ∀ H : Point (n+n) → ℝ, SmoothBlock B H → (∀ z, 4 ≤ gauge z → H z = 0) →
        (∀ x, |Odd.conv (verticalVolume a L) (dilated s r H) x| ≤
          B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2) →
      ∀ η : Point (n+n) → ℝ, Test r B η → Function.support η ⊆ closedBall (groupDiff n) U (2 * r) →
        let f := fun x => η x * conv μ (dilated s r H) x
        let F := recentered f (∫ x, f x ∂μ) (normalizedZeta (groupDiff n) μ U r)
        ∃ g : Point (n+n) → ℝ, CenteredBump (groupDiff n) μ U r (D * e) g ∧
          μ.real (Function.support g) ≤ D * r ^ s ∧
          Integrable (fun x => F x - g x) μ ∧
          (∫ x, |F x - g x| ∂μ) ≤ D * r ^ s * e ^ 2 := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨T, hT, hrec⟩ := uniform_recenter n hs₀ hC (by positivity : 0 < 34 * B ^ 2)
  let D := max T (2 * (A * B ^ 2))
  have hTD : T ≤ D := le_max_left _ _
  have hAD : 2 * (A * B ^ 2) ≤ D := le_max_right _ _
  refine ⟨D, hT.trans_le hTD, ?_⟩
  intro μ hμ r hr hD U hU e he a L c hf H hH hvan hp η hη hsub f F
  have : μ.Regular := hμ.regular
  let ζ := normalizedZeta (groupDiff n) μ U r
  let u := fun x => η x * discrepancyConv μ a L c (dilated s r H) x
  let w := fun x => η x * (c * conv (verticalVolume a L) (dilated s r H) x)
  let g := recentered u (∫ x, u x ∂μ) ζ
  obtain ⟨hc, hi, hsu, hb, hl⟩ := cutoff_discrepancy hB hr he hf hH hvan hη hsub
  obtain ⟨hg, hm⟩ := hrec μ hμ U hU r hr hD e he u hc hsu hb hl
  refine ⟨g, bump_mono hg (mul_le_mul_of_nonneg_right hTD he),
    hm.trans (mul_le_mul_of_nonneg_right hTD (by positivity)), ?_⟩
  have hplane (x : Point (n+n)) :
      |conv (verticalVolume a L) (dilated s r H) x| ≤
        B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2 := by
    rw [conv_vertical_eq (continuous_dilated s r hH.smooth.continuous)
      (compact_dilated s hr (compact_of_gauge_support hvan))]
    exact hp x
  obtain ⟨hw, hwcost⟩ := plane_term hμ hA hB hr hf hH hplane hη hsub
  obtain ⟨_, _, hupper⟩ := (group_homogeneous n).upper_growth hs₀.le hC
  have hz := hμ.normalizedZeta_bounds (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm
    (hupper μ hμ) hU hr hD
  have hsplit (x) : f x = u x + w x := by
    unfold f u w discrepancyConv conv
    ring
  obtain ⟨hres, hcost⟩ := recenter_error hi hw hsplit hz.nonneg hz.integral
  refine ⟨hres, hcost.trans ?_⟩
  calc
    _ ≤ 2 * (A * B ^ 2 * r ^ s * e ^ 2) := mul_le_mul_of_nonneg_left hwcost zero_le_two
    _ = 2 * (A * B ^ 2) * r ^ s * e ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAD (by positivity)) (sq_nonneg _)

end Parabolic.Odd.Heis
