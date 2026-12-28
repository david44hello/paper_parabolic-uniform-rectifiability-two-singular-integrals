-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase

@[expose] public section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ} {g H : Point (n+n) → ℝ} {s r t : ℝ}

/-- At each spatial point of the plane the group shear translates the
entire time fiber, preserving its integral. -/
theorem conv_vertical_eq (hc : Continuous H) (hk : HasCompactSupport H)
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (x : Point (n+n)) :
    conv (verticalVolume a L) H x = Odd.conv (verticalVolume a L) H x := by
  have he := group_right_closed x
  have hi : Isometry (par x) := by
    apply Isometry.of_dist_eq
    intro p q
    rw [dist_eq_norm, dist_comm p q, dist_eq_norm, par, par,
      show x - p - (x - q) = q - p by abel]
  rw [conv, Odd.conv, vertical_integral a L (f := fun q => H (groupDiff n x q))
    (hc.comp he.continuous) (hk.comp_isClosedEmbedding he),
    vertical_integral a L (f := fun q => H (par x q))
      (hc.comp hi.continuous) (hk.comp_isClosedEmbedding hi.isClosedEmbedding)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  let w := inner ℝ (rotate (a + L v)) x.1 / 2
  have ht (u : ℝ) : groupDiff n x (a + L v, u) = par x (a + L v, u + w) := by
    apply Prod.ext
    · rfl
    · change x.2 - u - w = x.2 - (u + w)
      abel
  simp_rw [ht]
  exact integral_add_right_eq_self (fun u => H (par x (a + L v, u))) w

private theorem undo_displacement (p q : Point (n+n)) :
    shift p (groupDiff n p q) = q := by
  rw [shift, ← groupDiff_comm_neg q p]
  exact group_invertibleTranslations n q p

private def shiftedTest (t : ℝ) (g H : Point (n+n) → ℝ) (p w : Point (n+n)) : ℝ :=
  H w * (g p - g (shift p (scale t w)))

private theorem continuous_shiftedTest (hc : Continuous H) (hg : Continuous g)
    (t : ℝ) (p : Point (n+n)) : Continuous (shiftedTest t g H p) := by
  have hs : Continuous (scale t : Point (n+n) → Point (n+n)) := by unfold scale; fun_prop
  have ht : Continuous (fun w => shift p (scale t w)) :=
    (continuous_uncurry_groupDiff n).comp (hs.neg.prodMk continuous_const)
  exact hc.mul (continuous_const.sub (hg.comp ht))

private theorem transport_section (s r t : ℝ) (g H : Point (n+n) → ℝ) (p : Point (n+n)) :
    transport s r t g H p = fun q =>
      dilated s r (shiftedTest t g H p) (groupDiff n p q) := by
  have he (z : Point (n+n)) : scale t (scale r⁻¹ z) = scale (t / r) z := by
    simp only [scale, div_eq_mul_inv, mul_smul, mul_pow, mul_assoc]
  funext q
  simp only [transport, dilated, shiftedTest, he, mul_assoc]

/-- At a point of the chart the profile argument lies in the spatial
range of L, leaving just the shift at scale t. -/
theorem transport_at_chart (hs : s = (k : ℝ) + 2) (hr : 0 < r)
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (z : Point k) :
    let p := affineChart a L z
    (∫ q, transport s r t g H p q ∂verticalVolume a L) =
      profile L (fun w => H w * (g p - g (shift p (scale t w)))) 0 := by
  intro p
  have hcF := continuous_shiftedTest hc hg t p
  have hkF : HasCompactSupport (shiftedTest t g H p) := hK.mul_right
  have hchart : r⁻¹ • (p.1 - a) = 0 + L (r⁻¹ • z.1) := by
    simp [p, affineChart, map_smul]
  rw [transport_section]
  change conv (verticalVolume a L) (dilated s r (shiftedTest t g H p)) p = _
  rw [conv_vertical_eq (Odd.continuous_dilated s r hcF) (Odd.compact_dilated s hr hkF),
    Odd.conv_dilated_profile hs hr hcF hkF, hchart, Odd.profile_add_range]
  rfl

/-- The displacement on a vertical plane sees only the final scale t. -/
theorem transport_plane_step (hs : s = (k : ℝ) + 2) (hr : 0 < r) {r' : ℝ} (hr' : 0 < r')
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) (θ : Point (n+n) → ℝ) :
    (∫ p, ∫ q, θ p * (transport s r' t g H p q - transport s r t g H p q)
      ∂verticalVolume a L ∂verticalVolume a L) = 0 := by
  have hi (p : Point (n+n)) (u : ℝ) (hu : 0 < u) :
      Integrable (transport s u t g H p) (verticalVolume a L) := by
    have hkF : HasCompactSupport (shiftedTest t g H p) := hK.mul_right
    rw [transport_section]
    exact group_section_integrable (Odd.continuous_dilated s u (continuous_shiftedTest hc hg t p))
      (Odd.compact_dilated s hu hkF) p
  rw [verticalVolume, (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.integral_map]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  let p := affineChart a L z
  change (∫ q, θ p * (transport s r' t g H p q - transport s r t g H p q)
    ∂verticalVolume a L) = 0
  rw [integral_const_mul, integral_sub (hi p r' hr') (hi p r hr),
    transport_at_chart hs hr' hc hK hg a L z, transport_at_chart hs hr hc hK hg a L z,
    sub_self, mul_zero]

/-- Knowing the anchor p and the displacement recovers q by the group
shift. Thus compact support in these two variables bounds the entire pair. -/
theorem anchored_integrable (μ : Measure (Point (n+n))) [IsFiniteMeasureOnCompacts μ]
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (hk : HasCompactSupport g) :
    Integrable (Function.uncurry fun p q => H (groupDiff n p q) * g p) (μ.prod μ) := by
  have hc' : Continuous (fun z : Point (n+n) × Point (n+n) =>
      H (groupDiff n z.1 z.2) * g z.1) :=
    (hc.comp (continuous_uncurry_groupDiff n)).mul (hg.comp continuous_fst)
  apply hc'.integrable_of_hasCompactSupport
  let F := fun z : Point (n+n) × Point (n+n) => (z.1, shift z.1 z.2)
  have hF : Continuous F :=
    continuous_fst.prodMk ((continuous_uncurry_groupDiff n).comp
      (continuous_snd.neg.prodMk continuous_fst.neg))
  apply HasCompactSupport.of_support_subset_isCompact ((hk.isCompact.prod hK.isCompact).image hF)
  rintro ⟨p, q⟩ hn
  change H (groupDiff n p q) * g p ≠ 0 at hn
  exact ⟨(p, groupDiff n p q), ⟨subset_tsupport g (right_ne_zero_of_mul hn),
    subset_tsupport H (left_ne_zero_of_mul hn)⟩, by simp only [F, undo_displacement]⟩

/-- At equal scales the shift recovers the second endpoint. Inversion
oddness then identifies the two integrals after the variable swap. -/
theorem transport_diagonal (μ : Measure (Point (n+n))) [IsFiniteMeasureOnCompacts μ]
    (ht : 0 < t) (hc : Continuous H) (hK : HasCompactSupport H)
    (ho : ∀ z, H (-z) = -H z) (hg : Continuous g) (hk : HasCompactSupport g) :
    (∫ p, ∫ q, transport s t t g H p q ∂μ ∂μ) =
      2 * ∫ p, g p * conv μ (dilated s t H) p ∂μ := by
  let Q := fun p q => dilated s t H (groupDiff n p q) * g p
  have hi : Integrable (Function.uncurry Q) (μ.prod μ) :=
    anchored_integrable μ (Odd.continuous_dilated s t hc) (Odd.compact_dilated s ht hK) hg hk
  have hQ : transport s t t g H = fun p q => Q p q + Q q p := by
    funext p q
    have h₁ : scale (t / t) (groupDiff n p q) = groupDiff n p q := by
      simp [scale, div_self ht.ne']
    have h₂ : scale t⁻¹ (groupDiff n q p) = -scale t⁻¹ (groupDiff n p q) := by
      rw [groupDiff_comm_neg q p]
      simp [scale]
    rw [transport, h₁, undo_displacement]
    simp only [Q, dilated, h₂, ho]
    ring
  have hswap : Integrable (Function.uncurry fun p q => Q q p) (μ.prod μ) := hi.swap
  have hq : (∫ z, Function.uncurry Q z ∂μ.prod μ) =
      ∫ p, g p * conv μ (dilated s t H) p ∂μ := by
    rw [integral_prod _ hi]
    simp only [Function.uncurry_apply_pair, Q, integral_mul_const, conv, mul_comm (g _)]
  rw [hQ]
  refine (integral_prod (Function.uncurry fun p q => Q p q + Q q p) (hi.add hswap)).symm.trans ?_
  refine (integral_add hi hswap).trans ?_
  rw [hq, integral_prod _ hswap, two_mul]
  congr 1
  exact (integral_integral_swap (f := Q) hi).symm.trans ((integral_prod _ hi).symm.trans hq)

/-- On a vertical plane the first scale can be replaced by the final
one. The diagonal integral then vanishes by spatial oddness. -/
theorem transport_plane_zero (hs : s = (k : ℝ) + 2) (hr : 0 < r) (ht : 0 < t)
    (hc : Continuous H) (hK : HasCompactSupport H) (ho : ∀ z, H (-z) = -H z)
    (hodd : spatialOdd H) (hg : Continuous g) (hk : HasCompactSupport g)
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
    (∫ p, ∫ q, transport s r t g H p q ∂verticalVolume a L ∂verticalVolume a L) = 0 := by
  have he : (∫ p, ∫ q, transport s r t g H p q ∂verticalVolume a L ∂verticalVolume a L) =
      ∫ p, ∫ q, transport s t t g H p q ∂verticalVolume a L ∂verticalVolume a L := by
    rw [verticalVolume, (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.integral_map,
      (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (transport_at_chart (t := t) hs hr hc hK hg a L z).trans
      (transport_at_chart hs ht hc hK hg a L z).symm
  rw [he, transport_diagonal _ ht hc hK ho hg hk, verticalVolume,
    (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.integral_map]
  apply mul_eq_zero_of_right
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  let p := affineChart a L z
  have hchart : t⁻¹ • (p.1 - a) = 0 + L (t⁻¹ • z.1) := by simp [p, affineChart, map_smul]
  change g p * conv (verticalVolume a L) (dilated s t H) p = 0
  rw [conv_vertical_eq (Odd.continuous_dilated s t hc) (Odd.compact_dilated s ht hK),
    Odd.conv_dilated_profile hs ht hc hK, hchart, Odd.profile_add_range, Odd.profile_zero hodd,
    mul_zero]

end Parabolic.Odd.Heis
