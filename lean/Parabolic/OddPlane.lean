-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddDouble
public import Parabolic.OddTransport

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace Odd

variable {d k : ℕ} {g H : Point d → ℝ} {s r t : ℝ}

theorem transport_at_chart (hs : s = (k : ℝ) + 2) (hr : 0 < r)
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (z : Point k) :
    let p := affineChart a L z
    (∫ q, transport s r t g H p q ∂verticalVolume a L) =
      profile L (fun w => H w * (g p - g (p - scale t w))) 0 := by
  intro p
  let F := fun w => H w * (g p - g (p - scale t w))
  have hcF : Continuous F := by unfold F scale; fun_prop
  have hkF : HasCompactSupport F := hK.mul_right
  have hfun : transport s r t g H p = fun q => dilated s r F (par p q) := by
    funext q
    have he : scale t (scale r⁻¹ (par p q)) = scale (t/r) (par p q) := by
      simp only [scale, div_eq_mul_inv, mul_smul, mul_pow, mul_assoc]
    simp only [transport, dilated, F, he, mul_assoc]
  have hchart : r⁻¹ • (p.1 - a) = 0 + L (r⁻¹ • z.1) := by
    simp [p, affineChart, map_smul]
  rw [hfun]
  change conv _ _ _ = _
  rw [conv_dilated_profile hs hr hcF hkF, hchart, profile_add_range]

/-- The displacement on a vertical plane sees only the final scale t. -/
theorem transport_plane_step (hs : s = (k : ℝ) + 2) (hr : 0 < r) {r' : ℝ} (hr' : 0 < r')
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (θ : Point d → ℝ) :
    (∫ p, ∫ q, θ p * (transport s r' t g H p q - transport s r t g H p q)
      ∂verticalVolume a L ∂verticalVolume a L) = 0 := by
  have hi (p : Point d) (u : ℝ) (hu : 0 < u) :
      Integrable (transport s u t g H p) (verticalVolume a L) := by
    have he : Isometry (par p) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [dist_eq_norm, dist_comm x y, dist_eq_norm, par, par,
        show p - x - (p - y) = y - x by abel]
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((continuous_dilated s u hc).comp he.continuous).mul
        (continuous_const.sub (hg.comp (by unfold scale par; fun_prop)))
    · exact ((compact_dilated s hu hK).comp_isClosedEmbedding he.isClosedEmbedding).mul_right
  rw [verticalVolume, (affineChart_isometry a L).isClosedEmbedding.measurableEmbedding.integral_map]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with z
  let p := affineChart a L z
  change (∫ q, θ p * (transport s r' t g H p q - transport s r t g H p q)
    ∂verticalVolume a L) = 0
  rw [integral_const_mul, integral_sub (hi p r' hr') (hi p r hr),
    transport_at_chart hs hr' hc hK hg a L z, transport_at_chart hs hr hc hK hg a L z,
    sub_self, mul_zero]

theorem anchored_integrable (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ]
    (hc : Continuous H) (hK : HasCompactSupport H) (hg : Continuous g)
    (hk : HasCompactSupport g) :
    Integrable (Function.uncurry fun p q => H (par p q) * g p) (μ.prod μ) := by
  have hc' : Continuous (fun z : Point d × Point d => H (par z.1 z.2) * g z.1) :=
    (hc.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_fst)
  apply hc'.integrable_of_hasCompactSupport
  let F := fun z : Point d × Point d => (z.1, z.1 - z.2)
  have hF : Continuous F := by unfold F; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((hk.isCompact.prod hK.isCompact).image hF)
  rintro ⟨p,q⟩ hn
  change H (par p q) * g p ≠ 0 at hn
  exact ⟨(p, par p q), ⟨subset_tsupport g (right_ne_zero_of_mul hn),
    subset_tsupport H (left_ne_zero_of_mul hn)⟩, by simp [F, par]⟩

theorem transport_diagonal (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ]
    (ht : 0 < t) (hc : Continuous H) (hK : HasCompactSupport H)
    (ho : ∀ z, H (-z) = - H z) (hg : Continuous g) (hk : HasCompactSupport g) :
    (∫ p, ∫ q, transport s t t g H p q ∂μ ∂μ) =
      2 * ∫ p, g p * conv μ (dilated s t H) p ∂μ := by
  let Q := fun p q => dilated s t H (par p q) * g p
  have hi : Integrable (Function.uncurry Q) (μ.prod μ) :=
    anchored_integrable μ (continuous_dilated s t hc) (compact_dilated s ht hK) hg hk
  have hQ : transport s t t g H = fun p q => Q p q + Q q p := by
    funext p q
    have h₁ : scale (t/t) (par p q) = par p q := by simp [scale, div_self ht.ne']
    have h₂ : scale t⁻¹ (par q p) = -scale t⁻¹ (par p q) := by
      rw [show par q p = -par p q from (neg_sub _ _).symm]
      simp [scale]
    rw [transport, h₁, show p - par p q = q from sub_sub_cancel _ _]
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

/-- At the top scale the same-plane integral vanishes. Move the displacement
down to the final scale and use oddness there. -/
theorem transport_plane_zero (hs : s = (k : ℝ) + 2) (hr : 0 < r) (ht : 0 < t)
    (hc : Continuous H) (hK : HasCompactSupport H) (ho : ∀ z, H (-z) = - H z)
    (hodd : spatialOdd H) (hg : Continuous g) (hk : HasCompactSupport g)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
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
  rw [conv_dilated_profile hs ht hc hK, hchart, profile_add_range, profile_zero hodd, mul_zero]

end Odd

end Parabolic
