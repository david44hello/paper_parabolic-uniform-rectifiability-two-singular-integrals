-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Gap
public import Parabolic.ScalarPiece

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k n : ℕ}

theorem affineChart_isometry (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
    Isometry (affineChart a L) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [affineChart, Prod.dist_eq, L.isometry.dist_eq]

instance vertical_finite_on_compacts (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) :
    IsFiniteMeasureOnCompacts (verticalVolume a L) where
  lt_top_of_isCompact K hK := by
    have he := (affineChart_isometry a L).isClosedEmbedding
    unfold verticalVolume
    rw [he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top

theorem vertical_integral (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d)
    {f : Point d → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    (∫ x, f x ∂verticalVolume a L) = ∫ v : Space k, ∫ t : ℝ, f (a + L v,t) := by
  have he := (affineChart_isometry a L).isClosedEmbedding
  unfold verticalVolume
  rw [he.measurableEmbedding.integral_map]
  exact integral_prod _ ((hc.comp he.continuous).integrable_of_hasCompactSupport
    (hf.comp_isClosedEmbedding he))

theorem time_fiber_compact {g : Point d → ℝ} (hg : HasCompactSupport g) (x : Space d) :
    HasCompactSupport (fun t : ℝ => g (x,t)) := by
  have h : Isometry (fun t : ℝ => (x,t)) := by
    apply Isometry.of_dist_eq
    intro u v
    simp [Prod.dist_eq, dist_nonneg]
  exact hg.comp_isClosedEmbedding h.isClosedEmbedding

theorem time_derivative_zero {f g : Point d → ℝ}
    (hf : Continuous f) (hf' : HasCompactSupport f) (hg : HasCompactSupport g)
    (hder : ∀ x t, HasDerivAt (fun u => g (x,u)) (f (x,t)) t) (x : Space d) :
    (∫ t : ℝ, f (x,t)) = 0 := by
  have hc : Continuous (fun t : ℝ => g (x,t)) := continuous_iff_continuousAt.mpr
    fun t => (hder x t).continuousAt
  exact integral_eq_zero_of_hasDerivAt_of_integrable (hder x)
    ((hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (time_fiber_compact hf' x))
    (hc.integrable_of_hasCompactSupport (time_fiber_compact hg x))

theorem vertical_derivative_zero (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d)
    {f g : Point d → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : HasCompactSupport g) (hder : ∀ x t, HasDerivAt (fun u => g (x,u)) (f (x,t)) t) :
    (∫ x, f x ∂verticalVolume a L) = 0 := by
  rw [vertical_integral a L hf hf']
  simp_rw [time_derivative_zero hf hf' hg hder, integral_zero]

theorem group_right_closed (p : Point (n+n)) :
    Topology.IsClosedEmbedding (groupDiff n p) := by
  let e := (group_homogeneous n).normalizeHomeomorph (group_invertibleTranslations n)
    p (show (0:ℝ) < 1 by norm_num)
  have heq : groupDiff n p = (Homeomorph.neg (Point (n+n))) ∘ e := by
    funext q
    rw [groupDiff_comm_neg p q]
    simp [e, normalizeMap, scale]
  rw [heq]
  exact (Homeomorph.neg _).isClosedEmbedding.comp e.isClosedEmbedding

/-- Time translation and reflection on each fiber remove both the
symplectic term and the height of the evaluation point. -/
theorem vertical_convolution_zero (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n))
    {H : Point (n+n) → ℝ} (hc : Continuous H) (hs : HasCompactSupport H)
    (hz : ∀ x : Space (n+n), (∫ t : ℝ, H (x,t)) = 0) (p : Point (n+n)) :
    (∫ q, H (groupDiff n p q) ∂verticalVolume a L) = 0 := by
  have he := group_right_closed p
  rw [vertical_integral a L (f := fun q => H (groupDiff n p q))
    (hc.comp he.continuous) (hs.comp_isClosedEmbedding he)]
  have hi (x : Space (n+n)) : (∫ t : ℝ, H (groupDiff n p (x,t))) = 0 := by
    let u := p.2 - inner ℝ (rotate x) p.1 / 2
    have hform (t : ℝ) : groupDiff n p (x,t) = (p.1 - x,u - t) := by
      apply Prod.ext
      · rfl
      simp only [groupDiff, u]
      ring
    simp_rw [hform]
    exact (integral_sub_left_eq_self (fun t : ℝ => H (p.1-x,t)) volume u).trans (hz _)
  simp only [hi, integral_zero]

theorem vertical_scalar_primitive_zero (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n))
    (s : ℝ) (p : Point (n+n)) :
    (∫ q, scalarPrimitive s (groupDiff n p q) ∂verticalVolume a L) = 0 := by
  apply vertical_convolution_zero a L (contDiff_scalarPrimitive s).continuous
    (hasCompactSupport_scalarPrimitive s) _ p
  intro x
  have he := integral_neg_eq_self (fun t : ℝ => scalarPrimitive s (x,t)) volume
  simp_rw [scalarPrimitive_time_odd, integral_neg] at he
  linarith


theorem scalar_difference_compact (s : ℝ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasCompactSupport (scalarLower s r - scalarLower s R : Point d → ℝ) := by
  let b := 2 * max r R
  have hb : 0 < b := by unfold b; positivity
  refine (isCompact_closedBall (0 : Point d) (max b (b^2))).of_isClosed_subset (isClosed_tsupport _) ?_
  have hu : tsupport (scalarLower s r - scalarLower s R : Point d → ℝ) ⊆
      {z | gauge z ≤ b} := by
    apply closure_minimal _ (isClosed_Iic.preimage continuous_gauge)
    intro z hz
    by_contra h
    have hz' : b < gauge z := lt_of_not_ge h
    apply hz
    rw [Pi.sub_apply, scalarLower_eq_scalar s hr ((mul_le_mul_of_nonneg_left (le_max_left r R)
      (by norm_num : (0:ℝ) ≤ 2)).trans hz'.le), scalarLower_eq_scalar s hR
        ((mul_le_mul_of_nonneg_left (le_max_right r R) (by norm_num : (0:ℝ) ≤ 2)).trans hz'.le),
      sub_self]
  intro z hz
  have h : gauge z ≤ b := hu hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ((spatial_le_gauge z).trans (h.trans (le_max_left _ _))) ?_
  have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) h 2)
  exact le_trans (by linarith [sq_nonneg b] : |z.2| ≤ b^2) (le_max_right _ _)

theorem vertical_scalar_piece_zero (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n))
    (s : ℝ) (p : Point (n+n)) :
    (∫ q, (scalarLower s (1/2) - scalarLower s 1 : Point (n+n) → ℝ)
      (groupDiff n p q) ∂verticalVolume a L) = 0 := by
  have hc := ((contDiff_scalarLower (d := n+n) s (by norm_num : (0:ℝ) < 1/2)).sub
    (contDiff_scalarLower s zero_lt_one)).continuous
  have hs := scalar_difference_compact (d := n+n) s (by norm_num : (0:ℝ) < 1/2) zero_lt_one
  exact vertical_convolution_zero a L hc hs
    (time_derivative_zero hc hs (hasCompactSupport_scalarPrimitive s) (scalarPrimitive_hasDerivAt s)) p

end Parabolic
