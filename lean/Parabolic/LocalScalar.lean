-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitComparison
public import Parabolic.LocalMultiply

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {n k N : ℕ} {s r B A e : ℝ} {J : Finset (Point (n+n))}
  {θ τ : Point (n+n) → Point (n+n) → ℝ} {U y : Point (n+n)}
  {E : Set (Point (n+n))} {μ : Measure (Point (n+n))}

theorem compact_group_ball (U : Point (n+n)) (_hr : 0 < r) :
    IsCompact (closedBall (groupDiff n) U r) := by
  have hc : IsCompact {z : Point (n+n) | gauge z ≤ r} := by
    refine (isCompact_closedBall (0 : Point (n+n)) (max r (r^2))).of_isClosed_subset
      (isClosed_Iic.preimage continuous_gauge) ?_
    intro z hz
    change gauge z ≤ r at hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) hz 2)
    exact max_le ((spatial_le_gauge z).trans (hz.trans (le_max_left _ _)))
      ((by linarith [sq_nonneg r] : |z.2| ≤ r^2).trans (le_max_right _ _))
  exact (group_right_closed U).isCompact_preimage hc

def localScalar (μ : Measure (Point (n+n))) (s r : ℝ)
    (θ τ : Point (n+n) → Point (n+n) → ℝ) (U x : Point (n+n)) : ℝ :=
  θ U x * groupConv μ (dilated s r (scalarUnit s)) x +
  τ U x * groupConv μ (dilated s r (scalarPrimitive s)) x

theorem TimePartition.scalar_support (h : TimePartition (groupDiff n) J E r B N θ τ)
    (hu : U ∈ J) (μ : Measure (Point (n+n))) (s : ℝ) :
    tsupport (localScalar μ s r θ τ U) ⊆ closedBall (groupDiff n) U (2*r) :=
  h.multiply_support hu _ _

theorem TimePartition.scalar_plane_zero [IsLocallyFiniteMeasure μ]
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J) (s : ℝ) (hr : 0 < r)
    (hc : Continuous (localScalar μ s r θ τ U))
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
    (∫ p, localScalar μ s r θ τ U p ∂verticalVolume a L) = 0 := by
  let F := groupConv μ (dilated s r (scalarPrimitive s))
  let G := groupConv μ (dilated s r (scalarUnit s))
  let g := fun p => θ U p * F p * r^2
  have hcb := compact_group_ball U (show 0 < 2*r by positivity)
  have hs : HasCompactSupport (localScalar μ s r θ τ U) :=
    hcb.of_isClosed_subset (isClosed_tsupport _) (h.scalar_support hu μ s)
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hcb ?_
    intro x hx
    have ht : θ U x ≠ 0 := by
      intro hzero
      apply hx
      simp [g,hzero]
    exact (h.support U hu).1 (subset_tsupport _ ht)
  apply vertical_derivative_zero a L hc hs hg
  intro x t
  have hd := ((h.time U hu (x,t)).mul (scalar_conv_deriv (μ := μ) s hr x t)).mul_const (r^2)
  have he : (τ U (x,t) / r^2 * F (x,t) + θ U (x,t) * (G (x,t) / r^2)) * r^2 =
      localScalar μ s r θ τ U (x,t) := by
    change _ = θ U (x,t) * G (x,t) + τ U (x,t) * F (x,t)
    field_simp
    ring
  rw [← he]
  exact hd

/-- Use the same point and plane a second time. The derivative integrates
to zero on that plane, and its Lipschitz bound already contains one
factor of the fitting error. -/
theorem TimePartition.scalar_mean [IsLocallyFiniteMeasure μ]
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J)
    (hr : 0 < r) (hy : y ∈ ball (groupDiff n) U r)
    (hfit : Inputs.PlaneFit (groupDiff n) μ k s y r e)
    (ha : 0 ≤ A) (he : 0 ≤ e)
    (hl : ∀ x y, |localScalar μ s r θ τ U x - localScalar μ s r θ τ U y| ≤
      A * e / r * gauge (groupDiff n x y)) :
    |∫ p, localScalar μ s r θ τ U p ∂μ| ≤ A * r^s * e^2 := by
  have hc := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hl
  have hsub := h.scalar_support hu μ s
  have hs : HasCompactSupport (localScalar μ s r θ τ U) :=
    (compact_group_ball U (by positivity : 0 < 2*r)).of_isClosed_subset (isClosed_tsupport _) hsub
  have hsub' : tsupport (localScalar μ s r θ τ U) ⊆ ball (groupDiff n) y (100*r) := by
    intro x hx
    have hu' : gauge (groupDiff n U x) ≤ 2*r := hsub hx
    have hy' : gauge (groupDiff n U y) < r := hy
    refine (group_triangle n y U x).trans_lt ?_
    rw [gauge_groupDiff_comm y U]
    linarith
  refine (hfit.integral_le (by positivity) hc hs hsub' hl
    (h.scalar_plane_zero hu s hr hc)).trans_eq ?_
  rw [Real.rpow_add_one hr.ne']
  field_simp

end Parabolic
