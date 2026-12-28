-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ShiftedTime
public import Parabolic.TentDifference
public import Parabolic.LocalScalar

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic.TimeTent

/-- The central derivative of the product of a partition weight and
the time primitive in coordinates based at U. -/
def localPiece {d : ℕ} (r w : ℝ) (j : ℤ)
    (θ τ : Point (d+d) → Point (d+d) → ℝ) (U x : Point (d+d)) : ℝ :=
  θ U x * D w j (localTime U x) + τ U x * (F w j (localTime U x) / r^2)

variable {d k N : ℕ} {J : Finset (Point (d+d))} {E : Set (Point (d+d))}
  {r w B s e : ℝ} {θ τ : Point (d+d) → Point (d+d) → ℝ}
  {U y : Point (d+d)} {μ : Measure (Point (d+d))}

theorem localPiece_support (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (w : ℝ) (j : ℤ) :
    tsupport (localPiece r w j θ τ U) ⊆ closedBall (groupDiff d) U (2*r) :=
  h.multiply_support hu (fun x => F w j (localTime U x) / r^2) (fun x => D w j (localTime U x))

/-- At widths comparable to r² the two factors have uniform local
size and Lipschitz bounds. The partition supplies global bounds. -/
theorem localPiece_bounds (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) (j : ℤ) :
    tsupport (localPiece r w j θ τ U) ⊆ closedBall (groupDiff d) U (2*r) ∧
    (∀ x, |localPiece r w j θ τ U x| ≤ TimePartition.multiplyConstant 12 B N) ∧
    ∀ x y, |localPiece r w j θ τ U x - localPiece r w j θ τ U y| ≤
      TimePartition.multiplyConstant 12 B N / r * gauge (groupDiff d x y) := by
  have hr₂ := sq_pos_of_pos hr
  have hw₀ := (half_pos hr₂).trans_le hw
  let P := fun x => F w j (localTime U x) / r^2
  let H := fun x => D w j (localTime U x)
  let T := closedBall (groupDiff d) U (3*r)
  have hP (x) (_ : x ∈ T) : |P x| ≤ 12 * (1 : ℝ) := by
    unfold P
    rw [abs_div, abs_of_pos hr₂]
    exact ((div_le_one hr₂).mpr ((F_bound hw₀ _ _).trans hw')).trans (by norm_num)
  have hH (x) (_ : x ∈ T) : |H x| ≤ 12 * (1 : ℝ) :=
    (D_le_one hw₀ _ _).trans (by norm_num)
  have hlip (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      2 * |localTime U x - localTime U y| / (r^2/2) ≤
        12 * 1 / r * gauge (groupDiff d x y) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (localTime_lip hr hx hy) zero_le_two)
      (half_pos hr₂).le).trans_eq ?_
    field_simp
    ring
  have hPl (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      |P x - P y| ≤ 12 * 1 / r * gauge (groupDiff d x y) := by
    unfold P
    rw [← sub_div, abs_div, abs_of_pos hr₂]
    refine le_trans ?_ (hlip x hx y hy)
    exact (div_le_div_of_nonneg_right (F_lip hw₀ j _ _) hr₂.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hr₂) (half_le_self hr₂.le))
  have hHl (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      |H x - H y| ≤ 12 * 1 / r * gauge (groupDiff d x y) := by
    refine (D_lip hw₀ j _ _).trans (le_trans ?_ (hlip x hx y hy))
    exact div_le_div_of_nonneg_left (by positivity) (half_pos hr₂) hw
  unfold localPiece
  simpa only [mul_one, P, H] using
    h.local_multiply hu hr (by norm_num : (0 : ℝ) < 12) zero_le_one hP hH hPl hHl

/-- A center whose time coordinate misses the active time interval
contributes zero at every point, including its support boundary. -/
theorem localPiece_zero (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) {j : ℤ}
    (hfar : 3*r^2 ≤ |U.2 - (j : ℝ)*w|) (x : Point (d+d)) :
    localPiece r w j θ τ U x = 0 := by
  by_contra hn
  have hx := localPiece_support h hu w j (subset_tsupport _ hn)
  have ht : |U.2 - localTime U x| ≤ r^2 := (abs_sub_comm _ _).trans_le (localTime_near hx)
  have ht' : 2*w ≤ |localTime U x - (j : ℝ)*w| := by
    have htri := abs_sub_le U.2 (localTime U x) ((j : ℝ)*w)
    linarith only [htri, ht, hw', hfar]
  obtain ⟨hf, hd⟩ := F_D_zero ((half_pos (sq_pos_of_pos hr)).trans_le hw) ht'
  exact hn (by simp [localPiece, hf, hd])

/-- The derivative of the partition contributes the second term of the piece. -/
theorem localPiece_hasDerivAt (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (hw : 0 < w) (j : ℤ) (x : Space (d+d)) (t : ℝ) :
    HasDerivAt (fun u => θ U (x,u) * F w j (localTime U (x,u)))
      (localPiece r w j θ τ U (x,t)) t := by
  have hF := (F_hasDerivAt hw j (localTime U (x,t))).comp t (localTime_deriv U x t)
  rw [mul_one] at hF
  have hd := (h.time U hu (x,t)).mul hF
  have he : τ U (x,t) / r^2 * F w j (localTime U (x,t)) +
      θ U (x,t) * D w j (localTime U (x,t)) = localPiece r w j θ τ U (x,t) := by
    unfold localPiece
    ring
  rw [← he]
  exact hd

/-- The compactly supported time primitive cancels on every vertical plane. -/
theorem localPiece_plane_zero (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) (j : ℤ)
    (a : Space (d+d)) (L : Space k →ₗᵢ[ℝ] Space (d+d)) :
    (∫ p, localPiece r w j θ τ U p ∂verticalVolume a L) = 0 := by
  obtain ⟨hs, _, hl⟩ := localPiece_bounds h hu hr hw hw' j
  have hc := NetPartition.continuous_of_gauge_lip (group_homogeneous d) hl
  have hball := compact_group_ball U (by positivity : 0 < 2*r)
  have hcomp : HasCompactSupport (localPiece r w j θ τ U) :=
    hball.of_isClosed_subset (isClosed_tsupport _) hs
  let g := fun p => θ U p * F w j (localTime U p)
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hball ?_
    intro p hp
    have hθ : θ U p ≠ 0 := fun hz => hp (by simp [g, hz])
    exact (h.support U hu).1 (subset_tsupport _ hθ)
  exact vertical_derivative_zero a L hc hcomp hg
    (localPiece_hasDerivAt h hu ((half_pos (sq_pos_of_pos hr)).trans_le hw) j)

/-- The plane term in the discrepancy test vanishes. The remaining
factor of r in the discrepancy cancels the Lipschitz scale. -/
theorem localPiece_mean (h : TimePartition (groupDiff d) J E r B N θ τ)
    (hu : U ∈ J) (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) (j : ℤ)
    (hy : y ∈ ball (groupDiff d) U r)
    (hfit : Inputs.PlaneFit (groupDiff d) μ k s y r e) :
    |∫ p, localPiece r w j θ τ U p ∂μ| ≤ TimePartition.multiplyConstant 12 B N * r^s * e := by
  obtain ⟨hsub, _, hl⟩ := localPiece_bounds h hu hr hw hw' j
  have hc := NetPartition.continuous_of_gauge_lip (group_homogeneous d) hl
  have hs : HasCompactSupport (localPiece r w j θ τ U) :=
    (compact_group_ball U (by positivity : 0 < 2*r)).of_isClosed_subset
      (isClosed_tsupport _) hsub
  have hfitSub : tsupport (localPiece r w j θ τ U) ⊆ ball (groupDiff d) y (100*r) := by
    intro x hx
    have hUx : gauge (groupDiff d U x) ≤ 2*r := hsub hx
    have hUy : gauge (groupDiff d U y) < r := hy
    refine (group_triangle d y U x).trans_lt ?_
    rw [gauge_groupDiff_comm y U]
    linarith only [hUx, hUy, hr]
  have hM := TimePartition.multiplyConstant_pos (by norm_num : (0 : ℝ) < 12) B N
  refine (hfit.integral_le (div_pos hM hr).le hc hs hfitSub hl
    (localPiece_plane_zero h hu hr hw hw' j)).trans_eq ?_
  rw [Real.rpow_add_one hr.ne']
  field_simp

end Parabolic.TimeTent
