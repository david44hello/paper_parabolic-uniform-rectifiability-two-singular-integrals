-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LineMeasure
public import Parabolic.TentLocal
public import Parabolic.TimePairSum
public import Parabolic.WeightedPiece
public import Parabolic.TentAssemble

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
open scoped Classical
variable {d k N : ℕ} {μ : Measure (Point d)} {s C M r w B : ℝ}
  {J : Finset (Point (d+d))} {θ τ : Point (d+d) → Point (d+d) → ℝ}

/-- Reassemble the derivative of the time cutoff on the lifted support.
The terms with the derivative of the partition sum to zero. -/
theorem weighted_partition (hμ : ADR par s C μ)
    (hJ : ∀ U ∈ J, U ∈ (lifted μ).support)
    (h : TimePartition (groupDiff d) J
      ((lifted μ).support ∩ closedBall (groupDiff d) 0 2) r B N θ τ)
    (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) (j : ℤ) :
    mass (lineMeasure (lifted μ)) w j - mass (lineMeasure (lifted μ)) w (j+1) =
      ∑ U ∈ J, ∫ x, weight x ^ 2 * localPiece r w j θ τ U x ∂lifted μ := by
  have : (lifted μ).Regular := hμ.lifted.regular
  have hi (U) (hu : U ∈ J) :
      Integrable (fun x => weight x ^ 2 * localPiece r w j θ τ U x) (lifted μ) := by
    obtain ⟨_,_,hl⟩ := localPiece_bounds h hu hr hw hw' j
    have hc := NetPartition.continuous_of_gauge_lip (group_homogeneous d) hl
    exact ((weight_cont.pow 2).mul hc).integrable_of_hasCompactSupport
      (weight_sq_compact.mul_right)
  rw [mass_sub_mass_eq hμ.lifted ((half_pos (sq_pos_of_pos hr)).trans_le hw),
    ← integral_finsetSum J hi]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae (μ := lifted μ)] with x hx
  simp only [← Finset.mul_sum]
  by_cases hx' : x ∈ closedBall (groupDiff d) 0 2
  · have ht (U) (hu : U ∈ J) : localTime U x = x.2 := by
      have hU := hJ U hu
      rw [support_lifted] at hU hx
      obtain ⟨u,_,rfl⟩ := hU
      obtain ⟨y,_,rfl⟩ := hx
      exact localTime_subgroup u y
    apply congrArg (weight x ^ 2 * ·)
    refine Eq.trans (h.sum_multiply (fun p => F w j p.2 / r^2) (fun p => D w j p.2)
      ⟨hx,hx'⟩).symm (Finset.sum_congr rfl ?_)
    intro U hu
    simp only [localPiece, ht U hu]
  have hq : 2 ≤ gauge x := by
    change ¬ gauge (groupDiff d 0 x) ≤ 2 at hx'
    rw [gauge_groupDiff_comm,groupDiff_zero_right] at hx'
    exact (not_le.mp hx').le
  simp [weight_vanish hq]

/-- Fixed-center mass bounds summed by Cauchy–Schwarz. The restriction
to the indicated time window is imposed on both factors. -/
theorem split_window (hμ : ADR par s C μ)
    (hJ : ∀ U ∈ J, U ∈ (lifted μ).support)
    (h : TimePartition (groupDiff d) J
      ((lifted μ).support ∩ closedBall (groupDiff d) 0 2) r B N θ τ)
    (hr : 0 < r) (hw : r^2/2 ≤ w) (hw' : w ≤ r^2) (j : ℤ)
    (A : ℝ) (ha : 0 ≤ A) (e : Point (d+d) → ℝ) (he : ∀ U ∈ J, 0 ≤ e U)
    (hb : ∀ U ∈ J, |∫ x, weight x ^ 2 * localPiece r w j θ τ U x ∂lifted μ|^2 ≤
       A * e U * ∫ x in closedBall (groupDiff d) U (2*r), weight x^2 ∂lifted μ) :
    (mass (lineMeasure (lifted μ)) w j - mass (lineMeasure (lifted μ)) w (j+1))^2 ≤
      A * (∑ U ∈ J, if |U.2 - (j:ℝ)*w| < 3*r^2 then e U else 0) *
        (∑ U ∈ J, if |U.2 - (j:ℝ)*w| < 3*r^2 then
          (∫ x in closedBall (groupDiff d) U (2*r), weight x^2 ∂lifted μ) else 0) := by
  rw [weighted_partition hμ hJ h hr hw hw' j]
  refine pair_sum J _ _ _ ha (fun U hU => ?_) (fun U hU => ?_) ?_
  · split
    · exact he U hU
    · exact le_rfl
  · split
    · exact integral_nonneg fun x => sq_nonneg _
    · exact le_rfl
  intro U hu
  split
  · simpa only [sq_abs] using hb U hu
  · rename_i hn
    simp only [localPiece_zero h hu hr hw hw' (not_lt.mp hn), mul_zero, integral_zero,
      sq, le_refl]

end TimeTent

end Parabolic
