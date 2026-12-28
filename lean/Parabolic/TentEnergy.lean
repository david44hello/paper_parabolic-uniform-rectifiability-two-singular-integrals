-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentPartition
public import Parabolic.WindowOverlap
public import Parabolic.NetArea
public import Parabolic.LiftedPlane
public import Parabolic.SmallNormalize
public import Parabolic.TentTelescoping

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
open scoped Classical
variable {d k N : ℕ} {μ : Measure (Point d)} {s C M r w B : ℝ}
  {J : Finset (Point (d+d))} {θ τ : Point (d+d) → Point (d+d) → ℝ}

/-- At a fixed retained scale the adjacent time differences have a total
quadratic cost bounded by the plane fit errors and the weight variation. -/
theorem one_scale (d : ℕ) (hs : 0 < s) (hC : 0 < C) (B : ℝ) (N : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ r w : ℝ, 0 < r → Below par μ (2*r) → r^2/2 ≤ w → w ≤ r^2 →
      ∀ (J : Finset (Point (d+d))) (θ τ : Point (d+d) → Point (d+d) → ℝ)
        (e : Point (d+d) → ℝ),
        (∀ U ∈ J, U ∈ (lifted μ).support ∧ 0 ≤ e U ∧
          ∃ y ∈ (lifted μ).support ∩ ball (groupDiff d) U r,
            Inputs.PlaneFit (groupDiff d) (lifted μ) k s y r (e U)) →
        (∀ x, (J.filter (fun U => x ∈ closedBall (groupDiff d) U (2*r))).card ≤ N) →
        TimePartition (groupDiff d) J ((lifted μ).support ∩ closedBall (groupDiff d) 0 2)
          r B N θ τ →
        energy (lineMeasure (lifted μ)) w ≤ P * ∑ U ∈ J, r^s * (e U ^ 2 + r^2) := by
  have ht := TimePartition.multiplyConstant_pos (by norm_num : (0:ℝ) < 12) B N
  obtain ⟨A,hA,hbound⟩ := weighted_piece_tsupport d hs hC ht
  refine ⟨100000 * (13 * (A * (N:ℝ))) + 1,by positivity,?_⟩
  intro μ hμ r w hr hD hw hw' J θ τ e he hov h
  have : IsFiniteMeasure (lineMeasure (lifted μ)) := lineMeasure_finite hμ.lifted
  let E := fun U => r^s * (e U ^ 2 + r^2)
  have hE (U) (_ : U ∈ J) : 0 ≤ E U := by unfold E; positivity
  have hJ (U) (hu : U ∈ J) := (he U hu).1
  have hp : 0 < w := (half_pos (sq_pos_of_pos hr)).trans_le hw
  refine (tent_assemble hp hr hw hw' (lineMeasure_ae (lifted μ)) J Prod.snd E hE
    (show 0 ≤ A*(N:ℝ) by positivity) ?_).trans ?_
  swap
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Finset.sum_nonneg hE)
  intro j
  have hb (U) (hu : U ∈ J) :
      |∫ x, weight x ^ 2 * localPiece r w j θ τ U x ∂lifted μ|^2 ≤
      A * E U * ∫ x in closedBall (groupDiff d) U (2*r), weight x^2 ∂lifted μ := by
    obtain ⟨hU,hE',y,hy,hfit⟩ := he U hu
    obtain ⟨hsub,hsize,hl⟩ := localPiece_bounds h hu hr hw hw' j
    exact hbound _ hμ.lifted U hU r hr ((below_lifted μ _).mpr hD) (e U) hE' _
      (NetPartition.continuous_of_gauge_lip (group_homogeneous d) hl) hsub hsize
      (localPiece_mean h hu hr hw hw' j hy.2 hfit)
  refine (split_window hμ hJ h hr hw hw' j A hA.le E hE hb).trans ?_
  have hsum : 0 ≤ ∑ U ∈ J, if |U.2 - (j:ℝ)*w| < 3*r^2 then E U else 0 :=
    Finset.sum_nonneg (fun U hu => by split <;> [exact hE U hu; exact le_rfl])
  exact (mul_le_mul_of_nonneg_left (window_overlap hμ J hJ hov hr hw j)
    (mul_nonneg hA.le hsum)).trans_eq (by ring)
end TimeTent

end Parabolic
