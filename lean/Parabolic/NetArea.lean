-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupNet
public import Parabolic.Sharp
public import Parabolic.BumpSum

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

/-- At one scale the lower ADR bounds charge the centers to the mass
of the radius-four ball, with multiplicity bounded by the given overlap. -/
theorem group_net_area (d : ℕ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (d+d)), ADR (groupDiff d) s C μ →
      0 ∈ μ.support → ∀ r : ℝ, 0 < r → r ≤ 1 → Below (groupDiff d) μ r →
      ∀ J : Finset (Point (d+d)),
        (↑J : Set (Point (d+d))) ⊆ μ.support ∩ closedBall (groupDiff d) 0 2 →
        (∀ x, (J.filter (fun U => x ∈ closedBall (groupDiff d) U (2*r))).card ≤ N) →
        (∑ _U ∈ J, r ^ s) ≤ D := by
  obtain ⟨A, hA, hg⟩ := (group_homogeneous d).upper_growth hs.le hC
  refine ⟨(N : ℝ) * (A * 4 ^ s) * C + 1, by positivity, ?_⟩
  intro μ hμ hz r hr hr1 hd J hJ hov
  let E := fun U : Point (d+d) => ball (groupDiff d) U r
  let V := ball (groupDiff d) (0 : Point (d+d)) 4
  have hm (U) (_ : U ∈ J) : MeasurableSet (E U) :=
    measurableSet_gauge_mem (group_homogeneous d).continuous.measurable measurableSet_Iio U
  have hsub (U) (hU : U ∈ J) : E U ⊆ V := by
    intro x hx
    refine (group_triangle d 0 U x).trans_lt ?_
    linarith only [show gauge (groupDiff d 0 U) ≤ 2 from (hJ hU).2,
      show gauge (groupDiff d U x) < r from hx, hr1]
  have hover (x) : (J.filter (fun U => x ∈ E U)).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hU, (show gauge (groupDiff d U x) < r from hx).le.trans
      (by linarith : r ≤ 2 * r)⟩
  have hmass : (∑ U ∈ J, μ (E U)) ≤ N * μ V := by
    simpa only [setLIntegral_const, one_mul] using
      sample_overlap_le (μ := μ) hm hsub hover (fun _ => 1)
  have hsum : (∑ _U ∈ J, r ^ s) / C ≤ (N : ℝ) * (A * 4 ^ s) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    refine le_trans ?_ (hmass.trans (mul_le_mul_of_nonneg_left
      (hg μ hμ 0 hz 4 (by norm_num)) zero_le))
    exact Finset.sum_le_sum fun U hU => (hμ.bounds U (hJ hU).1 r hr hd).1
  exact ((div_le_iff₀ hC).mp hsum).trans (le_add_of_nonneg_right zero_le_one)

/-- Unit or smaller dyadic radii lie on the nonnegative half of the
integer scale axis, where their sum is bounded by the geometric series. -/
theorem sum_dyadicRadius_sq_le (I : Finset ℤ) (hI : ∀ i ∈ I, dyadicRadius i ≤ 1) :
    (∑ i ∈ I, dyadicRadius i ^ 2) ≤ 2 := by
  have hn (i : ℤ) (hi : i ∈ I) : 0 ≤ i := by
    by_contra! hneg
    have h := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
      (show (0 : ℤ) < -i by omega)
    rw [zpow_zero] at h
    exact (hI i hi).not_gt h
  have hinj : Set.InjOn (fun j : ℤ => (0 - j).natAbs) (↑I : Set ℤ) := by
    intro i hi j hj h
    have hi' := hn i hi
    have hj' := hn j hj
    dsimp at h
    omega
  calc
    _ ≤ ∑ i ∈ I, bumpWeight 0 i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [bumpWeight_ratio (hn i hi), neg_zero, zpow_zero, div_one, sq]
      exact mul_le_of_le_one_left (dyadic_pos i).le (hI i hi)
    _ ≤ 2 := by
      unfold bumpWeight
      rw [← Finset.sum_image hinj]
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two

end Parabolic
