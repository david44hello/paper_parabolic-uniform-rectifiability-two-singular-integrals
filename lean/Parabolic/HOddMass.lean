-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.ScalarTest
public import Parabolic.Symmetrize
public import Parabolic.Sharp
public import Parabolic.BumpSum
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s C : ℝ}

/-- At a fixed scale the open half-radius balls are pairwise disjoint,
including when the separation is attained. -/
theorem separated_half_balls {r : ℝ} {J : Finset (Point (n+n))}
    (hsep : (J : Set (Point (n+n))).Pairwise (fun y z => r ≤ gauge ((groupDiff n) y z))) :
    (J : Set (Point (n+n))).PairwiseDisjoint (fun y => ball (groupDiff n) y (r / 2)) := by
  intro y hy z hz hne
  refine Set.disjoint_left.mpr ?_
  intro q hq hq'
  have hyq : gauge ((groupDiff n) y q) < r / 2 := hq
  have hqz : gauge ((groupDiff n) q z) < r / 2 := (gauge_groupDiff_comm q z).trans_lt hq'
  exact (hsep hy hz hne).not_gt (((group_triangle n) y q z).trans_lt
    ((add_lt_add hyq hqz).trans_eq (add_halves r)))

/-- The mass of a separated family in a closed R-ball. Only the small
radius r has to be below the support diameter. -/
theorem disjoint_mass (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ x ∈ μ.support, ∀ R r : ℝ, 0 < r → r ≤ R → Below (groupDiff n) μ r →
      ∀ J : Finset (Point (n+n)), (J : Set (Point (n+n))) ⊆ μ.support ∩ closedBall (groupDiff n) x R →
        (J : Set (Point (n+n))).Pairwise (fun y z => r ≤ gauge ((groupDiff n) y z)) →
        (J.card : ℝ) * r ^ s ≤ A * R ^ s := by
  obtain ⟨G, hG, hg⟩ := (group_homogeneous n).upper_growth hs.le hC
  refine ⟨G * C * (3 : ℝ) ^ s, by positivity, ?_⟩
  intro μ hμ x hx R r hr hrR hD J hJ hsep
  have hR := hr.trans_le hrR
  have hsub : (⋃ y ∈ J, ball (groupDiff n) y (r / 2)) ⊆ ball (groupDiff n) x (3 / 2 * R) := by
    intro q hq
    obtain ⟨y, hy, hyq⟩ := mem_iUnion₂.mp hq
    have hxy : gauge ((groupDiff n) x y) ≤ R := (hJ hy).2
    have hlt : gauge ((groupDiff n) y q) < r / 2 := hyq
    exact ((group_triangle n) x y q).trans_lt (by linarith only [hxy, hlt, hrR])
  have hu := hg μ hμ x hx (3 / 2 * R) (by positivity)
  have hmass : ENNReal.ofReal (J.card * ((r / 2) ^ s / C)) ≤
      ENNReal.ofReal (G * (3 / 2 * R) ^ s) := by
    calc
      _ = ∑ _y ∈ J, ENNReal.ofReal ((r / 2) ^ s / C) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
      _ ≤ ∑ y ∈ J, μ (ball (groupDiff n) y (r / 2)) := by
        exact Finset.sum_le_sum fun y hy =>
          (hμ.bounds y (hJ hy).1 _ (half_pos hr) (hD.mono (half_le_self hr.le))).1
      _ = μ (⋃ y ∈ J, ball (groupDiff n) y (r / 2)) :=
        (measure_biUnion_finset (separated_half_balls hsep) (fun y _ => measurable_ball y _)).symm
      _ ≤ _ := (measure_mono hsub).trans hu
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass
  calc
    _ = J.card * ((r / 2) ^ s / C) * (C * (2 : ℝ) ^ s) := by
      rw [Real.div_rpow hr.le (by norm_num)]
      field_simp
    _ ≤ G * (3 / 2 * R) ^ s * (C * (2 : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hR.le,
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)]
      field_simp

end Parabolic.Odd.Heis
