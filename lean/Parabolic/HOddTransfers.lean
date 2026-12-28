-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddNeighbor
public import Parabolic.OddSchur
public import Parabolic.HOddGrid
public import Parabolic.HOddNeighbor
public import Parabolic.HOddSchur

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k N : ℕ} {s A B C P R : ℝ} {μ : Measure (Point (n+n))} {p : Point (n+n)} {a b : ℤ}

private theorem transfer_levels {i : ℤ} (hi : i ∈ Finset.Ico (a + 1) b) :
    i ∈ Finset.Ico a b ∧ i - 1 ∈ Finset.Ico a b := by
  simp only [Finset.mem_Ico] at hi ⊢
  omega

/-- Every normalized tent in either of the two adjacent levels is integrable
on the whole space. The transfer coefficients may be arbitrary here. -/
theorem transfer_integrable (hs : 0 < s) (hμ : ADR (groupDiff n) s C μ)
    (G : LocalGrid μ k s A B N p R (Finset.Ico a b)) (m : ℤ → Point (n+n) → Point (n+n) → ℝ) :
    Integrable (fun x => ∑ i ∈ Finset.Ico (a + 1) b, ∑ U ∈ G.J i, ∑ V ∈ G.J (i - 1),
      m i U V * (normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
        normalizedZeta (groupDiff n) μ V (dyadicRadius (i - 1)) x)) μ := by
  obtain ⟨_, _, hupper⟩ := (group_homogeneous n).upper_growth hs.le hμ.positive
  have hz (i : ℤ) (hi : i ∈ Finset.Ico a b) (U) (hU : U ∈ G.J i) :
      Integrable (normalizedZeta (groupDiff n) μ U (dyadicRadius i)) μ := by
    have h := hμ.normalizedZeta_bounds (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm
      (hupper μ hμ) (G.centers i hi U hU).1 (dyadic_pos i) (G.below_one hi)
    exact Integrable.of_integral_ne_zero (h.integral.trans_ne one_ne_zero)
  refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun U hU =>
    integrable_finsetSum _ fun V hV => ?_
  obtain ⟨hi', hprev⟩ := transfer_levels hi
  exact ((hz i hi' U hU).sub (hz (i - 1) hprev V hV)).const_mul (m i U V)

private theorem transfer_energy (G : LocalGrid μ k s A B N p R (Finset.Ico a b))
    (m : ℤ → Point (n+n) → Point (n+n) → ℝ)
    (hm : ∀ i ∈ Finset.Ico (a + 1) b, ∀ U ∈ G.J i,
      (∑ V ∈ G.J (i - 1), |m i U V|) ≤ P * budget s G.J G.e (Finset.Ico a b) i U) :
    (∑ i ∈ Finset.Ico (a + 1) b, ∑ U ∈ G.J i,
      dyadicRadius i ^ (-s) * (∑ V ∈ G.J (i - 1), |m i U V|) ^ 2) ≤
    P ^ 2 * ∑ i ∈ Finset.Ico a b, ∑ U ∈ G.J i,
      dyadicRadius i ^ (-s) * budget s G.J G.e (Finset.Ico a b) i U ^ 2 := by
  let E (i : ℤ) := ∑ U ∈ G.J i,
    dyadicRadius i ^ (-s) * budget s G.J G.e (Finset.Ico a b) i U ^ 2
  have hE (i : ℤ) : 0 ≤ E i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (dyadic_pos i).le _) (sq_nonneg _)
  have hsub : Finset.Ico (a + 1) b ⊆ Finset.Ico a b := fun _ hi => (transfer_levels hi).1
  calc
    _ ≤ P ^ 2 * ∑ i ∈ Finset.Ico (a + 1) b, E i := by
      simp only [E, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun U hU => ?_
      have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hm i hi U hU) 2
      exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (dyadic_pos i).le (-s))).trans_eq
        (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hE i)) (sq_nonneg P)

/-- The grid budget gives a uniform local L¹ estimate for the neighbor sum,
together with integrability on the entire measure space. -/
theorem transfer_l1 (n k N : ℕ) (hs : 0 < s) (hA : 0 < A) (_hB : 0 < B)
    (hC : 0 < C) (hP : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
      ∀ (G : LocalGrid μ k s A B N p R (Finset.Ico a b)) (m : ℤ → Point (n+n) → Point (n+n) → ℝ),
      (∀ i ∈ Finset.Ico (a + 1) b, ∀ U ∈ G.J i, ∀ V ∈ G.J (i - 1),
        6 * dyadicRadius i < gauge ((groupDiff n) U V) → m i U V = 0) →
      (∀ i ∈ Finset.Ico (a + 1) b, ∀ U ∈ G.J i,
        (∑ V ∈ G.J (i - 1), |m i U V|) ≤ P * budget s G.J G.e (Finset.Ico a b) i U) →
      Integrable (fun x => ∑ i ∈ Finset.Ico (a + 1) b, ∑ U ∈ G.J i, ∑ V ∈ G.J (i - 1),
        m i U V * (normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
          normalizedZeta (groupDiff n) μ V (dyadicRadius (i - 1)) x)) μ ∧
      (∫ x in ball (groupDiff n) p (R / 16),
        |∑ i ∈ Finset.Ico (a + 1) b, ∑ U ∈ G.J i, ∑ V ∈ G.J (i - 1),
          m i U V * (normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
            normalizedZeta (groupDiff n) μ V (dyadicRadius (i - 1)) x)| ∂μ) ≤ D * R ^ s := by
  obtain ⟨K, hK, hbudget⟩ := budget_energy n hs hC
  let W := P ^ 2 * (K * (A * ((N : ℝ) + 1)))
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨D, hD, hneighbor⟩ := neighbor_l1 n hs hC hW
  refine ⟨D, hD, ?_⟩
  intro μ hμ p hp R hR a b _ G m hfar hm
  refine ⟨transfer_integrable hs hμ G m, ?_⟩
  refine hneighbor μ hμ p hp R hR (Finset.Ico (a + 1) b) G.J
    (fun i hi U hU => G.centers i (transfer_levels hi).1 U hU)
    (fun i hi => G.sep i (transfer_levels hi).1) ?_ m hfar ?_ ?_
  · intro i hi
    have hi' := (transfer_levels hi).1
    exact ⟨(G.small i hi').trans (by linarith), G.below i hi'⟩
  · intro i hi _ _ V hV _
    exact (G.centers (i - 1) (transfer_levels hi).2 V hV).1
  · have hb := hbudget μ hμ a b G.J G.e (fun _ hi => G.below_one hi)
      (fun i hi U hU => (G.centers i hi U hU).1) G.sep
    have htotal := hb.trans (mul_le_mul_of_nonneg_left G.energy hK.le)
    refine (transfer_energy G m hm).trans
      ((mul_le_mul_of_nonneg_left htotal (sq_nonneg P)).trans_eq ?_)
    unfold W
    ring

end Parabolic.Odd.Heis
