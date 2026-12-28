-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Subgroup
public import Parabolic.EmbedOps
public import Parabolic.GroupTriangle
public import Parabolic.Testing

@[expose] public section
open Set Filter
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {x : Point d} {r B : ℝ} {f : Point d → ℝ}

/-- Compare with a point on the time axis through the center at distance exactly `r`. -/
private theorem test_bound (hr : 0 < r) (hB : 0 ≤ B)
    (hs : tsupport f ⊆ ball par x r)
    (hl : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) (p : Point d) :
    |f p| ≤ B * (2 * r) := by
  let y : Point d := (x.1, x.2 + r ^ 2 / 4)
  have hy : gauge (par x y) = r := by
    apply (pow_left_inj₀ (gauge_nonneg _) hr.le (by decide : 4 ≠ 0)).mp
    rw [gauge_fourth]
    simp [y, par]
    ring
  have hfy : f y = 0 := by
    by_contra hn
    exact hy.not_lt (hs (subset_tsupport f hn))
  by_cases hp : f p = 0
  · rw [hp, abs_zero]
    positivity
  have hpx : gauge (par x p) < r := hs (subset_tsupport f hp)
  have ht := par_triangle p x y
  rw [gauge_par_comm p x, hy] at ht
  have h := hl p y
  rw [hfy, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hB)

/-- The infimum of cones based at the subgroup extends a bounded-below test. -/
private theorem mcshane (hB : 0 ≤ B) (hb : ∃ b, ∀ p, b ≤ f p)
    (hl : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) :
    ∃ H : Point (d + d) → ℝ,
      (∀ p q, |H p - H q| ≤ B * gauge (groupDiff d p q)) ∧
      ∀ p, H (subgroup d p) = f p := by
  obtain ⟨b, hb⟩ := hb
  let g (q : Point (d + d)) (u : Point d) := f u + B * gauge (groupDiff d q (subgroup d u))
  let H (q : Point (d + d)) := ⨅ u, g q u
  have hbelow (q) : BddBelow (range (g q)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hb u).trans (le_add_of_nonneg_right (mul_nonneg hB (gauge_nonneg _)))
  have hle (p q) : H p - B * gauge (groupDiff d p q) ≤ H q := by
    refine le_ciInf fun u => ?_
    have hu : H p ≤ g p u := ciInf_le (hbelow p) u
    have ht := mul_le_mul_of_nonneg_left (group_triangle d p q (subgroup d u)) hB
    unfold g at hu ⊢
    linarith
  refine ⟨H, ?_, ?_⟩
  · intro p q
    rw [abs_le]
    constructor <;> linarith [hle p q, hle q p,
      congrArg (B * ·) (gauge_groupDiff_comm p q)]
  · intro p
    apply le_antisymm
    · have hu : H (subgroup d p) ≤ g (subgroup d p) p :=
        ciInf_le (hbelow _) p
      simpa [g, subgroup_diff, par] using hu
    · refine le_ciInf fun u => ?_
      unfold g
      rw [subgroup_diff, gauge_subgroup]
      linarith [(abs_le.mp (hl p u)).2]

private theorem group_lip_continuous {H : Point (d + d) → ℝ}
    (hl : ∀ p q, |H p - H q| ≤ B * gauge (groupDiff d p q)) : Continuous H := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hc : Continuous (fun q => B * gauge (groupDiff d q p)) :=
    continuous_const.mul (continuous_gauge.comp
      ((group_homogeneous d).continuous.comp (continuous_id.prodMk continuous_const)))
  have hp : B * gauge (groupDiff d p p) < ε := by
    rw [(group_homogeneous d).diag, gauge_zero, mul_zero]
    exact hε
  filter_upwards [(hc.tendsto p).eventually_lt_const hp] with q hq
  rw [Real.dist_eq]
  exact (hl q p).trans_lt hq

private theorem cone_lip (c : Point (d + d)) (R : ℝ) (hB : 0 ≤ B)
    (p q : Point (d + d)) :
    |B * max (R - gauge (groupDiff d c p)) 0 -
      B * max (R - gauge (groupDiff d c q)) 0| ≤ B * gauge (groupDiff d p q) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hB]
  refine mul_le_mul_of_nonneg_left ?_ hB
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_left, abs_le]
    constructor <;> linarith only [group_triangle d c p q, group_triangle d c q p,
      gauge_groupDiff_comm p q]
  · rw [sub_self, abs_zero]
    exact gauge_nonneg _

/-- Extend an intrinsic test to the group, clipping the extension between
opposite cones that vanish outside the ball of radius `3 * r / 2`. -/
theorem extend_test (hr : 0 < r) (hB : 0 ≤ B) (_hf : Continuous f)
    (hs : tsupport f ⊆ ball par x r)
    (hl : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) :
    ∃ F : Point (d + d) → ℝ, Continuous F ∧
      tsupport F ⊆ ball (groupDiff d) (subgroup d x) (2 * r) ∧
      (∀ p q, |F p - F q| ≤ 10 * B * gauge (groupDiff d p q)) ∧
      ∀ p, F (subgroup d p) = f p := by
  have hsize := test_bound hr hB hs hl
  obtain ⟨H, hH, he⟩ := mcshane hB
    ⟨-(B * (2 * r)), fun p => (abs_le.mp (hsize p)).1⟩ hl
  let c := subgroup d x
  let R := 3 * r / 2
  let L := 10 * B
  have hL : 0 ≤ L := mul_nonneg (by norm_num) hB
  let cut (q : Point (d + d)) := L * max (R - gauge (groupDiff d c q)) 0
  let F (q : Point (d + d)) := max (-cut q) (min (cut q) (H q))
  have hcut (p q) : |cut p - cut q| ≤ L * gauge (groupDiff d p q) :=
    cone_lip c R hL p q
  have hFL (p q) : |F p - F q| ≤ L * gauge (groupDiff d p q) := by
    unfold F
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [neg_sub_neg, abs_sub_comm]
      exact hcut p q
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hcut p q) ?_)
      exact (hH p q).trans (mul_le_mul_of_nonneg_right
        (by unfold L; linarith) (gauge_nonneg _))
  refine ⟨F, group_lip_continuous hFL, ?_, hFL, ?_⟩
  · have hc : IsClosed (closedBall (groupDiff d) c R) :=
      isClosed_Iic.preimage (continuous_gauge.comp
        ((group_homogeneous d).continuous.comp (continuous_const.prodMk continuous_id)))
    have hsub : Function.support F ⊆ closedBall (groupDiff d) c R := by
      intro q hq
      change gauge (groupDiff d c q) ≤ R
      by_contra! h
      have hz : cut q = 0 := by
        unfold cut
        rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]
      apply hq
      unfold F
      rw [hz, neg_zero, max_eq_left (min_le_left _ _)]
    exact (closure_minimal hsub hc).trans fun q hq =>
      lt_of_le_of_lt hq (show R < 2 * r by unfold R; linarith)
  · intro p
    have hfit : |f p| ≤ cut (subgroup d p) := by
      by_cases hp : f p = 0
      · rw [hp, abs_zero]
        exact mul_nonneg hL (le_max_right _ _)
      have hpx : gauge (par x p) < r := hs (subset_tsupport f hp)
      unfold cut c
      rw [subgroup_diff, gauge_subgroup]
      refine (hsize p).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hL))
      unfold L R
      rw [mul_comm 10 B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hB
    obtain ⟨hlo, hhi⟩ := abs_le.mp hfit
    unfold F
    rw [he, min_eq_right hhi, max_eq_right hlo]

end Parabolic.Odd
