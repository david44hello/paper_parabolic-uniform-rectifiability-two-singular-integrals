-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Parabolic.HeatMax
public import Parabolic.AnnularScale

@[expose] public section
noncomputable section
namespace Parabolic

variable {k : ℕ}

/-- The scalar heat factor has homogeneity one degree lower than evenHeat. -/
theorem heat_group_bounds (k : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ GroupKernelBounds k (s + 1) (heat s) B := by
  apply group_kernel_bounds_of_homogeneous
  · intro z hz
    exact (contDiffAt_heat s (mt (gauge_eq_zero_iff z).mpr hz.ne')).of_le (by simp)
  · intro a ha z
    exact heat_scale s ha z

private theorem heat_on_subgroup (s : ℝ) (p : Point k) :
    heat s (subgroup k p) = heat s p :=
  congrFun (heat_comp_linearChart (firstBlock k) s) p

/-- Restriction to the first spatial block removes the group shear.
The argument also applies to the purely temporal case k = 0. -/
theorem heat_size_difference (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      (∀ p : Point k, 0 < gauge p →
        |heat ((k : ℝ) + 2) p| ≤ B * (gauge p) ^ (-(k : ℝ) - 3)) ∧
      (∀ p q : Point k, 0 < gauge p → 2 * gauge q ≤ gauge p →
        |heat ((k : ℝ) + 2) (par p q) - heat ((k : ℝ) + 2) p| ≤
          B * gauge q * (gauge p) ^ (-(k : ℝ) - 4)) := by
  obtain ⟨B, hB, hK⟩ := heat_group_bounds k ((k : ℝ) + 2)
  have he (p : Point k) :
      groupDiff k (subgroup k p) (subgroup k 0) = subgroup k p := by
    rw [subgroup_diff, par, sub_zero]
  have hg (p : Point k) : gauge (groupDiff k (subgroup k p) (subgroup k 0)) = gauge p := by
    rw [he, gauge_subgroup]
  refine ⟨B, hB, ?_, ?_⟩
  · intro p hp
    have h := (hK (subgroup k p) (subgroup k 0) (subgroup k p)
      (by rwa [hg]) (by rw [hg, (group_homogeneous k).diag, gauge_zero]; positivity)).1
    rw [he, heat_on_subgroup, gauge_subgroup, Real.norm_eq_abs,
      show -((k : ℝ) + 2 + 1) = -(k : ℝ) - 3 by ring] at h
    exact h
  · intro p q hp hq
    have hdist : gauge (groupDiff k (subgroup k p) (subgroup k (par p q))) = gauge q := by
      rw [subgroup_diff, gauge_subgroup, par, par, sub_sub_cancel]
    have h := (hK (subgroup k p) (subgroup k 0) (subgroup k (par p q))
      (by rwa [hg]) (by rw [hdist, hg]; linarith)).2.1
    rw [hdist, he, he, heat_on_subgroup, heat_on_subgroup, gauge_subgroup,
      Real.norm_eq_abs, abs_sub_comm,
      show -((k : ℝ) + 2 + 1) - 1 = -(k : ℝ) - 4 by ring] at h
    exact h

private theorem cut_heat_le {B : ℝ} (hB : 0 < B)
    (hsize : ∀ p : Point k, 0 < gauge p →
      |heat ((k : ℝ) + 2) p| ≤ B * (gauge p) ^ (-(k : ℝ) - 3))
    (p : Point k) {a : ℝ} (ha : 1 ≤ a) :
    |if gauge p < a then 0 else heat ((k : ℝ) + 2) p| ≤ B := by
  split
  · simpa using hB.le
  · next h =>
      have hp := ha.trans (le_of_not_gt h)
      refine (hsize p (zero_lt_one.trans_le hp)).trans ?_
      exact mul_le_of_le_one_right hB.le
        (Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- The two cutoffs are inactive if the center is far from zero and
the displacement is at most half its gauge. -/
private theorem farHeat_difference_of_small_shift {p q : Point k}
    (hp : 2 ≤ gauge p) (hq : 2 * gauge q ≤ gauge p) :
    farHeat (par p q) - centerHeat p =
      heat ((k : ℝ) + 2) (par p q) - heat ((k : ℝ) + 2) p := by
  have ht := par_triangle p q 0
  rw [show par p 0 = p from sub_zero p, show par q 0 = q from sub_zero q] at ht
  have h₁ : 1 ≤ gauge (par p q) := by linarith only [ht, hp, hq]
  rw [farHeat, centerHeat, ite_eq_right h₁.not_gt, ite_eq_right hp.not_gt]

/-- The difference gains one decay power after subtraction at the center.
Both the cutoff region and large shifts are covered by the size bound. -/
theorem farHeat_decay (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : Point k,
      |farHeat (par p q) - centerHeat p| ≤
        B * (1 + gauge p) ^ (-((k + 4 : ℕ) : ℝ)) * (1 + gauge q) ^ (k + 4) := by
  obtain ⟨A, hA, hsize, hdiff⟩ := heat_size_difference k
  refine ⟨2 * A * 3 ^ (k + 4), by positivity, ?_⟩
  intro p q
  have hp₀ := gauge_nonneg p
  have hq₀ := gauge_nonneg q
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  by_cases h : 2 ≤ gauge p ∧ 2 * gauge q ≤ gauge p
  · obtain ⟨hp, hq⟩ := h
    have hp' : 0 < gauge p := by linarith only [hp]
    have he := hdiff p q hp' hq
    rw [show -(k : ℝ) - 4 = -((k + 4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hp'.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)] at he
    have hq' : gauge q ≤ (1 + gauge q) ^ (k + 4) := by
      have h1 : 1 ≤ 1 + gauge q := by linarith
      exact le_trans (by linarith : gauge q ≤ 1 + gauge q)
        (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ k + 4 by omega))
    rw [farHeat_difference_of_small_shift hp hq]
    calc
      _ ≤ |heat ((k : ℝ) + 2) (par p q) - heat ((k : ℝ) + 2) p| *
          (3 * gauge p) ^ (k + 4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only [hp] : 1 + gauge p ≤ 3 * gauge p) _) (abs_nonneg _)
      _ ≤ 3 ^ (k + 4) * (A * gauge q) := by
        rw [mul_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ 3 ^ (k + 4) * (2 * A * (1 + gauge q) ^ (k + 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hq' hq₀ (by positivity))
          (by positivity)
      _ = _ := by ring
  · have hratio : 1 + gauge p ≤ 3 * (1 + gauge q) := by
      by_cases hp : 2 ≤ gauge p
      · have hq : gauge p < 2 * gauge q := lt_of_not_ge fun hq => h ⟨hp, hq⟩
        linarith only [hq, hq₀]
      · linarith only [hp, hq₀]
    have hf : |farHeat (par p q)| ≤ A := cut_heat_le hA hsize _ le_rfl
    have hc : |centerHeat p| ≤ A := cut_heat_le hA hsize _ (by norm_num : (1 : ℝ) ≤ 2)
    have he : |farHeat (par p q) - centerHeat p| ≤ 2 * A :=
      (abs_sub _ _).trans ((add_le_add hf hc).trans_eq (two_mul A).symm)
    calc
      _ ≤ 2 * A * (3 * (1 + gauge q)) ^ (k + 4) :=
        mul_le_mul he (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc (2 * A)]

end Parabolic
