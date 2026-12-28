-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatTest
public import Parabolic.HeatDecay

@[expose] public section
open Set
noncomputable section
namespace Parabolic

variable {d : ℕ} {b : ℝ} {p q : Point d}

/-- The part of the heat kernel removed by the outer window at scale b. -/
def lostHeat (s b : ℝ) (p : Point d) : ℝ :=
  (1 - χ (3 - 2 * gauge p / b)) * heat s p

theorem lostHeat_zero (s : ℝ) (hb : 0 < b) (hp : gauge p ≤ b / 2) :
    lostHeat s b p = 0 := by
  have h := (div_le_one hb).mpr (by linarith : 2 * gauge p ≤ b)
  rw [lostHeat, χ_eq_one (by linarith : 2 ≤ 3 - 2 * gauge p / b), sub_self, zero_mul]

private theorem outer_cutoff_zero (hb : 0 < b) (hp : b ≤ gauge p) :
    χ (3 - 2 * gauge p / b) = 0 := by
  have h := (le_div_iff₀ hb).mpr (by linarith : 2 * b ≤ 2 * gauge p)
  exact χ_eq_zero (by linarith)

theorem lostHeat_eq_heat (s : ℝ) (hb : 0 < b) (hp : b ≤ gauge p) :
    lostHeat s b p = heat s p := by
  rw [lostHeat, outer_cutoff_zero hb hp, sub_zero, one_mul]

/-- The derivative is bounded on the transition interval and zero elsewhere. -/
theorem χ_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ u v : ℝ, |χ u - χ v| ≤ L * |u - v| := by
  have hc : Continuous (deriv χ) := contDiff_χ.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  let L := |A| + 1
  have hL : 0 < L := by unfold L; positivity
  have hderiv (x : ℝ) : ‖deriv χ x‖ ≤ L := by
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · exact (hA x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have he : χ x = 0 ∨ χ x = 1 := by
      by_cases h : x ≤ 1
      · exact Or.inl (χ_eq_zero h)
      · exact Or.inr (χ_eq_one (le_of_not_ge fun hx' => hx ⟨(not_le.mp h).le, hx'⟩))
    rw [(χ_hasDerivAt_zero he).deriv, norm_zero]
    exact hL.le
  refine ⟨L, hL, ?_⟩
  intro u v
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => contDiff_χ.differentiable (by simp) x) (fun x _ => hderiv x)
    (mem_univ v) (mem_univ u)

/-- The scalar heat bounds on the first spatial block for an arbitrary
exponent, independently of the dimension. -/
theorem heat_size_difference_general (d : ℕ) (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      (∀ p : Point d, 0 < gauge p → |heat s p| ≤ A * gauge p ^ (-s - 1)) ∧
      (∀ p q : Point d, 0 < gauge p → 2 * gauge q ≤ gauge p →
        |heat s (par p q) - heat s p| ≤ A * gauge q * gauge p ^ (-s - 2)) := by
  obtain ⟨A, hA, hK⟩ := heat_group_bounds d s
  have hheat (p : Point d) : heat s (subgroup d p) = heat s p :=
    congrFun (heat_comp_linearChart (firstBlock d) s) p
  have he (p : Point d) : groupDiff d (subgroup d p) (subgroup d 0) = subgroup d p := by
    rw [subgroup_diff, par, sub_zero]
  have hg (p : Point d) : gauge (groupDiff d (subgroup d p) (subgroup d 0)) = gauge p := by
    rw [he, gauge_subgroup]
  refine ⟨A, hA, ?_, ?_⟩
  · intro p hp
    have h := (hK (subgroup d p) (subgroup d 0) (subgroup d p)
      (by rwa [hg]) (by rw [hg, (group_homogeneous d).diag, gauge_zero]; positivity)).1
    rw [he, hheat, gauge_subgroup, Real.norm_eq_abs, show -(s + 1) = -s - 1 by ring] at h
    exact h
  · intro p q hp hq
    have hdist : gauge (groupDiff d (subgroup d p) (subgroup d (par p q))) = gauge q := by
      rw [subgroup_diff, gauge_subgroup, par, par, sub_sub_cancel]
    have h := (hK (subgroup d p) (subgroup d 0) (subgroup d (par p q))
      (by rwa [hg]) (by rw [hdist, hg]; linarith)).2.1
    rw [hdist, he, he, hheat, hheat, gauge_subgroup, Real.norm_eq_abs, abs_sub_comm,
      show -(s + 1) - 1 = -s - 2 by ring] at h
    exact h

/-- Multiplying the difference by the reference gauge removes the scale
denominator in the transition region. Beyond it both cutoffs are zero. -/
private theorem outer_cutoff_difference {L : ℝ} (hL : 0 < L)
    (hlip : ∀ u v : ℝ, |χ u - χ v| ≤ L * |u - v|) (hb : 0 < b)
    (hq : 2 * gauge q ≤ gauge p) :
    |χ (3 - 2 * gauge p / b) - χ (3 - 2 * gauge (par p q) / b)| * gauge p ≤
      4 * L * gauge q := by
  have ht := par_triangle p q 0
  rw [show par p 0 = p from sub_zero p, show par q 0 = q from sub_zero q] at ht
  have hp₀ := gauge_nonneg p
  have hq₀ := gauge_nonneg q
  by_cases hfar : 2 * b ≤ gauge p
  · have h₁ : b ≤ gauge p := by linarith
    have h₂ : b ≤ gauge (par p q) := by linarith only [ht, hq, hfar]
    rw [outer_cutoff_zero hb h₁, outer_cutoff_zero hb h₂, sub_self, abs_zero, zero_mul]
    positivity
  have hu : gauge (par p q) ≤ gauge p + gauge q := by
    simpa only [par, sub_eq_add_neg, gauge_neg] using gauge_add_le p (-q)
  have hd : |gauge (par p q) - gauge p| ≤ gauge q := by
    rw [abs_le]
    constructor <;> linarith only [ht, hu]
  calc
    _ ≤ L * |(3 - 2 * gauge p / b) - (3 - 2 * gauge (par p q) / b)| * gauge p :=
      mul_le_mul_of_nonneg_right (hlip _ _) hp₀
    _ = L * (2 * |gauge (par p q) - gauge p| / b) * gauge p := by
      rw [show (3 - 2 * gauge p / b) - (3 - 2 * gauge (par p q) / b) =
        2 * (gauge (par p q) - gauge p) / b by ring, abs_div, abs_mul, abs_of_pos hb,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ L * (2 * gauge q / b) * (2 * b) := by
      have hp := (not_le.mp hfar).le
      gcongr
    _ = _ := by field_simp; ring

private theorem outer_factor_le (b : ℝ) (p : Point d) :
    |1 - χ (3 - 2 * gauge p / b)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (χ_le_one _))]
  exact sub_le_self _ (χ_nonneg _)

/-- The same size and first-difference constants work for all positive
outer radii. The exponent need not be tied to the spatial dimension. -/
theorem lostHeat_size_difference (d : ℕ) (s : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ b : ℝ, 0 < b →
      (∀ p : Point d, 0 < gauge p → |lostHeat s b p| ≤ D * gauge p ^ (-s - 1)) ∧
      (∀ p q : Point d, 0 < gauge p → 2 * gauge q ≤ gauge p →
        |lostHeat s b (par p q) - lostHeat s b p| ≤ D * gauge q * gauge p ^ (-s - 2)) := by
  obtain ⟨A, hA, hsize, hdiff⟩ := heat_size_difference_general d s
  obtain ⟨L, hL, hlip⟩ := χ_lipschitz
  refine ⟨A + 4 * L * A, by positivity, ?_⟩
  intro b hb
  constructor
  · intro p hp
    rw [lostHeat, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (outer_factor_le b p)).trans ?_
    exact (hsize p hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  intro p q hp hq
  have hs := hsize p hp
  have hc := outer_cutoff_difference hL hlip hb hq
  have hpow : gauge p ^ (-s - 1) = gauge p * gauge p ^ (-s - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hp.ne', show -s - 2 + 1 = -s - 1 by ring]
  have hterm :
      |(χ (3 - 2 * gauge p / b) - χ (3 - 2 * gauge (par p q) / b)) * heat s p| ≤
        4 * L * A * gauge q * gauge p ^ (-s - 2) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
    rw [hpow]
    calc
      _ = (|χ (3 - 2 * gauge p / b) - χ (3 - 2 * gauge (par p q) / b)| * gauge p) *
          (A * gauge p ^ (-s - 2)) := by ring
      _ ≤ 4 * L * gauge q * (A * gauge p ^ (-s - 2)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have he : lostHeat s b (par p q) - lostHeat s b p =
      (1 - χ (3 - 2 * gauge (par p q) / b)) * (heat s (par p q) - heat s p) +
      (χ (3 - 2 * gauge p / b) - χ (3 - 2 * gauge (par p q) / b)) * heat s p := by
    unfold lostHeat
    ring
  rw [he, add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hterm)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (outer_factor_le b (par p q))).trans
    (hdiff p q hp hq)

end Parabolic
