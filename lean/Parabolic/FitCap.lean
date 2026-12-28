-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

theorem Inputs.PlaneFit.mono {d k : ℕ} {δ : Diff d} {μ : Measure (Point d)}
    {x : Point d} {s r e e' : ℝ} (h : Inputs.PlaneFit δ μ k s x r e)
    (hr : 0 < r) (he : e ≤ e') : Inputs.PlaneFit δ μ k s x r e' := by
  obtain ⟨a, L, c, hc, hfit⟩ := h
  refine ⟨a, L, c, hc, ?_⟩
  intro f D hD hf hsupp hlip
  exact (hfit f D hD hf hsupp hlip).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hr.le _)) hD)

variable {n k : ℕ} {μ : Measure (Point (n+n))} {x : Point (n+n)} {s A r e D : ℝ}

/-- A vertical displacement reaches the boundary of the open fitting ball. -/
theorem planeFit_boundary (x : Point (n+n)) (hr : 0 < r) :
    gauge (groupDiff n x (x.1, x.2 + 2500 * r ^ 2)) = 100 * r := by
  have hg (z : Point (n+n)) : 0 ≤ gauge z := Real.sqrt_nonneg _
  apply (pow_left_inj₀ (hg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [gauge_fourth]
  simp only [groupDiff, rotate_orthogonal, sub_self, norm_zero]
  ring

/-- Compare first with the center, then with the vertical boundary point. -/
theorem planeFit_test_size (hr : 0 < r) (hD : 0 ≤ D) {f : Point (n+n) → ℝ}
    (hsupp : tsupport f ⊆ ball (groupDiff n) x (100 * r))
    (hlip : ∀ p q, |f p - f q| ≤ D * gauge (groupDiff n p q))
    {p : Point (n+n)} (hp : p ∈ ball (groupDiff n) x (100 * r)) :
    |f p| ≤ 200 * r * D := by
  let z : Point (n+n) := (x.1, x.2 + 2500 * r ^ 2)
  have hz : gauge (groupDiff n x z) = 100 * r := planeFit_boundary x hr
  have hfz : f z = 0 := by
    by_contra hne
    have hzt : gauge (groupDiff n x z) < 100 * r := hsupp (subset_tsupport _ hne)
    exact hzt.ne hz
  have hfx := hlip x z
  rw [hfz, sub_zero, hz] at hfx
  have hp' : gauge (groupDiff n x p) < 100 * r := hp
  calc
    _ = |(f p - f x) + f x| := by rw [sub_add_cancel]
    _ ≤ |f p - f x| + |f x| := abs_add_le _ _
    _ ≤ D * (100 * r) + D * (100 * r) := by
      rw [abs_sub_comm]
      exact add_le_add ((hlip x p).trans (mul_le_mul_of_nonneg_left hp'.le hD)) hfx
    _ = _ := by ring

/-- With density zero, the model term drops out of the comparison. -/
theorem planeFit_zero_density (hA : 0 < A)
    (hgrowth : ∀ t : ℝ, 0 < t → μ (ball (groupDiff n) x t) ≤ ENNReal.ofReal (A * t ^ s))
    (hr : 0 < r) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
    Inputs.PlaneFit (groupDiff n) μ k s x r (200 * A * 100 ^ s) := by
  refine ⟨x.1, L, 0, le_rfl, ?_⟩
  intro f D hD _hf hsupp hlip
  have hg := hgrowth (100 * r) (by positivity)
  have hzero : ∀ p ∉ ball (groupDiff n) x (100 * r), f p = 0 :=
    fun _ hp => Function.notMem_support.mp fun h => hp (hsupp (subset_tsupport _ h))
  rw [zero_mul, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← Real.norm_eq_abs]
  calc
    _ ≤ 200 * r * D * μ.real (ball (groupDiff n) x (100 * r)) :=
      norm_setIntegral_le_of_norm_le_const (hg.trans_lt ENNReal.ofReal_lt_top)
        (fun _ hp => by rw [Real.norm_eq_abs]; exact planeFit_test_size hr hD hsupp hlip hp)
    _ ≤ 200 * r * D * (A * (100 * r) ^ s) :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hg)
        (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 100) hr.le, Real.rpow_add hr,
        Real.rpow_one]
      ring

/-- Reuse the given linear isometry even when switching to density zero.
No separate dimension restriction is needed. -/
theorem Inputs.PlaneFit.cap (hfit : Inputs.PlaneFit (groupDiff n) μ k s x r e)
    (hA : 0 < A)
    (hgrowth : ∀ t : ℝ, 0 < t → μ (ball (groupDiff n) x t) ≤ ENNReal.ofReal (A * t ^ s))
    (hr : 0 < r) (he : 0 ≤ e) :
    Inputs.PlaneFit (groupDiff n) μ k s x r (max 1 (200 * A * 100 ^ s) * min e 1) := by
  rcases le_total e 1 with h | h
  · rw [min_eq_left h]
    exact hfit.mono hr (le_mul_of_one_le_left he (le_max_left _ _))
  · obtain ⟨_, L, _⟩ := hfit
    rw [min_eq_right h, mul_one]
    exact (planeFit_zero_density hA hgrowth hr L).mono hr (le_max_right _ _)

/-- A single cap for all centers and positive radii with the stated upper growth. -/
theorem exists_planeFit_cap (s : ℝ) (hA : 0 < A) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {n k : ℕ} {μ : Measure (Point (n+n))} {x : Point (n+n)},
      (∀ t : ℝ, 0 < t → μ (ball (groupDiff n) x t) ≤ ENNReal.ofReal (A * t ^ s)) →
      ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 ≤ e →
      Inputs.PlaneFit (groupDiff n) μ k s x r e →
      Inputs.PlaneFit (groupDiff n) μ k s x r (T * min e 1) := by
  refine ⟨max 1 (200 * A * 100 ^ s), le_max_left _ _, ?_⟩
  intro n k μ x hgrowth r hr e he hfit
  exact hfit.cap hA hgrowth hr he

/-- For ADR measures the cap is uniform over all support centers, including
fitting radii whose hundredfold dilates exceed the support diameter. -/
theorem exists_planeFit_cap_of_adr (n : ℕ) {C : ℝ} (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 ≤ e → ∀ k : ℕ,
      Inputs.PlaneFit (groupDiff n) μ k s x r e →
      Inputs.PlaneFit (groupDiff n) μ k s x r (T * min e 1) := by
  obtain ⟨A, hA, hu⟩ := (group_homogeneous n).upper_growth hs hC
  obtain ⟨T, hT, hcap⟩ := exists_planeFit_cap s hA
  refine ⟨T, hT, ?_⟩
  intro μ hμ x hx r hr e he k hfit
  exact hcap (hu μ hμ x hx) r hr e he hfit

end Parabolic
