-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProjectionScale
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {α c r : ℝ}

/-- Lower bounds for the number of separated times in closed support balls. -/
def TimeCount (μ : Measure (Point d)) (α c : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
    ∀ h : ℝ, 0 < h → h < 1 →
      ∃ S : Finset (Point d),
        (↑S : Set (Point d)) ⊆ μ.support ∩ closedBall par p r ∧
        c * h ^ (-α) ≤ (S.card : ℝ) ∧
        (↑S : Set (Point d)).Pairwise (fun x y => h * r ^ 2 ≤ |x.2 - y.2|)

/-- A single separation parameter forcing two distinct points suffices
for time spread, using the closed ball of half the given radius. -/
theorem TimeCount.spread (h : TimeCount μ α c) (hα : 0 < α) (hc : 0 < c) :
    Spread μ ((min c 1 / 2) ^ α⁻¹ / 4) := by
  let a := min c 1 / 2
  have hm : 0 < min c 1 := lt_min hc zero_lt_one
  have ha : 0 < a := half_pos hm
  have ha' : a < min c 1 := half_lt_self hm
  let τ := a ^ α⁻¹
  have hτ : 0 < τ := Real.rpow_pos_of_pos ha _
  have hτ' : τ < 1 :=
    Real.rpow_lt_one ha.le (ha'.trans_le (min_le_right _ _)) (inv_pos.mpr hα)
  have hlarge : 1 < c * τ ^ (-α) := by
    have he : τ ^ α = a := Real.rpow_inv_rpow ha.le hα.ne'
    rw [Real.rpow_neg hτ.le, he, ← div_eq_mul_inv, lt_div_iff₀ ha, one_mul]
    exact ha'.trans_le (min_le_left _ _)
  intro p hp r hr hd
  obtain ⟨S, hsub, hcard, hsep⟩ :=
    h p hp (r / 2) (half_pos hr) (hd.mono (half_lt_self hr).le) τ hτ hτ'
  have htwo : 1 < S.card := by
    exact_mod_cast hlarge.trans_le hcard
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp htwo
  have hmem (z : Point d) (hz : z ∈ S) : z ∈ μ.support ∩ ball par p r := by
    obtain ⟨hs, hb⟩ := hsub hz
    exact ⟨hs, (show gauge (par p z) ≤ r / 2 from hb).trans_lt (half_lt_self hr)⟩
  refine ⟨u, hmem u hu, v, hmem v hv, ?_⟩
  calc
    τ / 4 * r ^ 2 = τ * (r / 2) ^ 2 := by ring
    _ ≤ |u.2 - v.2| := hsep hu hv hne

/-- The spread constant depends only on the exponent and counting constant,
uniformly over all dimensions and measures. -/
theorem spread_of_time_count (hα : 0 < α) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ {d : ℕ} (μ : Measure (Point d)),
      TimeCount μ α c → Spread μ b := by
  refine ⟨(min c 1 / 2) ^ α⁻¹ / 4, by positivity, ?_⟩
  intro d μ h
  exact h.spread hα hc

/-- Parabolic normalization preserves the counting constant and exponent
at every admissible radius and separation parameter. -/
theorem TimeCount.normalize (h : TimeCount μ α c) (s : ℝ) (p : Point d) (hr : 0 < r) :
    TimeCount (normalizeMeasure par s μ p r) α c := by
  classical
  intro y hy t ht hd τ hτ hτ'
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [par_homogeneous.below_normalizeMeasure_iff hr] at hd
  obtain ⟨S, hsub, hcard, hsep⟩ := h x hx _ (mul_pos hr ht) hd τ hτ hτ'
  have hinj : Function.Injective (normalizeMap par p r) :=
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).injective
  refine ⟨S.image (normalizeMap par p r), ?_, ?_, ?_⟩
  · rw [Finset.coe_image,
      par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr,
      ← image_inter_preimage, par_homogeneous.preimage_closedBall_normalizeMap hr]
    exact Set.image_mono hsub
  · rw [Finset.card_image_of_injective _ hinj]
    exact hcard
  · rw [Finset.coe_image]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv := hsep hu hv (fun he => hne (congrArg (normalizeMap par p r) he))
    rw [abs_time_sub_normalizeMap]
    calc
      τ * t ^ 2 = (r⁻¹) ^ 2 * (τ * (r * t) ^ 2) := by
        rw [mul_pow, mul_left_comm ((r⁻¹) ^ 2) τ, inv_pow,
          inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]
      _ ≤ (r⁻¹) ^ 2 * |u.2 - v.2| :=
        mul_le_mul_of_nonneg_left huv (sq_nonneg _)

end Parabolic
