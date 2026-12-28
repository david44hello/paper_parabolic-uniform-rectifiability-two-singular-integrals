-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- The power estimate implies a lower bound for the length of every closed
support-ball projection with the same constant for every measure in the class. -/
theorem projection_of_power {μ : Measure (Point d)} {s C M θ : ℝ}
    (hμ : ADR par s C μ) (hM : 0 < M) (hθ : 0 < θ) (hp : Power μ s M θ) :
    Projection μ ((C * M)⁻¹ ^ θ⁻¹) := by
  intro p hmem r hr hD
  let U := Prod.snd '' (μ.support ∩ closedBall par p r)
  have hcover : μ (ball par p r) ≤ μ (ball par p r ∩ Prod.snd ⁻¹' toMeasurable volume U) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
    intro h
    have hq' : gauge (par p q) < r := h
    exact ⟨h, subset_toMeasurable volume U ⟨q, ⟨hq, hq'.le⟩, rfl⟩⟩
  have h := ((hμ.bounds p hmem r hr hD).1.trans hcover).trans
    (hp p hmem r hr hD _ (measurableSet_toMeasurable volume U))
  rw [measure_toMeasurable] at h
  have hC := hμ.positive
  have hpos : 0 < M * r ^ s := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hc : 0 ≤ (C * M)⁻¹ := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hc (by positivity),
    ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hr2).ne')
      (.inl ENNReal.ofReal_ne_top), ENNReal.rpow_inv_le_iff hθ]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hpos.le, show M * r ^ s * (C * M)⁻¹ = r ^ s / C by field_simp]
  exact h

theorem projection_constant_pos {C M θ : ℝ} (hC : 0 < C) (hM : 0 < M) :
    0 < (C * M)⁻¹ ^ θ⁻¹ := by positivity


/-- Each open support ball below the diameter has an absolutely continuous
time marginal whenever the power estimate has a positive exponent. -/
theorem Power.time_marginal {μ : Measure (Point d)} {s M θ : ℝ} (h : Power μ s M θ)
    (hθ : 0 < θ) {p : Point d} (hp : p ∈ μ.support) {r : ℝ} (hr : 0 < r)
    (hd : Below par μ r) :
    (μ.restrict (ball par p r)).map Prod.snd ≪ (volume : Measure ℝ) := by
  intro U hU
  refine measure_mono_null (subset_toMeasurable volume U) ?_
  have hm := measurableSet_toMeasurable volume U
  rw [Measure.map_apply measurable_snd hm, Measure.restrict_apply (measurable_snd hm),
    inter_comm]
  have hb := h p hp r hr hd _ hm
  rw [measure_toMeasurable, hU, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hθ, mul_zero] at hb
  exact le_antisymm hb zero_le

/-- The power bound also gives the small-set
estimate in units of the mass of the ball. -/
theorem Power.small_set {μ : Measure (Point d)} {s M θ C : ℝ} (h : Power μ s M θ)
    (hμ : ADR par s C μ) (hθ : 0 < θ) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (δ * r^2) →
      μ (ball par p r ∩ Prod.snd ⁻¹' U) ≤ ENNReal.ofReal η * μ (ball par p r) := by
  have hC := hμ.positive
  let δ := (η / (C * M)) ^ θ⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro p hp r hr hd U hm hu
  have hq : volume U / ENNReal.ofReal (r^2) ≤ ENNReal.ofReal δ := by
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by positivity : 0 < r^2)).ne'
      ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hδ.le]
    exact hu
  have he : δ ^ θ = η / (C*M) := Real.rpow_inv_rpow (by positivity) hθ.ne'
  refine (h p hp r hr hd U hm).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hq hθ.le) zero_le) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hδ.le hθ.le, he,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ M * r ^ s),
      show M * r^s * (η / (C*M)) = η * (r^s / C) by field_simp, ENNReal.ofReal_mul hη.le]
  exact mul_le_mul_of_nonneg_left (hμ.bounds p hp r hr hd).1 zero_le

end Parabolic
