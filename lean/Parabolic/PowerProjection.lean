-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Projection
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C M θ r : ℝ} {p : Point d}


/-- A Lebesgue-null set of times has a null preimage in the whole measure.
The restriction to this preimage, if nonzero, would have a support point
where the local time marginal is already absolutely continuous. -/
theorem Power.time_null (h : Power μ s M θ) (hθ : 0 < θ) (hd : Below par μ 0)
    {U : Set ℝ} (hU : volume U = 0) : μ (Prod.snd ⁻¹' U) = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hd
  obtain ⟨t, ht, ht'⟩ := exists_between hxy
  have hD : Below par μ t := ⟨x, hx, y, hy, ht'⟩
  by_contra hne
  have hres : μ.restrict (Prod.snd ⁻¹' U) ≠ 0 := fun he => hne (Measure.restrict_eq_zero.mp he)
  obtain ⟨q, hq⟩ := Measure.nonempty_support hres
  have hq' : q ∈ μ.support := Measure.support_mono Measure.restrict_le_self hq
  have ho : IsOpen (ball par q t) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hmem : q ∈ ball par q t := by
    change gauge (q - q) < t
    simpa [gauge] using ht
  have hpos := (Measure.mem_support_iff_forall _).mp hq _ (ho.mem_nhds hmem)
  have hzero := h.time_marginal hθ hq' ht hD hU
  have hle : (μ.restrict (ball par q t)) (Prod.snd ⁻¹' U) ≤ 0 :=
    (Measure.le_map_apply measurable_snd.aemeasurable U).trans_eq hzero
  rw [Measure.restrict_apply' ho.measurableSet] at hle
  rw [Measure.restrict_apply ho.measurableSet, inter_comm] at hpos
  exact hpos.not_ge hle

/-- Absolute continuity of the full time marginal, also for unbounded support. -/
theorem Power.time_marginal_global (h : Power μ s M θ) (hθ : 0 < θ)
    (hd : Below par μ 0) : μ.map Prod.snd ≪ (volume : Measure ℝ) := by
  intro U hU
  refine measure_mono_null (subset_toMeasurable volume U) ?_
  rw [Measure.map_apply measurable_snd (measurableSet_toMeasurable volume U)]
  exact h.time_null hθ hd (by rwa [measure_toMeasurable])

theorem Power.time_marginal_of_adr (h : Power μ s M θ) (hμ : ADR par s C μ)
    (hθ : 0 < θ) : μ.map Prod.snd ≪ (volume : Measure ℝ) :=
  h.time_marginal_global hθ hμ.diameter

end Parabolic
