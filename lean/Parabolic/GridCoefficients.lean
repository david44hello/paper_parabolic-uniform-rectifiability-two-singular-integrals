-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Lattice
public import Parabolic.GridSelect

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- On the top, each preimage is saturated at the given level. Off the
top, the preimage is determined by whether the target contains zero. -/
theorem StopGrid.measurable_of_adapted {X : Type} [MeasurableSpace X] {S : Set X}
    (G : StopGrid S) (hS : MeasurableSet S) (f : ℕ → X → ℝ) (hf : G.Adapted f)
    (hz : ∀ i p, p ∉ S → f i p = 0) : ∀ i, Measurable (f i) := by
  intro i U _
  have hm : MeasurableSet (S ∩ f i ⁻¹' U) := by
    refine G.measurable_saturated i inter_subset_left ?_
    intro p hp q hq
    refine ⟨G.sub i p hp.1 hq, ?_⟩
    change f i q ∈ U
    rw [hf i p hp.1 q hq]
    exact hp.2
  by_cases h0 : 0 ∈ U
  · have he : f i ⁻¹' U = (S ∩ f i ⁻¹' U) ∪ Sᶜ := by
      ext p
      by_cases hp : p ∈ S
      · simp [hp]
      · simp [hp, hz i p hp, h0]
    rw [he]
    exact hm.union hS.compl
  · have he : f i ⁻¹' U = S ∩ f i ⁻¹' U := by
      ext p
      by_cases hp : p ∈ S
      · simp [hp]
      · simp [hp, hz i p hp, h0]
    exact he.symm ▸ hm

namespace Lattice

variable {d : ℕ} {μ : Measure (Point d)} {S : Set (Point d)} {Q R c J : ℝ}
  (G : Lattice μ S Q R c J)

theorem alpha_adapted (k : ℕ) (s L : ℝ) : G.toStopGrid.Adapted (G.alpha k s L) := by
  intro i p hp q hq
  have hqS := G.sub i p hp hq
  simp only [alpha, indicator_of_mem hqS, indicator_of_mem hp, G.center_eq i p hp q hq]

theorem measurable_alpha (k : ℕ) (s L : ℝ) : ∀ i, Measurable (G.alpha k s L i) := by
  apply G.toStopGrid.measurable_of_adapted G.meas_top _ (G.alpha_adapted k s L)
  exact fun _ _ hp => indicator_of_notMem hp _

theorem measurable_beta (k : ℕ) (s h : ℝ) : ∀ i, Measurable (G.beta k s h i) := by
  refine G.toStopGrid.measurable_of_adapted G.meas_top (G.beta k s h) ?_ ?_
  · intro i p hp q hq
    have hqS := G.sub i p hp hq
    simp only [beta, indicator_of_mem hqS, indicator_of_mem hp, G.center_eq i p hp q hq]
  · exact fun _ _ hp => indicator_of_notMem hp _

variable {s A : ℝ} (hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A*r^s))
  (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ)

/-- Both the center and the cell mass in the denominator agree on a cell. -/
theorem theta_adapted : G.toStopGrid.Adapted (G.theta hu T L) := by
  intro i p hp q hq
  have hqS := G.sub i p hp hq
  simp only [theta, indicator_of_mem hqS, indicator_of_mem hp, G.center_eq i p hp q hq,
    G.same i p hp q hq]

theorem measurable_theta : ∀ i, Measurable (G.theta hu T L i) := by
  apply G.toStopGrid.measurable_of_adapted G.meas_top _ (G.theta_adapted hu T L)
  exact fun _ _ hp => indicator_of_notMem hp _

end Lattice
end Parabolic
