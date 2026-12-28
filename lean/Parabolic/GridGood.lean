-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GridSelect
public import Parabolic.StoppingMass

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X] {S : Set X} {μ : Measure X}
  {β Θ : ℕ → X → ℝ} {τ z c W : ℝ} {m n : ℕ}

/-- The squared threshold pays for the mass of each marked level. -/
theorem sum_marked_mass_le (hS : MeasurableSet S) (hfin : μ S < ∞) (hz : 0 < z)
    (hΘ : ∀ i < n, Measurable (Θ i))
    (hi : ∀ i < n, IntegrableOn (fun p => (Θ i p)^2) S μ)
    (hW : (∑ i ∈ Finset.range n, ∫ p in S, (Θ i p)^2 ∂μ) ≤ W * μ.real S) :
    (∑ i ∈ Finset.range n, μ.real (S ∩ {p | z ≤ Θ i p})) ≤ W / z^2 * μ.real S := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hz), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i hi' => ?_) hW
  have hin := Finset.mem_range.mp hi'
  let Y := S ∩ {p | z ≤ Θ i p}
  have hY : MeasurableSet Y := hS.inter (measurableSet_le measurable_const (hΘ i hin))
  have hsub : Y ⊆ S := inter_subset_left
  have hf : μ Y ≠ ∞ := measure_ne_top_of_subset hsub hfin.ne
  calc
    _ = ∫ _p in Y, z^2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in Y, (Θ i p)^2 ∂μ :=
      setIntegral_mono_on (integrableOn_const hf) ((hi i hin).mono_set hsub) hY
        (fun _ hp => pow_le_pow_left₀ hz.le hp.2 2)
    _ ≤ _ := setIntegral_mono_set (hi i hin) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)

namespace StopGrid

variable (G : StopGrid S)

/-- Select a measurable proportion of every large-beta level. Two
separated selected levels on a path force an intermediate mark. -/
theorem good_mass (hS : MeasurableSet S) (hfin : μ S < ∞)
    (hβ : G.Adapted β) (hΘ : ∀ i < n, Measurable (Θ i))
    (hgood : ∀ i < n, ∀ p ∈ S, τ < β i p →
      ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell i p ∧
        c * μ.real (G.cell i p) ≤ μ.real E ∧
        ∀ q ∈ E, ∀ k < n, i + m < k → τ < β k q →
          ∃ t, i < t ∧ t < k ∧ z ≤ Θ t q) :
    c * (∑ i ∈ Finset.range n, μ.real (S ∩ {p | τ < β i p})) ≤
      ((m : ℝ) + 1) * (μ.real S + ∑ i ∈ Finset.range n, μ.real (S ∩ {p | z ≤ Θ i p})) := by
  let B := fun i => S ∩ {p | τ < β i p}
  let Y := fun i => S ∩ {p | z ≤ Θ i p}
  let Good := fun (i : ℕ) (q : X) => ∀ k < n, i + m < k → τ < β k q →
    ∃ t, i < t ∧ t < k ∧ z ≤ Θ t q
  have hsat (i) (p) (hp : p ∈ B i) : G.cell i p ⊆ B i := by
    intro q hq
    refine ⟨G.sub i p hp.1 hq, ?_⟩
    change τ < β i q
    rw [hβ i p hp.1 q hq]
    exact hp.2
  have hsel (i) (hi : i < n) :
      ∃ E : Set X, MeasurableSet E ∧ E ⊆ B i ∧ c * μ.real (B i) ≤ μ.real E ∧
        ∀ q ∈ E, Good i q :=
    G.select_good hfin i inter_subset_left (hsat i) (fun p hp => hgood i hi p hp.1 hp.2)
  choose! E hm hsub hlower hmark using hsel
  have hY (i) (hi : i < n) : MeasurableSet (Y i) :=
    hS.inter (measurableSet_le measurable_const (hΘ i hi))
  refine stopping_mass (B := B) (m := m) hS hfin hm hY
    (fun i hi => (hsub i hi).trans inter_subset_left) (fun _ _ => inter_subset_left)
    hlower ?_
  intro p hp i hi hpi k hk hpk hik
  obtain ⟨t, hit, htk, ht⟩ := hmark i hi p hpi k hk hik (hsub k hk hpk).2
  exact ⟨t, hit, htk, hp, ht⟩

/-- A square-sum bound for the marks gives an explicit stopping mass
bound independent of the depth n. -/
theorem good_mass_of_sq (hS : MeasurableSet S) (hfin : μ S < ∞)
    (hβ : G.Adapted β) (hΘ : ∀ i < n, Measurable (Θ i)) (hz : 0 < z)
    (hgood : ∀ i < n, ∀ p ∈ S, τ < β i p →
      ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell i p ∧
        c * μ.real (G.cell i p) ≤ μ.real E ∧
        ∀ q ∈ E, ∀ k < n, i + m < k → τ < β k q →
          ∃ t, i < t ∧ t < k ∧ z ≤ Θ t q)
    (hi : ∀ i < n, IntegrableOn (fun p => (Θ i p)^2) S μ)
    (hW : (∑ i ∈ Finset.range n, ∫ p in S, (Θ i p)^2 ∂μ) ≤ W * μ.real S) :
    c * (∑ i ∈ Finset.range n, μ.real (S ∩ {p | τ < β i p})) ≤
      ((m : ℝ) + 1) * (1 + W / z^2) * μ.real S := by
  have hmark := sum_marked_mass_le hS hfin hz hΘ hi hW
  refine (G.good_mass hS hfin hβ hΘ hgood).trans ?_
  rw [mul_assoc ((m : ℝ) + 1), add_mul (1 : ℝ), one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmark) (by positivity)

end StopGrid
end Parabolic
