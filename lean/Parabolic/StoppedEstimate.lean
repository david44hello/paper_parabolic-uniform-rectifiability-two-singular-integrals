-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TreeBounds
public import Parabolic.GridSelect

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X] {S : Set X} {μ : Measure X} {G : StopGrid S}
  {β α Θ : ℕ → X → ℝ} {A P W a b τ M ρ : ℝ}

namespace StopGrid

theorem Adapted.integrable_sq (hf : G.Adapted β) (hfin : μ S < ∞) (i : ℕ) :
    IntegrableOn (fun p => (β i p)^2) S μ :=
  (G.integral_saturated hfin i (Subset.rfl) (fun p hp => G.sub i p hp)
    (fun p => (β i p)^2) (fun p hp q hq => congrArg (· ^ 2) (hf i p hp q hq))).1

theorem large_set_bound {U : Set X} (hU : MeasurableSet U)
    (hfin : μ U < ∞) {g : X → ℝ} (hm : Measurable g)
    (hi : IntegrableOn (fun p => (g p)^2) U μ) (ha : 0 < a) :
    a^2 * μ.real (U ∩ {p | a ≤ g p}) ≤ ∫ p in U, (g p)^2 ∂μ := by
  let E := U ∩ {p | a ≤ g p}
  have hE : MeasurableSet E := hU.inter (measurableSet_le measurable_const hm)
  have hes : E ⊆ U := inter_subset_left
  have he : μ E < ∞ := (measure_mono hes).trans_lt hfin
  calc
    _ = ∫ _ in E, a^2 ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ p in E, (g p)^2 ∂μ := setIntegral_mono_on (integrableOn_const he.ne)
      (hi.mono_set hes) hE (fun p hp => pow_le_pow_left₀ ha.le hp.2 2)
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hes h)

/-- The stopped region has no contribution from large beta. This
estimate is uniform in the truncation level n. -/
theorem stopped_estimate (hfin : μ S < ∞)
    (hm : ∀ i, Measurable (β i)) (hm' : ∀ i, Measurable (α i))
    (hβ : ∀ i, ∀ p ∈ S, 0 ≤ β i p ∧ β i p ≤ A)
    (hβ' : G.Adapted β) (hα' : G.Adapted α) (hΘ' : G.Adapted Θ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M^2)⁻¹ * (1-ρ^2)⁻¹ ≤ 1/4)
    (hP : 0 < P) (habs : τ^2/a^2*P ≤ 1/4)
    (hd : Detects S β α Θ ρ M a b τ)
    (hp : G.PlanePacking μ β α P) (hw : G.TestPacking μ Θ W)
    {x : X} (hx : x ∈ S) (i n : ℕ) :
    (∑ t ∈ Finset.range n, μ.real (G.before β τ x i t ∩ {p | a ≤ α (i+t) p})) ≤
      P * (1 + 2 * (M^2/(1-ρ^2) + W/b^2 + 1/4)) / a^2 * μ.real (G.cell i x) := by
  let D := G.before β τ x i
  have ht := G.before_tree hβ' hm τ hx i n
  have h := tree_bound hfin hm hβ (hβ'.integrable_sq hfin)
    (hα'.integrable_sq hfin) (hΘ'.integrable_sq hfin) hρ hρ' hM hb ha hτ hsmall habs hd hp hw hx ht
  have hzero (t : ℕ) : G.before β τ x i t ∩ {p | τ < β (i+t) p} = ∅ :=
    eq_empty_of_forall_notMem fun p h => (h.1.2 t le_rfl).not_gt h.2
  simp only [hzero,measureReal_empty,Finset.sum_const_zero,mul_zero,add_zero] at h
  have hl (t : ℕ) (ht' : t ∈ Finset.range n) :
      a^2 * μ.real (D t ∩ {p | a ≤ α (i+t) p}) ≤ ∫ p in D t, (α (i+t) p)^2 ∂μ := by
    have hs : D t ⊆ S := (ht.1 t (Finset.mem_range.mp ht')).2.1.trans (G.sub i x hx)
    exact large_set_bound (ht.1 t (Finset.mem_range.mp ht')).1
      ((measure_mono hs).trans_lt hfin) (hm' _) ((hα'.integrable_sq hfin _).mono_set hs) ha
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ha),mul_comm,Finset.mul_sum]
  refine (Finset.sum_le_sum hl).trans ((hp x hx i n D ht).trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hP.le).trans_eq ?_
  ring

end StopGrid

end Parabolic
