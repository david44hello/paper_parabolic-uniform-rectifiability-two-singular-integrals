-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatMoment
public import Parabolic.SchwartzApprox

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap
variable {k : ℕ} {ψ : 𝓢(Point k, ℂ)} {u : ℕ → 𝓢(Point k, ℂ)}
  {v : Point k → ℝ} {A B : ℝ}

theorem difference_integrable_and_tendsto
    (hi : Integrable (fun w : Point k => ‖w‖^2 * |nearHeat w|) volume)
    (hj : Integrable (farHeat (k := k)) volume) (hu : Tendsto u atTop (𝓝 ψ))
    (hA : 0 < A) (h₂ : ∀ i, ∀ p h : Point k, ‖h‖ ≤ 1 →
      (1+gauge p)^(k+4) * ‖u i (p+h) - 2*u i p + u i (p-h)‖ ≤ A * ‖h‖^2)
    (h₀ : ∀ i, ∀ p, ‖u i p‖ ≤ B) (p : Point k) :
    (∀ i, Integrable (heatDifference (u i) p) volume) ∧
      Tendsto (fun i => heatOperator (u i) p) atTop (𝓝 (heatOperator ψ p)) := by
  let F (i : ℕ) := heatDifference (u i) p
  let b := fun w : Point k => A * heightWeight k p * (‖w‖^2 * |nearHeat w|) + 2*B*|farHeat w|
  have hb : Integrable b volume :=
    (hi.const_mul (A * heightWeight k p)).add (hj.abs.const_mul (2*B))
  have hbound (i) : ∀ᵐ w ∂volume, ‖F i w‖ ≤ b w := by
    refine Eventually.of_forall fun w => ?_
    unfold F
    rw [heatDifference_split]
    exact (norm_add_le _ _).trans (add_le_add (nearDifference_bound hA (h₂ i) p w)
      (farDifference_domination (h₀ i) p w))
  have hm (i) : AEStronglyMeasurable (F i) volume := by
    have he : F i = fun w => nearDifference (u i) p w + farDifference (u i) p w :=
      funext (heatDifference_split (u i) p)
    rw [he]
    exact ((nearDifference_measurable (u i).continuous p).add
      (farDifference_measurable (u i).continuous p)).aestronglyMeasurable
  refine ⟨fun i => hb.mono' (hm i) (hbound i),?_⟩
  apply tendsto_integral_of_dominated_convergence (F := F) (f := heatDifference ψ p)
    b hm hb hbound
  refine Eventually.of_forall fun w => ?_
  exact (((((schwartz_tendsto_apply hu p).const_mul (2:ℂ)).sub
    (schwartz_tendsto_apply hu (p+w))).sub (schwartz_tendsto_apply hu (p-w))).div_const
      (2:ℂ)).mul_const _

/-- Weighted dominated convergence in the pairing with the original height. -/
theorem tendsto_height_test (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hbound : ∀ i p, ‖heatOperator (u i) p‖ ≤ B * heightWeight k p)
    (hlim : ∀ p, Tendsto (fun i => heatOperator (u i) p) atTop (𝓝 (heatOperator ψ p))) :
    (∀ i, Integrable (fun p => (v p : ℂ) * heatOperator (u i) p) volume) ∧
    Integrable (fun p => (v p : ℂ) * heatOperator ψ p) volume ∧
    Tendsto (fun i => ∫ p, (v p : ℂ) * heatOperator (u i) p) atTop
      (𝓝 (∫ p, (v p : ℂ) * heatOperator ψ p)) := by
  let b := fun p => B * (|v p| * heightWeight k p)
  have hb : Integrable b volume := hv.const_mul _
  have hf (g : 𝓢(Point k, ℂ)) :
      AEStronglyMeasurable (fun p => (v p : ℂ) * heatOperator g p) volume :=
    ((Complex.continuous_ofReal.measurable.comp hm).mul
      (heatOperator_measurable g.continuous)).aestronglyMeasurable
  have hu' (i) (p) : ‖(v p : ℂ) * heatOperator (u i) p‖ ≤ b p := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold b
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hbound i p) (abs_nonneg _)
  have ht (p) := (hlim p).const_mul (v p : ℂ)
  exact ⟨fun i => hb.mono' (hf _) (Eventually.of_forall (hu' i)),
    hb.mono' (hf ψ) (Eventually.of_forall fun p =>
      le_of_tendsto (ht p).norm (Eventually.of_forall fun i => hu' i p)),
    tendsto_integral_of_dominated_convergence b (fun i => hf (u i)) hb
      (fun i => Eventually.of_forall (hu' i)) (Eventually.of_forall ht)⟩

end Parabolic
