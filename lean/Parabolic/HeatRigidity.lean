-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatComplex
public import Parabolic.HeatDecay
public import Parabolic.HeatDominated
public import Parabolic.HeatRadial
public import Parabolic.FarDifference
public import Parabolic.SchwartzUniform
public import Parabolic.SchwartzRigidity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap
variable {k : ℕ} {ψ : 𝓢(Point k, ℂ)} {u : ℕ → 𝓢(Point k, ℂ)}
  {v : Point k → ℝ} {s C γ : ℝ}

/-- The heat operator has a uniform weighted bound on each convergent
sequence of Schwartz functions of integral zero. The exponent k+4 is
two more than the homogeneous dimension. -/
theorem heatOperator_convergence (hu : Tendsto u atTop (𝓝 ψ)) (hz : ∀ i, (∫ q, u i q) = 0) :
    (∀ i p, Integrable (heatDifference (u i) p) volume) ∧
    (∀ p, Tendsto (fun i => heatOperator (u i) p) atTop (𝓝 (heatOperator ψ p))) ∧
    ∃ B : ℝ, ∀ i p, ‖heatOperator (u i) p‖ ≤ B * heightWeight k p := by
  obtain ⟨B,hB,hsize,_⟩ := heat_size_difference k
  have hi := nearHeat_integrable (k := k) ⟨B,hB,hsize⟩
  have hj := farHeat_integrable (k := k) ⟨B,hB,hsize⟩
  obtain ⟨A,hA,hval⟩ := schwartz_decay_uniform hu (k+4)
  obtain ⟨E,_,htail⟩ := schwartz_decay_uniform hu (2*(k+4))
  obtain ⟨F,hF,hsec⟩ := schwartz_second_uniform hu (k+4)
  obtain ⟨D,hD,hd⟩ := farHeat_decay k
  have hnorm (i) (p) : ‖u i p‖ ≤ A :=
    (hval i p).trans (mul_le_of_le_one_right hA.le (heightWeight_le_one p))
  have hconv := difference_integrable_and_tendsto hi hj hu hF hsec hnorm
  refine ⟨fun i p => (hconv p).1 i,fun p => (hconv p).2,?_⟩
  let W := E * (∫ x, heightWeight k x)
  refine ⟨F * nearHeatMass k + (A * |∫ w : Point k, farHeat w| + D * W),?_⟩
  intro i p
  obtain ⟨hin,hn⟩ := nearDifference_estimate hi hF (u i).continuous (hsec i) p
  have hf := farDifference_bound (hz i) hj hD hd hA (hval i) p
  have hm : smoothMoment (u i) ≤ W := smoothMoment_bound (u i) (htail i)
  have he : heatDifference (u i) p = fun w => nearDifference (u i) p w + farDifference (u i) p w :=
    funext (heatDifference_split (u i) p)
  rw [heatOperator,he, integral_add hin (farDifference_integrable (u i) hj p),add_mul]
  refine (norm_add_le _ _).trans (add_le_add hn (hf.trans ?_))
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hD.le))
    (heightWeight_pos _ _).le

theorem extend_compact_heat (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume) (he : compactHeatEquation v) :
    SchwartzHeatEquation v := by
  intro ψ hψ
  obtain ⟨u,hu,hz,ht⟩ := schwartz_mean_approx ψ hψ
  obtain ⟨hi,hconv,B,hB⟩ := heatOperator_convergence ht hz
  obtain ⟨hf,hg,hlim⟩ := tendsto_height_test hm hv hB hconv
  refine ⟨hg,tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq ?_)⟩
  exact Eventually.of_forall fun i => compact_complex he (u i) (hu i) (hz i) (hi i) (hf i)

/-- Lemma 5.2. A measurable real height with the stated squared L²
growth, solving the equation for smooth compactly supported real
mean-zero tests, agrees almost everywhere with a spatial affine function. -/
theorem heat_affine_rigidity (hs : s = (k:ℝ)+2) (hc : 0 < C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂volume) ≤
      ENNReal.ofReal (C*R^(s+2+2*γ))) (he : compactHeatEquation v) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), v =ᵐ[volume] fun p => L p.1 + a := by
  have hv := weighted_height hs hc hγ hγ' hm hg
  exact affine_of_schwartz_weighted hm hv (extend_compact_heat hm hv he)

end Parabolic
