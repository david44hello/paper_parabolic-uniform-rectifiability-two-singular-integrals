-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

@[expose] public section
open MeasureTheory Filter
open scoped SchwartzMap ContDiff Topology BoundedContinuousFunction
noncomputable section
namespace Parabolic

variable {k : ℕ}

/-- One fixed compactly supported Schwartz function of integral one. -/
private theorem schwartz_correction_bump (k : ℕ) :
    ∃ b : 𝓢(Point k, ℂ), HasCompactSupport b ∧ (∫ p, b p) = 1 := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let χ : ContDiffBump (0 : Point k) := ⟨1,2,one_pos,one_lt_two⟩
  let b := fun p => (χ.normed volume p : ℂ)
  have hc : HasCompactSupport b :=
    (χ.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofReal)
      Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp χ.contDiff_normed
  refine ⟨hc.toSchwartzMap hd,hc,?_⟩
  change (∫ p, (χ.normed volume p : ℂ)) = 1
  rw [integral_complex_ofReal, χ.integral_normed, Complex.ofReal_one]

/-- Correct the means of compactly supported approximants by a continuous
projection onto the kernel of integration in the Schwartz topology. -/
theorem schwartz_mean_approx {k : ℕ} (ψ : 𝓢(Point k, ℂ)) (hz : (∫ p, ψ p) = 0) :
    ∃ u : ℕ → 𝓢(Point k, ℂ), (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, (∫ p, u i p) = 0) ∧ Tendsto u atTop (𝓝 ψ) := by
  have : (volume : Measure (Point k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨b,hb,hb₁⟩ := schwartz_correction_bump k
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (SchwartzMap.dense_hasCompactSupport ψ)
  let I : 𝓢(Point k, ℂ) →L[ℂ] ℂ := SchwartzMap.integralCLM ℂ volume
  have hI : I b = 1 := hb₁
  have hψ : I ψ = 0 := hz
  let P := fun f : 𝓢(Point k, ℂ) => f - I f • b
  have hP : Continuous P := continuous_id.sub (I.continuous.smul continuous_const)
  refine ⟨P ∘ v,?_,?_,?_⟩
  · intro i
    have hi : HasCompactSupport (v i) := hv i
    have hbi : HasCompactSupport (fun p => I (v i) • b p) :=
      hb.comp_left (g := fun z : ℂ => I (v i) • z) (smul_zero _)
    exact hi.sub hbi
  · intro i
    change I (v i - I (v i) • b) = 0
    rw [map_sub, map_smul, hI, smul_eq_mul, mul_one, sub_self]
  · have he : P ψ = ψ := by simp [P,hψ]
    simpa only [he] using (hP.tendsto ψ).comp ht

/-- Evaluation at each point preserves convergence in the Schwartz topology. -/
theorem schwartz_tendsto_apply {u : ℕ → 𝓢(Point k, ℂ)} {ψ : 𝓢(Point k, ℂ)}
    (ht : Tendsto u atTop (𝓝 ψ)) (p : Point k) :
    Tendsto (fun i => u i p) atTop (𝓝 (ψ p)) := by
  have he : Continuous (fun f : Point k →ᵇ ℂ => f p) := continuous_eval_const p
  have hc := he.comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Point k) ℂ).continuous
  exact (hc.tendsto ψ).comp ht

/-- The same sequence converges in the Schwartz topology and at every point. -/
theorem schwartz_mean_approx_pointwise (ψ : 𝓢(Point k, ℂ)) (hz : (∫ p, ψ p) = 0) :
    ∃ u : ℕ → 𝓢(Point k, ℂ), (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, (∫ p, u i p) = 0) ∧ Tendsto u atTop (𝓝 ψ) ∧
      ∀ p, Tendsto (fun i => u i p) atTop (𝓝 (ψ p)) := by
  obtain ⟨u,hu,hz',ht⟩ := schwartz_mean_approx ψ hz
  exact ⟨u,hu,hz',ht,schwartz_tendsto_apply ht⟩

end Parabolic
