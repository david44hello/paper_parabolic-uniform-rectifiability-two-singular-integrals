-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Parabolic

/-- Apply Jensen to the difference from each fixed value, then integrate
over the first point. Only the restriction to B needs finite mass. -/
theorem variance_pair {d : ℕ} {μ : Measure (Point d)} {B : Set (Point d)}
    (hB : MeasurableSet B) (hp : 0 < μ B) (hfin : μ B < ∞)
    (f : Point d → ℝ) (hf : MemLp f 2 (μ.restrict B)) :
    μ B * (∫⁻ p in B, ENNReal.ofReal ((f p - (⨍ q in B, f q ∂μ))^2) ∂μ) ≤
      (∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((f p - f q)^2) ∂μ ∂μ) := by
  have : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply' hB, Set.univ_inter]
    exact hfin⟩
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) :=
    (show Even (2 : ℕ) from ⟨1,rfl⟩).convexOn_pow
  rw [← lintegral_const_mul' _ _ hfin.ne]
  refine lintegral_mono fun p => ?_
  have hd : MemLp (fun q => f p - f q) 2 (μ.restrict B) :=
    (memLp_const (f p)).sub hf
  have hj : (⨍ q in B, f p - f q ∂μ)^2 ≤ ⨍ q in B, (f p - f q)^2 ∂μ :=
    hconv.map_set_average_le (f := fun q => f p - f q) (continuousOn_pow 2)
      isClosed_univ hp.ne' hfin.ne (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hd.integrable (by norm_num)) hd.integrable_sq
  rw [average_fun_sub (integrable_const (f p)) (hf.integrable (by norm_num)),
    setAverage_const hp.ne' hfin.ne] at hj
  have h := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := B))
  rw [← smul_eq_mul, ← smul_eq_mul, measure_smul_setAverage _ hfin.ne, smul_eq_mul] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hfin.ne,
    ofReal_integral_eq_lintegral_ofReal hd.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at he
  exact he

end Parabolic
