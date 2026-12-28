-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BulkLimit
public import Parabolic.CanonicalHeat

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s R δ : ℝ} {μ : Measure (Point d)} {K v g : Point d → ℝ}

theorem sharp_ball_row (μ : Measure (Point d)) (K : Point d → ℝ)
    (x : Point d) (R : ℝ) (n : ℕ) (p : Point d) :
    integralOn par μ K ((ball par x R).indicator (fun _ => (1:ℝ)))
      (Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+2)) p =
      ∫ q in ball par x R, K (par p q) * sharpWindow n (par p q) ∂μ := by
  unfold integralOn
  rw [← integral_indicator (measurableSet_annulus measurableSet_Ioo p),
    ← integral_indicator (measurable_ball _ _)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [smul_eq_mul,indicator,mem_ofPred_eq,sharpWindow]
  split_ifs <;> simp

/-- The sharp window costs a finite pointwise bound at every fixed n. -/
theorem sharp_heat_bounded (d : ℕ) (hs : 0 < s) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : Point d, |heat s z * sharpWindow n z| ≤ A := by
  obtain ⟨B,hB,hsize⟩ := heat_par_size d s
  let r := 1/((n:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨B*r^(-s-1),by positivity,?_⟩
  intro z
  by_cases hz : gauge z ∈ Ioo r ((n:ℝ)+2)
  · have he : sharpWindow n z = 1 := indicator_of_mem hz _
    rw [he,mul_one]
    exact (hsize z (hr.trans hz.1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hz.1.le (by linarith)) hB.le)
  · have he : sharpWindow n z = 0 := indicator_of_notMem hz _
    rw [he,mul_zero,abs_zero]
    positivity

theorem sharp_heat_integrable (hμ : μ.Regular) (hs : 0 < s) (x : Point d) (R : ℝ)
    (hg : Continuous g) (hv : Continuous v) (n : ℕ) :
    let ρ := μ.restrict (ball par x R)
    Integrable (fun z : Point d × Point d =>
      g z.1 * ((v z.1 - v z.2) * heat s (par z.1 z.2) * sharpWindow n (par z.1 z.2)))
      (ρ.prod ρ) := by
  intro ρ
  let U := ball par x R
  have hU : MeasurableSet U := measurable_ball _ _
  have hK := isCompact_closedBall_par x R
  have hsub : U ⊆ closedBall par x R := fun _ hp => (show gauge _ < R from hp).le
  have hfin : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  obtain ⟨A,hA,hbound⟩ := sharp_heat_bounded d hs n
  let f := fun z : Point d × Point d => g z.1 * (v z.1-v z.2)
  have hf : Continuous f := (hg.comp continuous_fst).mul
    ((hv.comp continuous_fst).sub (hv.comp continuous_snd))
  obtain ⟨B,hB⟩ := (hK.prod hK).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const (B*A)).mono' ?_ ?_
  · exact ((hg.measurable.comp measurable_fst).mul
      ((((hv.measurable.comp measurable_fst).sub (hv.measurable.comp measurable_snd)).mul
        ((measurable_heat s).comp measurable_uncurry_par)).mul
        ((sharpWindow_measurable d n).comp measurable_uncurry_par))).aestronglyMeasurable
  · have hp : ∀ᵐ z ∂ρ.prod ρ, z.1 ∈ U ∧ z.2 ∈ U :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hU)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU))
    filter_upwards [hp] with z hz
    rw [mul_assoc (v z.1-v z.2),← mul_assoc, norm_mul,Real.norm_eq_abs (heat _ _ * _)]
    exact mul_le_mul (hB z ⟨hsub hz.1,hsub hz.2⟩) (hbound _)
      (abs_nonneg _) ((norm_nonneg _).trans (hB z ⟨hsub hz.1,hsub hz.2⟩))


/-- Symmetrization of one sharp annular pairing against a ball indicator.
Both restrictions use the same ball, so there is no boundary error. -/
theorem sharp_ball_pairing {x : Point d} (hμ : μ.Regular) (hs : 0 < s)
    (hg : Continuous g) (hv : Continuous v) (hsub : Function.support g ⊆ ball par x R)
    (hK : ∀ p q, K (par p q) = δ * (v p-v q) * heat s (par p q)) (n : ℕ) :
    (∫ p, g p * integralOn par μ K ((ball par x R).indicator (fun _ => (1:ℝ)))
      (Ioo (1/((n:ℝ)+1)) ((n:ℝ)+2)) p ∂μ) =
      δ * weightedPairAt μ s g v x R (sharpWindow n) := by
  let ρ := μ.restrict (ball par x R)
  let H := fun p q => (v p - v q) * heat s (par p q) * sharpWindow n (par p q)
  let J := fun z : Point d × Point d => g z.1 * H z.1 z.2
  have hi : Integrable J (ρ.prod ρ) := sharp_heat_integrable hμ hs x R hg hv n
  have hj : Integrable (fun z => J z.swap) (ρ.prod ρ) := hi.swap
  have he (z : Point d × Point d) :
      (v z.1-v z.2) * (g z.1-g z.2) * heat s (par z.1 z.2) * sharpWindow n (par z.1 z.2) =
        J z + J z.swap := by
    change _ = g z.1 * H z.1 z.2 + g z.2 * H z.2 z.1
    unfold H
    rw [← par_neg z.1 z.2,heat_neg,sharpWindow_neg]
    ring
  have hw : weightedPairAt μ s g v x R (sharpWindow n) = ∫ z, J z ∂ρ.prod ρ := by
    unfold weightedPairAt
    simp_rw [he]
    change (∫ z, J z + J z.swap ∂ρ.prod ρ) / 2 = _
    rw [integral_add hi hj,integral_prod_swap J]
    ring
  rw [hw,integral_prod _ hi,← integral_const_mul]
  have hz (p) (hp : p ∉ ball par x R) : g p *
      integralOn par μ K ((ball par x R).indicator (fun _ => (1:ℝ)))
        (Ioo (1/((n:ℝ)+1)) ((n:ℝ)+2)) p = 0 := by
    rw [Function.notMem_support.mp (fun hn => hp (hsub hn)),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [sharp_ball_row,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change g p * (K (par p q) * sharpWindow n (par p q)) = δ * (g p * H p q)
  rw [hK]
  unfold H
  ring

end Parabolic
