-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C r : ℝ} {x : Point d}

/-- The spatial height vector is the component perpendicular to the plane. -/
theorem spatialDistance_eq_norm_starProjection (a : Space d) (V : Submodule ℝ (Space d))
    (q : Point d) :
    spatialDistance a V q = ‖Vᗮ.starProjection (q.1 - a)‖ := by
  rw [spatialDistance, ← V.dist_starProjection_eq_infDist, dist_eq_norm,
    Submodule.starProjection_orthogonal_val]

private theorem fitMean_integrable {E : Type} [NormedAddCommGroup E]
    (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {f : Point d → E} (hf : Continuous f) : IntegrableOn f (ball par x r) μ := by
  have : μ.Regular := hμ.regular
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (ball_subset_metric_closedBall x hr.le)

/-- Spatial centering kills the integral after applying any continuous
real-linear map, including the orthogonal projection onto the normal space. -/
theorem ADR.integral_centered_spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    (P : Space d →L[ℝ] E) :
    (∫ q in ball par x r, P (q.1 - (⨍ y in ball par x r, y.1 ∂μ)) ∂μ) = 0 := by
  let m := ⨍ y in ball par x r, y.1 ∂μ
  have hi : IntegrableOn (fun q : Point d => q.1 - m) (ball par x r) μ :=
    fitMean_integrable hμ x hr (continuous_fst.sub continuous_const)
  rw [P.integral_comp_comm hi, setAverage_sub_setAverage (hμ.measure_ball_lt_top x r).ne
    (fun q : Point d => q.1), map_zero]

theorem ADR.integral_projected_height_eq_zero (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (V : Submodule ℝ (Space d)) :
    (∫ q in ball par x r, Vᗮ.starProjection (q.1 - (⨍ y in ball par x r, y.1 ∂μ)) ∂μ) = 0 :=
  hμ.integral_centered_spatial x hr Vᗮ.starProjection

theorem ADR.average_projected_height_eq_zero (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (V : Submodule ℝ (Space d)) :
    (⨍ q in ball par x r, Vᗮ.starProjection (q.1 - (⨍ y in ball par x r, y.1 ∂μ)) ∂μ) = 0 := by
  rw [setAverage_eq, hμ.integral_projected_height_eq_zero x hr V, smul_zero]

/-- Moving the offset away from the spatial mean adds exactly the squared
normal displacement times the mass of the ball. -/
theorem ADR.spatialDistance_pythagoras (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (V : Submodule ℝ (Space d)) (a : Space d) :
    let m := ⨍ y in ball par x r, y.1 ∂μ
    (∫ q in ball par x r, spatialDistance a V q ^ 2 ∂μ) =
      μ.real (ball par x r) * ‖Vᗮ.starProjection (m - a)‖ ^ 2 +
      ∫ q in ball par x r, spatialDistance m V q ^ 2 ∂μ := by
  intro m
  let P := Vᗮ.starProjection
  let F := fun q : Point d => P (q.1 - m)
  let v := P (m - a)
  let B := ball par x r
  have hc : Continuous F := P.continuous.comp (continuous_fst.sub continuous_const)
  have hi : Integrable F (μ.restrict B) := fitMean_integrable hμ x hr hc
  have hz : (∫ q in B, F q ∂μ) = 0 := hμ.integral_projected_height_eq_zero x hr V
  have hsq : Integrable (fun q => ‖F q‖^2) (μ.restrict B) :=
    fitMean_integrable hμ x hr (hc.norm.pow 2)
  have hv : Integrable (fun _ => ‖v‖^2) (μ.restrict B) :=
    integrableOn_const (hμ.measure_ball_lt_top x r).ne
  have hcross : Integrable (fun q => 2 * inner ℝ v (F q)) (μ.restrict B) :=
    (hi.const_inner v).const_mul 2
  have he (q : Point d) : spatialDistance a V q ^ 2 =
      ‖v‖^2 + 2 * inner ℝ v (F q) + ‖F q‖^2 := by
    rw [spatialDistance_eq_norm_starProjection, ← norm_add_sq_real]
    have hsum : v + F q = P (q.1 - a) := by
      unfold v F
      rw [← map_add, add_comm, sub_add_sub_cancel]
    rw [hsum]
  simp_rw [he, spatialDistance_eq_norm_starProjection m V]
  change (∫ q in B, ‖v‖^2 + 2 * inner ℝ v (F q) + ‖F q‖^2 ∂μ) =
    μ.real B * ‖v‖^2 + ∫ q in B, ‖F q‖^2 ∂μ
  have hsum : Integrable (fun q => ‖v‖^2 + 2 * inner ℝ v (F q)) (μ.restrict B) :=
    hv.add hcross
  rw [integral_add hsum hsq, integral_add hv hcross, integral_const_mul,
    integral_inner hi v, hz, inner_zero_right, mul_zero, add_zero, setIntegral_const, smul_eq_mul]

/-- For each fixed direction, the spatial mean minimizes the unnormalized
squared error over all affine offsets. -/
theorem ADR.spatialDistance_mean_le (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (V : Submodule ℝ (Space d)) (a : Space d) :
    (∫⁻ q in ball par x r, ENNReal.ofReal
      (spatialDistance (⨍ y in ball par x r, y.1 ∂μ) V q ^ 2) ∂μ) ≤
    ∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance a V q ^ 2) ∂μ := by
  have hreal (b : Space d) :
      (∫⁻ q in ball par x r, ENNReal.ofReal (spatialDistance b V q ^ 2) ∂μ) =
      ENNReal.ofReal (∫ q in ball par x r, spatialDistance b V q ^ 2 ∂μ) := by
    have hc : Continuous (fun q => spatialDistance b V q ^ 2) := by
      simp_rw [spatialDistance_eq_norm_starProjection]
      exact (Vᗮ.starProjection.continuous.comp (continuous_fst.sub continuous_const)).norm.pow 2
    exact (ofReal_integral_eq_lintegral_ofReal (fitMean_integrable hμ x hr hc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [hreal, hreal, hμ.spatialDistance_pythagoras x hr V a]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
    (mul_nonneg measureReal_nonneg (sq_nonneg _)))

/-- In the definition of betaSq one can fix the affine offset to the spatial
mean of the ball, leaving only the choice of the direction subspace. -/
theorem ADR.betaSq_eq_mean (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r) (k : ℕ) :
    betaSq par μ s k x r =
      ⨅ V : Submodule ℝ (Space d), ⨅ (_ : Module.finrank ℝ V = k),
        ENNReal.ofReal (r ^ (-s - 2)) *
          ∫⁻ q in ball par x r, ENNReal.ofReal
            (spatialDistance (⨍ y in ball par x r, y.1 ∂μ) V q ^ 2) ∂μ := by
  unfold betaSq
  apply le_antisymm
  · exact iInf_le _ (⨍ y in ball par x r, y.1 ∂μ)
  · refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
    refine iInf_le_of_le V (iInf_le_of_le hV ?_)
    exact mul_le_mul_of_nonneg_left (hμ.spatialDistance_mean_le x hr V a) zero_le

/-- The centered error can equivalently be written in terms of the
mean-zero vector of projected heights. -/
theorem ADR.betaSq_eq_projected_mean (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (k : ℕ) :
    betaSq par μ s k x r =
      ⨅ V : Submodule ℝ (Space d), ⨅ (_ : Module.finrank ℝ V = k),
        ENNReal.ofReal (r ^ (-s - 2)) *
          ∫⁻ q in ball par x r, ENNReal.ofReal
            (‖Vᗮ.starProjection (q.1 - (⨍ y in ball par x r, y.1 ∂μ))‖ ^ 2) ∂μ := by
  rw [hμ.betaSq_eq_mean x hr k]
  simp_rw [spatialDistance_eq_norm_starProjection]

end Parabolic
