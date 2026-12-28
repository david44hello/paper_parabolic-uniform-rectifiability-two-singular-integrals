-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BestFit

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C r : ℝ}

private theorem variation_integrable (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f (μ.restrict (ball par x r)) := by
  have : μ.Regular := hμ.regular
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (ball_subset_metric_closedBall x hr.le)

/-- Any linear modification of the fitted points is a competitor for the
minimum. Its image can be enlarged to the right dimension even if the
modification is singular. -/
theorem fitEnergy_le_linear_variation (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (a : Space d) (V : Submodule ℝ (Space d))
    (hmin : ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = Module.finrank ℝ V →
      fitEnergy μ x r a V.starProjection ≤ fitEnergy μ x r a U.starProjection)
    (L : Space d →ₗ[ℝ] Space d) :
    fitEnergy μ x r a V.starProjection ≤
      ∫ q in ball par x r, ‖(q.1 - a) - L (V.starProjection (q.1 - a))‖^2 ∂μ := by
  have hk : Module.finrank ℝ V ≤ d := V.finrank_le.trans_eq finrank_euclideanSpace_fin
  obtain ⟨U,hU,hdim⟩ := exists_le_submodule_finrank_eq hk (V.map L)
    (Submodule.finrank_map_le L V)
  refine (hmin U hdim).trans ?_
  have hc : Continuous (fun q : Point d => q.1 - a) := continuous_fst.sub continuous_const
  unfold fitEnergy
  refine integral_mono
    (variation_integrable hμ x hr ((hc.sub (U.starProjection.continuous.comp hc)).norm.pow 2))
    (variation_integrable hμ x hr ((hc.sub (L.continuous_of_finiteDimensional.comp
      (V.starProjection.continuous.comp hc))).norm.pow 2)) ?_
  intro q
  have hm : L (V.starProjection (q.1 - a)) ∈ U :=
    hU ⟨_,V.starProjection_apply_mem _,rfl⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm, U.dist_starProjection_eq_infDist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hm

/-- If no scalar multiple of G improves the squared residual F, the mixed
term vanishes. The discriminant argument includes a zero quadratic term. -/
private theorem variation_inner_zero {ν : Measure (Point d)}
    {F G : Point d → Space d}
    (hF : Integrable (fun q => ‖F q‖ ^ 2) ν)
    (hG : Integrable (fun q => ‖G q‖ ^ 2) ν)
    (hFG : Integrable (fun q => inner ℝ (G q) (F q)) ν)
    (hvar : ∀ t : ℝ, (∫ q, ‖F q‖^2 ∂ν) ≤ ∫ q, ‖F q - t • G q‖^2 ∂ν) :
    (∫ q, inner ℝ (G q) (F q) ∂ν) = 0 := by
  have hquad (t : ℝ) : 0 ≤ (∫ q, ‖G q‖^2 ∂ν) * (t * t) +
      (-2 * (∫ q, inner ℝ (G q) (F q) ∂ν)) * t + 0 := by
    have he (q) : ‖F q - t • G q‖^2 =
        ‖F q‖^2 - (2*t) * inner ℝ (G q) (F q) + t^2 * ‖G q‖^2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (G q) (F q),
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hi : Integrable (fun q => ‖F q‖^2 - (2*t) * inner ℝ (G q) (F q)) ν :=
      hF.sub (hFG.const_mul _)
    have h := hvar t
    simp_rw [he] at h
    rw [integral_add hi (hG.const_mul (t^2)), integral_sub hF (hFG.const_mul (2*t)),
      integral_const_mul, integral_const_mul] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim, mul_zero, sub_zero] at hd
  simpa using le_antisymm hd (sq_nonneg _)

/-- The residual of a minimizing fit is orthogonal in L² to every
linear image of the fitted spatial coordinates. -/
theorem fit_variation_inner_eq_zero (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (a : Space d) (V : Submodule ℝ (Space d))
    (hmin : ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = Module.finrank ℝ V →
      fitEnergy μ x r a V.starProjection ≤ fitEnergy μ x r a U.starProjection)
    (T : Space d →ₗ[ℝ] Space d) :
    (∫ q in ball par x r, inner ℝ (T (V.starProjection (q.1 - a)))
      (Vᗮ.starProjection (q.1 - a)) ∂μ) = 0 := by
  let F := fun q : Point d => Vᗮ.starProjection (q.1 - a)
  let G := fun q : Point d => T (V.starProjection (q.1 - a))
  have hc : Continuous (fun q : Point d => q.1 - a) := continuous_fst.sub continuous_const
  have hF : Continuous F := Vᗮ.starProjection.continuous.comp hc
  have hG : Continuous G := T.continuous_of_finiteDimensional.comp
    (V.starProjection.continuous.comp hc)
  refine variation_inner_zero (F := F) (G := G)
    (variation_integrable hμ x hr (hF.norm.pow 2))
    (variation_integrable hμ x hr (hG.norm.pow 2))
    (variation_integrable hμ x hr (hG.inner hF)) ?_
  intro t
  have h := fitEnergy_le_linear_variation hμ x hr a V hmin (LinearMap.id + t • T)
  simpa only [fitEnergy, F, G, Submodule.starProjection_orthogonal_val,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, ← sub_sub] using h

/-- The mixed normal and tangential covariance vanishes at an optimal plane.
Use the rank-one variation sending z to ⟪w,z⟫ v. -/
theorem fit_mixed_covariance_eq_zero {d : ℕ} {μ : Measure (Point d)} {s C r : ℝ}
    (hμ : ADR par s C μ) (x : Point d)
    (hr : 0 < r) (a : Space d) (V : Submodule ℝ (Space d))
    (hmin : ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = Module.finrank ℝ V →
      fitEnergy μ x r a V.starProjection ≤ fitEnergy μ x r a U.starProjection)
    (v w : Space d) :
    (∫ q in ball par x r, inner ℝ v (Vᗮ.starProjection (q.1 - a)) *
      inner ℝ w (V.starProjection (q.1 - a)) ∂μ) = 0 := by
  have h := fit_variation_inner_eq_zero hμ x hr a V hmin ((innerₗ (Space d) w).smulRight v)
  simpa only [LinearMap.smulRight_apply, innerₗ_apply_apply, real_inner_smul_left, mul_comm] using h

end Parabolic
