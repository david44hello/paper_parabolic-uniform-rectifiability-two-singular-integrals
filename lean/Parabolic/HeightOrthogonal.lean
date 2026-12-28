-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitVariation
public import Parabolic.HeightFit

@[expose] public section
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C δ : ℝ} {a : Space d}
  {V : Submodule ℝ (Space d)}

/-- A scalar component of the normalized height over an affine spatial plane. -/
def heightComponent (δ : ℝ) (a : Space d) (V : Submodule ℝ (Space d))
    (v : Space d) (q : Point d) : ℝ :=
  inner ℝ v (Vᗮ.starProjection (q.1 - a)) / δ

theorem continuous_heightComponent (δ : ℝ) (a : Space d) (V : Submodule ℝ (Space d))
    (v : Space d) : Continuous (heightComponent δ a V v) := by
  unfold heightComponent
  fun_prop

private theorem height_integrable (hμ : ADR par s C μ) {f : Point d → ℝ}
    (hf : Continuous f) : Integrable f (μ.restrict (ball par 0 1)) := by
  have : μ.Regular := hμ.regular
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (ball_subset_metric_closedBall 0 zero_le_one)

private theorem integral_normal_inner_zero (hμ : ADR par s C μ)
    (ha : a = spatialMean μ 0 1) (V : Submodule ℝ (Space d)) (v : Space d) :
    (∫ q in ball par 0 1, inner ℝ v (Vᗮ.starProjection (q.1 - a)) ∂μ) = 0 := by
  rw [ha]
  exact hμ.integral_centered_spatial 0 zero_lt_one ((innerSL ℝ v).comp Vᗮ.starProjection)

/-- Every component has mean zero when the plane passes through the spatial mean. -/
theorem integral_heightComponent_eq_zero {d : ℕ} {μ : Measure (Point d)} {s C δ : ℝ}
    {a : Space d} (hμ : ADR par s C μ) (ha : a = spatialMean μ 0 1)
    (V : Submodule ℝ (Space d)) (v : Space d) :
    (∫ q in ball par 0 1, heightComponent δ a V v q ∂μ) = 0 := by
  unfold heightComponent
  rw [integral_div, integral_normal_inner_zero hμ ha V v, zero_div]

/-- Centering removes the constant part of an affine test. Optimality removes
the tangential part, leaving exactly the normal covariance. -/
theorem integral_heightComponent_affine_eq (hμ : ADR par s C μ)
    (ha : a = spatialMean μ 0 1)
    (hmin : ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = Module.finrank ℝ V →
      fitEnergy μ 0 1 a V.starProjection ≤ fitEnergy μ 0 1 a U.starProjection)
    (v w : Space d) (t : ℝ) :
    (∫ q in ball par 0 1, heightComponent δ a V v q * (t + inner ℝ w q.1) ∂μ) =
      (∫ q in ball par 0 1, inner ℝ v (Vᗮ.starProjection (q.1 - a)) *
        inner ℝ w (Vᗮ.starProjection (q.1 - a)) ∂μ) / δ := by
  let P := fun q : Point d => Vᗮ.starProjection (q.1 - a)
  let Q := fun q : Point d => V.starProjection (q.1 - a)
  let F := fun q => inner ℝ v (P q)
  let c := t + inner ℝ w a
  have hP : Continuous P := Vᗮ.starProjection.continuous.comp (continuous_fst.sub continuous_const)
  have hQ : Continuous Q := V.starProjection.continuous.comp (continuous_fst.sub continuous_const)
  have hF : Continuous F := continuous_const.inner hP
  have h0 : (∫ q in ball par 0 1, F q ∂μ) = 0 := integral_normal_inner_zero hμ ha V v
  have hmix : (∫ q in ball par 0 1, F q * inner ℝ w (Q q) ∂μ) = 0 :=
    fit_mixed_covariance_eq_zero hμ 0 zero_lt_one a V hmin v w
  have he (q : Point d) : heightComponent δ a V v q * (t + inner ℝ w q.1) =
      (F q * c + F q * inner ℝ w (Q q) + F q * inner ℝ w (P q)) / δ := by
    have hdec : t + inner ℝ w q.1 = c + inner ℝ w (Q q) + inner ℝ w (P q) := by
      unfold c P Q
      rw [Submodule.starProjection_orthogonal_val, inner_sub_right, inner_sub_right]
      ring
    change F q / δ * (t + inner ℝ w q.1) = _
    rw [hdec, div_mul_eq_mul_div, mul_add, mul_add]
  have hi : Integrable (fun q => F q * c) (μ.restrict (ball par 0 1)) :=
    height_integrable hμ (hF.mul continuous_const)
  have hj : Integrable (fun q => F q * inner ℝ w (Q q)) (μ.restrict (ball par 0 1)) :=
    height_integrable hμ (hF.mul (continuous_const.inner hQ))
  have hk : Integrable (fun q => F q * inner ℝ w (P q)) (μ.restrict (ball par 0 1)) :=
    height_integrable hμ (hF.mul (continuous_const.inner hP))
  have hij : Integrable (fun q => F q * c + F q * inner ℝ w (Q q))
      (μ.restrict (ball par 0 1)) := hi.add hj
  simp_rw [he]
  rw [integral_div, integral_add hij hk, integral_add hi hj, integral_mul_const,
    h0, hmix, zero_mul, zero_add, zero_add]

/-- A normalized height pairs against affine tests with loss at most δ.
The estimate is independent of the constant part t. -/
theorem abs_integral_heightComponent_affine_le {d : ℕ} {μ : Measure (Point d)} {s C δ : ℝ}
    {a : Space d} {V : Submodule ℝ (Space d)} (hδ : 0 < δ) (hμ : ADR par s C μ)
    (ha : a = spatialMean μ 0 1)
    (hmin : ∀ U : Submodule ℝ (Space d), Module.finrank ℝ U = Module.finrank ℝ V →
      fitEnergy μ 0 1 a V.starProjection ≤ fitEnergy μ 0 1 a U.starProjection)
    (hm : heightMoment μ 0 1 a V = δ^2) (v w : Space d) (t : ℝ) :
    |∫ q in ball par 0 1, heightComponent δ a V v q * (t + inner ℝ w q.1) ∂μ| ≤
      δ * ‖v‖ * ‖w‖ := by
  have hb : |∫ q in ball par 0 1, inner ℝ v (Vᗮ.starProjection (q.1 - a)) *
      inner ℝ w (Vᗮ.starProjection (q.1 - a)) ∂μ| ≤
      (‖v‖ * ‖w‖) * heightMoment μ 0 1 a V := by
    rw [← Real.norm_eq_abs, heightMoment, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((heightMoment_integrable hμ 0 zero_lt_one a V).const_mul _)
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, spatialDistance_eq_norm_starProjection]
    refine (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [integral_heightComponent_affine_eq hμ ha hmin, abs_div, abs_of_pos hδ]
  refine (div_le_div_of_nonneg_right hb hδ.le).trans_eq ?_
  rw [hm]
  field_simp

/-- Parseval for the components in the standard spatial basis, integrated
over the unit ball. -/
theorem sum_integral_heightComponent_sq (hμ : ADR par s C μ) (δ : ℝ)
    (a : Space d) (V : Submodule ℝ (Space d)) :
    (∑ i : Fin d, ∫ q in ball par 0 1,
      (heightComponent δ a V (EuclideanSpace.basisFun (Fin d) ℝ i) q)^2 ∂μ) =
      heightMoment μ 0 1 a V / δ^2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let F := fun i q => (heightComponent δ a V (e i) q)^2
  have hi (i : Fin d) : Integrable (F i) (μ.restrict (ball par 0 1)) :=
    height_integrable hμ ((continuous_heightComponent δ a V (e i)).pow 2)
  have he (q : Point d) : ∑ i, F i q = spatialDistance a V q ^ 2 / δ^2 := by
    simp only [F, heightComponent, div_pow, ← Finset.sum_div, e.sum_sq_inner_right,
      spatialDistance_eq_norm_starProjection]
  change (∑ i, ∫ q in ball par 0 1, F i q ∂μ) = _
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp_rw [he]
  rw [integral_div, heightMoment]

/-- At least one unit direction captures a 1/d fraction of the normalized
second moment. Neither optimality nor centering is needed for this step. -/
theorem exists_unit_heightComponent {d : ℕ} {μ : Measure (Point d)} {s C δ : ℝ}
    {a : Space d} {V : Submodule ℝ (Space d)} (hd : 0 < d) (hδ : 0 < δ)
    (hμ : ADR par s C μ) (hm : heightMoment μ 0 1 a V = δ^2) :
    ∃ v : Space d, ‖v‖ = 1 ∧
      1 / (d : ℝ) ≤ ∫ q in ball par 0 1, (heightComponent δ a V v q)^2 ∂μ := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  by_contra! hbad
  have hlt : (∑ i : Fin d, ∫ q in ball par 0 1, (heightComponent δ a V (e i) q)^2 ∂μ) <
      ∑ _i : Fin d, 1 / (d : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0,hd⟩,Finset.mem_univ _⟩ ?_
    intro i _
    exact hbad (e i) (e.orthonormal.1 i)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold e at hlt
  rw [sum_integral_heightComponent_sq hμ, hm, div_self (pow_ne_zero 2 hδ.ne'),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
    div_self hd'.ne'] at hlt
  exact lt_irrefl _ hlt

end Parabolic
